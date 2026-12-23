/-
The algorithm that recognises Haken manifolds, from tests on gluings.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.BoundedSearch
import Canon.Lemmas.NormalSurfaces.Counting.OrientationTransport
import Canon.Lemmas.NormalSurfaces.Decide.CocycleSearch
import Canon.Lemmas.NormalSurfaces.Haken.Candidates
import Canon.Manifold3.TopologicalHaken.Proofs.ClosedInput
import Canon.Manifold3.TopologicalHaken.Proofs.Search

/-!
# The algorithm that recognises Haken manifolds

With boundary the answer is read off the sides.  Without, the tetrahedra are glued and two
searches run: for an integral class or a candidate surface that passes the test, and for a modulus
with all edge cocycles exact together with the failure of every candidate.

## Main definitions

* `NormalSurfaces.Haken.IsHakenInput`: what is promised of the gluing of a closed input.
* `NormalSurfaces.Haken.HasClosedRecognition`: what is asked of the two tests.

## Main results

* `NormalSurfaces.Haken.isPi1Haken_congr`.
* `NormalSurfaces.Haken.exists_algorithm_isPi1Haken_of`.
-/

open Set Topology Metric Manifold3

namespace NormalSurfaces.Haken

/-- Haken manifolds stay Haken under homeomorphisms. -/
theorem isPi1Haken_of_homeomorph {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (h : IsPi1Haken M) : IsPi1Haken N := by
  obtain ⟨hc, hcon, hM, ho, hirr, S, hS, hp, h2, hsph, hinj, hpar⟩ := h
  have hN : TopManifold.IsTopologicalManifold 3 N := .ofOther (hM.toOther.of_homeomorph e)
  refine ⟨e.compactSpace, e.surjective.connectedSpace e.continuous, hN,
    (nonempty_orientation_congr e).1 ho,
    ((hirr.toOther hM).of_homeomorph e).toManifold3, e '' S, hS.image e e.continuous.continuousOn,
    hp.image_homeomorph e, h2.image_homeomorph e, fun ⟨f⟩ => hsph ⟨(e.image S).trans f⟩,
    hinj.image e, fun ⟨⟨f⟩, hb⟩ => hpar ⟨⟨(e.image S).trans f⟩, ?_⟩⟩
  have h := hb.image e.symm
  rwa [show e.symm '' (e '' S) = S from e.toEquiv.symm_image_image S] at h

/-- Homeomorphic spaces are Haken together. -/
theorem isPi1Haken_congr {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₜ N) :
    IsPi1Haken M ↔ IsPi1Haken N :=
  ⟨isPi1Haken_of_homeomorph e, isPi1Haken_of_homeomorph e.symm⟩

/-- What is promised of the gluing of a closed input: a connected, orientable, irreducible closed
3-manifold. -/
structure IsHakenInput {n : ℕ} (g : TetrahedralGluing (Fin n)) : Prop where
  /-- It is connected. -/
  connected : ConnectedSpace g.space
  /-- It is a closed manifold. -/
  closed : TopManifold.IsClosedManifold 3 g.space
  /-- It is orientable. -/
  orientable : Nonempty (TopManifold.Orientation 3 g.space)
  /-- It is irreducible. -/
  irreducible : Manifold3.IsIrreducible g.space

/-- What is asked of the test of integral classes, read off the list of the gluing, and of the test
of one candidate, read off the list of tetrahedra. -/
structure HasClosedRecognition (classTest : List ℕ → List ℕ → Bool)
    (candidateTest : ℕ × List (List ℕ) → List ℕ → Bool) : Prop where
  /-- The class test is computable. -/
  computable_classTest : Computable₂ classTest
  /-- The candidate test is computable. -/
  computable_candidateTest : Computable₂ candidateTest
  /-- A class makes the manifold Haken. -/
  isPi1Haken_of_class : ∀ {n : ℕ} (g : TetrahedralGluing (Fin n)), IsHakenInput g →
    ∀ s, classTest g.numberList s = true → IsPi1Haken g.space
  /-- Without a class all cocycles are exact for some modulus. -/
  exists_modulus : ∀ {n : ℕ} (g : TetrahedralGluing (Fin n)), IsHakenInput g →
    (∀ s, classTest g.numberList s = false) →
      ∃ p, 2 ≤ p ∧ hasExactCocyclesList g.numberList p = true
  /-- A candidate that passes makes the manifold Haken. -/
  isPi1Haken_of_candidate : ∀ {d : ℕ × List (List ℕ)}
    (g : TetrahedralGluing (Fin (tetraList d).length)), IsTriangulatedClosedManifold d →
    g.numberList = listedGluing d → IsHakenInput g →
    ∀ p, 2 ≤ p → hasExactCocyclesList g.numberList p = true →
      ∀ l ∈ candidateList g.numberList, candidateTest d l = true → IsPi1Haken g.space
  /-- In a Haken manifold some candidate passes. -/
  exists_candidate : ∀ {d : ℕ × List (List ℕ)}
    (g : TetrahedralGluing (Fin (tetraList d).length)), IsTriangulatedClosedManifold d →
    g.numberList = listedGluing d → IsHakenInput g →
    ∀ p, 2 ≤ p → hasExactCocyclesList g.numberList p = true → IsPi1Haken g.space →
      ∃ l ∈ candidateList g.numberList, candidateTest d l = true

section Searches

variable (classTest : List ℕ → List ℕ → Bool)
  (candidateTest : ℕ × List (List ℕ) → List ℕ → Bool)

/-- The certificates of a positive answer: with a side, the inexactness of the sides; without, a
class (`a.1 = 0`) or a modulus `a.1` and a candidate. -/
def hakenYes (c : ℕ × List (List ℕ)) (a : ℕ × List ℕ) : Bool :=
  bif hasSideList c then !hasExactSidesList c
  else bif decide (2 ≤ a.1) then
    hasExactCocyclesList (closedGluingList c) a.1 &&
      (candidateList (closedGluingList c)).any fun l =>
        l == a.2 && candidateTest (quadList c) l
  else classTest (closedGluingList c) a.2

/-- The certificates of a negative answer: with a side, the exactness of the sides; without, a
modulus for which all cocycles are exact while every candidate fails. -/
def hakenNo (c : ℕ × List (List ℕ)) (p : ℕ) : Bool :=
  bif hasSideList c then hasExactSidesList c
  else decide (2 ≤ p) && (hasExactCocyclesList (closedGluingList c) p &&
    (candidateList (closedGluingList c)).all fun l => !candidateTest (quadList c) l)

variable {classTest candidateTest}

/-- The list of the gluing of an input seen from a pair is computable. -/
theorem computable_closedGluingList_fst {β : Type} [Primcodable β] :
    Computable fun q : (ℕ × List (List ℕ)) × β => closedGluingList q.1 :=
  computable_closedGluingList.comp Computable.fst

/-- The candidates of a gluing list that pass a test can be searched. -/
theorem computable_candidates_any {α : Type} [Primcodable α] {g : α → List ℕ}
    (hg : Computable g) {p : α → List ℕ → Bool} (hp : Computable₂ p) :
    Computable fun a => (candidateList (g a)).any (p a) :=
  Conjugacy.computable_any (primrec_candidateList.to_comp.comp hg) hp

/-- The candidate equal to the certificate that passes can be searched. -/
theorem computable_candidates_any_eq (h₂ : Computable₂ candidateTest) :
    Computable fun q : (ℕ × List (List ℕ)) × (ℕ × List ℕ) =>
      (candidateList (closedGluingList q.1)).any fun l =>
        l == q.2.2 && candidateTest (quadList q.1) l := by
  have hl : Computable fun r : ((ℕ × List (List ℕ)) × (ℕ × List ℕ)) × List ℕ => r.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hc : Computable fun r : ((ℕ × List (List ℕ)) × (ℕ × List ℕ)) × List ℕ =>
      quadList r.1.1 := primrec_quadList.to_comp.comp (Computable.fst.comp Computable.fst)
  have ht : Computable fun r : ((ℕ × List (List ℕ)) × (ℕ × List ℕ)) × List ℕ =>
      candidateTest (quadList r.1.1) r.2 := h₂.comp hc Computable.snd
  have hb : Computable fun r : ((ℕ × List (List ℕ)) × (ℕ × List ℕ)) × List ℕ =>
      r.2 == r.1.2.2 :=
    ((Primrec.eq (α := List ℕ)).decide.to_comp.comp Computable.snd hl).of_eq fun r =>
      (beq_eq_decide _ _).symm
  have hm : Computable₂ fun (q : (ℕ × List (List ℕ)) × (ℕ × List ℕ)) (l : List ℕ) =>
      l == q.2.2 && candidateTest (quadList q.1) l :=
    (Primrec.and.to_comp.comp hb ht).to₂
  exact Conjugacy.computable_any
    (primrec_candidateList.to_comp.comp computable_closedGluingList_fst)
    hm

/-- Exactness for the modulus of a certificate is computable. -/
theorem computable_hasExactCocyclesList_closedGluingList {β : Type} [Primcodable β] {m : β → ℕ}
    (hm : Computable m) :
    Computable fun q : (ℕ × List (List ℕ)) × β =>
      hasExactCocyclesList (closedGluingList q.1) (m q.2) :=
  primrec_hasExactCocyclesList.to_comp.comp computable_closedGluingList_fst
    (hm.comp Computable.snd)

/-- The certificates of a positive answer are computable. -/
theorem computable_hakenYes (h₁ : Computable₂ classTest) (h₂ : Computable₂ candidateTest) :
    Computable₂ (hakenYes classTest candidateTest) := by
  have hq : Computable fun q : (ℕ × List (List ℕ)) × (ℕ × List ℕ) => decide (2 ≤ q.2.1) :=
    (Primrec.nat_le.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd)).decide.to_comp
  have hside : Computable fun q : (ℕ × List (List ℕ)) × (ℕ × List ℕ) => hasSideList q.1 :=
    primrec_hasSideList.to_comp.comp Computable.fst
  have hnot : Computable fun q : (ℕ × List (List ℕ)) × (ℕ × List ℕ) => !hasExactSidesList q.1 :=
    Primrec.not.to_comp.comp (computable_hasExactSidesList.comp Computable.fst)
  have hclass : Computable fun q : (ℕ × List (List ℕ)) × (ℕ × List ℕ) =>
      classTest (closedGluingList q.1) q.2.2 :=
    h₁.comp computable_closedGluingList_fst (Computable.snd.comp Computable.snd)
  have hand : Computable fun q : (ℕ × List (List ℕ)) × (ℕ × List ℕ) =>
      hasExactCocyclesList (closedGluingList q.1) q.2.1 &&
        (candidateList (closedGluingList q.1)).any fun l =>
          l == q.2.2 && candidateTest (quadList q.1) l :=
    Primrec.and.to_comp.comp (computable_hasExactCocyclesList_closedGluingList Computable.fst)
      (computable_candidates_any_eq h₂)
  exact (Computable.cond hside hnot (Computable.cond hq hand hclass)).to₂

/-- The certificates of a negative answer are computable. -/
theorem computable_hakenNo (h₂ : Computable₂ candidateTest) :
    Computable₂ (hakenNo candidateTest) := by
  have hc := computable_closedGluingList_fst (β := ℕ)
  have hq : Computable fun q : (ℕ × List (List ℕ)) × ℕ => decide (2 ≤ q.2) :=
    (Primrec.nat_le.comp (Primrec.const 2) Primrec.snd).decide.to_comp
  have hex : Computable fun q : (ℕ × List (List ℕ)) × ℕ =>
      hasExactCocyclesList (closedGluingList q.1) q.2 :=
    primrec_hasExactCocyclesList.to_comp.comp hc Computable.snd
  have hm : Computable₂ fun (q : (ℕ × List (List ℕ)) × ℕ) (l : List ℕ) =>
      candidateTest (quadList q.1) l :=
    (h₂.comp (primrec_quadList.to_comp.comp (Computable.fst.comp Computable.fst))
      Computable.snd).to₂
  have hall : Computable fun q : (ℕ × List (List ℕ)) × ℕ =>
      (candidateList (closedGluingList q.1)).all fun l =>
        !candidateTest (quadList q.1) l :=
    (Primrec.not.to_comp.comp (computable_candidates_any hc hm)).of_eq fun q => by
      induction candidateList (closedGluingList q.1) <;> simp_all
  have hside : Computable fun q : (ℕ × List (List ℕ)) × ℕ => hasSideList q.1 :=
    primrec_hasSideList.to_comp.comp Computable.fst
  exact (Computable.cond hside (computable_hasExactSidesList.comp Computable.fst)
    (Primrec.and.to_comp.comp hq (Primrec.and.to_comp.comp hex hall))).to₂

end Searches

/-- **The algorithm that recognises Haken manifolds, from the two tests.** -/
theorem exists_algorithm_isPi1Haken_of {classTest : List ℕ → List ℕ → Bool}
    {candidateTest : ℕ × List (List ℕ) → List ℕ → Bool}
    (h : HasClosedRecognition classTest candidateTest) :
    ∃ f : ℕ × List (List ℕ) →. Bool, Partrec f ∧
      ∀ c : ℕ × List (List ℕ), TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c) →
        ConnectedSpace (tetrahedraSpace c) →
        Nonempty (TopManifold.Orientation 3 (tetrahedraSpace c)) →
        Manifold3.IsIrreducible (tetrahedraSpace c) →
        ∃ b : Bool, b ∈ f c ∧ (b = true ↔ IsPi1Haken (tetrahedraSpace c)) := by
  let P := fun c : ℕ × List (List ℕ) => TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c) ∧
    ConnectedSpace (tetrahedraSpace c) ∧
      Nonempty (TopManifold.Orientation 3 (tetrahedraSpace c)) ∧
        Manifold3.IsIrreducible (tetrahedraSpace c)
  have hclosed : ∀ c, P c → hasSideList c = false →
      IsTriangulatedClosedManifold (quadList c) ∧
      ∃ g : TetrahedralGluing (Fin (tetraList (quadList c)).length),
        g.numberList = closedGluingList c ∧
        IsHakenInput g ∧ (IsPi1Haken g.space ↔ IsPi1Haken (tetrahedraSpace c)) := by
    rintro c ⟨hM, hcon, ho, hirr⟩ hc
    obtain ⟨hd, g, hg, hcl, ⟨e⟩⟩ := exists_gluing_of_not_hasSideList hM hc
    exact ⟨hd, g, hg, ⟨e.symm.surjective.connectedSpace e.symm.continuous, hcl,
      (nonempty_orientation_congr e).2 ho,
      ((hirr.toOther hM).of_homeomorph e.symm).toManifold3⟩, isPi1Haken_congr e⟩
  refine (exists_partrec_of_certificates
    (computable_hakenYes h.computable_classTest h.computable_candidateTest)
    (computable_hakenNo h.computable_candidateTest)
    (P := fun c => IsPi1Haken (tetrahedraSpace c)) (H := P) ?_ ?_ ?_).imp
      fun f hf => ⟨hf.1, fun c h₁ h₂ h₃ h₄ => hf.2 c ⟨h₁, h₂, h₃, h₄⟩⟩
  · rintro c ⟨q, l⟩ hP hyes
    cases hc : hasSideList c
    · obtain ⟨hd, g, hg, hin, hiff⟩ := hclosed c hP hc
      rw [hakenYes, hc, cond_false, ← hg] at hyes
      by_cases hq : 2 ≤ q
      · rw [decide_eq_true hq, cond_true, Bool.and_eq_true, List.any_eq_true] at hyes
        obtain ⟨hex, m, hm, ht⟩ := hyes
        exact hiff.1 (h.isPi1Haken_of_candidate g hd hg hin q hq hex m hm
          (Bool.and_eq_true _ _ ▸ ht).2)
      · rw [decide_eq_false hq, cond_false] at hyes
        exact hiff.1 (h.isPi1Haken_of_class g hin l hyes)
    · obtain ⟨hM, hcon, ho, hirr⟩ := hP
      rw [hakenYes, hc, cond_true, Bool.not_eq_true'] at hyes
      exact (isPi1Haken_iff_hasExactSidesList hM ho hirr hc).2 hyes
  · intro c p hP hno hH
    cases hc : hasSideList c
    · obtain ⟨hd, g, hg, hin, hiff⟩ := hclosed c hP hc
      rw [hakenNo, hc, cond_false, ← hg, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff,
        List.all_eq_true] at hno
      obtain ⟨hp, hex, hall⟩ := hno
      obtain ⟨l, hl, ht⟩ := h.exists_candidate g hd hg hin p hp hex (hiff.2 hH)
      simpa [ht] using hall l hl
    · obtain ⟨hM, hcon, ho, hirr⟩ := hP
      rw [hakenNo, hc, cond_true] at hno
      simp [(isPi1Haken_iff_hasExactSidesList hM ho hirr hc).1 hH] at hno
  · intro c hP
    cases hc : hasSideList c
    · obtain ⟨hd, g, hg, hin, -⟩ := hclosed c hP hc
      by_cases hs : ∀ s, classTest g.numberList s = false
      · obtain ⟨p, hp, hex⟩ := h.exists_modulus g hin hs
        by_cases hl : ∃ l ∈ candidateList g.numberList, candidateTest (quadList c) l = true
        · obtain ⟨l, hl, ht⟩ := hl
          refine Or.inl ⟨(p, l), ?_⟩
          rw [hakenYes, hc, cond_false, ← hg, decide_eq_true hp, cond_true, hex, Bool.true_and,
            List.any_eq_true]
          exact ⟨l, hl, by simp [ht]⟩
        · refine Or.inr ⟨p, ?_⟩
          rw [hakenNo, hc, cond_false, ← hg, decide_eq_true hp, hex, Bool.true_and, Bool.true_and,
            List.all_eq_true]
          exact fun l hl' => Bool.not_eq_true' _ ▸ Bool.eq_false_iff.2 fun ht => hl ⟨l, hl', ht⟩
      · obtain ⟨s, hs⟩ := not_forall.1 hs
        refine Or.inl ⟨(0, s), ?_⟩
        rw [hakenYes, hc, cond_false, ← hg]
        simpa using hs
    · cases hx : hasExactSidesList c
      · exact Or.inl ⟨(0, []), by simp [hakenYes, hc, hx]⟩
      · exact Or.inr ⟨0, by simp [hakenNo, hc, hx]⟩

end NormalSurfaces.Haken
