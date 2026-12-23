import Canon.Other.Proofs.Braid.Markov
import Canon.Other.Proofs.FiniteType.BraidInvariant
import Canon.Other.Proofs.Lemmas.Braid.Closure.Components
import Canon.Other.Proofs.Lemmas.Braid.Closure.Switch
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.ClosureUnique
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Closure
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Words
import Canon.Other.Proofs.Lemmas.FiniteType.SingularKnot.Switch
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents
import Mathlib.Data.Finsupp.Basic

/-!
# The value of a knot invariant on closed braids

An invariant of knots gives a function on braids, its value at the closure, zero where the closure
is not a knot. It is unchanged by Markov moves, and if the invariant has order at most `n` it
vanishes on the resolutions of singular braids with one orbit and more than `n` double points.

## Main definitions

* `Canon.BraidGroup.closureValue`: the function on braids.

## Main statements

* `Canon.BraidGroup.closureValue_eq`
* `Canon.BraidGroup.closureValue_markov`
* `Canon.BraidGroup.linearCombination_closureValue_resolution`
-/

noncomputable section

namespace Canon

open Finset

namespace BraidGroup

variable {A : Type*} [AddCommGroup A] {m : ℕ} (v : KnotType → A)

open scoped Classical in
/-- The value of an invariant at the knot that closes a braid; zero if no knot does. -/
def closureValue (b : BraidGroup m) : A :=
  if h : ∃ K : Knot, b.IsClosure K.1 then v h.choose.type else 0

/-- Markov equivalent braids are closed by the same knot types. -/
theorem IsClosure.type_eq {k : ℕ} {β : BraidGroup m} {β' : BraidGroup k} {K K' : Knot}
    (h : IsClosure β K.1) (h' : IsClosure β' K'.1) (hM : MarkovEquivalent β β') :
    K.type = K'.type :=
  Knot.type_eq_iff.2 (hM.isIsotopic h h')

/-- A knot closing a braid computes the value there. -/
theorem closureValue_eq {b : BraidGroup m} {K : Knot} (h : b.IsClosure K.1) :
    closureValue v b = v K.type := by
  have he : ∃ K : Knot, b.IsClosure K.1 := ⟨K, h⟩
  rw [closureValue, dif_pos he]
  exact congrArg v (he.choose_spec.type_eq h (Relation.EqvGen.refl _))

/-- Markov equivalent braids have the same value. -/
theorem closureValue_markov {k : ℕ} {β : BraidGroup m} {β' : BraidGroup k}
    (hM : MarkovEquivalent β β') : closureValue v β = closureValue v β' := by
  obtain ⟨L, hL⟩ := exists_link_isClosure β
  obtain ⟨L', hL'⟩ := exists_link_isClosure β'
  have hiso := hM.isIsotopic hL hL'
  by_cases hK : L.numComponents = 1
  · have hK' : L'.numComponents = 1 := (Link.IsIsotopic.numComponents_eq hiso).symm.trans hK
    rw [closureValue_eq v (K := ⟨L, hK⟩) hL, closureValue_eq v (K := ⟨L', hK'⟩) hL']
    exact congrArg v (Knot.type_eq_iff.2 hiso)
  · have none : ∀ {j : ℕ} {γ : BraidGroup j}, MarkovEquivalent β γ → closureValue v γ = 0 :=
      fun {j γ} hγ => dif_neg fun ⟨K, h⟩ =>
        hK ((Link.IsIsotopic.numComponents_eq (hγ.isIsotopic hL h)).trans K.2)
    rw [none (show MarkovEquivalent β β from Relation.EqvGen.refl _), none hM]

/-- Conjugation does not change the value. -/
theorem closureValue_conj (a b : BraidGroup m) :
    closureValue v (a * b * a⁻¹) = closureValue v b :=
  (closureValue_markov v (Relation.EqvGen.rel _ _
    (by simpa using MarkovMove.conjugation a⁻¹ b))).symm

/-- Stabilisation does not change the value. -/
theorem closureValue_stabilization (hm : 0 < m) (b : BraidGroup m) (s : Bool) :
    closureValue v (stabilization hm b s) = closureValue v b :=
  (closureValue_markov v (Relation.EqvGen.rel _ _ (MarkovMove.stabilization hm b s))).symm

/-- Appending a letter commutes with reversing earlier letters and the new one. -/
theorem flipAt_append_singleton (w : BraidWord m) (x : Fin (m - 1) × Bool) (U : Finset ℕ) :
    (w ++ [x]).flipAt (univ.filter fun c => (c : ℕ) ∈ U) =
      w.flipAt (univ.filter fun c => (c : ℕ) ∈ U) ++
        [(x.1, decide (w.length ∈ U) ^^ x.2)] := by
  refine List.ext_getElem (by simp [BraidWord.flipAt]) fun i h₁ h₂ => ?_
  simp only [BraidWord.flipAt, List.getElem_ofFn, mem_filter, mem_univ, true_and]
  rcases lt_or_ge i w.length with hi | hi
  · simp [List.getElem_append_left, hi]
  · obtain rfl : i = w.length := by simp [BraidWord.flipAt] at h₁; omega
    simp

/-- Positive letters of a word with one orbit, switched at all their subsets, have alternating
sum of values zero beyond the order. -/
theorem sum_closureValue_flipAt {n : ℕ} {v : KnotType → A} (hv : IsVassiliev n v)
    (hm : 0 < m) (w : BraidWord m) (hw : ∀ i j, (toPerm (ofWord w)).SameCycle i j)
    (T : Finset ℕ) (hT : ∀ i ∈ T, ∃ h : i < w.length, (w.get ⟨i, h⟩).2 = true)
    (hn : n < T.card) :
    ∑ U ∈ T.powerset, (-1 : ℤ) ^ U.card •
      closureValue v (ofWord (w.flipAt (univ.filter fun c => (c : ℕ) ∈ U))) = 0 := by
  classical
  have hone : w.closureDiagram.numComponents = 1 := by
    rw [BraidWord.numComponents_closureDiagram, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Quotient.inductionOn₂ a b fun i j => Quotient.sound (hw i j)⟩,
      ⟨Quotient.mk _ ⟨0, hm⟩⟩⟩
  have hp := w.isProjectionOf_closedLink
  let K : Knot := ⟨w.closedLink,
    (LinkDiagram.Represents.numComponents_eq ⟨_, Link.isIsotopic_refl _, hp⟩).symm.trans hone⟩
  let T' : Finset (Fin w.closureDiagram.numCrossings) :=
    univ.filter fun c => (c : ℕ) ∈ T
  have hmap : T'.map Fin.valEmbedding = T := by
    ext i
    simp only [T', mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    exact ⟨fun ⟨c, hc, e⟩ => e ▸ hc, fun hi => ⟨⟨i, (hT i hi).1⟩, hi, rfl⟩⟩
  have hcard : T'.card = T.card := by rw [← card_map Fin.valEmbedding, hmap]
  obtain ⟨K', hproj, hsum⟩ := hv.exists_alternatingSum_switchSet (K := K) hp T'
    (fun c hc => (hT c (mem_filter.1 hc).2).2) (by rw [hcard]; exact_mod_cast hn)
  refine Eq.trans (Eq.symm ?_) hsum
  refine sum_nbij (fun U => U.map Fin.valEmbedding) (fun U hU => ?_)
    (fun U _ V _ h => map_injective _ h) (fun U hU => ?_) fun U hU => ?_
  · rw [mem_powerset] at hU ⊢
    exact hmap ▸ map_subset_map.2 hU
  · have hU' : U ⊆ T'.map Fin.valEmbedding := hmap.symm ▸ mem_powerset.1 hU
    refine ⟨T'.filter fun c => (c : ℕ) ∈ U, mem_powerset.2 (filter_subset _ _), ?_⟩
    ext i
    simp only [mem_map, mem_filter, Fin.valEmbedding_apply]
    exact ⟨by rintro ⟨c, ⟨-, hc⟩, rfl⟩; exact hc, fun hi => by
      obtain ⟨c, hc, rfl⟩ := mem_map.1 (hU' hi)
      exact ⟨c, ⟨hc, hi⟩, rfl⟩⟩
  · rw [card_map]
    refine congrArg _ (closureValue_eq v ⟨_, rfl, LinkDiagram.Represents.of_isIso
      ⟨_, Link.isIsotopic_refl _, hproj U hU⟩ ?_⟩).symm
    rw [show (univ.filter fun c : Fin w.length => (c : ℕ) ∈ U.map Fin.valEmbedding) =
      (U : Finset (Fin w.length)) by
        ext c
        simp only [mem_filter, mem_univ, true_and, mem_map, Fin.valEmbedding_apply]
        exact ⟨fun ⟨a, ha, e⟩ => Fin.ext e ▸ ha, fun h => ⟨c, h, rfl⟩⟩]
    exact w.isIso_closureDiagram_flipAt U

/-- The extension of the closure value to sums of braids. -/
def closureExtend : MonoidAlgebra ℤ (BraidGroup m) →ₗ[ℤ] A :=
  Finsupp.linearCombination ℤ (closureValue v) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

/-- Double points below switchable positive letters count with them. -/
theorem sum_closureExtend_resolution {n : ℕ} {v : KnotType → A} (hv : IsVassiliev n v)
    (hm : 0 < m) : ∀ (u : SingularWord m) (w : BraidWord m) (T : Finset ℕ),
      (∀ i ∈ T, ∃ h : i < w.length, (w.get ⟨i, h⟩).2 = true) →
      (∀ i j, (toPerm (ofWord w) * u.permutation).SameCycle i j) →
      n < T.card + u.doublePoints →
      ∑ U ∈ T.powerset, (-1 : ℤ) ^ U.card • closureExtend v
        (MonoidAlgebra.single (ofWord (w.flipAt (univ.filter fun c => (c : ℕ) ∈ U))) 1 *
          u.resolution ℤ) = 0 := by
  intro u
  induction u with
  | nil =>
    intro w T hT hw hn
    simpa [closureExtend, SingularWord.resolution] using
      sum_closureValue_flipAt hv hm w (by simpa [SingularWord.permutation] using hw) T hT
        (by simpa [SingularWord.doublePoints] using hn)
  | cons l u ih =>
    intro w T hT hw hn
    obtain ⟨i, d⟩ := l
    have hperm : ∀ s : Bool, toPerm (ofWord (w ++ [(i, s)])) * SingularWord.permutation u =
        toPerm (ofWord w) * SingularWord.permutation ((i, d) :: u) := fun s => by
      cases s <;> simp [ofWord_append, ofWord_cons, SingularWord.permutation, mul_assoc,
        Equiv.swap_inv]
    have hT' : ∀ (s : Bool), ∀ j ∈ T, ∃ h : j < (w ++ [(i, s)]).length,
        ((w ++ [(i, s)]).get ⟨j, h⟩).2 = true := fun s j hj => by
      obtain ⟨h, hs⟩ := hT j hj
      exact ⟨by simp; omega, by simpa [List.getElem_append_left, h] using hs⟩
    have fresh : ∀ U ∈ T.powerset, w.length ∉ U := fun U hU hm =>
      absurd (hT _ (mem_powerset.1 hU hm)).1 (lt_irrefl _)
    cases d with
    | some s =>
      refine Eq.trans ?_ (ih (w ++ [(i, s)]) T (hT' s) (fun a b => by rw [hperm]; exact hw a b)
        (by simpa [SingularWord.doublePoints] using hn))
      refine sum_congr rfl fun U hU => congrArg _ (congrArg _ ?_)
      simp only [flipAt_append_singleton, fresh U hU, decide_false, Bool.false_xor]
      rw [ofWord_append, SingularWord.resolution, List.map_cons, List.prod_cons,
        ← SingularWord.resolution, ← mul_assoc]
      cases s <;> simp [SingularWord.letterResolution, MonoidAlgebra.single_mul_single]
    | none =>
      have hnot : w.length ∉ T := fun hm => absurd (hT _ hm).1 (lt_irrefl _)
      have h := ih (w ++ [(i, true)]) (insert w.length T) (fun j hj => by
        rcases mem_insert.1 hj with rfl | hj
        · exact ⟨by simp, by simp⟩
        · exact hT' _ j hj) (fun a b => by rw [hperm]; exact hw a b) (by
        simp [card_insert_of_notMem hnot, SingularWord.doublePoints] at hn ⊢; omega)
      rw [sum_powerset_insert hnot, ← sum_add_distrib] at h
      refine Eq.trans (sum_congr rfl fun U hU => ?_) h
      have e : (univ.filter fun c : Fin w.length => (c : ℕ) ∈ insert w.length U) =
          univ.filter fun c : Fin w.length => (c : ℕ) ∈ U :=
        filter_congr fun c _ => by simp [c.isLt.ne]
      simp only [flipAt_append_singleton, fresh U hU, decide_false, Bool.false_xor, e,
        mem_insert_self, decide_true, Bool.true_xor, Bool.not_true,
        card_insert_of_notMem (fresh U hU)]
      rw [ofWord_append, ofWord_append, SingularWord.resolution, List.map_cons, List.prod_cons,
        ← SingularWord.resolution, SingularWord.letterResolution, sub_mul, mul_sub,
        map_sub, ← mul_assoc, ← mul_assoc, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, one_mul, smul_sub, pow_succ]
      simp [ofWord_cons, sub_eq_add_neg, neg_smul]

/-- An invariant of order at most `n` vanishes on the resolution of a singular braid that closes
into one circle and has more than `n` double points. -/
theorem linearCombination_closureValue_resolution {n : ℕ} {v : KnotType → A}
    (hv : IsVassiliev n v) (u : SingularWord m)
    (hu : ∀ i j, u.permutation.SameCycle i j) (hn : n < u.doublePoints) :
    Finsupp.linearCombination ℤ (closureValue v) (u.resolution ℤ).coeff = 0 := by
  have hm : 0 < m := by
    cases u with
    | nil => simp [SingularWord.doublePoints] at hn
    | cons l u => have := l.1.isLt; omega
  have h := sum_closureExtend_resolution hv hm u [] ∅ (by simp) (by simpa using hu)
    (by simpa using hn)
  simpa [closureExtend, BraidWord.flipAt, ← MonoidAlgebra.one_def] using h

end BraidGroup

end Canon

end
