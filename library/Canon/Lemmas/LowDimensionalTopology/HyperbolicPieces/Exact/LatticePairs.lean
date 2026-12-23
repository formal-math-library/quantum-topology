/-
Certified complete lists of isomorphisms of two exact lattices.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.SizeBounds
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.WordGaps
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeIsos

/-!
# Pairs of short tuples

For every pair of tuples of short words, one for the generators of each group, a reason is given:
the pair is an isomorphism with derivations, or a parity differs, or a word that any isomorphism
of these images kills has a positive gap on one of the two sides.  The pairs of the first sort
then are all isomorphisms that keep the even subgroups, up to inner automorphisms.

## Main definitions

* `LowDimensionalTopology.Exact.tuplePairs`, `LowDimensionalTopology.Exact.PairReason`,
  `LowDimensionalTopology.Exact.pairTest`, `LowDimensionalTopology.Exact.targetGaps`,
  `LowDimensionalTopology.Exact.sourceGaps`, `LowDimensionalTopology.Exact.members`.

## Main results

* `LowDimensionalTopology.Exact.exists_isos_of_pairTest`: soundness.
* `LowDimensionalTopology.Exact.exists_pairTest`: reasons exist.
* `LowDimensionalTopology.Exact.primrec_pairTest`.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel NormalSurfaces.Conjugacy
open LowDimensionalTopology.AffineGluing (selections mem_selections)
open FreeGroup (mk invRev)

noncomputable section

namespace LowDimensionalTopology.Exact

/-- A tuple for the generators of each group, with entries in the lists. -/
def tuplePairs (m n : ℕ) (T S : List GenWord) : List (List GenWord × List GenWord) :=
  (selections (List.replicate m T)).flatMap fun t =>
    (selections (List.replicate n S)).map fun u => (t, u)

/-- A sort with two numbers, and derivations in both directions. -/
abbrev PairReason : Type :=
  (ℕ × ℕ × ℕ) × (List Derivation × List Derivation) × List Derivation × List Derivation

/-- The reason of the pair with the number. -/
def reasonAt (rs : List PairReason) (i : ℕ) : PairReason :=
  rs.getD i ((0, 0, 0), ([], []), [], [])

/-- The certificate of an isomorphism of a pair with derivations. -/
def pairCert (p : List GenWord × List GenWord) (r : PairReason) : IsoCert :=
  (((p.1, r.2.1.1), r.2.1.2), ((p.2, r.2.2.1), r.2.2.2))

/-- The images have the parities of the generators. -/
def parityMatch (s s' : List Bool) (n : ℕ) (t : List GenWord) : Bool :=
  (List.range n).all fun k => wordParity s' (t.getD k []) == s.getD k false

/-- The part of a reason that needs no numbers. -/
def pairCheck (P Q : Presentation) (s s' : List Bool) (p : List GenWord × List GenWord)
    (r : PairReason) : Bool :=
  bif r.1.1 == 0 then parityMatch s s' P.1 p.1 && isoTest P Q (pairCert p r)
  else bif r.1.1 == 1 then !parityMatch s s' P.1 p.1 else true

/-- The words of the second group that are trivial when the pair gives an isomorphism. -/
def killedWords (P Q : Presentation) (p : List GenWord × List GenWord) : List GenWord :=
  P.2.map (substitute p.1) ++
    (List.range Q.1).map fun k => substitute p.1 (p.2.getD k []) ++ [(k, false)]

/-- All pairs pass. -/
def pairTest (P Q : Presentation) (s s' : List Bool) (T S : List GenWord)
    (rs : List PairReason) : Bool :=
  (List.range (tuplePairs P.1 Q.1 T S).length).all fun i =>
    pairCheck P Q s s' ((tuplePairs P.1 Q.1 T S).getD i ([], []))
      (reasonAt rs i)

/-- The gaps that are claimed in the second group. -/
def targetGaps (P Q : Presentation) (Ms' : List Mat) (T S : List GenWord)
    (rs : List PairReason) : List Num :=
  (List.range (tuplePairs P.1 Q.1 T S).length).flatMap fun i =>
    bif (reasonAt rs i).1.1 == 2 then
      [wordGap Q Ms'
        ((killedWords P Q ((tuplePairs P.1 Q.1 T S).getD i ([], []))).getD
          (reasonAt rs i).1.2.1 [])
        (reasonAt rs i).1.2.2]
    else []

/-- The gaps that are claimed in the first group. -/
def sourceGaps (P Q : Presentation) (Ms : List Mat) (T S : List GenWord)
    (rs : List PairReason) : List Num :=
  (List.range (tuplePairs P.1 Q.1 T S).length).flatMap fun i =>
    bif decide (2 < (reasonAt rs i).1.1) then
      [wordGap P Ms
        ((killedWords Q P ((tuplePairs P.1 Q.1 T S).getD i ([], [])).swap).getD
          (reasonAt rs i).1.2.1 [])
        (reasonAt rs i).1.2.2]
    else []

/-- The pairs that are isomorphisms. -/
def members (P Q : Presentation) (T S : List GenWord) (rs : List PairReason) :
    List (List GenWord × List GenWord) :=
  (List.range (tuplePairs P.1 Q.1 T S).length).flatMap fun i =>
    bif (reasonAt rs i).1.1 == 0 then
      [(tuplePairs P.1 Q.1 T S).getD i ([], [])] else []

variable {P Q : Presentation}

/-- The pairs of tuples. -/
theorem mem_tuplePairs {m n : ℕ} {T S : List GenWord} {p : List GenWord × List GenWord} :
    p ∈ tuplePairs m n T S ↔ (p.1.length = m ∧ ∀ w ∈ p.1, w ∈ T) ∧
      p.2.length = n ∧ ∀ w ∈ p.2, w ∈ S := by
  have hsel : ∀ (m : ℕ) (T t : List GenWord),
      t ∈ selections (List.replicate m T) ↔ t.length = m ∧ ∀ w ∈ t, w ∈ T := by
    intro m T t
    rw [mem_selections, List.forall₂_iff_get]
    constructor
    · rintro ⟨hlen, hget⟩
      refine ⟨by simpa using hlen, fun w hw => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      simpa using hget i hi (hlen ▸ hi)
    · rintro ⟨hlen, hmem⟩
      exact ⟨by simpa using hlen, fun i hi _ => by simpa using hmem _ (List.getElem_mem hi)⟩
  simp only [tuplePairs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨t, ht, u, hu, rfl⟩
    exact ⟨(hsel _ _ _).1 ht, (hsel _ _ _).1 hu⟩
  · rintro ⟨ht, hu⟩
    exact ⟨_, (hsel _ _ _).2 ht, _, (hsel _ _ _).2 hu, rfl⟩

/-- A homomorphism with the images on the generators substitutes them in every word. -/
theorem map_listedVal_of_images {t : List GenWord} (ht : t.length ≤ P.1)
    (φ : listedGroup P →* listedGroup Q)
    (h : ∀ k < P.1, φ (listedVal P [(k, true)]) = listedVal Q (t.getD k [])) (w : GenWord) :
    φ (listedVal P w) = listedVal Q (substitute t w) := by
  rw [listedVal_substitute]
  refine DFunLike.congr_fun
    (FreeGroup.ext_hom (φ.comp (PresentedGroup.mk (relations P))) _ fun k => ?_) (mk w)
  rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  rcases lt_or_ge k P.1 with hk | hk
  · exact h k hk
  · rw [List.getD_eq_default _ _ (ht.trans hk), listedVal_nil]
    exact (congrArg φ (listedVal_of_le hk)).trans (map_one φ)

/-- Substituting words of the parities of the generators keeps parities. -/
theorem wordParity_substitute {s s' : List Bool} {t : List GenWord} {n : ℕ}
    (hs : s.length ≤ n) (ht : t.length ≤ n) (h : parityMatch s s' n t = true) (w : GenWord) :
    wordParity s' (substitute t w) = wordParity s w := by
  have hk : ∀ k, wordParity s' (t.getD k []) = s.getD k false := fun k => by
    rcases lt_or_ge k n with hk | hk
    · simpa using List.all_eq_true.1 h k (List.mem_range.2 hk)
    · rw [List.getD_eq_default _ _ (ht.trans hk), List.getD_eq_default _ _ (hs.trans hk)]
      rfl
  have hinv : ∀ u, wordParity s' (invRev u) = wordParity s' u := fun u => by
    induction u with
    | nil => rfl
    | cons p u ih =>
      rw [show invRev (p :: u) = invRev u ++ [(p.1, !p.2)] by simp [invRev], wordParity_append, ih,
        show wordParity s' (p :: u) = xor (s'.getD p.1 false) (wordParity s' u) from rfl,
        show wordParity s' [(p.1, !p.2)] = xor (s'.getD p.1 false) false from rfl, Bool.xor_false,
        Bool.xor_comm]
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [show substitute t (p :: w) = (bif p.2 then t.getD p.1 [] else invRev (t.getD p.1 [])) ++
      substitute t w from List.flatMap_cons, wordParity_append, ih,
      show wordParity s (p :: w) = xor (s.getD p.1 false) (wordParity s w) from rfl]
    obtain ⟨k, _ | _⟩ := p <;> simp only [cond_true, cond_false, hinv, hk]

variable {s s' : List Bool} {K : Subgroup (listedGroup P)} {K' : Subgroup (listedGroup Q)}
  {θ θ' : ℝ} {Ms Ms' : List Mat} {ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
  {ρ' : listedGroup Q →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}

/-- An isomorphism that keeps the parities of the generators keeps the even subgroups. -/
theorem map_eq_of_parityMatch (hs : s.length ≤ P.1)
    (hK : ∀ w, listedVal P w ∈ K ↔ wordParity s w = false)
    (hK' : ∀ w, listedVal Q w ∈ K' ↔ wordParity s' w = false) {t : List GenWord}
    (ht : t.length ≤ P.1) (h : parityMatch s s' P.1 t = true)
    (e : listedGroup P ≃* listedGroup Q)
    (he : ∀ w, e (listedVal P w) = listedVal Q (substitute t w)) :
    K.map e.toMonoidHom = K' := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨w, rfl⟩ := exists_listedVal_eq x
  show e.toMonoidHom (listedVal P w) ∈ _ ↔ e (listedVal P w) ∈ K'
  rw [Subgroup.mem_map_iff_mem (f := e.toMonoidHom) e.injective, he, hK, hK',
    wordParity_substitute hs ht h]

/-- The killed words are trivial. -/
theorem eq_one_of_mem_killedWords {p : List GenWord × List GenWord}
    (φ : listedGroup P →* listedGroup Q)
    (ψ : listedGroup Q →* listedGroup P) (hφψ : ∀ y, φ (ψ y) = y)
    (hφ : ∀ w, φ (listedVal P w) = listedVal Q (substitute p.1 w))
    (hψ : ∀ k < Q.1, ψ (listedVal Q [(k, true)]) = listedVal P (p.2.getD k [])) {w : GenWord}
    (hw : w ∈ killedWords P Q p) : listedVal Q w = 1 := by
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
    rw [← hφ, listedVal_relator hr, map_one]
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
    rw [listedVal_append, listedVal_neg, ← hφ, ← hψ k (List.mem_range.1 hk), hφψ, mul_inv_cancel]

/-- **Soundness: the members are all isomorphisms with short images that keep parities.** -/
theorem exists_isos_of_pairTest (hs : s.length ≤ P.1)
    (hK : ∀ w, listedVal P w ∈ K ↔ wordParity s w = false)
    (hK' : ∀ w, listedVal Q w ∈ K' ↔ wordParity s' w = false)
    (h : Realizes θ P Ms ρ) (h' : Realizes θ' Q Ms' ρ') {T S : List GenWord}
    {rs : List PairReason} (htest : pairTest P Q s s' T S rs = true)
    (hsrc : ∀ x ∈ sourceGaps P Q Ms T S rs, 0 < numVal θ x)
    (htgt : ∀ x ∈ targetGaps P Q Ms' T S rs, 0 < numVal θ' x) :
    ∃ e : Fin (members P Q T S rs).length → listedGroup P ≃* listedGroup Q,
      (∀ k, K.map (e k).toMonoidHom = K') ∧
      (∀ k w, e k (listedVal P w) = listedVal Q (substitute ((members P Q T S rs)[k]).1 w)) ∧
      ∀ φ : listedGroup P ≃* listedGroup Q, K.map φ.toMonoidHom = K' →
        (∀ x ∈ genSet P, φ x ∈ valueSet Q T) → (∀ y ∈ genSet Q, φ.symm y ∈ valueSet P S) →
          ∃ k, ∀ x ∈ genSet P, e k x = φ x := by
  simp only [pairTest, List.all_eq_true, List.mem_range] at htest
  have hmem : ∀ p ∈ members P Q T S rs, (p.1.length = P.1 ∧ parityMatch s s' P.1 p.1 = true) ∧
      ∃ e : listedGroup P ≃* listedGroup Q,
        ∀ w, e (listedVal P w) = listedVal Q (substitute p.1 w) := by
    intro p hp
    obtain ⟨i, hi, hp⟩ := List.mem_flatMap.1 hp
    rw [List.mem_range] at hi
    have ht := htest i hi
    rcases hk : (reasonAt rs i).1.1 == 0 with _ | _
    · rw [hk, cond_false] at hp
      exact absurd hp List.not_mem_nil
    rw [hk, cond_true, List.mem_singleton] at hp
    subst hp
    rw [pairCheck, hk, cond_true, Bool.and_eq_true] at ht
    refine ⟨⟨?_, ht.1⟩, exists_mulEquiv_of_isoTest ht.2⟩
    rw [List.getD_eq_getElem _ _ hi]
    exact (mem_tuplePairs.1 (List.getElem_mem hi)).1.1
  choose e he using fun k : Fin (members P Q T S rs).length =>
    (hmem _ (List.getElem_mem k.2)).2
  refine ⟨e, fun k => map_eq_of_parityMatch hs hK hK'
    (hmem _ (List.getElem_mem k.2)).1.1.le (hmem _ (List.getElem_mem k.2)).1.2 _ (he k), he,
    fun φ hKφ hT hS => ?_⟩
  have himg : ∀ k : Fin P.1, ∃ w ∈ T, listedVal Q w = φ (listedVal P [((k : ℕ), true)]) :=
    fun k => mem_valueSet.1 (hT _ (mem_valueSet.2
      ⟨_, List.mem_map.2 ⟨(k : ℕ), List.mem_range.2 k.2, rfl⟩, rfl⟩))
  have himg' : ∀ k : Fin Q.1, ∃ w ∈ S, listedVal P w = φ.symm (listedVal Q [((k : ℕ), true)]) :=
    fun k => mem_valueSet.1 (hS _ (mem_valueSet.2
      ⟨_, List.mem_map.2 ⟨(k : ℕ), List.mem_range.2 k.2, rfl⟩, rfl⟩))
  choose t htT htv using himg
  choose u huS huv using himg'
  have hp : (List.ofFn t, List.ofFn u) ∈ tuplePairs P.1 Q.1 T S :=
    mem_tuplePairs.2 ⟨⟨by simp, fun w hw => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hw; exact htT k⟩, by simp, fun w hw => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hw; exact huS k⟩
  obtain ⟨i, hi, hip⟩ := List.getElem_of_mem hp
  have hφ : ∀ w, φ.toMonoidHom (listedVal P w) = listedVal Q (substitute (List.ofFn t) w) :=
    map_listedVal_of_images (by simp) _ fun k hk => by
      rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn, htv]
      rfl
  have hψ : ∀ w, φ.symm.toMonoidHom (listedVal Q w) = listedVal P (substitute (List.ofFn u) w) :=
    map_listedVal_of_images (by simp) _ fun k hk => by
      rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn, huv]
      rfl
  have hψ1 : ∀ k < Q.1, φ.symm.toMonoidHom (listedVal Q [(k, true)]) =
      listedVal P ((List.ofFn u).getD k []) := fun k _ => by
    rw [hψ, listedVal_substitute_single]
  have hφ1 : ∀ k < P.1, φ.toMonoidHom (listedVal P [(k, true)]) =
      listedVal Q ((List.ofFn t).getD k []) := fun k _ => by
    rw [hφ, listedVal_substitute_single]
  have hpi : (tuplePairs P.1 Q.1 T S).getD i ([], []) = (List.ofFn t, List.ofFn u) := by
    rw [List.getD_eq_getElem _ _ hi, hip]
  have hpar : parityMatch s s' P.1 (List.ofFn t) = true := by
    simp only [parityMatch, List.all_eq_true, List.mem_range, beq_iff_eq]
    intro k hk
    have hiff : listedVal Q ((List.ofFn t).getD k []) ∈ K' ↔ listedVal P [(k, true)] ∈ K := by
      rw [← hφ1 k hk, ← hKφ]
      exact Subgroup.mem_map_iff_mem φ.injective
    rw [hK, hK'] at hiff
    rw [show wordParity s [(k, true)] = xor (s.getD k false) false from rfl,
      Bool.xor_false] at hiff
    revert hiff
    cases wordParity s' ((List.ofFn t).getD k []) <;> cases s.getD k false <;> simp
  have hcheck := htest i hi
  rw [hpi] at hcheck
  set r := reasonAt rs i with hr
  rcases lt_trichotomy r.1.1 1 with hsort | hsort | hsort
  · have h0 : (r.1.1 == 0) = true := by simp; omega
    have hmem' : (List.ofFn t, List.ofFn u) ∈ members P Q T S rs :=
      List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by
        rw [← hr, h0, cond_true, hpi]; exact List.mem_cons_self⟩
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem'
    refine ⟨⟨k, hk⟩, fun x _ => ?_⟩
    obtain ⟨w, rfl⟩ := exists_listedVal_eq x
    have hek := he ⟨k, hk⟩ w
    simp only [hkeq] at hek
    exact hek.trans (hφ w).symm
  · rw [pairCheck, show (r.1.1 == 0) = false by simp [hsort], cond_false,
      show (r.1.1 == 1) = true by simp [hsort], cond_true, hpar] at hcheck
    exact absurd hcheck (by decide)
  · exfalso
    rcases eq_or_lt_of_le (show 2 ≤ r.1.1 by omega) with h2 | h2
    · have hgap := htgt _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by
        rw [← hr, show (r.1.1 == 2) = true by simp [← h2], cond_true, hpi]
        exact List.mem_cons_self⟩)
      refine h'.ne_one_of_wordGap hgap ?_
      rcases lt_or_ge r.1.2.1 (killedWords P Q (List.ofFn t, List.ofFn u)).length with hj | hj
      · rw [List.getD_eq_getElem _ _ hj]
        exact eq_one_of_mem_killedWords φ.toMonoidHom φ.symm.toMonoidHom φ.apply_symm_apply hφ
          hψ1 (List.getElem_mem hj)
      · rw [List.getD_eq_default _ _ hj, listedVal_nil]
    · have hgap := hsrc _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by
        rw [← hr, show decide (2 < r.1.1) = true by simp [h2], cond_true, hpi]
        exact List.mem_cons_self⟩)
      refine h.ne_one_of_wordGap hgap ?_
      simp only [Prod.swap]
      rcases lt_or_ge r.1.2.1 (killedWords Q P (List.ofFn u, List.ofFn t)).length with hj | hj
      · rw [List.getD_eq_getElem _ _ hj]
        exact eq_one_of_mem_killedWords φ.symm.toMonoidHom φ.toMonoidHom φ.symm_apply_apply hψ
          hφ1 (List.getElem_mem hj)
      · rw [List.getD_eq_default _ _ hj, listedVal_nil]

/-- **Reasons exist for faithful representations.** -/
theorem exists_pairTest (h : Realizes θ P Ms ρ) (h' : Realizes θ' Q Ms' ρ')
    (hρ : Function.Injective ρ) (hρ' : Function.Injective ρ') (T S : List GenWord) :
    ∃ rs, pairTest P Q s s' T S rs = true ∧
      (∀ x ∈ sourceGaps P Q Ms T S rs, 0 < numVal θ x) ∧
        ∀ x ∈ targetGaps P Q Ms' T S rs, 0 < numVal θ' x := by
  classical
  set L := tuplePairs P.1 Q.1 T S with hL
  have hone : ∀ i : Fin L.length, ∃ r : PairReason, pairCheck P Q s s' L[i] r = true ∧
      (r.1.1 = 2 → 0 < numVal θ' (wordGap Q Ms' ((killedWords P Q L[i]).getD r.1.2.1 []) r.1.2.2)) ∧
      (2 < r.1.1 →
        0 < numVal θ (wordGap P Ms ((killedWords Q P L[i].swap).getD r.1.2.1 []) r.1.2.2)) := by
    intro i
    obtain ⟨⟨hlt, -⟩, hlu, -⟩ := mem_tuplePairs.1 (List.getElem_mem (l := L) i.2)
    cases hpar : parityMatch s s' P.1 L[i].1
    · refine ⟨((1, 0, 0), ([], []), [], []), ?_, by simp, by simp⟩
      show (bif (1 : ℕ) == 0 then _ else bif (1 : ℕ) == 1 then !parityMatch s s' P.1 L[i].1
        else true) = true
      rw [hpar]
      rfl
    by_cases hT : ∀ w ∈ killedWords P Q L[i], listedVal Q w = 1
    swap
    · push Not at hT
      obtain ⟨w, hw, hne⟩ := hT
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨c, hc⟩ := h'.exists_wordGap_pos hρ' hne
      exact ⟨((2, j, c), ([], []), [], []), rfl,
        fun _ => by rw [List.getD_eq_getElem _ _ hj]; exact hc, by simp⟩
    by_cases hS : ∀ w ∈ killedWords Q P L[i].swap, listedVal P w = 1
    swap
    · push Not at hS
      obtain ⟨w, hw, hne⟩ := hS
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨c, hc⟩ := h.exists_wordGap_pos hρ hne
      exact ⟨((3, j, c), ([], []), [], []), rfl, by simp,
        fun _ => by rw [List.getD_eq_getElem _ _ hj]; exact hc⟩
    obtain ⟨φ, hφ⟩ := exists_hom_of_images (P := P) (Q := Q) L[i].1 hlt.le fun r hr =>
      hT _ (List.mem_append_left _ (List.mem_map_of_mem hr))
    obtain ⟨ψ, hψ⟩ := exists_hom_of_images (P := Q) (Q := P) L[i].2 hlu.le fun r hr =>
      hS _ (List.mem_append_left _ (List.mem_map_of_mem hr))
    obtain ⟨df, hdf⟩ := exists_homTest hlt.le hφ
    obtain ⟨dg, hdg⟩ := exists_homTest hlu.le hψ
    obtain ⟨d₁, hd₁⟩ := exists_list_certificates (n := P.1)
      (p := fun k d => isTrivialWord P (substitute L[i].2 (L[i].1.getD k []) ++ [(k, false)]) d) []
      fun k hk => exists_isTrivialWord
        (hS _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hk))))
    obtain ⟨d₂, hd₂⟩ := exists_list_certificates (n := Q.1)
      (p := fun k d => isTrivialWord Q (substitute L[i].1 (L[i].2.getD k []) ++ [(k, false)]) d) []
      fun k hk => exists_isTrivialWord
        (hT _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hk))))
    refine ⟨((0, 0, 0), (df, d₁), dg, d₂), ?_, by simp, by simp⟩
    show (parityMatch s s' P.1 L[i].1 &&
      isoTest P Q (pairCert L[i] ((0, 0, 0), (df, d₁), dg, d₂))) = true
    rw [Fin.getElem_fin] at hpar hd₁ hd₂ ⊢
    simp only [hpar, isoTest, pairCert, hdf, hdg, inverseTest, hd₁, hd₂, Bool.and_self]
  choose r hr hr2 hr3 using hone
  have hget : ∀ i (hi : i < L.length),
      reasonAt (List.ofFn r) i = r ⟨i, hi⟩ := fun i hi => by
    rw [reasonAt, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  refine ⟨List.ofFn r, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [pairTest, ← hL, List.all_eq_true, List.mem_range]
    intro i hi
    rw [hget i hi, List.getD_eq_getElem _ _ hi]
    exact hr ⟨i, hi⟩
  · simp only [sourceGaps, ← hL, List.mem_flatMap, List.mem_range] at hx
    obtain ⟨i, hi, hx⟩ := hx
    rw [hget i hi, List.getD_eq_getElem _ _ hi] at hx
    cases hd : decide (2 < (r ⟨i, hi⟩).1.1) with
    | false => simp [hd] at hx
    | true =>
      rw [hd, cond_true, List.mem_singleton] at hx
      subst hx
      exact hr3 ⟨i, hi⟩ (of_decide_eq_true hd)
  · simp only [targetGaps, ← hL, List.mem_flatMap, List.mem_range] at hx
    obtain ⟨i, hi, hx⟩ := hx
    rw [hget i hi, List.getD_eq_getElem _ _ hi] at hx
    cases hd : (r ⟨i, hi⟩).1.1 == 2 with
    | false => simp [hd] at hx
    | true =>
      rw [hd, cond_true, List.mem_singleton] at hx
      subst hx
      exact hr2 ⟨i, hi⟩ (beq_iff_eq.1 hd)

section Computability

open Primrec

-- The types of the intermediate tuples are long products.
set_option synthInstance.maxSize 2048

/-- The tuples are primitive recursive. -/
theorem primrec_tuplePairs :
    Primrec fun z : (ℕ × ℕ) × List GenWord × List GenWord =>
        tuplePairs z.1.1 z.1.2 z.2.1 z.2.2 := by
  have hrep' : Primrec fun z : ℕ × List GenWord => List.replicate z.1 z.2 :=
    (list_map (list_range.comp fst) (snd.comp fst).to₂).of_eq fun z => by simp
  have hrep : Primrec₂ fun (n : ℕ) (l : List GenWord) => List.replicate n l := hrep'.to₂
  exact list_flatMap (GraphSystems.primrec_selections.comp
      (hrep.comp (fst.comp fst) (fst.comp snd)))
    (list_map (GraphSystems.primrec_selections.comp
        (hrep.comp (snd.comp (fst.comp fst)) (snd.comp (snd.comp fst))))
      (Primrec.pair (snd.comp fst) snd).to₂).to₂

/-- The reason of a pair is primitive recursive. -/
theorem primrec_reasonAt : Primrec₂ reasonAt :=
  list_getD ((0, 0, 0), ([], []), [], [])

/-- The killed words are primitive recursive. -/
theorem primrec_killedWords :
    Primrec fun z : (Presentation × Presentation) × List GenWord × List GenWord =>
      killedWords z.1.1 z.1.2 z.2 :=
  list_append.comp
    (list_map (snd.comp (fst.comp fst))
      (primrec_substitute.comp (fst.comp (snd.comp fst)) snd).to₂)
    (list_map (list_range.comp (fst.comp (snd.comp fst)))
      (list_append.comp
        (primrec_substitute.comp (fst.comp (snd.comp fst))
          ((list_getD []).comp (snd.comp (snd.comp fst)) snd))
        (list_cons.comp (Primrec.pair snd (Primrec.const false)) (Primrec.const []))).to₂)

/-- Matching parities are primitive recursive. -/
theorem primrec_parityMatch :
    Primrec fun z : (List Bool × List Bool) × ℕ × List GenWord =>
      parityMatch z.1.1 z.1.2 z.2.1 z.2.2 :=
  primrec_all_range (fst.comp snd)
    (Primrec.beq.comp
      (primrec_wordParity.comp (snd.comp (fst.comp fst))
        ((list_getD []).comp (snd.comp (snd.comp fst)) snd))
      ((list_getD false).comp (fst.comp (fst.comp fst)) snd)).to₂

/-- The pairs of two groups are primitive recursive. -/
theorem primrec_pairsOf :
    Primrec fun z : (Presentation × Presentation) × List GenWord × List GenWord =>
      tuplePairs z.1.1.1 z.1.2.1 z.2.1 z.2.2 :=
  (primrec_tuplePairs.comp (Primrec.pair
    (Primrec.pair (fst.comp (fst.comp fst)) (fst.comp (snd.comp fst))) snd)).of_eq fun _ => rfl

/-- The part of a reason without numbers is primitive recursive. -/
theorem primrec_pairCheck :
    Primrec fun z : ((Presentation × Presentation) × List Bool × List Bool) ×
        (List GenWord × List GenWord) × PairReason =>
      pairCheck z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2.1 z.2.2 := by
  have hm : Primrec fun z : ((Presentation × Presentation) × List Bool × List Bool) ×
      (List GenWord × List GenWord) × PairReason =>
        parityMatch z.1.2.1 z.1.2.2 z.1.1.1.1 z.2.1.1 :=
    (primrec_parityMatch.comp (Primrec.pair (snd.comp fst)
      (Primrec.pair (fst.comp (fst.comp (fst.comp fst))) (fst.comp (fst.comp snd))))).of_eq
      fun _ => rfl
  have hc : Primrec fun z : ((Presentation × Presentation) × List Bool × List Bool) ×
      (List GenWord × List GenWord) × PairReason => pairCert z.2.1 z.2.2 :=
    Primrec.pair
      (Primrec.pair
        (Primrec.pair (fst.comp (fst.comp snd)) (fst.comp (fst.comp (snd.comp (snd.comp snd)))))
        (snd.comp (fst.comp (snd.comp (snd.comp snd)))))
      (Primrec.pair
        (Primrec.pair (snd.comp (fst.comp snd)) (fst.comp (snd.comp (snd.comp (snd.comp snd)))))
        (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
  have hi : Primrec fun z : ((Presentation × Presentation) × List Bool × List Bool) ×
      (List GenWord × List GenWord) × PairReason =>
        isoTest z.1.1.1 z.1.1.2 (pairCert z.2.1 z.2.2) :=
    (primrec_isoTest.comp (Primrec.pair (fst.comp fst) hc)).of_eq fun _ => rfl
  exact Primrec.cond (Primrec.beq.comp (fst.comp (fst.comp (snd.comp snd))) (Primrec.const 0))
    (Primrec.and.comp hm hi)
    (Primrec.cond (Primrec.beq.comp (fst.comp (fst.comp (snd.comp snd))) (Primrec.const 1))
      (Primrec.not.comp hm) (Primrec.const true))

/-- **The test of the pairs is primitive recursive.** -/
theorem primrec_pairTest :
    Primrec fun z : ((Presentation × Presentation) × List Bool × List Bool) ×
        (List GenWord × List GenWord) × List PairReason =>
      pairTest z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2.1.1 z.2.1.2 z.2.2 := by
  have hp : Primrec fun z : ((Presentation × Presentation) × List Bool × List Bool) ×
      (List GenWord × List GenWord) × List PairReason =>
        tuplePairs z.1.1.1.1 z.1.1.2.1 z.2.1.1 z.2.1.2 :=
    (primrec_pairsOf.comp (Primrec.pair (fst.comp fst) (fst.comp snd))).of_eq fun _ => rfl
  have hc : Primrec fun y : (((Presentation × Presentation) × List Bool × List Bool) ×
      (List GenWord × List GenWord) × List PairReason) × ℕ =>
        pairCheck y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2
          ((tuplePairs y.1.1.1.1.1 y.1.1.1.2.1 y.1.2.1.1 y.1.2.1.2).getD y.2 ([], []))
          (reasonAt y.1.2.2 y.2) :=
    (primrec_pairCheck.comp (Primrec.pair (fst.comp fst)
      (Primrec.pair ((list_getD ([], [])).comp (hp.comp fst) snd)
        (primrec_reasonAt.comp (snd.comp (snd.comp fst)) snd)))).of_eq fun _ => rfl
  exact primrec_all_range (list_length.comp hp) hc.to₂

/-- **The members are primitive recursive.** -/
theorem primrec_members :
    Primrec fun z :
        ((Presentation × Presentation) × List GenWord × List GenWord) × List PairReason =>
      members z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2 := by
  have hp := primrec_pairsOf.comp (fst (α := (Presentation × Presentation) × List GenWord ×
    List GenWord) (β := List PairReason))
  exact list_flatMap (list_range.comp (list_length.comp hp))
    (Primrec.cond
      (Primrec.beq.comp (fst.comp (fst.comp (primrec_reasonAt.comp (snd.comp fst) snd)))
        (Primrec.const 0))
      (list_cons.comp ((list_getD ([], [])).comp (hp.comp fst) snd) (Primrec.const []))
      (Primrec.const [])).to₂

/-- **The gaps of the target are primitive recursive.** -/
theorem primrec_targetGaps :
    Primrec fun z : ((Presentation × Presentation) × List Mat) ×
        (List GenWord × List GenWord) × List PairReason =>
      targetGaps z.1.1.1 z.1.1.2 z.1.2 z.2.1.1 z.2.1.2 z.2.2 := by
  have hp : Primrec fun z : ((Presentation × Presentation) × List Mat) ×
      (List GenWord × List GenWord) × List PairReason =>
        tuplePairs z.1.1.1.1 z.1.1.2.1 z.2.1.1 z.2.1.2 :=
    (primrec_pairsOf.comp (Primrec.pair (fst.comp fst) (fst.comp snd))).of_eq fun _ => rfl
  have hr : Primrec fun y : (((Presentation × Presentation) × List Mat) ×
      (List GenWord × List GenWord) × List PairReason) × ℕ => reasonAt y.1.2.2 y.2 :=
    primrec_reasonAt.comp (snd.comp (snd.comp fst)) snd
  have hw : Primrec fun y : (((Presentation × Presentation) × List Mat) ×
      (List GenWord × List GenWord) × List PairReason) × ℕ =>
        killedWords y.1.1.1.1 y.1.1.1.2
          ((tuplePairs y.1.1.1.1.1 y.1.1.1.2.1 y.1.2.1.1 y.1.2.1.2).getD y.2 ([], [])) :=
    (primrec_killedWords.comp (Primrec.pair (fst.comp (fst.comp fst))
      ((list_getD ([], [])).comp (hp.comp fst) snd))).of_eq fun _ => rfl
  have hg : Primrec fun y : (((Presentation × Presentation) × List Mat) ×
      (List GenWord × List GenWord) × List PairReason) × ℕ =>
        wordGap y.1.1.1.2 y.1.1.2
          ((killedWords y.1.1.1.1 y.1.1.1.2
            ((tuplePairs y.1.1.1.1.1 y.1.1.1.2.1 y.1.2.1.1 y.1.2.1.2).getD y.2 ([], []))).getD
              (reasonAt y.1.2.2 y.2).1.2.1 [])
          (reasonAt y.1.2.2 y.2).1.2.2 :=
    (primrec_wordGap.comp (Primrec.pair
      (Primrec.pair (Primrec.pair (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)))
        ((list_getD []).comp hw (fst.comp (snd.comp (fst.comp hr)))))
      (snd.comp (snd.comp (fst.comp hr))))).of_eq fun _ => rfl
  exact list_flatMap (list_range.comp (list_length.comp hp))
    (Primrec.cond (Primrec.beq.comp (fst.comp (fst.comp hr)) (Primrec.const 2))
      (list_cons.comp hg (Primrec.const [])) (Primrec.const [])).to₂

/-- **The gaps of the source are primitive recursive.** -/
theorem primrec_sourceGaps :
    Primrec fun z : ((Presentation × Presentation) × List Mat) ×
        (List GenWord × List GenWord) × List PairReason =>
      sourceGaps z.1.1.1 z.1.1.2 z.1.2 z.2.1.1 z.2.1.2 z.2.2 := by
  have hp : Primrec fun z : ((Presentation × Presentation) × List Mat) ×
      (List GenWord × List GenWord) × List PairReason =>
        tuplePairs z.1.1.1.1 z.1.1.2.1 z.2.1.1 z.2.1.2 :=
    (primrec_pairsOf.comp (Primrec.pair (fst.comp fst) (fst.comp snd))).of_eq fun _ => rfl
  have hr : Primrec fun y : (((Presentation × Presentation) × List Mat) ×
      (List GenWord × List GenWord) × List PairReason) × ℕ => reasonAt y.1.2.2 y.2 :=
    primrec_reasonAt.comp (snd.comp (snd.comp fst)) snd
  have he := (list_getD (([], []) : List GenWord × List GenWord)).comp (hp.comp fst)
    (snd (α := ((Presentation × Presentation) × List Mat) ×
      (List GenWord × List GenWord) × List PairReason) (β := ℕ))
  have hw : Primrec fun y : (((Presentation × Presentation) × List Mat) ×
      (List GenWord × List GenWord) × List PairReason) × ℕ =>
        killedWords y.1.1.1.2 y.1.1.1.1
          ((tuplePairs y.1.1.1.1.1 y.1.1.1.2.1 y.1.2.1.1 y.1.2.1.2).getD y.2 ([], [])).swap :=
    (primrec_killedWords.comp (Primrec.pair
      (Primrec.pair (snd.comp (fst.comp (fst.comp fst))) (fst.comp (fst.comp (fst.comp fst))))
      (Primrec.pair (snd.comp he) (fst.comp he)))).of_eq fun _ => rfl
  have hg : Primrec fun y : (((Presentation × Presentation) × List Mat) ×
      (List GenWord × List GenWord) × List PairReason) × ℕ =>
        wordGap y.1.1.1.1 y.1.1.2
          ((killedWords y.1.1.1.2 y.1.1.1.1
            ((tuplePairs y.1.1.1.1.1 y.1.1.1.2.1 y.1.2.1.1 y.1.2.1.2).getD y.2 ([], [])).swap).getD
              (reasonAt y.1.2.2 y.2).1.2.1 [])
          (reasonAt y.1.2.2 y.2).1.2.2 :=
    (primrec_wordGap.comp (Primrec.pair
      (Primrec.pair (Primrec.pair (fst.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)))
        ((list_getD []).comp hw (fst.comp (snd.comp (fst.comp hr)))))
      (snd.comp (snd.comp (fst.comp hr))))).of_eq fun _ => rfl
  exact list_flatMap (list_range.comp (list_length.comp hp))
    (Primrec.cond (Primrec.nat_lt.comp (Primrec.const 2) (fst.comp (fst.comp hr))).decide
      (list_cons.comp hg (Primrec.const [])) (Primrec.const [])).to₂

end Computability

end LowDimensionalTopology.Exact
