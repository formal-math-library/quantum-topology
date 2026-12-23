import Canon.Lemmas.WKnot.CableMatrix
import Canon.Lemmas.WKnot.CableWord
import Canon.Lemmas.WKnot.WeightSystem
import Canon.Lemmas.WKnot.Multinomial
import Canon.Lemmas.WKnot.WordWeight
import Canon.Lemmas.WKnot.ExpansionTerm
import Canon.WKnot.Expansion
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Fintype.Pi

/-!
# The weight of the expansion of a long Gauss diagram

The weight system applied to the term of degree `m` of the expansion of a diagram, as a sum
over the ways of giving a crossing to each of `m` slots; and the value of the Alexander
polynomial at `e ^ x` as the series of the span matrix, the directions and the signs.
-/

namespace WKnot

open Finset

/-- The rank of a slot among the slots with the same value: the number of earlier slots with
the same value. -/
def slotRank {J : Type*} [DecidableEq J] {m : ℕ} (a : Fin m → J) (c : Fin m) : ℕ :=
  (univ.filter fun c' : Fin m => c' < c ∧ a c' = a c).card

section slotRank

variable {J : Type*} [DecidableEq J] {m : ℕ} (a : Fin m → J)

theorem slotRank_lt_slotRank {c e : Fin m} (h : a c = a e) (hce : c < e) :
    slotRank a c < slotRank a e := by
  unfold slotRank
  refine card_lt_card ⟨fun c' hc' => ?_, fun hsub => ?_⟩
  · rw [mem_filter] at hc' ⊢
    exact ⟨mem_univ _, hc'.2.1.trans hce, hc'.2.2.trans h⟩
  · have hc : c ∈ univ.filter fun c' : Fin m => c' < e ∧ a c' = a e :=
      mem_filter.2 ⟨mem_univ _, hce, h⟩
    have := (mem_filter.1 (hsub hc)).2.1
    exact lt_irrefl _ this

theorem slotRank_lt_iff {c e : Fin m} (h : a c = a e) : slotRank a c < slotRank a e ↔ c < e := by
  refine ⟨fun hlt => ?_, slotRank_lt_slotRank a h⟩
  rcases lt_trichotomy c e with hce | hce | hce
  · exact hce
  · subst hce; exact absurd hlt (lt_irrefl _)
  · exact absurd hlt (lt_asymm (slotRank_lt_slotRank a h.symm hce))

theorem slotRank_injOn {c e : Fin m} (h : a c = a e) (hr : slotRank a c = slotRank a e) :
    c = e := by
  rcases lt_trichotomy c e with hce | hce | hce
  · exact absurd hr (slotRank_lt_slotRank a h hce).ne
  · exact hce
  · exact absurd hr.symm (slotRank_lt_slotRank a h.symm hce).ne

theorem slotRank_lt_card (c : Fin m) :
    slotRank a c < (univ.filter fun c' : Fin m => a c' = a c).card := by
  unfold slotRank
  refine card_lt_card ⟨fun c' hc' => ?_, fun hsub => ?_⟩
  · rw [mem_filter] at hc' ⊢
    exact ⟨mem_univ _, hc'.2.2⟩
  · have hc : c ∈ univ.filter fun c' : Fin m => a c' = a c := mem_filter.2 ⟨mem_univ _, rfl⟩
    exact lt_irrefl _ (mem_filter.1 (hsub hc)).2.1

/-- The slots of a value with their ranks are the initial segment of the natural numbers. -/
theorem image_slotRank (i : J) :
    (univ.filter fun c : Fin m => a c = i).image (slotRank a) =
      range (univ.filter fun c : Fin m => a c = i).card := by
  refine eq_of_subset_of_card_le (fun e he => ?_) ?_
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 he
    have hci : a c = i := (mem_filter.1 hc).2
    rw [mem_range]
    have := slotRank_lt_card a c
    rwa [hci] at this
  · rw [card_range, card_image_of_injOn]
    intro c hc e he hce
    have hci : a c = i := (mem_filter.1 hc).2
    have hei : a e = i := (mem_filter.1 he).2
    exact slotRank_injOn a (hci.trans hei.symm) hce

theorem image_graph_slotRank [Fintype J] :
    (univ.image fun c : Fin m => (a c, slotRank a c)) =
      (univ : Finset J).biUnion fun i =>
        (range (univ.filter fun c => a c = i).card).image fun e => (i, e) := by
  ext p
  simp only [mem_image, mem_univ, true_and, mem_biUnion, mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨a c, slotRank a c, slotRank_lt_card a c, rfl⟩
  · rintro ⟨i, e, he, rfl⟩
    have : e ∈ (univ.filter fun c : Fin m => a c = i).image (slotRank a) := by
      rw [image_slotRank]; exact mem_range.2 he
    obtain ⟨c, hc, rfl⟩ := mem_image.1 this
    exact ⟨c, by rw [(mem_filter.1 hc).2]⟩

end slotRank

namespace LongGaussDiagram

theorem cableMatrix_graph_eq {J : Type*} [DecidableEq J] (T : J → J → ℤ) (d : J → ℤ) {m : ℕ}
    (a : Fin m → J) (c e : Fin m) :
    cableMatrix T d (a c, (c : ℕ)) (a e, (e : ℕ)) =
      cableMatrix T d (a c, slotRank a c) (a e, slotRank a e) := by
  unfold cableMatrix cableSpan
  by_cases hce : c = e
  · subst hce; simp
  · have h1 : ((a c, (c : ℕ)) : J × ℕ) ≠ (a e, (e : ℕ)) := fun h =>
      hce (Fin.ext (Prod.mk.inj h).2)
    have h2 : ((a c, slotRank a c) : J × ℕ) ≠ (a e, slotRank a e) := fun h =>
      hce (slotRank_injOn a (Prod.mk.inj h).1 (Prod.mk.inj h).2)
    rw [if_neg h1, if_neg h2]
    by_cases hae : a c = a e
    · simp only [hae, if_true]
      have h3 : ((e : ℕ) < (c : ℕ)) ↔ slotRank a e < slotRank a c := by
        rw [slotRank_lt_iff a hae.symm]; exact Iff.rfl
      have h4 : ((c : ℕ) < (e : ℕ)) ↔ slotRank a c < slotRank a e := by
        rw [slotRank_lt_iff a hae]; exact Iff.rfl
      simp only [h3, h4]
    · simp only [hae, if_false]

/-- The sum over permutations of the cabled matrix only depends on the order of the copies
of each crossing: the copies `(a c, c)` of the slots may be replaced by the copies
`(i, 0), …, (i, k i - 1)`, where `k i` is the number of slots of the crossing `i`. -/
theorem cycleSum_cableMatrix_graph {J A : Type*} [Fintype J] [DecidableEq J] [CommRing A]
    (T : J → J → ℤ) (d : J → ℤ) (x : ℕ → A) {m : ℕ} (a : Fin m → J) :
    cycleSum x (fun p q => ((cableMatrix T d p q : ℤ) : A))
        (univ.image fun c : Fin m => (a c, (c : ℕ))) =
      cycleSum x (fun p q => ((cableMatrix T d p q : ℤ) : A))
        ((univ : Finset J).biUnion fun i =>
          (range (univ.filter fun c => a c = i).card).image fun e => (i, e)) := by
  rw [← image_graph_slotRank a, cycleSum_image, cycleSum_image]
  · exact cycleSum_congr fun c _ e _ => by rw [cableMatrix_graph_eq]
  · intro c _ e _ h
    exact slotRank_injOn a (Prod.mk.inj h).1 (Prod.mk.inj h).2
  · intro c _ e _ h
    exact Fin.ext (Prod.mk.inj h).2

open ArrowSpace

/-- The term of degree `m` of the expansion of a diagram is the sum over the cablings of its
word of the classes of the cabled words. -/
theorem coe_expansion_apply (K : LongGaussDiagram) (m : ℕ) :
    (K.expansion m : ArrowSpace) = expansionTerm m K.word := by
  unfold LongGaussDiagram.expansion expansionTerm expSum expWeight
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Submodule.coe_smul]
  have hmem : ArrowSpace.of (ArrowDiagram.ofWord (cable k K.word)) ∈ ArrowSpace.degreePart m := by
    have h := ArrowSpace.ofWord_mem_degreePart (valid_flatMap_cableBlock K.valid_word k)
    rw [length_tails_flatMap_cableBlock, ← List.sum_toFinset _ K.valid_word.nodup_tails,
      (Finset.mem_piAntidiag.1 hk).1] at h
    exact h
  rw [ArrowSpace.coe_component_of_mem hmem]
  rfl

/-- The weight of the term of degree `m` of the expansion of a diagram as a sum over the
multiplicities of the arrows. -/
theorem weightSystem_expansion (K : LongGaussDiagram) (m : ℕ) :
    weightSystem (K.expansion m : ArrowSpace) =
      ∑ k ∈ piAntidiag (tails K.word).toFinset m,
        (∏ a ∈ (tails K.word).toFinset, sgn a ^ k a / (k a).factorial) •
          wordWeight (cable k K.word) := by
  rw [coe_expansion_apply]
  unfold expansionTerm expSum expWeight
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, weightSystem_ofWord (valid_flatMap_cableBlock K.valid_word k)]
  rfl

theorem fst_lt_crossings (K : LongGaussDiagram) {a : ℕ × ℤˣ} (ha : a ∈ tails K.word) :
    a.1 < K.crossings := by
  have h : a.1 ∈ (tails K.word).map Prod.fst := List.mem_map.2 ⟨a, ha, rfl⟩
  rw [K.isGaussWord.1] at h
  exact List.mem_range.1 h

theorem sgn_arrowAt (K : LongGaussDiagram) (i : Fin K.crossings) :
    sgn (K.arrowAt i) = (K.sign i : ℚ) := by
  have h := K.sign_fst (K.arrowAt_mem i.2)
  unfold sgn
  rw [← h]
  rfl

/-- A sum over the multiplicities of the arrows of a diagram as a sum over the multiplicities
of its crossings. -/
theorem sum_piAntidiag_tails {M : Type*} [AddCommGroup M] [Module ℚ M] (K : LongGaussDiagram)
    (m : ℕ) (h : (Fin K.crossings → ℕ) → M) :
    ∑ k ∈ piAntidiag (tails K.word).toFinset m,
        (∏ a ∈ (tails K.word).toFinset, sgn a ^ k a / (k a).factorial) •
          h (fun i => k (K.arrowAt i)) =
      ∑ κ ∈ piAntidiag (univ : Finset (Fin K.crossings)) m,
        (∏ i : Fin K.crossings, (K.sign i : ℚ) ^ κ i / (κ i).factorial) • h κ := by
  have hinj : Set.InjOn (fun i : Fin K.crossings => K.arrowAt i)
      ((univ : Finset (Fin K.crossings)) : Set (Fin K.crossings)) :=
    fun i _ j _ e => Fin.ext (K.arrowAt_injective e)
  have hA := K.toFinset_tails_word
  refine Finset.sum_bij' (fun k _ => fun i : Fin K.crossings => k (K.arrowAt i))
    (fun κ _ => fun a => if ha : a ∈ tails K.word then κ ⟨a.1, K.fst_lt_crossings ha⟩ else 0)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_piAntidiag] at hk ⊢
    refine ⟨?_, fun i _ => mem_univ i⟩
    rw [← hk.1, hA, Finset.sum_image hinj]
  · intro κ hκ
    rw [mem_piAntidiag] at hκ ⊢
    refine ⟨?_, fun a ha => ?_⟩
    · rw [hA, Finset.sum_image hinj, ← hκ.1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dif_pos (K.arrowAt_mem i.2)]
      rfl
    · by_contra hna
      exact ha (dif_neg fun h => hna (List.mem_toFinset.2 h))
  · intro k hk
    funext a
    by_cases ha : a ∈ tails K.word
    · simp only [dif_pos ha]
      rw [K.arrowAt_fst ha]
    · simp only [dif_neg ha]
      by_contra hne
      exact ha (List.mem_toFinset.1 ((mem_piAntidiag.1 hk).2 a (Ne.symm hne)))
  · intro κ _
    funext i
    simp only [dif_pos (K.arrowAt_mem i.2)]
    rfl
  · intro k _
    congr 1
    rw [hA, Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [K.sgn_arrowAt i]

/-- `m !` times the weight of the term of degree `m` of the expansion of a diagram. -/
theorem factorial_smul_weightSystem_expansion (K : LongGaussDiagram) (m : ℕ) :
    (m.factorial : ℚ) • weightSystem (K.expansion m : ArrowSpace) =
      ∑ a : Fin m → Fin K.crossings, (∏ c, (K.sign (a c) : ℚ)) •
        cycleSum (fun n => MvPolynomial.X (n - 1))
          (fun p q => ((cableMatrix (fun i j => K.spanMatrix i j)
            (fun i : Fin K.crossings => K.direction i) p q : ℤ) : MvPolynomial ℕ ℚ))
          (univ.image fun c : Fin m => (a c, (c : ℕ))) := by
  obtain ⟨h, hh⟩ : ∃ h : (Fin K.crossings → ℕ) → MvPolynomial ℕ ℚ, h = fun κ =>
      cycleSum (fun n => MvPolynomial.X (n - 1))
        (fun p q => ((cableMatrix (fun i j => K.spanMatrix i j)
          (fun i : Fin K.crossings => K.direction i) p q : ℤ) : MvPolynomial ℕ ℚ))
        ((univ : Finset (Fin K.crossings)).biUnion fun i =>
          (range (κ i)).image fun c => (i, c)) := ⟨_, rfl⟩
  have h1 : weightSystem (K.expansion m : ArrowSpace) =
      ∑ k ∈ piAntidiag (tails K.word).toFinset m,
        (∏ a ∈ (tails K.word).toFinset, sgn a ^ k a / (k a).factorial) •
          h (fun i => k (K.arrowAt i)) := by
    rw [K.weightSystem_expansion]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [K.wordWeight_cable, hh]
  rw [h1, K.sum_piAntidiag_tails m h,
    ← sum_piFinset_eq_sum_piAntidiag (univ : Finset (Fin K.crossings))
      (fun i => (K.sign i : ℚ)) m h, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cycleSum_cableMatrix_graph, hh]

/-- The value of the Alexander polynomial of a diagram at `e ^ x`. -/
theorem eval₂_alexander (K : LongGaussDiagram) :
    LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.isUnit_exp ℚ).unit
        K.alexander =
      alexanderSeries (fun i j => K.spanMatrix i j) (fun i : Fin K.crossings => K.direction i)
        (fun i : Fin K.crossings => K.sign i) := by
  unfold alexander alexanderSeries
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.one_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, map_add, map_sum,
    map_mul, map_sub, eq_intCast]
  congr 1
  · split_ifs <;> simp
  · refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    split_ifs
    · simp [LaurentPolynomial.eval₂_T]
    · simp

end LongGaussDiagram

end WKnot
