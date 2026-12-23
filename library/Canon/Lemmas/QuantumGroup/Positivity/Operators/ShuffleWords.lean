import Canon.Lemmas.QuantumGroup.Positivity.Operators.ShuffleCombinatorics
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Degree
import Canon.Lemmas.QuantumGroup.Positivity.Operators.SplitsSum

/-!
# The words of the shuffles

The colours of a layout at the places form a word.  A shuffle gives each place of the target
layout a part; the word of its middle layout is the low letters followed by the high ones, the
shuffles are the choices of parts with the right numbers of each colour, and the degree of the
product of crossings of a shuffle is the power of `q` of the choice.

* `QuantumGroup.PositivityRoute.Young.bitVector`: the choice of parts of a shuffle.
* `QuantumGroup.PositivityRoute.Young.ofFn_layoutWord_concatLayout`: the middle word.
* `QuantumGroup.PositivityRoute.Young.sum_shuffle`: the sum over shuffles.
* `QuantumGroup.PositivityRoute.Young.crossingShift_shuffle`: the degree.
-/

open Equiv MvPolynomial.Schubert

noncomputable section

namespace QuantumGroup.PositivityRoute.Young

variable {n : ℕ} {J : Type*} [LinearOrder J] {c : Fin (n + 1) → J} {β : Fin (n + 1) → Bool}

/-- The colour at a place. -/
def layoutWord (c : Fin (n + 1) → J) (p : Perm (Fin (n + 1))) (z : Fin (n + 1)) : J := c (p⁻¹ z)

/-- The part of each place for a permutation of the variables. -/
def bitVector (β : Fin (n + 1) → Bool) (p σ : Perm (Fin (n + 1))) (z : Fin (n + 1)) : Bool :=
  β (σ⁻¹ (p⁻¹ z))

/-- Layouts with the same word are equal. -/
theorem IsLayout.ext_of_layoutWord (hc : Monotone c) {p p' : Perm (Fin (n + 1))}
    (hp : IsLayout c p) (hp' : IsLayout c p') (h : layoutWord c p = layoutWord c p') : p = p' := by
  have hu : IsPreserving c (p'⁻¹ * p) := fun x => by
    have h' := congrFun h (p x)
    simp only [layoutWord, Perm.coe_inv, Equiv.symm_apply_apply] at h'
    exact h'.symm
  have h1 : p'⁻¹ * p = 1 := hp.eq_one hc hp' hu (by group)
  exact (inv_mul_eq_one.1 h1).symm

omit [LinearOrder J] in
/-- The word of the middle layout: the low letters, then the high letters. -/
theorem ofFn_layoutWord_concatLayout {p σ : Perm (Fin (n + 1))} (hσ : IsPreserving c σ) :
    List.ofFn (layoutWord c (concatLayout β (p * σ))) =
      selectLetters (layoutWord c p) (bitVector β p σ) false ++
        selectLetters (layoutWord c p) (bitVector β p σ) true := by
  set L := concatLayout β (p * σ) with hL
  have hcol : ∀ z, layoutWord c p z = c ((p * σ)⁻¹ z) := fun z => by
    simp only [layoutWord, mul_inv_rev, Perm.mul_apply]
    exact ((hσ.inv _)).symm
  set lo := (List.finRange (n + 1)).filter fun a => bitVector β p σ a == false with hlo
  set hi := (List.finRange (n + 1)).filter fun a => bitVector β p σ a == true with hhi
  have key : (lo ++ hi).map (fun z => L ((p * σ)⁻¹ z)) = List.finRange (n + 1) := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ?_ (List.pairwise_le_finRange _) ?_
    · rw [List.map_append, List.pairwise_append]
      have hwithin : ∀ x : Bool, (((List.finRange (n + 1)).filter
          fun a => bitVector β p σ a == x).map fun z => L ((p * σ)⁻¹ z)).Pairwise (· ≤ ·) := by
        intro x
        rw [List.pairwise_map, List.pairwise_filter]
        refine (List.pairwise_lt_finRange _).imp fun {a b} hab ha hb => le_of_lt ?_
        rw [hL, concatLayout_lt_iff_of_part_eq]
        · simpa only [apply_inv_apply] using hab
        · simp only [beq_iff_eq, bitVector] at ha hb
          simp only [mul_inv_rev, Perm.mul_apply, ha, hb]
      refine ⟨hwithin false, hwithin true, ?_⟩
      intro a ha b hb
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
      obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hb
      simp only [hlo, hhi, List.mem_filter, beq_iff_eq, bitVector] at hz hz'
      refine le_of_lt (isConcat_concatLayout _ _ _ ?_)
      simp only [mul_inv_rev, Perm.mul_apply, hz.2, hz'.2]
      decide
    · refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).2 fun a => ?_
      · refine (List.nodup_append.2 ⟨(List.nodup_finRange _).filter _,
          (List.nodup_finRange _).filter _, ?_⟩).map (L.injective.comp ((p * σ)⁻¹).injective)
        intro a ha b hb e
        simp only [List.mem_filter, beq_iff_eq, e] at ha hb
        rw [ha.2] at hb
        exact Bool.false_ne_true hb.2
      · simp only [List.mem_finRange, iff_true, List.mem_map, List.mem_append, hlo, hhi,
          List.mem_filter, true_and, beq_iff_eq]
        refine ⟨(p * σ) (L⁻¹ a), ?_, by simp⟩
        cases bitVector β p σ ((p * σ) (L⁻¹ a)) <;> simp
  rw [List.ofFn_eq_map, ← key, List.map_map, List.map_append]
  simp only [selectLetters, ← hlo, ← hhi, Function.comp_def, layoutWord, Perm.coe_inv,
    Equiv.symm_apply_apply]
  congr 1 <;> exact List.map_congr_left fun z _ => (hcol z).symm

/-- The number of letters of a colour in a part. -/
theorem count_selectLetters {m : ℕ} (f : Fin m → J) (b : Fin m → Bool) (x : Bool) (j : J) :
    (selectLetters f b x).count j =
      (Finset.univ.filter fun z => f z = j ∧ b z = x).card := by
  rw [selectLetters, List.count_eq_countP, List.countP_map, List.countP_filter,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  congr 1
  ext z
  simp

/-- A shuffle puts as many letters of each colour in a part as the parts have. -/
theorem count_bitVector {p σ : Perm (Fin (n + 1))} (hσ : IsPreserving c σ) (j : J) (x : Bool) :
    (Finset.univ.filter fun z => layoutWord c p z = j ∧ bitVector β p σ z = x).card =
      (Finset.univ.filter fun v => c v = j ∧ β v = x).card := by
  refine Finset.card_equiv (p * σ)⁻¹ fun z => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_inv_rev, Perm.mul_apply]
  simp only [layoutWord, bitVector, hσ.inv _]

open scoped Classical in
/-- A sum over the shuffles is a sum over the choices of parts with the right numbers. -/
theorem sum_shuffle {M : Type*} [AddCommMonoid M] (hc : Monotone (refine' c β))
    (p : Perm (Fin (n + 1))) (G : (Fin (n + 1) → Bool) → M) :
    ∑ σ : Shuffle c β, G (bitVector β p σ.1) =
      ∑ b : Fin (n + 1) → Bool,
        if ∀ j, (Finset.univ.filter fun z => layoutWord c p z = j ∧ b z = false).card =
            (Finset.univ.filter fun v => c v = j ∧ β v = false).card then G b else 0 := by
  classical
  rw [← Finset.sum_filter]
  have hsort : ∀ {σ : Perm (Fin (n + 1))}, IsShuffle c β σ →
      σ = Tuple.sort (fun x => toLex (c x, bitVector β p σ (p x))) := fun {σ} hσ => by
    have hkey : ∀ x, (fun x => toLex (c x, bitVector β p σ (p x))) (σ x) = refine' c β x := by
      intro x
      simp [refine', bitVector, hσ.1 x]
    rw [Tuple.eq_sort_iff]
    refine ⟨fun x y h => ?_, fun x y h e => hσ.2 x y ?_ h⟩
    · simp only [Function.comp_apply, hkey]
      exact hc h
    · exact (hkey x).symm.trans (e.trans (hkey y))
  refine Finset.sum_bij (fun σ _ => bitVector β p σ.1) (fun σ _ => ?_) (fun σ _ τ _ h => ?_)
    (fun b hb => ?_) fun _ _ => rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => count_bitVector σ.2.1 j false⟩
  · exact Subtype.ext ((hsort σ.2).trans ((congrArg (fun b : Fin (n + 1) → Bool =>
      Tuple.sort fun x => toLex (c x, b (p x))) h).trans (hsort τ.2).symm))
  · have hb' := (Finset.mem_filter.1 hb).2
    set key : Fin (n + 1) → J ×ₗ Bool := fun x => toLex (c x, b (p x)) with hkey
    have hcard : ∀ k : J ×ₗ Bool, Fintype.card {x // key x = k} =
        Fintype.card {x // refine' c β x = k} := by
      intro k
      obtain ⟨⟨j, x⟩, rfl⟩ := toLex.surjective k
      simp only [Fintype.card_subtype, hkey, refine', EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq]
      have hf : (Finset.univ.filter fun v => c v = j ∧ b (p v) = false).card =
          (Finset.univ.filter fun v => c v = j ∧ β v = false).card := by
        rw [← hb' j]
        refine Finset.card_equiv p fun v => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp [layoutWord]
      cases x
      · exact hf
      · have hsplit : ∀ g : Fin (n + 1) → Bool,
            (Finset.univ.filter fun v => c v = j ∧ g v = false).card +
              (Finset.univ.filter fun v => c v = j ∧ g v = true).card =
            (Finset.univ.filter fun v => c v = j).card := fun g => by
          rw [← Finset.card_union_of_disjoint]
          · congr 1
            ext v
            cases hg : g v <;> simp [hg]
          · rw [Finset.disjoint_left]
            intro v h h'
            simp only [Finset.mem_filter] at h h'
            rw [h.2.2] at h'
            exact Bool.false_ne_true h'.2.2
        have h1 := hsplit fun v => b (p v)
        have h2 := hsplit β
        omega
    let π : Perm (Fin (n + 1)) :=
      Equiv.ofFiberEquiv (f := refine' c β) (g := key)
        fun k => Fintype.equivOfCardEq (hcard k).symm
    have hπ : key ∘ π = refine' c β := funext fun x => Equiv.ofFiberEquiv_map _ x
    have hσ : key ∘ Tuple.sort key = refine' c β :=
      (Tuple.unique_monotone (Tuple.monotone_sort key) (hπ.symm ▸ hc)).trans hπ
    have hpres : IsPreserving c (Tuple.sort key) := fun x => by
      have := congrArg (fun k => (ofLex k).1) (congrFun hσ x)
      simpa [hkey, refine'] using this
    refine ⟨⟨Tuple.sort key, hpres, fun x y e hxy => ?_⟩, Finset.mem_univ _, ?_⟩
    · refine (Tuple.eq_sort_iff.1 (rfl : Tuple.sort key = Tuple.sort key)).2 x y hxy ?_
      exact (congrFun hσ x).trans (e.trans (congrFun hσ y).symm)
    · funext z
      have := congrArg (fun k => (ofLex k).2) (congrFun hσ ((Tuple.sort key)⁻¹ (p⁻¹ z)))
      simp [hkey, refine'] at this
      simpa [bitVector] using this.symm

/-- The degree of the product of crossings of a shuffle is the power of `q` of its choice of
parts. -/
theorem crossingShift_shuffle (C : CartanDatum J) (hC : ∀ i, C.pairing i i = 2)
    (a : J → J → ℕ) (ha : ∀ i k, i < k → C.pairing i k = -(a i k : ℤ))
    (hc : Monotone (refine' c β)) {p σ : Perm (Fin (n + 1))} (hp : IsLayout c p)
    (hσ : IsShuffle c β σ) :
    2 * crossingShift c a (concatLayout β (p * σ)) p σ -
        (∑ z ∈ entries c p, a (c z.1) (c z.2) : ℕ) +
        (∑ z ∈ entries c (concatLayout β (p * σ)), a (c z.1) (c z.2) : ℕ) =
      splitDegree C (layoutWord c p) (bitVector β p σ) := by
  rw [crossingShift_eq c a (monotone_of_monotone_refine' hc) C.pairing hC (fun i k => C.symm i k)
    ha (isLayout_concatLayout hc hp hσ) hp hσ.1, splitDegree]
  set L := concatLayout β (p * σ) with hL
  refine congrArg Neg.neg ?_
  rw [← Equiv.sum_comp (L * (p * σ)⁻¹)]
  refine (Finset.sum_congr rfl fun x _ => (Equiv.sum_comp (L * (p * σ)⁻¹) _).symm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  have hπ : ∀ z, (p * σ * L⁻¹) ((L * (p * σ)⁻¹) z) = z := fun z => by
    rw [← Perm.mul_apply, show p * σ * L⁻¹ * (L * (p * σ)⁻¹) = 1 by group, Perm.one_apply]
  have hcol : ∀ z, c (L⁻¹ ((L * (p * σ)⁻¹) z)) = layoutWord c p z := fun z => by
    simp only [layoutWord, Perm.mul_apply, mul_inv_rev, Perm.coe_inv, Equiv.symm_apply_apply]
    exact hσ.1.inv _
  rw [hπ, hπ, hcol, hcol]
  refine if_congr ?_ (C.symm _ _) rfl
  rw [Perm.mul_apply, Perm.mul_apply, hL, concatLayout_lt_iff]
  simp only [bitVector, apply_inv_apply]
  simp only [mul_inv_rev, Perm.mul_apply]
  constructor
  · rintro ⟨h | ⟨-, h⟩, h'⟩
    · exact ⟨h', (Bool.lt_iff.1 h).2, (Bool.lt_iff.1 h).1⟩
    · exact absurd h (lt_asymm h')
  · rintro ⟨h, h1, h2⟩
    exact ⟨Or.inl (Bool.lt_iff.2 ⟨h2, h1⟩), h⟩

end QuantumGroup.PositivityRoute.Young

end
