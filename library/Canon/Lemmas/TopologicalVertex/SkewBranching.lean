/-
The branching rule for skew Jacobi–Trudi determinants.
-/
import Canon.Lemmas.SymmetricFunction.JacobiTrudiBialternant
import Canon.Lemmas.TopologicalVertex.Interlacing
import Mathlib.Data.Fintype.BigOperators

/-!
# The branching rule for skew Jacobi–Trudi determinants

For `h : ℕ → C` and sequences `a`, `b` the skew determinant of size `L` is
`det (h (a i - b j - i + j))`.  If `h'` arises from `h` by one more variable `z`, that is
`h' (n + 1) = h (n + 1) + z h' n`, subtracting from each row a multiple of the next one and
expanding by rows writes the determinant of `h'` at a diagram `μ` as the sum over the diagrams `κ`
interlacing `μ` of `z ^ |μ / κ|` times that of `h` at `κ`.  No cancellation occurs.

## Main results

* `TopologicalVertex.skewDet_branching`: the branching rule.
* `TopologicalVertex.skewDet_delta`: the determinant of no variables.
-/

noncomputable section

open Finset JacobiTrudi

namespace TopologicalVertex

variable {C : Type*} [CommRing C]

/-- The skew Jacobi–Trudi determinant of size `L`. -/
def skewDet (h : ℕ → C) (L : ℕ) (μ η : YoungDiagram) : C :=
  Matrix.det (Matrix.of fun i j : Fin L =>
    extend h ((μ.rowLen i : ℤ) - η.rowLen j - (i : ℕ) + (j : ℕ)))

/-- A matrix with a zero block meeting the diagonal has determinant zero. -/
theorem det_eq_zero_of_block {L : ℕ} (M : Matrix (Fin L) (Fin L) C) (i₀ : Fin L)
    (h : ∀ i j, i₀ ≤ i → j ≤ i₀ → M i j = 0) : M.det = 0 := by
  classical
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨j, hj, hji⟩ : ∃ j, j ≤ i₀ ∧ i₀ ≤ σ j := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    have := Finset.card_le_card_of_injOn (s := Finset.Iic i₀) (t := Finset.Iio i₀) σ
      (fun j hj => Finset.mem_coe.2 (Finset.mem_Iio.2 (hcon j (Finset.mem_Iic.1 (Finset.mem_coe.1 hj)))))
      σ.injective.injOn
    simp at this
  have := Finset.prod_eq_zero (f := fun i => M (σ i) i) (Finset.mem_univ j) (h _ _ hji hj)
  exact (congrArg _ this).trans (smul_zero _)

/-- The skew determinant vanishes unless the inner diagram is contained in the outer one. -/
theorem skewDet_eq_zero_of_lt (h : ℕ → C) {L : ℕ} {μ η : YoungDiagram} {i₀ : ℕ} (hi : i₀ < L)
    (hlt : μ.rowLen i₀ < η.rowLen i₀) : skewDet h L μ η = 0 := by
  refine det_eq_zero_of_block _ ⟨i₀, hi⟩ fun i j hi hj => ?_
  rw [Matrix.of_apply]
  refine extend_of_neg h ?_
  have h1 := μ.rowLen_anti i₀ i hi
  have h2 := η.rowLen_anti j i₀ hj
  have h3 : (j : ℕ) ≤ i₀ := hj
  have h4 : i₀ ≤ (i : ℕ) := hi
  omega

/-- The rule `h' (n + 1) = h (n + 1) + z h' n` at every integer. -/
theorem extend_step {h h' : ℕ → C} {z : C} (h0 : h' 0 = h 0)
    (hs : ∀ n, h' (n + 1) = h (n + 1) + z * h' n) (p : ℤ) :
    extend h' p = extend h p + z * extend h' (p - 1) := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · rw [extend_of_neg h' hp, extend_of_neg h hp, extend_of_neg h' (by omega), mul_zero, add_zero]
  · rw [extend_of_neg h' (by omega : (0 : ℤ) - 1 < 0), mul_zero, add_zero]
    simpa [extend] using h0
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n + 1 : ℕ) := ⟨p.toNat - 1, by omega⟩
    rw [extend_natCast, extend_natCast, show ((n + 1 : ℕ) : ℤ) - 1 = n by omega, extend_natCast,
      hs]

/-- The rule iterated. -/
theorem extend_iterate {h h' : ℕ → C} {z : C} (h0 : h' 0 = h 0)
    (hs : ∀ n, h' (n + 1) = h (n + 1) + z * h' n) (p : ℤ) :
    ∀ d : ℕ, extend h' p = z ^ d * extend h' (p - d) + ∑ r ∈ range d, z ^ r * extend h (p - r)
  | 0 => by simp
  | d + 1 => by
    rw [extend_iterate h0 hs p d, extend_step h0 hs (p - d), Finset.sum_range_succ,
      show p - (d : ℤ) - 1 = p - (d + 1 : ℕ) by omega]
    ring

/-- The gap between a row and the next one, plus one; the row after the last counts as empty. -/
def gap (μ : YoungDiagram) (i : ℕ) : ℕ := μ.rowLen i - μ.rowLen (i + 1) + 1

/-- The determinant of `h'` as that of the rows reduced by the next ones. -/
theorem skewDet_eq_det_gap {h h' : ℕ → C} {z : C} (h0 : h' 0 = h 0)
    (hs : ∀ n, h' (n + 1) = h (n + 1) + z * h' n) {L : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ L) (η : YoungDiagram) :
    skewDet h' L μ η = Matrix.det (Matrix.of fun i j : Fin L => ∑ r ∈ range (gap μ i),
      z ^ r * extend h ((μ.rowLen i : ℤ) - r - η.rowLen j - (i : ℕ) + (j : ℕ))) := by
  classical
  set M := Matrix.of fun i j : Fin L =>
    extend h' ((μ.rowLen i : ℤ) - η.rowLen j - (i : ℕ) + (j : ℕ)) with hM
  set U : Matrix (Fin L) (Fin L) C := Matrix.of fun i j =>
    if i = j then 1 else if (i : ℕ) + 1 = (j : ℕ) then -z ^ gap μ i else 0 with hU
  have hUdet : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun i j (hij : j < i) => ?_)]
    · exact Finset.prod_eq_one fun i _ => by simp [hU]
    · simp only [hU, Matrix.of_apply]
      rw [if_neg hij.ne', if_neg (by have : (j : ℕ) < i := hij; omega)]
  have hprod : U * M = Matrix.of fun i j : Fin L => ∑ r ∈ range (gap μ i),
      z ^ r * extend h ((μ.rowLen i : ℤ) - r - η.rowLen j - (i : ℕ) + (j : ℕ)) := by
    ext i j
    have hg : gap μ i = μ.rowLen i - μ.rowLen ((i : ℕ) + 1) + 1 := rfl
    have hanti := μ.rowLen_anti i ((i : ℕ) + 1) (Nat.le_succ _)
    have hit := extend_iterate h0 hs ((μ.rowLen i : ℤ) - η.rowLen j - (i : ℕ) + (j : ℕ)) (gap μ i)
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hi : (i : ℕ) + 1 < L
    · rw [Fintype.sum_eq_add i ⟨(i : ℕ) + 1, hi⟩ (fun e => by simpa using congrArg Fin.val e)
        fun k hk => ?_]
      · simp only [hU, hM, Matrix.of_apply, if_true, one_mul]
        rw [if_neg (fun e => by simpa using congrArg Fin.val e)]
        rw [show (μ.rowLen i : ℤ) - η.rowLen j - (i : ℕ) + (j : ℕ) - gap μ i =
          (μ.rowLen ((i : ℕ) + 1) : ℤ) - η.rowLen j - ((i : ℕ) + 1 : ℕ) + (j : ℕ) by omega] at hit
        rw [hit, neg_mul]
        rw [Finset.sum_congr rfl fun r (_ : r ∈ range (gap μ i)) => by
          rw [show (μ.rowLen i : ℤ) - η.rowLen j - (i : ℕ) + (j : ℕ) - (r : ℤ) =
            (μ.rowLen i : ℤ) - r - η.rowLen j - (i : ℕ) + (j : ℕ) by omega]]
        ring
      · have : (k : ℕ) ≠ (i : ℕ) + 1 := fun e => hk.2 (Fin.ext e)
        simp [hU, Matrix.of_apply, Ne.symm hk.1, Ne.symm this]
    · rw [Fintype.sum_eq_single i fun k hk => ?_]
      · have h1 : μ.rowLen ((i : ℕ) + 1) = 0 := rowLen_eq_zero (by omega)
        have hj := j.2
        rw [extend_of_neg h' (by omega : (μ.rowLen i : ℤ) - η.rowLen j - (i : ℕ) + (j : ℕ) -
          gap μ i < 0), mul_zero, zero_add] at hit
        simp only [hU, hM, Matrix.of_apply, if_true, one_mul, hit]
        exact Finset.sum_congr rfl fun r _ => by congr 2; omega
      · have hk' := k.2
        have : (k : ℕ) ≠ (i : ℕ) + 1 := by omega
        simp [hU, Matrix.of_apply, Ne.symm hk, Ne.symm this]
  calc skewDet h' L μ η = (U * M).det := by rw [Matrix.det_mul, hUdet, one_mul]; rfl
    _ = _ := by rw [hprod]

/-- There are finitely many diagrams inside a given one. -/
instance instFiniteLe (μ : YoungDiagram) : Finite {κ : YoungDiagram // κ ≤ μ} :=
  Finite.of_injective (fun κ => (⟨κ.1.cells, Finset.mem_powerset.2 (YoungDiagram.cells_subset_iff.2
      κ.2)⟩ : {s // s ∈ μ.cells.powerset})) fun _ _ h =>
    Subtype.ext (YoungDiagram.ext (congrArg Subtype.val h))

/-- There are finitely many diagrams interlacing a given one. -/
instance instFiniteInterlaces (μ : YoungDiagram) :
    Finite {κ : YoungDiagram // Interlaces κ μ} :=
  Finite.of_injective (fun κ => (⟨κ.1, κ.2.le⟩ : {κ : YoungDiagram // κ ≤ μ}))
    fun _ _ h => Subtype.ext (congrArg Subtype.val h :)

/-- An enumeration of the diagrams interlacing a given one. -/
@[reducible] def fintypeInterlaces (μ : YoungDiagram) :
    Fintype {κ : YoungDiagram // Interlaces κ μ} :=
  Fintype.ofFinite _

attribute [local instance] fintypeInterlaces

/-- **The branching rule.** -/
theorem skewDet_branching {h h' : ℕ → C} {z : C} (h0 : h' 0 = h 0)
    (hs : ∀ n, h' (n + 1) = h (n + 1) + z * h' n) {L : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ L) (η : YoungDiagram) :
    skewDet h' L μ η =
      ∑ κ : {κ : YoungDiagram // Interlaces κ μ},
        z ^ (μ.cells.card - κ.1.cells.card) * skewDet h L κ.1 η := by
  classical
  rw [skewDet_eq_det_gap h0 hs hμ]
  let f : ∀ i : Fin L, ℕ → Fin L → C := fun i r j =>
    z ^ r * extend h ((μ.rowLen i : ℤ) - r - η.rowLen j - (i : ℕ) + (j : ℕ))
  have hrow : (fun i : Fin L => ∑ r ∈ range (gap μ i), f i r) =
      (fun i j : Fin L => ∑ r ∈ range (gap μ i),
        z ^ r * extend h ((μ.rowLen i : ℤ) - r - η.rowLen j - (i : ℕ) + (j : ℕ))) := by
    funext i j
    rw [Finset.sum_apply]
  have hsum := MultilinearMap.map_sum_finset
    (Matrix.detRowAlternating : (Fin L → C) [⋀^Fin L]→ₗ[C] C).toMultilinearMap f
    (fun i : Fin L => range (gap μ i))
  rw [hrow] at hsum
  refine hsum.trans (Finset.sum_bij'
    (fun r hr => (⟨ofRowFun (fun i => if hi : i < L then μ.rowLen i - r ⟨i, hi⟩ else 0) L
      (fun i => ?_), fun i => ?_⟩ : {κ : YoungDiagram // Interlaces κ μ}))
    (fun κ _ => fun i : Fin L => μ.rowLen i - κ.1.rowLen i)
    (fun r _ => Finset.mem_univ _) (fun κ _ => ?_) (fun r hr => ?_) (fun κ _ => ?_)
    (fun r hr => ?_))
  · by_cases hi : i + 1 < L
    · have h1 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hr ⟨i, by omega⟩)
      have h2 := μ.rowLen_anti i (i + 1) i.le_succ
      rw [dif_pos hi, dif_pos (by omega : i < L)]
      simp only [gap] at h1
      omega
    · rw [dif_neg hi]
      omega
  · rw [rowLen_ofRowFun _ _ _ (fun j hj => dif_neg (by omega))]
    by_cases hi : i < L
    · have h1 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hr ⟨i, hi⟩)
      have h2 := μ.rowLen_anti i (i + 1) i.le_succ
      rw [dif_pos hi]
      simp only [gap] at h1
      omega
    · rw [dif_neg hi, rowLen_eq_zero (μ := μ) (i := i + 1) (by omega)]
      exact ⟨Nat.zero_le _, le_rfl⟩
  · rw [Fintype.mem_piFinset]
    intro i
    have := κ.2 i
    rw [Finset.mem_range, gap]
    omega
  · funext i
    rw [rowLen_ofRowFun _ _ _ (fun j hj => dif_neg (by omega)), dif_pos i.2]
    have h1 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hr i)
    simp only [gap] at h1
    have h2 := μ.rowLen_anti i ((i : ℕ) + 1) (Nat.le_succ _)
    simp only [Fin.eta]
    omega
  · refine Subtype.ext (diagram_ext fun i => ?_)
    rw [rowLen_ofRowFun _ _ _ (fun j hj => dif_neg (by omega))]
    have := κ.2 i
    by_cases hi : i < L
    · rw [dif_pos hi]
      dsimp only
      omega
    · rw [dif_neg hi]
      rw [rowLen_eq_zero (μ := μ) (i := i) (by omega)] at this
      omega
  · dsimp only
    suffices H : ∀ κ : YoungDiagram,
        (∀ i, κ.rowLen i = if hi : i < L then μ.rowLen i - r ⟨i, hi⟩ else 0) →
        Matrix.detRowAlternating (fun i => f i (r i)) =
          z ^ (μ.cells.card - κ.cells.card) * skewDet h L κ η from
      H _ (rowLen_ofRowFun _ _ _ fun j hj => dif_neg (by omega))
    intro κ hκrow
    have hrl : ∀ i : Fin L, κ.rowLen i = μ.rowLen i - r i := fun i => by
      rw [hκrow, dif_pos i.2]
    have hκL : κ.colLen 0 ≤ L := by
      by_contra hlt
      have h1 := YoungDiagram.mem_iff_lt_rowLen.1
        (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 hlt) : (L, 0) ∈ κ)
      rw [hκrow, dif_neg (lt_irrefl L)] at h1
      omega
    have hr' : ∀ i : Fin L, r i ≤ μ.rowLen i := fun i => by
      have h1 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hr i)
      simp only [gap] at h1
      have h2 := μ.rowLen_anti i ((i : ℕ) + 1) (Nat.le_succ _)
      have h3 : (i : ℕ) + 1 < L ∨ μ.rowLen ((i : ℕ) + 1) = 0 :=
        (lt_or_ge _ L).imp_right fun h => rowLen_eq_zero (hμ.trans h)
      omega
    have hsmul : (fun i => f i (r i)) = fun i => z ^ r i • fun j : Fin L =>
        extend h ((κ.rowLen i : ℤ) - η.rowLen j - (i : ℕ) + (j : ℕ)) := by
      funext i j
      simp only [f, Pi.smul_apply, smul_eq_mul]
      rw [hrl, Nat.cast_sub (hr' i)]
    rw [hsmul]
    refine ((Matrix.detRowAlternating : (Fin L → C) [⋀^Fin L]→ₗ[C] C).map_smul_univ _ _).trans ?_
    rw [Finset.prod_pow_eq_pow_sum, smul_eq_mul]
    congr 2
    rw [card_eq_sum_range μ hμ, card_eq_sum_range κ hκL, ← Fin.sum_univ_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range]
    have : ∑ i : Fin L, r i + ∑ i : Fin L, κ.rowLen i = ∑ i : Fin L, μ.rowLen i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hrl]; exact Nat.add_sub_cancel' (hr' i)
    omega

/-- The determinant of no variables. -/
theorem skewDet_delta {h : ℕ → C} (h0 : h 0 = 1) (hs : ∀ n, h (n + 1) = 0) {L : ℕ}
    {μ η : YoungDiagram} (hμ : μ.colLen 0 ≤ L) (hη : η.colLen 0 ≤ L) [Decidable (μ = η)] :
    skewDet h L μ η = if μ = η then 1 else 0 := by
  have hpos : ∀ p : ℤ, 0 < p → extend h p = 0 := fun p hp => by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n + 1 : ℕ) := ⟨p.toNat - 1, by omega⟩
    rw [extend_natCast, hs]
  split_ifs with he
  · subst he
    rw [skewDet, Matrix.det_of_isUpperTriangular (fun i j (hij : j < i) => ?_)]
    · refine Finset.prod_eq_one fun i _ => ?_
      rw [Matrix.of_apply, show (μ.rowLen i : ℤ) - μ.rowLen i - (i : ℕ) + (i : ℕ) = (0 : ℕ) by
        omega, extend_natCast, h0]
    · rw [Matrix.of_apply, extend_of_neg]
      have h1 := μ.rowLen_anti j i hij.le
      have : (j : ℕ) < i := hij
      omega
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀, μ.rowLen i₀ ≠ η.rowLen i₀ := by
      by_contra hcon
      exact he (diagram_ext fun i => not_not.1 fun hne => hcon ⟨i, hne⟩)
    have hL : i₀ < L := by
      by_contra hge
      rw [rowLen_eq_zero (μ := μ) (by omega), rowLen_eq_zero (μ := η) (by omega)] at hi₀
      omega
    rcases lt_or_gt_of_ne hi₀ with hlt | hgt
    · exact skewDet_eq_zero_of_lt h hL hlt
    · rw [skewDet, ← Matrix.det_transpose]
      refine det_eq_zero_of_block _ ⟨i₀, hL⟩ fun j i hj hi => ?_
      rw [Matrix.transpose_apply, Matrix.of_apply]
      refine hpos _ ?_
      have h1 := μ.rowLen_anti i i₀ hi
      have h2 := η.rowLen_anti i₀ j hj
      have h3 : (i : ℕ) ≤ i₀ := hi
      have h4 : i₀ ≤ (j : ℕ) := hj
      omega

/-- The size of the determinant does not matter once it covers the rows of both diagrams. -/
theorem skewDet_succ {h : ℕ → C} (h0 : h 0 = 1) {L : ℕ} {μ η : YoungDiagram}
    (hμ : μ.colLen 0 ≤ L) (hη : η.colLen 0 ≤ L) :
    skewDet h (L + 1) μ η = skewDet h L μ η := by
  rw [skewDet, Matrix.det_succ_row _ (Fin.last L), Finset.sum_eq_single (Fin.last L)]
  · rw [Matrix.of_apply, show (μ.rowLen (Fin.last L) : ℤ) - η.rowLen (Fin.last L) -
      ((Fin.last L : Fin (L + 1)) : ℕ) + ((Fin.last L : Fin (L + 1)) : ℕ) = (0 : ℕ) by
        rw [Fin.val_last, rowLen_eq_zero hμ, rowLen_eq_zero hη]; omega,
      extend_natCast, h0, Even.neg_one_pow ⟨_, rfl⟩, one_mul, one_mul, Fin.succAbove_last]
    rfl
  · intro j _ hj
    rw [Matrix.of_apply, extend_of_neg, mul_zero, zero_mul]
    have : (j : ℕ) < L := lt_of_le_of_ne (Fin.is_le j) fun e => hj (Fin.ext e)
    rw [Fin.val_last, rowLen_eq_zero hμ]
    omega
  · simp

end TopologicalVertex
