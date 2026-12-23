import Canon.Subfactor.PimsnerPopa
import Canon.Lemmas.Subfactor.ConditionalExpectation

/-!
# Lemmas on Pimsner–Popa bases and the index of a conditional expectation

For a conditional expectation `E` of `M` onto `N` and a Pimsner–Popa basis `b`:

* the sum `∑ i, b i * star (b i)` does not depend on the basis and is central in `M`;
* if it is a scalar `r`, then `r ≥ 1`, `x⋆ x ≤ r • E (x⋆ x)` on `M`, and `r = 1` forces `N = M`;
* bases multiply along a chain `N ≤ M ≤ P`, and a basis of the composite yields bases of both
  steps.

Consequently `Subfactor.quasiBasisIndex` is at least `1`, equals `1` exactly when `N = M`, and is
multiplicative along `N ≤ M ≤ P` when `M` has trivial centre.
-/

open scoped ENNReal NNReal

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N M P : VonNeumannAlgebra H} {E F : (H →L[ℂ] H) → (H →L[ℂ] H)}

namespace IsQuasiBasis

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {b : ι → H →L[ℂ] H} {c : κ → H →L[ℂ] H}

/-- The members of a Pimsner–Popa basis of `M` lie in `M`. -/
theorem mem (hb : IsQuasiBasis M E b) (i : ι) : b i ∈ M := hb.1 i

/-- The defining expansion of an element of `M` in a Pimsner–Popa basis. -/
theorem expansion (hb : IsQuasiBasis M E b) {x : H →L[ℂ] H} (hx : x ∈ M) :
    ∑ i, b i * E (star (b i) * x) = x := hb.2 x hx

/-- Being a quasi-basis of `M` depends only on the values of the map on `M`. -/
theorem congr (hb : IsQuasiBasis M E b) (h : ∀ x ∈ M, E x = F x) : IsQuasiBasis M F b :=
  ⟨hb.1, fun x hx => (Finset.sum_congr rfl fun i _ => by
    rw [h _ (mul_mem (star_mem (hb.mem i)) hx)]).symm.trans (hb.expansion hx)⟩

/-- The expansion of `x` in a Pimsner–Popa basis with the coefficients on the left. -/
theorem expansion_right (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    {x : H →L[ℂ] H} (hx : x ∈ M) : ∑ i, E (x * b i) * star (b i) = x := by
  have h := hb.expansion (star_mem hx)
  have h2 := congrArg star h
  rw [star_star, star_sum] at h2
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2
  rw [star_mul, ← hE.map_star (mul_mem (star_mem (hb.mem i)) (star_mem hx)), star_mul, star_star,
    star_star]

/-- Two Pimsner–Popa bases for the same conditional expectation have the same sum
`∑ i, b i * star (b i)`. -/
theorem sum_mul_star_eq (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hc : IsQuasiBasis M E c) : ∑ i, b i * star (b i) = ∑ j, c j * star (c j) := by
  calc ∑ i, b i * star (b i)
      = ∑ i, (∑ j, c j * E (star (c j) * b i)) * star (b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc.expansion (hb.mem i)]
    _ = ∑ j, c j * ∑ i, E (star (c j) * b i) * star (b i) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ j, c j * star (c j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hb.expansion_right hE (star_mem (hc.mem j))]

/-- The sum `∑ i, b i * star (b i)` of a Pimsner–Popa basis commutes with `M`. -/
theorem sum_mul_star_comm (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    {m : H →L[ℂ] H} (hm : m ∈ M) :
    m * ∑ i, b i * star (b i) = (∑ i, b i * star (b i)) * m := by
  calc m * ∑ i, b i * star (b i)
      = ∑ i, (∑ k, b k * E (star (b k) * (m * b i))) * star (b i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hb.expansion (mul_mem hm (hb.mem i)), mul_assoc]
    _ = ∑ k, b k * ∑ i, E (star (b k) * m * b i) * star (b i) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ k, b k * (star (b k) * m) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hb.expansion_right hE (mul_mem (star_mem (hb.mem k)) hm)]
    _ = (∑ i, b i * star (b i)) * m := by
        simp_rw [Finset.sum_mul, mul_assoc]


/-- The sum of squares behind the Pimsner–Popa inequality: with `d i = E (b i⋆ x) - t • b i⋆ x`
and `∑ i, b i * star (b i) = r • 1` one has
`∑ i, star (d i) * d i = E (x⋆ x) - (2 t - t² r) • x⋆ x`. -/
theorem sum_star_mul_self (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    {r : ℝ} (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) (t : ℝ)
    {x : H →L[ℂ] H} (hx : x ∈ M) :
    ∑ i, star (E (star (b i) * x) - (t : ℂ) • (star (b i) * x)) *
        (E (star (b i) * x) - (t : ℂ) • (star (b i) * x)) =
      E (star x * x) - ((2 * t - t ^ 2 * r : ℝ) : ℂ) • (star x * x) := by
  have hbx : ∀ i, star (b i) * x ∈ M := fun i => mul_mem (star_mem (hb.mem i)) hx
  have hxb : ∀ i, star x * b i ∈ M := fun i => mul_mem (star_mem hx) (hb.mem i)
  have h1 : ∑ i, E (star x * b i) * E (star (b i) * x) = E (star x * x) := by
    have : ∀ i, E (star x * b i) * E (star (b i) * x) =
        E (star x * (b i * E (star (b i) * x))) := by
      intro i
      rw [← mul_assoc, hE.map_mul_right (hxb i) (hE.map_mem (hbx i))]
    simp_rw [this]
    rw [← hE.map_sum _ fun i _ => mul_mem (star_mem hx) (mul_mem (hb.mem i) (hE.map_mem' (hbx i))),
      ← Finset.mul_sum, hb.expansion hx]
  have h2 : ∑ i, E (star x * b i) * (star (b i) * x) = star x * x := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, hb.expansion_right hE (star_mem hx)]
  have h3 : ∑ i, star x * b i * E (star (b i) * x) = star x * x := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hb.expansion hx]
  have h4 : ∑ i, star x * b i * (star (b i) * x) = (r : ℂ) • (star x * x) := by
    have : ∀ i, star x * b i * (star (b i) * x) = star x * (b i * star (b i)) * x := by
      intro i; simp only [mul_assoc]
    simp_rw [this]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hr]
    simp
  have key : ∀ i, star (E (star (b i) * x) - (t : ℂ) • (star (b i) * x)) *
        (E (star (b i) * x) - (t : ℂ) • (star (b i) * x)) =
      E (star x * b i) * E (star (b i) * x) - (t : ℂ) • (E (star x * b i) * (star (b i) * x))
        - (t : ℂ) • (star x * b i * E (star (b i) * x))
        + ((t : ℂ) * (t : ℂ)) • (star x * b i * (star (b i) * x)) := by
    intro i
    rw [star_sub, star_smul, ← hE.map_star (hbx i), star_mul, star_star, Complex.star_def,
      Complex.conj_ofReal]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
    abel
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← Finset.smul_sum, ← Finset.smul_sum, h1, h2, h3, h4, smul_smul]
  push_cast
  module

/-- The Pimsner–Popa inequality `x⋆ x ≤ r • E (x⋆ x)` for a basis with
`∑ i, b i * star (b i) = r • 1`, `r > 0`, written as `r⁻¹ • x⋆ x ≤ E (x⋆ x)`. -/
theorem inv_smul_le (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    {r : ℝ} (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr0 : r ≠ 0)
    {x : H →L[ℂ] H} (hx : x ∈ M) :
    ((r⁻¹ : ℝ) : ℂ) • (star x * x) ≤ E (star x * x) := by
  have h := hb.sum_star_mul_self hE hr r⁻¹ hx
  have h0 : 0 ≤ ∑ i, star (E (star (b i) * x) - ((r⁻¹ : ℝ) : ℂ) • (star (b i) * x)) *
        (E (star (b i) * x) - ((r⁻¹ : ℝ) : ℂ) • (star (b i) * x)) :=
    Finset.sum_nonneg fun i _ => star_mul_self_nonneg _
  rw [h] at h0
  have e : (2 * r⁻¹ - r⁻¹ ^ 2 * r : ℝ) = r⁻¹ := by
    field_simp
    ring
  rw [e] at h0
  exact sub_nonneg.mp h0

/-- A conditional expectation that admits a Pimsner–Popa basis with nonzero scalar sum is
faithful. -/
theorem isFaithfulOn (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    {r : ℝ} (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr0 : 0 < r) :
    IsFaithfulOn M E := by
  intro x hx h
  have h1 := hb.inv_smul_le hE hr hr0.ne' hx
  rw [h] at h1
  have h2 : 0 ≤ ((r⁻¹ : ℝ) : ℂ) • (star x * x) := by
    rw [Complex.coe_smul]
    exact smul_nonneg (inv_nonneg.mpr hr0.le) (star_mul_self_nonneg x)
  have h3 : ((r⁻¹ : ℝ) : ℂ) • (star x * x) = 0 := le_antisymm h1 h2
  have h4 : star x * x = 0 := by
    have := congrArg (fun y => (r : ℂ) • y) h3
    simpa [smul_smul, hr0.ne'] using this
  exact (CStarRing.star_mul_self_eq_zero_iff x).mp h4


/-- The elements of a Pimsner–Popa basis with `∑ i, b i * star (b i) = 1` lie in `N`. -/
theorem mem_of_sum_eq_one (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (h1 : ∑ i, b i * star (b i) = 1) (i : ι) : b i ∈ N := by
  have hr : ∑ i, b i * star (b i) = ((1 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by simpa using h1
  have h := hb.sum_star_mul_self hE hr 1 (one_mem M)
  simp only [mul_one, star_one, hE.map_one] at h
  have h' : ∑ i, star (E (star (b i)) - ((1 : ℝ) : ℂ) • star (b i)) *
      (E (star (b i)) - ((1 : ℝ) : ℂ) • star (b i)) = 0 := by
    rw [h]; norm_num
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => star_mul_self_nonneg _).mp h' i
    (Finset.mem_univ i)
  have h3 := (CStarRing.star_mul_self_eq_zero_iff _).mp h2
  have h4 : E (star (b i)) = star (b i) := by
    have := sub_eq_zero.mp h3
    simpa using this
  have h5 : star (b i) ∈ N := h4 ▸ hE.map_mem (star_mem (hb.mem i))
  simpa using star_mem h5

/-- If a conditional expectation of `M` onto `N` has a Pimsner–Popa basis with
`∑ i, b i * star (b i) = 1`, then `N = M`. -/
theorem eq_of_sum_eq_one (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (h1 : ∑ i, b i * star (b i) = 1) : N = M := by
  refine le_antisymm hE.le fun x hx => ?_
  rw [← hb.expansion hx]
  exact sum_mem fun i _ => mul_mem (hb.mem_of_sum_eq_one hE h1 i)
    (hE.map_mem (mul_mem (star_mem (hb.mem i)) hx))

/-- Reindexing a Pimsner–Popa basis along an equivalence. -/
theorem reindex (hb : IsQuasiBasis M E b) (e : κ ≃ ι) :
    IsQuasiBasis M E (b ∘ e) :=
  ⟨fun j => hb.mem (e j), fun x hx =>
    (Equiv.sum_comp e fun i => b i * E (star (b i) * x)).trans (hb.expansion hx)⟩

/-- The scalar of a Pimsner–Popa basis with scalar sum is at least one. -/
theorem one_le [Nontrivial H] (hE : IsExpectation N M E)
    (hb : IsQuasiBasis M E b) {r : ℝ}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) : 1 ≤ r := by
  have hr' : ∑ i, b i * star (b i) = algebraMap ℝ (H →L[ℂ] H) r := by
    rw [hr, Algebra.algebraMap_eq_smul_one]
    exact Complex.coe_smul r 1
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero] at hr'
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_star_self_nonneg (b i)).mp hr'
    have h3 : ∀ i, b i = 0 := fun i =>
      (CStarRing.mul_star_self_eq_zero_iff (b i)).mp (h2 i (Finset.mem_univ i))
    have h4 := hb.expansion (one_mem M)
    simp only [h3, zero_mul, Finset.sum_const_zero] at h4
    exact zero_ne_one h4
  have h := hb.inv_smul_le hE hr hr0 (one_mem M)
  simp only [star_one, mul_one, hE.map_one] at h
  have h' : algebraMap ℝ (H →L[ℂ] H) r⁻¹ ≤ algebraMap ℝ (H →L[ℂ] H) 1 := by
    rw [map_one, Algebra.algebraMap_eq_smul_one]
    rw [Complex.coe_smul] at h
    exact h
  have h6 : r⁻¹ ≤ 1 := algebraMap_le_algebraMap.mp h'
  have h7 : 0 ≤ r := by
    have : algebraMap ℝ (H →L[ℂ] H) 0 ≤ algebraMap ℝ (H →L[ℂ] H) r := by
      rw [map_zero, ← hr']
      exact Finset.sum_nonneg fun i _ => mul_star_self_nonneg (b i)
    exact algebraMap_le_algebraMap.mp this
  have h8 : 0 < r := lt_of_le_of_ne h7 (Ne.symm hr0)
  exact (inv_le_one₀ h8).mp h6


/-- The products of a basis for `F` with a basis for `E` form a basis for the composite. -/
theorem comp (hF : IsExpectation M P F)
    (hb : IsQuasiBasis M E b) (hc : IsQuasiBasis P F c) :
    IsQuasiBasis P (E ∘ F) (fun p : κ × ι => c p.1 * b p.2) := by
  refine ⟨fun p => mul_mem (hc.mem p.1) (hF.le (hb.mem p.2)), fun x hx => ?_⟩
  rw [Fintype.sum_prod_type]
  have h1 : ∀ j i, c j * b i * (E ∘ F) (star (c j * b i) * x) =
      c j * (b i * E (star (b i) * F (star (c j) * x))) := by
    intro j i
    rw [Function.comp_apply, star_mul, mul_assoc (star (b i)),
      hF.map_mul_left (star_mem (hb.mem i)) (mul_mem (star_mem (hc.mem j)) hx), mul_assoc]
  simp_rw [h1, ← Finset.mul_sum]
  have h2 : ∀ j, ∑ i, b i * E (star (b i) * F (star (c j) * x)) = F (star (c j) * x) :=
    fun j => hb.expansion (hF.map_mem (mul_mem (star_mem (hc.mem j)) hx))
  simp_rw [h2]
  exact hc.expansion hx

/-- The sum of the product basis. -/
theorem comp_sum {b : ι → H →L[ℂ] H} {c : κ → H →L[ℂ] H} {r : ℝ}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) :
    ∑ p : κ × ι, (c p.1 * b p.2) * star (c p.1 * b p.2) = (r : ℂ) • ∑ j, c j * star (c j) := by
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ i, c j * b i * star (c j * b i) = c j * (b i * star (b i)) * star (c j) := by
    intro i
    rw [star_mul]
    simp only [mul_assoc]
  simp_rw [h1]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hr]
  simp

/-- Applying `F` to a basis for the composite `E ∘ F` gives a basis for `E`. -/
theorem of_comp_left (hE : IsExpectation N M E) (hF : IsExpectation M P F)
    {w : κ → H →L[ℂ] H} (hw : IsQuasiBasis P (E ∘ F) w) :
    IsQuasiBasis M E (fun k => F (w k)) := by
  refine ⟨fun k => hF.map_mem (hw.mem k), fun x hx => ?_⟩
  have hxP : x ∈ P := hF.le hx
  have hm : ∀ k, E (F (star (w k) * x)) ∈ M := fun k =>
    hE.le (hE.map_mem (hF.map_mem (mul_mem (star_mem (hw.mem k)) hxP)))
  have h1 : ∀ k, F (w k) * E (star (F (w k)) * x) = F (w k * (E ∘ F) (star (w k) * x)) := by
    intro k
    rw [Function.comp_apply, hF.map_mul_right (hw.mem k) (hm k), ← hF.map_star (hw.mem k),
      hF.map_mul_right (star_mem (hw.mem k)) hx]
  simp_rw [h1]
  have h2 : ∑ k, F (w k * (E ∘ F) (star (w k) * x)) = F (∑ k, w k * (E ∘ F) (star (w k) * x)) :=
    (hF.map_sum _ fun k _ => mul_mem (hw.mem k) (hF.le (hm k))).symm
  rw [h2, hw.expansion hxP, hF.map_of_mem hx]

/-- For a basis `w` of the composite `E ∘ F` and a basis `b` for `E`, the `F`-expansion along `w`
multiplies by `∑ i, b i * star (b i)`. -/
theorem sum_mul_map_eq (hE : IsExpectation N M E) (hF : IsExpectation M P F)
    {w : κ → H →L[ℂ] H} (hw : IsQuasiBasis P (E ∘ F) w) (hb : IsQuasiBasis M E b)
    {x : H →L[ℂ] H} (hx : x ∈ P) :
    ∑ k, w k * F (star (w k) * x) = x * ∑ i, b i * star (b i) := by
  have hbP : ∀ i, b i ∈ P := fun i => hF.le (hb.mem i)
  symm
  calc x * ∑ i, b i * star (b i)
      = ∑ i, (∑ k, w k * (E ∘ F) (star (w k) * (x * b i))) * star (b i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hw.expansion (mul_mem hx (hbP i)), mul_assoc]
    _ = ∑ k, w k * ∑ i, E (F (star (w k) * x) * b i) * star (b i) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        rw [Function.comp_apply, ← mul_assoc (star (w k)) x (b i),
          hF.map_mul_right (mul_mem (star_mem (hw.mem k)) hx) (hb.mem i)]
    _ = ∑ k, w k * F (star (w k) * x) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hb.expansion_right hE (hF.map_mem (mul_mem (star_mem (hw.mem k)) hx))]

/-- A basis of the composite `E ∘ F`, rescaled by the inverse square root of the scalar of a basis
for `E`, is a basis for `F`. -/
theorem of_comp_right (hE : IsExpectation N M E) (hF : IsExpectation M P F)
    {w : κ → H →L[ℂ] H} (hw : IsQuasiBasis P (E ∘ F) w) (hb : IsQuasiBasis M E b)
    {r : ℝ} (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr0 : 0 < r) :
    IsQuasiBasis P F (fun k => (((Real.sqrt r)⁻¹ : ℝ) : ℂ) • w k) := by
  refine ⟨fun k => smul_mem_vonNeumann P _ (hw.mem k), fun x hx => ?_⟩
  have h1 : ∀ k, (((Real.sqrt r)⁻¹ : ℝ) : ℂ) • w k *
      F (star ((((Real.sqrt r)⁻¹ : ℝ) : ℂ) • w k) * x) =
      ((r⁻¹ : ℝ) : ℂ) • (w k * F (star (w k) * x)) := by
    intro k
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, smul_mul_assoc,
      hF.map_smul _ (mul_mem (star_mem (hw.mem k)) hx), mul_smul_comm, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr0.le]
  simp_rw [h1]
  rw [← Finset.smul_sum, hw.sum_mul_map_eq hE hF hb hx, hr, mul_smul_comm, mul_one, smul_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hr0.ne', Complex.ofReal_one, one_smul]

/-- The sum of the rescaled basis of `of_comp_right`. -/
theorem of_comp_right_sum {w : κ → H →L[ℂ] H} {r : ℝ} (hr0 : 0 < r) :
    ∑ k, ((((Real.sqrt r)⁻¹ : ℝ) : ℂ) • w k) * star ((((Real.sqrt r)⁻¹ : ℝ) : ℂ) • w k) =
      ((r⁻¹ : ℝ) : ℂ) • ∑ k, w k * star (w k) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr0.le]

end IsQuasiBasis

section Index

variable [Nontrivial H]

omit [CompleteSpace H] in
/-- On a nontrivial Hilbert space, a real multiple of the identity determines the real number. -/
theorem real_smul_one_injective {r s : ℝ}
    (h : (r : ℂ) • (1 : H →L[ℂ] H) = (s : ℂ) • (1 : H →L[ℂ] H)) : r = s := by
  have h1 : ((r : ℂ) - (s : ℂ)) • (1 : H →L[ℂ] H) = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h1 with h2 | h2
  · exact_mod_cast sub_eq_zero.mp h2
  · exact absurd h2 one_ne_zero

/-- A nonnegative scalar multiple of the identity has a nonnegative real scalar. -/
theorem exists_nnreal_of_smul_one_nonneg {c : ℂ} (h : 0 ≤ c • (1 : H →L[ℂ] H)) :
    ∃ r : ℝ≥0, c = (r : ℂ) := by
  have hsa : IsSelfAdjoint (c • (1 : H →L[ℂ] H)) := IsSelfAdjoint.of_nonneg h
  have h1 : (star c - c) • (1 : H →L[ℂ] H) = 0 := by
    have := hsa.star_eq
    rw [star_smul, star_one] at this
    rw [sub_smul, this, sub_self]
  have h2 : star c = c := by
    rcases smul_eq_zero.mp h1 with h2 | h2
    · exact sub_eq_zero.mp h2
    · exact absurd h2 one_ne_zero
  have h3 : c = (c.re : ℂ) := (Complex.conj_eq_iff_re.mp h2).symm
  have h4 : 0 ≤ c.re := by
    have : algebraMap ℝ (H →L[ℂ] H) 0 ≤ algebraMap ℝ (H →L[ℂ] H) c.re := by
      rw [map_zero, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, ← h3]
      exact h
    exact algebraMap_le_algebraMap.mp this
  exact ⟨⟨c.re, h4⟩, h3⟩

/-- The index of a conditional expectation is the scalar of any Pimsner–Popa basis with scalar
sum. -/
theorem quasiBasisIndex_eq (hE : IsExpectation N M E) {ι : Type*} [Fintype ι]
    {b : ι → H →L[ℂ] H} (hb : IsQuasiBasis M E b) {r : ℝ≥0}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) : quasiBasisIndex M E = r := by
  refine le_antisymm ?_ ?_
  · refine iInf₂_le_of_le r ⟨Fintype.card ι, b ∘ (Fintype.equivFin ι).symm, hb.reindex _, ?_⟩
      le_rfl
    rw [← hr]
    exact Equiv.sum_comp (Fintype.equivFin ι).symm fun i => b i * star (b i)
  · refine le_iInf₂ fun s hs => ?_
    obtain ⟨n, c, hc, hs⟩ := hs
    have h := hb.sum_mul_star_eq hE hc
    rw [hr, hs] at h
    have : (r : ℝ) = (s : ℝ) := real_smul_one_injective h
    have : r = s := by exact_mod_cast this
    rw [this]

omit [Nontrivial H] in
/-- A finite index is attained by a basis. -/
theorem exists_basis_of_quasiBasisIndex_ne_top (h : quasiBasisIndex M E ≠ ⊤) :
    ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H) (r : ℝ≥0), IsQuasiBasis M E b ∧
      ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H) := by
  by_contra hne
  apply h
  unfold quasiBasisIndex
  refine iInf₂_eq_top.mpr fun r hr => ?_
  obtain ⟨n, b, hb, hs⟩ := hr
  exact absurd ⟨n, b, r, hb, hs⟩ hne

/-- The index of a conditional expectation is at least one. -/
theorem one_le_quasiBasisIndex (hE : IsExpectation N M E) : 1 ≤ quasiBasisIndex M E := by
  by_cases h : quasiBasisIndex M E = ⊤
  · rw [h]; exact le_top
  · obtain ⟨n, b, r, hb, hr⟩ := exists_basis_of_quasiBasisIndex_ne_top h
    rw [quasiBasisIndex_eq hE hb hr]
    have := hb.one_le hE hr
    exact_mod_cast this

/-- The index of a conditional expectation of `M` onto `N` is one exactly when `N = M`. -/
theorem quasiBasisIndex_eq_one_iff (hE : IsExpectation N M E) :
    quasiBasisIndex M E = 1 ↔ N = M := by
  constructor
  · intro h
    have hne : quasiBasisIndex M E ≠ ⊤ := by rw [h]; exact ENNReal.one_ne_top
    obtain ⟨n, b, r, hb, hr⟩ := exists_basis_of_quasiBasisIndex_ne_top hne
    have h1 := quasiBasisIndex_eq hE hb hr
    rw [h] at h1
    have h2 : r = 1 := by exact_mod_cast h1.symm
    rw [h2] at hr
    exact hb.eq_of_sum_eq_one hE (by simpa using hr)
  · intro h
    have hb : IsQuasiBasis M E (fun _ : Fin 1 => (1 : H →L[ℂ] H)) := by
      refine ⟨fun _ => one_mem M, fun x hx => ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, star_one, one_mul]
      exact hE.map_of_mem (h ▸ hx)
    have := quasiBasisIndex_eq hE hb (r := 1) (by simp)
    simpa using this

/-- Multiplicativity of the index along `N ≤ M ≤ P` when `M` has trivial centre. -/
theorem quasiBasisIndex_comp (hE : IsExpectation N M E)
    (hF : IsExpectation M P F)
    (hM : ∀ z ∈ M, (∀ x ∈ M, x * z = z * x) → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H)) :
    quasiBasisIndex P (E ∘ F) = quasiBasisIndex P F * quasiBasisIndex M E := by
  have hEF := hE.comp hF
  by_cases h : quasiBasisIndex P (E ∘ F) = ⊤
  · rw [h]
    by_contra hne
    have hne' := Ne.symm hne
    have hF1 : quasiBasisIndex P F ≠ ⊤ := by
      intro hF1
      rw [hF1, ENNReal.top_mul] at hne'
      · exact hne' rfl
      · exact (lt_of_lt_of_le zero_lt_one (one_le_quasiBasisIndex hE)).ne'
    have hE1 : quasiBasisIndex M E ≠ ⊤ := by
      intro hE1
      rw [hE1, ENNReal.mul_top] at hne'
      · exact hne' rfl
      · exact (lt_of_lt_of_le zero_lt_one (one_le_quasiBasisIndex hF)).ne'
    obtain ⟨n, b, r, hb, hr⟩ := exists_basis_of_quasiBasisIndex_ne_top hE1
    obtain ⟨m, c, s, hc, hs⟩ := exists_basis_of_quasiBasisIndex_ne_top hF1
    have hbc := hb.comp hF hc
    have hsum : ∑ p : Fin m × Fin n, (c p.1 * b p.2) * star (c p.1 * b p.2) =
        ((r * s : ℝ≥0) : ℂ) • (1 : H →L[ℂ] H) := by
      rw [IsQuasiBasis.comp_sum (c := c) (r := r) (by exact_mod_cast hr), hs, smul_smul]
      push_cast
      rfl
    have := quasiBasisIndex_eq hEF hbc hsum
    rw [h] at this
    exact ENNReal.coe_ne_top this.symm
  · obtain ⟨k, w, s, hw, hs⟩ := exists_basis_of_quasiBasisIndex_ne_top h
    have hb := hw.of_comp_left hE hF
    have hZ : ∑ k, F (w k) * star (F (w k)) ∈ M :=
      sum_mem fun i _ => mul_mem (hb.mem i) (star_mem (hb.mem i))
    obtain ⟨c, hc⟩ := hM _ hZ fun x hx => hb.sum_mul_star_comm hE hx
    have hc0 : 0 ≤ c • (1 : H →L[ℂ] H) := by
      rw [← hc]
      exact Finset.sum_nonneg fun i _ => mul_star_self_nonneg _
    obtain ⟨r, rfl⟩ := exists_nnreal_of_smul_one_nonneg hc0
    have hr1 : (1 : ℝ) ≤ r := hb.one_le hE hc
    have hr0 : (0 : ℝ) < r := lt_of_lt_of_le zero_lt_one hr1
    have hw' := hw.of_comp_right hE hF hb hc hr0
    have hsum : ∑ k, ((((Real.sqrt r)⁻¹ : ℝ) : ℂ) • w k) *
        star ((((Real.sqrt r)⁻¹ : ℝ) : ℂ) • w k) = ((r⁻¹ * s : ℝ≥0) : ℂ) • (1 : H →L[ℂ] H) := by
      rw [IsQuasiBasis.of_comp_right_sum hr0, hs, smul_smul]
      push_cast
      rfl
    rw [quasiBasisIndex_eq hEF hw hs, quasiBasisIndex_eq hE hb hc, quasiBasisIndex_eq hF hw' hsum,
      ← ENNReal.coe_mul]
    congr 1
    have hr0' : r ≠ 0 := by
      intro h0
      rw [h0] at hr0
      exact lt_irrefl _ hr0
    rw [mul_comm r⁻¹ s, mul_assoc, inv_mul_cancel₀ hr0', mul_one]

/-- The index of an expectation of a factor `M` onto a subfactor `N`, on a nonzero space, is the
infimum over its quasi-bases. -/
theorem kosakiIndex_eq_quasiBasisIndex (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hE : IsExpectation N M E) : kosakiIndex N M E = quasiBasisIndex M E :=
  iInf_pos ⟨inferInstance, hN, hM, hE⟩

omit [Nontrivial H] in
/-- The index of a map that is no expectation of `M` onto `N` is infinite. -/
theorem kosakiIndex_eq_top (hE : ¬ IsExpectation N M E) : kosakiIndex N M E = ⊤ :=
  iInf_neg fun h => hE h.2.2.2

omit [Nontrivial H] in
/-- The index is infinite, by default, when one of the two algebras is not a factor. -/
theorem kosakiIndex_eq_top_of_not_isFactor (h : ¬ (N.IsFactorB ∧ M.IsFactorB)) :
    kosakiIndex N M E = ⊤ :=
  iInf_neg fun h' => h ⟨h'.2.1, h'.2.2.1⟩

omit [Nontrivial H] in
/-- The index is infinite, by default, on the zero space. -/
theorem kosakiIndex_eq_top_of_subsingleton [Subsingleton H] : kosakiIndex N M E = ⊤ :=
  iInf_neg fun h' => not_nontrivial H h'.1

omit [Nontrivial H] in
/-- A finite index forces the space to be nonzero. -/
theorem nontrivial_of_kosakiIndex_ne_top (h : kosakiIndex N M E ≠ ⊤) : Nontrivial H :=
  not_subsingleton_iff_nontrivial.1 fun _ => h kosakiIndex_eq_top_of_subsingleton

end Index

namespace IsPimsnerPopaBasis

variable {τ : (H →L[ℂ] H) → ℂ} {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}

/-- The smaller algebra of a Pimsner–Popa basis is a factor of type II₁. -/
theorem isIIOneFactor_left (hb : IsPimsnerPopaBasis N M τ E b) : N.IsIIOneFactor := hb.1

/-- The larger algebra of a Pimsner–Popa basis is a factor of type II₁. -/
theorem isIIOneFactor_right (hb : IsPimsnerPopaBasis N M τ E b) : M.IsIIOneFactor := hb.2.1

/-- A Pimsner–Popa basis belongs to an inclusion. -/
theorem le (hb : IsPimsnerPopaBasis N M τ E b) : N ≤ M := hb.2.2.1

/-- A Pimsner–Popa basis belongs to an inclusion of finite Jones index. -/
theorem jonesIndex_ne_top (hb : IsPimsnerPopaBasis N M τ E b) :
    VonNeumannAlgebra.jonesIndex N M ≠ ⊤ := hb.2.2.2.1

/-- The map of a Pimsner–Popa basis is the conditional expectation that preserves the trace. -/
theorem isConditionalExpectation (hb : IsPimsnerPopaBasis N M τ E b) :
    IsConditionalExpectation N M τ E := hb.2.2.2.2.1

/-- The map of a Pimsner–Popa basis is a conditional expectation. -/
theorem isExpectation (hb : IsPimsnerPopaBasis N M τ E b) : IsExpectation N M E :=
  hb.2.2.2.2.1.isExpectation

/-- A Pimsner–Popa basis is a quasi-basis for its conditional expectation: every `x` in `M` is
`∑ i, b i * E (star (b i) * x)`. -/
theorem isQuasiBasis (hb : IsPimsnerPopaBasis N M τ E b) : IsQuasiBasis M E b := hb.2.2.2.2.2

end IsPimsnerPopaBasis

/-- For factors `N ≤ M` of type II₁ of finite Jones index, a finite quasi-basis for the
conditional expectation of `M` onto `N` that preserves the trace is a Pimsner–Popa basis. -/
theorem IsQuasiBasis.isPimsnerPopaBasis {τ : (H →L[ℂ] H) → ℂ} {ι : Type*} [Fintype ι]
    {b : ι → H →L[ℂ] H} (hb : IsQuasiBasis M E b) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) (hE : IsConditionalExpectation N M τ E) :
    IsPimsnerPopaBasis N M τ E b :=
  ⟨hN, hM, hE.isExpectation.le, hfin, hE, hb⟩

end Subfactor
