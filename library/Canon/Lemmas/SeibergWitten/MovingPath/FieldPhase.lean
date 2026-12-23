/-
The phase of a solution for a moving field in coordinates.
-/
import Canon.Lemmas.SeibergWitten.LargeField.VortexChart
import Canon.Lemmas.SeibergWitten.LargeField.WeakTorsion
import Canon.Lemmas.SeibergWitten.MovingPath.ChartDerivatives
import Canon.Lemmas.SeibergWitten.MovingPath.FieldCoordinate
import Canon.Lemmas.SeibergWitten.MovingPath.Holomorphic
import Canon.Lemmas.SeibergWitten.MovingPath.PointBounds
import Canon.Lemmas.SeibergWitten.VortexPosition.WeakCurvature

/-!
# The phase of a solution for a moving field

In coordinates the part of a solution along the vacuum is nearly holomorphic, so its phase is
conjugate to the logarithm of its length. The difference is a one-form that depends only on the
field, up to functions as small as the difference of the solution from the vacuum and their
derivatives. For a path of spinors that does not solve the Dirac equation there is one more term.

This uses the Dirac equation and the size of the spinors, but not the equation for the curvature. So
it is also true for the vacuum.

## Main definitions

* `SeibergWitten.MovingPath.HasBoundedSpinorAt`: the properties of the spinors that are used.
* `SeibergWitten.MovingPath.fieldPhase he l v Φ J x p`: the value of this one-form.
* `SeibergWitten.MovingPath.diracPhase he u l v z Φ x p`: the term from the Dirac operator.
* `SeibergWitten.MovingPath.IsNearVacuumAt`: spinors near the vacuum.

## Main result

* `SeibergWitten.MovingPath.IsBoundedAt.isNearVacuumAt`: solutions are near the vacuum.
* `SeibergWitten.MovingPath.exists_abs_phaseAlong_sub_le`
-/

open Complex EmbeddedContact Filter Manifold FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.MovingPath

section Algebra

variable {v n : Fin 3 → ℝ} {α q : ℍ[ℝ]}

/-- **The algebra at a point.** If the derivatives `X` of `α` are in the line `v X = X n` up to
`q α`, then the difference from complex linear derivatives is given by the Dirac operator. -/
private theorem inner_sum_inner_smul_add (hα : imQ v * α = α * imQ n)
    {X q : Option (Fin 3) → ℍ[ℝ]} (hX : ∀ i, imQ v * X i = X i * imQ n - q i * α) (ξ : ℍ[ℝ]) :
    ⟪α, ∑ i, ⟪imQ v * ξ, pathUnit i⟫ • X i + (∑ i, ⟪ξ, pathUnit i⟫ • X i) * imQ n⟫ =
      ‖α‖ ^ 2 * ((∑ i, (pathUnit i * star ξ * q i).re) / 2) -
        ⟪α * imQ n, ξ * ∑ i, star (pathUnit i) * X i⟫ := by
  have h1 (ξ : ℍ[ℝ]) (i : Option (Fin 3)) : (2 : ℝ) • ⟪ξ, pathUnit i⟫ • X i =
      pathUnit i * star ξ * X i + ξ * (star (pathUnit i) * X i) := by
    have h3 : ((2 * ⟪ξ, pathUnit i⟫ : ℝ) : ℍ[ℝ]) =
        ξ * star (pathUnit i) + pathUnit i * star ξ := by
      rw [Quaternion.inner_def, ← Quaternion.self_add_star', star_mul, star_star]
    rw [smul_smul, ← Quaternion.coe_mul_eq_smul, h3]
    noncomm_ring
  have h2 (i : Option (Fin 3)) : 2 * ⟪α, ⟪imQ v * ξ, pathUnit i⟫ • X i⟫ -
      2 * ⟪α * imQ n, ⟪ξ, pathUnit i⟫ • X i⟫ = ‖α‖ ^ 2 * (pathUnit i * star ξ * q i).re -
        2 * ⟪α * imQ n, ξ * (star (pathUnit i) * X i)⟫ := by
    have h3 : ⟪α, pathUnit i * star ξ * q i * α⟫ = ‖α‖ ^ 2 * (pathUnit i * star ξ * q i).re := by
      have h4 := inner_mul_mul_right 1 (pathUnit i * star ξ * q i) α
      rw [one_mul] at h4
      rw [h4, Quaternion.inner_def, one_mul, Quaternion.re_star]
    have h4 : pathUnit i * star (imQ v * ξ) * X i =
        pathUnit i * star ξ * q i * α - pathUnit i * star ξ * X i * imQ n := by
      rw [star_mul, star_imQ, mul_neg, mul_neg, neg_mul, mul_assoc, mul_assoc (star ξ), hX]
      noncomm_ring
    have h5 : ⟪α, imQ v * ξ * (star (pathUnit i) * X i)⟫ =
        -⟪α * imQ n, ξ * (star (pathUnit i) * X i)⟫ := by
      rw [mul_assoc, ← hα, inner_imQ_mul, neg_neg]
    rw [← real_inner_smul_right, ← real_inner_smul_right, h1, h1, h4, inner_add_right,
      inner_add_right, inner_sub_right, h3, h5, ← neg_eq_iff_eq_neg.2 (inner_mul_imQ n α _)]
    ring
  have h3 : ⟪α, (∑ i, ⟪ξ, pathUnit i⟫ • X i) * imQ n⟫ =
      -⟪α * imQ n, ∑ i, ⟪ξ, pathUnit i⟫ • X i⟫ := by
    rw [inner_mul_imQ, neg_neg]
  have h4 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h2 i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum] at h4
  rw [inner_add_right, h3]
  linarith

/-- The Hermitian product in terms of the real one. -/
private theorem re_conj_spinorInner_mul (hn : n ⬝ᵥ n = 1) (hq1 : ‖q‖ = 1)
    (hq : imQ v * q = q * imQ n) (hα : imQ v * α = α * imQ n) (P : ℍ[ℝ]) :
    (conj (spinorInner n α q) * spinorInner n P q).re = ⟪α, P⟫ := by
  have h1 : ⟪q * imQ n, P⟫ = -⟪P * imQ n, q⟫ := by rw [inner_mul_imQ, real_inner_comm]
  conv_rhs => rw [eq_inner_smul_sub hn hq1 hq hα]
  rw [spinorInner_eq, spinorInner_eq, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    h1, real_inner_comm P q]
  simp

end Algebra

private theorem abs_re_le_norm (x : ℍ[ℝ]) : |x.re| ≤ ‖x‖ := by
  simpa [Quaternion.inner_def] using abs_real_inner_le_norm x 1

/-- The function `1 / t`, cut off, near `1`. -/
private theorem abs_cutInverse_sub_one_le (t : ℝ) (ht : 0 ≤ t) :
    |cutInverse t - 1| ≤ 12 * |1 - t| ∧ |t * cutInverse t - 1| ≤ 4 * |1 - t| := by
  rw [mul_cutInverse]
  obtain h | h := le_total (3 / 4) t
  · have h1 : Real.smoothTransition (8 * t - 5) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have h2 : cutInverse t - 1 = (1 - t) / t := by
      rw [cutInverse, h1]
      field_simp
    rw [h1, sub_self, abs_zero, h2, abs_div, abs_of_nonneg ht, div_le_iff₀ (by linarith)]
    have h3 := abs_nonneg (1 - t)
    exact ⟨by nlinarith, by positivity⟩
  · have h1 : 1 / 4 ≤ |1 - t| := le_abs.2 (.inl (by linarith))
    have h2 := abs_le.1 (abs_cutInverse_le t)
    have h3 := Real.smoothTransition.nonneg (8 * t - 5)
    have h4 := Real.smoothTransition.le_one (8 * t - 5)
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

variable (he u) in
/-- The spinor of the path `z` is near the vacuum of the field `l v`: the part across it and the
difference of the squares of the lengths are as small as `m`, and the derivatives are bounded. -/
structure IsNearVacuumAt (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ) (S m : ℝ)
    (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) : Prop where
  smooth : MonopoleFloer.IsSmoothFamily z
  abs_sub_le : |1 - ‖alphaField he u v z t y‖ ^ 2 / l t y| ≤ m
  norm_alphaField_le : ‖alphaField he u v z t y‖ ≤ S
  norm_betaField_le : ‖betaField he u v z t y‖ ≤ S * m
  norm_covariantPath_betaField_le (i : Option (Fin 3)) :
    ‖covariantPath he u (fun t => (z t).1) i (betaField he u v z) t y‖ ≤ S
  norm_covariantPath_alphaField_mul_le (i : Option (Fin 3)) :
    ‖covariantPath he u (fun t => (z t).1) i (alphaField he u v z) t y‖ *
      ‖betaField he u v z t y‖ ≤ S * m
  norm_sum_le : ‖∑ i, star (pathUnit i) *
    covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y‖ ≤ S

theorem IsNearVacuumAt.mono {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {S S' m m' t : ℝ}
    {z : ℝ → MonopoleFloer.Field Y} {y : Y} (h : IsNearVacuumAt he u l v S m z t y) (hS : S ≤ S')
    (hm : m ≤ m') : IsNearVacuumAt he u l v S' m' z t y :=
  have h1 := mul_le_mul hS hm ((abs_nonneg _).trans h.abs_sub_le)
    (((norm_nonneg _).trans h.norm_alphaField_le).trans hS)
  ⟨h.smooth, h.abs_sub_le.trans hm, h.norm_alphaField_le.trans hS, h.norm_betaField_le.trans h1,
    fun i => (h.norm_covariantPath_betaField_le i).trans hS, fun i =>
      (h.norm_covariantPath_alphaField_mul_le i).trans h1, h.norm_sum_le.trans hS⟩

/-- The Dirac equation in terms of the units. -/
private theorem sum_star_mul_eq_zero {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y}
    (h : covariantPath he u (fun t => (z t).1) none (fun t => (z t).2) t y =
      ∑ k : Fin 3, imQ (Pi.single k 1) *
        covariantPath he u (fun t => (z t).1) (some k) (fun t => (z t).2) t y) :
    ∑ i, star (pathUnit i) *
      covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y = 0 := by
  rw [Fintype.sum_option, h]
  simp [pathUnit, star_imQ]

section Point

variable {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y} {D κ r t : ℝ}
  {y : Y}

variable (he u l v) in
/-- At the time `t` and the point `y` the spinors of the smooth path `z` solve the Dirac equation,
and they have the expected size. -/
structure HasBoundedSpinorAt (κ r : ℝ) (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) : Prop where
  smooth : MonopoleFloer.IsSmoothFamily z
  covariantPath_none : covariantPath he u (fun t => (z t).1) none (fun t => (z t).2) t y =
    ∑ k : Fin 3, imQ (Pi.single k 1) *
      covariantPath he u (fun t => (z t).1) (some k) (fun t => (z t).2) t y
  defect_nonneg : 0 ≤ defect l z t y + κ / r
  norm_sq_betaField_le : r * ‖betaField he u v z t y‖ ^ 2 ≤ κ * (defect l z t y + κ / r)
  gradientNorm_sq_le : gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 ≤
    κ * r * (defect l z t y + κ / r)
  gradientNorm_sq_betaField_le :
    gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y ^ 2 ≤ κ

theorem IsBoundedAt.hasBoundedSpinorAt (h : IsBoundedAt he u l v κ r z t y) :
    HasBoundedSpinorAt he u l v κ r z t y :=
  ⟨h.smooth, h.covariantPath_none, h.defect_nonneg, h.norm_sq_betaField_le, h.gradientNorm_sq_le,
    h.gradientNorm_sq_betaField_le⟩

include hdir hn in
/-- The sizes of the two parts of the spinor and of their derivatives. -/
private theorem sizes_le (hr : 1 ≤ r) (hv : IsFieldAt e D l v t y)
    (hz : HasBoundedSpinorAt he u l v κ r z t y) :
    let m := |1 - ‖alphaField he u v z t y‖ ^ 2 / l t y| + 1 / r
    let S := (2 * κ + 2) * (D + κ)
    1 ≤ S ∧ ‖alphaField he u v z t y‖ ≤ S ∧ ‖betaField he u v z t y‖ ≤ S * m ∧
      (∀ i, ‖covariantPath he u (fun t => (z t).1) i (betaField he u v z) t y‖ ≤ S) ∧
      ∀ i, ‖covariantPath he u (fun t => (z t).1) i (alphaField he u v z) t y‖ *
        ‖betaField he u v z t y‖ ≤ S * m := by
  intro m S
  have hκ := (sq_nonneg _).trans hz.gradientNorm_sq_betaField_le
  obtain ⟨hD, hl, hlD⟩ := hv.length_bounds
  have hr0 : 0 < r := one_pos.trans_le hr
  have hm : 1 / r ≤ m := le_add_of_nonneg_left (abs_nonneg _)
  have hr1 : 0 < 1 / r := by positivity
  have hm0 : 0 < m := hr1.trans_le hm
  have h1 : ‖(z t).2 y‖ ^ 2 = ‖alphaField he u v z t y‖ ^ 2 + ‖betaField he u v z t y‖ ^ 2 :=
    norm_sq_eq hv.eventually_dotProduct_self.self_of_nhds (hn y)
  have h2 := hz.defect_nonneg
  have h3 := hz.norm_sq_betaField_le
  have h4 := hz.gradientNorm_sq_le
  have h5 := hz.gradientNorm_sq_betaField_le
  set a := ‖alphaField he u v z t y‖
  set b := ‖betaField he u v z t y‖
  set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y
  set B := gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y
  set X := defect l z t y + κ / r with hX
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hG : 0 ≤ G := gradientNorm_nonneg _ _
  have hB : 0 ≤ B := gradientNorm_nonneg _ _
  have hκr : κ / r = κ * (1 / r) := div_eq_mul_one_div κ r
  have hX1 : X ≤ (D + κ) * m := by
    have e1 : l t y - a ^ 2 ≤ D * |1 - a ^ 2 / l t y| := by
      have e2 : l t y - a ^ 2 = l t y * (1 - a ^ 2 / l t y) := by field_simp
      rw [e2]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hl.le).trans
        (mul_le_mul_of_nonneg_right hlD (abs_nonneg _))
    have e2 : κ * (1 / r) ≤ κ * m := by gcongr
    have e3 : D * |1 - a ^ 2 / l t y| ≤ D * m := by
      gcongr
      exact le_add_of_nonneg_right hr1.le
    rw [hX, defect, h1, hκr]
    linarith [sq_nonneg b]
  have hS : D + κ ≤ S := le_mul_of_one_le_left (by linarith) (by linarith)
  have hS1 : 2 * κ + 2 ≤ S := le_mul_of_one_le_right (by linarith) (by linarith)
  have hb1 : b ≤ (D + κ) * m := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have e1 : b ^ 2 ≤ κ * X * (1 / r) := by
      rw [mul_one_div, le_div_iff₀ hr0]
      linarith
    calc b ^ 2 ≤ κ * X * (1 / r) := e1
      _ ≤ (D + κ) * ((D + κ) * m) * m := by gcongr; linarith
      _ = ((D + κ) * m) ^ 2 := by ring
  have hbG : b * G ≤ κ * X := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have e1 : b ^ 2 ≤ κ * X / r := by
      rw [le_div_iff₀ hr0]
      linarith
    calc (b * G) ^ 2 = b ^ 2 * G ^ 2 := mul_pow _ _ _
      _ ≤ κ * X / r * (κ * r * X) := mul_le_mul e1 h4 (sq_nonneg G) (by positivity)
      _ = (κ * X) ^ 2 := by field_simp
  have hB1 : B ≤ κ + 1 := by nlinarith [sq_nonneg (B - 1)]
  refine ⟨by linarith, ?_, hb1.trans (by gcongr), fun i =>
    (norm_covariantPath_le i _ _).trans (by linarith), fun i => ?_⟩
  · refine (abs_le_of_sq_le_sq' (b := D + κ) ?_ (by linarith)).2.trans hS
    have e1 : κ / r ≤ κ := div_le_self hκ hr
    have e2 : a ^ 2 ≤ D + κ := by
      rw [hX, defect, h1] at h2
      linarith [sq_nonneg b]
    nlinarith
  · have e1 : alphaField he u v z = fun t y => (z t).2 y - betaField he u v z t y :=
      funext fun t => funext fun y => eq_sub_of_add_eq (alphaField_add_betaField t y)
    have e2 := gradientNorm_sub_le (he := he) (u := u) (a := fun t => (z t).1)
      (f := fun t => (z t).2) hz.smooth.2
      (isSmoothFunctionFamily_betaField (he := he) (u := u) hdir hv.smooth_direction hz.smooth) t y
    rw [← e1] at e2
    calc _ ≤ (G + B) * b := by
          gcongr
          exact (norm_covariantPath_le i _ _).trans e2
      _ = b * G + B * b := by ring
      _ ≤ κ * ((D + κ) * m) + (κ + 1) * ((D + κ) * m) :=
          add_le_add (hbG.trans (mul_le_mul_of_nonneg_left hX1 hκ))
            (mul_le_mul hB1 hb1 hb (by positivity))
      _ ≤ S * m := by
          have : 0 ≤ (D + κ) * m := by positivity
          simp only [S]
          linarith

include hdir hn in
/-- Spinors of the expected size that solve the Dirac equation are near the vacuum. -/
theorem HasBoundedSpinorAt.isNearVacuumAt (hr : 1 ≤ r) (hv : IsFieldAt e D l v t y)
    (hz : HasBoundedSpinorAt he u l v κ r z t y) :
    IsNearVacuumAt he u l v ((2 * κ + 2) * (D + κ))
      (|1 - ‖alphaField he u v z t y‖ ^ 2 / l t y| + 1 / r) z t y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sizes_le hdir hn hr hv hz
  refine ⟨hz.smooth, le_add_of_nonneg_right (one_div_nonneg.2 (zero_le_one.trans hr)), h2, h3, h4,
    h5, ?_⟩
  rw [sum_star_mul_eq_zero hz.covariantPath_none, norm_zero]
  exact zero_le_one.trans h1

include hdir hn in
/-- **Solutions are near the vacuum.** -/
theorem IsBoundedAt.isNearVacuumAt (hr : 1 ≤ r) (hv : IsFieldAt e D l v t y)
    (hz : IsBoundedAt he u l v κ r z t y) :
    IsNearVacuumAt he u l v ((2 * κ + 2) * (D + κ))
      (|1 - ‖alphaField he u v z t y‖ ^ 2 / l t y| + 1 / r) z t y :=
  hz.hasBoundedSpinorAt.isNearVacuumAt hdir hn hr hv

include hdir in
/-- The Dirac operator on the two parts of the spinor. -/
private theorem sum_star_mul_alphaField (hv : IsSmoothFunctionFamily v)
    (hz : MonopoleFloer.IsSmoothFamily z) :
    ∑ i, star (pathUnit i) * covariantPath he u (fun t => (z t).1) i (alphaField he u v z) t y =
      (∑ i, star (pathUnit i) *
        covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y) - ∑ i, star (pathUnit i) *
          covariantPath he u (fun t => (z t).1) i (betaField he u v z) t y := by
  have h1 : (fun t => (z t).2) = fun t y => alphaField he u v z t y + betaField he u v z t y :=
    funext fun t => funext fun y => (alphaField_add_betaField t y).symm
  simp only [h1, covariantPath_add _ (isSmoothFunctionFamily_alphaField hdir hv hz)
    (isSmoothFunctionFamily_betaField hdir hv hz), mul_add, Finset.sum_add_distrib,
    add_sub_cancel_right]

end Point

variable (he) in
/-- The terms of the phase of a solution that depend only on the field. -/
def fieldPhase (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ) (Φ : ℂ × ℂ → ℝ × Y)
    (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (x p : ℂ × ℂ) : ℝ :=
  (∑ i, (pathUnit i * star (boxQuaternion he Φ p x) *
    unitPath he i (fun t y => imQ (v t y)) (Φ p).1 (Φ p).2).re) / 2 -
      (∑ i, boxComponent he Φ p i (J p x) * pathDeriv e i l (Φ p).1 (Φ p).2) /
        (2 * l (Φ p).1 (Φ p).2)

variable (he u) in
/-- The term of the phase of a path of spinors that comes from the Dirac operator. -/
def diracPhase (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y)
    (Φ : ℂ × ℂ → ℝ × Y) (x p : ℂ × ℂ) : ℝ :=
  ⟪alphaField he u v z (Φ p).1 (Φ p).2 * imQ (direction he u (Φ p).2),
    boxQuaternion he Φ p x * ∑ i, star (pathUnit i) * covariantPath he u (fun t => (z t).1) i
      (fun t => (z t).2) (Φ p).1 (Φ p).2⟫ / l (Φ p).1 (Φ p).2

/-- For solutions the last term is zero. -/
theorem IsPathAt.diracPhase_eq_zero {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ}
    {z : ℝ → MonopoleFloer.Field Y} {r : ℝ} {Φ : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ}
    (h : IsPathAt he u l v r z (Φ p).1 (Φ p).2) (x : ℂ × ℂ) : diracPhase he u l v z Φ x p = 0 := by
  rw [diracPhase, sum_star_mul_eq_zero h.covariantPath_none, mul_zero, inner_zero_right, zero_div]

section Chart

variable {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y} {D K S : ℝ}
  {V : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {q : ℂ × ℂ → ℍ[ℝ]}
  {m : ℂ × ℂ → ℝ} (hV : IsOpen V) (hΦ : IsFieldChart he v K V Φ J) (hq : ContDiffOn ℝ ∞ q V)
  (hq1 : ∀ p ∈ V, ‖q p‖ = 1 ∧
    imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2))
  (H : ∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
    IsNearVacuumAt he u l v S (m p) z (Φ p).1 (Φ p).2)

include hdir hn hV hΦ hq hq1 H in
/-- The difference from a holomorphic function in terms of the part across the vacuum. -/
private theorem re_conj_mul_sub_eq {p : ℂ × ℂ} (hp : p ∈ V) (x : ℂ × ℂ) :
    let w := fieldCoordinate he u l z Φ q
    let A := lineConnection he u (fun t => (z t).1) Φ q
    (conj (w p) * (covariantDeriv A w p (J p x) - I * covariantDeriv A w p x)).re =
      ‖w p‖ ^ 2 * fieldPhase he l v Φ J x p - diracPhase he u l v z Φ x p +
        ⟪alphaField he u v z (Φ p).1 (Φ p).2 * imQ (direction he u (Φ p).2),
          boxQuaternion he Φ p x * ∑ i, star (pathUnit i) * covariantPath he u (fun t => (z t).1) i
            (betaField he u v z) (Φ p).1 (Φ p).2⟫ / l (Φ p).1 (Φ p).2 := by
  intro w A
  obtain ⟨h1, h2⟩ := H p hp
  have hl (p) (hp : p ∈ V) := (H p hp).1.length_bounds.2.1
  have hv1 (p) (hp : p ∈ V) := (H p hp).1.eventually_dotProduct_self.self_of_nhds
  have hα : imQ (v (Φ p).1 (Φ p).2) * alphaField he u v z (Φ p).1 (Φ p).2 =
      alphaField he u v z (Φ p).1 (Φ p).2 * imQ (direction he u (Φ p).2) :=
    imQ_mul_alphaPart (hv1 p hp) (hn _)
  have k1 (x : ℂ × ℂ) := covariantDeriv_fieldCoordinate hn hdir hΦ.contMDiffOn hq
    h1.smooth_length hl h2.smooth hV h1.smooth_direction hv1 hq1 hp x
  have hw := fieldCoordinate_eq (l := l) (z := z) hn (hv1 p hp) (hq1 p hp).2
  have hw2 : ‖w p‖ ^ 2 = ‖alphaField he u v z (Φ p).1 (Φ p).2‖ ^ 2 / l (Φ p).1 (Φ p).2 := by
    rw [norm_fieldCoordinate hn (hv1 p hp) (hq1 p hp).1 (hq1 p hp).2, div_pow,
      Real.sq_sqrt (hl p hp).le]
  have k2 (P : ℍ[ℝ]) : (conj (w p) * (spinorInner (direction he u (Φ p).2) P (q p) /
      √(l (Φ p).1 (Φ p).2))).re =
        ⟪alphaField he u v z (Φ p).1 (Φ p).2, P⟫ / l (Φ p).1 (Φ p).2 := by
    rw [← re_conj_spinorInner_mul (hn _) (hq1 p hp).1 (hq1 p hp).2 hα P, ← div_ofReal_re]
    congr 1
    simp only [w, hw, map_div₀, conj_ofReal]
    rw [div_mul_div_comm, ← ofReal_mul, Real.mul_self_sqrt (hl p hp).le]
  have k3 (a b : ℝ) : (conj (w p) * (a * w p - I * (b * w p))).re = ‖w p‖ ^ 2 * a := by
    have e1 : ‖w p‖ ^ 2 = (w p).re * (w p).re + (w p).im * (w p).im := by
      rw [← normSq_eq_norm_sq, normSq_apply]
    rw [e1]
    simp
    ring
  rw [k1, k1, mul_sub I, sub_sub_sub_comm, ← mul_div_assoc, ← sub_div,
    spinorInner_sub_I_mul (hn _), mul_sub, sub_re, k2, k3]
  simp only [← inner_boxQuaternion, hΦ.boxQuaternion_apply p hp]
  rw [inner_sum_inner_smul_add hα (fun i => imQ_mul_covariantPath_alphaField hdir
    h1.smooth_direction h2.smooth hn h1.eventually_dotProduct_self i),
    sum_star_mul_alphaField hdir h1.smooth_direction h2.smooth, mul_sub, inner_sub_right, hw2,
    fieldPhase, diracPhase]
  simp only [← inner_boxQuaternion, hΦ.boxQuaternion_apply p hp]
  ring

include hdir hn hV hΦ H in
/-- A product of the two parts of the spinor in coordinates, and its derivative along the frame. -/
private theorem abs_fderiv_correction_sub_le {p : ℂ × ℂ} (hp : p ∈ V) {c : ℍ[ℝ]} (hc : ‖c‖ = 1)
    (i : Option (Fin 3)) {Q : ℝ} (hQ : ∀ t y, ‖unitPath he i (fun _ _ => c) t y‖ ≤ Q) :
    let α := alphaField he u v z
    let β := betaField he u v z
    let f p := ⟪α (Φ p).1 (Φ p).2 * imQ (direction he u (Φ p).2), c * β (Φ p).1 (Φ p).2⟫ /
      l (Φ p).1 (Φ p).2
    ContDiffOn ℝ ∞ f V ∧ |f p| ≤ D * S ^ 2 * m p ∧
      |fderiv ℝ f p (boxFrame he Φ i p) -
        ⟪α (Φ p).1 (Φ p).2 * imQ (direction he u (Φ p).2),
          c * covariantPath he u (fun t => (z t).1) i β (Φ p).1 (Φ p).2⟫ / l (Φ p).1 (Φ p).2| ≤
        D * (S + S ^ 2 * Q + D ^ 2 * S ^ 2) * m p := by
  intro α β f
  obtain ⟨h1, h2⟩ := H p hp
  have hl (p) (hp : p ∈ V) := (H p hp).1.length_bounds.2.1
  obtain ⟨hD, hl0, -⟩ := h1.length_bounds
  have a1 := h2.norm_alphaField_le
  have a2 := h2.norm_betaField_le
  have a4 := h2.norm_covariantPath_alphaField_mul_le
  have hS : 0 ≤ S := (norm_nonneg _).trans a1
  have hα : IsSmoothFunctionFamily α :=
    isSmoothFunctionFamily_alphaField hdir h1.smooth_direction h2.smooth
  have hβ : IsSmoothFunctionFamily β :=
    isSmoothFunctionFamily_betaField hdir h1.smooth_direction h2.smooth
  have hαn : IsSmoothFunctionFamily fun t y => α t y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hα
      (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  have hc' : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => c := contMDiff_const
  have hcβ : IsSmoothFunctionFamily fun t y => c * β t y :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hc' hβ
  let b (t : ℝ) (y : Y) : ℝ := ⟪α t y * imQ (direction he u y), c * β t y⟫
  have hb : IsSmoothFunctionFamily b := isSmoothFunctionFamily_bilin (innerSL ℝ) hαn hcβ
  have hlV := contDiffOn_comp_box h1.smooth_length hΦ.contMDiffOn
  have hf : ContDiffOn ℝ ∞ f V :=
    (contDiffOn_comp_box hb hΦ.contMDiffOn).div hlV fun p hp => (hl p hp).ne'
  have hL : 1 / l (Φ p).1 (Φ p).2 ≤ D := (div_le_iff₀ hl0).2 h1.one_le
  have hm : 0 ≤ m p := (abs_nonneg _).trans h2.abs_sub_le
  have hb1 : |b (Φ p).1 (Φ p).2| ≤ S ^ 2 * m p := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul, norm_mul, norm_imQ (hn _), hc, mul_one, one_mul]
    exact (mul_le_mul a1 a2 (norm_nonneg _) hS).trans_eq (by ring)
  have hf1 : |f p| ≤ D * S ^ 2 * m p := by
    rw [show f p = b (Φ p).1 (Φ p).2 * (1 / l (Φ p).1 (Φ p).2) from div_eq_mul_one_div _ _, abs_mul,
      abs_of_pos (one_div_pos.2 hl0)]
    exact (mul_le_mul hb1 hL (by positivity) (by positivity)).trans_eq (by ring)
  refine ⟨hf, hf1, ?_⟩
  have hfp := (hf.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)
  have hlp := (hlV.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)
  have e1 := pathDeriv_box (he := he) hΦ.isBox hV hb (g := fun p => f p * l (Φ p).1 (Φ p).2)
    (fun p hp => (div_mul_cancel₀ _ (hl p hp).ne').symm) hp i
  have e2 := pathDeriv_box (he := he) hΦ.isBox hV h1.smooth_length (fun _ _ => rfl) hp i
  have e3 := congrFun (congrFun (pathDeriv_inner (he := he) (a := fun t => (z t).1) hdir hn i hαn
    hcβ) (Φ p).1) (Φ p).2
  rw [fderiv_fun_mul hfp hlp] at e1
  rw [covariantPath_mul_direction hdir hn i hα, covariantPath_mul hc' hβ] at e3
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ← e2] at e1
  set X := ⟪α (Φ p).1 (Φ p).2 * imQ (direction he u (Φ p).2), c * covariantPath he u
    (fun t => (z t).1) i β (Φ p).1 (Φ p).2⟫
  have e4 : fderiv ℝ f p (boxFrame he Φ i p) - X / l (Φ p).1 (Φ p).2 =
      (pathDeriv e i b (Φ p).1 (Φ p).2 - X - f p * pathDeriv e i l (Φ p).1 (Φ p).2) *
        (1 / l (Φ p).1 (Φ p).2) := by
    rw [e1]
    field_simp
    ring
  have e5 : |pathDeriv e i b (Φ p).1 (Φ p).2 - X| ≤ S * m p + S ^ 2 * Q * m p := by
    rw [show pathDeriv e i b (Φ p).1 (Φ p).2 = _ from e3, inner_add_right, ← add_assoc,
      add_sub_cancel_right]
    refine (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans ?_)
      ((abs_real_inner_le_norm _ _).trans ?_))
    · rw [norm_mul, norm_mul, norm_imQ (hn _), hc, mul_one, one_mul]
      exact a4 i
    · rw [norm_mul, norm_mul, norm_imQ (hn _), mul_one]
      have hQ0 := (norm_nonneg _).trans (hQ (Φ p).1 (Φ p).2)
      calc _ ≤ S * (Q * (S * m p)) := by gcongr; exact hQ _ _
        _ = _ := by ring
  have e6 : |f p * pathDeriv e i l (Φ p).1 (Φ p).2| ≤ D * S ^ 2 * m p * D := by
    rw [abs_mul]
    refine mul_le_mul hf1 ?_ (abs_nonneg _) (by positivity)
    exact (derivSize_pathDeriv_le 0 l i _ _).trans ((derivSize_mono (by simp) l _ _).trans
      h1.derivSize_length_le)
  rw [e4, abs_mul, abs_of_pos (one_div_pos.2 hl0), mul_comm]
  refine (mul_le_mul hL ((abs_sub _ _).trans (add_le_add e5 e6)) (abs_nonneg _)
    (by linarith)).trans_eq (by ring)

end Chart

/-- The derivatives of a constant quaternion are bounded. -/
private theorem exists_norm_unitPath_const_le [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ Q, 0 ≤ Q ∧ ∀ (i : Option (Fin 3)) (c : ℍ[ℝ]), ‖c‖ = 1 → ∀ t y,
      ‖unitPath he i (fun _ _ => c) t y‖ ≤ Q := by
  obtain ⟨L, hL, h1⟩ := exists_norm_le_of_continuous fun i =>
    (contMDiff_leftForm (he := he) i).continuous
  refine ⟨2 * L, by positivity, fun i c hc t y => ?_⟩
  rw [unitPath, pathDeriv_const, zero_add]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, hc, mul_one, one_mul]
  linarith [h1 i y]

include hdir hn in
/-- **The phase of a spinor near the vacuum** is conjugate to its length, up to terms that depend
only on the field, the term from the Dirac operator, and derivatives of small functions. -/
theorem exists_abs_phaseAlong_sub_le [CompactSpace Y] (D K S : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ l v z V Φ J q (m : ℂ × ℂ → ℝ), IsOpen V → IsFieldChart he v K V Φ J → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
    (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
      IsNearVacuumAt he u l v S (m p) z (Φ p).1 (Φ p).2) →
    let w := fieldCoordinate he u l z Φ q
    let A := lineConnection he u (fun t => (z t).1) Φ q
    ∃ f : Option (Fin 3) → Option (Fin 3) → ℂ × ℂ → ℝ, (∀ i k, ContDiffOn ℝ ∞ (f i k) V) ∧
      ∀ p ∈ V, (∀ i k, |f i k p| ≤ C * m p) ∧ ∀ x,
        |phaseAlong w A x p + 1 / 2 * fderiv ℝ (fun q => cutLog (‖w q‖ ^ 2)) p (J p x) -
          (fieldPhase he l v Φ J x p - diracPhase he u l v z Φ x p) - ∑ i, ∑ k,
            boxComponent he Φ p k x * fderiv ℝ (f i k) p (boxFrame he Φ i p)| ≤ C * ‖x‖ * m p := by
  obtain ⟨Q₁, hQ₁, k1⟩ := exists_norm_unitPath_imQ_le he D
  obtain ⟨Q₂, hQ₂, k2⟩ := exists_norm_unitPath_const_le he
  set C₁ := 2 * K * Q₁ + 2 * K * D ^ 2
  set C₂ := D * (S * (K * (4 * S)))
  set C₃ := 16 * (K * (D * (S + S ^ 2 * Q₂ + D ^ 2 * S ^ 2)))
  set C₄ := D * (S * (K * S))
  refine ⟨|D * S ^ 2| + |4 * C₁ + 12 * C₂ + C₃ + 12 * C₄|, by positivity,
    fun l v z V Φ J q m hV hΦ hq hq1 H => ?_⟩
  intro w A
  have hu (i k : Option (Fin 3)) : ‖pathUnit k * star (pathUnit i)‖ = 1 := by
    rw [norm_mul, norm_star, norm_pathUnit, norm_pathUnit, one_mul]
  have h1 {p} (hp : p ∈ V) (i k : Option (Fin 3)) :=
    abs_fderiv_correction_sub_le hdir hn hV hΦ H hp (hu i k) i (k2 i _ (hu i k))
  rcases V.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨fun _ _ _ => 0, fun _ _ => contDiffOn_const, fun p hp => absurd hp (notMem_empty p)⟩
  refine ⟨_, fun i k => (h1 hp₀ i k).1, fun p hp => ?_⟩
  obtain ⟨h2, h3⟩ := H p hp
  obtain ⟨hD, hl, -⟩ := h2.length_bounds
  have hK : 0 ≤ K := (norm_nonneg _).trans (hΦ.norm_iteratedFDeriv_le p hp 0 (by simp))
  have hv1 := h2.eventually_dotProduct_self.self_of_nhds
  have hw2 : ‖alphaField he u v z (Φ p).1 (Φ p).2‖ ^ 2 / l (Φ p).1 (Φ p).2 = ‖w p‖ ^ 2 := by
    rw [norm_fieldCoordinate hn hv1 (hq1 p hp).1 (hq1 p hp).2, div_pow, Real.sq_sqrt hl.le]
  have a1 := h3.norm_alphaField_le
  have a3 := h3.norm_covariantPath_betaField_le
  have hS : 0 ≤ S := (norm_nonneg _).trans a1
  have h4 := h1 hp
  have hm : |1 - ‖w p‖ ^ 2| ≤ m p := hw2 ▸ h3.abs_sub_le
  have hm0 : 0 ≤ m p := (abs_nonneg _).trans hm
  refine ⟨fun i k => (h4 i k).2.1.trans ?_, fun x => ?_⟩
  · gcongr
    exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hL : 1 / l (Φ p).1 (Φ p).2 ≤ D := (div_le_iff₀ hl).2 h2.one_le
  have hξ : ‖boxQuaternion he Φ p x‖ ≤ K * ‖x‖ := (boxQuaternion he Φ p).le_of_opNorm_le
    (by simpa using hΦ.norm_iteratedFDeriv_le p hp 0 (by simp)) x
  have hw : DifferentiableAt ℝ w p := ((contDiffOn_fieldCoordinate hdir hΦ.contMDiffOn hq
    h2.smooth_length (fun p hp => (H p hp).1.length_bounds.2.1) h3.smooth).contDiffAt
      (hV.mem_nhds hp)).differentiableAt (by simp)
  rw [phaseAlong_add_eq hw, re_conj_mul_sub_eq hdir hn hV hΦ hq hq1 H hp]
  set F := fieldPhase he l v Φ J x p with hFdef
  set X := ⟪alphaField he u v z (Φ p).1 (Φ p).2 * imQ (direction he u (Φ p).2),
    boxQuaternion he Φ p x * ∑ i, star (pathUnit i) * covariantPath he u (fun t => (z t).1) i
      (betaField he u v z) (Φ p).1 (Φ p).2⟫ with hX
  have hc (k : Option (Fin 3)) : |boxComponent he Φ p k x| ≤ K * ‖x‖ := by
    rw [← inner_boxQuaternion]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [norm_pathUnit, mul_one]
  have hc' (k : Option (Fin 3)) : |boxComponent he Φ p k (J p x)| ≤ K * ‖x‖ := by
    rw [← inner_boxQuaternion, hΦ.boxQuaternion_apply p hp]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [norm_pathUnit, mul_one, norm_mul, norm_imQ hv1, one_mul]
  have hF1 : |F| ≤ C₁ * ‖x‖ := by
    have e1 : |∑ i, (pathUnit i * star (boxQuaternion he Φ p x) *
        unitPath he i (fun t y => imQ (v t y)) (Φ p).1 (Φ p).2).re| ≤ 4 * (K * ‖x‖ * Q₁) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (K * ‖x‖ * Q₁)
        fun i _ => (abs_re_le_norm _).trans ?_).trans_eq (by simp))
      rw [norm_mul, norm_mul, norm_pathUnit, norm_star, one_mul]
      gcongr
      exact k1 l v _ _ h2 i
    have e2 : |∑ i, boxComponent he Φ p i (J p x) * pathDeriv e i l (Φ p).1 (Φ p).2| ≤
        4 * (K * ‖x‖ * D) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        (?_ : _ ≤ K * ‖x‖ * D)).trans_eq (by simp))
      rw [abs_mul]
      exact mul_le_mul (hc' i) ((derivSize_pathDeriv_le 0 l i _ _).trans
        ((derivSize_mono (by simp) l _ _).trans h2.derivSize_length_le)) (abs_nonneg _)
        (by positivity)
    rw [hFdef, fieldPhase]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_two, abs_of_pos (by positivity : 0 < 2 * l (Φ p).1 (Φ p).2)]
    have e3 : 4 * (K * ‖x‖ * D) / (2 * l (Φ p).1 (Φ p).2) =
        2 * (K * ‖x‖ * D) * (1 / l (Φ p).1 (Φ p).2) := by ring
    calc _ ≤ 4 * (K * ‖x‖ * Q₁) / 2 + 4 * (K * ‖x‖ * D) / (2 * l (Φ p).1 (Φ p).2) := by gcongr
      _ ≤ 4 * (K * ‖x‖ * Q₁) / 2 + 2 * (K * ‖x‖ * D) * D := by
        rw [e3]
        gcongr
      _ = _ := by ring
  have hP1 : |diracPhase he u l v z Φ x p| ≤ C₄ * ‖x‖ := by
    rw [diracPhase, div_eq_mul_one_div, abs_mul, abs_of_pos (one_div_pos.2 hl)]
    refine (mul_le_mul ((abs_real_inner_le_norm _ _).trans (?_ : _ ≤ S * (K * ‖x‖ * S))) hL
      (by positivity) (by positivity)).trans_eq (by ring)
    rw [norm_mul, norm_mul, norm_imQ (hn _), mul_one]
    gcongr
    exact h3.norm_sum_le
  set P := diracPhase he u l v z Φ x p
  have hX1 : |X / l (Φ p).1 (Φ p).2| ≤ C₂ * ‖x‖ := by
    rw [div_eq_mul_one_div, abs_mul, abs_of_pos (one_div_pos.2 hl)]
    have e1 : ‖∑ i, star (pathUnit i) * covariantPath he u (fun t => (z t).1) i
        (betaField he u v z) (Φ p).1 (Φ p).2‖ ≤ 4 * S :=
      (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => by
        rw [norm_mul, norm_star, norm_pathUnit, one_mul]
        exact a3 i).trans_eq (by simp))
    have e2 : |X| ≤ S * (K * ‖x‖ * (4 * S)) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_mul, norm_mul, norm_imQ (hn _), mul_one]
      gcongr
    calc _ ≤ S * (K * ‖x‖ * (4 * S)) * D := by gcongr
      _ = _ := by ring
  have hsum : |X / l (Φ p).1 (Φ p).2 - ∑ i, ∑ k, boxComponent he Φ p k x * fderiv ℝ
      (fun p => ⟪alphaField he u v z (Φ p).1 (Φ p).2 * imQ (direction he u (Φ p).2),
        pathUnit k * star (pathUnit i) * betaField he u v z (Φ p).1 (Φ p).2⟫ / l (Φ p).1 (Φ p).2) p
          (boxFrame he Φ i p)| ≤ C₃ * ‖x‖ * m p := by
    have e1 : X / l (Φ p).1 (Φ p).2 = ∑ i, ∑ k, boxComponent he Φ p k x *
        (⟪alphaField he u v z (Φ p).1 (Φ p).2 * imQ (direction he u (Φ p).2),
          pathUnit k * star (pathUnit i) * covariantPath he u (fun t => (z t).1) i
            (betaField he u v z) (Φ p).1 (Φ p).2⟫ / l (Φ p).1 (Φ p).2) := by
      rw [hX, boxQuaternion]
      simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply, Finset.sum_mul,
        Finset.mul_sum, smul_mul_assoc, inner_sum, real_inner_smul_right, mul_assoc,
        Finset.sum_div, mul_div_assoc]
    rw [e1, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ =>
        (?_ : _ ≤ K * ‖x‖ * (D * (S + S ^ 2 * Q₂ + D ^ 2 * S ^ 2) * m p)))).trans_eq ?_)
    · rw [abs_mul, abs_sub_comm]
      exact mul_le_mul (hc k) (h4 i k).2.2 (abs_nonneg _) (by positivity)
    · simp [C₃]
      ring
  obtain ⟨b1, b2⟩ := abs_cutInverse_sub_one_le (‖w p‖ ^ 2) (sq_nonneg _)
  have h5 : 4 * C₁ + 12 * C₂ + C₃ + 12 * C₄ ≤ |D * S ^ 2| + |4 * C₁ + 12 * C₂ + C₃ + 12 * C₄| :=
    (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  refine le_trans ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (norm_nonneg x)) hm0)
  have h6 : |(‖w p‖ ^ 2 * cutInverse (‖w p‖ ^ 2) - 1) * F| ≤ 4 * m p * (C₁ * ‖x‖) := by
    rw [abs_mul]
    exact mul_le_mul (b2.trans (by gcongr)) hF1 (abs_nonneg _) (by positivity)
  have h7 {y c : ℝ} (h : |y| ≤ c) : |(cutInverse (‖w p‖ ^ 2) - 1) * y| ≤ 12 * m p * c := by
    rw [abs_mul]
    exact mul_le_mul (b1.trans (by gcongr)) h (abs_nonneg _) (by positivity)
  have h8 := h7 hX1
  have h9 := h7 hP1
  rw [abs_le] at h6 h8 h9 hsum ⊢
  constructor <;> linarith

end SeibergWitten.MovingPath
