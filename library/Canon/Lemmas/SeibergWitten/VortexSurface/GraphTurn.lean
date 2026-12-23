/-
The complex structure of the normal planes of a surface, on unknowns and equations.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SpinorSeries
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphFrames
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv

/-!
# Complex structures of unknowns and equations

Functions `H` on the product with values in the quaternions give unknowns and equations along a
complex surface. The complex structure of the normal planes of the surface corresponds to right
multiplication of `H` by `-v`. The equation that is given by a nonnegative multiple of `v` is
nonnegative on the normal field of the translations, and where the multiple is positive it is zero
only if the translations are tangent to the surface.

## Main results

* `SeibergWitten.VortexSurface.graphUnknown_turn`: the complex structures.
* `SeibergWitten.VortexSurface.inner_graphEquation_translation`: the equation of the translations.
-/

universe u

open Complex EmbeddedContact FarFloer.Taubes Manifold MonopoleFloer Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.NormalGraph

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) M → M} (C : NormalGraph α J X E)
  {z : C.curve.Domain} (hz : z ∈ C.curve.interior)

include hz

/-- The surface is immersed. -/
theorem injective_curveDeriv : Function.Injective
    (curveDeriv (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z) :=
  (injective_iff_map_eq_zero _).2 fun c hc => by
    have h1 := C.isFramedCurve.isSurfaceField.ne_zero z hz
    rw [← mul_div_cancel₀ c h1, C.curveDeriv_mul hz] at hc
    have h2 := (C.isInvertible_normalDeriv hz).injective (hc.trans (map_zero _).symm)
    exact (div_eq_zero_iff.1 (congrArg Prod.fst h2)).resolve_right h1

/-- The vector in the normal disc and the tangent vector of the surface with the sum `w`. -/
theorem exists_normalDeriv_add (w : ℝ × Space) :
    ∃ c, normalDeriv α J E C.curve C.frame C.field z (C.function z)
        (0, graphQuotient α J E C.curve C.frame C.field C.function z w) +
      curveDeriv (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z c = w := by
  have h1 := (C.isInvertible_normalDeriv hz).self_apply_inverse w
  set a := (normalDeriv α J E C.curve C.frame C.field z (C.function z)).inverse w
  refine ⟨C.field z * a.1, ?_⟩
  rw [← h1, C.graphQuotient_normalDeriv hz, C.curveDeriv_mul hz, ← map_add]
  exact congrArg _ (Prod.ext (zero_add _) (sub_add_cancel _ _))

/-- Tangent vectors are zero in the quotient. -/
theorem graphQuotient_curveDeriv (c : ℂ) :
    graphQuotient α J E C.curve C.frame C.field C.function z
      (curveDeriv (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z c) = 0 := by
  rw [← mul_div_cancel₀ c (C.isFramedCurve.isSurfaceField.ne_zero z hz), C.curveDeriv_mul hz,
    C.graphQuotient_normalDeriv hz, sub_self]

/-- **The complex structure** `X` on the vectors modulo tangent vectors of the surface. -/
theorem graphQuotient_apply (w : ℝ × Space) :
    graphQuotient α J E C.curve C.frame C.field C.function z (X (C.map z).2 w) =
      graphTurn α J X E C.curve C.frame C.field C.function z
        (graphQuotient α J E C.curve C.frame C.field C.function z w) := by
  obtain ⟨c, hc⟩ := C.exists_normalDeriv_add hz w
  obtain ⟨c', hc'⟩ := C.hasComplexPlanes z hz c
  conv_lhs => rw [← hc, map_add, map_add]
  refine (congrArg _ ?_).trans (add_zero _)
  exact (congrArg _ hc').trans (C.graphQuotient_curveDeriv hz c')

end EmbeddedContact.NormalGraph

namespace SeibergWitten.VortexSurface

/-- The sum of the two products of a quaternion and an imaginary one. -/
theorem exists_imQ_mul_add_eq (u : Fin 3 → ℝ) (a : ℍ[ℝ]) :
    ∃ x y : ℝ, imQ u * a + a * imQ u = x + y • imQ u := by
  refine ⟨-2 * (u 0 * a.imI + u 1 * a.imJ + u 2 * a.imK), 2 * a.re, ?_⟩
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The part of a quaternion that does not commute with an imaginary unit. -/
theorem re_inv_add_mul_eq {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) {h : ℍ[ℝ]} (h0 : h ≠ 0) :
    ((h⁻¹ + imQ u * h⁻¹ * imQ u) * h).re = ‖h + imQ u * h * imQ u‖ ^ 2 / (2 * ‖h‖ ^ 2) := by
  have h1 (q : ℍ[ℝ]) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h2 : ‖h‖ ^ 2 • h⁻¹ = star h := by
    rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, ← sq, smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul]
  have h3 : ‖h‖ ^ 2 • ((h⁻¹ + imQ u * h⁻¹ * imQ u) * h) =
      (star h + imQ u * star h * imQ u) * h := by
    rw [← h2]
    simp only [smul_mul_assoc, mul_smul_comm, smul_add, add_mul]
  rw [dotProduct, Fin.sum_univ_three] at hu
  rw [eq_div_iff (by positivity), mul_comm, mul_assoc, ← smul_eq_mul (‖h‖ ^ 2),
    ← Quaternion.re_smul, h3, h1]
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  linear_combination -(h.re ^ 2 + h.imI ^ 2 + h.imJ ^ 2 + h.imK ^ 2) *
    (1 + (u 0 * u 0 + u 1 * u 1 + u 2 * u 2)) * hu

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

variable (he) in
/-- The components of a sum. -/
theorem components_add (y : Y) (w w' : ℝ × Space) :
    components he y (w + w') = components he y w + components he y w' := by
  set c : Space →ₗ[ℝ] Fin 3 → ℝ := (he.toBasisAt (mem_univ y)).equivFun.toLinearMap
  have h1 (w : ℝ × Space) : components he y w = w.1 + imQ (c w.2) := rfl
  rw [h1, h1, h1, Prod.snd_add, map_add, imQ_add, Prod.fst_add, Quaternion.coe_add]
  abel

variable (he) in
/-- The components of a multiple. -/
theorem components_smul (y : Y) (a : ℝ) (w : ℝ × Space) :
    components he y (a • w) = a • components he y w := by
  set c : Space →ₗ[ℝ] Fin 3 → ℝ := (he.toBasisAt (mem_univ y)).equivFun.toLinearMap
  have h1 (w : ℝ × Space) : components he y w = w.1 + imQ (c w.2) := rfl
  rw [h1, h1, Prod.smul_snd, map_smul, imQ_smul, Prod.smul_fst, smul_eq_mul, Quaternion.coe_mul,
    smul_add, Quaternion.coe_mul_eq_smul]

variable {v : Y → Fin 3 → ℝ} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {E : TangentBundle (𝓡 3) Y → Y}

/-- The almost complex structure in components. -/
theorem components_leftMul (p : ℝ × Y) (w : ℝ × Space) :
    components he p.2 (leftMul he v p.2 w) = imQ (v p.2) * components he p.2 w := by
  conv_lhs => rw [← tangentVector_components he p w]
  exact (congrArg _ (leftMul_tangentVector (p := p) _)).trans (components_tangentVector _ _ _)

variable (C : NormalGraph α J (leftMul he v) E) {z : C.curve.Domain} (hz : z ∈ C.curve.interior)

include hz

/-- The surface is immersed. -/
theorem graphTangent_ne_zero : graphTangent C z ≠ 0 := fun h0 => by
  refine C.isFramedCurve.isSurfaceField.ne_zero z hz (C.injective_curveDeriv hz
    ((Function.LeftInverse.injective (tangentVector_components he (C.map z))
      (h0.trans ?_)).trans (map_zero _).symm))
  simpa using (components_smul he (C.map z).2 0 0).symm

/-- The area of the surface is positive. -/
theorem graphArea_pos : 0 < graphArea C z := by
  set h' := components he (C.map z).2 (curveDeriv (moved E C.curve
    (frameSection α J C.curve C.frame C.function ())) z (I * C.field z))
  refine Real.sqrt_pos.2 (sub_pos.2 ?_)
  rw [← mul_pow, ← sq_abs ⟪graphTangent C z, h'⟫]
  refine pow_lt_pow_left₀ ((abs_real_inner_le_norm _ _).lt_of_ne fun h1 => ?_) (abs_nonneg _)
    two_ne_zero
  have h2 : graphTangent C z = 0 ∨ ∃ r : ℝ, h' = r • graphTangent C z :=
    ((norm_inner_eq_norm_tfae ℝ _ _).out 0 2).1 h1
  obtain ⟨r, hr⟩ := h2.resolve_left (graphTangent_ne_zero C hz)
  have h2 := (hr.trans (components_smul he _ _ _).symm).trans
    (congrArg _ (map_smul _ r (C.field z)).symm)
  have h3 := C.injective_curveDeriv hz
    (Function.LeftInverse.injective (tangentVector_components he (C.map z)) h2)
  rw [real_smul] at h3
  simpa using congrArg im (mul_right_cancel₀ (C.isFramedCurve.isSurfaceField.ne_zero z hz) h3)

/-- The tangent plane of the surface contains these vectors. -/
theorem exists_components_curveDeriv_eq : ∃ c₁ : ℂ, ∀ a b : ℝ, components he (C.map z).2 (curveDeriv
    (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z
      (a • C.field z + b • c₁)) = (a + b • imQ (v (C.map z).2)) * graphTangent C z := by
  obtain ⟨c₁, hc₁⟩ := C.hasComplexPlanes z hz (C.field z)
  refine ⟨c₁, fun a b => ?_⟩
  rw [map_add, map_smul, map_smul, components_add, components_smul, components_smul, ← hc₁, add_mul,
    smul_mul_assoc, Quaternion.coe_mul_eq_smul]
  exact congrArg (fun q => _ + b • q) (components_leftMul (C.map z) _)

/-- The tangent plane of the surface is their span. -/
theorem exists_components_curveDeriv (hv : v (C.map z).2 ⬝ᵥ v (C.map z).2 = 1) (c : ℂ) :
    ∃ a b : ℝ, components he (C.map z).2 (curveDeriv
      (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z c) =
        (a + b • imQ (v (C.map z).2)) * graphTangent C z := by
  have hn : imQ (v (C.map z).2) * imQ (v (C.map z).2) = -1 := imQ_mul_self_of_dotProduct_self hv
  have h0 : C.field z ≠ 0 := C.isFramedCurve.isSurfaceField.ne_zero z hz
  obtain ⟨c₁, h2⟩ := exists_components_curveDeriv_eq C hz
  have h3 : (c₁ / C.field z).im ≠ 0 := fun h3 => by
    have h4 : (c₁ / C.field z).re • C.field z + (-1 : ℝ) • c₁ =
        (0 : ℝ) • C.field z + (0 : ℝ) • c₁ := by
      have h5 : (((c₁ / C.field z).re : ℝ) : ℂ) = c₁ / C.field z :=
        Complex.ext (by simp) (by simp [h3])
      rw [real_smul, h5, div_mul_cancel₀ _ h0]
      simp
    have h5 := mul_right_cancel₀ (graphTangent_ne_zero C hz)
      ((h2 _ _).symm.trans ((congrArg _ (congrArg _ h4)).trans (h2 0 0)))
    rw [Quaternion.coe_zero, zero_smul, add_zero, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h5
    rw [← h5, ← Quaternion.coe_mul] at hn
    have h6 := congrArg (fun q : ℍ[ℝ] => q.re) hn
    simp only [Quaternion.re_coe, Quaternion.re_neg, Quaternion.re_one] at h6
    nlinarith [mul_self_nonneg (c₁ / C.field z).re]
  set b := (c / C.field z).im / (c₁ / C.field z).im with hb
  refine ⟨(c / C.field z).re - b * (c₁ / C.field z).re, b, Eq.trans ?_ (h2 _ _)⟩
  have h4 : c / C.field z = ((c / C.field z).re - b * (c₁ / C.field z).re : ℝ) +
      b * (c₁ / C.field z) := by
    apply Complex.ext <;> simp [hb, h3]
  refine congrArg _ (congrArg _ ?_)
  rw [real_smul, real_smul, ← div_mul_cancel₀ c₁ h0, ← mul_assoc, ← add_mul, div_mul_cancel₀ c₁ h0,
    ← h4, div_mul_cancel₀ c h0]

/-- The part of a vector in the normal disc that is orthogonal to the surface does not change if
tangent vectors are added. -/
theorem graphNormal_eq (hv : v (C.map z).2 ⬝ᵥ v (C.map z).2 = 1) {w c : ℂ} {q : ℍ[ℝ]}
    (hq : components he (C.map z).2
      (normalDeriv α J E C.curve C.frame C.field z (C.function z) (0, w) +
        curveDeriv (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z c) = q) :
    let n := imQ (v (C.map z).2)
    let a := q * (graphTangent C z)⁻¹
    graphNormal C z w = (1 / 2 : ℝ) • ((a + n * a * n) * graphTangent C z) := by
  have hn : imQ (v (C.map z).2) * imQ (v (C.map z).2) = -1 := imQ_mul_self_of_dotProduct_self hv
  intro n a
  obtain ⟨x, y, hxy⟩ := exists_components_curveDeriv C hz hv c
  rw [components_add, hxy] at hq
  have h2 : n * (x + y • n) * n = -(x + y • n) := by
    rw [mul_add, ← Quaternion.coe_commutes, mul_smul_comm, ← smul_mul_assoc, ← add_mul, mul_assoc,
      hn, mul_neg_one]
  have h3 : a = components he (C.map z).2 (normalDeriv α J E C.curve C.frame C.field z
      (C.function z) (0, w)) * (graphTangent C z)⁻¹ + (x + y • n) := by
    rw [show a = _ * _ from rfl, ← hq, add_mul, mul_inv_cancel_right₀ (graphTangent_ne_zero C hz)]
  refine congrArg (fun b => (1 / 2 : ℝ) • (b * graphTangent C z)) ?_
  rw [h3, mul_add, add_mul, h2]
  abel

omit hz in
/-- The pairing with an equation. -/
theorem inner_graphEquation (H : ℝ → Y → ℍ[ℝ]) (w : ℂ) : ⟪graphEquation C H z, w⟫ =
    graphArea C z * ⟪graphNormal C z w,
      imQ (v (C.map z).2) * star (H (C.map z).1 (C.map z).2)⟫ := by
  have h1 : ((0, w) : ℂ × ℂ) = w.re • (0, 1) + w.im • (0, I) := by simp
  have h2 : graphNormal C z w = w.re • graphNormal C z 1 + w.im • graphNormal C z I := by
    simp only [graphNormal]
    rw [h1, map_add, map_smul, map_smul, components_add, components_smul, components_smul]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_comm w.re (1 / 2 : ℝ), smul_comm w.im (1 / 2 : ℝ)]
    abel
  rw [h2, inner_add_left, real_inner_smul_left, real_inner_smul_left, Complex.inner]
  simp only [graphEquation, mul_re, conj_re, conj_im]
  ring

/-- The complex structures of the unknowns and of the equations. -/
theorem graphUnknown_turn (hv : v (C.map z).2 ⬝ᵥ v (C.map z).2 = 1) (H : ℝ → Y → ℍ[ℝ]) :
    let j := graphTurn α J (leftMul he v) E C.curve C.frame C.field C.function z
    let H' (t : ℝ) (y : Y) : ℍ[ℝ] := -(H t y * imQ (v y))
    graphUnknown C H' z = -I * j (I * graphUnknown C H z) ∧
      ∀ w, ⟪graphEquation C H' z, w⟫ = -⟪graphEquation C H z, j w⟫ := by
  intro j H'
  refine ⟨congrArg (-I * ·) ?_, fun w => ?_⟩
  · set Q : ℝ × Space →L[ℝ] ℂ := graphQuotient α J E C.curve C.frame C.field C.function z
    set n := imQ (v (C.map z).2)
    set a := H (C.map z).1 (C.map z).2
    let τ (q : ℍ[ℝ]) : ℝ × Space := tangentVector e (C.map z) q
    have hτ (q : ℍ[ℝ]) : components he (C.map z).2 (τ q) = q := components_tangentVector _ _ _
    obtain ⟨c₁, hc₁⟩ := exists_components_curveDeriv_eq C hz
    obtain ⟨x, y, hxy⟩ := exists_imQ_mul_add_eq (v (C.map z).2) a
    have h1 : leftMul he v (C.map z).2 (τ (a * graphTangent C z)) =
        τ (-(a * n) * graphTangent C z) + curveDeriv (moved E C.curve
          (frameSection α J C.curve C.frame C.function ())) z (x • C.field z + y • c₁) := by
      refine Function.LeftInverse.injective (tangentVector_components he (C.map z)) ?_
      rw [components_add, components_leftMul, hτ, hτ, hc₁, ← hxy, ← add_mul,
        neg_add_cancel_comm_assoc, mul_assoc]
    have h2 : I * graphUnknown C H z = Q (τ (a * graphTangent C z)) := by
      rw [graphUnknown, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    rw [h2]
    refine Eq.trans ?_ (C.graphQuotient_apply hz _)
    exact ((congrArg Q h1).trans ((map_add Q _ _).trans ((congrArg _
      (C.graphQuotient_curveDeriv hz _)).trans (add_zero _)))).symm
  · obtain ⟨c, hc⟩ := C.exists_normalDeriv_add hz (leftMul he v (C.map z).2
      (normalDeriv α J E C.curve C.frame C.field z (C.function z) (0, w)))
    have h2 := graphNormal_eq C hz hv (congrArg _ hc)
    rw [components_leftMul] at h2
    have h3 : graphNormal C z (j w) = imQ (v (C.map z).2) * graphNormal C z w := by
      refine h2.trans ?_
      simp only [graphNormal, mul_smul_comm, mul_add, add_mul, mul_assoc]
    rw [inner_graphEquation, inner_graphEquation, ← mul_neg, h3, LargeField.inner_imQ_mul, neg_neg]
    refine congrArg (fun q => _ * ⟪graphNormal C z w, imQ (v (C.map z).2) * q⟫) ?_
    rw [star_neg, star_mul, ← neg_mul]
    exact congrArg (· * _) (by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK])

/-- The equation of the translations. -/
theorem inner_graphEquation_translation (hv : v (C.map z).2 ⬝ᵥ v (C.map z).2 = 1) (χ : ℝ → Y → ℝ)
    {a w : ℂ} (hw : normalDeriv α J E C.curve C.frame C.field z (C.function z) (a, w +
      a.re • (fieldJet C.field C.function z).2.1 + a.im • (fieldJet C.field C.function z).2.2) =
        (1, 0)) :
    let H (t : ℝ) (y : Y) : ℍ[ℝ] := χ t y • imQ (v y)
    ∃ x : ℝ, 0 ≤ x ∧ (x = 0 → ∃ b, curveDeriv (moved E C.curve
        (frameSection α J C.curve C.frame C.function ())) z b = (1, 0)) ∧
      ⟪graphEquation C H z, w⟫ = x * χ (C.map z).1 (C.map z).2 := by
  have hn : imQ (v (C.map z).2) * imQ (v (C.map z).2) = -1 := imQ_mul_self_of_dotProduct_self hv
  intro H
  have h1 : components he (C.map z).2 (1, 0) = 1 := by
    refine (congrArg (fun c => ((1 : ℝ) : ℍ[ℝ]) + imQ c) (map_zero _)).trans ?_
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h2 := graphNormal_eq C hz hv (w := w) (c := C.field z * a) (q := 1) (by
    rw [C.curveDeriv_mul hz, ← map_add, ← h1, ← hw]
    exact congrArg _ (congrArg _ (Prod.ext (zero_add a) (add_assoc _ _ _).symm)))
  have h0 := graphTangent_ne_zero C hz
  obtain ⟨c₁, hc₁⟩ := exists_components_curveDeriv_eq C hz
  set n := imQ (v (C.map z).2)
  set h := graphTangent C z
  have hA := graphArea_pos C hz
  refine ⟨graphArea C z * ‖h + n * h * n‖ ^ 2 / (4 * ‖h‖ ^ 2), by positivity, fun h3 => ?_, ?_⟩
  · have h4 : n * h = h * n := by
      have h4 : h + n * h * n = 0 := by simpa [hA.ne', h0] using h3
      have h5 := congrArg (· * n) (eq_neg_of_add_eq_zero_right h4)
      simpa [mul_assoc, hn] using h5
    obtain ⟨x, y, hxy⟩ : ∃ x y : ℝ, h⁻¹ = x + y • n := by
      obtain ⟨x, y, hxy⟩ : ∃ x y : ℝ, n * h⁻¹ + h⁻¹ * n = x + y • n := exists_imQ_mul_add_eq _ _
      have h5 : n * h⁻¹ = h⁻¹ * n := (Commute.inv_right₀ (a := n) (b := h) h4).eq
      have h6 := congrArg (· * n) hxy
      simp only [h5, add_mul, mul_assoc, hn, smul_mul_assoc, Quaternion.coe_mul_eq_smul,
        mul_neg_one] at h6
      have h7 (r : ℝ) : (r : ℍ[ℝ]) = r • 1 := by rw [← Quaternion.coe_mul_eq_smul, mul_one]
      refine ⟨y / 2, -x / 2, ?_⟩
      rw [h7]
      linear_combination (norm := module) (-1 / 2 : ℝ) • h6
    refine ⟨_, Function.LeftInverse.injective (tangentVector_components he (C.map z))
      ((hc₁ x y).trans ?_)⟩
    rw [h1, ← hxy, inv_mul_cancel₀ h0]
  · have h3 : n * star (H (C.map z).1 (C.map z).2) = χ (C.map z).1 (C.map z).2 := by
      have h3 : star n = -n := by ext <;> simp [n, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      rw [Quaternion.star_smul, h3, smul_neg, mul_neg, mul_smul_comm, hn, smul_neg, neg_neg,
        ← Quaternion.coe_mul_eq_smul, mul_one]
    rw [inner_graphEquation, h2, one_mul, h3, real_inner_smul_left, Quaternion.inner_def,
      Quaternion.star_coe, Quaternion.mul_coe_eq_smul, Quaternion.re_smul, smul_eq_mul]
    linear_combination graphArea C z * χ (C.map z).1 (C.map z).2 / 2 * re_inv_add_mul_eq hv h0

end SeibergWitten.VortexSurface
