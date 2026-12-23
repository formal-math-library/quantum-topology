/-
The equations near vortices along a surface, in terms of functions on the surface.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ConormalFunction
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphPart
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeField
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceField
import Canon.Lemmas.SeibergWitten.VortexSurface.TangentModes

/-!
# Functions on surfaces and modes near vortices

The zeros of a normal section form a surface that is a graph over a holomorphic curve. Functions on
the surface with complex values correspond to the modes of the second type of the equations near the
vortices along the surface. The equations for these modes are the linearised equation of the
surface.

## Main results

* `SeibergWitten.VortexSurface.inner_comodeForm_graphSpinor`: the unknowns.
* `SeibergWitten.VortexSurface.inner_normalVector_graphEquation`: the equations.
* `SeibergWitten.VortexSurface.curveOperator_eq_graphSpinor`: the linearised equation and its part
  that is not complex linear.
-/

open Complex EmbeddedContact FarFloer.Taubes SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

universe u

namespace SeibergWitten.VortexSurface

/-- Lengths of products. -/
private theorem inner_mul_mul (q a b : ℍ[ℝ]) : ⟪q * a, q * b⟫ = ‖q‖ ^ 2 * ⟪a, b⟫ ∧
    ⟪a * q, b * q⟫ = ‖q‖ ^ 2 * ⟪a, b⟫ := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  constructor <;>
  · simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    ring

/-- The part of a quaternion that preserves the line bundle. -/
private theorem inner_mul_of_line {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {a b : ℍ[ℝ]}
    (ha : imQ v * a = a * imQ n) (hb : imQ v * b = b * imQ n) (h : ℍ[ℝ]) :
    ⟪a, h * b⟫ = h.re * ⟪a, b⟫ - (imQ v * h).re * ⟪a, imQ v * b⟫ := by
  have h1 := eq_of_mul_imQ_comm hv (q := a * star b)
    (by rw [← mul_assoc, ha, mul_assoc, ← star_mul_imQ hb, mul_assoc])
  have h2 (q : ℍ[ℝ]) : ⟪a, q * b⟫ = ⟪a * star b, q⟫ := by
    rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, mul_assoc]
  have h3 : ⟪a, b⟫ = (a * star b).re := Quaternion.inner_def a b
  have h4 : ⟪(((a * star b).re : ℝ) : ℍ[ℝ]), h⟫ = (a * star b).re * h.re := by
    simp [Quaternion.inner_def]
  have h5 : ⟪imQ v, h⟫ = -(imQ v * h).re := by
    simp [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  rw [h2, h2, h1, inner_add_left, h4, real_inner_smul_left, h5, h3, ← h1, real_inner_comm (imQ v)]
  ring

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {E : TangentBundle (𝓡 3) Y → Y}

section Surface

variable (C : NormalGraph α J (leftMul he v) E) {z : C.curve.Domain} (hz : z ∈ C.curve.interior)
include hz

/-- The function and the normal discs are differentiable. -/
private theorem mdifferentiableAt_graph :
    MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun q : C.curve.Domain × ℂ => (constantMove α J E C.curve C.frame q.2).map q.1)
        (z, C.function z) ∧ MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.function z := by
  have : T2Space C.curve.Domain := C.t2Space
  obtain ⟨n, x₀, κ, U, hbox, hcover⟩ := C.exists_isNormalBox
  obtain ⟨-, -, -, -, hCs, -⟩ := C.isFramedCurve.isCurve
  have h1 := (C.contMDiffOn.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)
  obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcover hz)
  exact ⟨((hbox j).contMDiffAt_constantMove hCs hζ (C.norm_function_lt hz)).mdifferentiableAt
    (by simp), h1⟩

/-- The derivative of the surface in terms of components. -/
private theorem mfderiv_map_eq (a : ℂ) : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) C.map z ∧
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) C.map z a = tangentVector e (C.map z)
      (components he (C.map z).2 (curveDeriv (moved E C.curve
        (frameSection α J C.curve C.frame C.function ())) z a)) := by
  obtain ⟨hG, hf⟩ := mdifferentiableAt_graph C hz
  have h := (mfderiv_moved (X := C.field) hG hf).1
  exact ⟨h, (mfderiv_map h a).trans (tangentVector_components he _ _).symm⟩

variable {σ : ℝ → Y → ℍ[ℝ]}
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
include hσ

/-- The derivative along the normal discs, in terms of components. -/
private theorem discDeriv_eq (x : ℂ) : discDeriv α J E C.curve C.frame σ C.function z x =
    derivMap e σ (C.map z) (components he (C.map z).2
      (normalDeriv α J E C.curve C.frame C.field z (C.function z) (0, x))) := by
  have h1 := (discDeriv_eq_mfderiv (X := C.field) (mdifferentiableAt_graph C hz).1
    ((hσ _).mdifferentiableAt (by simp)).hasMFDerivAt).2 x
  rw [derivMap_apply, pathDeriv_eq_mfderiv_apply (hσ.mdifferentiableAt (by simp)), h1]
  exact congrArg _ (tangentVector_components he _ _).symm

variable (h0 : ∀ᶠ z' in 𝓝 z, σ (C.map z').1 (C.map z').2 = 0)
include h0

/-- The derivative vanishes on tangent vectors of the surface. -/
private theorem derivMap_curveDeriv (a : ℂ) : derivMap e σ (C.map z) (components he (C.map z).2
    (curveDeriv (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z a)) = 0 :=
  have h := mfderiv_map_eq C hz a
  derivMap_eq_zero_of_mfderiv_eq h.1 hσ h0 h.2

/-- Vectors modulo tangent vectors of the surface. -/
private theorem discDeriv_graphQuotient (x : ℍ[ℝ]) :
    discDeriv α J E C.curve C.frame σ C.function z (graphQuotient α J E C.curve C.frame C.field
      C.function z (tangentVector e (C.map z) x)) = derivMap e σ (C.map z) x := by
  obtain ⟨c, hc⟩ := C.exists_normalDeriv_add hz (tangentVector e (C.map z) x)
  rw [discDeriv_eq C hz hσ, ← add_zero (derivMap e σ (C.map z) _),
    ← derivMap_curveDeriv C hz hσ h0 c, ← map_add, ← components_add, hc, components_tangentVector]

end Surface

variable {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (C : NormalGraph α J (leftMul he v) E) {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
  (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) {d : ℝ} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hd : IsRetraction e σ d foot R) {z : C.curve.Domain}
  (hz : z ∈ C.curve.interior) (hΩ : C.map z ∈ interior Ω)
  (h0 : ∀ᶠ z' in 𝓝 z, σ (C.map z').1 (C.map z').2 = 0)

include hu hu0 hv hv1 hσ hz hΩ h0

omit hv1 hΩ in
/-- The derivatives along the normal discs preserve the line bundle. -/
private theorem imQ_mul_discDeriv (x : ℂ) :
    imQ (v (C.map z).2) * discDeriv α J E C.curve C.frame σ C.function z x =
      discDeriv α J E C.curve C.frame σ C.function z x * imQ (direction he u (C.map z).2) := by
  rw [discDeriv_eq C hz hσ.contMDiff]
  exact hσ.imQ_mul_derivMap (contMDiff_direction he u hu hu0) (hv.comp contMDiff_snd)
    h0.self_of_nhds _

/-- **The unknowns.** The one-form of a mode of the second type, tested with a function `H`, is
given by the function on the surface of `H`. -/
theorem inner_comodeForm_graphSpinor (H : ℝ → Y → ℍ[ℝ]) (c : ℂ) :
    ⟪comodeForm e (direction he u (C.map z).2) σ (C.map z).1 (C.map z).2 (graphSpinor C z σ c),
      H (C.map z).1 (C.map z).2⟫ =
      ⟪graphSpinor C z σ c, graphSpinor C z σ (graphUnknown C H z)⟫ := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  have h1 : derivMap e σ (C.map z) (graphTangent C z) = 0 :=
    derivMap_curveDeriv C hz hσ.contMDiff h0 (C.field z)
  have h2 := graphTangent_ne_zero C hz
  have h3 := comodeForm_inv_mul hσ hn hn1 hv' (fun _ => hv1) h0.self_of_nhds (interior_subset hΩ) h1
    h2 (imQ_mul_discDeriv hu hu0 hv C hσ hz h0 (I * c))
  have h4 : discDeriv α J E C.curve C.frame σ C.function z (I * graphUnknown C H z) =
      derivMap e σ (C.map z) (H (C.map z).1 (C.map z).2 * graphTangent C z) := by
    rw [graphUnknown, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    exact discDeriv_graphQuotient C hz hσ.contMDiff h0 _
  have h5 : H (C.map z).1 (C.map z).2 =
      H (C.map z).1 (C.map z).2 * graphTangent C z * (graphTangent C z)⁻¹ := by
    rw [mul_assoc, mul_inv_cancel₀ h2, mul_one]
  refine (congrArg₂ (inner ℝ) h3 h5).trans ?_
  rw [(inner_mul_mul _ _ _).2, inner_normalVector, graphSpinor, graphSpinor,
    (inner_mul_mul _ _ _).1, (inner_mul_mul _ _ _).1, norm_imQ (hv1 _), one_pow, one_mul, h4]

/-- **The equations.** The part of the equation along the curve that is given by `H`, on the normal
vector of the number `c`. -/
theorem inner_normalVector_graphEquation (H : ℝ → Y → ℍ[ℝ]) (c : ℂ) :
    graphArea C z * ⟪star (normalVector e σ (C.map z).1 (C.map z).2
        (discDeriv α J E C.curve C.frame σ C.function z c)) * imQ (v (C.map z).2),
      H (C.map z).1 (C.map z).2⟫ = ⟪graphEquation C H z, c⟫ := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  have h1 : derivMap e σ (C.map z) (graphTangent C z) = 0 :=
    derivMap_curveDeriv C hz hσ.contMDiff h0 (C.field z)
  have h2 : graphNormal C z c = normalVector e σ (C.map z).1 (C.map z).2
      (discDeriv α J E C.curve C.frame σ C.function z c) := by
    rw [discDeriv_eq C hz hσ.contMDiff]
    exact (normalVector_derivMap hσ hn hn1 hv' (fun _ => hv1) h0.self_of_nhds
      (interior_subset hΩ) h1 (graphTangent_ne_zero C hz) _).symm
  have h3 (a b : ℍ[ℝ]) (w : Fin 3 → ℝ) : ⟪star a * imQ w, b⟫ = ⟪a, imQ w * star b⟫ := by
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  rw [h3, ← h2, inner_graphEquation]

/-- The complex structure of the normal planes is that of the spinors. -/
private theorem discDeriv_graphTurn (x : ℂ) : discDeriv α J E C.curve C.frame σ C.function z
    (graphTurn α J (leftMul he v) E C.curve C.frame C.field C.function z x) =
      -(imQ (v (C.map z).2) * discDeriv α J E C.curve C.frame σ C.function z x) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  set a := components he (C.map z).2
    (normalDeriv α J E C.curve C.frame C.field z (C.function z) (0, x)) with ha
  have h1 : leftMul he v (C.map z).2
      (normalDeriv α J E C.curve C.frame C.field z (C.function z) (0, x)) =
        tangentVector e (C.map z) (imQ (v (C.map z).2) * a) := by
    rw [← leftMul_tangentVector (he := he), ha, tangentVector_components]
  rw [discDeriv_eq C hz hσ.contMDiff x, ← ha,
    ← hσ.derivMap_imQ_mul hn hn1 hv' (fun _ => hv1) h0.self_of_nhds (interior_subset hΩ),
    ← discDeriv_graphQuotient C hz hσ.contMDiff h0, ← h1]
  rfl

variable [T2Space Y]
include hd

/-- The linearised equation near a point. -/
private theorem curveOperator_eq {g : C.curve.Domain → ℂ} (hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z)
    {η : ℝ → Y → ℍ[ℝ]}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
    (hηs : IsTestField Ω (spread σ d foot η))
    (hηv : ∀ t y, imQ (v y) * η t y = η t y * imQ (direction he u y))
    (hηg : ∀ᶠ z' in 𝓝 z,
      η (C.map z').1 (C.map z').2 = discDeriv α J E C.curve C.frame σ C.function z' (g z')) :
    curveOperator he u P B σ (normalField he u (fun _ => v) σ d foot η) (C.map z).1 (C.map z).2 =
      graphSpinor C z σ
        (graphOperator α J (leftMul he v) E C.curve C.frame C.field C.function g z) := by
  have : T2Space C.curve.Domain := C.t2Space
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  obtain ⟨n, x₀, κ, U, hbox, hcover⟩ := C.exists_isNormalBox
  have h1 : derivMap e σ (C.map z) (graphTangent C z) = 0 :=
    derivMap_curveDeriv C hz hσ.contMDiff h0 (C.field z)
  set N := normalField he u (fun _ => v) σ d foot η
  have hN := isTestField_normalField (v := fun _ => v) hn hv' hηs
  have hNv (t : ℝ) (y : Y) : imQ (v y) * N t y = N t y * imQ (direction he u y) :=
    imQ_mul_alphaPart (hv1 y) (hn1 y)
  have hNg : ∀ᶠ z' in 𝓝 z, N (C.map z').1 (C.map z').2 =
      discDeriv α J E C.curve C.frame σ C.function z' (g z') := by
    filter_upwards [h0, hηg] with z' h3 h4
    rw [← h4]
    show alphaPart (v (C.map z').2) (direction he u (C.map z').2)
      (spread σ d foot η (C.map z').1 (C.map z').2) = _
    rw [spread_of_eq_zero hd h3]
    exact (isProj_alphaMap (hv1 _) (hn1 _)).map_id _ (hηv _ _)
  have h2 := mul_eq_of_inner_eq (V := lineSpace (v (C.map z).2) (direction he u (C.map z).2))
    ((isConormal_curveOperator hn hn1 hv' (fun _ => hv1) hσ hd hη hηs hηv).mul_mem_lineSpace hn
      hn1 hv' (fun _ => hv1) hσ h0.self_of_nhds (interior_subset hΩ) h1)
    (imQ_mul_mem_lineSpace (imQ_mul_discDeriv hu hu0 hv C hσ hz h0 _)) fun w hw =>
      inner_curveOperator_eq_discDeriv hu hu0 hv hv1 hσ C.isFramedCurve hbox hcover C.contMDiffOn
        C.exists_lt rfl C.hasComplexPlanes hz hΩ h0 hg hN.1 hNv hNg (mfderiv_map_eq C hz _).2 hw
  exact (eq_inv_mul_iff_mul_eq₀ (graphTangent_ne_zero C hz)).2 h2

/-- **The linearised equation** along the surface, on functions, and its part that is not complex
linear. -/
theorem curveOperator_eq_graphSpinor {g : C.curve.Domain → ℂ}
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g C.curve.interior) {η : ℝ → Y → ℍ[ℝ]}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
    (hηs : IsTestField Ω (spread σ d foot η))
    (hηv : ∀ t y, imQ (v y) * η t y = η t y * imQ (direction he u y))
    (hηg : ∀ᶠ z' in 𝓝 z,
      η (C.map z').1 (C.map z').2 = discDeriv α J E C.curve C.frame σ C.function z' (g z')) :
    let n := imQ (direction he u (C.map z).2)
    let w := curveOperator he u P B σ (normalField he u (fun _ => v) σ d foot η)
      (C.map z).1 (C.map z).2
    let w' := curveOperator he u P B σ (normalField he u (fun _ => v) σ d foot fun t y =>
      η t y * imQ (direction he u y)) (C.map z).1 (C.map z).2
    w = graphSpinor C z σ
        (graphOperator α J (leftMul he v) E C.curve C.frame C.field C.function g z) ∧
      ‖w'‖ ≤ ‖w‖ + 2 * ‖graphSpinor C z σ
        (graphPart α J (leftMul he v) E C.curve C.frame C.field C.function 0 z (g z))‖ ∧
      ∀ (c : ℂ) (δ : ℝ),
        ⟪graphSpinor C z σ c, (1 / 2 : ℝ) • (w + w' * n) + δ • η (C.map z).1 (C.map z).2⟫ =
          ⟪graphSpinor C z σ c, graphSpinor C z σ
            (graphPart α J (leftMul he v) E C.curve C.frame C.field C.function δ z (g z))⟫ := by
  intro n w w'
  have : T2Space C.curve.Domain := C.t2Space
  have hn := contMDiff_direction he u hu hu0
  set j := graphTurn α J (leftMul he v) E C.curve C.frame C.field C.function
  set L := graphOperator α J (leftMul he v) E C.curve C.frame C.field C.function
  set D := discDeriv α J E C.curve C.frame σ C.function
  set V := imQ (v (C.map z).2)
  set h := graphTangent C z
  have hgz : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z := hg.contMDiffAt (isOpen_punctured.mem_nhds hz)
  have hD (x : ℂ) : V * D z x = D z x * n := imQ_mul_discDeriv hu hu0 hv C hσ hz h0 x
  have hj (x : ℂ) : D z (j z x) = -(V * D z x) := discDeriv_graphTurn hu hu0 hv hv1 C hσ hz hΩ h0 x
  obtain ⟨S, hS⟩ : ∃ S : ℂ →L[ℝ] ℍ[ℝ], ∀ x, graphSpinor C z σ x = S x :=
    ⟨(ContinuousLinearMap.mul ℝ ℍ[ℝ] h⁻¹).comp ((ContinuousLinearMap.mul ℝ ℍ[ℝ] V).comp
      ((D z).comp mulI)), fun _ => rfl⟩
  have h1 : w = S (L g z) := (curveOperator_eq hu hu0 hv hv1 C hσ hd hz hΩ h0 hgz hη hηs hηv
    hηg).trans (hS _)
  -- the turned field
  have h2 : w' = S (L (fun z' => j z' (-g z')) z) := by
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : ℝ × Y => η p.1 p.2 * imQ (direction he u p.2) :=
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp hη).clm_apply
        (imQCLM.contMDiff.comp (hn.comp contMDiff_snd))
    refine (curveOperator_eq hu hu0 hv hv1 C hσ hd hz hΩ h0
      ((contMDiffAt_graphTurn C hz hv).clm_apply hgz.neg) h2
      (hηs.of_eq_zero (contMDiff_spread hσ.contMDiff hd h2) fun t y h => ?_)
      (fun t y => by rw [← mul_assoc, hηv]) ?_).trans (hS _)
    · rcases smul_eq_zero.1 h with h | h <;> simp [spread, h]
    · filter_upwards [hηg, h0.eventually_nhds, isOpen_punctured.mem_nhds hz,
        (mfderiv_map_eq C hz 0).1.continuousAt.eventually (isOpen_interior.mem_nhds hΩ)]
        with z' h3 h4 h5 h6
      rw [h3, discDeriv_graphTurn hu hu0 hv hv1 C hσ h5 h6 h4, map_neg, mul_neg, neg_neg]
      exact (imQ_mul_discDeriv hu hu0 hv C hσ h5 h4 _).symm
  have h3 : L (fun z' => j z' (-g z')) z = -L (fun z' => j z' (g z')) z :=
    (congrArg (L · z) (funext fun _ => map_neg _ _)).trans (graphOperator_neg C hz _)
  have h4 (x : ℂ) : S x * n = S (I * j z (I * x)) := by
    rw [← hS, ← hS, graphSpinor, graphSpinor, ← mul_assoc I, I_mul_I, neg_one_mul, map_neg, hj,
      neg_neg, mul_assoc, mul_assoc, ← hD]
  -- the part along the tangent planes
  have h5 (δ : ℝ) :
      S (graphPart α J (leftMul he v) E C.curve C.frame C.field C.function δ z (g z)) =
        (1 / 2 : ℝ) • (w + w' * n) + δ • S (I * ((V * h).re • g z - h.re • j z (g z))) := by
    obtain ⟨a, ha⟩ : ∃ a, a = curveDeriv (moved E C.curve
      (frameSection α J C.curve C.frame C.function ())) z (C.field z) := ⟨_, rfl⟩
    have h5 : tangentVector e (C.map z) h = a := ha ▸ tangentVector_components he _ _
    have h6 : a.1 = h.re := h5 ▸ rfl
    have h7 : (leftMul he v (C.map z).2 a).1 = (V * h).re := by
      rw [← h5, leftMul_tangentVector]
      rfl
    have h8 := graphPart_apply C hz hv (hv1 _) (hgz.mdifferentiableAt (by simp)) δ
    simp only [← ha] at h8
    rw [h8, h6, h7, map_add, map_smul, map_smul, map_sub, h1, h2, h3, h4, mul_neg, map_neg, mul_neg,
      map_neg, sub_eq_add_neg]
  simp only [hS]
  refine ⟨h1, ?_, fun c δ => ?_⟩
  · have h6 : w' * n = (2 : ℝ) • S
        (graphPart α J (leftMul he v) E C.curve C.frame C.field C.function 0 z (g z)) - w := by
      rw [h5, zero_smul, add_zero, smul_smul, mul_one_div_cancel two_ne_zero, one_smul,
        add_sub_cancel_left]
    have h7 : ‖w'‖ = ‖w' * n‖ := by
      rw [norm_mul, norm_imQ (dotProduct_direction_self he u (hu0 _)), mul_one]
    rw [h7, h6, add_comm]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_smul, Real.norm_two]
  rw [h5, inner_add_right, inner_add_right, real_inner_smul_right _ _ δ,
    real_inner_smul_right _ _ δ, hηg.self_of_nhds]
  refine congrArg (_ + δ * ·) ?_
  obtain ⟨x, hx⟩ : ∃ x, x = D z (g z) := ⟨_, rfl⟩
  have hh : h ≠ 0 := graphTangent_ne_zero C hz
  have h6 : S (I * ((V * h).re • g z - h.re • j z (g z))) =
      h⁻¹ * (h.re • x - (V * h).re • (V * x)) := by
    have hV : V * (V * x) = -x := by
      rw [← mul_assoc, imQ_mul_self_of_dotProduct_self (hv1 _), neg_one_mul]
    rw [← hS, graphSpinor, ← mul_assoc I, I_mul_I, neg_one_mul, map_neg, map_sub, map_smul,
      map_smul, hj, ← hx, smul_neg, sub_neg_eq_add, mul_neg, mul_add, mul_smul_comm,
      mul_smul_comm, hV, smul_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
  have h7 : x = h⁻¹ * (h * x) := by rw [← mul_assoc, inv_mul_cancel₀ hh, one_mul]
  rw [h6, ← hx, ← hS, graphSpinor]
  conv_lhs => rw [h7]
  rw [(inner_mul_mul _ _ _).1, (inner_mul_mul _ _ _).1, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, inner_mul_of_line (hv1 _) (imQ_mul_mem_lineSpace (hD (I * c)))
      (hx ▸ hD (g z))]

end SeibergWitten.VortexSurface
