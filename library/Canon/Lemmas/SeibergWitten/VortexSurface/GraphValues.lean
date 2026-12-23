/-
Unknowns and equations on surfaces as continuous families of linear maps.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphProper
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphTurn

/-!
# Values of unknowns and equations

Quaternions at the points of a complex surface near a holomorphic curve give unknowns and equations.
These depend linearly on the quaternion and continuously on the point, and they span the complex
numbers at each point.

## Main results

* `SeibergWitten.VortexSurface.continuousOn_graphTangent`,
  `SeibergWitten.VortexSurface.continuousOn_graphArea`: the derivative and the area of the surface.
* `SeibergWitten.VortexSurface.exists_graphUnknown_eq`: the unknowns.
* `SeibergWitten.VortexSurface.exists_graphEquation_eq`: the equations.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold Metric MonopoleFloer Set
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {E : TangentBundle (𝓡 3) Y → Y} (C : NormalGraph α J (leftMul he v) E)

/-- The derivatives along a surface and the normal discs at its points, in the frame. -/
theorem exists_continuousOn_normalDeriv :
    ∃ Q : C.curve.Domain → ℂ × ℂ →L[ℝ] ℍ[ℝ], ContinuousOn Q C.curve.interior ∧
      ∀ z ∈ C.curve.interior, (Q z).IsInvertible ∧
        ∀ x, normalDeriv α J E C.curve C.frame C.field z (C.function z) x =
          tangentVector e (C.map z) (Q z x) := by
  obtain ⟨n, x₀, κ, U, hbox, hcover⟩ := C.exists_isNormalBox
  choose T hT using exists_linearEquiv_tangentVector he
  let Q (z : C.curve.Domain) : ℂ × ℂ →L[ℝ] ℍ[ℝ] :=
    ((T (C.map z)).symm.toContinuousLinearEquiv : ℝ × Space →L[ℝ] ℍ[ℝ]).comp
      (normalDeriv α J E C.curve C.frame C.field z (C.function z))
  have hQ (z : C.curve.Domain) (x : ℂ × ℂ) : normalDeriv α J E C.curve C.frame C.field z
      (C.function z) x = tangentVector e (C.map z) (Q z x) := by
    rw [← hT]
    exact ((T (C.map z)).apply_symm_apply _).symm
  refine ⟨Q, fun z hz => ?_, fun z hz => ⟨?_, hQ z⟩⟩
  · obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcover hz)
    obtain ⟨b, hκ, -⟩ := (hbox j).exists_isCoordinate
    obtain ⟨G, hG, hGi, hGe⟩ := exists_tangentVector_inChart he (x₀ j)
    obtain ⟨Φ, h1, h2, h3⟩ := hκ.exists_inverse hζ
    let D (ζ : ℂ) := normalDerivInChart α J E C.curve C.frame C.field (x₀ j) (κ j ζ)
      (C.function (κ j ζ))
    have hm : MapsTo (fun ζ => (ζ, C.function (κ j ζ))) (U j) (U j ×ˢ ball 0 C.radius) :=
      fun ζ hζ => ⟨hζ, mem_ball_zero_iff.2 (C.norm_function_lt (hκ.mem_interior hζ))⟩
    have hD : ContinuousOn D (U j) := (hbox j).isBoundedMap.contDiffOn.continuousOn.comp
      (f := fun ζ => (ζ, C.function (κ j ζ)))
      (continuousOn_id.prodMk (hκ.contDiffOn_comp C.contMDiffOn).continuousOn) hm
    have hDm (ζ : ℂ) (hζ : ζ ∈ U j) : (D ζ).1 ∈ (extChartAt (𝓡 3) (x₀ j)).target :=
      ((hbox j).isBoundedMap.mapsTo (hm hζ)).1
    have h4 : ContinuousOn (fun ζ => (G (D ζ).1).inverse.comp (D ζ).2) (U j) := by
      refine ContinuousOn.clm_comp (fun ζ hζ => ?_) hD.snd
      exact ContinuousAt.comp_continuousWithinAt (f := fun ζ => G (D ζ).1)
        ((hGi _ (hDm ζ hζ)).contDiffAt_map_inverse (n := 0)).continuousAt
        ((hG.continuousOn.comp hD.fst hDm) ζ hζ)
    have h5 : ContinuousOn (fun ζ => Q (κ j ζ)) (U j) := h4.congr fun ζ hζ => by
      refine ContinuousLinearMap.ext fun x => ?_
      have h5 := hGe (C.map (κ j ζ)) ((hbox j).mem_source hζ
        (C.norm_function_lt (hκ.mem_interior hζ))) (Q (κ j ζ) x)
      rw [← hQ] at h5
      exact ((hGi _ (hDm ζ hζ)).inverse_apply_eq.2 h5).symm
    have h6 := h5.continuousAt (hκ.isOpen.mem_nhds hζ)
    rw [← h1] at h6
    exact ((h6.comp h2.continuousAt).congr (h3.mono fun w hw => by
      simp [hw])).continuousWithinAt
  · obtain ⟨A, hA⟩ := C.isInvertible_normalDeriv hz
    exact ⟨A.trans (T (C.map z)).symm.toContinuousLinearEquiv, by
      simp only [Q, ← hA]
      rfl⟩

/-- The derivative of a surface is continuous. -/
private theorem continuousOn_curveDeriv {Z : C.curve.Domain → ℂ} {c : ℂ}
    (hZ : ∀ z, C.field z * c = Z z) : ContinuousOn (fun z => components he (C.map z).2 (curveDeriv
      (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z (Z z)))
        C.curve.interior := by
  have := C.t2Space
  have := C.isManifold
  obtain rfl := funext hZ
  obtain ⟨Q, hQc, hQ⟩ := exists_continuousOn_normalDeriv C
  have h1 := (contMDiffOn_fieldJet C.isFramedCurve.isSurfaceField C.contMDiffOn).continuousOn.snd
  have h2 : ContinuousOn (fun z => Q z (c, c.re • (fieldJet C.field C.function z).2.1 +
      c.im • (fieldJet C.field C.function z).2.2)) C.curve.interior :=
    hQc.clm_apply (continuousOn_const.prodMk
      ((h1.fst.const_smul c.re).add (h1.snd.const_smul c.im)))
  exact h2.congr fun z hz => (congrArg _ ((C.curveDeriv_mul hz c).trans ((hQ z hz).2 _))).trans
    (components_tangentVector he _ _)

theorem continuousOn_graphTangent : ContinuousOn (graphTangent C) C.curve.interior :=
  continuousOn_curveDeriv C fun _ => mul_one _

theorem continuousOn_graphArea : ContinuousOn (graphArea C) C.curve.interior :=
  have h1 := continuousOn_graphTangent C
  have h2 := continuousOn_curveDeriv C fun _ => mul_comm _ I
  (((h1.norm.pow 2).mul (h2.norm.pow 2)).sub ((h1.inner h2).pow 2)).sqrt

/-- **The unknowns** are given by linear maps that depend continuously on the point. -/
theorem exists_graphUnknown_eq : ∃ A : C.curve.Domain → ℍ[ℝ] →L[ℝ] ℂ,
    ContinuousOn A C.curve.interior ∧ ∀ z ∈ C.curve.interior,
      (∀ H, graphUnknown C H z = A z (H (C.map z).1 (C.map z).2)) ∧
      ∀ c : ℂ, (∀ q, ⟪A z q, c⟫ = 0) → c = 0 := by
  have := C.t2Space
  have := C.isManifold
  obtain ⟨Q, hQc, hQ⟩ := exists_continuousOn_normalDeriv C
  let P z := (fieldJet C.field C.function z).2
  have hP : ContinuousOn P C.curve.interior :=
    (contMDiffOn_fieldJet C.isFramedCurve.isSurfaceField C.contMDiffOn).continuousOn.snd
  let A (z : C.curve.Domain) : ℍ[ℝ] →L[ℝ] ℂ :=
    (-I • (.snd ℝ ℂ ℂ - (reCLM.smulRight (P z).1 + imCLM.smulRight (P z).2).comp (.fst ℝ ℂ ℂ))).comp
      ((Q z).inverse.comp ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (graphTangent C z)))
  have hA (z : C.curve.Domain) (q : ℍ[ℝ]) {k : ℂ × ℂ}
      (hk : (Q z).inverse (q * graphTangent C z) = k) :
      A z q = -I * (k.2 - (k.1.re • (P z).1 + k.1.im • (P z).2)) := by
    rw [← hk]
    rfl
  refine ⟨A, continuousOn_clm_apply.2 fun q => ?_, fun z hz => ⟨fun H => ?_, fun c hc => ?_⟩⟩
  · have h1 : ContinuousOn (fun z => (Q z).inverse (q * graphTangent C z)) C.curve.interior :=
      ContinuousOn.clm_apply (fun z hz => ((hQ z hz).1.contDiffAt_map_inverse
        (n := 0)).continuousAt.comp_continuousWithinAt (hQc z hz))
          (continuousOn_const.mul (continuousOn_graphTangent C))
    exact continuousOn_const.mul (h1.snd.sub (((continuous_re.comp_continuousOn h1.fst).smul
      hP.fst).add ((continuous_im.comp_continuousOn h1.fst).smul hP.snd)))
  · obtain ⟨h1, h2⟩ := hQ z hz
    rw [hA z _ rfl, graphUnknown]
    refine congrArg (-I * ·) (Eq.trans (congrArg _ ?_) (C.graphQuotient_normalDeriv hz _ _))
    exact ((h2 _).trans (congrArg _ (h1.self_apply_inverse _))).symm
  · have h1 := hc (Q z (0, I * c) * (graphTangent C z)⁻¹)
    rw [hA z _ (k := (0, I * c)) (by
      rw [inv_mul_cancel_right₀ (graphTangent_ne_zero C hz), (hQ z hz).1.inverse_apply_self])] at h1
    simpa [← mul_assoc] using h1

/-- **The equations** are given by linear maps that depend continuously on the point. -/
theorem exists_graphEquation_eq (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) : ∃ A : C.curve.Domain → ℍ[ℝ] →L[ℝ] ℂ,
    ContinuousOn A C.curve.interior ∧ ∀ z ∈ C.curve.interior,
      (∀ H, graphEquation C H z = A z (H (C.map z).1 (C.map z).2)) ∧
      ∀ c : ℂ, (∀ q, ⟪A z q, c⟫ = 0) → c = 0 := by
  let n (z : C.curve.Domain) : ℍ[ℝ] := imQ (v (C.map z).2)
  let F (w : ℂ) (z : C.curve.Domain) (q : ℍ[ℝ]) : ℝ :=
    graphArea C z * ⟪graphNormal C z w, n z * star q⟫
  let A (z : C.curve.Domain) : ℍ[ℝ] →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun q := equivRealProdCLM.symm (F 1 z q, F I z q)
      map_add' q q' := by
        rw [← map_add]
        simp only [F, star_add, mul_add, inner_add_right]
        rfl
      map_smul' r q := by
        have h1 : n z * star (r • q) = r • (n z * star q) := by simp
        refine (congrArg _ ?_).trans (map_smul equivRealProdCLM.symm r (F 1 z q, F I z q))
        simp only [F, h1, inner_smul_right]
        exact Prod.ext (mul_left_comm _ _ _) (mul_left_comm _ _ _) }
  refine ⟨A, continuousOn_clm_apply.2 fun q => ?_, fun z hz => ⟨fun H => rfl, fun c hc => ?_⟩⟩
  · obtain ⟨Q, hQc, hQ⟩ := exists_continuousOn_normalDeriv C
    have hn : ContinuousOn n C.curve.interior := (imQCLM.continuous.comp
      (hv.continuous.comp continuous_snd)).comp_continuousOn C.contMDiffOn_map.continuousOn
    have h1 (w : ℂ) : ContinuousOn (fun z => F w z q) C.curve.interior := by
      have h2 : ContinuousOn (fun z => Q z (0, w) * (graphTangent C z)⁻¹) C.curve.interior :=
        (hQc.clm_apply continuousOn_const).mul
          ((continuousOn_graphTangent C).inv₀ fun z hz => graphTangent_ne_zero C hz)
      have h3 : ContinuousOn (fun z => graphNormal C z w) C.curve.interior :=
        (((h2.add ((hn.mul h2).mul hn)).mul (continuousOn_graphTangent C)).const_smul
          (1 / 2 : ℝ)).congr fun z hz => by
            rw [graphNormal, (hQ z hz).2, components_tangentVector]
            rfl
      exact (continuousOn_graphArea C).mul (h3.inner (hn.mul continuousOn_const))
    exact equivRealProdCLM.symm.continuous.comp_continuousOn ((h1 1).prodMk (h1 I))
  · have h0 := graphTangent_ne_zero C hz
    have hn2 : n z * n z = -1 := imQ_mul_self_of_dotProduct_self (hv1 _)
    -- the part of the vector of the disc that is orthogonal to the surface is zero
    have h1 : graphNormal C z c = 0 := by
      have h2 := (inner_graphEquation C (fun _ _ => star (-(n z * graphNormal C z c))) c).symm.trans
        (hc _)
      have h3 := (mul_eq_zero.1 h2).resolve_left (graphArea_pos C hz).ne'
      rwa [star_star, mul_neg, ← mul_assoc, hn2, neg_one_mul, neg_neg, inner_self_eq_zero] at h3
    obtain ⟨a, ha⟩ : ∃ a, a = components he (C.map z).2 (normalDeriv α J E C.curve C.frame C.field z
      (C.function z) (0, c)) * (graphTangent C z)⁻¹ := ⟨_, rfl⟩
    have h2 : a + n z * a * n z = 0 := by
      rw [graphNormal, ← ha] at h1
      exact (mul_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left (by norm_num))).resolve_right h0
    have h3 : n z * a = a * n z := by
      have h3 := congrArg (n z * ·) h2
      simp only [mul_add, mul_zero, ← mul_assoc, hn2, neg_mul, one_mul] at h3
      exact sub_eq_zero.1 ((sub_eq_add_neg _ _).trans h3)
    obtain ⟨x, y, hxy⟩ : ∃ x y : ℝ, a = x + y • n z := ⟨⟪1, a⟫, ⟪n z, a⟫, by
      have h4 := eq_inner_smul_add (hv1 (C.map z).2) (by rw [mul_one, one_mul]) h3 norm_one
      rwa [mul_one, ← Quaternion.coe_mul_eq_smul, mul_one] at h4⟩
    -- so it is tangent to the surface
    obtain ⟨c₁, hc₁⟩ := exists_components_curveDeriv_eq C hz
    have h4 : normalDeriv α J E C.curve C.frame C.field z (C.function z) (0, c) =
        curveDeriv (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z
          (x • C.field z + y • c₁) :=
      Function.LeftInverse.injective (tangentVector_components he (C.map z)) (by
        rw [hc₁, ← hxy, ha, inv_mul_cancel_right₀ h0])
    have h5 := C.graphQuotient_normalDeriv hz 0 c
    rw [h4, C.graphQuotient_curveDeriv hz] at h5
    simpa using h5.symm

end SeibergWitten.VortexSurface
