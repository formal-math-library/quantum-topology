/-
Coordinates in which the vector field of a brane is constant.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Manifold.FieldAlongMap
import Canon.Lemmas.FurtherNotions.SkeinCountTests.AdaptedField
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Adapted coordinates in which the field is constant

Adapted coordinates carry the vector field of a brane to multiples of `∂/∂x₃`.  A change of the real
part `x₃` of the third coordinate, which keeps the rest of the model, makes it `∂/∂x₃` itself; the
new coordinates take their values in an open subset of `ℂ³`.

## Main definitions

* `SkeinsOnBranes.axisStretch`: the change of coordinates.

## Main results

* `SkeinsOnBranes.BraneFamily.IsAdaptedChart.exists_field_eq`: coordinates in which the field is
  `∂/∂x₃`.
-/

open Set Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- The time that the field `(g x)⁻¹ ∂/∂x₃` of `ℝ³` takes from the plane `x₃ = 0` to the real part
of a point. -/
def axisTime (g : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..(z 2).re, g ![(z 0).re, (z 1).re, t]

/-- The change of the coordinate `x₃` that carries the field `(g x)⁻¹ ∂/∂x₃` to `∂/∂x₃`. -/
def axisStretch (g : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  z + (axisTime g z - (z 2).re) • (Pi.single 2 1 : Fin 3 → ℂ)

section Stretch

variable {g : (Fin 3 → ℝ) → ℝ}

theorem axisStretch_zero (z : Fin 3 → ℂ) : axisStretch g z 0 = z 0 := by simp [axisStretch]

theorem axisStretch_one (z : Fin 3 → ℂ) : axisStretch g z 1 = z 1 := by simp [axisStretch]

theorem axisStretch_two (z : Fin 3 → ℂ) : axisStretch g z 2 = ⟨axisTime g z, (z 2).im⟩ := by
  apply Complex.ext <;> simp [axisStretch]

variable (hg : ContDiff ℝ ∞ g)
include hg

theorem contDiff_axisTime : ContDiff ℝ ∞ (axisTime g) := by
  have h : axisTime g = fun z => (z 2).re • ∫ t in (0 : ℝ)..1,
      g ![(z 0).re, (z 1).re, (z 2).re * t] := funext fun z => by
    rw [intervalIntegral.smul_integral_comp_mul_left (fun t => g ![(z 0).re, (z 1).re, t])]
    simp [axisTime]
  have hr : ∀ i, ContDiff ℝ ∞ fun z : Fin 3 → ℂ => (z i).re := fun i =>
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ i)
  rw [h]
  refine (hr 2).smul (contDiff_intervalIntegral_of_contDiff (ψ := fun (z : Fin 3 → ℂ) t =>
    g ![(z 0).re, (z 1).re, (z 2).re * t]) (hg.comp (contDiff_pi.2 fun i => ?_)))
  fin_cases i
  · exact (hr 0).comp contDiff_fst
  · exact (hr 1).comp contDiff_fst
  · exact ((hr 2).comp contDiff_fst).mul contDiff_snd

theorem hasDerivAt_integral_axis (a b x : ℝ) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, g ![a, b, t]) (g ![a, b, x]) x := by
  have hc : Continuous fun t => g ![a, b, t] := hg.continuous.comp (by fun_prop)
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt

/-- The time grows along the third axis with the speed `g`. -/
theorem fderiv_axisTime_single (z : Fin 3 → ℂ) :
    fderiv ℝ (axisTime g) z (Pi.single 2 1) = g fun i => (z i).re := by
  have h1 : HasDerivAt (fun t : ℝ => axisTime g (z + t • (Pi.single 2 1 : Fin 3 → ℂ)))
      (fderiv ℝ (axisTime g) z (Pi.single 2 1)) 0 := by
    have hl : HasDerivAt (fun t : ℝ => z + t • (Pi.single 2 1 : Fin 3 → ℂ)) (Pi.single 2 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 2 1 : Fin 3 → ℂ)).const_add z
    exact HasFDerivAt.comp_hasDerivAt_of_eq 0
      ((contDiff_axisTime hg).differentiable (by simp) z).hasFDerivAt hl (by simp)
  have e : (fun i => (z i).re) = ![(z 0).re, (z 1).re, (z 2).re + 0] := by
    funext i
    fin_cases i <;> simp
  rw [e]
  refine h1.unique ((HasDerivAt.comp_const_add (z 2).re 0
    (hasDerivAt_integral_axis hg (z 0).re (z 1).re ((z 2).re + 0))).congr_of_eventuallyEq
      (.of_forall fun t => ?_))
  simp [axisTime]

theorem contDiff_axisStretch : ContDiff ℝ ∞ (axisStretch g) :=
  contDiff_id.add (((contDiff_axisTime hg).sub
    (Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ 2))).smul contDiff_const)

theorem fderiv_axisStretch (z v : Fin 3 → ℂ) :
    fderiv ℝ (axisStretch g) z v =
      v + (fderiv ℝ (axisTime g) z v - (v 2).re) • (Pi.single 2 1 : Fin 3 → ℂ) :=
  DFunLike.congr_fun ((hasFDerivAt_id (𝕜 := ℝ) z).add ((((contDiff_axisTime hg).differentiable
    (by simp) z).hasFDerivAt.sub (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ => ℂ) (2 : Fin 3))).hasFDerivAt).smul_const _)).fderiv v

/-- The Jacobian determinant of the change of coordinates is the speed. -/
theorem det_fderiv_axisStretch (z : Fin 3 → ℂ) :
    (fderiv ℝ (axisStretch g) z).det = g fun i => (z i).re := by
  have e : (fderiv ℝ (axisStretch g) z : (Fin 3 → ℂ) →ₗ[ℝ] Fin 3 → ℂ) =
      LinearMap.transvection ((fderiv ℝ (axisTime g) z - Complex.reCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) (2 : Fin 3)) :
          (Fin 3 → ℂ) →L[ℝ] ℝ) : (Fin 3 → ℂ) →ₗ[ℝ] ℝ) (Pi.single 2 1) :=
    LinearMap.ext fun v => fderiv_axisStretch hg z v
  rw [ContinuousLinearMap.det, e, LinearMap.transvection.det]
  simp [fderiv_axisTime_single hg z]

variable (hpos : ∀ x, 0 < g x)
include hpos

theorem injective_axisStretch : Function.Injective (axisStretch g) := by
  intro z z' h
  have h0 : z 0 = z' 0 := by rw [← axisStretch_zero (g := g) z, h, axisStretch_zero]
  have h1 : z 1 = z' 1 := by rw [← axisStretch_one (g := g) z, h, axisStretch_one]
  have h2 := congrFun h 2
  rw [axisStretch_two, axisStretch_two, Complex.mk.injEq, axisTime, axisTime, ← h0, ← h1] at h2
  have hm : StrictMono fun x => ∫ t in (0 : ℝ)..x, g ![(z 0).re, (z 1).re, t] :=
    strictMono_of_deriv_pos fun x => by
      rw [(hasDerivAt_integral_axis hg _ _ x).deriv]
      exact hpos _
  funext i
  fin_cases i
  exacts [h0, h1, Complex.ext (hm.injective h2.1) h2.2]

theorem isOpenEmbedding_axisStretch : IsOpenEmbedding (axisStretch g) := by
  have hd : ∀ z, (fderiv ℝ (axisStretch g) z).det ≠ 0 := fun z => by
    rw [det_fderiv_axisStretch hg]
    exact (hpos _).ne'
  exact .of_continuous_injective_isOpenMap (contDiff_axisStretch hg).continuous
    (injective_axisStretch hg hpos) (isOpenMap_of_hasStrictFDerivAt_equiv (𝕜 := ℝ)
      (f' := fun z => (fderiv ℝ (axisStretch g) z).toContinuousLinearEquivOfDetNeZero (hd z))
      fun z => (contDiff_axisStretch hg).contDiffAt.hasStrictFDerivAt (by simp))

end Stretch

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {s : ℝ} {U : Set X}
  {Φ : X → Fin 3 → ℂ}

/-- **The field is `∂/∂x₃` in suitable coordinates.**  An open set with adapted coordinates has
adapted coordinates `Ψ` and an orientation preserving embedding `f` of `ℂ³` on an open subset which
changes nothing but the real part `x₃` of the third coordinate, so that it keeps `ℝ³` and the two
halves of the model of the chain, such that `f ∘ Ψ` carries the vector field to `∂/∂x₃`. -/
theorem BraneFamily.IsAdaptedChart.exists_field_eq (h : B.IsAdaptedChart s U Φ) :
    ∃ (Ψ : X → Fin 3 → ℂ) (f : (Fin 3 → ℂ) → Fin 3 → ℂ), B.IsAdaptedChart s U Ψ ∧
      IsOpenEmbedding f ∧ ContDiff ℝ ∞ f ∧ (∀ z, 0 < (fderiv ℝ f z).det) ∧
      (∀ z, f z 0 = z 0 ∧ f z 1 = z 1 ∧ (f z 2).im = (z 2).im) ∧
      ∀ m, B.map s m ∈ U →
        (show Fin 3 → ℂ from mfderiv IM 𝓘(ℝ, Fin 3 → ℂ) (fun m' => f (Ψ (B.map s m'))) m
          (B.vectorField s m)) = Pi.single 2 1 := by
  have : BoundarylessManifold IM M :=
    ⟨fun m => ModelWithCorners.isInteriorPoint_disjointUnion_left (B.isInteriorPoint (.inl m)) rfl⟩
  obtain ⟨Ψ, hΨ, hr⟩ := FurtherNotions.SkeinCountTests.exists_isAdaptedChart_pos h
  obtain hM | hM := isEmpty_or_nonempty M
  · exact ⟨Ψ, id, hΨ, .id, contDiff_id, fun z => by simp [ContinuousLinearMap.det],
      fun z => ⟨rfl, rfl, rfl⟩, fun m => isEmptyElim m⟩
  have hW : IsOpen (B.map s ⁻¹' U) := hΨ.1.preimage (B.contMDiff_map_time s).continuous
  have hs : ∀ m, B.map s m ∈ U → ContMDiffAt IM 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun m => Ψ (B.map s m)) m :=
    fun m hm => (hΨ.isPointChart.contMDiffAt hm).comp m (B.contMDiff_map_time s).contMDiffAt
  let ρ : M → ℝ := fun m => ((show Fin 3 → ℂ from
    mfderiv IM 𝓘(ℝ, Fin 3 → ℂ) (fun m' => Ψ (B.map s m')) m (B.vectorField s m)) 2).re
  have hρ : ∀ m, B.map s m ∈ U → 0 < ρ m ∧ (show Fin 3 → ℂ from
      mfderiv IM 𝓘(ℝ, Fin 3 → ℂ) (fun m' => Ψ (B.map s m')) m (B.vectorField s m)) =
        ρ m • Pi.single 2 1 := fun m hm => by
    obtain ⟨r, hr0, hr⟩ := hr m hm
    have e : ρ m = r := (congrArg Complex.re (congrFun hr 2)).trans (by simp)
    rw [e, ← Pi.single_smul', Complex.real_smul, mul_one]
    exact ⟨hr0, hr⟩
  let g : (Fin 3 → ℝ) → ℝ := fun v => (ρ (B.lagrangianCoordInv s U Ψ v))⁻¹
  have hpos : ∀ v, 0 < g v := fun v => inv_pos.2 (hρ _ (hΨ.lagrangianCoordInv_spec v).1).1
  have hg : ContDiff ℝ ∞ g := by
    have h1 : ContMDiff IM IM.tangent ∞ fun m => (⟨m, B.vectorField s m⟩ : TangentBundle IM M) :=
      B.contMDiff_vectorField.comp (contMDiff_const.prodMk contMDiff_id)
    have h2 : ContDiff ℝ ∞ fun v => (show F →L[ℝ] Fin 3 → ℂ from
        mfderiv IM 𝓘(ℝ, Fin 3 → ℂ) (fun m' => Ψ (B.map s m')) (B.lagrangianCoordInv s U Ψ v))
          (B.vectorField s (B.lagrangianCoordInv s U Ψ v)) :=
      contMDiff_iff_contDiff.1 fun v => ((Manifold.contMDiffOn_mfderiv_apply hW
        (fun m hm => (hs m hm).contMDiffWithinAt) h1.contMDiffOn).contMDiffAt
          (hW.mem_nhds (hΨ.lagrangianCoordInv_spec v).1)).comp v (hΨ.contMDiff_lagrangianCoordInv v)
    exact (Complex.reCLM.contDiff.comp ((contDiff_apply ℝ ℂ (2 : Fin 3)).comp h2)).inv fun v =>
      (hρ _ (hΨ.lagrangianCoordInv_spec v).1).1.ne'
  refine ⟨Ψ, axisStretch g, hΨ, isOpenEmbedding_axisStretch hg hpos, contDiff_axisStretch hg,
    fun z => (hpos _).trans_eq (det_fderiv_axisStretch hg z).symm,
    fun z => ⟨axisStretch_zero z, axisStretch_one z, by rw [axisStretch_two]⟩, fun m hm => ?_⟩
  obtain ⟨h0, h1⟩ := hρ m hm
  have hc := (((contDiff_axisStretch hg).differentiable (by simp)
    (Ψ (B.map s m))).hasFDerivAt.hasMFDerivAt.comp m
      ((hs m hm).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have hgm : g (fun i => (Ψ (B.map s m) i).re) = (ρ m)⁻¹ :=
    congrArg (fun m => (ρ m)⁻¹) (hΨ.lagrangianCoordInv_apply hm)
  refine (DFunLike.congr_fun hc _).trans ((congrArg (fderiv ℝ (axisStretch g) _) h1).trans ?_)
  rw [map_smul, fderiv_axisStretch hg, fderiv_axisTime_single hg, hgm]
  simp [sub_smul, smul_smul, mul_inv_cancel₀ h0.ne']

end SkeinsOnBranes

end
