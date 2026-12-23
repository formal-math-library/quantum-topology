/-
The integral over the zeros of a normal section that vanishes on finitely many disjoint surfaces.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphTurn
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceIntegral

/-!
# The integral over finitely many surfaces

Finitely many disjoint surfaces near holomorphic curves are one surface, on the union of the curves.
When the zeros of a normal section lie on these surfaces, the integral over the zeros is that over
the union, for the area that the surfaces have in the product.

## Main results

* `SeibergWitten.VortexSurface.contMDiffOn_graphs`: the surfaces are smooth.
* `SeibergWitten.VortexSurface.curveIntegral_eq_integral_graphs`: the integral over the zeros.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory Set Topology
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

section Union

variable {M : Type u} {ι : Type*} {n : ℕ} {e : Fin n ≃ ι} {u : ι → Parametrisation M} {k : Fin n}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {F : (sumCurve e u).Domain → N}

/-- A map of the union to a manifold is smooth off the punctures if its restrictions are. -/
private theorem contMDiffOn_union (h : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (fun z => F (toSum e u k z))
    (u (e k)).interior) : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ F (sumCurve e u).interior := by
  rintro ⟨k, z⟩ hz
  have h1 := h k z (toSum_mem_interior.1 hz)
  have hint : toSum e u k ⁻¹' (sumCurve e u).interior = (u (e k)).interior :=
    Set.ext fun _ => toSum_mem_interior
  rw [contMDiffWithinAt_iff, ← hint] at h1
  refine contMDiffWithinAt_iff.2 ⟨?_, ?_⟩
  · change Tendsto F (𝓝[(sumCurve e u).interior] toSum e u k z) (𝓝 (F (toSum e u k z)))
    rw [← isOpenEmbedding_toSum.map_nhdsWithin_preimage_eq, tendsto_map'_iff]
    exact h1.1
  · exact (congrArg (ContDiffWithinAt ℝ _ _ _) (chartAt_toSum z z)).mpr h1.2

/-- The derivative of a map of the union is that of its restriction. -/
private theorem mfderiv_union {z : (u (e k)).Domain}
    (h : MDifferentiableAt 𝓘(ℝ, ℂ) I F (toSum e u k z)) (a : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) I F (toSum e u k z) a =
      mfderiv 𝓘(ℝ, ℂ) I (fun z => F (toSum e u k z)) z a := by
  have h1 := h.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) I (fun z => F (toSum e u k z)) z
      (mfderiv 𝓘(ℝ, ℂ) I F (toSum e u k z) : ℂ →L[ℝ] E) :=
    ⟨isOpenEmbedding_toSum.continuousAt_iff.2 h1.1, (chartAt_toSum z z).subst
      (motive := fun c => HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℂ) I z
        fun z => F (toSum e u k z)) (mfderiv 𝓘(ℝ, ℂ) I F (toSum e u k z) : ℂ →L[ℝ] E)
        (range 𝓘(ℝ, ℂ)) c) h1.2⟩
  exact congrArg (fun L : ℂ →L[ℝ] E => L a) h2.mfderiv.symm

end Union

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {E : TangentBundle (𝓡 3) Y → Y} {n : ℕ} (G : Fin n → NormalGraph α J (leftMul he v) E)

/-- The points of a surface. -/
private theorem contMDiffOn_map (C : NormalGraph α J (leftMul he v) E) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ C.map C.curve.interior := by
  have := C.t2Space
  obtain ⟨n, x₀, κ, Ω, hbox, hcover⟩ := C.exists_isNormalBox
  exact contMDiffOn_moved hbox hcover C.isFramedCurve.isCurve.2.2.2.2.1 C.contMDiffOn
    fun z hz => C.norm_function_lt hz

/-- **The points of finitely many surfaces** depend smoothly on those of the union of the curves. -/
theorem contMDiffOn_graphs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
    (onSum (.refl _) fun k => (G k).map : (graphsCurve G).Domain → ℝ × Y)
    (graphsCurve G).interior :=
  contMDiffOn_union fun k => contMDiffOn_map (G k)

/-- The derivative of the surface along the turned vector field. -/
private def graphTangent' (C : NormalGraph α J (leftMul he v) E) (z : C.curve.Domain) : ℍ[ℝ] :=
  components he (C.map z).2 (curveDeriv (moved E C.curve
    (frameSection α J C.curve C.frame C.function ())) z (I * C.field z))

/-- The components of the derivative of the surfaces. -/
private theorem mfderiv_graphs {z : (graphsCurve G).Domain} (hz : z ∈ (graphsCurve G).interior) :
    let W : (graphsCurve G).Domain → ℝ × Y := onSum (.refl _) fun k => (G k).map
    let X : (graphsCurve G).Domain → ℂ := onSum (.refl _) fun k => (G k).field
    let h : (graphsCurve G).Domain → ℍ[ℝ] := onSum (.refl _) fun k => graphTangent (G k)
    let h' : (graphsCurve G).Domain → ℍ[ℝ] := onSum (.refl _) fun k => graphTangent' (G k)
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z) = tangentVector e (W z) (h z) ∧
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (I * X z : ℂ) = tangentVector e (W z) (h' z) ∧
        LinearIndependent ℝ ![h z, h' z] := by
  have hO : IsOpen (graphsCurve G).interior := isOpen_punctured
  have h1 := ((contMDiffOn_graphs G).contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp)
  obtain ⟨k, z⟩ := z
  have := (G k).t2Space
  have hz := toSum_mem_interior.1 hz
  have h2 := ((contMDiffOn_map (G k)).contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt
    (by simp)
  set C := G k
  set D := curveDeriv (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z
  have hD (a : ℂ) := ((mfderiv_union h1 a).trans (mfderiv_map h2 a)).trans
    (tangentVector_components he (C.map z) (D a)).symm
  refine ⟨hD _, hD _, LinearIndependent.pair_iff.2 fun s t h0 => ?_⟩
  have h3 : components he (C.map z).2 (D ((s + t * I) * C.field z)) =
      components he (C.map z).2 0 := by
    have h4 : (s + t * I) * C.field z = s • C.field z + t • (I * C.field z) := by
      simp only [real_smul]
      ring
    rw [h4, map_add, map_smul, map_smul, components_add, components_smul, components_smul]
    refine Eq.trans h0 ?_
    simpa using (components_smul he (C.map z).2 0 0).symm
  have h4 := C.injective_curveDeriv hz (((tangentVector_components he (C.map z) _).symm.trans
    (congrArg _ h3)).trans ((tangentVector_components he _ _).trans (map_zero D).symm))
  have h5 := (mul_eq_zero.1 h4).resolve_right (C.isFramedCurve.isSurfaceField.ne_zero z hz)
  simpa [Complex.ext_iff] using h5

include hu hu0 hv hv1 in
/-- **The integral over the zeros** of a normal section in terms of finitely many disjoint surfaces
on which the zeros lie. -/
theorem curveIntegral_eq_integral_graphs [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] (hG : Pairwise fun i j => Disjoint ((G i).map '' (G i).curve.interior)
      ((G j).map '' (G j).curve.interior)) {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
    (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) {d : ℝ} {foot : ℝ × Y → ℝ × Y}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hd : IsRetraction e σ d foot R)
    {Q : Set (graphsCurve G).Domain} (hQ : IsCompact Q) (hQC : Q ⊆ (graphsCurve G).interior)
    (hQσ : ∀ z ∈ Q, let W := onSum (.refl _) fun k => (G k).map
      W z ∈ interior Ω ∧ ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0) {φ : ℝ → Y → ℝ}
    (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2)
    (hφQ : ∀ t y, σ t y = 0 → φ t y ≠ 0 → (t, y) ∈ (onSum (.refl _) fun k => (G k).map) '' Q) :
    let f (z : surface (graphsCurve G)) : ℝ := onSum (.refl _) (fun k z =>
      graphArea (G k) z * φ ((G k).map z).1 ((G k).map z).2) z.1
    let μ := (surfaceMetric (isSurfaceField_graphs G)).volume
    IntegrableOn f {z | ↑z ∈ Q} μ ∧
      curveIntegral e σ foot φ = ∫ z : surface (graphsCurve G) in {z | ↑z ∈ Q}, f z ∂μ := by
  let W : (graphsCurve G).Domain → ℝ × Y := onSum (.refl _) fun k => (G k).map
  let h : (graphsCurve G).Domain → ℍ[ℝ] := onSum (.refl _) fun k => graphTangent (G k)
  let h' : (graphsCurve G).Domain → ℍ[ℝ] := onSum (.refl _) fun k => graphTangent' (G k)
  have hW := contMDiffOn_graphs G
  have hWi : InjOn W (graphsCurve G).interior := by
    rintro ⟨i, z⟩ hz ⟨j, w⟩ hw hzw
    have hz := toSum_mem_interior.1 hz
    have hw := toSum_mem_interior.1 hw
    obtain rfl | hij := eq_or_ne i j
    · exact congrArg _ ((G i).injOn hz hw hzw)
    · exact (disjoint_left.1 (hG hij) (mem_image_of_mem _ hz) ⟨w, hw, hzw.symm⟩).elim
  have hh (z : (graphsCurve G).Domain) (hz : z ∈ (graphsCurve G).interior) := mfderiv_graphs G hz
  have hX := isSurfaceField_graphs G
  refine ⟨?_, curveIntegral_eq_integral_surface hu hu0 hv hv1 hσ hd hX hW hWi (h := h) (h' := h') hh
    hQ hQC hQσ hφ hφQ⟩
  have hQm : IsCompact {z : surface (graphsCurve G) | (z : (graphsCurve G).Domain) ∈ Q} :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (hQC.trans_eq Subtype.range_coe.symm)).2 hQ
  obtain ⟨h1, h2⟩ := continuousOn_components (he := he) hX hW (h := h) (h' := h') hh
  exact ((((((h1.norm.pow 2).mul (h2.norm.pow 2)).sub ((h1.inner h2).pow 2)).sqrt).mul
    (hφ.comp_continuousOn hW.continuousOn)).comp continuous_subtype_val.continuousOn
      fun z _ => z.2).integrableOn_compact hQm

end SeibergWitten.VortexSurface
