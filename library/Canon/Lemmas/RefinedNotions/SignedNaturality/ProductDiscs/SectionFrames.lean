/-
Frames along maps, read in the plane and on a manifold.
-/
import Canon.Lemmas.FloerApplications.Signs.SphereRatio.FrameFields
import Canon.Lemmas.RefinedNotions.SignedNaturality.ProductDiscs.FramedSections

/-!
# Frames of sections and frames over the plane

A complex frame along a map of a manifold into another, with one dimension more, is carried by maps
from and to the plane, together with complex coordinates of the tangent spaces.

## Main results

* `RefinedNotions.SignedNaturality.isSectionFrameAt_of_isFrameAt`: from the plane to the manifold.
* `RefinedNotions.SignedNaturality.isFrameAt_of_isSectionFrameAt`: from the manifold to the plane.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs

noncomputable section

namespace RefinedNotions.SignedNaturality

section Plane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {G : V → X}
  {E : V → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}

/-- A frame field gives a smooth map into the tangent bundle. -/
theorem contMDiffAt_of_isFrameAt {p : V} (h : IsFrameAt G E p) (v : Fin m → ℂ) :
    ContMDiffAt 𝓘(ℝ, V × (Fin m → ℂ)) 𝓘(ℝ, Fin m → ℂ).tangent ∞
      (fun a : V × (Fin m → ℂ) => (⟨G a.1, E a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin m → ℂ) X))
      (p, v) := by
  have hz := mem_extChartAt_source (I := 𝓘(ℝ, Fin m → ℂ)) (G p)
  have hG : ContMDiffAt 𝓘(ℝ, V × (Fin m → ℂ)) 𝓘(ℝ, Fin m → ℂ) ∞
      (fun a : V × (Fin m → ℂ) => G a.1) (p, v) := h.map.comp (p, v) contDiffAt_fst.contMDiffAt
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hG, contMDiffAt_iff_contDiffAt.2 ((((h.smooth _ hz).comp (p, v) contDiffAt_fst).clm_apply
    contDiffAt_snd).congr_of_eventuallyEq ?_)⟩
  filter_upwards [hG.continuousAt.eventually_mem ((isOpen_extChartAt_source _).mem_nhds hz)]
    with a ha
  exact trivializationAt_snd_eq ha _

/-- A smooth map into the tangent bundle that is linear on the vectors, complex and invertible is a
frame field. -/
theorem isFrameAt_of_contMDiffAt {U : Set V} (hU : IsOpen U)
    (h : ∀ p ∈ U, ∀ v, ContMDiffAt 𝓘(ℝ, V × (Fin m → ℂ)) 𝓘(ℝ, Fin m → ℂ).tangent ∞
      (fun a : V × (Fin m → ℂ) => (⟨G a.1, E a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin m → ℂ) X)) (p, v))
    {p : V} (hp : p ∈ U) (hu : IsUnit (E p)) (hI : Commute (E p) (Gauge.mulI m)) :
    IsFrameAt G E p := by
  have hG : ∀ p ∈ U, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, Fin m → ℂ) ∞ G p := fun p hp =>
    ((Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin m → ℂ) : X → Type _)).contMDiffAt.comp (p, 0)
      (h p hp 0)).comp p (f := fun q : V => (q, (0 : Fin m → ℂ)))
        (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
  refine ⟨hG p hp, hu, hI, fun z hz => ?_⟩
  have hO : IsOpen (U ∩ G ⁻¹' (extChartAt 𝓘(ℝ, Fin m → ℂ) z).source) :=
    ContinuousOn.isOpen_inter_preimage (fun q hq => (hG q hq).continuousAt.continuousWithinAt) hU
      (isOpen_extChartAt_source z)
  refine ((contDiffOn_clm_apply.2 fun v q hq => ?_ : ContDiffOn ℝ ∞
    (fun q => chartDeriv z (G q) * E q)
      (U ∩ G ⁻¹' (extChartAt 𝓘(ℝ, Fin m → ℂ) z).source)).contDiffAt (hO.mem_nhds ⟨hp, hz⟩))
  have h2 := ((trivializationAt (Fin m → ℂ) (TangentSpace 𝓘(ℝ, Fin m → ℂ))
      z).contMDiffAt_iff (IM := 𝓘(ℝ, V × (Fin m → ℂ))) (IB := 𝓘(ℝ, Fin m → ℂ)) (by
        rw [Bundle.Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
        exact (extChartAt_source 𝓘(ℝ, Fin m → ℂ) z) ▸ hq.2)).1 (h q hq.1 v)
  refine (((contMDiffAt_iff_contDiffAt.1 h2.2).comp (f := fun q' => (q', v)) q
    (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hO.mem_nhds hq] with q' hq'
  exact (trivializationAt_snd_eq hq'.2 _).symm

end Plane

section Section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} {Z X : Type*}
  [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z]
  [TopologicalSpace X] [ChartedSpace (Fin (d + 1) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ X]
  {j j' : Z → X} {E E' : Z → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)}

/-- Being a frame near a point is seen near the point. -/
theorem IsSectionFrameAt.congr {z : Z} (h : IsSectionFrameAt j E z)
    (e : ∀ᶠ y in 𝓝 z, j' y = j y ∧ E' y = E y) : IsSectionFrameAt j' E' z := by
  have e' : E' z = E z := e.self_of_nhds.2
  refine ⟨fun u w => (h.contMDiffAt u w).congr_of_eventuallyEq ?_, e' ▸ h.isUnit, e' ▸ h.commute⟩
  have hc : Continuous fun a : TangentBundle 𝓘(ℝ, Fin d → ℂ) Z × (Fin 1 → ℂ) => a.1.1 :=
    (FiberBundle.continuous_proj (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ))).comp continuous_fst
  filter_upwards [hc.continuousAt.eventually e] with a ha
  rw [ha.1, ha.2]

/-- The map is smooth. -/
theorem IsSectionFrameAt.contMDiffAt_map {z : Z} (h : IsSectionFrameAt j E z) :
    ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ j z :=
  ContMDiffAt.comp z (I' := 𝓘(ℝ, Fin d → ℂ).tangent.prod 𝓘(ℝ, Fin 1 → ℂ))
    (g := fun a : TangentBundle 𝓘(ℝ, Fin d → ℂ) Z × (Fin 1 → ℂ) => j a.1.1)
    (f := fun y => ((⟨y, 0⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) Z), (0 : Fin 1 → ℂ)))
    ((Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ))).contMDiffAt.comp _
      (h.contMDiffAt 0 0))
    ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) (M := Z))).prodMk
      contMDiff_const).contMDiffAt

/-- **A frame over the plane carried to a manifold** by a map, with complex coordinates of the
tangent spaces. -/
theorem isSectionFrameAt_of_isFrameAt {G : V → X}
    {F : V → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)} {q : Z → V}
    {D : Z → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {z : Z} (h : IsFrameAt G F (q z))
    (hq : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) ∞ q z)
    (hD : ∀ u : Fin d → ℂ, ContMDiffAt 𝓘(ℝ, Fin d → ℂ).tangent 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : TangentBundle 𝓘(ℝ, Fin d → ℂ) Z => D a.1 a.2)
        (⟨z, u⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) Z))
    (hu : IsUnit (D z)) (hI : Commute (D z) (Gauge.mulI d)) :
    IsSectionFrameAt (fun z => G (q z)) (fun z => F (q z) * blockMap (lastSplitting d) (D z) 1)
      z := by
  refine ⟨fun u w => ?_, h.isUnit.mul (SeidelSmith.isUnit_blockMap _ hu isUnit_one),
    h.commute.mul_left ?_⟩
  · let a₀ : TangentBundle 𝓘(ℝ, Fin d → ℂ) Z := ⟨z, u⟩
    have h1 : ContMDiffAt (𝓘(ℝ, Fin d → ℂ).tangent.prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, V) ∞
        (fun a : TangentBundle 𝓘(ℝ, Fin d → ℂ) Z × (Fin 1 → ℂ) => q a.1.1) (a₀, w) :=
      ContMDiffAt.comp (a₀, w) (g := fun a : TangentBundle 𝓘(ℝ, Fin d → ℂ) Z => q a.1)
        (hq.comp a₀ (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin d → ℂ))).contMDiffAt)
        contMDiffAt_fst
    have h2 : ContMDiffAt (𝓘(ℝ, Fin d → ℂ).tangent.prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞
        (fun a : TangentBundle 𝓘(ℝ, Fin d → ℂ) Z × (Fin 1 → ℂ) =>
          (lastSplitting d).inl (D a.1.1 a.1.2) + (lastSplitting d).inr a.2) (a₀, w) :=
      (((lastSplitting d).inl.contDiff.contMDiff.contMDiffAt.comp a₀ (hD u)).comp (a₀, w)
        contMDiffAt_fst).add ((lastSplitting d).inr.contDiff.contMDiff.contMDiffAt.comp (a₀, w)
          contMDiffAt_snd)
    refine ((contMDiffAt_of_isFrameAt h _).comp (a₀, w)
      (h1.prodMk_space h2)).congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
    have h3 : ∀ (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (u : Fin d → ℂ) (w : Fin 1 → ℂ),
        blockMap (lastSplitting d) A 1 ((lastSplitting d).inl u + (lastSplitting d).inr w) =
          (lastSplitting d).inl (A u) + (lastSplitting d).inr w := fun A u w => by
      rw [map_add, blockMap_inl, blockMap_inr]
      rfl
    exact congrArg (fun v => (⟨G (q a.1.1), F (q a.1.1) v⟩ :
      TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) X)) (h3 _ _ _)
  · rw [← blockMap_mulI (lastSplitting d)]
    show blockMap _ _ _ * blockMap _ _ _ = blockMap _ _ _ * blockMap _ _ _
    rw [blockMap_mul, blockMap_mul, hI.eq, one_mul, mul_one]

/-- **A frame over a manifold carried to the plane** by a map, with complex coordinates of the
tangent spaces along it. -/
theorem isFrameAt_of_isSectionFrameAt {σ : V → Z} {D : V → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {U : Set V} (hU : IsOpen U) (h : ∀ p ∈ U, IsSectionFrameAt j E (σ p))
    (hσ : ∀ p ∈ U, ∀ u : Fin d → ℂ, ContMDiffAt 𝓘(ℝ, V × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : V × (Fin d → ℂ) => (⟨σ a.1, D a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) Z)) (p, u))
    {p : V} (hp : p ∈ U) (hu : IsUnit (D p)) (hI : Commute (D p) (Gauge.mulI d)) :
    IsFrameAt (fun p => j (σ p)) (fun p => E (σ p) * blockMap (lastSplitting d) (D p) 1) p := by
  refine isFrameAt_of_contMDiffAt hU (fun p hp v => ?_) hp
    ((h p hp).isUnit.mul (SeidelSmith.isUnit_blockMap _ hu isUnit_one))
    ((h p hp).commute.mul_left ?_)
  · have h1 : ContMDiffAt 𝓘(ℝ, V × (Fin (d + 1) → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
        (fun a : V × (Fin (d + 1) → ℂ) => (⟨σ a.1, D a.1 ((lastSplitting d).fst a.2)⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) Z)) (p, v) :=
      (hσ p hp _).comp (p, v) (contMDiff_iff_contDiff.2 (contDiff_fst.prodMk
        ((lastSplitting d).fst.contDiff.comp contDiff_snd))).contMDiffAt
    exact ((h p hp).contMDiffAt _ _).comp (p, v) (h1.prodMk (contMDiff_iff_contDiff.2
      ((lastSplitting d).snd.contDiff.comp contDiff_snd)).contMDiffAt)
  · rw [← blockMap_mulI (lastSplitting d)]
    show blockMap _ _ _ * blockMap _ _ _ = blockMap _ _ _ * blockMap _ _ _
    rw [blockMap_mul, blockMap_mul, hI.eq, one_mul, mul_one]

end Section

end RefinedNotions.SignedNaturality
