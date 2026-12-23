/-
The relative skein module of the framed points after the marked points of a surface.
-/
import Canon.Lemmas.Skein.RelFibred.BasisOf
import Canon.Lemmas.Skein.RelFibred.DiagramMap
import Canon.Lemmas.Skein.RelFibred.Span.Framings
import Canon.Lemmas.MixedLemmas.Skein.ForgetEnds
import Canon.Lemmas.MixedLemmas.Skein.LevelEnds

/-!
# Relative links with ends after the marked points, as link diagrams

Relative framed links in the thickened surface `F × [0, 1]` with the framed points which lie on
the middle level after the marked points (`MixedLemmas.Skein.levelEnds`) are drawn on the surface as
link diagrams whose ends may slide between the marked points.  This gives a linear map from the
relative skein module to the module of link diagrams of the marked surface.  Flat framings of the
diagrams without crossings span the relative skein module.

## Main results

* `MixedLemmas.Skein.span_range_framings_eq_top`: framings of all isotopy classes of smooth relative
  multicurves span the relative skein module of a bundle of intervals.
* `MixedLemmas.Skein.levelPoints`: the centres of the framed points.
* `MixedLemmas.Skein.IsEndCharts.exists_linearMap_levelEnds`: the diagram map.
* `MixedLemmas.Skein.IsEndCharts.span_levelEnds_eq_top`: the classes of flat framings span.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

/-- **Framings of all multicurves span.**  Over a surface with framed points in standard position,
let every isotopy class of smooth relative multicurves have a chosen framing of one of its members,
laid into the zero section of a bundle of intervals.  The classes of these framings span the
relative skein module. -/
theorem span_range_framings_eq_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [T2Space W] [ChartedSpace H W] [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W} {k : ℕ}
    {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (hI : Module.finrank ℝ E = 3) (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ)
    (hsrc : ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source)
    (oW : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ)
    {K : Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0} → Set W}
    (hK : ∀ c, ∃ C ∈ c, Directed.IsRelFramingOf I univ ξ (K c) (s '' C)) :
    Submodule.span R (range fun c => Directed.RelSkeinModule.mk oW univ ξ R A (K c)) = ⊤ := by
  have hξ := isFramedPoints_of_isStandardEnds hE.isSectioned hst
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_relShadow hI hE hξ hst hsrc oW R A
  obtain ⟨Q, hQ, hU, hspan⟩ := exists_framings_span_eq_top hI oW hE R A hξ hst hsrc
  exact (linearIndependent_and_span_of_linearMap Φ hΦ hQ hU hspan id K Function.injective_id hK
    fun C' _ hC' _ => ⟨Surface.SmoothRelMulticurveClass.mk C' hC', hC', rfl⟩).2

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {r k : ℕ} {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {β : Fin k → Fin r}

/-- The centres of the framed points after the marked points. -/
abbrev levelPoints (κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2))
    (β : Fin k → Fin r) : Set F :=
  {x | ∃ i, (x, unitInterval.half) = levelEnds κ β i 0}

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The centres of the framed points after the marked points, as a range. -/
theorem levelPoints_eq_range : levelPoints κ β = range fun i => (levelEnds κ β i 0).1 := by
  ext x
  exact exists_congr fun i => ⟨fun h => congrArg Prod.fst h.symm, fun h => Prod.ext h.symm rfl⟩

/-- The centres of the framed points after the marked points may carry ends of link diagrams. -/
theorem IsEndCharts.spanEnds (hκ : IsEndCharts o B κ) (β : Fin k → Fin r) :
    SpanEnds B ((𝓡∂ 2).boundary F \ levelPoints κ β) where
  subset b hb := by
    rw [← hκ.range_eq] at hb
    obtain ⟨i, rfl⟩ := hb
    refine ⟨hκ.isBoundaryPoint i 0, fun ⟨j, hj⟩ => ?_⟩
    have h := (hκ.symm_eq_symm_iff.1 (congrArg Prod.fst hj)).2
    have h1 : (0 : ℝ) = 0 + Real.exp (j + 1) :=
      congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h
    linarith [Real.exp_pos (j + 1)]
  exists_mem p hp hpM := by
    have hpP : p ∈ levelPoints κ β := by
      by_contra h
      exact hpM ⟨hp, h⟩
    obtain ⟨i, hi⟩ := hpP
    have hpi : p = (κ (β i)).symm (halfPoint 0 (0 + Real.exp (i + 1))) := congrArg Prod.fst hi
    refine ⟨(κ (β i)).symm (halfPoint 0 0), hκ.range_eq ▸ mem_range_self (β i), ?_⟩
    exact (isPreconnected_range
      (hκ.contMDiff_symm_halfPoint (β i)).continuous).subset_connectedComponentIn ⟨_, hpi.symm⟩
      (range_subset_iff.2 fun t => hκ.isBoundaryPoint (β i) t) ⟨0, rfl⟩

/-- Link diagrams without crossings on the same curves are equal. -/
theorem diagram_eq_of_carrier_eq {D D' : SurfaceDiagram B} (h : D.carrier = D'.carrier)
    (h0 : D.crossings = ∅) (h0' : D'.crossings = ∅) : D = D' := by
  have hm : D.mark = D'.mark := funext fun p => by
    rw [D.mark_eq_false_of_notMem (by rw [h0]; exact notMem_empty p),
      D'.mark_eq_false_of_notMem (by rw [h0']; exact notMem_empty p)]
  cases D
  cases D'
  congr

variable [T2Space F]

omit [T2Space F] in
/-- The half disc about each framed point after the marked points lies in the domain of a preferred
chart. -/
theorem IsEndCharts.exists_image_subset_source (hκ : IsEndCharts o B κ) (i : Fin k) :
    ∃ x₀ : F × unitInterval, (fun x => (x, unitInterval.half)) '' (levelChart κ β i).source ⊆
      (chartAt (ModelProd (EuclideanHalfSpace 2) (EuclideanHalfSpace 1)) x₀).source := by
  obtain ⟨x₀, hx₀⟩ := hκ.source_subset (β i)
  refine ⟨(x₀, unitInterval.half), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hx₀ hx.1.1, mem_chart_source _ unitInterval.half⟩

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The thickened surface `F × [0, 1]` is an interval bundle, with the middle level as its zero
section. -/
theorem isIBundleWithZeroSection_fst : Manifold.IsIBundleWithZeroSection ((𝓡∂ 2).prod (𝓡∂ 1))
    (𝓡∂ 2) (Prod.fst : F × unitInterval → F) (fun x => (x, unitInterval.half)) := fun b =>
  ⟨Bundle.Trivialization.prodFst F unitInterval, mem_univ b, contMDiffOn_id, contMDiffOn_id,
    fun _ _ => ⟨rfl, rfl⟩⟩

/-- **The diagram map.**  The relative skein module of the framed points after the marked points
has a linear map to the module of link diagrams of the marked surface.  It sends the class of a
framing of the curves of a diagram without crossings, laid on the middle level, to a unit multiple
of the class of the diagram. -/
theorem IsEndCharts.exists_linearMap_levelEnds (hκ : IsEndCharts o B κ) (β : Fin k → Fin r)
    (oW : Manifold.Orientation ((𝓡∂ 2).prod (𝓡∂ 1)) (F × unitInterval)) (R : Type*) [CommRing R]
    (A : Rˣ) :
    ∃ T : Directed.RelSkeinModule oW univ (levelEnds κ β) R A →ₗ[R] DiagramSkeinModule R A B,
      ∀ (D : SurfaceDiagram B) (K : Set (F × unitInterval)), D.crossings = ∅ →
        Surface.IsSmoothRelMulticurve (levelPoints κ β) D.carrier →
        Directed.IsRelFramingOf ((𝓡∂ 2).prod (𝓡∂ 1)) univ (levelEnds κ β) K
          ((fun x => (x, unitInterval.half)) '' D.carrier) →
        ∃ u : Rˣ, T (Directed.RelSkeinModule.mk oW univ (levelEnds κ β) R A K) =
          u • DiagramSkeinModule.mk R A D := by
  have hE := isIBundleWithZeroSection_fst (F := F)
  have hst := hκ.isStandardEnds β
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_relShadow (by simp) hE
    (isFramedPoints_of_isStandardEnds hE.isSectioned hst) hst hκ.exists_image_subset_source oW R A
  refine ⟨(hκ.spanEnds β).skeinMap R A ∘ₗ Φ, fun D K h0 hD hK => ?_⟩
  obtain ⟨D', hD', h0'⟩ := SurfaceDiagram.exists_carrier_eq_of_isSmoothRelMulticurve hD
  obtain ⟨m, hm⟩ := hΦ D.carrier K hD hK D' hD' h0'
  refine ⟨(-(A ^ 3)) ^ m, ?_⟩
  rw [LinearMap.comp_apply, hm, map_smul, SpanEnds.skeinMap_mk,
    diagram_eq_of_carrier_eq (D := (hκ.spanEnds β).diagram D') hD' h0' h0]
  rfl

/-- **Flat framings span.**  If every smooth relative multicurve with its ends at the centres of
the framed points after the marked points, laid on the middle level, has a chosen framing, then the
classes of these framings span the relative skein module. -/
theorem IsEndCharts.span_levelEnds_eq_top (hκ : IsEndCharts o B κ) (β : Fin k → Fin r)
    (oW : Manifold.Orientation ((𝓡∂ 2).prod (𝓡∂ 1)) (F × unitInterval)) (R : Type*) [CommRing R]
    (A : Rˣ) {K : Set F → Set (F × unitInterval)}
    (hK : ∀ C, Surface.IsSmoothRelMulticurve (levelPoints κ β) C →
      Directed.IsRelFramingOf ((𝓡∂ 2).prod (𝓡∂ 1)) univ (levelEnds κ β) (K C)
        ((fun x => (x, unitInterval.half)) '' C)) :
    Submodule.span R {x | ∃ C, Surface.IsSmoothRelMulticurve (levelPoints κ β) C ∧
      x = Directed.RelSkeinModule.mk oW univ (levelEnds κ β) R A (K C)} = ⊤ := by
  have key : ∀ c : Surface.SmoothRelMulticurveClass (levelPoints κ β), ∃ C ∈ c,
      Surface.IsSmoothRelMulticurve (levelPoints κ β) C := fun c => by
    obtain ⟨C, hC, rfl⟩ := c.exists_mk_eq
    exact ⟨C, ⟨hC, rfl⟩, hC⟩
  choose C hCc hC using key
  rw [eq_top_iff, ← span_range_framings_eq_top (by simp) isIBundleWithZeroSection_fst
    (hκ.isStandardEnds β) hκ.exists_image_subset_source oW R A (K := fun c => K (C c))
    fun c => ⟨C c, hCc c, hK _ (hC c)⟩]
  exact Submodule.span_mono (range_subset_iff.2 fun c => ⟨C c, hC c, rfl⟩)

end MixedLemmas.Skein
