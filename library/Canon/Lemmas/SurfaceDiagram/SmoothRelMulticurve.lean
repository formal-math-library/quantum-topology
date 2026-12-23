/-
Link diagrams without crossings and smooth relative multicurves.
-/
import Canon.Lemmas.Surface.SmoothRelMulticurveComponents
import Canon.Lemmas.SurfaceDiagram.SmoothMulticurve
import Canon.Lemmas.SurfaceDiagram.SmoothArc

/-!
# Link diagrams without crossings and smooth relative multicurves

Let `F` be a surface with boundary and `P` a finite set of points of its boundary.  A smooth
relative multicurve of `F` with end points `P` (`Surface.IsSmoothRelMulticurve`) is the
underlying subset of a link diagram without crossings on the marked surface `(F, ∂F ∖ P)`, and two
such diagrams are isotopic exactly when their underlying subsets are smoothly isotopic relative to
the boundary.  As a consequence the classes of these diagrams are linearly independent in the
module of link diagrams of `(F, ∂F ∖ P)` in which the curves bounding a smooth disc are removed.

## Main results

* `Skein.SurfaceDiagram.infinite_inter_boundary_of_mem_nhds`: the boundary of a surface has no
  isolated point.
* `Skein.SurfaceDiagram.exists_carrier_eq_of_isSmoothRelMulticurve`: every smooth relative
  multicurve with end points `P` is the underlying subset of a link diagram without crossings on
  `(F, ∂F ∖ P)`.
* `Skein.SurfaceDiagram.isotopicB_iff_smoothIsotopicRelBoundary`: link diagrams without crossings
  on `(F, ∂F ∖ P)` are isotopic exactly if their underlying subsets are smoothly isotopic relative
  to the boundary.
* `Skein.exists_linearIndependent_loopSkein_smoothRelMulticurveClass`: the classes of the
  diagrams without crossings on the smooth relative multicurves with end points `P`, one for each
  isotopy class, are linearly independent in the module of link diagrams.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

open Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace SurfaceDiagram

/-! ### The boundary of a surface has no isolated point -/

/-- The boundary of a surface has no isolated point: every neighbourhood of a boundary point
contains infinitely many boundary points. -/
theorem infinite_inter_boundary_of_mem_nhds {p : F} (hp : (𝓡∂ 2).IsBoundaryPoint p) {V : Set F}
    (hV : V ∈ 𝓝 p) : (V ∩ (𝓡∂ 2).boundary F).Infinite := by
  set φ := extChartAt (𝓡∂ 2) p with hφ
  set u₀ : EuclideanSpace ℝ (Fin 2) := φ p with hu₀
  have hu₀0 : u₀ 0 = 0 :=
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ p)).1 hp
  -- the line through `u₀` along the boundary of the half-plane
  set ℓ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => u₀ + s • EuclideanSpace.single 1 (1 : ℝ)
    with hℓ
  have hℓ0 : ∀ s, ℓ s 0 = 0 := fun s => by simp [hℓ, hu₀0]
  have hℓ1 : ∀ s, ℓ s 1 = u₀ 1 + s := fun s => by simp [hℓ]
  have hℓc : Continuous ℓ := by fun_prop
  have hℓz : ℓ 0 = u₀ := by simp [hℓ]
  have hrange : ∀ s, ℓ s ∈ range (𝓡∂ 2) := fun s => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (hℓ0 s).ge
  have hℓt : Filter.Tendsto ℓ (𝓝 0) (𝓝 u₀) := by
    have h := hℓc.tendsto 0
    rwa [hℓz] at h
  have htend : Filter.Tendsto ℓ (𝓝 0) (𝓝[range (𝓡∂ 2)] u₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hℓt, Filter.Eventually.of_forall hrange⟩
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ℓ s ∈ φ.target :=
    htend.eventually (extChartAt_target_mem_nhdsWithin p)
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), φ.symm (ℓ s) ∈ V := by
    have hc : Filter.Tendsto (fun s => φ.symm (ℓ s)) (𝓝 0) (𝓝 p) := by
      have h := (continuousAt_extChartAt_symm (I := 𝓡∂ 2) p).tendsto.comp hℓt
      rwa [extChartAt_to_inv] at h
    exact hc.eventually hV
  have hS : {s : ℝ | ℓ s ∈ φ.target ∧ φ.symm (ℓ s) ∈ V} ∈ 𝓝 (0 : ℝ) := h1.and h2
  have hinj : InjOn (fun s => φ.symm (ℓ s)) {s : ℝ | ℓ s ∈ φ.target ∧ φ.symm (ℓ s) ∈ V} := by
    intro s hs s' hs' heq
    have h := φ.symm.injOn hs.1 hs'.1 heq
    have h' := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h
    simp only [hℓ1] at h'
    linarith
  refine ((infinite_of_mem_nhds (0 : ℝ) hS).image hinj).mono ?_
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨hs.2, ?_⟩
  have hsrc : φ.symm (ℓ s) ∈ (chartAt (EuclideanHalfSpace 2) p).source := by
    rw [← extChartAt_source (I := 𝓡∂ 2)]
    exact φ.map_target hs.1
  refine (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hsrc).2 ?_
  rw [← hφ, φ.right_inv hs.1]
  exact hℓ0 s

/-- Removing finitely many points from the boundary of a surface leaves a dense subset of the
boundary. -/
theorem boundary_subset_closure_diff {P : Set F} (hP : P.Finite) :
    (𝓡∂ 2).boundary F ⊆ closure ((𝓡∂ 2).boundary F \ P) := by
  intro p hp
  refine mem_closure_iff_nhds.2 fun V hV => ?_
  obtain ⟨b, hb, hbP⟩ := (infinite_inter_boundary_of_mem_nhds hp hV).exists_notMem_finite hP
  exact ⟨b, hb.1, hb.2, hbP⟩

/-- Every boundary component of a surface contains a point outside a given finite set. -/
theorem exists_mem_connectedComponentIn_boundary_diff {P : Set F} (hP : P.Finite) {p : F}
    (hp : (𝓡∂ 2).IsBoundaryPoint p) :
    ∃ b ∈ (𝓡∂ 2).boundary F \ P, b ∈ connectedComponentIn ((𝓡∂ 2).boundary F) p := by
  obtain ⟨b, hb, hbP⟩ := (infinite_inter_boundary_of_mem_nhds hp
    (Manifold.HalfSpace.eventually_mem_connectedComponentIn_boundary hp)).exists_notMem_finite hP
  exact ⟨b, ⟨hb.2, hbP⟩, hb.1 hb.2⟩

variable [T2Space F]

/-! ### Diagrams without crossings on smooth relative multicurves -/

/-- **A smooth relative multicurve is a link diagram without crossings.**  Every smooth relative
multicurve with end points `P` is the underlying subset of a link diagram without crossings on
the surface marked by the boundary points outside `P`: near each of its points in the interior of
the surface it is an arc, and near each of its end points it is the end of an arc. -/
theorem exists_carrier_eq_of_isSmoothRelMulticurve {P C : Set F}
    (hC : IsSmoothRelMulticurve P C) :
    ∃ D : SurfaceDiagram ((𝓡∂ 2).boundary F \ P), D.carrier = C ∧ D.crossings = ∅ := by
  have hloc : ∀ p ∈ C, IsArcAt C p ∨ IsEndAt C p := by
    intro p hp
    obtain ⟨⟨U, hU, hpU, hUeq⟩, hK⟩ := hC.connectedComponentIn hp
    have hpK : p ∈ connectedComponentIn C p := mem_connectedComponentIn hp
    have key : IsArcAt (connectedComponentIn C p) p ∨ IsEndAt (connectedComponentIn C p) p := by
      rcases hK with ⟨hK1, hK2⟩ | ⟨γ, hγ, hd, hinj, hb, htr, hKγ⟩
      · -- a closed curve is a diagram without crossings
        obtain ⟨D₀, hD₀, h0⟩ :=
          exists_carrier_eq_of_isSmoothMulticurve (hK1.isSmoothMulticurve hK2)
        left
        rcases D₀.local_model p (hD₀ ▸ hpK) with h | h | h
        · rwa [hD₀] at h
        · exact absurd (show p ∈ D₀.crossings from h) (by rw [h0]; exact notMem_empty p)
        · exact absurd (isBoundaryPoint_of_isEndAt h)
            (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 (hK1.isInteriorPoint hpK))
      · -- an arc
        rw [hKγ] at hpK ⊢
        obtain ⟨t, ht, rfl⟩ := hpK
        by_cases hends : t = 0 ∨ t = 1
        · exact Or.inr (isEndAt_image_Icc zero_lt_one hγ hinj hends ((hb t ht).2 hends)
            (htr t (by simpa using hends)))
        · push Not at hends
          have ht' : t ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne ht.1 (Ne.symm hends.1), lt_of_le_of_ne ht.2 hends.2⟩
          refine Or.inl (isArcAt_image_Icc hγ hinj ht' (hd t ht) ?_)
          rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
          intro h
          rcases (hb t ht).1 h with h | h
          · exact hends.1 h
          · exact hends.2 h
    rcases key with h | h
    · exact Or.inl ((isArcAt_congr hU hpU hUeq).1 h)
    · exact Or.inr ((isEndAt_congr hU hpU hUeq).1 h)
  refine ⟨{ carrier := C
            mark := fun p => ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop)
            isCompact_carrier := hC.isCompact
            local_model := fun p hp => (hloc p hp).elim Or.inl fun h => Or.inr (Or.inr h)
            mark_eq := fun _ _ => rfl
            end_mem := fun p hp hb => ⟨fun h => h.2 (hC.inter_boundary_eq ▸ ⟨hp, hb⟩),
              exists_mem_connectedComponentIn_boundary_diff hC.even_ncard.1 hb⟩ }, rfl, ?_⟩
  ext p
  simp [mem_crossings_iff]

/-- Link diagrams without crossings on a surface marked by the boundary points outside a finite
set are isotopic exactly if their underlying subsets are smoothly isotopic relative to the
boundary: an isotopy that fixes the marked points fixes the whole boundary, in which they are
dense. -/
theorem isotopicB_iff_smoothIsotopicRelBoundary {P : Set F} (hP : P.Finite)
    {D D' : SurfaceDiagram ((𝓡∂ 2).boundary F \ P)} (h : D.crossings = ∅)
    (h' : D'.crossings = ∅) :
    D.IsotopicB D' ↔ SmoothIsotopicRelBoundary D.carrier D'.carrier := by
  constructor
  · rintro ⟨Φ, h1, h0, hB, him, -⟩
    refine ⟨Φ, h1, h0, fun t p hp => ?_, him⟩
    have hcl : IsClosed {q : F | Φ (t, q) = (t, q)} :=
      isClosed_eq (Φ.continuous.comp (continuous_const.prodMk continuous_id))
        (continuous_const.prodMk continuous_id)
    exact closure_minimal (fun b hb => hB t b hb) hcl (boundary_subset_closure_diff hP hp)
  · rintro ⟨Φ, h1, h0, hb, him⟩
    refine ⟨Φ, h1, h0, fun t b hb' => hb t b hb'.1, him, fun p N hN => ?_⟩
    have hD : D.mark p = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop) :=
      D.mark_eq_false_of_notMem (by rw [h]; exact notMem_empty p)
    have hD' : D'.mark (Φ (1, p)).2 =
        ((fun _ => False : F → Prop) : Filter.Germ (𝓝 (Φ (1, p)).2) Prop) :=
      D'.mark_eq_false_of_notMem (by rw [h']; exact notMem_empty _)
    rw [hD'] at hN
    rw [hD]
    rw [germ_eq_iff] at hN ⊢
    have hc : Filter.Tendsto (fun q : F => (Φ (1, q)).2) (𝓝 p) (𝓝 (Φ (1, p)).2) :=
      (timeMap Φ.toHomeomorph h1 1).continuous.continuousAt
    exact hc.eventually hN

/-- A link diagram without crossings on a smooth relative multicurve has no component that
bounds a smooth disc. -/
theorem isMulticurveOf_of_isSmoothRelMulticurve {P : Set F}
    {D : SurfaceDiagram ((𝓡∂ 2).boundary F \ P)} (h0 : D.crossings = ∅)
    (hD : IsSmoothRelMulticurve P D.carrier) : IsMulticurveOf BoundsSmoothDisk D :=
  ⟨h0, fun _ hp => hD.not_boundsSmoothDisk_connectedComponentIn hp⟩

end SurfaceDiagram

open SurfaceDiagram

variable [T2Space F]

/-- **The classes of the smooth relative multicurves are linearly independent.**  Let `P` be a
set of boundary points of the surface `F`.  In the module of link diagrams of `F` marked by the
boundary points outside `P`, with the curves bounding a smooth disc as trivial loops, there is a
linearly independent family `v` indexed by the isotopy classes of smooth relative multicurves
with end points `P`: the vector of a class is the class of any diagram without crossings on a
multicurve of the class. -/
theorem exists_linearIndependent_loopSkein_smoothRelMulticurveClass (P : Set F) (R : Type*)
    [CommRing R] (A : Rˣ) :
    ∃ v : SmoothRelMulticurveClass P →
        LoopSkein BoundsSmoothDisk R A ((𝓡∂ 2).boundary F \ P),
      LinearIndependent R v ∧
      ∀ (D : SurfaceDiagram ((𝓡∂ 2).boundary F \ P))
        (hC : IsSmoothRelMulticurve P D.carrier), D.crossings = ∅ →
        v (SmoothRelMulticurveClass.mk D.carrier hC) = LoopSkein.mk BoundsSmoothDisk R A D := by
  -- a diagram without crossings for each class
  have key : ∀ c : SmoothRelMulticurveClass P, ∃ D : SurfaceDiagram ((𝓡∂ 2).boundary F \ P),
      ∃ hC : IsSmoothRelMulticurve P D.carrier, D.crossings = ∅ ∧
        SmoothRelMulticurveClass.mk D.carrier hC = c := by
    intro c
    obtain ⟨C, hC, rfl⟩ := c.exists_mk_eq
    obtain ⟨D, rfl, h0⟩ := exists_carrier_eq_of_isSmoothRelMulticurve hC
    exact ⟨D, hC, h0, rfl⟩
  choose Dc hDc h0 hcls using key
  obtain ⟨b, hb⟩ := exists_basis_loopSkein_quotient (T := BoundsSmoothDisk) R A
    (B := (𝓡∂ 2).boundary F \ P) sdiff_subset isotopyInvariant_boundsSmoothDisk
  have hmc : ∀ c, IsMulticurveOf BoundsSmoothDisk (Dc c) := fun c =>
    isMulticurveOf_of_isSmoothRelMulticurve (h0 c) (hDc c)
  set j : SmoothRelMulticurveClass P →
      Quotient (multicurveSetoid BoundsSmoothDisk ((𝓡∂ 2).boundary F \ P)) :=
    fun c => Quotient.mk _ ⟨Dc c, hmc c⟩ with hj
  have hjinj : Function.Injective j := by
    intro c c' hcc
    have hiso : (Dc c).IsotopicB (Dc c') := Quotient.exact hcc
    rw [isotopicB_iff_smoothIsotopicRelBoundary (hDc c).even_ncard.1 (h0 c) (h0 c')] at hiso
    rw [← hcls c, ← hcls c']
    exact (SmoothRelMulticurveClass.mk_eq_mk_iff _ _).2 hiso
  refine ⟨fun c => LoopSkein.mk BoundsSmoothDisk R A (Dc c), ?_, fun D hC hD0 => ?_⟩
  · have hv : (fun c => LoopSkein.mk BoundsSmoothDisk R A (Dc c)) = b ∘ j := by
      funext c
      exact (hb (Dc c) (hmc c)).symm
    rw [hv]
    exact b.linearIndependent.comp j hjinj
  · have hiso : (Dc (SmoothRelMulticurveClass.mk D.carrier hC)).IsotopicB D := by
      rw [isotopicB_iff_smoothIsotopicRelBoundary hC.even_ncard.1 (h0 _) hD0]
      exact (SmoothRelMulticurveClass.mk_eq_mk_iff (hDc _) hC).1 (hcls _)
    exact LoopSkein.mk_eq_of_isotopic BoundsSmoothDisk R A hiso

end Skein
