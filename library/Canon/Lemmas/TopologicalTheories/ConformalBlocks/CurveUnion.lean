/-
Pointed curves on disjoint unions of marked surfaces.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.PointedUnion
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Pieces

/-!
# Pointed curves on disjoint unions

Two complex structures give one on the disjoint union of their surfaces, and two pointed curves
give a pointed curve made of them.

## Main definitions and results

* `FarTopology.ConformalBlocks.ComplexStructure.sum`: the complex structure of a disjoint union.
* `FarTopology.ConformalBlocks.PointedCurve.exists_isUnion`: the curve made of two curves.
-/

open Set Filter Topology BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The complex structure of a disjoint union, given on the two summands. -/
def ComplexStructure.sum {S T : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)
    (D : ComplexStructure T) : ComplexStructure (S.sum T) where
  chartedSpace := inferInstanceAs (ChartedSpace ℂ (C.Curve ⊕ D.Curve))
  isRiemannSurface := inferInstanceAs (RiemannSurface (C.Curve ⊕ D.Curve))
  contMDiffOn_chart e he := by
    rcases @ChartedSpace.mem_atlas_sum ℂ S.carrier T.carrier _ _ _ C.chartedSpace D.chartedSpace
        _ e he with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine (Manifold.contMDiffAt_sum_inl_iff.2 ?_).contMDiffWithinAt
      exact ((C.contMDiffOn_chart f hf).contMDiffAt (f.open_source.mem_nhds hx)).congr_of_eventuallyEq
        (Eventually.of_forall fun y => f.lift_openEmbedding_apply _)
    · rintro _ ⟨x, hx, rfl⟩
      refine (Manifold.contMDiffAt_sum_inr_iff.2 ?_).contMDiffWithinAt
      exact ((D.contMDiffOn_chart f hf).contMDiffAt (f.open_source.mem_nhds hx)).congr_of_eventuallyEq
        (Eventually.of_forall fun y => f.lift_openEmbedding_apply _)
  preservesAt_chart e he := by
    rcases @ChartedSpace.mem_atlas_sum ℂ S.carrier T.carrier _ _ _ C.chartedSpace D.chartedSpace
        _ e he with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ x).1
        ((C.preservesAt_chart f hf x hx).congr_of_eventuallyEq
          (Eventually.of_forall fun y => (f.lift_openEmbedding_apply _).symm))
    · rintro _ ⟨x, hx, rfl⟩
      exact (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ x).1
        ((D.preservesAt_chart f hf x hx).congr_of_eventuallyEq
          (Eventually.of_forall fun y => (f.lift_openEmbedding_apply _).symm))

/-- The inclusion of the first summand is holomorphic. -/
theorem ComplexStructure.mdifferentiable_inl {S T : BordismB.ClosedOrientedManifold 2}
    (C : ComplexStructure S) (D : ComplexStructure T) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) (M' := (C.sum D).Curve) Sum.inl :=
  fun x => (ContMDiff.inl (I := 𝓘(ℂ)) (n := ω) (M := C.Curve) (M' := D.Curve) x).mdifferentiableAt
    (by simp)

/-- The inclusion of the second summand is holomorphic. -/
theorem ComplexStructure.mdifferentiable_inr {S T : BordismB.ClosedOrientedManifold 2}
    (C : ComplexStructure S) (D : ComplexStructure T) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := D.Curve) (M' := (C.sum D).Curve) Sum.inr :=
  fun x => (ContMDiff.inr (I := 𝓘(ℂ)) (n := ω) (M := C.Curve) (M' := D.Curve) x).mdifferentiableAt
    (by simp)

variable {S T : MarkedSurface} {m₁ m₂ : ℕ}

/-- **Two pointed curves make a pointed curve on the disjoint union.** -/
theorem PointedCurve.exists_isUnion (c₁ : PointedCurve S m₁) (c₂ : PointedCurve T m₂) :
    ∃ c, PointedCurve.IsUnion c₁ c₂ c := by
  obtain ⟨u, hu₁, hu₂, hu₃, hu₄⟩ := exists_pointIndex_union_equiv S T m₁ m₂
  let C : ComplexStructure (S.surface.sum T.surface) :=
    c₁.complexStructure.sum c₂.complexStructure
  let pt : PointIndex S m₁ ⊕ PointIndex T m₂ → C.Curve :=
    Sum.elim (fun i => Sum.inl (c₁.point i)) fun i => Sum.inr (c₂.point i)
  have hpt : Function.Injective pt := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (c₁.insertion.point_injective (Sum.inl_injective h))
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg Sum.inr (c₂.insertion.point_injective (Sum.inr_injective h))
  let e₁ : PointIndex S m₁ → OpenPartialHomeomorph C.Curve ℂ := fun i =>
    (c₁.insertion.coord i).lift_openEmbedding (IsOpenEmbedding.inl (X := c₁.complexStructure.Curve)
      (Y := c₂.complexStructure.Curve))
  let e₂ : PointIndex T m₂ → OpenPartialHomeomorph C.Curve ℂ := fun i =>
    (c₂.insertion.coord i).lift_openEmbedding (IsOpenEmbedding.inr (X := c₁.complexStructure.Curve)
      (Y := c₂.complexStructure.Curve))
  have he₁ : ∀ i x, e₁ i (Sum.inl x) = c₁.coord i x := fun i x =>
    OpenPartialHomeomorph.lift_openEmbedding_apply _ _
  have he₂ : ∀ i x, e₂ i (Sum.inr x) = c₂.coord i x := fun i x =>
    OpenPartialHomeomorph.lift_openEmbedding_apply _ _
  let P : CFT.InsertionData C.Curve (PointIndex (S.union T) (m₁ + m₂)) :=
    ⟨⟨⟨pt ∘ u.symm, hpt.comp u.symm.injective⟩, Sum.elim e₁ e₂ ∘ u.symm⟩, fun i => by
      obtain ⟨j, rfl⟩ := u.surjective i
      simp only [Function.Embedding.coeFn_mk, Function.comp_apply, Equiv.symm_apply_apply]
      rcases j with a | a
      · obtain ⟨h, h', h''⟩ := c₁.insertion.2 a
        have : Nonempty c₁.complexStructure.Curve := ⟨c₁.point a⟩
        exact ⟨StableMappingClass.Recon.lift_openEmbedding_mem_maximalAtlas
          (ComplexStructure.mdifferentiable_inl _ _) IsOpenEmbedding.inl h, mem_image_of_mem _ h',
          (he₁ a _).trans h''⟩
      · obtain ⟨h, h', h''⟩ := c₂.insertion.2 a
        have : Nonempty c₂.complexStructure.Curve := ⟨c₂.point a⟩
        exact ⟨StableMappingClass.Recon.lift_openEmbedding_mem_maximalAtlas
          (ComplexStructure.mdifferentiable_inr _ _) IsOpenEmbedding.inr h, mem_image_of_mem _ h',
          (he₂ a _).trans h''⟩⟩
  have hP₁ : ∀ i, P.point (u (.inl i)) = Sum.inl (c₁.point i) := fun i =>
    congrArg pt (u.symm_apply_apply _)
  have hP₂ : ∀ i, P.point (u (.inr i)) = Sum.inr (c₂.point i) := fun i =>
    congrArg pt (u.symm_apply_apply _)
  have hC₁ : ∀ i, P.coord (u (.inl i)) = e₁ i := fun i =>
    congrArg (Sum.elim e₁ e₂) (u.symm_apply_apply _)
  have hC₂ : ∀ i, P.coord (u (.inr i)) = e₂ i := fun i =>
    congrArg (Sum.elim e₁ e₂) (u.symm_apply_apply _)
  refine ⟨{ complexStructure := C, insertion := P, point_inl := ?_, exists_point_mem := ?_,
            coord_ray := ?_ },
    ComplexStructure.mdifferentiable_inl _ _, ComplexStructure.mdifferentiable_inr _ _,
    fun k => ?_, fun k => ?_, fun i => ?_, fun i => ?_⟩
  · rintro ⟨a | b, h⟩
    · exact ((congrArg P.point (hu₁ ⟨a, Finset.inl_mem_disjSum.1 h⟩)).symm.trans (hP₁ _)).trans
        (congrArg Sum.inl (c₁.point_inl _))
    · exact ((congrArg P.point (hu₂ ⟨b, Finset.inr_mem_disjSum.1 h⟩)).symm.trans (hP₂ _)).trans
        (congrArg Sum.inr (c₂.point_inl _))
  · rintro (x | x)
    · obtain ⟨i, hi⟩ := c₁.exists_point_mem x
      exact ⟨u (.inl i), hP₁ i ▸
        continuous_inl.image_connectedComponent_subset x (mem_image_of_mem Sum.inl hi)⟩
    · obtain ⟨i, hi⟩ := c₂.exists_point_mem x
      exact ⟨u (.inr i), hP₂ i ▸
        continuous_inr.image_connectedComponent_subset x (mem_image_of_mem Sum.inr hi)⟩
  · rintro ⟨a | b, h⟩ v hv hray
    · have hc : P.coord (Sum.inl (⟨Sum.inl a, h⟩ : (S.union T).points)) =
          e₁ (Sum.inl ⟨a, Finset.inl_mem_disjSum.1 h⟩) :=
        (congrArg P.coord (hu₁ ⟨a, _⟩)).symm.trans (hC₁ _)
      have hd : mfderiv (M := (S.surface.sum T.surface).carrier) (𝓡 2) 𝓘(ℝ, ℂ)
          (e₁ (Sum.inl ⟨a, Finset.inl_mem_disjSum.1 h⟩)) (Sum.inl a) =
          mfderiv (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ)
            (c₁.coord (Sum.inl ⟨a, Finset.inl_mem_disjSum.1 h⟩)) a :=
        (Manifold.mfderiv_comp_inl _ _).symm.trans
          (by congr 1; exact funext (he₁ _))
      rw [hc]
      exact hd ▸ c₁.coord_ray ⟨a, Finset.inl_mem_disjSum.1 h⟩ v hv hray
    · have hc : P.coord (Sum.inl (⟨Sum.inr b, h⟩ : (S.union T).points)) =
          e₂ (Sum.inl ⟨b, Finset.inr_mem_disjSum.1 h⟩) :=
        (congrArg P.coord (hu₂ ⟨b, _⟩)).symm.trans (hC₂ _)
      have hd : mfderiv (M := (S.surface.sum T.surface).carrier) (𝓡 2) 𝓘(ℝ, ℂ)
          (e₂ (Sum.inl ⟨b, Finset.inr_mem_disjSum.1 h⟩)) (Sum.inr b) =
          mfderiv (M := T.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ)
            (c₂.coord (Sum.inl ⟨b, Finset.inr_mem_disjSum.1 h⟩)) b :=
        (Manifold.mfderiv_comp_inr _ _).symm.trans
          (by congr 1; exact funext (he₂ _))
      rw [hc]
      exact hd ▸ c₂.coord_ray ⟨b, Finset.inr_mem_disjSum.1 h⟩ v hv hray
  · exact (congrArg P.point (hu₃ k)).symm.trans (hP₁ _)
  · exact (congrArg P.point (hu₄ k)).symm.trans (hP₂ _)
  · refine Eventually.of_forall fun x => ?_
    have hi : i.map (MarkedSurface.sumInl S T) (Fin.castAdd m₂) = u (.inl i) := by
      rcases i with p | k
      · exact (hu₁ p).symm
      · exact (hu₃ k).symm
    change P.coord (i.map _ _) (Sum.inl x) = _
    rw [hi, hC₁]
    exact he₁ i x
  · refine Eventually.of_forall fun x => ?_
    have hi : i.map (MarkedSurface.sumInr S T) (Fin.natAdd m₁) = u (.inr i) := by
      rcases i with p | k
      · exact (hu₂ p).symm
      · exact (hu₄ k).symm
    change P.coord (i.map _ _) (Sum.inr x) = _
    rw [hi, hC₂]
    exact he₂ i x

end FarTopology.ConformalBlocks

end
