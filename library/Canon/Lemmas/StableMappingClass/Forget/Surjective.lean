/-
Forgetting one marked point is onto.
-/
import Canon.StableMappingClass.Forget
import Canon.Lemmas.Surface.PointPush.Exists

/-!
# Forgetting one marked point is onto

An isotopy drags the image of the marked point back along a path of interior points, so every
mapping class has a representative fixing the point.

## Main results

* `StableMappingClass.forgetMarked_singleton_surjective`.
-/

open scoped Manifold ContDiff
open Set

namespace StableMappingClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- On a connected manifold without boundary every mapping class has a representative fixing a
given point. -/
theorem forgetMarked_singleton_surjective [BoundarylessManifold I S] [PathConnectedSpace S]
    (o : Manifold.Orientation I S) (x : S) :
    Function.Surjective (forgetMarked o ({x} : Set S)) := by
  intro φ
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨q⟩ := PathConnectedSpace.joined x ((f : S ≃ₜ S).symm x)
  obtain ⟨F, p, hF, hFs, hF0, hp, -⟩ := Surface.exists_isotopy_tracking o q fun t =>
    BoundarylessManifold.isInteriorPoint
  have hend : F 1 x = (f : S ≃ₜ S).symm x := by simpa using (hp 1).symm
  have hm : (f : S ≃ₜ S) * F 1 ∈ Surface.diffeoGroup o ({x} : Set S) :=
    ⟨(mul_mem f.2 (hF 1)).1, show ((f : S ≃ₜ S) * F 1 : S ≃ₜ S) '' {x} = {x} by
      rw [image_singleton, Homeomorph.mul_apply, hend, Homeomorph.apply_symm_apply]⟩
  refine ⟨QuotientGroup.mk ⟨_, hm⟩, Surface.Mod.mk_eq_mk_iff.2 ?_⟩
  have h : Surface.SmoothIsotopicThrough I (Surface.diffeoGroup o (∅ : Set S)) 1 (F 1) :=
    ⟨F, hF, hFs, hF0, rfl⟩
  simpa using (Surface.SmoothIsotopicThrough.refl f.2
    (Surface.contMDiff_of_mem_diffeoGroup f.2)).mul h.symm

end StableMappingClass
