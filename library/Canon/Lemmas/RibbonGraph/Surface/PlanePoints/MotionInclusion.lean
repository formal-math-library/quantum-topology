/-
Points and motions at planes, included in a larger open subset.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.FamilyInclusion
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.FamilyMotion

/-!
# Points at planes in a larger open subset

Juxtaposition, the points at disjoint planes and their motions along segments of frames do not
depend on the open subset around the planes.

## Main statements

* `RibbonGraphB.SkeinCat.pointsOf_comp_inclusion`: the points.
* `RibbonGraphB.SkeinCat.map_chartMotion_inclusion`: the motions.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB.SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (ℝ × ℝ) N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] {r : ℕ} {U U' : Opens N} (h : U ≤ U')

/-- Juxtaposition followed by an inclusion is juxtaposition in the larger open subset. -/
theorem juxtaposeFamily_comp_inclusion {V : Fin r → Opens N} (hV : ∀ i, V i ≤ U)
    (hVd : Pairwise fun i j => _root_.Disjoint (V i : Set N) (V j)) :
    juxtaposeFamily k θ hV hVd (C := C) ⋙ inclusion k θ h =
      juxtaposeFamily k θ (fun i => (hV i).trans h) hVd := by
  rw [← pi_inclusion_comp_juxtaposeFamily k θ (fun i => (hV i).trans h) hVd hV hVd
    (fun _ => le_rfl) h]
  simp only [inclusion_le_rfl]
  rfl

variable {χ : Fin r → PlaneEmbedding N} (hχ : PlaneEmbedding.PairwiseDisjoint χ)
  (hle : ∀ i, (χ i).range ≤ U)

/-- **Points at planes in a larger open subset.** -/
theorem pointsOf_comp_inclusion :
    pointsOf k θ hθ hχ hle ⋙ inclusion k θ h = pointsOf k θ hθ hχ fun i => (hle i).trans h :=
  (Functor.assoc _ _ _).trans (congrArg (_ ⋙ ·) (juxtaposeFamily_comp_inclusion k θ h hle hχ))

variable {H : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hH : Convex ℝ H) (hne : ∀ z ∈ H, z.2 ≠ 0)
  {x y : Fin r → (ℝ × ℝ) × (ℝ × ℝ)} (hx : ∀ i, x i ∈ H) (hy : ∀ i, y i ∈ H)

/-- **Motions in a larger open subset.** -/
theorem map_chartMotion_inclusion (X : Fin r → C) :
    Arrow.mk ((inclusion k θ h).map ((chartMotion k θ hθ hχ hle hH hne hx hy).hom.app X)) =
      Arrow.mk ((chartMotion k θ hθ hχ (fun i => (hle i).trans h) hH hne hx hy).hom.app X) :=
  congrArg (fun F => F.mapArrow.obj (Arrow.mk ((NatIso.pi fun i => Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (pointCoupon k θ hθ) (frameMotion k θ hH hne (hx i) (hy i)))
      (planeInduced k θ (χ i))).hom.app X)))
    (juxtaposeFamily_comp_inclusion k θ h hle hχ)

end RibbonGraphB.SkeinCat

end
