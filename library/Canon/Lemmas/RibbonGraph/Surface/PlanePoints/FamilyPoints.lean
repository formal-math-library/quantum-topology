/-
Points and coupons at finitely many disjoint embedded planes.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.FamilyInclusion
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.FamilyNatural
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.PointFunctor
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Points at several embedded planes

For disjoint embedded planes of a surface, colours give their points at the framed centres and
morphisms their coupons, placed beside each other. This functor of several variables depends only
on the framed centres.

## Main definitions

* `RibbonGraphB.SkeinCat.pointsOf`: the functor.

## Main statements

* `RibbonGraphB.SkeinCat.pointsOf_congr`: it depends only on the framed centres.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] {r : ℕ}

/-- The ranges of the members of a family of embedded planes are disjoint. -/
abbrev PlaneEmbedding.PairwiseDisjoint (φ : Fin r → PlaneEmbedding N) : Prop :=
  Pairwise fun i j => _root_.Disjoint ((φ i).range : Set N) (φ j).range

theorem PlaneEmbedding.PairwiseDisjoint.mono {φ ψ : Fin r → PlaneEmbedding N}
    (h : PlaneEmbedding.PairwiseDisjoint φ) (hle : ∀ i, (ψ i).range ≤ (φ i).range) :
    PlaneEmbedding.PairwiseDisjoint ψ :=
  fun _ _ hij => (h hij).mono (hle _) (hle _)

namespace SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  [T2Space N] [IsOrientedAtlas N] {U : Opens N}

/-- Points and coupons at disjoint embedded planes, beside each other. -/
def pointsOf {φ : Fin r → PlaneEmbedding N} (hφ : PlaneEmbedding.PairwiseDisjoint φ)
    (hle : ∀ i, (φ i).range ≤ U) : (Fin r → C) ⥤ SkeinCat k θ U :=
  Functor.pi (fun i => pointCouponAt k θ hθ (φ i) le_rfl) ⋙ juxtaposeFamily k θ hle hφ

variable {φ ψ : Fin r → PlaneEmbedding N} (hφ : PlaneEmbedding.PairwiseDisjoint φ)
  (hψ : PlaneEmbedding.PairwiseDisjoint ψ) (hle : ∀ i, (φ i).range ≤ U)
  (hle' : ∀ i, (ψ i).range ≤ U)

/-- The value on colours: the framed centres, coloured and outgoing. -/
theorem pts_pointsOf_obj (X : Fin r → C) :
    (boundary k θ ((pointsOf k θ hθ hφ hle).obj X)).pts =
      Set.range fun i => ((φ i).framed, X i, true) := by
  have e : ∀ i, boundary k θ ((pointCouponAt k θ hθ (φ i) le_rfl).obj (X i)) =
      SurfaceBoundary.single (φ i).range (φ i).framed ((φ i).mem_range _) (φ i).framed_snd_ne_zero
        (X i) true := fun i =>
    (congrArg (boundary k θ) (pointCouponAt_obj k θ hθ (φ i) le_rfl (X i))).trans rfl
  show ⋃ i, (boundary k θ ((pointCouponAt k θ hθ (φ i) le_rfl).obj (X i))).pts = _
  simp only [e]
  exact iUnion_singleton_eq_range _

/-- The functor built over larger disjoint pieces around planes with the same framed centres. -/
theorem pointsOf_eq_pi_comp {V : Fin r → Opens N} (hV : ∀ i, V i ≤ U)
    (hVd : Pairwise fun i j => _root_.Disjoint (V i : Set N) (V j)) (hr : ∀ i, (ψ i).range ≤ V i)
    {χ : Fin r → PlaneEmbedding N} (hχV : ∀ i, (χ i).range ≤ V i)
    (h : ∀ i, (ψ i).framed = (χ i).framed) :
    pointsOf k θ hθ hψ hle' =
      Functor.pi (fun i => pointCouponAt k θ hθ (χ i) (hχV i)) ⋙ juxtaposeFamily k θ hV hVd := by
  have hi : ∀ i, pointCouponAt k θ hθ (χ i) (hχV i) =
      pointCouponAt k θ hθ (ψ i) le_rfl ⋙ inclusion k θ (hr i) := fun i => by
    rw [pointCouponAt_congr k θ hθ (h i).symm (hχV i) (hr i)]
    exact (congrArg (pointCoupon k θ hθ ⋙ ·)
      ((induced_comp k θ (ψ i).toFun (ψ i).contMDiff (ψ i).injective (ψ i).det_pos
        (fun p _ => (ψ i).mem_range p) id contMDiff_id Function.injective_id det_mfderiv_id_pos
        (fun p hp => hr i hp) (ψ i).contMDiff (ψ i).injective (ψ i).det_pos
        (fun p _ => hr i ((ψ i).mem_range p))).symm.trans
          (congrArg (induced k θ (ψ i).toFun _ _ _ ⋙ ·)
            (induced_id k θ (hr i) contMDiff_id Function.injective_id det_mfderiv_id_pos
              fun p hp => hr i hp))))
  simp only [hi]
  show _ = Functor.pi (fun i => pointCouponAt k θ hθ (ψ i) le_rfl) ⋙
    Functor.pi (fun i => inclusion k θ (hr i)) ⋙ juxtaposeFamily k θ hV hVd
  rw [pi_inclusion_comp_juxtaposeFamily k θ hV hVd hle' hψ hr le_rfl, inclusion_le_rfl]
  exact (congrArg (Functor.pi (fun i => pointCouponAt k θ hθ (ψ i) le_rfl) ⋙ ·)
    (Functor.comp_id _)).symm

/-- Planes inside those of a family with the same framed centres. -/
theorem pointsOf_congr_of_le (hr : ∀ i, (ψ i).range ≤ (φ i).range)
    (h : ∀ i, (ψ i).framed = (φ i).framed) :
    pointsOf k θ hθ hψ hle' = pointsOf k θ hθ hφ hle :=
  pointsOf_eq_pi_comp k θ hθ hψ hle' hle hφ hr (fun _ => le_rfl) h

/-- **Only the framed centres matter.** -/
theorem pointsOf_congr (h : ∀ i, (φ i).framed = (ψ i).framed) :
    pointsOf k θ hθ hφ hle = pointsOf k θ hθ hψ hle' := by
  have hev : ∀ᶠ c in atTop, ∀ i, (((φ i).shrink c).range : Set N) ⊆ (ψ i).range :=
    eventually_all.2 fun i => by
      obtain ⟨c₀, hc⟩ := (φ i).exists_shrink (ψ i).range.2
        ((congrArg (·.proj) (h i)).symm ▸ (ψ i).mem_range _)
      exact eventually_atTop.2 ⟨c₀, hc⟩
  obtain ⟨c, hc⟩ := hev.exists
  have hχ : PlaneEmbedding.PairwiseDisjoint fun i => (φ i).shrink c :=
    hφ.mono fun i => (φ i).range_shrink_le c
  have hχU : ∀ i, ((φ i).shrink c).range ≤ U := fun i => ((φ i).range_shrink_le c).trans (hle i)
  rw [← pointsOf_congr_of_le k θ hθ hφ hχ hle hχU (fun i => (φ i).range_shrink_le c)
      fun i => (φ i).framed_shrink c,
    pointsOf_congr_of_le k θ hθ hψ hχ hle' hχU hc
      fun i => ((φ i).framed_shrink c).trans (h i)]

end SkeinCat

end RibbonGraphB

end
