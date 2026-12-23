/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Matched

/-!
# Composites of coloured cobordisms are unique

All composites of two coloured cobordisms represent the same morphism, if the coupons that are
inserted in one of them are small.

## Main results

* `Supplements.GraphHQFT.sameMorphism_of_notMem`: composites are unique.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat HQFT FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- A homeomorphism that carries the graph of `Q` to that of `Q'` carries base points back. -/
theorem exists_basing {Q Q' : GGraph X x} {h : Q.mapClass.Rep} (f : Q.space.W ≃ₜ Q'.space.W)
    (hs : f '' Q.graph.support = Q'.graph.support)
    (hb : f '' (𝓡∂ (2 + 1)).boundary Q.space.W = (𝓡∂ (2 + 1)).boundary Q'.space.W)
    {A : Set Q.space.W} (hA : f '' A = Q'.points)
    (hx : ∀ p : ↥Q.graph.supportᶜ, (p : Q.space.W) ∈ A → h.1.1 p = x) :
    ∃ B : Basing Q h, B.points = A := by
  have hc : ∀ w, f '' connectedComponent w = connectedComponent (f w) := fun w => by
    simpa [connectedComponentIn_univ] using f.image_connectedComponentIn (mem_univ w)
  refine ⟨⟨A, fun p hp => ?_, fun w hw hd => ?_, fun p hp => hp.elim (fun hp => h.1.2 p (.inl hp))
    (hx p)⟩, rfl⟩
  · obtain ⟨h₁, h₂, h₃⟩ := Q'.point_mem (f p) (hA.subset (mem_image_of_mem f hp))
    rw [← hc, ← hb, disjoint_image_iff f.injective] at h₂
    rw [← hc, ← hs, ← image_inter f.injective, image_nonempty] at h₃
    exact ⟨fun h => h₁ (hs.subset (mem_image_of_mem f h)), h₂, h₃⟩
  · obtain ⟨p', ⟨hp', hw'⟩, hu⟩ := Q'.existsUnique_point (f w) (hs.subset (mem_image_of_mem f hw))
      (by rwa [← hc, ← hb, disjoint_image_iff f.injective])
    obtain ⟨p, hp, rfl⟩ := hA.superset hp'
    rw [← hc] at hw' hu
    exact ⟨p, ⟨hp, f.injective.mem_set_image.1 hw'⟩, fun q hq => f.injective (hu _
      ⟨hA.subset (mem_image_of_mem f hq.1), mem_image_of_mem f hq.2⟩)⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q Q' : ColouredCobordism L N}

/-- **Composites are unique.**  If the coupons that are inserted in one composite contain no base
point of the surface between both parts, then all composites represent the same morphism. -/
theorem sameMorphism_of_notMem (hX : IsEilenbergMacLaneOneB G X) (hφ : HasPushes φ)
    (K : P.Composite R Q) (K' : P.Composite R Q')
    (h : ∀ m ∈ M.basepoints, K.j₀ (P.target.toFun m) ∉ Q.graph.support) : Q.SameMorphism Q' := by
  obtain ⟨p, hp, hQ'⟩ := K'.points_eq
  obtain ⟨p₀, -, hQ⟩ := K.points_eq
  obtain ⟨B, hB, rfl⟩ := subset_image_iff.1 hp
  obtain ⟨θ, H⟩ := exists_framedMatch K K'
  have hA := (H.image_points hB).trans hQ'.symm
  have hd : ∀ w ∈ K.j₀ '' P.points ∪ K.j₁ '' R.points ∪ (K.j₀ ∘ P.target.toFun) '' B,
      w ∉ Q.graph.support := by
    rintro w (hw | ⟨m, hm, rfl⟩)
    exacts [(Q.point_mem w (hQ.superset (.inl hw))).1, h m (hB hm)]
  have hx : ∀ w : ↥Q.graph.supportᶜ,
      (w : Q.space.W) ∈ K.j₀ '' P.points ∪ K.j₁ '' R.points ∪ (K.j₀ ∘ P.target.toFun) '' B →
        K.gluedMap.1.1 w = x := by
    rintro w (hw | ⟨m, hm, hw⟩)
    · exact K.gluedMap.1.2 w (.inr (hQ.superset (.inl hw)))
    · have hm₁ : P.target.toFun m ∉ P.graph.support := fun h =>
        w.2 (mem_of_eq_of_mem hw.symm (image_support_subset₀ K ⟨_, h, rfl⟩))
      exact (K.part₀.isPart.2.2.2 ⟨_, hm₁⟩ w hw.symm).trans (K.part₀.map.1.2 _ (.inl (.inr
        ⟨_, P.target.image_basepoints.subset ⟨m, hB hm, rfl⟩, rfl⟩)))
  obtain ⟨Ψ, hs, hF, hc⟩ := H.exists_isotopy
    (.of_finite_image (hA ▸ Q'.finite_points) θ.injective.injOn) (disjoint_left.2 hd)
      (hA ▸ disjoint_left.2 fun w hw => (Q'.point_mem w hw).1)
  obtain ⟨D, hD⟩ := exists_basing (θ.trans (Ψ.diffeo 1)).toHomeomorph
    (H.matchesGraph hs hF hc).image_support ((congrArg _ ((θ.trans
      (Ψ.diffeo 1)).isLocalDiffeomorph.preimage_boundary (by simp)).symm).trans
        (image_preimage_eq _ (θ.trans (Ψ.diffeo 1)).surjective))
    ((image_comp (Ψ.toFun 1) θ _).trans ((congrArg _ hA).trans ((image_congr fun w hw =>
      Ψ.fixed 1 w (disjoint_left.1 hs (.inl (hA.superset hw)))).trans (image_id' _)))) hx
  obtain ⟨v, e₀, e₁, K₂, hK₂, h₂⟩ := exists_composite hφ K D ⟨_, image_mono hB, hD⟩
  exact .trans _ _ _ h₂ (sameMorphism_of_points_eq hX K₂ K' hB (hK₂ ▸ hD) hQ')

end Supplements.GraphHQFT
