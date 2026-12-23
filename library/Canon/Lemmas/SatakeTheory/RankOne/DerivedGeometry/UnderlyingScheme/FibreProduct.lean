import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.DiscreteEdges
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Unique
import Canon.Lemmas.InfinityCat.PathFibreProduct.DiscreteFibres

/-!
# The scheme underlying a fibre product of prestacks

The points of a scheme fibre product are the pairs of points with one image, and on ordinary
algebras the points of the three prestacks are discrete.  So the scheme fibre product of the
underlying schemes underlies the fibre product of prestacks, and the projections of a fibre
product of proper maps are proper.

## Main results

* `InfinityCat.isPullback_nerveMap_elements`: nerves of elements preserve pullbacks of functors.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet Limits
  AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

variable {C : Type (u + 1)} [Category.{u} C]

/-- If a square of functors is a pullback on each object, the nerves of their categories of
elements form a pullback. -/
theorem isPullback_nerveMap_elements {F G H K : C ⥤ Type u} {α : F ⟶ G} {β : F ⟶ H} {γ : G ⟶ K}
    {δ : H ⟶ K} (h : ∀ c, IsPullback (α.app c) (β.app c) (γ.app c) (δ.app c)) :
    IsPullback (nerveMap (CategoryOfElements.map α) :
        (nerve F.Elements : SSet.{u + 1}) ⟶ nerve G.Elements)
      (nerveMap (CategoryOfElements.map β)) (nerveMap (CategoryOfElements.map γ))
      (nerveMap (CategoryOfElements.map δ)) := by
  refine IsPullback.of_forall_isPullback_app fun Δ => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun s => ?_
    change ComposableArrows F.Elements Δ.unop.len at s
    refine elementsChain_ext _ _ rfl ?_
    change K.elementsMk (s.obj 0).1 (γ.app _ (α.app _ (s.obj 0).2)) =
      K.elementsMk (s.obj 0).1 (δ.app _ (β.app _ (s.obj 0).2))
    exact congrArg (Sigma.mk _) (ConcreteCategory.congr_hom (h (s.obj 0).1).w (s.obj 0).2)
  · rintro s t ⟨h₁, h₂⟩
    change ComposableArrows F.Elements Δ.unop.len at s t
    change s ⋙ CategoryOfElements.map α = t ⋙ CategoryOfElements.map α at h₁
    change s ⋙ CategoryOfElements.map β = t ⋙ CategoryOfElements.map β at h₂
    refine elementsChain_ext s t (congrArg (· ⋙ CategoryOfElements.π G) h₁) ?_
    have e₁ : (CategoryOfElements.map α).obj (s.obj 0) = (CategoryOfElements.map α).obj (t.obj 0) :=
      congrArg (fun c : ComposableArrows G.Elements Δ.unop.len => c.obj 0) h₁
    have e₂ : (CategoryOfElements.map β).obj (s.obj 0) = (CategoryOfElements.map β).obj (t.obj 0) :=
      congrArg (fun c : ComposableArrows H.Elements Δ.unop.len => c.obj 0) h₂
    generalize s.obj 0 = x at *
    generalize t.obj 0 = y at *
    obtain ⟨c, x⟩ := x
    obtain ⟨d, y⟩ := y
    obtain rfl : c = d := congrArg Sigma.fst e₁
    exact congrArg (Sigma.mk c) (((Types.isPullback_iff _ _ _ _).1 (h c)).2.1 x y
      ⟨eq_of_heq (Sigma.mk.inj e₁).2, eq_of_heq (Sigma.mk.inj e₂).2⟩)
  · intro s t hst
    change ComposableArrows G.Elements Δ.unop.len at s
    change ComposableArrows H.Elements Δ.unop.len at t
    change s ⋙ CategoryOfElements.map γ = t ⋙ CategoryOfElements.map δ at hst
    have hst₀ : (CategoryOfElements.map γ).obj (s.obj 0) =
      (CategoryOfElements.map δ).obj (t.obj 0) :=
      congrArg (fun c : ComposableArrows K.Elements Δ.unop.len => c.obj 0) hst
    obtain ⟨y, hy⟩ : ∃ y, t.obj 0 = H.elementsMk (s.obj 0).1 y :=
      ⟨(congrArg Sigma.fst hst₀).symm ▸ (t.obj 0).2, Sigma.ext (congrArg Sigma.fst hst₀).symm
        (eqRec_heq (congrArg Sigma.fst hst₀).symm (t.obj 0).2).symm⟩
    rw [hy] at hst₀
    obtain ⟨x, hxs, hxt⟩ := ((Types.isPullback_iff _ _ _ _).1 (h (s.obj 0).1)).2.2
      (s.obj 0).2 y (eq_of_heq (Sigma.mk.inj hst₀).2)
    obtain ⟨z, hz, hz₀⟩ := exists_elementsChain (G := F) (s ⋙ CategoryOfElements.π G) x
    refine ⟨z, elementsChain_ext _ _ hz ?_,
      elementsChain_ext _ _ (hz.trans (congrArg (· ⋙ CategoryOfElements.π K) hst)) ?_⟩
    · exact (congrArg (CategoryOfElements.map α).obj hz₀).trans (congrArg (Sigma.mk _) hxs)
    · exact (congrArg (CategoryOfElements.map β).obj hz₀).trans
        ((congrArg (Sigma.mk _) hxt).trans hy.symm)

end SatakeTheory.RankOne.InfinityCat

end
