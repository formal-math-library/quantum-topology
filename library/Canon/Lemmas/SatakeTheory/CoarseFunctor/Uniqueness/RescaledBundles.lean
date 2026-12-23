import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RescaledPoints

/-!
# Bundles with roots for two identifications of the ratios of a line

The chains with no modification have a bundle with a root at their one cut.  It does not change when
the roots of the maps to discs are multiplied by square roots.

## Main results

* `SatakeTheory.CoarseFunctor.RatioRoots.bunIdentityPoint_rescale`: the statement for points.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement

namespace SatakeTheory.CoarseFunctor.RatioRoots

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ χ' : RatioFamily.{u, u + 1} L}
  (W : RatioRoots χ χ') {hχ : IsDetRatio χ} (hχ' : IsDetRatio χ')

theorem rootPoint_rescale (c : (IsOneColoured hχ).FullSubcategory)
    (h : HeckeChain.IsBunLevel χ hχ c.obj)
    (h' : HeckeChain.IsBunLevel χ' hχ' ((W.rescaleFunctor hχ hχ').obj c)) :
    HeckeChain.rootPoint χ' hχ' _ h' = HeckeChain.rootPoint χ hχ _ h := by
  obtain ⟨A | B | s, hc⟩ := c
  · rfl
  · exact (HeckeChain.isEmpty_colours h.2).1.elim B.operation.root
  · exact (HeckeChain.isEmpty_colours h.2).2.elim s.1.root

theorem rootMap_rescale {c c' : (IsOneColoured hχ).FullSubcategory} (f : c ⟶ c')
    (h : HeckeChain.IsBunLevel χ hχ c.obj) (h₁ : HeckeChain.IsBunLevel χ hχ c'.obj)
    (h' : HeckeChain.IsBunLevel χ' hχ' ((W.rescaleFunctor hχ hχ').obj c))
    (h₁' : HeckeChain.IsBunLevel χ' hχ' ((W.rescaleFunctor hχ hχ').obj c')) :
    HEq (HeckeChain.rootMap χ' hχ' ((W.rescaleFunctor hχ hχ').map f) h' h₁')
      (HeckeChain.rootMap χ hχ f.hom h h₁) := by
  obtain ⟨A | B | s, hc⟩ := c
  · obtain ⟨A' | B | s, hc'⟩ := c'
    · exact HEq.rfl
    · exact (HeckeChain.isEmpty_colours h₁.2).1.elim B.operation.root
    · exact (HeckeChain.isEmpty_colours h₁.2).2.elim s.1.root
  · exact (HeckeChain.isEmpty_colours h.2).1.elim B.operation.root
  · exact (HeckeChain.isEmpty_colours h.2).2.elim s.1.root

/-- The bundles with roots of chains with no modification stay. -/
theorem bunRoots_rescale {n : ℕ} (c : ComposableArrows (HeckeChain χ hχ) n)
    (hc : ∀ i, IsOneColoured hχ (c.obj i)) (h : ∀ i, HeckeChain.IsBunLevel χ hχ (c.obj i))
    (h' : ∀ i, HeckeChain.IsBunLevel χ' hχ'
      (((IsOneColoured hχ).lift c hc ⋙ W.rescaleFunctor hχ hχ').obj i)) :
    (HeckeChain.IsBunLevel χ' hχ').lift
        ((IsOneColoured hχ).lift c hc ⋙ W.rescaleFunctor hχ hχ') h' ⋙
        HeckeChain.bunRoots χ' hχ' =
      (HeckeChain.IsBunLevel χ hχ).lift c h ⋙ HeckeChain.bunRoots χ hχ :=
  CategoryTheory.Functor.hext (fun i => W.rootPoint_rescale hχ' ⟨c.obj i, hc i⟩ (h i) (h' i))
    fun i j f =>
      W.rootMap_rescale hχ' (((IsOneColoured hχ).lift c hc).map f) (h i) (h j) (h' i) (h' j)

variable {T : SSet.{u + 1}} {a : T ⟶ bunIdentityPoints χ hχ} {b : T ⟶ bunIdentityPoints χ' hχ'}
  (hz : ActsByOneColour hχ (a ≫ pullback.snd _ _))
  (e : b ≫ pullback.snd _ _ = W.rescalePoints hχ' hz)

include e in
theorem bunIdentityRoots_rescale :
    b ≫ bunIdentityRoots χ' hχ' = a ≫ bunIdentityRoots χ hχ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have key : ∀ (c' : ComposableArrows (HeckeChain χ' hχ') d.unop.len)
      (c : ComposableArrows (HeckeChain χ hχ) d.unop.len) (hc : ∀ i, IsOneColoured hχ (c.obj i))
      (_ : c' = (IsOneColoured hχ).lift c hc ⋙ W.rescaleFunctor hχ hχ')
      (h : ∀ i, HeckeChain.IsBunLevel χ hχ (c.obj i))
      (h' : ∀ i, HeckeChain.IsBunLevel χ' hχ' (c'.obj i)),
      (HeckeChain.IsBunLevel χ' hχ').lift c' h' ⋙ HeckeChain.bunRoots χ' hχ' =
        (HeckeChain.IsBunLevel χ hχ).lift c h ⋙ HeckeChain.bunRoots χ hχ := by
    rintro _ c hc rfl h h'
    exact W.bunRoots_rescale hχ' c hc h h'
  have e₁ : b ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ' hχ' =
      liftNerve _ _ hz.isOneColoured ≫ nerveMap (W.rescaleFunctor hχ hχ') :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (W.rescalePoints_toChains hχ' hz))
  exact key _ _ (hz.isOneColoured d x) (ConcreteCategory.congr_hom (NatTrans.congr_app e₁ d) x)
    (bunIdentityPoints.isBunLevel χ hχ (a.app d x))
    (bunIdentityPoints.isBunLevel χ' hχ' (b.app d x))

include e in
/-- The points of the gerbe of square roots stay. -/
theorem bunIdentityPoint_rescale :
    b ≫ bunIdentityPoint χ' hχ' = a ≫ bunIdentityPoint χ hχ := by
  have e₁ : b ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toAlgebras χ' hχ' =
      a ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toAlgebras χ hχ := by
    have h := congrArg (· ≫ CartesianMonoidalCategory.snd _ _) (W.rescalePoints_hom hχ' hz)
    rw [← e] at h
    simpa only [Category.assoc] using h
  have e₂ : b ≫ pullback.snd _ _ ≫ pullback.snd _ _ = a ≫ pullback.snd _ _ ≫ pullback.snd _ _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans
      ((W.rescalePoints_snd hχ' hz).trans (Category.assoc _ _ _)))
  have e₀ := W.bunIdentityRoots_rescale hχ' hz e
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app e₀ d) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app e₁ d) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app e₂ d) x

end SatakeTheory.CoarseFunctor.RatioRoots
