import Canon.Bridge.Proofs.InfinityCat.CatLimits.LimitFormula
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.Lemmas.InfinityCat.CatElements.EdgeTransport
import Canon.Lemmas.InfinityCat.PrLLimits.DiagramLift
import Canon.Lemmas.InfinityCat.TransportNaturality
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.InfinityCat.PrLimits.LimitsL
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.CatElements.Classifier

/-!
# CoCartesian sections of presentable infinity-categories over a small infinity-category

A coCartesian fibration over a small infinity-category with presentable fibres and cocontinuous
transports is classified by a diagram in `PrL`.  Its limit there is computed in all
infinity-categories, where it is the coCartesian sections, so these are presentable.

See more: Lurie, *Higher topos theory*, Proposition 5.5.3.13 and Corollary 3.3.3.2.

## Main results

* `InfinityCat.isPresentable_coCartesianSections_of_small`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

/-- Whether the functor of an edge preserves small colimits depends on the edge alone. -/
theorem preservesSmallColimits_functor_of_edge_eq {x y x' y' : CatInfty.{w + 1} _⦋0⦌}
    (a : Edge x y) (b : Edge x' y') (h : a.edge = b.edge)
    (ha : SSet.PreservesSmallColimits.{w} (CatInfty.functor a).hom) :
    SSet.PreservesSmallColimits.{w} (CatInfty.functor b).hom := by
  obtain ⟨s, rfl, rfl⟩ := a
  obtain ⟨s', rfl, rfl⟩ := b
  obtain rfl : s = s' := h
  exact ha

variable {K X : SSet.{w + 1}} [Quasicategory K] {q : X ⟶ K}

/-- **CoCartesian sections over a small infinity-category of presentable infinity-categories with
cocontinuous transports are presentable.** -/
theorem isPresentable_coCartesianSections_of_small (hK : ∀ d, Small.{w} (K.obj d))
    (hq : IsCoCartesianFibration q)
    (hfib : ∀ s, ∃ _ : Quasicategory (fibre q s : SSet.{w + 1}),
      InfinityCat.IsPresentable.{w} (fibre q s : SSet.{w + 1}))
    (hF : ∀ (s t : K _⦋0⦌) (f : Edge s t) (T : (fibre q s : SSet.{w + 1}) ⟶ fibre q t),
      IsAssociatedFunctor q f T → SSet.PreservesSmallColimits.{w} T) :
    ∃ _ : Quasicategory (coCartesianSections q (fst K (Δ[0] : SSet.{w + 1})) : SSet.{w + 1}),
      InfinityCat.IsPresentable.{w} (coCartesianSections q
        (fst K (Δ[0] : SSet.{w + 1})) : SSet.{w + 1}) := by
  obtain ⟨p, e, he⟩ := exists_isClassifyingEquivalence hq
  have hp := isCoCartesianFibration_catElementsProj p
  obtain ⟨heq, hec, -⟩ := CatTransfer.exists_inverse_preserving hp hq he.2
  have := hq.1
  have := hp.1
  let ε : ∀ k, (vertexValue p k).carrier ⟶ (fibre q k : SSet.{w + 1}) := fun k =>
    elements.fibreInclusion CatObj.forget p k ≫ InfinityCat.fibreMap e heq k
  have hε : ∀ k, IsEquivalence (ε k) := fun k =>
    (isEquivalence_fibreInclusion p k).comp (he.2.isEquivalence_fibreMap k)
  have hval : ∀ k, InfinityCat.IsPresentable.{w} (vertexValue p k).carrier := fun k => by
    obtain ⟨_, hk⟩ := hfib k
    exact (hε k).isPresentable_iff.2 hk
  have : ∀ v : CatInfty.{w + 1} _⦋0⦌, Quasicategory (CatInfty.obj v).obj := fun v =>
    (CatInfty.obj v).property
  -- the functor of an edge is a transport
  have hedge : ∀ {s t : K _⦋0⦌} (a : Edge s t), SSet.PreservesSmallColimits.{w}
      (CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{w + 2, w + 1}.obj K) (ULift.up a.edge)
        (congrArg ULift.up a.src_eq) (congrArg ULift.up a.tgt_eq)).map p)).hom := by
    intro s t a
    obtain ⟨_, hs⟩ := hfib s
    obtain ⟨_, ht⟩ := hfib t
    obtain ⟨T, hT⟩ := hp.exists_isAssociatedFunctor a
    obtain ⟨G, hG⟩ := hq.exists_isAssociatedFunctor a
    have h₁ := (areNaturallyEquivalent_fibreInclusion_comp_associated p a T hT).comp_right
      (InfinityCat.fibreMap e heq t)
    have h₂ := (hT.areNaturallyEquivalent_comp_fibreMap hq e heq hec hG).comp_left
      (elements.fibreInclusion CatObj.forget p s)
    have hG' : SSet.PreservesSmallColimits.{w} (ε s ≫ G) :=
      PresentableObj.preservesSmallColimits_comp (hε s).preservesSmallColimits (hF s t a G hG)
    refine preservesSmallColimits_of_comp_isEquivalence (hε t) ?_
    refine preservesSmallColimits_of_areNaturallyEquivalent
      (fun L hL => hasColimitsOfShape_of_isCocomplete ht.1 hL) hG' ?_
    exact h₂.symm.trans h₁
  -- the diagram in `PrL` and its limit
  obtain ⟨p', hp'⟩ := exists_lift_prL_inclusion p
    (fun v => ⟨(CatInfty.obj (p.app _ v)).property, hval v.down⟩) fun s => by
      exact preservesSmallColimits_functor_of_edge_eq _ (Edge.mk' (p.app (op ⦋1⦌) s)) (by rfl)
        (hedge (Edge.mk' s.down))
  have hL : ∀ n, Small.{w} ((SSet.uliftFunctor.{w + 2, w + 1}.obj K).obj n) := fun n =>
    have := hK n
    small_of_injective (f := fun x : ULift.{w + 2} (K.obj n) => x.down) ULift.down_injective
  obtain ⟨c⟩ := nonempty_diagramLimit_prL (SSet.uliftFunctor.{w + 2, w + 1}.obj K) hL p'
  obtain ⟨c', hapex, -, hc'⟩ := preservesSmallLimits_prL_inclusion _ hL p' c.1 c.2
  subst hp'
  let d : DiagramLimit (p' ≫ PrL.inclusion) := ⟨c', hc'⟩
  obtain ⟨θ, hθ, -⟩ := CatLimits.exists_isEquivalence_sections _ he d
  have key : ∀ (v : CatInfty.{w + 1} _⦋0⦌) (x : InfinityCat.PrL.{w, w + 1} _⦋0⦌),
      v = PrL.inclusion.app (op ⦋0⦌) x →
      ∃ _ : Quasicategory (CatInfty.obj v).obj,
        InfinityCat.IsPresentable.{w} (CatInfty.obj v).obj := by
    rintro v x rfl
    exact ⟨_, (EnrichedFunctor.obj x ⟨⟨0⟩⟩ : PresentableObj.{w, w + 1}).isPresentable⟩
  obtain ⟨_, hd⟩ := key _ _ hapex
  have := hθ.2.1
  exact ⟨this, hθ.isPresentable_iff.1 hd⟩

end SatakeTheory.RankOne.InfinityCat
