import Canon.Lemmas.SSet.HomSpaceEdgeHomotopy
import Canon.Models.NerveFiberSquare

/-!
# Pullback squares in the nerve of a category

A commutative square of a category is a pullback square (`CategoryTheory.IsPullback`) exactly
when the square of its nerve is an `SSet.IsPullbackSquare`: a terminal vertex of the cone space
has exactly one morphism of cones into it from every cone.
-/

universe u

noncomputable section

namespace NerveFiberLegs

open CategoryTheory Limits Simplicial SSet MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Opposite SimplicialCategory NervePushout

variable {C : Type u} [SmallCategory C] {x y'' y : C} {f : x ⟶ y} {g : y'' ⟶ y}

/-- A cone of `C` whose cone in the nerve is a limit cone is a limit. -/
theorem nonempty_isLimit_of_isLimitCone (t : PullbackCone f g)
    (ht : IsLimitCone (coneVertex t)) : Nonempty (IsLimit t) := by
  have hE : ∀ s : PullbackCone f g, Nonempty ((coneSpace (hornCospan.{u} (edgeOf f)
      (edgeOf g))).Edge (coneVertex s) (coneVertex t)) := fun s =>
    nonempty_edge_of_homSpace _ _ _
      (nonempty_hom_of_trivialFibrations_toUnit (ht (coneVertex s))).some
  refine ⟨PullbackCone.isLimitAux' t fun s => ⟨nerve.homEquiv (coneApexEdge (hE s).some),
    coneApexEdge_comp _ cv₀ hornCospan_app_cv₀ t.fst s.fst rfl rfl,
    coneApexEdge_comp _ cv₁ hornCospan_app_cv₁ t.snd s.snd rfl rfl,
    fun {m} h₁ h₂ => ?_⟩⟩
  have hm : (Functor.const WalkingCospan).map m ≫ t.π = s.π := by
    ext j
    rcases j with _ | _ | _
    · show m ≫ t.π.app WalkingCospan.one = s.π.app WalkingCospan.one
      rw [PullbackCone.condition_one, PullbackCone.condition_one]
      exact (Category.assoc m t.fst f).symm.trans (congrArg (fun k => k ≫ f) h₁)
    · exact h₁
    · exact h₂
  have key := map_edge_eq_of_trivialFibrations_toUnit_homSpace (ht (coneVertex s))
    (pullback.snd _ _) (coneEdge s t m hm) (hE s).some
  have hmap : ∀ E : (coneSpace (hornCospan.{u} (edgeOf f) (edgeOf g))).Edge (coneVertex s)
      (coneVertex t), ComposableArrows.mk₁ (nerve.homEquiv (E.map (pullback.snd _ _))) =
        ComposableArrows.mk₁ (nerve.homEquiv (coneApexEdge E)) := fun E =>
    (edge_mk₁ (E.map (pullback.snd _ _))).symm.trans (edge_mk₁ (coneApexEdge E))
  have h0 : ComposableArrows.mk₁ m =
      ComposableArrows.mk₁ (nerve.homEquiv (coneApexEdge (coneEdge s t m hm))) := by
    refine Eq.trans ?_ (edge_mk₁ (coneApexEdge (coneEdge s t m hm)))
    show ComposableArrows.mk₁ m =
      (pullback.snd _ _ : coneSpace (hornCospan.{u} (edgeOf f) (edgeOf g)) ⟶ nerve C).app (op ⦋1⦌)
        (SSet.yonedaEquiv (coneEdgeLift s t m))
    rw [← SSet.yonedaEquiv_comp, coneEdgeLift, pullback.lift_snd, SSet.yonedaEquiv_comp,
      ceMap_app_one]
    refine Eq.trans ?_ (coneEdgeFunctor_apex s t m ((0 : Fin 3), WalkingCospan.left)
      ((1 : Fin 3), WalkingCospan.left) _ _ (by rfl) (by rfl) (by decide)
      (homOfLE (by decide), 𝟙 _) _)
    exact congrArg ComposableArrows.mk₁ (Category.comp_id m).symm
  apply mk₁_inj
  refine h0.trans ((hmap _).symm.trans (Eq.trans ?_ (hmap _)))
  rw [key]

/-- If the square of a commutative square of `C` is a pullback square of the nerve, then it is a
pullback square of `C`. -/
theorem nonempty_isLimit_of_isPullbackSquare (s : PullbackCone f g)
    (h : IsPullbackSquare (pbτ₁ s) (pbτ₂ s)) : Nonempty (IsLimit s) := by
  obtain ⟨c, h₂, -, h₁, -, hc⟩ := h
  obtain ⟨t, rfl⟩ : ∃ t : PullbackCone f g, coneVertex t = c :=
    ⟨_, coneVertex_coneOfVertex c⟩
  have e₂ := congrArg ((nerve C).δ 2) h₂
  rw [squareTriangle_coneVertex, δ_app, coneLegsMap_app_one, (pbτ₂ s).d₂] at e₂
  have e₁ := congrArg ((nerve C).δ 2) h₁
  rw [squareTriangle_coneVertex, δ_app, coneLegsMap_app_one, (pbτ₁ s).d₂] at e₁
  have hf : ComposableArrows.mk₁ t.fst = (ComposableArrows.mk₁ s.fst : ComposableArrows C 1) :=
    (congrArg ComposableArrows.mk₁ (coneFunctor_leg t _ _)).symm.trans e₂
  have hg : ComposableArrows.mk₁ t.snd = (ComposableArrows.mk₁ s.snd : ComposableArrows C 1) :=
    (congrArg ComposableArrows.mk₁ (coneFunctor_leg t _ _)).symm.trans e₁
  have hpt : t.pt = s.pt := congrArg (fun F : ComposableArrows C 1 => F.obj 0) hf
  obtain ⟨hl⟩ := nonempty_isLimit_of_isLimitCone t hc
  refine ⟨hl.ofIsoLimit (PullbackCone.ext (eqToIso hpt) ?_ ?_)⟩
  · exact (CategoryTheory.Functor.congr_hom hf (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
      (congrArg (eqToHom hpt ≫ ·) (Category.comp_id _))
  · exact (CategoryTheory.Functor.congr_hom hg (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
      (congrArg (eqToHom hpt ≫ ·) (Category.comp_id _))

/-- A commutative square of `C` is a pullback exactly when the square of its nerve is a pullback
square of the simplicial set. -/
theorem isPullbackSquare_nerve_iff {p : C} (a : p ⟶ x) (b : p ⟶ y'') (w : a ≫ f = b ≫ g) :
    IsPullbackSquare (pbτ₁ (PullbackCone.mk a b w)) (pbτ₂ (PullbackCone.mk a b w)) ↔
      IsPullback a b f g :=
  ⟨fun h => ⟨⟨w⟩, nonempty_isLimit_of_isPullbackSquare _ h⟩,
    fun h => isPullbackSquare_nerve _ h.isLimit⟩

end NerveFiberLegs
