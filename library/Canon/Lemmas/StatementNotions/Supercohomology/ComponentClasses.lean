import Canon.Lemmas.StatementNotions.Supercohomology.ReachedComponents
import Canon.Lemmas.StatementNotions.Supercohomology.SuperspaceComponents

/-!
# Classes of maps to a component of a superspace

The homotopy classes of maps of superspaces to a component `c` of `Z` are those of the maps to `Z`
with all values in `c`.  Superspaces joined by weak equivalences have the same components.

## Main results

* `Superspace.AreEquivalent.exists_component`: the components of equivalent superspaces.
* `Superspace.mem_range_post_componentι_iff`: the classes of maps to a component.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat SSet.modelCategoryQuillen
  FurtherProofs.FiniteSets CobordismSingularities.Pullback

universe u

namespace HigherFusion.Superspace

variable {W Y Z : Superspace.{u}}

theorem mem_range_componentι_iff {c : SSet.π₀ Z.X} {z : Z.X _⦋0⦌} :
    z ∈ Set.range ((Z.componentι c).hom.app (op ⦋0⦌)) ↔ SSet.π₀.mk z = c := by
  refine ⟨fun ⟨y, hy⟩ => hy ▸ mk_component y, fun h => ⟨⟨z, fun f => ?_⟩, rfl⟩⟩
  rw [(Quiver.Hom.unop_inj (Subsingleton.elim _ _) : f = 𝟙 _), Functor.map_id_apply, h]

/-- A weak equivalence restricts to components. -/
theorem isEquivariantWeakEquivalence_component {g : Y ⟶ Z} (hg : IsEquivariantWeakEquivalence g)
    (c : SSet.π₀ Y.X) : IsEquivariantWeakEquivalence
      (liftComponent (Y.componentι c ≫ g) (SSet.mapπ₀ g.hom c)
        fun y => congrArg (SSet.mapπ₀ g.hom) (mk_component y)) := by
  have hc := isComponentwiseMono_componentι (SSet.mapπ₀ g.hom c)
  have := fibration_of_isComponentwiseMono hc
  refine ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _ hg).1
    (isHomotopyPullback_of_fibration (isPullback_of_isComponentwiseMono hc
      (isComponentwiseMono_componentι c) rfl fun y hy => mem_range_componentι_iff.2 ?_))).2
  exact hg.bijective_mapπ₀.1 (mem_range_componentι_iff.1 hy)

/-- **Equivalent superspaces have equivalent components.** -/
theorem AreEquivalent.exists_component (h : Y.AreEquivalent Z) :
    (∀ c : SSet.π₀ Y.X, ∃ d : SSet.π₀ Z.X, (Y.component c).AreEquivalent (Z.component d)) ∧
      ∀ d : SSet.π₀ Z.X, ∃ c : SSet.π₀ Y.X, (Y.component c).AreEquivalent (Z.component d) := by
  induction h with
  | rel Y Z h =>
    obtain ⟨g, hg⟩ := h
    refine ⟨fun c => ⟨_, .rel _ _ ⟨_, isEquivariantWeakEquivalence_component hg c⟩⟩, fun d => ?_⟩
    obtain ⟨c, rfl⟩ := hg.bijective_mapπ₀.2 d
    exact ⟨c, .rel _ _ ⟨_, isEquivariantWeakEquivalence_component hg c⟩⟩
  | refl Y => exact ⟨fun c => ⟨c, .refl _⟩, fun c => ⟨c, .refl _⟩⟩
  | symm Y Z _ h =>
    exact ⟨fun c => (h.2 c).imp fun _ => .symm _ _, fun c => (h.1 c).imp fun _ => .symm _ _⟩
  | trans X Y Z _ _ h h' =>
    refine ⟨fun c => ?_, fun d => ?_⟩
    · obtain ⟨d, hd⟩ := h.1 c
      exact (h'.1 d).imp fun _ => hd.trans _ _ _
    · obtain ⟨c, hc⟩ := h'.2 d
      exact (h.2 c).imp fun _ h => h.trans _ _ _ hc

/-- A component of a Kan complex is one. -/
instance [SSet.KanComplex Z.X] (c : SSet.π₀ Z.X) : SSet.KanComplex (Z.component c).X := by
  have := fibration_of_isComponentwiseMono (isComponentwiseMono_componentι c)
  exact HomotopicalAlgebra.isFibrant_of_fibration (Z.componentι c).hom

section Post

variable [SSet.KanComplex W.X] [SSet.KanComplex Z.X] {i : W ⟶ Z}

/-- A map whose values lie in some components is one to these components. -/
theorem mem_range_mapSpacePost_iff (hi : IsComponentwiseMono i.hom) {n : SimplexCategoryᵒᵖ}
    {f : (mapSpace Y Z).obj n} : f ∈ Set.range ((mapSpacePost Y i).app n) ↔
      ∀ c (b : n ⟶ c) p, f.1.app c b p ∈ Set.range (i.hom.app c) := by
  refine ⟨fun ⟨g, hg⟩ c b p => hg ▸ ⟨g.1.app c b p, rfl⟩, fun hf => ?_⟩
  choose g hg using hf
  refine ⟨⟨{ app := fun c b => ↾(g c b), naturality := fun {c d} θ b => ?_ },
    fun c b z p => ?_⟩, ?_⟩
  · ext p
    refine hi.1 d ((hg _ _ _).trans ?_)
    refine (congrArg (fun m => m p) (f.1.naturality θ b)).trans ?_
    refine (congrArg (Z.X.map θ) (hg c b p).symm).trans ?_
    exact (NatTrans.naturality_apply i.hom θ _).symm
  · refine hi.1 c ((hg _ _ _).trans ((f.2 c b z p).trans ?_))
    refine (congrArg (smulApp BZTwo.X Z.X z) (hg c b p).symm).trans ?_
    exact ((isModHom_iff_smulApp _ _ _ _).1 i.isModHom c z _).symm
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    exact hg c b p

variable (Y) in
theorem isComponentwiseMono_mapSpacePost (hi : IsComponentwiseMono i.hom) :
    IsComponentwiseMono (mapSpacePost Y i) := by
  refine ⟨fun n f g h => Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_)),
    fun n f v ⟨g, hg⟩ => (mem_range_mapSpacePost_iff hi).2 fun c b p => ?_⟩
  · ext p
    exact hi.1 c (congrArg (fun f => f.1.app c b p) h)
  · let P := homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ Y.X
    let v' : ⦋0⦌ ⟶ c.unop := SimplexCategory.const ⦋0⦌ c.unop 0
    let q : P _⦋0⦌ := P.map v'.op p
    let r : P.obj (op n) := P.map (n.const ⦋0⦌ 0).op q
    have hr (θ : op n ⟶ op ⦋0⦌) : Z.X.map θ (f.1.app _ (𝟙 _) r) = f.1.app _ θ q := by
      refine (ihom_app_map_id f.1 θ r).symm.trans (congrArg (f.1.app _ θ) ?_)
      refine (Functor.map_comp_apply P _ θ q).symm.trans (Eq.trans ?_ (Functor.map_id_apply P _ q))
      exact congrArg (fun φ => P.map φ q) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    obtain ⟨w, hw⟩ := hi.2 n (f.1.app _ (𝟙 _) r) v ⟨g.1.app _ (𝟙 _) q,
      (congrArg (fun f => f.1.app _ (𝟙 _) q) hg).trans (Eq.trans
        (congrArg (fun θ => f.1.app _ θ q) (Category.comp_id v.op)) (hr v.op).symm)⟩
    refine hi.2 c.unop _ v' ⟨W.X.map (b ≫ v'.op) w, ?_⟩
    refine (NatTrans.naturality_apply i.hom _ w).trans ((congrArg _ hw).trans ((hr _).trans ?_))
    exact ihom_app_map f.1 b v'.op p

end Post

variable [SSet.KanComplex Z.X]

/-- Homotopic maps to a component are homotopic as maps to it. -/
theorem injective_post_componentι (c : SSet.π₀ Z.X) :
    Function.Injective (SSet.mapπ₀ (mapSpacePost Y (Z.componentι c))) := by
  intro a b h
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨r, hr, -⟩ := (isComponentwiseMono_mapSpacePost Y
    (isComponentwiseMono_componentι c)).exists_retraction f
  refine Function.LeftInverse.injective (g := SSet.mapπ₀ r) (fun a => ?_) h
  rw [← SSet.mapπ₀_comp_apply, hr, SSet.mapπ₀_id_apply]

/-- **The classes of maps to a component** are those whose values lie in it. -/
theorem mem_range_post_componentι_iff {c : SSet.π₀ Z.X} {a : SSet.π₀ (mapSpace Y Z)} :
    a ∈ Set.range (SSet.mapπ₀ (mapSpacePost Y (Z.componentι c))) ↔ ∀ p, values a p = c := by
  constructor
  · rintro ⟨a, rfl⟩ p
    obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective a
    exact mk_component _
  · intro h
    obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨g, hg⟩ := (mem_range_mapSpacePost_iff (isComponentwiseMono_componentι c)).2
      fun d b p => by
        let v := SimplexCategory.const ⦋0⦌ d.unop 0
        refine (isComponentwiseMono_componentι c).2 d.unop _ v (mem_range_componentι_iff.2 ?_)
        have e := ihom_app_map f.1 b v.op p
        rw [(Quiver.Hom.unop_inj (Subsingleton.elim _ _) : b ≫ v.op = 𝟙 _)] at e
        exact (congrArg SSet.π₀.mk e).symm.trans (h _)
    exact ⟨SSet.π₀.mk g, congrArg SSet.π₀.mk hg⟩

end HigherFusion.Superspace
