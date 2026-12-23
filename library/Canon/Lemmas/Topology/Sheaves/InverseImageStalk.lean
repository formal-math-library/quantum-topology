/-
Maps out of the inverse image of a sheaf, by the stalks.
-/
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Maps out of an inverse image

For a map of spaces `g : X ⟶ Y`, a map of sheaves `F ⟶ g_* G` and its mate `g⁻¹ F ⟶ G` give the same
maps of stalks `F_{g x} ⟶ G_x`. So the mate is an isomorphism when these are.

## Main results

* `TopCat.Sheaf.isIso_stalk_unit`: the stalks of an inverse image.
* `TopCat.Sheaf.isIso_mate`: a mate is an isomorphism when the maps of stalks are.
-/

universe u v

open CategoryTheory Limits TopologicalSpace Opposite

namespace TopCat.Sheaf

variable {A : Type v} [Category.{u} A] [HasColimits A] {X Y : TopCat.{u}} (g : X ⟶ Y)

private theorem stalk_comp {P : Presheaf A Y} {Q Q' : Presheaf A X}
    (α : P ⟶ (Presheaf.pushforward A g).obj Q) (β : Q ⟶ Q') (x : X) :
    (Presheaf.stalkFunctor A (g x)).map (α ≫ (Presheaf.pushforward A g).map β) ≫
        Presheaf.stalkPushforward A g Q' x =
      ((Presheaf.stalkFunctor A (g x)).map α ≫ Presheaf.stalkPushforward A g Q x) ≫
        (Presheaf.stalkFunctor A x).map β := by
  refine Presheaf.stalk_hom_ext _ fun U hU ↦ ?_
  have h (Q : Presheaf A X) (α : P ⟶ (Presheaf.pushforward A g).obj Q) :
      P.germ U (g x) hU ≫ (Presheaf.stalkFunctor A (g x)).map α ≫
          Presheaf.stalkPushforward A g Q x =
        α.app (op U) ≫ Q.germ ((Opens.map g).obj U) x hU :=
    (Presheaf.stalkFunctor_map_germ_assoc U (g x) hU α _).trans
      (congrArg (α.app (op U) ≫ ·) (Presheaf.stalkPushforward_germ A g Q U x hU))
  refine (h _ _).trans (Eq.trans ?_ ((congrArg (· ≫ _) (h _ α)).symm.trans (Category.assoc _ _ _)))
  exact (Category.assoc _ _ _).trans ((congrArg (α.app (op U) ≫ ·)
    (Presheaf.stalkFunctor_map_germ ((Opens.map g).obj U) x hU β).symm).trans
      (Category.assoc _ _ _).symm)

variable {FA : A → A → Type*} {CA : A → Type u}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- The stalk of an inverse image at `x` is the stalk at `g x`, by pulling germs back. -/
theorem isIso_stalk_unit (F : Sheaf A Y) (x : X) :
    IsIso ((Presheaf.stalkFunctor A (g x)).map
        ((pullbackPushforwardAdjunction A g).unit.app F).hom ≫
      Presheaf.stalkPushforward A g ((pullback A g).obj F).obj x) := by
  let adj := pullbackPushforwardAdjunction A g
  let padj := Presheaf.pullbackPushforwardAdjunction A g
  let sadj := sheafificationAdjunction (Opens.grothendieckTopology X) A
  let P := (Presheaf.pullback A g).obj F.obj
  let G := (pullback A g).obj F
  let η : P ⟶ G.obj := (padj.homEquiv F.obj _).symm (adj.unit.app F).hom
  have hη : padj.unit.app F.obj ≫ (Presheaf.pushforward A g).map η = (adj.unit.app F).hom :=
    (padj.homEquiv_unit _ _ _).symm.trans ((padj.homEquiv F.obj _).apply_symm_apply _)
  have hbij (H : Sheaf A X) : Function.Bijective fun φ : G ⟶ H ↦ η ≫ φ.hom := by
    let e : (G ⟶ H) ≃ (P ⟶ H.obj) := ((adj.homEquiv F H).trans
      (fullyFaithfulSheafToPresheaf _ _).homEquiv).trans (padj.homEquiv F.obj H.obj).symm
    refine Eq.mp (congrArg Function.Bijective (funext fun φ ↦ ?_)) e.bijective
    refine (padj.homEquiv F.obj H.obj).injective
      (((padj.homEquiv F.obj H.obj).apply_symm_apply _).trans ?_)
    exact (congrArg (·.hom) (adj.homEquiv_unit F H φ)).trans
      ((padj.homEquiv_naturality_right η φ.hom).trans
        (congrArg (· ≫ _) ((padj.homEquiv _ _).apply_symm_apply _))).symm
  let S : Sheaf A X := (presheafToSheaf _ _).obj P
  let s : S ⟶ G := (sadj.homEquiv P G).symm η
  have hs : toSheafify _ P ≫ s.hom = η :=
    (sadj.homEquiv_unit _ _ _).symm.trans ((sadj.homEquiv P _).apply_symm_apply η)
  obtain ⟨t, ht⟩ := (hbij S).2 (toSheafify _ P)
  have hts : t ≫ s = 𝟙 G := (hbij G).1
    ((Category.assoc η t.hom s.hom).symm.trans ((congrArg (· ≫ s.hom) ht).trans
      (hs.trans (Category.comp_id η).symm)))
  have hst : s ≫ t = 𝟙 S := (sadj.homEquiv P S).injective
    (((sadj.homEquiv_unit _ _ _).trans (Category.assoc _ s.hom t.hom).symm).trans
      (((congrArg (· ≫ t.hom) hs).trans ht).trans
        ((sadj.homEquiv_unit _ _ _).trans (Category.comp_id _)).symm))
  have hsIso : IsIso s := ⟨t, hst, hts⟩
  have h₁ : IsIso ((Presheaf.stalkFunctor A x).map η) := by
    rw [← hs, Functor.map_comp]
    have := Presheaf.stalkFunctor_map_unit_toSheafify_isIso x A P
    exact IsIso.comp_isIso' this
      (Functor.map_isIso (forget A X ⋙ Presheaf.stalkFunctor A x) s)
  have e := (congrArg (fun α ↦ (Presheaf.stalkFunctor A (g x)).map α ≫
    Presheaf.stalkPushforward A g G.obj x) hη.symm).trans (stalk_comp g (padj.unit.app F.obj) η x)
  exact e ▸ IsIso.comp_isIso' (Presheaf.stalkPullbackIso A g F.obj x).isIso_hom h₁

/-- The mate `g⁻¹ F ⟶ G` of a map `F ⟶ g_* G` is an isomorphism when all the maps of stalks
`F_{g x} ⟶ G_x` are. -/
theorem isIso_mate {F : Sheaf A Y} {G : Sheaf A X} (φ : F ⟶ (pushforward A g).obj G)
    (h : ∀ x : X, IsIso ((Presheaf.stalkFunctor A (g x)).map φ.hom ≫
      Presheaf.stalkPushforward A g G.obj x)) :
    IsIso (((pullbackPushforwardAdjunction A g).homEquiv F G).symm φ) := by
  let adj := pullbackPushforwardAdjunction A g
  let ψ := (adj.homEquiv F G).symm φ
  have hψ : (adj.unit.app F).hom ≫ (Presheaf.pushforward A g).map ψ.hom = φ.hom :=
    congrArg (·.hom) ((adj.homEquiv_unit F G ψ).symm.trans ((adj.homEquiv F G).apply_symm_apply φ))
  have (x : X) : IsIso ((Presheaf.stalkFunctor A x).map ψ.hom) := by
    have e := (congrArg (fun α ↦ (Presheaf.stalkFunctor A (g x)).map α ≫
      Presheaf.stalkPushforward A g G.obj x) hψ.symm).trans
        (stalk_comp g (adj.unit.app F).hom ψ.hom x)
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (isIso_stalk_unit g F x) (e ▸ h x)
  exact Presheaf.isIso_of_stalkFunctor_map_iso ψ

end TopCat.Sheaf
