/-
Maps of systems of families.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.GluingComponents
import Canon.Lemmas.StatementNotions.OpenModuli.OrientedFunctor

/-!
# Maps of systems of families

A map of families that respects gluing and unions gives a map of the categories of classes.

## Main definitions

* `StatementNotions.OpenModuli.GluingSystem.FamilyMap`: maps of systems of families.
* `StatementNotions.OpenModuli.GluingSystem.FamilyMap.functor`: the maps of the categories.
* `StatementNotions.OpenModuli.GluingSystem.toComponents`: the map from a system to its components.
-/

open CategoryTheory Simplicial ChainFactorization
open scoped Prod

universe u v w

noncomputable section

namespace StatementNotions.OpenModuli.GluingSystem

variable {L : Type u} {S : GluingSystem.{u, v} SimplexCategory L}
  {S' : GluingSystem.{u, w} SimplexCategory L}

/-- A map of families that respects isomorphisms and, up to isomorphism, all operations. -/
structure FamilyMap (S : GluingSystem.{u, v} SimplexCategory L)
    (S' : GluingSystem.{u, w} SimplexCategory L) where
  /-- The image of a family. -/
  map : ∀ {α β c}, S.Family α β c → S'.Family α β c
  map_iso : ∀ {α β c} {x y : S.Family α β c}, S.iso _ _ _ x y → S'.iso _ _ _ (map x) (map y)
  map_pull : ∀ {α β} {c c' : SimplexCategory} (θ : c ⟶ c') (x : S.Family α β c'),
    S'.iso _ _ _ (S'.pull θ (map x)) (map (S.pull θ x))
  map_reverse : ∀ {α β c} (x : S.Family α β c),
    S'.iso _ _ _ (S'.reverse (map x)) (map (S.reverse x))
  degree_map : ∀ {α β c} (x : S.Family α β c), S'.degree (map x) = S.degree x
  map_isStrip : ∀ {α β : OpenBoundary L} {c} {e : BoundaryIso α.1 β.1} {x : S.Family α β c},
    S.IsStrip e x → S'.IsStrip e (map x)
  map_isComposite : ∀ {α β γ c} {x : S.Family α β c} {y : S.Family β γ c} {z},
    S.IsComposite x y z → S'.IsComposite (map x) (map y) (map z)
  map_isUnion : ∀ {α α' β β' c} {x : S.Family α α' c} {y : S.Family β β' c} {z},
    S.IsUnion x y z → S'.IsUnion (map x) (map y) (map z)

namespace FamilyMap

variable (F : S.FamilyMap S') {α β : OpenBoundary L} {n : ℕ}

/-- The image of a class. -/
def classMap (a : (S.hom α β).simplices _⦋n⦌) : (S'.hom α β).simplices _⦋n⦌ :=
  equivShrink _ (Quotient.map F.map (fun _ _ => F.map_iso)
    ((equivShrink (Quotient (S.iso α β ⦋n⦌))).symm a))

theorem classMap_cls (x : S.Family α β ⦋n⦌) : F.classMap (S.cls x) = S'.cls (F.map x) :=
  congrArg (fun q => equivShrink _ (Quotient.map F.map (fun _ _ => F.map_iso) q))
    ((equivShrink _).symm_apply_apply _)

/-- The maps of classes. -/
def homMap (α β : OpenBoundary L) : (S.hom α β).Hom (S'.hom α β) where
  toFun _ := F.classMap
  map_toFun θ a := by
    obtain ⟨x, rfl⟩ := S.cls_surjective a
    rw [F.classMap_cls, S.map_cls, S'.map_cls, F.classMap_cls]
    exact S'.cls_eq_cls.2 (F.map_pull θ x)
  reverse_toFun n a := by
    obtain ⟨x, rfl⟩ := S.cls_surjective a
    rw [F.classMap_cls, S.reverse_cls, S'.reverse_cls, F.classMap_cls]
    exact S'.cls_eq_cls.2 (F.map_reverse x)
  degree_toFun n a := by
    obtain ⟨x, rfl⟩ := S.cls_surjective a
    rw [F.classMap_cls, S.degree_cls, S'.degree_cls, F.degree_map]

/-- The map of the categories. -/
def functor : S.category.Hom S'.category where
  map := F.homMap
  map_strip n e := by
    obtain ⟨x, hx⟩ := S.exists_isStrip ⦋n⦌ e
    exact ((congrArg F.classMap (S.strip_eq hx)).trans (F.classMap_cls x)).trans
      (S'.strip_eq (F.map_isStrip hx)).symm
  map_comp n b a := by
    obtain ⟨x, rfl⟩ := S.cls_surjective a
    obtain ⟨y, rfl⟩ := S.cls_surjective b
    obtain ⟨z, hz⟩ := S.exists_isComposite x y
    exact ((congrArg F.classMap (S.comp_cls hz)).trans (F.classMap_cls z)).trans
      ((S'.comp_cls (F.map_isComposite hz)).symm.trans
        (congrArg₂ _ (F.classMap_cls y).symm (F.classMap_cls x).symm))
  map_union n a b := by
    obtain ⟨x, rfl⟩ := S.cls_surjective a
    obtain ⟨y, rfl⟩ := S.cls_surjective b
    obtain ⟨z, hz⟩ := S.exists_isUnion x y
    exact ((congrArg F.classMap (S.union_cls hz)).trans (F.classMap_cls z)).trans
      ((S'.union_cls (F.map_isUnion hz)).symm.trans
        (congrArg₂ _ (F.classMap_cls x).symm (F.classMap_cls y).symm))

end FamilyMap

variable {D : Type*} [Category* D] (S : GluingSystem.{u, v} (SimplexCategory × D) L)
  (G : SimplexCategory ⥤ D)

/-- Every family is sent to its restriction to the first vertex. -/
def toComponents :
    (S.restrict ((𝟭 _).prod' G)).FamilyMap (S.components.restrict G) where
  map {_ _ c} x := S.pull (SimplexCategory.const ⦋0⦌ c 0 ×ₘ 𝟙 (G.obj c)) x
  map_iso h := joined_of_iso (S.pull_iso _ h)
  map_pull {α β c c'} θ x := by
    let e : ⦋1⦌ ⟶ c' := SimplexCategory.mkOfLe 0 (θ.toOrderHom 0) (Fin.zero_le _)
    have h1 := S.pull_comp (𝟙 ⦋0⦌ ×ₘ G.map θ) (SimplexCategory.const ⦋0⦌ c' 0 ×ₘ 𝟙 _) x
    have h2 := S.pull_comp (SimplexCategory.const ⦋0⦌ c 0 ×ₘ 𝟙 _) (θ ×ₘ G.map θ) x
    have h3 := S.pull_comp (SimplexCategory.δ 1 ×ₘ 𝟙 _) (e ×ₘ G.map θ) x
    have h4 := S.pull_comp (SimplexCategory.δ 0 ×ₘ 𝟙 _) (e ×ₘ G.map θ) x
    have e1 : (𝟙 ⦋0⦌ ×ₘ G.map θ) ≫ (SimplexCategory.const ⦋0⦌ c' 0 ×ₘ 𝟙 _) =
        (SimplexCategory.δ 1 ×ₘ 𝟙 _) ≫ (e ×ₘ G.map θ) :=
      Prod.hom_ext (SimplexCategory.Hom.ext_zero_left _ _ rfl)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    have e2 : (SimplexCategory.const ⦋0⦌ c 0 ×ₘ 𝟙 _) ≫ (θ ×ₘ G.map θ) =
        (SimplexCategory.δ 0 ×ₘ 𝟙 _) ≫ (e ×ₘ G.map θ) :=
      Prod.hom_ext (SimplexCategory.Hom.ext_zero_left _ _ rfl) rfl
    rw [e1] at h1
    rw [e2] at h2
    exact .rel _ _ ⟨S.pull (e ×ₘ G.map θ) x,
      (S.iso _ _ _).trans ((S.iso _ _ _).symm h1) h3,
      (S.iso _ _ _).trans ((S.iso _ _ _).symm h2) h4⟩
  map_reverse x := joined_of_iso ((S.iso _ _ _).symm (S.pull_reverse _ x))
  degree_map x := S.degree_pull _ x
  map_isStrip := S.isStrip_pull _
  map_isComposite := S.isComposite_pull _
  map_isUnion := S.isUnion_pull _

end StatementNotions.OpenModuli.GluingSystem
