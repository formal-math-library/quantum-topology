import Canon.Other.Proofs.Category.GammaCategory
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FactorizationExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Cylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FunctorHomotopy

/-!
# Tuples of open subsets and their unions

A family of tuples of disjoint open subsets whose maps forget nothing unites to a family of single
open subsets. If a section sends each passage from a tuple to its union to an equivalence, folding
its values at the tuples gives its values at the unions up to an invertible homotopy.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TopologicalSpace

universe u

namespace Canon.OpenTuple

variable {X : Type} [TopologicalSpace X]

/-- The finite pointed set of a tuple, functorially. -/
def toGamma (X : Type) [TopologicalSpace X] : OpenTuple X ⥤ SegalGamma where
  obj U := U.index
  map f := f.1

/-- The union of the members of a tuple. -/
def union (T : OpenTuple X) : Opens X := ⨆ i, T.member i

/-- The inclusion of an open subset into a larger one, as a map of tuples. -/
def oneHom {U W : Opens X} (h : W ≤ U) : one W ⟶ one U :=
  ⟨𝟙 _, fun _ _ _ ↦ h, fun i i' _ hne _ _ ↦ absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩

theorem oneHom_comp {U V W : Opens X} (h : W ≤ V) (h' : V ≤ U) :
    oneHom h ≫ oneHom h' = oneHom (h.trans h') :=
  Subtype.ext (Category.id_comp _)

/-- A family of tuples whose members are disjoint and whose maps forget none. -/
structure IsActiveFamily {D : Type} [SmallCategory D] (G : D ⥤ OpenTuple X) : Prop where
  disjoint : ∀ d, Pairwise fun i j ↦ Disjoint ((G.obj d).member i) ((G.obj d).member j)
  active : ∀ {a b : D} (g : a ⟶ b) i, (G.map g).1.toFun i ≠ none

variable {D : Type} [SmallCategory D] {G : D ⥤ OpenTuple X}

namespace IsActiveFamily

theorem comp {D' : Type} [SmallCategory D'] (hG : IsActiveFamily G) (P : D' ⥤ D) :
    IsActiveFamily (P ⋙ G) :=
  ⟨fun _ ↦ hG.disjoint _, fun g ↦ hG.active (P.map g)⟩

theorem comp_sumMap (hG : IsActiveFamily G) {a b : D} (g : a ⟶ b) :
    (G.map g).1 ≫ SegalGamma.sumMap (G.obj b).index.card =
      SegalGamma.sumMap (G.obj a).index.card := by
  refine SegalGamma.Hom.ext (funext fun i ↦ ?_)
  show ((G.map g).1.toFun i).bind (fun _ ↦ some 0) = some 0
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hG.active g i)
  rw [hj]
  rfl

theorem union_le (hG : IsActiveFamily G) {a b : D} (g : a ⟶ b) :
    (G.obj a).union ≤ (G.obj b).union :=
  iSup_le fun i ↦ by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hG.active g i)
    exact ((G.map g).2.1 i j hj).trans (le_iSup (G.obj b).member j)

/-- The family of unions. -/
def united (hG : IsActiveFamily G) : D ⥤ OpenTuple X where
  obj d := one (G.obj d).union
  map g := oneHom (hG.union_le g)
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext (Category.comp_id _).symm

/-- The maps of the tuples to their unions. -/
def toUnited (hG : IsActiveFamily G) : G ⟶ hG.united where
  app d := ⟨SegalGamma.sumMap (G.obj d).index.card, fun i _ _ ↦ le_iSup (G.obj d).member i,
    fun _ _ _ hne _ _ ↦ hG.disjoint d hne⟩
  naturality _ _ g := Subtype.ext ((hG.comp_sumMap g).trans (Category.comp_id _).symm)

/-- The maps of the indices to one point. -/
def fold (hG : IsActiveFamily G) :
    G ⋙ toGamma X ⟶ (Functor.const D).obj (SegalGamma.mk 1) where
  app d := SegalGamma.sumMap (G.obj d).index.card
  naturality _ _ g := (hG.comp_sumMap g).trans (Category.comp_id _).symm

theorem isActiveFamily_united (hG : IsActiveFamily G) : IsActiveFamily hG.united :=
  ⟨fun _ i j h ↦ absurd (Subsingleton.elim (α := Fin 1) i j) h, fun _ _ ↦ Option.some_ne_none _⟩

/-- The family with the tuples at `0` and their unions at `1`. -/
def cylinder (hG : IsActiveFamily G) : Fin 2 × D ⥤ OpenTuple X :=
  Functor.uncurry.obj (ComposableArrows.mk₁ hG.toUnited)

theorem isActiveFamily_cylinder (hG : IsActiveFamily G) : IsActiveFamily hG.cylinder := by
  refine ⟨fun ⟨i, d⟩ ↦ ?_, fun {a b} g ↦ ?_⟩
  · match i with
    | 0 => exact hG.disjoint d
    | 1 => exact hG.isActiveFamily_united.disjoint d
  · obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    obtain ⟨h, g⟩ := g
    intro l hl
    match i, j with
    | 0, 0 => exact hG.active g l hl
    | 0, 1 => exact Option.some_ne_none _ hl
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => exact Option.some_ne_none _ hl

variable {F : SegalGamma ⥤ SSet.{u}} (s : NerveSection (nerveMap (toGamma X)) F)

/-- The values of a section at the tuples of a family, folded to one point. -/
def foldValues (hG : IsActiveFamily G) :
    SSet.uliftFunctor.{u, 0}.obj (nerve D) ⟶ F.obj (SegalGamma.mk 1) :=
  (s.pullback (nerveMap G)).pushforwardNerve (G := G ⋙ toGamma X) hG.fold

theorem foldValues_congr (hG : IsActiveFamily G) {G' : D ⥤ OpenTuple X}
    (hG' : IsActiveFamily G') (e : G = G') : foldValues s hG = foldValues s hG' := by
  subst e
  rfl

theorem map_foldValues (hG : IsActiveFamily G) {D' : Type} [SmallCategory D'] (P : D' ⥤ D) :
    SSet.uliftFunctor.{u, 0}.map (nerveMap P) ≫ foldValues s hG = foldValues s (hG.comp P) :=
  rfl

theorem foldValues_nerveCylinder_zero (hG : IsActiveFamily G) :
    SSet.ι₀ ≫ nerveCylinder.{u} D ≫ foldValues s hG.isActiveFamily_cylinder =
      foldValues s hG := by
  have e : SSet.ι₀ ≫ nerveCylinder.{u} D =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (Prod.sectR (0 : Fin 2) D)) :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  rw [reassoc_of% e, map_foldValues]
  exact foldValues_congr s _ _
    (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (Category.id_comp _))

theorem foldValues_nerveCylinder_one (hG : IsActiveFamily G) :
    SSet.ι₁ ≫ nerveCylinder.{u} D ≫ foldValues s hG.isActiveFamily_cylinder =
      foldValues s hG.isActiveFamily_united := by
  have e : SSet.ι₁ ≫ nerveCylinder.{u} D =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (Prod.sectR (1 : Fin 2) D)) :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  rw [reassoc_of% e, map_foldValues]
  exact foldValues_congr s _ _ (sectR_one_uncurry_mk₁ hG.toUnited)

/-- The values at the tuples are homotopic to those at their unions. -/
noncomputable def unitedHomotopy (hG : IsActiveFamily G) :
    SSet.Homotopy (foldValues s hG) (foldValues s hG.isActiveFamily_united) :=
  SSet.Homotopy.ofCylinder (nerveCylinder D ≫ foldValues s hG.isActiveFamily_cylinder)
    (foldValues_nerveCylinder_zero s hG) (foldValues_nerveCylinder_one s hG)

/-- The homotopy to the unions is invertible if the section sends each map of a tuple of disjoint
subsets to its union to an equivalence. -/
theorem isInvertible_unitedHomotopy (hG : IsActiveFamily G)
    (hs : ∀ e : ComposableArrows (OpenTuple X) 1,
      (∀ j, e.right.member j = ⨆ i : {i // e.hom.1.toFun i = some j}, e.left.member i.1) →
      (∀ i, e.hom.1.toFun i ≠ none) → e.right.index = SegalGamma.mk 1 →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e))) :
    (unitedHomotopy s hG).IsInvertible := by
  intro x
  let c : ComposableArrows (OpenTuple X) 1 := Functor.prod'
    (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv
      (SSet.stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌))).toFunctor
    ((SSet.uliftFunctor.{u, 0}.obj (nerve D)).map (SimplexCategory.σ 0).op x).down ⋙ hG.cylinder
  refine SSet.isEquivalenceEdge_of_edge_eq
    (e := SSet.Edge.mk' ((F.map (SegalGamma.sumMap 1)).app _ (s.app (m := op ⦋1⦌) c))) rfl
    (SSet.isEquivalenceEdge_mk'_app
      (hs c (fun j ↦ ?_) (fun _ ↦ Option.some_ne_none _) rfl) _)
  refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun i ↦ ?_)
  · refine le_iSup (fun i : {i // c.hom.1.toFun i = some j} ↦ c.left.member i.1) ⟨i, ?_⟩
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  · exact le_iSup c.left.member i.1

end IsActiveFamily

end Canon.OpenTuple
