/-
The symmetric monoidal infinity-category of a diagram on Segal's category.
-/
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.Rectification.SegalReindex
import Canon.InfinityCat.SymmetricMonoidalCategory
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveCoCartesian
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Other.Proofs.HigherCategory.Quasicategory.Section

/-!
# The symmetric monoidal infinity-category of a diagram on Segal's category

A symmetric monoidal quasicategory, given by a diagram of quasicategories on Segal's category, has
the nerve relative to this diagram as symmetric monoidal infinity-category.  Sections of the
diagram are maps to this relative nerve, and the edges on which a section is invertible are those
that its map sends to coCartesian edges.

## Main definitions and results

* `Links5.SegalDiagram.infinityCategory S`
* `Links5.SegalDiagram.sectionEquiv`: sections and maps to the relative nerve.
* `Links5.SegalDiagram.isCoCartesianEdge_sectionEquiv_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace Links5.SegalDiagram

variable (S : Canon.SymmetricMonoidalQuasicategory.{u})

/-- The diagram of `S` on finite pointed sets. -/
abbrev onPointed : ULiftHom.{u} FinPtd.{u} ⥤ SSet.{u} :=
  ULiftHom.down ⋙ FinPtd.toSegal ⋙ S.diagram

/-- Finite pointed sets with maps in a larger universe have the same nerve. -/
def base : nerve (ULiftHom.{u} FinPtd.{u}) ≅ NFin.{u} where
  hom :=
    { app := fun _ => ↾fun c => (c ⋙ ULiftHom.down : ComposableArrows FinPtd.{u} _)
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun c => (c ⋙ ULiftHom.up : ComposableArrows (ULiftHom.{u} FinPtd.{u}) _)
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The structure map. -/
abbrev proj : Export.relativeNerve (onPointed S) ⟶ NFin.{u} :=
  Export.relativeNerve.proj (onPointed S) ≫ base.hom

/-- The fibre over `{*, 1, …, n}` is the value there. -/
def fibreIso (n : ℕ) :
    S.diagram.obj (Canon.SegalGamma.mk n) ≅ (fibre (proj S) (NFin.pt n) : SSet.{u}) :=
  Monadicity.fibreValueIso (onPointed S) base.hom (ULiftHom.objUp (FinPtd.of n))

/-- The functor between the fibres over the projection to the point `i`. -/
abbrev transport (n : ℕ) (i : Fin n) :
    (fibre (proj S) (NFin.pt n) : SSet.{u}) ⟶ fibre (proj S) (NFin.pt 1) :=
  (fibreIso S n).inv ≫ S.diagram.map (Canon.SegalGamma.proj n i) ≫ (fibreIso S 1).hom

/-- **The nerve relative to the diagram of a symmetric monoidal quasicategory is a symmetric
monoidal infinity-category.** -/
theorem isSymmetricMonoidal_proj : IsSymmetricMonoidal (proj S) where
  isCoCartesianFibration :=
    Monadicity.isCoCartesianFibration_proj_comp (fun _ => S.isQuasicategory _) base.hom
  segal n := by
    have hq : ∀ X, Quasicategory (S.diagram.obj X) := S.isQuasicategory
    have hc := Monadicity.isCoCartesianFibration_proj_comp (F := onPointed S)
      (fun _ => S.isQuasicategory _) base.hom
    refine ⟨transport S n, fun i => Monadicity.isAssociatedFunctor_fibreTransport
      (e := base.hom) (ULiftHom.up.map (FinPtd.rho.{u} n i)) (fun _ => S.isQuasicategory _) _
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm), ?_⟩
    have e : Pi.lift (transport S n) = (fibreIso S n).inv ≫
        (Pi.lift fun i => S.diagram.map (Canon.SegalGamma.proj n i)) ≫
          (Pi.mapIso fun _ : Fin n => fibreIso S 1).hom :=
      Pi.hom_ext _ _ fun i => by simp
    have hf : ∀ m, Quasicategory (fibre (proj S) (NFin.pt m) : SSet.{u}) := fun m =>
      @quasicategory_fibre _ _ _ hc.1 _
    have : Quasicategory (∏ᶜ fun _ : Fin n => S.diagram.obj (Canon.SegalGamma.mk 1)) :=
      quasicategory_of_bijective (bijective_of_isLimit_fan (productIsProduct _)) fun _ => hq _
    rw [e]
    exact (isEquivalence_of_isIso (fibreIso S n).inv).comp
      (((isEquivalence_iff_isCategoricalEquivalence _).2 (S.segal n)).comp
        (isEquivalence_of_isIso _))

/-- The symmetric monoidal infinity-category of a symmetric monoidal quasicategory. -/
abbrev infinityCategory : SymmetricMonoidalInfinityCategory.{u} :=
  ⟨_, proj S, isSymmetricMonoidal_proj S⟩

variable {X X' : SSet.{0}} (p : X ⟶ nerve Canon.SegalGamma)

/-- A map to the nerve of Segal's category, as a map to that of finite pointed sets. -/
def toPointed : SSet.uliftFunctor.{u, 0}.obj X ⟶ nerve (ULiftHom.{u} FinPtd.{u}) where
  app _ := ↾fun x => (Canon.NerveSection.chain p x.down ⋙ FinPtd.ofSegal ⋙ ULiftHom.up :
    ComposableArrows (ULiftHom.{u} FinPtd.{u}) _)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (fun c : ComposableArrows Canon.SegalGamma _ =>
      (c ⋙ FinPtd.ofSegal ⋙ ULiftHom.up : ComposableArrows (ULiftHom.{u} FinPtd.{u}) _))
      (NatTrans.naturality_apply p f x.down)

variable {S p}

/-- The value of the diagram at the arrow to the last object. -/
theorem map_lastTransition {k l : SimplexCategory} (ψ : l ⟶ k)
    (a : (SSet.uliftFunctor.{u, 0}.obj X).obj (op k)) :
    (onPointed S).map (Monadicity.lastTransition (toPointed p) ψ a) =
      S.diagram.map (Canon.NerveSection.lastHom p ψ.op a.down) :=
  congrArg S.diagram.map (((ULiftHom.down ⋙ FinPtd.toSegal).map_comp _ _).trans
    (congrArg (· ≫ _) (eqToHom_map (ULiftHom.down ⋙ FinPtd.toSegal) _)))

variable (S p) in
/-- Sections are families over the nerve of finite pointed sets. -/
def familyEquiv : Canon.NerveSection p S.diagram ≃
    Monadicity.Family (toPointed.{u} p) (onPointed S) where
  toFun s :=
    { val := fun _ a => s.app a.down
      compat := fun ψ a => (ConcreteCategory.congr_hom (NatTrans.congr_app
        (map_lastTransition ψ a) _) _).trans (s.compat ψ.op a.down) }
  invFun φ :=
    { app := fun {m} x => φ.val m.unop ⟨x⟩
      compat := fun {_ m'} g x => (ConcreteCategory.congr_hom (NatTrans.congr_app
        (map_lastTransition g.unop ⟨x⟩).symm m') _).trans (φ.compat g.unop ⟨x⟩) }
  left_inv _ := rfl
  right_inv _ := rfl

variable (S p) in
/-- **Sections are maps to the relative nerve over the nerve of finite pointed sets.** -/
def sectionEquiv : Canon.NerveSection p S.diagram ≃
    {σ : SSet.uliftFunctor.{u, 0}.obj X ⟶ (infinityCategory S).total //
      σ ≫ proj S = toPointed p ≫ base.hom} :=
  (familyEquiv S p).trans
    { toFun := fun φ => ⟨φ.toHom, rfl⟩
      invFun := fun σ => .ofHom σ.1 ((cancel_mono base.hom).1 ((Category.assoc _ _ _).trans σ.2))
      left_inv := fun φ => φ.ofHom_toHom
      right_inv := fun σ => Subtype.ext (Monadicity.Family.toHom_ofHom σ.1 _) }

/-- The map of a restricted section is the restriction of its map. -/
theorem sectionEquiv_pullback (s : Canon.NerveSection p S.diagram) (φ : X' ⟶ X) :
    sectionEquiv S (φ ≫ p) (s.pullback φ) =
      ⟨SSet.uliftFunctor.{u, 0}.map φ ≫ (sectionEquiv S p s).1, (Category.assoc _ _ _).trans
        (congrArg (SSet.uliftFunctor.{u, 0}.map φ ≫ ·) (sectionEquiv S p s).2)⟩ := by
  rw [← Equiv.eq_symm_apply]
  refine Canon.NerveSection.ext (funext fun m => funext fun x => ?_)
  exact (congrArg (fun t : Canon.NerveSection p S.diagram => t.app (φ.app m x))
    ((sectionEquiv S p).symm_apply_apply s)).symm

/-- An edge of the map of a section is coCartesian exactly when the value of the section is an
equivalence. -/
theorem isCoCartesianEdge_sectionEquiv_iff (s : Canon.NerveSection p S.diagram) (e : X _⦋1⦌) :
    IsCoCartesianEdge (proj S) ((sectionEquiv S p s).1.app _ ⟨e⟩) ↔
      IsEquivalenceEdge_o (Edge.mk' (s.app e)) := by
  have hF : ∀ c, Quasicategory ((onPointed S).obj c) := fun _ => S.isQuasicategory _
  let t : Export.RelativeNerveSimplex (onPointed S) ⦋1⦌ := (sectionEquiv S p s).1.app _ ⟨e⟩
  have key : Monadicity.lastValue t rfl = s.app e :=
    congrArg (fun φ : Monadicity.Family (toPointed.{u} p) (onPointed S) => φ.val ⦋1⦌ ⟨e⟩)
      (familyEquiv S p s).ofHom_toHom
  rw [← key]
  refine ⟨fun h => Monadicity.isInvertibleEdge_lastValue hF ?_ rfl, fun h =>
    Monadicity.isCoCartesianEdge_comp_iso base.hom (Monadicity.isCoCartesianEdge_proj hF _ h)⟩
  have := Monadicity.isCoCartesianEdge_comp_iso base.inv h
  rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id] at this

end Links5.SegalDiagram
