import Canon.Lemmas.Checks.InfinityCat.Proofs.ClassifyingDiagram
import Canon.Lemmas.Checks.Proofs.HigherCat.ReversedDuals
import Canon.Lemmas.FurtherTheory.GammaClassifyingSegal
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ProductAdjoints

/-!
# Rigid monoidal infinity-categories

A monoidal infinity-category is given by a simplicial object `X` in infinity-categories: `X` at
`[k]` are the tuples of `k` objects.  It is rigid if every object has a left and a right dual.
Images, products and reversals of rigid ones are rigid.

## Main definitions and results

* `Supplements.IsRigid`
* `Supplements.IsRigid.image`, `Supplements.IsRigid.pi`, `Supplements.IsRigid.reverse`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open HigherCat HigherCat.Bridge InfinityCat FurtherTheory
open SSet hiding core coreMap

noncomputable section

namespace Supplements

/-- The spaces of chains of arrows of an infinity-category, as a functor. -/
def chainSpaces : SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  classifyingSegalSpace ⋙
    (Functor.whiskeringLeft _ _ _).obj (Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory).op

/-- A monoidal infinity-category is *rigid* if every object has duals on both sides. -/
def IsRigid (X : SimplicialObject SSet.{u}) : Prop :=
  AdmitsAdjointCells (X ⋙ chainSpaces)

/-- An object of the target is equivalent to a value. -/
def IsValue {C D : SSet.{u}} (F : C ⟶ D) (d : D _⦋0⦌) : Prop :=
  ∃ (c : C _⦋0⦌) (e : Edge (F.app _ c) d), IsInvertibleEdge e

/-- Every object of the target is equivalent to a value. -/
def IsOnto {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  ∀ d : D _⦋0⦌, IsValue F d

section Onto

variable {C D : SSet.{u}}

/-- The constant functors from the point. -/
def constPoint (C : SSet.{u}) : C ⟶ (ihom (SSet.stdSimplex.obj ⦋0⦌)).obj C :=
  MonoidalClosed.curry (snd _ _)

/-- They are natural. -/
theorem comp_constPoint (F : C ⟶ D) :
    F ≫ constPoint D = constPoint C ≫ (ihom (SSet.stdSimplex.obj ⦋0⦌)).map F := by
  rw [constPoint, constPoint, ← MonoidalClosed.curry_natural_left,
    ← MonoidalClosed.curry_natural_right, whiskerLeft_snd]

/-- All functors from the point are constant. -/
theorem exists_constPoint_eq (f : ((ihom (SSet.stdSimplex.obj ⦋0⦌)).obj C) _⦋0⦌) :
    ∃ x, (constPoint C).app _ x = f := by
  let g := lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0]) ≫
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f)
  refine ⟨SSet.yonedaEquiv g, ?_⟩
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv.apply_symm_apply f]
  congr 1
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, constPoint, MonoidalClosed.uncurry_curry,
    whiskerLeft_snd, ← Category.assoc]
  refine (congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)).trans (Category.id_comp _)
  rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]

/-- A functor that is onto is onto on path components of the spaces of objects. -/
theorem IsOnto.exists_π₀_mk_eq {F : C ⟶ D} (hF : IsOnto F)
    (y : ((chainSpaces.obj D) _⦋0⦌) _⦋0⦌) :
    ∃ x, SSet.π₀.mk (((chainSpaces.map F).app (op ⦋0⦌)).app (op ⦋0⦌) x) = SSet.π₀.mk y := by
  obtain ⟨d, hd⟩ := exists_constPoint_eq (C := D) y.1
  obtain ⟨c, e, he⟩ := hF d
  let v : (core C : SSet.{u}) _⦋0⦌ := ⟨c, fun θ => isInvertibleEdge_of_edge_eq (f := Edge.id c)
    (congrArg (fun θ => C.map (Quiver.Hom.op θ) c) (SimplexCategory.isTerminalZero.hom_ext _ θ))
    (isInvertibleEdge_id c)⟩
  refine ⟨(coreMap (constPoint C)).app _ v, SSet.π₀.sound (SSet.Edge.mk
    ((coreMap (constPoint D)).app _ ⟨e.edge, mem_core_of_isInvertibleEdge e he⟩) ?_ ?_)⟩
  · refine Subtype.ext (Eq.trans (b := (constPoint D).app (op ⦋0⦌) (D.δ 1 e.edge)) ?_ ?_)
    · exact (NatTrans.naturality_apply (constPoint D) (SimplexCategory.δ (1 : Fin 2)).op
        e.edge).symm
    · rw [e.src_eq]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (comp_constPoint F) (op ⦋0⦌)) c
  · refine Subtype.ext (Eq.trans (b := (constPoint D).app (op ⦋0⦌) (D.δ 0 e.edge)) ?_ ?_)
    · exact (NatTrans.naturality_apply (constPoint D) (SimplexCategory.δ (0 : Fin 2)).op
        e.edge).symm
    · rw [e.tgt_eq]
      exact hd

end Onto

/-- Maps that form an equivalence to a product of infinity-categories. -/
theorem isWeakEquivalence_pi_lift_chainSpaces {ι : Type} {C : SSet.{u}} {D : ι → SSet.{u}}
    (g : ∀ i, C ⟶ D i) (hg : IsEquivalence (Pi.lift g)) (b : SimplexCategoryᵒᵖ) :
    HigherCat.IsWeakEquivalence (Pi.lift fun i => (chainSpaces.map (g i)).app b) := by
  let ψ := Pi.lift fun i => (chainSpaces.map (Pi.π D i)).app b
  have : IsIso ψ := isIso_piComparison_classifyingSegalSpace D _
  have e : Pi.lift (fun i => (chainSpaces.map (g i)).app b) =
      (chainSpaces.map (Pi.lift g)).app b ≫ ψ := by
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Pi.lift_π, Category.assoc, Pi.lift_π, ← NatTrans.comp_app,
      ← CategoryTheory.Functor.map_comp, Pi.lift_π]
  rw [e]
  exact (isWeakEquivalence_classifyingSegalSpace_map hg _).comp
    (HigherCat.isWeakEquivalence_of_isIso ψ)

variable {X X' : SimplicialObject SSet.{u}}

/-- The spaces of chains of infinity-categories are Kan complexes. -/
theorem kanComplex_chainSpaces (hX : ∀ a, Quasicategory (X.obj a)) (a b : SimplexCategoryᵒᵖ) :
    KanComplex (((X ⋙ chainSpaces).obj a).obj b) :=
  have := hX a
  kanComplex_classifyingSegalSpace _ _

/-- **Images of rigid categories are rigid.** -/
theorem IsRigid.image (h : IsRigid X) (φ : X ⟶ X') (hφ : IsOnto (φ.app (op ⦋1⦌))) :
    IsRigid X' := fun f => by
  obtain ⟨x, hx⟩ := hφ.exists_π₀_mk_eq f
  exact ((h x).map (Functor.whiskerRight φ chainSpaces)).congr hx

/-- Equivalent categories are rigid together. -/
theorem isRigid_iff (φ : X ⟶ X') (hX : ∀ a, Quasicategory (X.obj a))
    (hX' : ∀ a, Quasicategory (X'.obj a)) (hφ : ∀ a, IsEquivalence (φ.app a)) :
    IsRigid X ↔ IsRigid X' :=
  admitsAdjointCells_iff_of_isWeakEquivalence (Functor.whiskerRight φ chainSpaces)
    (kanComplex_chainSpaces hX) (kanComplex_chainSpaces hX')
    fun a _ => isWeakEquivalence_classifyingSegalSpace_map (hφ a) _

/-- **Products of rigid categories are rigid.** -/
theorem IsRigid.pi {ι : Type} {Z : ι → SimplicialObject SSet.{u}} (α : ∀ i, X ⟶ Z i)
    (hX : ∀ a, Quasicategory (X.obj a)) (hZ : ∀ i a, Quasicategory ((Z i).obj a))
    (hα : ∀ a, IsEquivalence (Pi.lift fun i => (α i).app a)) (h : ∀ i, IsRigid (Z i)) :
    IsRigid X := fun _ =>
  HasAdjointCells.pi (fun i => kanComplex_chainSpaces (hZ i))
    (fun i => Functor.whiskerRight (α i) chainSpaces) (kanComplex_chainSpaces hX)
    (fun a b => isWeakEquivalence_pi_lift_chainSpaces _ (hα a) b) fun i => h i _

/-- **Rigid categories with the order of the factors reversed are rigid.** -/
theorem IsRigid.reverse (h : IsRigid X) (hX : ∀ a, Quasicategory (X.obj a)) :
    IsRigid (SimplexCategory.rev.op ⋙ X) := fun f => by
  have := hX (op ⦋1⦌)
  have hY : IsSegalSpace ((X ⋙ chainSpaces) _⦋1⦌) :=
    (Checks.ClassifyingDiagram.isCompleteSegalSpace (X.obj (op ⦋1⦌))).1
  have key : ∀ ω, AdmitsAdjoints.IsAdjunctionCell (X ⋙ chainSpaces) ω →
      AdmitsAdjoints.IsAdjunctionCell (reverseFirst.obj (X ⋙ chainSpaces)) ω := fun ω hω => by
    obtain ⟨η, ε, h⟩ := (unitCounitCell_iff_exists_unitCounitCellOf ω).1 hω
    obtain ⟨η', ε', -, -, h', -⟩ :=
      Checks.DualizableDegrees.exists_unitCounitCellOf_reverseFirst hY h
    exact (unitCounitCell_iff_exists_unitCounitCellOf _).2 ⟨η', ε', h'⟩
  obtain ⟨⟨ω, hω, e⟩, ω', hω', e'⟩ := h f
  refine ⟨⟨ω', key _ hω', Eq.trans ?_ e'⟩, ω, key _ hω, Eq.trans ?_ e⟩
  · exact congrArg SSet.π₀.mk (edgeOf_reverseFirst ω' (a := 1) (b := 2) (by decide))
  · exact congrArg SSet.π₀.mk (edgeOf_reverseFirst ω (a := 2) (b := 3) (by decide))

end Supplements
