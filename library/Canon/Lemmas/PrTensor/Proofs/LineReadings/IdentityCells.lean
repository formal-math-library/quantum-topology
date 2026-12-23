/-
Transformations to the points of a collage whose comparisons are identities.
-/
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Lines
import Canon.Lemmas.PrTensor.Proofs.LineReadings.ChainTrans

/-!
# Morphisms of points whose cells are identities

The restrictions of the points of a collage and their images under morphisms of collages are
compatible up to isomorphisms whose cells are identities.  There is at most one such isomorphism
between two points, so diagrams of these isomorphisms commute.

## Main definitions and results

* `BraidedDualizability.TensModel.CollagePoint.HasIdentityCells`: the cells of a morphism of points
  are identities.
* `PrTensor.isoOfIdentityCells`: composites of transformations to the diagram of points are
  isomorphic if their comparisons have identities as cells.
* `PrTensor.CellReading.ofTransIso`: the composite of a transformation to the diagram of points with
  the spines.
-/

universe u v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Simplicial SSet Published2.DuskinNerve
open BraidedDualizability.TensModel
open ComparisonTheorems.TCPresentation (CatDiagram CatTrans chainMap chain_comp chainShape)

noncomputable section

variable {k : Type u} [Field k]

namespace BraidedDualizability.TensModel.CollagePoint

open PrTensor

section

variable {P : Type} [Preorder P] {B B' : Collage k P} {x y z : CollagePoint B}

/-- The cells of a morphism of points of a collage are identities. -/
structure HasIdentityCells (u : x ⟶ y) : Prop where
  /-- The cell at a pair of indices is an identity. -/
  exists_eq {i j : P} (h : i ≤ j) : ∃ e : x.cell i j h = y.cell i j h, u.app i j h = eqToHom e

namespace HasIdentityCells

variable {u : x ⟶ y} (hu : HasIdentityCells u)

include hu

theorem comp {v : y ⟶ z} (hv : HasIdentityCells v) : HasIdentityCells (u ≫ v) where
  exists_eq h := by
    obtain ⟨e, hu⟩ := hu.exists_eq h
    obtain ⟨e', hv⟩ := hv.exists_eq h
    exact ⟨e.trans e', (congrArg₂ (· ≫ ·) hu hv).trans (eqToHom_trans _ _)⟩

theorem unique {v : x ⟶ y} (hv : HasIdentityCells v) : u = v :=
  hom_ext fun _ _ h => (hu.exists_eq h).choose_spec.trans (hv.exists_eq h).choose_spec.symm

theorem push (F : CollageHom B B') : HasIdentityCells ((CollagePoint.push F).map u) where
  exists_eq h := by
    obtain ⟨e, hu⟩ := hu.exists_eq h
    exact ⟨congrArg _ e, (congrArg (F.app _ _ _).map hu).trans (eqToHom_map _ _)⟩

end HasIdentityCells

/-- The components of an equality of functors have identities as cells. -/
theorem hasIdentityCells_eqToIso {C : Type*} [Category C] {F G : C ⥤ CollagePoint B} (h : F = G)
    (x : C) : HasIdentityCells ((eqToIso h).hom.app x) := by
  subst h
  exact ⟨fun _ => ⟨rfl, rfl⟩⟩

end

variable {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R] {B B' : Collage k P}

/-- The restrictions of a morphism whose cells are identities. -/
theorem HasIdentityCells.restrictTo {f : Q →o P} {x y : CollagePoint (B.restrict f)} {u : x ⟶ y}
    (hu : HasIdentityCells u) (t : R →o Q) {g : R →o P} (h : f.comp t = g) :
    HasIdentityCells ((restrictTo B t h).map u) := by
  subst h
  exact ⟨fun _ => hu.exists_eq _⟩

/-- The comparisons of the images of points with restrictions have identities as cells. -/
theorem hasIdentityCells_restrictToIso (G : CollageHom B B') {r q : ℕ} {x : Fin (r + 1) →o P}
    {y : Fin (q + 1) →o P} (t : Fin (q + 1) →o Fin (r + 1)) (h : x.comp t = y)
    (z : CollagePoint (B.restrict x)) :
    HasIdentityCells ((((PointTrans.ofHom B B').obj G).restrictToIso t h).hom.app z) := by
  subst h
  exact ⟨fun _ => ⟨rfl, rfl⟩⟩

end BraidedDualizability.TensModel.CollagePoint

namespace PrTensor

variable {N : ℕ} {B : Collage k (Fin (N + 1))} {X : CatDiagram.{u + 2, v₁, u₁} (chainShape N)}

section

open CollagePoint (HasIdentityCells)

variable {Y : CatDiagram.{u + 2, v₂, u₂} (chainShape N)}
  {Z : CatDiagram.{u + 2, v₃, u₃} (chainShape N)} {σ : CatTrans X Y}
  {τ : CatTrans Y (pointDiagram B)} {σ' : CatTrans X Z} {τ' : CatTrans Z (pointDiagram B)}

/-- Composites of transformations to the diagram of points of a collage are isomorphic if their
functors are so and all comparisons have identities as cells. -/
def isoOfIdentityCells (ε : ∀ s, σ.app s ⋙ τ.app s ≅ σ'.app s ⋙ τ'.app s)
    (hε : ∀ s x, HasIdentityCells ((ε s).hom.app x))
    (hσ : ∀ {s t} (e : Edge s t) x, HasIdentityCells ((τ.app t).map ((σ.naturality e).hom.app x)))
    (hτ : ∀ {s t} (e : Edge s t) x, HasIdentityCells ((τ.naturality e).hom.app x))
    (hσ' : ∀ {s t} (e : Edge s t) x,
      HasIdentityCells ((τ'.app t).map ((σ'.naturality e).hom.app x)))
    (hτ' : ∀ {s t} (e : Edge s t) x, HasIdentityCells ((τ'.naturality e).hom.app x)) :
    σ.comp τ ≅ σ'.comp τ' :=
  CatTrans.isoMk ε fun {s t} e x => by
    refine (congrArg (_ ≫ ·) (CatTrans.compNaturality_hom_app _ _ e x)).trans (Eq.trans ?_
      (congrArg (· ≫ _) (CatTrans.compNaturality_hom_app _ _ e x)).symm)
    exact (((hε s x).restrictTo (chainMap e) (chain_comp e)).comp ((hτ' e _).comp (hσ' e x))).unique
      (((hτ e _).comp (hσ e x)).comp (hε t _))

end

namespace CellReading

variable {Y : Diagram (chainShape.{u + 2} N) (PrOp2.{u} k)} (σ : CellReading B Y)
  {ψ : CatTrans X (totalDiagram Y)} (hψ : ∀ s, (ψ.app s).IsEquivalence)
  (R : CatTrans X (pointDiagram B)) (κ : ∀ s, R.app s ⋙ σ.spine s ≅ ψ.app s)

include hψ κ in
/-- Functors to points whose composites with the spines are equivalences are equivalences. -/
theorem isEquivalence_of_spine (s : (chainShape.{u + 2} N) _⦋0⦌) : (R.app s).IsEquivalence :=
  have := σ.isEquivalence_spine s
  have := hψ s
  have := Functor.isEquivalence_of_iso (κ s).symm
  Functor.isEquivalence_of_comp_right _ (σ.spine s)

/-- The composite with the spines that a transformation gives is this transformation. -/
def ofTransIso : R.comp (σ.ofTrans hψ R κ).trans ≅ ψ :=
  have := isEquivalence_of_spine σ hψ R κ
  R.compDescendIso ψ σ.spine κ

end CellReading

end PrTensor
