import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Lemmas.StableMappingClass.PositiveBoundary.ComponentUnion

/-!
# Simplicial subspaces which are unions of components in each degree

A map of simplicial spaces which is a weak homotopy equivalence in each degree restricts to one
between a simplicial subspace of the target which is a union of components in each degree and its
preimage.  So the diagonal of the restriction is a weak homotopy equivalence.

## Main definitions

* `StableMappingClass.PositiveBoundary.LevelSub X`: a simplicial subspace, by degrees.

## Main results

* `StableMappingClass.PositiveBoundary.LevelSub.isWeakEquivalence_diag_restrict`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram.Bisimplicial

universe u

noncomputable section

namespace StableMappingClass.PositiveBoundary

/-- A simplicial subspace: a subcomplex in each degree, kept by the operators. -/
structure LevelSub (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) where
  /-- The subcomplex in each degree. -/
  obj : ∀ P, (X.obj P).Subcomplex
  /-- The operators keep the subcomplexes. -/
  map_le : ∀ {P P'} (g : P ⟶ P'), obj P ≤ (obj P').preimage (X.map g)

namespace LevelSub

variable {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}}

/-- Simplicial subspaces with the same simplices are equal. -/
theorem ext' {A B : LevelSub X}
    (h : ∀ P L (σ : (X.obj P).obj L), σ ∈ (A.obj P).obj L ↔ σ ∈ (B.obj P).obj L) : A = B := by
  obtain ⟨A, hA⟩ := A
  obtain ⟨B, hB⟩ := B
  obtain rfl : A = B := funext fun P => Subfunctor.ext (funext fun L => Set.ext (h P L))
  rfl

/-- The simplicial space of a simplicial subspace. -/
def toSpace (A : LevelSub X) : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj P := (A.obj P : SSet)
  map g :=
    { app := fun L => ↾fun σ => ⟨(X.map g).app L σ.1, A.map_le g L σ.2⟩
      naturality := fun _ _ φ => by
        ext σ
        exact Subtype.ext (NatTrans.naturality_apply (X.map g) φ σ.1 :) }
  map_id P := by
    ext L σ
    exact Subtype.ext (by
      change (X.map (𝟙 P)).app L σ.1 = σ.1
      rw [X.map_id]
      rfl)
  map_comp g g' := by
    ext L σ
    exact Subtype.ext (by
      change (X.map (g ≫ g')).app L σ.1 = _
      rw [X.map_comp]
      rfl)

/-- The inclusion of a simplicial subspace. -/
def ι (A : LevelSub X) : A.toSpace ⟶ X where
  app P := (A.obj P).ι
  naturality _ _ _ := rfl

/-- The preimage of a simplicial subspace. -/
def preimage (B : LevelSub Y) (f : X ⟶ Y) : LevelSub X where
  obj P := (B.obj P).preimage (f.app P)
  map_le {P P'} g L σ hσ := by
    change (f.app P').app L ((X.map g).app L σ) ∈ (B.obj P').obj L
    have e : X.map g ≫ f.app P' = f.app P ≫ Y.map g := f.naturality g
    rw [show (f.app P').app L ((X.map g).app L σ) = (Y.map g).app L ((f.app P).app L σ) from
      congrArg (fun k : X.obj P ⟶ Y.obj P' => k.app L σ) e]
    exact B.map_le g L hσ

/-- The restriction of a map to the preimage of a simplicial subspace. -/
def restrict (B : LevelSub Y) (f : X ⟶ Y) : (B.preimage f).toSpace ⟶ B.toSpace where
  app P :=
    { app := fun L => ↾fun σ => ⟨(f.app P).app L σ.1, σ.2⟩
      naturality := fun _ _ φ => by
        ext σ
        exact Subtype.ext (NatTrans.naturality_apply (f.app P) φ σ.1 :) }
  naturality P P' g := by
    ext L σ
    exact Subtype.ext (congrArg (fun k : X.obj P ⟶ Y.obj P' => k.app L σ.1) (f.naturality g))

/-- The restriction commutes with the inclusions. -/
theorem restrict_ι (B : LevelSub Y) (f : X ⟶ Y) :
    B.restrict f ≫ B.ι = (B.preimage f).ι ≫ f :=
  rfl

/-- **The diagonal of a restriction to a union of components** of a degreewise weak homotopy
equivalence is a weak homotopy equivalence. -/
theorem isWeakEquivalence_diag_restrict (B : LevelSub Y) (hB : ∀ P, IsComponentUnion (B.obj P))
    (f : X ⟶ Y) (hf : ∀ P, HigherCat.IsWeakEquivalence (f.app P)) :
    HigherCat.IsWeakEquivalence (diag.map (B.restrict f)) :=
  isWeakEquivalence_diag_map _ fun P =>
    (hB P).isWeakEquivalence_lift (hf P) ((B.restrict f).app P) rfl fun _ _ => Iff.rfl

/-- Along a degreewise weak homotopy equivalence, the inclusion of a union of components is a weak
homotopy equivalence on diagonals exactly when that of its preimage is one. -/
theorem isWeakEquivalence_diag_ι_iff (B : LevelSub Y) (hB : ∀ P, IsComponentUnion (B.obj P))
    (f : X ⟶ Y) (hf : ∀ P, HigherCat.IsWeakEquivalence (f.app P)) :
    HigherCat.IsWeakEquivalence (diag.map B.ι) ↔
      HigherCat.IsWeakEquivalence (diag.map (B.preimage f).ι) := by
  have hr := B.isWeakEquivalence_diag_restrict hB f hf
  have hd : HigherCat.IsWeakEquivalence (diag.map f) := isWeakEquivalence_diag_map f hf
  have e : diag.map (B.restrict f) ≫ diag.map B.ι = diag.map (B.preimage f).ι ≫ diag.map f := by
    rw [← Functor.map_comp, restrict_ι, Functor.map_comp]
  exact ⟨fun h => hd.of_comp_right (e ▸ hr.comp h), fun h => hr.of_comp_left (e.symm ▸ h.comp hd)⟩

end LevelSub

end StableMappingClass.PositiveBoundary
