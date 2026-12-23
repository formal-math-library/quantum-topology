import Canon.RepresentationTheory.Springer.Exotic.Grading.SheafEquivariance
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Data.ZMod.Basic

/-!
# Two-periodic complexes of equivariant quasi-coherent sheaves

A two-periodic complex `E₀ → E₁ → E₀` is a cochain complex indexed by the integers modulo `2`.  On
a scheme with the action of a group scheme we let the terms be equivariant quasi-coherent modules
and allow the differential to have a weight: a function `χ` on the group by which it changes under
the action.

## Main definitions

* `OblomkovRozansky.HasWeight χ φ ψ f`: the map `f` of equivariant modules has the weight `χ`.
* `OblomkovRozansky.PeriodicSheafComplex G X χ`: the two-periodic complexes of `G`-equivariant
  quasi-coherent modules on `X` with a differential of weight `χ`.
* `OblomkovRozansky.PeriodicSheafComplex.quasiIsos`: the quasi-isomorphisms.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry ComplementaryLemmas

noncomputable section

namespace OblomkovRozansky

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X]

/-- A map `f` of equivariant modules has the weight `χ`, a function on `G × X`, if
`g f g⁻¹ = χ(g) f` for `g` in `G`: an equation of maps `σ^* E ⟶ pr₂^* F` on `G × X`. -/
def HasWeight (χ : Γ((G ⊗ X).left, ⊤)) {E F : X.left.Modules} (φ : SheafEquivariance G X E)
    (ψ : SheafEquivariance G X F) (f : E ⟶ F) : Prop :=
  φ.iso.hom ≫ (Scheme.Modules.pullback (snd G X).left).map f =
    (Scheme.Modules.pullback (γ[G, X] : G ⊗ X ⟶ X).left).map f ≫ ψ.iso.hom ≫
      Scheme.Modules.globalSMul _ χ

theorem hasWeight_one_iff {E F : X.left.Modules} {φ : SheafEquivariance G X E}
    {ψ : SheafEquivariance G X F} {f : E ⟶ F} :
    HasWeight 1 φ ψ f ↔ φ.iso.hom ≫ (Scheme.Modules.pullback (snd G X).left).map f =
      (Scheme.Modules.pullback (γ[G, X] : G ⊗ X ⟶ X).left).map f ≫ ψ.iso.hom := by
  rw [HasWeight, map_one]
  exact iff_of_eq (congrArg (_ = _ ≫ ·) (Category.comp_id _))

variable (G X) in
/-- A two-periodic complex of `G`-equivariant quasi-coherent modules on `X`, with a differential of
weight `χ`. -/
structure PeriodicSheafComplex (χ : Γ((G ⊗ X).left, ⊤)) where
  /-- The complex of modules, indexed by the integers modulo `2`. -/
  complex : CochainComplex X.left.Modules (ZMod 2)
  quasicoherent : ∀ i, SheafOfModules.IsQuasicoherent (R := X.left.ringCatSheaf) (complex.X i)
  /-- The equivariant structures on the terms. -/
  equivariance : ∀ i, SheafEquivariance G X (complex.X i)
  hasWeight_d : ∀ i j, HasWeight χ (equivariance i) (equivariance j) (complex.d i j)

namespace PeriodicSheafComplex

variable {χ : Γ((G ⊗ X).left, ⊤)}

/-- A map of complexes with equivariant components. -/
@[ext]
structure Hom (M N : PeriodicSheafComplex G X χ) where
  /-- The map of complexes. -/
  hom : M.complex ⟶ N.complex
  hasWeight_f : ∀ i, HasWeight 1 (M.equivariance i) (N.equivariance i) (hom.f i)

instance : Category (PeriodicSheafComplex G X χ) where
  Hom := Hom
  id M := ⟨𝟙 _, fun i => hasWeight_one_iff.2 <| by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, fun i => hasWeight_one_iff.2 <| by
    rw [HomologicalComplex.comp_f, Functor.map_comp, Functor.map_comp, ← Category.assoc,
      hasWeight_one_iff.1 (f.hasWeight_f i), Category.assoc, Category.assoc,
      hasWeight_one_iff.1 (g.hasWeight_f i)]⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

variable (χ) in
/-- The underlying complex of modules. -/
def forget : PeriodicSheafComplex G X χ ⥤ CochainComplex X.left.Modules (ZMod 2) where
  obj M := M.complex
  map f := f.hom

variable (G X χ) in
/-- The quasi-isomorphisms: the maps that are isomorphisms on the homology modules. -/
def quasiIsos : MorphismProperty (PeriodicSheafComplex G X χ) :=
  (HomologicalComplex.quasiIso X.left.Modules (ComplexShape.up (ZMod 2))).inverseImage (forget χ)

end PeriodicSheafComplex

end OblomkovRozansky
