import Canon.OblomkovRozansky.FreeHilbert
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The periodic derived category of the free flag Hilbert scheme

As `B` acts freely on the stable locus, a `T_sc`-equivariant quasi-coherent sheaf on the free flag
Hilbert scheme is a `B × T_sc`-equivariant module over the polynomial functions of the triples,
looked at on the stable locus: every equivariant sheaf on the open set is the restriction of such a
module, and two restrictions agree when the modules differ by modules supported outside.  So the
two-periodic derived category is the category of two-periodic complexes of equivariant modules
with the maps inverted which induce isomorphisms of homology at every stable triple.

## Main definitions

* `OblomkovRozansky.PeriodicComplex n`: two-periodic complexes of equivariant modules.
* `OblomkovRozansky.stableQuasiIsos n`: the quasi-isomorphisms on the stable locus.
* `OblomkovRozansky.DerivedCategory n`: the localisation at them.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

section EndomorphismHomology

variable {A : Type} [CommRing A] {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M']
  [Module A M'] {d : M →ₗ[A] M} {d' : M' →ₗ[A] M'}

/-- The kernel of an endomorphism modulo the part of its range inside it. -/
abbrev EndomorphismHomology (d : M →ₗ[A] M) : Type :=
  LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype

/-- The map induced on homology by a map that commutes with the endomorphisms. -/
def endomorphismHomologyMap (f : M →ₗ[A] M') (hf : ∀ m, f (d m) = d' (f m)) :
    EndomorphismHomology d →ₗ[A] EndomorphismHomology d' :=
  Submodule.mapQ _ _ (f.restrict fun m hm => by
      rw [LinearMap.mem_ker] at hm ⊢
      rw [← hf, hm, map_zero])
    fun m ⟨x, hx⟩ => ⟨f x, (hf x).symm.trans (congrArg f hx)⟩

end EndomorphismHomology

variable {n : ℕ}

/-- A two-periodic complex of `B × T_sc`-equivariant modules over the regular functions of the
triples `(X, Y, v)`, with a differential of degree `t`.  The theorem
`OblomkovRozansky.DerivedCategory.exists_equivalence_sheaves` compares these complexes with those of
the source, the two-periodic complexes of `T_sc`-equivariant quasi-coherent sheaves on the scheme
`freeHilbertScheme n`: the sections on the stable triples that `B` fixes form such a complex of
sheaves, all of them arise in this way, and the two categories are equivalent once the
quasi-isomorphisms are inverted.

See more: oblomkov-rozansky-knot-homology-sheaves p.7; the grading p.46
Convention: the two periods are the eigenspaces of `sign`, even for `1`. On the quotient a complex is lifted to all triples. Degree `q^a t^b` is weight `λ^(-a) μ^(-b)`: coordinates of `X`, `Y`, `v` have degrees `q^(-2)`, `q^2 t^2`, `q` for `(h f) p = f (h⁻¹ p)`; degree `t` means `d (h m) = μ h (d m)`. -/
structure PeriodicComplex (n : ℕ) where
  /-- The underlying module. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [complexModule : Module ℂ carrier]
  [module : Module (functions n) carrier]
  [scalarTower : IsScalarTower ℂ (functions n) carrier]
  /-- The action of `B × T_sc`. -/
  rep : Representation ℂ (EquivGroup Unit n 1) carrier
  rational : IsRationalRep unitFunctions rep
  rep_smul : ∀ h (f : functions n) m, rep h (f • m) = functionRep n h f • rep h m
  /-- The sign of the parity. -/
  sign : carrier →ₗ[functions n] carrier
  sign_sign : ∀ m, sign (sign m) = m
  sign_rep : ∀ h m, sign (rep h m) = rep h (sign m)
  /-- The differential. -/
  differential : carrier →ₗ[functions n] carrier
  differential_differential : ∀ m, differential (differential m) = 0
  sign_differential : ∀ m, sign (differential m) = -differential (sign m)
  differential_rep : ∀ h m, differential (rep h m) = (h.2.2.2 : ℂ) • rep h (differential m)

namespace PeriodicComplex

instance instAddCommGroup (P : PeriodicComplex n) : AddCommGroup P.carrier :=
  P.addCommGroup

instance instComplexModule (P : PeriodicComplex n) : Module ℂ P.carrier :=
  P.complexModule

instance instModule (P : PeriodicComplex n) : Module (functions n) P.carrier :=
  P.module

instance instScalarTower (P : PeriodicComplex n) : IsScalarTower ℂ (functions n) P.carrier :=
  P.scalarTower

/-- A map of complexes: linear over the functions, equivariant, even and commuting with the
differentials. The maps to the pullback of a complex of `T_sc`-equivariant sheaves on the free flag
Hilbert scheme are the maps of complexes of sheaves there:
`OblomkovRozansky.PeriodicComplex.Hom.exists_equiv_quotientHom`.

See more: oblomkov-rozansky-knot-homology-sheaves p.7; invariance under `T_sc` p.46 -/
@[ext]
structure Hom (P Q : PeriodicComplex n) where
  /-- The linear map. -/
  linear : P.carrier →ₗ[functions n] Q.carrier
  map_rep : ∀ h m, linear (P.rep h m) = Q.rep h (linear m)
  map_sign : ∀ m, linear (P.sign m) = Q.sign (linear m)
  map_differential : ∀ m, linear (P.differential m) = Q.differential (linear m)

instance : Category (PeriodicComplex n) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.linear ∘ₗ f.linear,
    fun h m => by simp [f.map_rep, g.map_rep],
    fun m => by simp [f.map_sign, g.map_sign],
    fun m => by simp [f.map_differential, g.map_differential]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp]
theorem id_linear (P : PeriodicComplex n) : Hom.linear (𝟙 P) = LinearMap.id :=
  rfl

@[simp]
theorem comp_linear {P Q R : PeriodicComplex n} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).linear = g.linear ∘ₗ f.linear :=
  rfl

/-- The homology of the complex, both parities together, a module over the functions. -/
abbrev Homology (P : PeriodicComplex n) : Type :=
  EndomorphismHomology P.differential

/-- The map on homology. -/
def homologyMap {P Q : PeriodicComplex n} (f : P ⟶ Q) :
    P.Homology →ₗ[functions n] Q.Homology :=
  endomorphismHomologyMap f.linear f.map_differential

end PeriodicComplex

/-- The regular functions that do not vanish at a triple. -/
def nonvanishing (p : FreeTriple n) : Submonoid (functions n) :=
  (IsUnit.submonoid ℂ).comap (evalAt p : functions n →* ℂ)

/-- The maps of complexes that are quasi-isomorphisms on the free flag Hilbert scheme: at every
stable triple they induce bijections of the localised homology.  By
`OblomkovRozansky.quotientQuasiIsos_map_iff` this holds if and only if the map that they give on the
quotient by `B` is a quasi-isomorphism of complexes of sheaves.

See more: oblomkov-rozansky-knot-homology-sheaves p.7; p.15
Convention: isomorphy of homology sheaves on the open set is tested at its closed points, which suffices on a variety. -/
def stableQuasiIsos (n : ℕ) : MorphismProperty (PeriodicComplex n) := fun _ _ f =>
  ∀ p ∈ stableLocus n,
    Function.Bijective (LocalizedModule.map (nonvanishing p) (PeriodicComplex.homologyMap f))

/-- The two-periodic derived category of `T_sc`-equivariant quasi-coherent sheaves on the free
flag Hilbert scheme.  The theorem `OblomkovRozansky.DerivedCategory.nonempty_equivalence_sheaves`
proves this: it is equivalent to the localisation, at the quasi-isomorphisms, of the two-periodic
complexes of such sheaves on the scheme `freeHilbertScheme n`, which by
`OblomkovRozansky.FreeHilbertQuotient.exists_quotient` is the quotient of the stable triples by `B`.

See more: oblomkov-rozansky-knot-homology-sheaves p.7; the free action of `B` p.15
Convention: sheaves on the quotient are taken as `B × T_sc`-equivariant modules on the affine space of triples up to maps that are isomorphisms on the stable locus, by descent along the free quotient; the two parities are periods up to the shift `t²`. -/
abbrev DerivedCategory (n : ℕ) : Type _ :=
  (stableQuasiIsos n).Localization

/-- Two complexes are isomorphic in the derived category. -/
def PeriodicComplex.IsDerivedIso {n : ℕ} (P Q : PeriodicComplex n) : Prop :=
  Nonempty (((MorphismProperty.Q _).obj P : DerivedCategory n) ≅ (MorphismProperty.Q _).obj Q)

end OblomkovRozansky
