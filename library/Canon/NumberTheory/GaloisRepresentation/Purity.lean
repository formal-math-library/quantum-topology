import Canon.CategoryTheory.Monoidal.Tannakian.Subcategory
import Canon.Lemmas.ComplementaryLemmas.EtaleAction.ProjectiveVarieties
import Canon.NumberTheory.GaloisRepresentation.Basic
import Canon.NumberTheory.GaloisRepresentation.Purity.EtaleAction
import Canon.NumberTheory.GaloisRepresentation.WeilDeligne.WeilNumber
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Semisimple

open CategoryTheory Polynomial
open scoped TensorProduct

universe u
noncomputable section

namespace Representation

variable {R G : Type*} [CommRing R] [Monoid G]

/-- The one-dimensional representation `R(χ)` of `G` on `R` given by a character
`χ : G → Rˣ`, `g · x = χ(g) x`.
See more: fontaine-ouyang, (1.3).
Catalogue: nt-not-tate-twist. -/
def ofRingCharacter (χ : G →* Rˣ) : Representation R G R where
  toFun g := (χ g : R) • (1 : Module.End R R)
  map_one' := by simp only [map_one, Units.val_one, one_smul]
  map_mul' g h := by
    ext
    simp only [map_mul, Units.val_mul, LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul,
      mul_comm, one_mul, Algebra.mul_smul_comm, mul_one]

end Representation

/-- The `ℓ`-adic cyclotomic character `χ : Gal(K^s/K) → ℤ_ℓˣ → Rˣ`, `σ ζ = ζ^{χ(σ)}` for
`ζ ∈ μ_{ℓ^∞}(K^s)`, with values in a `ℤ_ℓ`-algebra `R`.
See more: fontaine-ouyang, (1.3).
See more: fontaine-ouyang, (1.2), p. 4.
Catalogue: nt-not-tate-twist. -/
def cyclotomicCharacterGal (ℓ : ℕ) [Fact ℓ.Prime] (R : Type*) [CommRing R] [Algebra ℤ_[ℓ] R]
    (K Ks : Type*) [Field K] [Field Ks] [Algebra K Ks] : (Ks ≃ₐ[K] Ks) →* Rˣ :=
  (Units.map (algebraMap ℤ_[ℓ] R : ℤ_[ℓ] →* R)).comp
    ((cyclotomicCharacter Ks ℓ).comp (MulSemiringAction.toRingAut (Ks ≃ₐ[K] Ks) Ks))

namespace Representation

variable (ℓ : ℕ) [Fact ℓ.Prime] (R : Type*) [CommRing R] [Algebra ℤ_[ℓ] R]
  (K Ks : Type*) [Field K] [Field Ks] [Algebra K Ks]

/-- The Tate module `T_ℓ(𝔾_m) = ℤ_ℓ(1)` (for `R = ℤ_ℓ`) and `V_ℓ(𝔾_m) = ℚ_ℓ(1) = ℚ_ℓ ⊗ ℤ_ℓ(1)`
(for `R = ℚ_ℓ`): `R` with `Gal(K^s/K)` acting through the cyclotomic character.
See more: fontaine-ouyang, (1.3).
See more: deligne-weil-1, (2.2).
See more: fontaine-ouyang, (1.2), p. 4.
Original citation: Milne (2008), Abelian Varieties, §13.
See more: Edixhoven–van der Geer–Moonen, Abelian Varieties, (10.8); Sharifi, Group and Galois
Cohomology, Definition 2.5.21.
See more: darmon-diamond-taylor-flt, §2.2, unnumbered (proof of proposition 2.8(a)).
Catalogue: nt-not-tate-twist. -/
def tateModuleGm : Representation R (Ks ≃ₐ[K] Ks) R :=
  ofRingCharacter (cyclotomicCharacterGal ℓ R K Ks)

variable {R K Ks} {V : Type*} [AddCommGroup V] [Module R V]

/-- The Tate twist `V(r) = V ⊗_R R(1)^{⊗ r}` (`r ∈ ℤ`, negative powers dual) of a representation
of `Gal(K^s/K)`: `V ⊗ R` with `σ` acting by `ρ(σ) ⊗ χ(σ)ʳ`.
See more: fontaine-ouyang, (1.3).
See more: deligne-weil-1, (2.2).
See more: fontaine-ouyang, (1.2), p. 4.
Original citation: Milne (2008), Abelian Varieties, §13.
See more: Edixhoven–van der Geer–Moonen, Abelian Varieties, (10.8); Sharifi, Group and Galois
Cohomology, Definition 2.5.21.
See more: darmon-diamond-taylor-flt, §2.2, unnumbered (proof of proposition 2.8(a)).
Catalogue: nt-not-tate-twist. -/
def tateTwist (ρ : Representation R (Ks ≃ₐ[K] Ks) V) (r : ℤ) :
    Representation R (Ks ≃ₐ[K] Ks) (V ⊗[R] R) :=
  ρ.tprod (ofRingCharacter (cyclotomicCharacterGal ℓ R K Ks ^ r))

end Representation

namespace Representation

variable {W E V : Type*} [Group W] [Field E] [CharZero E] [AddCommGroup V] [Module E V]

/-- The Tate twist `D(r) = D ⊗_E E(r)` of an `E`-linear representation `D` of the Weil group
`W = W_K` (`char E = 0`), where `E(r)` is `E` with `I_K = ker deg` acting trivially and the
geometric Frobenius `τ_k` (`deg τ_k = 1`) acting by `qʳ`, `q = |k|`; the source's `D(-1)` is
`r = -1`, on which `τ_k` acts by `q⁻¹`.
See more: fontaine-ouyang, §1.3.3, unnumbered.
Catalogue: nt-def-tate-twist-3. -/
def weilTateTwist (deg : W →* Multiplicative ℤ) (q : ℕ) [NeZero q] (ρ : Representation E W V)
    (r : ℤ) : Representation E W (V ⊗[E] E) :=
  ρ.tprod (ofRingCharacter ((zpowersHom Eˣ (Units.mk0 (q : E) (NeZero.ne _) ^ (-r))).comp deg))

end Representation

namespace Representation

variable {R K Ks V : Type*} [Field R] [Field K] [Fintype K] [Field Ks] [Algebra K Ks]
  [Algebra.IsAlgebraic K Ks] [AddCommGroup V] [Module R V]

/-- The operator `u = ρ(τ_K)` of the geometric Frobenius `τ_K = φ_K⁻¹` (`φ_K(x) = x^q`) on a
representation of `Gal(K^s/K)`, `K` finite: the datum determining `ρ` (`ρ(τ_Kⁿ) = uⁿ`).
See more: fontaine-ouyang, §1.2.1, p. 7, prose.
Catalogue: nt-con-adic-representations-of-a-finite-field-via-the-frobenius. -/
def geometricFrobenius (ρ : Representation R (Ks ≃ₐ[K] Ks) V) : Module.End R V :=
  ρ (FiniteField.frobeniusAlgEquivOfAlgebraic K Ks)⁻¹

/-- The characteristic polynomial `P_V(t) = det(1 - t τ_K)` of a representation `V` of
`Gal(K^s/K)`, `K` finite: the reverse of the characteristic polynomial of `τ_K`.
See more: fontaine-ouyang, Definition 1.11.
Catalogue: nt-def-characteristic-polynomial-of-frobenius. -/
def geometricFrobeniusCharpoly [FiniteDimensional R V]
    (ρ : Representation R (Ks ≃ₐ[K] Ks) V) : R[X] :=
  (geometricFrobenius ρ).charpoly.reverse

variable [CharZero R] [FiniteDimensional R V]

/-- `V` is pure of weight `w`: every root in `R̄` of the characteristic polynomial of `τ_K` on `V`
(every `α_j` with `P_V(t) = ∏ (1 - α_j t)`) is a Weil number of weight `w` relative to `q = |K|` in
the sense of Definition 1.15: a multiple by a power of `q` is an algebraic integer, and all absolute
values are `q ^ (w / 2)`.
See more: fontaine-ouyang, Definition 1.17.
Catalogue: nt-def-pure-adic-representation-of-weight-w. -/
def IsPureOfWeight (ρ : Representation R (Ks ≃ₐ[K] Ks) V) (w : ℤ) : Prop :=
  ∀ α ∈ (geometricFrobenius ρ).charpoly.aroots (AlgebraicClosure R),
    ComplementaryLemmas.FontaineOuyang.IsWeilNumber (Fintype.card K) w α

/-- `V` is effective of weight `w`: pure of weight `w` with every `α_j` an algebraic integer.
See more: fontaine-ouyang, Definition 1.17.
Catalogue: nt-def-pure-adic-representation-of-weight-w. -/
def IsEffectiveOfWeight (ρ : Representation R (Ks ≃ₐ[K] Ks) V) (w : ℤ) : Prop :=
  IsPureOfWeight ρ w ∧
    ∀ α ∈ (geometricFrobenius ρ).charpoly.aroots (AlgebraicClosure R), IsIntegral ℤ α

/-- `V` is geometric: semisimple, and `V = ⊕_{w ∈ ℤ} V_w` (internal direct sum of
subrepresentations, almost all zero as `V` is finite-dimensional) with `V_w` pure of weight `w`.
See more: fontaine-ouyang, Definition 1.19.
Catalogue: nt-def-geometric-adic-representation-of-a-finite-field-s-galois-gro. -/
def IsGeometric (ρ : Representation R (Ks ≃ₐ[K] Ks) V) : Prop :=
  IsSemisimpleRepresentation ρ ∧ ∃ Vw : ℤ → Subrepresentation ρ,
    DirectSum.IsInternal (fun w => (Vw w).toSubmodule) ∧
      ∀ w, IsPureOfWeight (Vw w).toRepresentation w

end Representation

/-- The category `Rep_{ℚ_ℓ,geo}(G_K)` of geometric `ℓ`-adic representations of `Gal(K^s/K)`,
`K` finite: the full subcategory of `Rep_{ℚ_ℓ}(G_K)` on the geometric ones.
See more: fontaine-ouyang, Definition 1.19.
Catalogue: nt-def-geometric-adic-representation-of-a-finite-field-s-galois-gro. -/
abbrev GeometricLAdicRep (ℓ : ℕ) [Fact ℓ.Prime] (K Ks : Type*) [Field K] [Fintype K] [Field Ks]
    [Algebra K Ks] [Algebra.IsAlgebraic K Ks] : Type _ :=
  ObjectProperty.FullSubcategory fun V : LAdicRep ℓ (Ks ≃ₐ[K] Ks) =>
    Representation.IsGeometric V.obj.ρ

namespace AlgebraicGeometry

/-- `ℓ`-adic étale cohomology `Hᵐ_ét(X_{K̄}, ℚ_ℓ) = ℚ_ℓ ⊗ lim_n Hᵐ(X_{K̄,ét}, ℤ/ℓⁿ)` of a proper
smooth `K`-scheme as an `ℓ`-adic representation of `G_K = Gal(K̄/K)`: an `ℓ`-adic representation
with an isomorphism to this space, where `σ ∈ G_K` acts as the pullback along the automorphism
`1 × Spec σ` of `X_{K̄}`. Any two are isomorphic. That there is one (the space has finite dimension
and the action is continuous) is a theorem which is not proved here.

Convention: `K̄` is an algebraic closure of `K`, where the source has a separable closure. This changes neither the Galois group nor the cohomology.
See more: fontaine-ouyang, §1.1, item (4), p. 6.
Catalogue: nt-con-adic-tale-cohomology. -/
structure EllAdicEtaleCohomology {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [IsProper f] [Smooth f] (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ) where
  /-- `Hᵐ_ét(X_{K̄}, ℚ_ℓ)` with its continuous `G_K`-action. -/
  rep : LAdicRep ℓ (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
  /-- The isomorphism of representations to `ℚ_ℓ ⊗ lim_n Hᵐ(X_{K̄,ét}, ℤ/ℓⁿ)`. -/
  equiv : Representation.Equiv rep.obj.ρ (ComplementaryLemmas.EtaleAction.galoisRep f ℓ m)

/-- `Rep_{ℚ_ℓ,GEO}(G_K)`: the smallest sub-Tannakian category of representations of `G_K` that
contains `Hᵐ_ét(X_{K̄}, ℚ_ℓ)` for all smooth projective varieties `X` over `K` and all `m`. It is
the intersection of those that contain these representations.

Convention: the sub-Tannakian categories are those of the category of all finite-dimensional representations over `ℚ_ℓ`, continuous or not. The smallest one consists of continuous representations. `K` is any field.
See more: fontaine-ouyang, p. 9, unnumbered, prose after Definition 1.19.
Catalogue: nt-con-smallest-tannakian-subcategory-generated-by-tale-cohomology. -/
def IsEtaleGenerated (K : Type u) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] :
    ObjectProperty (LAdicRep ℓ (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) := fun V =>
  ∀ P : ObjectProperty (FDRep ℚ_[ℓ] (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)),
    P.IsTannakianSubcategory →
    (∀ {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [f.IsProjectiveVariety] [Smooth f] (m : ℕ),
      haveI := ComplementaryLemmas.CountableVarieties.isProper_of_isProjectiveVariety f
      ∀ H : EllAdicEtaleCohomology f ℓ m, P H.rep.obj) → P V.obj

end AlgebraicGeometry
