import Mathlib.Algebra.Algebra.Operations
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RepresentationTheory.Basic
import Canon.AlgebraicGeometry.FundamentalGroup.Arithmetic

universe u

open CategoryTheory Opposite DirectSum

noncomputable section

namespace AlgebraicGeometry.Scheme.EtaleFundamentalGroup

variable {X : Scheme.{u}} {F : Type u} [Field F] (η : Spec (.of F) ⟶ X) (x : X.GeometricPoint)
  [Algebra F x.field]

/-- The homomorphism `Gal(Ω/F) →* π₁(X, x̄)` from the Galois group of the field `Ω` of a geometric
point `x̄ : Spec Ω → Spec F → X` lying over `η : Spec F ⟶ X` (for a curve, its generic point).
`σ` acts on the fibre `F_x̄(Y) = Hom_X(x̄, Y)` of a finite étale cover by `y ↦ Spec(σ) ≫ y`.
Through it a representation of `Gal(F_sep/F)` that factors over `π₁(X, x̄)` becomes a local
system on `X`.
See more: Frenkel–Gaitsgory–Kazhdan–Vilonen, Geometric realization of Whittaker functions and the
Langlands conjecture, §1.3, prose, p. 2.
Catalogue: rt-con-local-system-attached-galois-representation. -/
def ofGalois (hx : Spec.map (CommRingCat.ofHom (algebraMap F x.field)) ≫ η = x.hom) :
    (x.field ≃ₐ[F] x.field) →* EtaleFundamentalGroup X x where
  toFun σ := Functor.isoWhiskerLeft (MorphismProperty.Over.forget _ ⊤ X)
    (coyoneda.mapIso (Over.isoMk (f := Over.mk x.hom) (g := Over.mk x.hom)
      (Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op) (by
        change Spec.map (CommRingCat.ofHom (σ.toRingEquiv : x.field →+* x.field)) ≫ x.hom = x.hom
        rw [← hx, ← Category.assoc, ← Spec.map_comp]
        congr 2
        ext a
        simp only [AlgEquiv.toRingEquiv_toRingHom, CommRingCat.hom_comp,
          ConcreteCategory.hom_ofHom, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
          AlgEquiv.commutes])).op)
  map_one' := by
    apply Iso.ext
    ext Y y
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom ((1 : x.field ≃ₐ[F] x.field).toRingEquiv :
      x.field →+* x.field)) ≫ y.left = y.left
    rw [show CommRingCat.ofHom ((1 : x.field ≃ₐ[F] x.field).toRingEquiv : x.field →+* x.field) =
      𝟙 _ from rfl, Spec.map_id, Category.id_comp]
  map_mul' σ τ := by
    apply Iso.ext
    ext Y y
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom ((σ * τ).toRingEquiv : x.field →+* x.field)) ≫ y.left =
      Spec.map (CommRingCat.ofHom (σ.toRingEquiv : x.field →+* x.field)) ≫
        Spec.map (CommRingCat.ofHom (τ.toRingEquiv : x.field →+* x.field)) ≫ y.left
    rw [← Category.assoc, ← Spec.map_comp]
    rfl

end AlgebraicGeometry.Scheme.EtaleFundamentalGroup

namespace Representation

open AlgebraicGeometry Scheme

section LocalSystem

variable {X : Scheme.{u}} {F : Type u} [Field F] {η : Spec (.of F) ⟶ X} {x : X.GeometricPoint}
  [Algebra F x.field] {hx : Spec.map (CommRingCat.ofHom (algebraMap F x.field)) ≫ η = x.hom}
  {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The local system `E` on `X` attached to a Galois representation `σ` of `Gal(Ω/F)` that is
unramified over `X`, i.e. trivial on the kernel of `ofGalois : Gal(Ω/F) → π₁(X, x̄)`: the
unique representation of `π₁(X, x̄)` on the space of `σ` whose composite with `ofGalois` is `σ`.
Its rank is `dim V`, the dimension of `σ`. `ofGalois` must be surjective (true for `X` connected
and normal with `η` its generic point). With `k = Q̄_ℓ` and `σ` ℓ-adic this is the source's
ℓ-adic local system; a Galois character (`dim V = 1`) gives the rank-one `E_σ`.
See more: Frenkel–Gaitsgory–Kazhdan–Vilonen, Geometric realization of Whittaker functions and the
Langlands conjecture, §1.3, prose, p. 2.
Catalogue: rt-con-local-system-attached-galois-representation. -/
def localSystem (σ : Representation k (x.field ≃ₐ[F] x.field) V)
    (hsurj : Function.Surjective (EtaleFundamentalGroup.ofGalois η x hx))
    (hσ : (EtaleFundamentalGroup.ofGalois η x hx).ker ≤ σ.ker) :
    Representation k (EtaleFundamentalGroup X x) V :=
  (QuotientGroup.lift _ σ hσ).comp
    (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).symm.toMonoidHom

end LocalSystem

section Steinberg

variable {K W U : Type*} [Field K] [Group W] [AddCommGroup U] [Module K U]
  (ρ : Representation K W U)

/-- The degree-`d` `W`-invariant polynomial functions on `U`: the elements of `Sym^d(U*)`, the
`d`-th power of the span of `U*` in `Sym(U*)`, fixed by every `w` acting as `f ↦ f ∘ w⁻¹`. For
`U = ť*` and `W` the Weyl group these are the degree-`d` functions on `c = ť*//W`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Remark 9.3.6 (preceding
eq. (9.8)), p. 196.
Catalogue: rt-con-graded-galois-representation-built-invariant-theory-quotient. -/
def homogeneousInvariants (d : ℕ) : Submodule K (SymmetricAlgebra K (Module.Dual K U)) :=
  LinearMap.range (SymmetricAlgebra.ι K (Module.Dual K U)) ^ d ⊓
    ⨅ w : W, LinearMap.eqLocus
      (SymmetricAlgebra.lift (SymmetricAlgebra.ι K _ ∘ₗ ρ.dual w)).toLinearMap LinearMap.id

/-- The degree-`i` indecomposable invariants `(m/m²)_i`, `m` the ideal of positive-degree
invariants: `J_i` modulo the products `J_a J_{i-a}` with `0 < a < i`. Its dual is the degree-`i`
piece `(T₀c)_i` of the tangent space of `c = U//W` at the image of `0`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Remark 9.3.6 (preceding
eq. (9.8)), p. 196.
Catalogue: rt-con-graded-galois-representation-built-invariant-theory-quotient. -/
abbrev indecomposableInvariants (i : ℕ) : Type _ :=
  ρ.homogeneousInvariants i ⧸ (⨆ (a : ℕ) (_ : 0 < a) (_ : a < i),
    ρ.homogeneousInvariants a * ρ.homogeneousInvariants (i - a)).comap
      (ρ.homogeneousInvariants i).subtype

/-- The space `V = ⊕_{i ≥ 1} (T₀c)_i` of Steinberg's graded Galois representation, for
`c = U//W`, with `(T₀c)_i = ((m/m²)_i)^*` the degree-`i` piece of the tangent space of `c` at the
image of `0`. A named carrier, so that `Module.End K V` is a ring and `det(1 − Fr | V)` is stated.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Remark 9.3.6 (preceding
eq. (9.8)), p. 196.
Catalogue: rt-con-graded-galois-representation-built-invariant-theory-quotient. -/
def steinbergSpace : Type _ :=
  ⨁ i : ℕ+, Module.Dual K (ρ.indecomposableInvariants i)

/-- `V = ⊕_{i ≥ 1} (T₀c)_i` is an additive group, as a direct sum.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Remark 9.3.6 (preceding
eq. (9.8)), p. 196.
Catalogue: rt-con-graded-galois-representation-built-invariant-theory-quotient. -/
instance : AddCommGroup ρ.steinbergSpace :=
  inferInstanceAs (AddCommGroup (⨁ i : ℕ+, Module.Dual K (ρ.indecomposableInvariants i)))

/-- `V = ⊕_{i ≥ 1} (T₀c)_i` is a `K`-vector space, as a direct sum.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Remark 9.3.6 (preceding
eq. (9.8)), p. 196.
Catalogue: rt-con-graded-galois-representation-built-invariant-theory-quotient. -/
instance : Module K ρ.steinbergSpace :=
  inferInstanceAs (Module K (⨁ i : ℕ+, Module.Dual K (ρ.indecomposableInvariants i)))

/-- The graded Galois representation `V = ⊕_{i ≥ 1} (T₀c)_i(i)` of Steinberg's formula, for
`c = U//W`: `g ∈ Aut(Ω)` acts on `(T₀c)_i = ((m/m²)_i)^*` by `χ_ℓ(g)^i`, `χ_ℓ` the ℓ-adic
cyclotomic character, so a geometric Frobenius acts by `q^{-i}`. The grading is the index `i`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Remark 9.3.6 (preceding
eq. (9.8)), p. 196.
Catalogue: rt-con-graded-galois-representation-built-invariant-theory-quotient. -/
def steinbergGaloisRep (ℓ : ℕ) [Fact ℓ.Prime] (Ω : Type*) [Field Ω] [Algebra ℤ_[ℓ] K] :
    Representation K (Ω ≃+* Ω) ρ.steinbergSpace :=
  Representation.directSum fun i =>
    (DistribMulAction.toModuleEnd (S := K) K _).comp ((powMonoidHom (i : ℕ)).comp
      ((algebraMap ℤ_[ℓ] K).toMonoidHom.comp
        ((Units.coeHom ℤ_[ℓ]).comp (cyclotomicCharacter Ω ℓ))))

end Steinberg

end Representation

end
