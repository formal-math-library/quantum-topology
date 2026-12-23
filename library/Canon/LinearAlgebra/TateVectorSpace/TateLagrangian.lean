import Canon.AlgebraicGeometry.TateModule.Determinant
import Canon.LinearAlgebra.TateVectorSpace.LagrangianTriple
import Canon.LinearAlgebra.TateVectorSpace.Orthogonal
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Quotient.Bilinear

open Module TensorProduct CliffordAlgebra CategoryTheory

universe u v w

noncomputable section

section Lattice
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] [TopologicalSpace V]

/-- A *d-lattice* in a Tate space `V`: a discrete subspace `Γ` with `Γ + P = V` for some
c-lattice `P` (an open bounded subspace, `Submodule.IsTateLattice`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.13, unnumbered (p. 143).
Catalogue: rt-def-c-lattice-d-lattice-tate-space. -/
def Submodule.IsDLattice (Γ : Submodule k V) : Prop :=
  DiscreteTopology Γ ∧ ∃ P : Submodule k V, P.IsTateLattice ∧ Γ ⊔ P = ⊤

end Lattice

section RelLattice
variable (R : Type u) [CommRing R] {V : Type v} [AddCommGroup V] [Module R V] [TopologicalSpace V]

/-- A *c-lattice* in a Tate `R`-module `V`: an open submodule `P`, bounded (`P ⊆ U + span S`, `S`
finite, for every open submodule `U`), with `V/P` projective.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.14, Definition (p. 145).
Catalogue: rt-def-c-lattice-d-lattice-tate-r-module. -/
def Submodule.IsRelCLattice (P : Submodule R V) : Prop :=
  IsOpen (P : Set V) ∧ (∀ U : Submodule R V, IsOpen (U : Set V) →
    ∃ S : Finset V, P ≤ U ⊔ Submodule.span R S) ∧ Module.Projective R (V ⧸ P)

/-- A *d-lattice* in a Tate `R`-module `V`: a submodule `Γ` with `Γ ∩ P = 0` and `V/(Γ + P)`
finitely generated projective for some c-lattice `P`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.14, Definition (p. 145).
Catalogue: rt-def-c-lattice-d-lattice-tate-r-module. -/
def Submodule.IsRelDLattice (Γ : Submodule R V) : Prop :=
  ∃ P : Submodule R V, P.IsRelCLattice R ∧ Γ ⊓ P = ⊥ ∧
    Module.Projective R (V ⧸ (Γ ⊔ P)) ∧ Module.Finite R (V ⧸ (Γ ⊔ P))

variable (V)

/-- A *Tate Lagrangian triple over `R`* (`1/2 ∈ R`, a parameter of the type): a symmetric form on
`V`, continuous (`R` discrete), with `v ↦ (v, ·)` a bijection onto the functionals with open
kernel whose inverse is continuous (every open submodule contains `P^⊥` for a c-lattice `P`: the
topology of uniform convergence on c-lattices); a Lagrangian c-lattice `L₊` and a Lagrangian
d-lattice `L₋` (4.2.14 versions).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.14, unnumbered (pp. 145–146).
Catalogue: rt-def-tate-lagrangian-triple-r-finite-dimensional-subquotients. -/
structure Module.TateLagrangianTripleOver [Invertible (2 : R)] where
  /-- The form `( , )`. -/
  form : LinearMap.BilinForm R V
  isSymm : form.IsSymm
  continuous : @Continuous (V × V) R _ ⊥ fun p => form p.1 p.2
  existsUnique : ∀ φ : V →ₗ[R] R, IsOpen (LinearMap.ker φ : Set V) →
    ∃! v : V, ∀ w, form v w = φ w
  /-- The inverse `φ ↦ v` of `V ≃ V*` is continuous: the `P^⊥`, `P` a c-lattice, are a base of
  neighbourhoods of `0`. -/
  exists_orthogonal_le : ∀ U : Submodule R V, IsOpen (U : Set V) →
    ∃ P : Submodule R V, P.IsRelCLattice R ∧ form.orthogonal P ≤ U
  /-- The Lagrangian c-lattice `L₊`. -/
  plus : Submodule R V
  /-- The Lagrangian d-lattice `L₋`. -/
  minus : Submodule R V
  isRelCLattice_plus : plus.IsRelCLattice R
  orthogonal_plus : form.orthogonal plus = plus
  isRelDLattice_minus : minus.IsRelDLattice R
  orthogonal_minus : form.orthogonal minus = minus

variable {R V} [Invertible (2 : R)]

/-- The c-lattices `Λ ⊆ L₊` admissible for the subquotient (178) over `R`: `Λ ∩ L₋ = 0` and
`V/(Λ + L₋)` projective (together: `Λ^⊥ + L₋ = V`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.14, unnumbered (pp. 145–146).
Catalogue: rt-def-tate-lagrangian-triple-r-finite-dimensional-subquotients. -/
def Module.TateLagrangianTripleOver.IsAdmissible (T : Module.TateLagrangianTripleOver R V)
    (Λ : Submodule R V) : Prop :=
  Λ ≤ T.plus ∧ Λ.IsRelCLattice R ∧ Λ ⊓ T.minus = ⊥ ∧ Module.Projective R (V ⧸ (Λ ⊔ T.minus))

end RelLattice

/-- The map `det M → det N`, `det M = ⋀^{dim M} M`, of a linear isomorphism `e : M ≃ N`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.11, unnumbered (p. 141).
Catalogue: rt-con-det-functor-t-1i. -/
def LinearEquiv.topExteriorPower {k : Type u} [Field k] {M N : Type v} [AddCommGroup M]
    [Module k M] [AddCommGroup N] [Module k N] (e : M ≃ₗ[k] N) :
    ⋀[k]^(finrank k M) M →ₗ[k] ⋀[k]^(finrank k N) N :=
  (LinearEquiv.ofEq (⋀[k]^(finrank k M) N) (⋀[k]^(finrank k N) N)
    (by rw [e.finrank_eq])).toLinearMap ∘ₗ exteriorPower.map _ e.toLinearMap

namespace Module
variable (k : Type u) [Field k] [Invertible (2 : k)] (V : Type v) [AddCommGroup V] [Module k V]
  [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- A *Tate Lagrangian triple* `(V; L₊, L₋)`: a non-degenerate continuous symmetric form on the
Tate space `V`, a Lagrangian c-lattice `L₊` and a Lagrangian d-lattice `L₋`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.13, Definition (p. 144).
Catalogue: rt-def-tate-lagrangian-triple. -/
structure TateLagrangianTriple where
  /-- The form `( , )`. -/
  form : TateOrthogonalForm k V
  /-- The Lagrangian c-lattice `L₊`. -/
  plus : Submodule k V
  /-- The Lagrangian d-lattice `L₋`. -/
  minus : Submodule k V
  isLagrangianLattice_plus : form.IsLagrangianLattice plus
  isLagrangian_minus : form.IsLagrangian minus
  isDLattice_minus : minus.IsDLattice

namespace TateLagrangianTriple
variable {k V} (T : TateLagrangianTriple k V) (Λ : Submodule k V)

/-- The quadratic form `Q v = (v, v)`, whose Clifford relation is `v² = (v, v)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.13, unnumbered (p. 144).
Catalogue: rt-def-pf-det-tate-lagrangian-triple. -/
abbrev quadraticForm : QuadraticForm k V := LinearMap.BilinMap.toQuadraticMap T.form.form

/-- The relations `L₋ · Cl(V) + Cl(V) · L₊` defining `Pf(V; L₊, L₋)^*`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.13, unnumbered (p. 144).
Catalogue: rt-def-pf-det-tate-lagrangian-triple. -/
def pfaffianRelations : Submodule k (CliffordAlgebra T.quadraticForm) :=
  T.minus.map (ι T.quadraticForm) * ⊤ ⊔ ⊤ * T.plus.map (ι T.quadraticForm)

/-- `Pf(V; L₊, L₋)^* = Cl(V)/(L₋ · Cl(V) + Cl(V) · L₊)`, the coinvariants of `L₋` in the discrete
module `Cl(V)/Cl(V) · L₊`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.13, unnumbered (p. 144).
Catalogue: rt-def-pf-det-tate-lagrangian-triple. -/
abbrev PfaffianDual : Type (max u v) := CliffordAlgebra T.quadraticForm ⧸ T.pfaffianRelations

/-- The Pfaffian line `Pf(V; L₊, L₋)`, the dual of `Pf^*`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.13, unnumbered (p. 144).
Catalogue: rt-def-pf-det-tate-lagrangian-triple. -/
abbrev Pfaffian : Type (max u v) := Dual k T.PfaffianDual

/-- The `ℤ/2`-grading of `Pf^*`, induced by that of `Cl(V)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.11, equation (179) (p. 141).
Catalogue: rt-con-pf-functor-t-graded-1-dimensional-spaces-via. -/
def pfaffianDualGrading (i : ZMod 2) : Submodule k T.PfaffianDual :=
  (evenOdd T.quadraticForm i).map T.pfaffianRelations.mkQ

/-- `det(V; L₊, L₋)`, the determinant of the complex (164) `L₋ → V/L₊`:
`det H⁰ ⊗ (det H¹)^*`, `H⁰ = L₊ ∩ L₋`, `H¹ = V/(L₊ + L₋)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 4.2.13, unnumbered (p. 144).
Catalogue: rt-def-pf-det-tate-lagrangian-triple. -/
abbrev Det : Type _ :=
  ⋀[k]^(finrank k ↥(T.plus ⊓ T.minus)) ↥(T.plus ⊓ T.minus) ⊗[k]
    Dual k (⋀[k]^(finrank k (V ⧸ (T.plus ⊔ T.minus))) (V ⧸ (T.plus ⊔ T.minus)))

/-- The form `Q` restricted to `Λ^⊥`, the space presenting the subquotient `Ṽ = Λ^⊥/Λ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 4.2.11, equation (179) (p. 141).
Catalogue: rt-con-pf-functor-t-graded-1-dimensional-spaces-via. -/
abbrev subquotientQuadraticForm : QuadraticForm k (T.form.form.orthogonal Λ) :=
  T.quadraticForm.comp (T.form.form.orthogonal Λ).subtype

/-- The relations `(L₋ ∩ Λ^⊥) · Cl(Λ^⊥) + Cl(Λ^⊥) · L₊` of `Pf(Ṽ; L̃₊, L̃₋)^*`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 4.2.11, equation (179) (p. 141).
Catalogue: rt-con-pf-functor-t-graded-1-dimensional-spaces-via. -/
def subquotientPfaffianRelations :
    Submodule k (CliffordAlgebra (T.subquotientQuadraticForm Λ)) :=
  (T.minus.comap (T.form.form.orthogonal Λ).subtype).map (ι (T.subquotientQuadraticForm Λ)) * ⊤ ⊔
    ⊤ * (T.plus.comap (T.form.form.orthogonal Λ).subtype).map (ι (T.subquotientQuadraticForm Λ))

/-- The map (179) `Pf(Ṽ; L̃₊, L̃₋)^* → Pf(V; L₊, L₋)^*` induced by `Cl(Λ^⊥) → Cl(V)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 4.2.11, equation (179) (p. 141).
Catalogue: rt-con-pf-functor-t-graded-1-dimensional-spaces-via. -/
def subquotientPfaffianDualMap :
    (CliffordAlgebra (T.subquotientQuadraticForm Λ) ⧸ T.subquotientPfaffianRelations Λ) →ₗ[k]
      T.PfaffianDual :=
  (T.subquotientPfaffianRelations Λ).mapQ T.pfaffianRelations
    (CliffordAlgebra.map ⟨(T.form.form.orthogonal Λ).subtype, fun _ => rfl⟩).toLinearMap <| by
    refine sup_le (Submodule.mul_le.2 ?_) (Submodule.mul_le.2 ?_)
    · rintro _ ⟨v, hv, rfl⟩ n -
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul, map_apply_ι]
      exact Submodule.mem_sup_left
        (Submodule.mul_mem_mul (Submodule.mem_map_of_mem (show (v : V) ∈ T.minus from hv))
          Submodule.mem_top)
    · rintro m - _ ⟨v, hv, rfl⟩
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul, map_apply_ι]
      exact Submodule.mem_sup_right
        (Submodule.mul_mem_mul Submodule.mem_top
          (Submodule.mem_map_of_mem (show (v : V) ∈ T.plus from hv)))

/-- `H¹` of the subquotient complex `L₋ ∩ Λ^⊥ → Λ^⊥/L₊`: `Λ^⊥/((L₊ + L₋) ∩ Λ^⊥)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 4.2.11, unnumbered (p. 141).
Catalogue: rt-con-det-functor-t-1i. -/
abbrev SubquotientH1 : Type v :=
  ↥(T.form.form.orthogonal Λ) ⧸ (T.plus ⊔ T.minus).comap (T.form.form.orthogonal Λ).subtype

/-- The map `H¹(Ṽ) → H¹(V) = V/(L₊ + L₋)` induced by `Λ^⊥ ⊆ V`
(on `H⁰ = L₊ ∩ L₋` the identity).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 4.2.11, unnumbered (p. 141).
Catalogue: rt-con-det-functor-t-1i. -/
def subquotientH1Map : T.SubquotientH1 Λ →ₗ[k] V ⧸ (T.plus ⊔ T.minus) :=
  Submodule.mapQ _ _ (T.form.form.orthogonal Λ).subtype le_rfl

/-- `det(Ṽ; L̃₊, L̃₋) = det(L₊ ∩ L₋) ⊗ (det H¹(Ṽ))^*`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 4.2.11, unnumbered (p. 141).
Catalogue: rt-con-det-functor-t-1i. -/
abbrev SubquotientDet : Type _ :=
  ⋀[k]^(finrank k ↥(T.plus ⊓ T.minus)) ↥(T.plus ⊓ T.minus) ⊗[k]
    Dual k (⋀[k]^(finrank k (T.SubquotientH1 Λ)) (T.SubquotientH1 Λ))

/-- The isomorphism `det(Ṽ; L̃₊, L̃₋) → det(V; L₊, L₋)` of `det : 𝒯 → 1I` at a subquotient whose
inclusion of complexes is a quasi-isomorphism (`H¹` map bijective): `id ⊗ (det H¹(g)⁻¹)^*`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 4.2.11, unnumbered (p. 141).
Catalogue: rt-con-det-functor-t-1i. -/
def subquotientDetMap (h : Function.Bijective (T.subquotientH1Map Λ)) :
    T.SubquotientDet Λ →ₗ[k] T.Det :=
  TensorProduct.map LinearMap.id
    (Dual.transpose (LinearEquiv.ofBijective _ h).symm.topExteriorPower)

end TateLagrangianTriple

namespace TateOrthogonalForm
variable {k V} (Q : TateOrthogonalForm k V)

/-- `V` is *of even type* if it has a Lagrangian c-lattice.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, 4.3.2, unnumbered (p. 150).
Catalogue: rt-def-tate-space-even-type-group-o. -/
def IsEvenType : Prop := ∃ L : Submodule k V, Q.IsLagrangianLattice L

/-- `O(V)`: the topological automorphisms of `V` preserving the form.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, 4.3.2, unnumbered (p. 150).
Catalogue: rt-def-tate-space-even-type-group-o. -/
def orthogonalGroup : Subgroup (V ≃L[k] V) where
  carrier := {g | ∀ v w, Q.form (g v) (g w) = Q.form v w}
  mul_mem' {g h} hg hh v w := (hg (h v) (h w)).trans (hh v w)
  one_mem' _ _ := rfl
  inv_mem' {g} hg v w := by
    have := hg (g.symm v) (g.symm w)
    rw [g.apply_symm_apply, g.apply_symm_apply] at this
    exact this.symm

/-- `Lagr(V)` on `k`-points: the Lagrangian c-lattices of `V`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, §4.3.2, unnumbered (p. 151).
Catalogue: rt-con-ind-scheme-lagrangian-c-lattices-lagr. -/
def lagrangianLattices : Set (Submodule k V) := {L | Q.IsLagrangianLattice L}

/-- The piece `Lagr(Λ^⊥/Λ) ⊆ Lagr(V)` of the colimit presentation at an isotropic c-lattice `Λ`,
on `k`-points: the Lagrangian c-lattices `L ⊇ Λ` (then `Λ ⊆ L ⊆ Λ^⊥`, `L ↦ L/Λ`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, §4.3.2, unnumbered (p. 151).
Catalogue: rt-con-ind-scheme-lagrangian-c-lattices-lagr. -/
def lagrangianLatticesAt (Λ : Submodule k V) : Set (Submodule k V) :=
  {L | Q.IsLagrangianLattice L ∧ Λ ≤ L}

/-- The quadratic space `Λ^⊥/Λ` of an isotropic c-lattice `Λ` (presented as `Λ^⊥/(Λ ∩ Λ^⊥)`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, §4.3.2, unnumbered (p. 151).
Catalogue: rt-con-ind-scheme-lagrangian-c-lattices-lagr. -/
abbrev SubquotientSpace (Λ : Submodule k V) : Type v :=
  ↥(Q.form.orthogonal Λ) ⧸ Λ.comap (Q.form.orthogonal Λ).subtype

/-- The form `(x̄, ȳ) = (x, y)` induced on `Λ^⊥/Λ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, §4.3.2, unnumbered (p. 151).
Catalogue: rt-con-ind-scheme-lagrangian-c-lattices-lagr. -/
def subquotientForm (Λ : Submodule k V) : LinearMap.BilinForm k (Q.SubquotientSpace Λ) :=
  (Q.form.compl₁₂ (Q.form.orthogonal Λ).subtype (Q.form.orthogonal Λ).subtype).liftQ₂ _ _
    (fun y hy => LinearMap.ext fun x => LinearMap.BilinForm.mem_orthogonal_iff.1 x.2 _ hy)
    (fun y hy => LinearMap.ext fun x => by
      show Q.form x y = 0
      rw [← Q.isSymm.eq]
      exact LinearMap.BilinForm.mem_orthogonal_iff.1 x.2 _ hy)

/-- `Lagr(Λ^⊥/Λ)(R)`, the `R`-points of the Lagrangian Grassmannian of `Λ^⊥/Λ`: the direct
summands `N` of `R ⊗ (Λ^⊥/Λ)` with `N^⊥ = N` for the base-changed form.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, §4.3.2, unnumbered (p. 151).
Catalogue: rt-con-ind-scheme-lagrangian-c-lattices-lagr. -/
def subquotientLagrangianPoints (Λ : Submodule k V) (R : CommAlgCat.{u} k) :
    Set (Submodule R (R ⊗[k] Q.SubquotientSpace Λ)) :=
  {N | ((Q.subquotientForm Λ).baseChange R).orthogonal N = N ∧
    ∃ N' : Submodule R (R ⊗[k] Q.SubquotientSpace Λ), IsCompl N N'}

variable (M : Type w) [AddCommGroup M] [Module k M]
  [Module (CliffordAlgebra (LinearMap.BilinMap.toQuadraticMap Q.form)) M]

/-- `Õ(V) = {(g, φ) | g ∈ O(V), φ ∈ Aut_k(M), φ(v m) = g(v) φ(m)}` for a `Cl(V)`-module `M` (in
the source irreducible, `ℤ/2`-graded and discrete), the central extension (191) of `O(V)`; the
`k`-structure of `M` is that through `k → Cl(V)`, so `Aut_k(M)` and the central `k^×` are BD's.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, 4.3.2, equation (191) (p. 150).
Catalogue: rt-con-canonical-central-extension-0-c-o-o-0. -/
def centralExtension
    [IsScalarTower k (CliffordAlgebra (LinearMap.BilinMap.toQuadraticMap Q.form)) M] :
    Subgroup (Q.orthogonalGroup × (M ≃ₗ[k] M)) where
  carrier := {p | ∀ (v : V) (m : M), p.2 (ι (LinearMap.BilinMap.toQuadraticMap Q.form) v • m) =
    ι (LinearMap.BilinMap.toQuadraticMap Q.form) (p.1.1 v) • p.2 m}
  mul_mem' {p q} hp hq v m := by
    show p.2 (q.2 (ι (LinearMap.BilinMap.toQuadraticMap Q.form) v • m)) =
      ι (LinearMap.BilinMap.toQuadraticMap Q.form) (p.1.1 (q.1.1 v)) • p.2 (q.2 m)
    rw [hq v m, hp (q.1.1 v) (q.2 m)]
  one_mem' _ _ := rfl
  inv_mem' {p} hp v m := by
    show p.2.symm (ι (LinearMap.BilinMap.toQuadraticMap Q.form) v • m) =
      ι (LinearMap.BilinMap.toQuadraticMap Q.form) (p.1.1.symm v) • p.2.symm m
    apply p.2.injective
    rw [hp (p.1.1.symm v) (p.2.symm m), LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

end TateOrthogonalForm

end Module

namespace QuadraticForm.LagrangianTriple
variable {k : Type u} [Field k] {V V' : Type v} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']

/-- `det(g) : det(T) → det(T')` for an isomorphism of triples `g`:
`det(g|L₊) ⊗ det(g|L₋) ⊗ (det g⁻¹)^*`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 4.2.16, unnumbered (p. 148).
Catalogue: rt-con-construction-pf-tensor-pf-det-characteristic-2-via-w-h-w-h. -/
def detMap (T : LagrangianTriple k V) (T' : LagrangianTriple k V') (g : V ≃ₗ[k] V')
    (hp : T.plus.map (g : V →ₗ[k] V') = T'.plus) (hm : T.minus.map (g : V →ₗ[k] V') = T'.minus) :
    T.Det →ₗ[k] T'.Det :=
  TensorProduct.map (TensorProduct.map
    ((g.submoduleMap T.plus).trans (LinearEquiv.ofEq _ _ hp)).topExteriorPower
    ((g.submoduleMap T.minus).trans (LinearEquiv.ofEq _ _ hm)).topExteriorPower)
    (Dual.transpose g.symm.topExteriorPower)

variable (k) in
/-- The isomorphism `Pf ⊗ Pf⁻ → det` in characteristic `2` (where `V⁻ = V`), as BD obtain it from
(183) for the two inequivalent forms `W = H`, `H'`: for every Lagrangian triple an isomorphism
`Pf(V; L₊, L₋)^{⊗ 2} ≅ det(V; L₊, L₋)`, natural in isomorphisms of triples.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 4.2.16, unnumbered (p. 148).
Catalogue: rt-con-construction-pf-tensor-pf-det-characteristic-2-via-w-h-w-h. -/
structure PfaffianSquareIso [CharP k 2] where
  /-- The isomorphism `Pf ⊗ Pf ≅ det` at each triple. -/
  iso : ∀ (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (T : LagrangianTriple k V), T.Pfaffian ⊗[k] T.Pfaffian ≃ₗ[k] T.Det
  natural : ∀ (V V' : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup V'] [Module k V'] [FiniteDimensional k V'] (T : LagrangianTriple k V)
    (T' : LagrangianTriple k V') (g : T.form.IsometryEquiv T'.form)
    (hp : T.plus.map (g.toLinearEquiv : V →ₗ[k] V') = T'.plus)
    (hm : T.minus.map (g.toLinearEquiv : V →ₗ[k] V') = T'.minus),
    (iso V' T').toLinearMap ∘ₗ TensorProduct.map (T.pfaffianMap T' g hp hm)
      (T.pfaffianMap T' g hp hm) = T.detMap T' g.toLinearEquiv hp hm ∘ₗ (iso V T).toLinearMap

end QuadraticForm.LagrangianTriple

variable {A : Type u} [CommRing A] in
/-- An *ind-scheme in the broad sense* over `A`: a functor on `A`-algebras which is a filtered
colimit of quasi-compact `A`-schemes `X_j`, each through its functor of points
`R ↦ Hom_{Spec A}(Spec R, X_j)` (`AlgebraicGeometry.algSpec`, then `yoneda`), the transition maps
arbitrary (not necessarily closed embeddings; BD 7.11.1 with that condition dropped); e.g.
`F_M = lim F_{M_i}` for a flat `M = lim M_i`, and any quasi-compact scheme such as `ℙ¹_A`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, p. 324, Remark after Proposition 7.12.14, unnumbered (p. 324).
Catalogue: rt-def-ind-scheme-broad-sense. -/
def CategoryTheory.Functor.IsBroadIndScheme (F : CommAlgCat.{u} A ⥤ Type u) : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
    (D : J ⥤ Over (AlgebraicGeometry.Spec (CommRingCat.of A)))
    (_ : ∀ j, CompactSpace (D.obj j).left)
    (c : Limits.Cocone (D ⋙ yoneda ⋙
      (Functor.whiskeringLeft _ _ _).obj (AlgebraicGeometry.algSpec (CommRingCat.of A)).rightOp)),
    Nonempty (Limits.IsColimit c) ∧ Nonempty (c.pt ≅ F)

end
