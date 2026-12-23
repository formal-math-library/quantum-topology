import Canon.NumberTheory.LocalField.Inertia
import Canon.RepresentationTheory.Homological.GroupCohomology.Continuous
import Mathlib.FieldTheory.KrullTopology
import Mathlib.RingTheory.RootsOfUnity.Basic

universe u

noncomputable section

namespace Rep

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The `Gal(L/K)`-module `μ_n(L) = {ζ ∈ L^× | ζⁿ = 1}` of `n`-th roots of unity, written
additively, with `σ` acting as `ζ ↦ σ(ζ)`; for `L = ℚ̄`, `K = ℚ` the `G_ℚ`-module `μ_n(ℚ̄)`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.3, unnumbered, top of page 60.
Catalogue: nt-def-tate-twist-cartier-dual. -/
abbrev rootsOfUnity (n : ℕ) : Rep.{u} ℤ (L ≃ₐ[K] L) :=
  Rep.of (X := Additive (_root_.rootsOfUnity n L))
    { toFun := fun σ => (MonoidHom.toAdditive (restrictRootsOfUnity σ n)).toIntLinearMap
      map_one' := LinearMap.ext fun _ => rfl
      map_mul' := fun _ _ => LinearMap.ext fun _ => rfl }

/-- Auxiliary: `Hom(M, μ_n(L))` for any `n`, not tied to `M`: homomorphisms of abelian groups
`M → μ_n(L)` with `(σ φ)(m) = σ(φ(σ⁻¹ m))`. The source's `M*` is `Rep.cartierDualOf`, which asks
`nM = 0`; for `n = 1` this helper is `0` for every `M`.
See more: auxiliary; the printed notion is `Rep.cartierDualOf` (Darmon–Diamond–Taylor, Fermat's Last
Theorem, §2.3, unnumbered, top of page 60).
Catalogue: nt-def-tate-twist-cartier-dual. -/
abbrev cartierDual (n : ℕ) (M : Rep.{u} ℤ (L ≃ₐ[K] L)) : Rep.{u} ℤ (L ≃ₐ[K] L) :=
  (Rep.ihom M).obj (Rep.rootsOfUnity K L n)

/-- The Cartier (Tate) dual `M* = Hom(M, μ_n(L))` of a `Gal(L/K)`-module `M`, for `n` with
`nM = 0`: homomorphisms of abelian groups `M → μ_n(L)` with `(σ φ)(m) = σ(φ(σ⁻¹ m))`. The source
takes `L = ℚ̄`, `K = ℚ`, `M` finite and `n` an integer; here `n : ℕ`. Nothing is claimed here
about how the result depends on the choice of `n` with `nM = 0`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.3, unnumbered, top of page 60.
Catalogue: nt-def-tate-twist-cartier-dual. -/
abbrev cartierDualOf (n : ℕ) (M : Rep.{u} ℤ (L ≃ₐ[K] L)) (_hn : ∀ m : M, n • m = 0) :
    Rep.{u} ℤ (L ≃ₐ[K] L) :=
  cartierDual K L n M

/-- For `A : Rep ℤ G` a topological additive group, scalar multiplication by `c ∈ ℤ` through the
representation's own module structure `A.hV2` is continuous: it is `c`-fold addition
(`int_smul_eq_zsmul`, `continuous_zsmul`). Stated against `A.hV2`, not `AddCommGroup.toIntModule`,
so that the source's `ℤ`-modules `M` and `M*` meet the `[ContinuousConstSMul k M]` binder of
`ContinuousCohomology` with `[IsTopologicalAddGroup M]` alone.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.3, unnumbered, top of page 60 (the
`G_ℚ`-modules of §2.3 are abelian groups).
Catalogue: nt-def-local-conditions-selmer-group-datum. -/
instance instContinuousConstSMulInt {G : Type*} [Monoid G] (A : Rep ℤ G) [TopologicalSpace A]
    [IsTopologicalAddGroup A] :
    @ContinuousConstSMul ℤ A _ (@SMulZeroClass.toSMul ℤ A _ (@SMulWithZero.toSMulZeroClass ℤ A _ _
      (@MulActionWithZero.toSMulWithZero ℤ A _ _ (@Module.toMulActionWithZero ℤ A _ _ A.hV2)))) :=
  @ContinuousConstSMul.mk ℤ A _ (@SMulZeroClass.toSMul ℤ A _ (@SMulWithZero.toSMulZeroClass ℤ A _ _
      (@MulActionWithZero.toSMulWithZero ℤ A _ _ (@Module.toMulActionWithZero ℤ A _ _ A.hV2))))
    fun c => (continuous_zsmul c).congr fun x => (int_smul_eq_zsmul A.hV2 c x).symm

end Rep

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
  (hA : Continuous fun p : G × A => A.ρ p.1 p.2)

/-- The classes of `H¹_cont(G, M)` unramified with respect to a subgroup `I ⊂ G`: the kernel of
restriction `H¹(G, M) → H¹(I, M)`. For `G = G_v` and `I = I_v` this is the image of the inflation
`H¹(G_v/I_v, M^{I_v}) ↪ H¹(G_v, M)`, the source's unramified local condition.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.3, unnumbered, p. 60.
Catalogue: nt-def-local-conditions-selmer-group-datum. -/
def unramifiedClasses (I : Subgroup G) : Submodule k (inhomogeneousCohomology A hA 1) :=
  LinearMap.ker (restriction A hA I 1).hom

end ContinuousCohomology

namespace Rat

open ContinuousCohomology

variable {k : Type} [CommRing k] (M : Rep.{0} k Gal(AlgebraicClosure ℚ/ℚ)) [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul k M]
  (hM : Continuous fun x : Gal(AlgebraicClosure ℚ/ℚ) × M => M.ρ x.1 x.2)

/-- The unramified local condition `H¹(G_p/I_p, M^{I_p}) ⊂ H¹(G_p, M)` at a prime `p` (place
`ι : ℚ̄ → ℚ̄_p`): the classes whose restriction to the inertia group `I_p ⊂ G_p` vanishes.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.3, unnumbered, p. 60.
Catalogue: nt-def-local-conditions-selmer-group-datum. -/
def unramifiedCondition (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p) :
    Submodule k (inhomogeneousCohomology (Rep.res (decompositionGroup p ι).subtype M)
      (by exact hM.comp (continuous_subtype_val.prodMap continuous_id)) 1) :=
  unramifiedClasses _ _ ((inertiaGroup p ι).subgroupOf (decompositionGroup p ι))

/-- A collection of local conditions `L = {L_v}` for `M`: subgroups `L_v ⊂ H¹(G_v, M)` for every
place `v` of `ℚ` (the primes `p`, at the places `ι p`, and `∞`, at `j`) such that `L_p` is the
unramified condition `H¹(G_p/I_p, M^{I_p})` for all but finitely many `p`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.3, unnumbered, p. 60.
Catalogue: nt-def-local-conditions-selmer-group-datum. -/
structure LocalConditions (ι : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p)
    (j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) where
  /-- The condition `L_p ⊂ H¹(G_p, M)` at a prime `p`. -/
  atPrime (p : ℕ) [Fact p.Prime] : Submodule k (inhomogeneousCohomology
    (Rep.res (decompositionGroup p (ι p)).subtype M)
    (by exact hM.comp (continuous_subtype_val.prodMap continuous_id)) 1)
  /-- The condition `L_∞ ⊂ H¹(G_∞, M)` at the archimedean place. -/
  atInfinity : Submodule k (inhomogeneousCohomology
    (Rep.res (infiniteDecompositionGroup j).subtype M)
    (by exact hM.comp (continuous_subtype_val.prodMap continuous_id)) 1)
  /-- `L_p` is the unramified condition for all but finitely many primes `p`. -/
  finite_ne_unramified :
    {p : ℕ | ∃ _ : Fact p.Prime, atPrime p ≠ unramifiedCondition M hM p (ι p)}.Finite

namespace LocalConditions

variable {M hM} {ι : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p}
  {j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ}

variable (M hM ι j) in
/-- The everywhere-unramified collection: `L_p = H¹(G_p/I_p, M^{I_p})` at every prime and
`L_∞ = H¹(G_∞, M)` (`I_∞ = 1`, no condition at `∞`).
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.3, unnumbered, p. 60.
Catalogue: nt-def-local-conditions-selmer-group-datum. -/
def unramified : LocalConditions M hM ι j where
  atPrime p := unramifiedCondition M hM p (ι p)
  atInfinity := ⊤
  finite_ne_unramified := Set.finite_empty.subset fun _ ⟨_, h⟩ => h rfl

/-- The Selmer group `H¹_L(ℚ, M) ⊂ H¹(G_ℚ, M)` of a collection of local conditions `L`: the classes
`x` with `res_v x ∈ L_v` for every place `v` of `ℚ`, the primes and `∞`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.3, unnumbered (last paragraph of page 60).
Catalogue: nt-def-selmer-group. -/
def selmerGroup (L : LocalConditions M hM ι j) : Submodule k (inhomogeneousCohomology M hM 1) :=
  (⨅ (p : ℕ) (_ : Fact p.Prime),
      (L.atPrime p).comap (restriction M hM (decompositionGroup p (ι p)) 1).hom) ⊓
    L.atInfinity.comap (restriction M hM (infiniteDecompositionGroup j) 1).hom

end LocalConditions

end Rat
