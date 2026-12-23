import Canon.AlgebraicGeometry.Group.FiniteFlat.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import Mathlib.Topology.Instances.ZMod

universe u v w

open CategoryTheory

noncomputable section

namespace TopRep

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- The (modified) Euler–Poincaré characteristic `χ(G, M) = [H⁰(G,M)]·[H²(G,M)] / [H¹(G,M)]` of a
topological representation, continuous cochain cohomology, orders by `Nat.card`.
See more: milne-adt, §5, unnumbered, p.67 (pdf p.75), prose.
Catalogue: nt-def-euler-characteristic-euler-poincar-characteristic-of-galois. -/
def eulerPoincareCharacteristic (M : TopRep.{max v w} k G) : ℚ :=
  (Nat.card (continuousCohomology 0 M) * Nat.card (continuousCohomology 2 M) : ℚ) /
    Nat.card (continuousCohomology 1 M)

/-- Tate's defect `φ(M) = χ(G, M) / ∏_{v ∈ ι} ([H⁰(D_v, M)] / |[M]|_v)`, where `ι` indexes the
archimedean places, `D v →ₜ* G` their decomposition groups and `|[M]|_v = [M]^{deg v}` with
`deg v = [K_v : ℝ]`. Tate's global formula (Theorem 5.1) says `φ(M) = 1` for `G = G_S`.
See more: milne-adt, p.68 (pdf p.76), prose.
Catalogue: nt-def-defect-function-m-for-tate-s-euler-characteristic-formula. -/
def tateDefect {ι : Type*} [Fintype ι] (deg : ι → ℕ) (D : ι → Type v) [∀ v, Group (D v)]
    [∀ v, TopologicalSpace (D v)] [∀ v, IsTopologicalGroup (D v)] (i : ∀ v, D v →ₜ* G)
    (M : TopRep.{max v w} k G) : ℚ :=
  M.eulerPoincareCharacteristic * ∏ v, ((Nat.card M : ℚ) ^ deg v /
    Nat.card (continuousCohomology 0 (res (i v : D v →* G) M)))

end TopRep

namespace FDRep

/-- The Grothendieck group `R_k(G)` of finite-dimensional `k[G]`-modules (for `k = F_p`: finite
`F_p[G]`-modules): free abelian on objects, modulo `[B] - [A] - [C]` for `A → B → C` short exact.
See more: milne-adt, p.70 (pdf p.78), prose.
Catalogue: nt-def-alternating-sum-homomorphism-0-on-the-grothendieck-group-of. -/
abbrev GrothendieckGroup (k : Type u) (G : Type v) [Field k] [Monoid G] : Type _ :=
  FreeAbelianGroup (FDRep k G) ⧸ AddSubgroup.closure {x | ∃ S : ShortComplex (FDRep k G),
    S.ShortExact ∧ x = .of S.X₂ - .of S.X₁ - .of S.X₃}

/-- The class `[M] ∈ R_k(G)` of a finite-dimensional `k[G]`-module.
See more: milne-adt, p.70 (pdf p.78), prose.
Catalogue: nt-def-alternating-sum-homomorphism-0-on-the-grothendieck-group-of. -/
abbrev GrothendieckGroup.of {k : Type u} {G : Type v} [Field k] [Monoid G] (M : FDRep k G) :
    GrothendieckGroup k G :=
  QuotientAddGroup.mk (FreeAbelianGroup.of M)

variable {p : ℕ} {G : Type v} [Monoid G]

/-- An `F_p[G]`-module `M` as a discrete topological representation of `Δ` with trivial action
(the restriction to `Δ = Gal(K_S/L)` of a `G_S`-module split by `L`).
See more: milne-adt, p.70 (pdf p.78), prose.
Catalogue: nt-def-alternating-sum-homomorphism-0-on-the-grothendieck-group-of. -/
abbrev trivialTopRep (M : FDRep (ZMod p) G) (Δ : Type) [Group Δ] : TopRep (ZMod p) Δ :=
  letI : TopologicalSpace M := ⊥
  haveI : DiscreteTopology M := ⟨rfl⟩
  haveI : ContinuousSMul (ZMod p) M := ⟨continuous_of_discreteTopology⟩
  TopRep.of (ContRepresentation.trivial (ZMod p) Δ M)

end FDRep

attribute [local instance] TopRep.hV1 TopRep.hV2 TopRep.hV3 TopRep.hV4 TopRep.hV5

namespace FDRep

/-- The alternating-sum homomorphism `ψ₀ : R_{F_p}(G) → R_{F_p}(G)`, `G = Γ/Δ`,
`[M] ↦ [H⁰(Δ,M)] - [H¹(Δ,M)] + [H²(Δ,M)]`: the `F_p[G]`-modules `coh r M`, identified with the
continuous cohomology of `Δ` acting trivially on `M` so that `γ ∈ Γ` acts by
`c ↦ ρ_M(γ) ∘ c ∘ (δ ↦ γ⁻¹δγ)`, and the additive endomorphism with that value on classes.
See more: milne-adt, p.70 (pdf p.78), prose.
Catalogue: nt-def-alternating-sum-homomorphism-0-on-the-grothendieck-group-of. -/
structure AlternatingCohomologyHom (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (Δ : Subgroup Γ) [Δ.Normal] where
  /-- `H^r(Δ, M)` with its `Γ/Δ`-action, `r = 0, 1, 2`. -/
  coh : Fin 3 → FDRep (ZMod p) (Γ ⧸ Δ) → FDRep (ZMod p) (Γ ⧸ Δ)
  /-- The identification with continuous cohomology of `Δ`. -/
  cohEquiv (r : Fin 3) (M : FDRep (ZMod p) (Γ ⧸ Δ)) :
    coh r M ≃ₗ[ZMod p] continuousCohomology r (M.trivialTopRep Δ)
  /-- `γ` acts on cohomology by `δ ↦ γ⁻¹δγ` on `Δ` and by `f = ρ_M(γ)` on `M`. -/
  cohEquiv_ρ (r : Fin 3) (M : FDRep (ZMod p) (Γ ⧸ Δ)) (γ : Γ)
    (f : TopRep.res (MulAut.conjNormal γ⁻¹).toMonoidHom (M.trivialTopRep Δ) ⟶ M.trivialTopRep Δ)
    (hf : ∀ m, f.hom m = M.ρ (γ : Γ ⧸ Δ) m) (x : coh r M) :
    cohEquiv r M ((coh r M).ρ (γ : Γ ⧸ Δ) x) = (ContinuousCohomology.map
      ⟨(MulAut.conjNormal γ⁻¹).toMonoidHom,
        continuous_induced_rng.2 (((continuous_const : Continuous fun _ : Δ => γ⁻¹).mul
          continuous_subtype_val).mul (continuous_const : Continuous fun _ : Δ => γ⁻¹⁻¹))⟩
      f r).hom (cohEquiv r M x)
  /-- The homomorphism `ψ₀`. -/
  toHom : FDRep.GrothendieckGroup (ZMod p) (Γ ⧸ Δ) →+ FDRep.GrothendieckGroup (ZMod p) (Γ ⧸ Δ)
  /-- The value of `ψ₀` on a class: `ψ₀[M] = [H⁰(Δ,M)] - [H¹(Δ,M)] + [H²(Δ,M)]`. -/
  toHom_of (M : FDRep (ZMod p) (Γ ⧸ Δ)) :
    toHom (FDRep.GrothendieckGroup.of M) = FDRep.GrothendieckGroup.of (coh 0 M) -
      FDRep.GrothendieckGroup.of (coh 1 M) + FDRep.GrothendieckGroup.of (coh 2 M)

end FDRep

namespace AlgebraicGeometry.GroupScheme

open Polynomial

/-- The Oort–Tate group schemes `N_{a,b}` of order `p` over `Spec R`, `a, b ∈ R`, `ab = p`: a family
of commutative group schemes, each finite flat of order `p` with coordinate ring
`R[X]/(X^p - aX)`, with `N_{a,b} ≅ N_{a',b'}` iff `(a',b') = (u^{p-1}a, u^{1-p}b)` for a unit
`u`, and every finite flat group scheme of order `p` some `N_{a,b}` (Oort–Tate; `R` local).
See more: milne-adt, Examples (§1, unnumbered, p. 244).
Catalogue: nt-con-oort-tate-classification-of-group-schemes-of-order-p. -/
structure OortTateFamily (R : Type u) [CommRing R] (p : ℕ) where
  /-- The group scheme `N_{a,b}`. -/
  group (a b : R) (hab : a * b = p) : CommGrp (Over (Spec (.of R)))
  /-- `N_{a,b}` is finite flat of order `p`. -/
  isFiniteFlatOfOrder (a b : R) (hab : a * b = p) : IsFiniteFlatOfOrder (group a b hab).X p
  /-- The underlying `R`-scheme of `N_{a,b}` is `Spec R[X]/(X^p - aX)`. -/
  coordinateRing (a b : R) (hab : a * b = p) : Nonempty ((group a b hab).X ≅ Over.mk
    (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot (X ^ p - C a * X : R[X]))))))
  /-- `N_{a,b} ≅ N_{a',b'}` iff `(a',b') = (u^{p-1}a, u^{1-p}b)` for a unit `u`. -/
  iso_iff (a b a' b' : R) (hab : a * b = p) (hab' : a' * b' = p) :
    Nonempty (group a b hab ≅ group a' b' hab') ↔
      ∃ u : Rˣ, a' = (u : R) ^ (p - 1) * a ∧ b' = ((u⁻¹ : Rˣ) : R) ^ (p - 1) * b
  /-- Every finite flat commutative group scheme of order `p` is some `N_{a,b}`. -/
  exists_iso (N : CommGrp (Over (Spec (.of R)))) (hN : IsFiniteFlatOfOrder N.X p) :
    ∃ (a b : R) (hab : a * b = p), Nonempty (N ≅ group a b hab)

/-- A group scheme `N` over `Spec R` *splits generically* if its generic fibre `N_K`, `K` the
fraction field, is the constant group `ℤ/pℤ` (a constant-group structure for `ℤ/pℤ` on `N_K`).
For `N = N_{a,b}` this holds iff `a` is nonzero and satisfies a `(p-1)`-th power condition
relative to `R` (see the source for the precise statement).
See more: Milne, Arithmetic duality theorems, Examples (§1, unnumbered, p. 244-245).
Catalogue: nt-def-generically-split-group-scheme-of-order-p. -/
def IsGenericallySplit {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] (p : ℕ) [NeZero p] (N : CommGrp (Over (Spec (.of R)))) : Prop :=
  Nonempty (ConstantStructure ((Over.pullback (Spec.map (CommRingCat.ofHom
    (algebraMap R K)))).mapCommGrp.obj N).X (Multiplicative (ZMod p)))

end AlgebraicGeometry.GroupScheme
