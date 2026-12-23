import Canon.NumberTheory.ClassFieldTheory.Reciprocity.MaximalAbelianExtension
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.Instances.ZMod

noncomputable section

open NumberField ValuativeRel

namespace AlgebraicGeometry

open CategoryTheory

/-- The group scheme `μ_n` of `n`-th roots of unity over `Spec R`: the spectrum of the group Hopf
algebra `R[ℤ/nℤ] = R[X]/(X^n - 1)` (comultiplication `X ↦ X ⊗ X`), a group object of schemes over
`Spec R`. Its points in an `R`-algebra `A` are the `n`-th roots of unity `μ_n(A)` (Mathlib's
`rootsOfUnity n A`); over an algebraically closed field `k̄` its `k̄`-points are `μ_n(k̄)`. The
index `n = 0` gives `𝔾_m = Spec R[ℤ]`, matching `rootsOfUnity 0 A = Aˣ`.
See more: deligne-travaux-de-shimura, §0, unnumbered.
Catalogue: nt-not-group-of-n-th-roots-of-unity. -/
def rootsOfUnityScheme (R : CommRingCat) (n : ℕ) : Grp (Over (Spec R)) :=
  (hopfSpec R).obj (.op (CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod n)))))

end AlgebraicGeometry

/-- The profinite integers `Ẑ = lim_n ℤ/nℤ`: the subring of `∏_{n ≥ 1} ℤ/nℤ` of the families
`(x_n)` with `x_n ↦ x_d` under `ℤ/nℤ → ℤ/dℤ` whenever `d ∣ n`. With the subspace topology of the
product of the discrete `ℤ/nℤ` it is the profinite completion of `ℤ`; the source presents it as
`lim_n μ_n(k̄)` (see `rootsOfUnityLimit`).
See more: deligne-travaux-de-shimura, §0, unnumbered.
Catalogue: nt-con-profinite-completion-of. -/
def profiniteIntegers : Subring (∀ n : ℕ+, ZMod n) where
  carrier := {x | ∀ (d n : ℕ+) (h : (d : ℕ) ∣ n), ZMod.castHom h (ZMod d) (x n) = x d}
  mul_mem' {a b} ha hb d n h := by simp only [Pi.mul_apply, map_mul, ha d n h, hb d n h]
  one_mem' d n h := by simp only [Pi.one_apply, map_one]
  add_mem' {a b} ha hb d n h := by simp only [Pi.add_apply, map_add, ha d n h, hb d n h]
  zero_mem' d n h := by simp only [Pi.zero_apply, map_zero]
  neg_mem' {a} ha d n h := by simp only [Pi.neg_apply, map_neg, ha d n h]

/-- The projective limit `lim_n μ_n(M)` of the groups of `n`-th roots of unity in a commutative
monoid `M`, `n ≥ 1`, under the transition maps `μ_{nm}(M) → μ_n(M)`, `ζ ↦ ζ^m`: the families
`(ζ_n)` with `ζ_n ∈ μ_n(M)` and `ζ_{nm}^m = ζ_n`. For `M = k̄` algebraically closed of
characteristic `0` (e.g. `ℂ`, via `exp`) it is isomorphic to `Ẑ`; canonically it is `Ẑ(1)`.
See more: deligne-travaux-de-shimura, §0, unnumbered.
Catalogue: nt-con-profinite-completion-of. -/
def rootsOfUnityLimit (M : Type*) [CommMonoid M] : Subgroup (ℕ+ → Mˣ) where
  carrier := {x | (∀ n : ℕ+, x n ∈ rootsOfUnity n M) ∧ ∀ n m : ℕ+, x (n * m) ^ (m : ℕ) = x n}
  mul_mem' {a b} ha hb :=
    ⟨fun n => mul_mem (ha.1 n) (hb.1 n), fun n m => by
      simp only [Pi.mul_apply, mul_pow, ha.2 n m, hb.2 n m]⟩
  one_mem' := ⟨fun n => one_mem _, fun n m => by simp only [Pi.one_apply, one_pow]⟩
  inv_mem' {a} ha :=
    ⟨fun n => inv_mem (ha.1 n), fun n m => by simp only [Pi.inv_apply, inv_pow, ha.2 n m]⟩

namespace NumberField

/-- `Spl_{F/F⁺}`: the set of rational primes `q` such that every prime `v` of `F⁺` above `q`
splits completely in `F`, i.e. has `[F : F⁺]` primes of `F` above it. For the quadratic (CM)
extension `F / F⁺` of the source this says that `v` splits in `F`.
See more: caraiani-scholze-generic-part, p. 90, prose.
Catalogue: nt-not-set-of-rational-primes-split-in-f-relative-to-f. -/
def splitPrimes (Fp F : Type*) [Field Fp] [NumberField Fp] [Field F] [NumberField F]
    [Algebra Fp F] : Set ℕ :=
  {q | q.Prime ∧ ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 Fp), (q : 𝓞 Fp) ∈ v.asIdeal →
    (v.asIdeal.primesOver (𝓞 F)).ncard = Module.finrank (𝓞 Fp) (𝓞 F)}

end NumberField

/-- A matrix `A` over an algebraically closed field `k` is decomposed generic for `q` if its
eigenvalues `λ_1, …, λ_n` (the roots of the characteristic polynomial, with multiplicity) satisfy
`λ_a / λ_b ∉ {1, q}` for all `a ≠ b`: they are pairwise distinct and `λ_a ≠ q λ_b` for `a ≠ b`.
See more: caraiani-scholze-generic-part, Definition 6.2.1.
Catalogue: nt-def-decomposed-generic. -/
def Matrix.IsDecomposedGeneric {k : Type*} [Field k] [IsAlgClosed k] {n : Type*} [Fintype n]
    [DecidableEq n] (q : ℕ) (A : Matrix n n k) : Prop :=
  A.charpoly.roots.Nodup ∧
    ∀ x ∈ A.charpoly.roots, ∀ y ∈ A.charpoly.roots, x ≠ y → x ≠ (q : k) * y

/-- A representation `ρ : Gal(L̄/L) → GL_n(k)` of the absolute Galois group of a nonarchimedean
local field `L` (e.g. a `p`-adic field), `k` algebraically closed with the discrete topology (the
source: `k = F̄_ℓ`, `ℓ ≠ p`), is decomposed generic if it is continuous (open kernel), unramified
(trivial on the inertia subgroup), and for an arithmetic Frobenius `Frob` the eigenvalues of
`ρ(Frob)` satisfy `λ_a / λ_b ∉ {1, q}` for `a ≠ b`, `q` the cardinality of the residue field of `L`.
See more: caraiani-scholze-generic-part, Definition 6.2.1.
Catalogue: nt-def-decomposed-generic. -/
def IsNonarchimedeanLocalField.IsDecomposedGeneric (L : Type*) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] {k : Type*} [Field k] [IsAlgClosed k]
    {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Gal(AlgebraicClosure L/L) →* Matrix.GeneralLinearGroup n k) : Prop :=
  IsOpen (ρ.ker : Set Gal(AlgebraicClosure L/L)) ∧
    ∀ Q : Ideal (integralClosure 𝒪[L] (AlgebraicClosure L)), Q.IsMaximal →
      Q.inertia Gal(AlgebraicClosure L/L) ≤ ρ.ker ∧
        ∀ σ : Gal(AlgebraicClosure L/L), IsArithFrobAt 𝒪[L] σ Q →
          Matrix.IsDecomposedGeneric (Nat.card 𝓀[L]) (ρ σ : Matrix n n k)

end
