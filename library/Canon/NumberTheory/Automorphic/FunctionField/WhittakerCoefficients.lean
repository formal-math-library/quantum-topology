import Canon.NumberTheory.Automorphic.FunctionField.CuspForm
import Canon.NumberTheory.Automorphic.FunctionField.Unramified
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.GroupAction.Quotient

open Matrix Matrix.GeneralLinearGroup

noncomputable section

universe u

namespace Subgroup

/-- The coset-sum transform of FGKV Theorem 2.2 (Shalika, Piatetski-Shapiro): for `N ≤ Γ ≤ G` and
`W` left `N`-invariant, `φ(W)(g) = ∑_{γ ∈ N\Γ} W(γ g)`, a sum over the right cosets `N γ`
(`QuotientGroup.rightRel`), well defined by the invariance `hW`. It is a `finsum`: finite in the
source for `W` in the Whittaker space; for an infinite support `∑ᶠ` gives `0`, a value the
source never reaches.
See more: fgkv-geometric-whittaker, §2.3, prose, following Theorem 2.2.
Catalogue: rt-con-function-f. -/
def cosetSum {G E : Type*} [Group G] [AddCommMonoid E] {Γ : Subgroup G} (N : Subgroup Γ)
    (W : G → E) (hW : ∀ n ∈ N, ∀ g, W ((n : G) * g) = W g) (g : G) : E :=
  ∑ᶠ c : Quotient (QuotientGroup.rightRel N),
    c.lift (fun γ : Γ => W ((γ : G) * g)) fun a b h => by
      rw [← hW _ (QuotientGroup.rightRel_apply.1 h) ((a : G) * g)]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left]

end Subgroup

namespace MulAction

open scoped Classical in
/-- The `Ψ`-equivariant function supported on one orbit: for a group `N` acting on `X`, a
character `Ψ : N →* E` trivial on the stabiliser of `x`, and a value `c`, the function
`n • x ↦ Ψ(n) c` on the orbit `N • x` (well defined through `N • x ≃ N ⧸ Stab(x)`), and `0` off it
(the source's value, not a fallback). For `X = G/K`, `x = λ(π)K`, `c = q^{-(λ,ρ)}` it is `φ_λ`.
See more: fgkv-geometric-whittaker, §5.3, unnumbered (p. 20).
Catalogue: rt-con-basis-q-n. -/
def orbitFunction {N X E : Type*} [Group N] [MulAction N X] [MonoidWithZero E] (Ψ : N →* E)
    (x : X) (hΨ : ∀ n ∈ stabilizer N x, Ψ n = 1) (c : E) (y : X) : E :=
  if hy : y ∈ orbit N x then
    Quotient.liftOn' (orbitEquivQuotientStabilizer N x ⟨y, hy⟩) (fun n => Ψ n * c) fun a b h => by
      rw [← mul_inv_cancel_left a b, map_mul, hΨ _ (QuotientGroup.leftRel_apply.1 h), mul_one]
  else 0

end MulAction

namespace FunctionField

variable {k F : Type u} [Field k] [Field F] [Algebra k F] (E : Type u) [Field E] (n : ℕ)

/-- `f'_σ := φ(W_σ)` (FGKV §2.3): the coset sum `∑_{γ ∈ N_{n-1}(F)\GL_{n-1}(F)} W_σ(γ g)` of the
global Whittaker function `W_σ = ∏_x W_x` (`globalWhittaker`, `W_x = W_{σ(Fr_x),x}`) on
`GL_n(A)` (`GL^J_n` trivialised by a rational differential, as in `whittakerFunctions`).
`Γ = GL_{n-1}(F)`, embedded as `diag(γ, 1)`, is the subgroup of rational matrices whose last row
and last column are those of `1` (`hΓ`); `N = N_{n-1}(F)` its upper unitriangular elements (`hN`);
both pinned by membership, as the imports have no such subgroup. `hW` is the left
`N`-invariance of `W_σ` (from its `Ψ`-equivariance, `Ψ` trivial on rational points).
See more: fgkv-geometric-whittaker, §2.3, prose, following Theorem 2.2.
Catalogue: rt-con-function-f. -/
def cuspidalOfWhittaker (Γ : Subgroup (GL (Fin n) (AdeleRing k F)))
    (_hΓ : ∀ g, g ∈ Γ ↔ g ∈ rationalAdelicGL k F n ∧ ∀ i j : Fin n,
      ((i : ℕ) + 1 = n ∨ (j : ℕ) + 1 = n) →
        (g : Matrix (Fin n) (Fin n) (AdeleRing k F)) i j = (1 : Matrix (Fin n) (Fin n) _) i j)
    (N : Subgroup Γ) (_hN : ∀ u : Γ, u ∈ N ↔ IsUnitriangular (u : GL (Fin n) (AdeleRing k F)))
    (W : ∀ x : Place k F, GL (Fin n) x.Completion → E)
    (hW : ∀ u ∈ N, ∀ g, globalWhittaker E n W ((u : GL (Fin n) (AdeleRing k F)) * g) =
      globalWhittaker E n W g) :
    GL (Fin n) (AdeleRing k F) → E :=
  Subgroup.cosetSum N (globalWhittaker E n W) hW

variable {E' : Type*} [Field E'] {n}

/-- `φ_λ ∈ ℚ̄_ℓ(G/K)^{N,Ψ}` (FGKV §5.3) for `G = GL_n(K_x)`, `K = GL_n(O_x)`: the function on
`G(K_x)/G(O_x)` vanishing off the `N(K_x)`-orbit of `λ(ϖ)K`, `λ(ϖ) = diag(ϖ^{λ_1}, …, ϖ^{λ_n})`,
with `φ_λ(n λ(ϖ)K) = Ψ(n) q^{-(λ,ρ)}` (`MulAction.orbitFunction`). `λ ∈ ^LP^+` is a dominant
coweight `λ_1 ≥ … ≥ λ_n`; `ρ_i = (n + 1 - 2i)/2`, so `2(λ,ρ) = ∑_i λ_i (n - 1 - 2i)` (`i` from
`0`) and `q^{-(λ,ρ)} = q'^{-2(λ,ρ)}` for the chosen `q' = q_x^{1/2}` (`hq`). `N = N(K_x)` is
pinned by `hN`, `ϖ` is a uniformiser (`hϖ`), `hΨ` is `Ψ` trivial on `Stab_N(λ(ϖ)K)`.
See more: fgkv-geometric-whittaker, §5.3, unnumbered (p. 20).
Catalogue: rt-con-basis-q-n. -/
def whittakerBasisFunction (x : Place k F) (N : Subgroup (GL (Fin n) x.Completion))
    (_hN : ∀ u, u ∈ N ↔ IsUnitriangular u) (Ψ : N →* E') (ϖ : x.Completionˣ)
    (_hϖ : ∃ π : x.integers, x.IsUniformizer π ∧ (π : x.Completion) = ϖ)
    (μ : {μ : Fin n → ℤ // Antitone μ})
    (hΨ : ∀ u ∈ MulAction.stabilizer N
      (QuotientGroup.mk (s := x.integers.generalLinearGroup (Fin n))
        (Units.map (diagonalRingHom (Fin n) x.Completion).toMonoidHom
          (MulEquiv.piUnits.symm fun i => ϖ ^ μ.1 i))), Ψ u = 1)
    (q : E'ˣ) (_hq : (q : E') ^ 2 = x.residueCard) :
    GL (Fin n) x.Completion ⧸ x.integers.generalLinearGroup (Fin n) → E' :=
  MulAction.orbitFunction Ψ _ hΨ ((q ^ (-∑ i : Fin n, μ.1 i * ((n : ℤ) - 1 - 2 * ((i : ℕ) : ℤ))) :
    E'ˣ) : E')

end FunctionField
