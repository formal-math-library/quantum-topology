import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Mathlib.FieldTheory.Finite.Basic

noncomputable section

open HopfAlgebra

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N}

/-- The dominance order on coweights restricted to dominant `λ`: `λ ≤ μ` iff `⟨αᵢ, λ⟩ ≥ 0` for
every simple root `αᵢ` and `μ − λ` is a sum of simple coroots. For dominant `μ` these `λ` index the
`L⁺G`-orbits in the Schubert variety `Gr_{≤μ}`.
See more: zhu-intro-affine-grassmannians, §2.2, Example (iii).
Catalogue: rt-def-kisin-variety. -/
def IsDominantLE (b : P.Base) (lam mu : N) : Prop :=
  (∀ i ∈ b.support, 0 ≤ P.toLinearMap (P.root i) lam) ∧
    mu - lam ∈ AddSubmonoid.closure (P.coroot '' b.support)

end RootPairing.Base

namespace AlgebraicGeometry

/-- The Frobenius `φ : G(R((t))) → G(R((t)))` for an `𝔽_p`-algebra `R`, induced by the absolute
Frobenius `t ↦ t ^ p` of `𝔽_p[[t]]`: the `R`-linear substitution `Σ aᵢ tⁱ ↦ Σ aᵢ t^{ip}` on
`R((t))` (`HahnSeries.embDomainRingHom` along `n ↦ p * n`), which fixes the constants of `R`.
See more: zhu-intro-affine-grassmannians, §2.2, Example (iii).
Catalogue: rt-def-kisin-variety. -/
def LoopGroup.absoluteFrobenius (p : ℕ) [Fact p.Prime] (H : Type*) [CommRing H]
    [HopfAlgebra (ZMod p) H] (R : Type*) [CommRing R] [Algebra (ZMod p) R] :
    LoopGroup (ZMod p) H R →* LoopGroup (ZMod p) H R :=
  pointsMap (ZMod p) H
    { HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (p : ℤ))
        (show Function.Injective (AddMonoidHom.mulLeft (p : ℤ)) from
          mul_right_injective₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
        (fun a b =>
          show AddMonoidHom.mulLeft (p : ℤ) a ≤ AddMonoidHom.mulLeft (p : ℤ) b ↔ a ≤ b from
            mul_le_mul_iff_of_pos_left (by exact_mod_cast (Fact.out : p.Prime).pos)) with
      commutes' := fun r => by
        change HahnSeries.embDomainRingHom _ _ _ (algebraMap (ZMod p) (LaurentSeries R) r) = _
        rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
          HahnSeries.ofPowerSeries_C]
        exact HahnSeries.embDomainRingHom_C }

variable {k : Type*} [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N}

/-- The closed Schubert locus `(LG)_{≤μ}(K) = ⋃_{λ ≤ μ} G(K[[t]]) t^λ G(K[[t]]) ⊆ G(K((t)))`,
`λ` running over the dominant coweights below `μ` (`RootPairing.Base.IsDominantLE`), with `t^λ`
the point of the cocharacter `cochar λ` base-changed from `k` to `K`.
See more: zhu-intro-affine-grassmannians, §2.2, Example (iii).
Catalogue: rt-def-kisin-variety. -/
def LoopGroup.schubertLE (b : P.Base) (cochar : N → H →ₐc[k] LaurentPolynomial k) (mu : N)
    (K : Type*) [CommRing K] [Algebra k K] : Set (LoopGroup k H K) :=
  {g | ∃ lam, b.IsDominantLE lam mu ∧ ∃ a c : ArcGroup k H K,
    g = ArcGroup.toLoopGroup k H K a *
      LoopGroup.map k H (Algebra.ofId k K) (AffineGrassmannian.tPow k H (cochar lam)) *
      ArcGroup.toLoopGroup k H K c}

namespace AffineGrassmannian

/-- The Kisin variety `X(Φ, μ) ⊆ Gr`, `Φ = γφ` with `φ` induced by the absolute Frobenius
`t ↦ t ^ p` of `𝔽_p[[t]]` (`K`-linear on `K((t))`, `LoopGroup.absoluteFrobenius`) and
`γ ∈ G(𝔽_p((t)))`, on `K`-points for an algebraically closed field `K` over `𝔽_p`: the cosets
`g G(K[[t]])` with `g⁻¹ γ φ(g) ∈ (LG)_{≤μ}(K)`. The condition does not depend on the
representative `g`, since `φ` preserves `G(K[[t]])` and `(LG)_{≤μ}` is `G(K[[t]])`-bi-invariant.
See more: zhu-intro-affine-grassmannians, §2.2, Example (iii).
Catalogue: rt-def-kisin-variety. -/
def kisinVariety (p : ℕ) [Fact p.Prime] (H : Type*) [CommRing H] [HopfAlgebra (ZMod p) H]
    (b : P.Base) (cochar : N → H →ₐc[ZMod p] LaurentPolynomial (ZMod p))
    (γ : LoopGroup (ZMod p) H (ZMod p)) (mu : N) (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra (ZMod p) K] : Set (AffineGrassmannian (ZMod p) H K) :=
  {x | ∃ g : LoopGroup (ZMod p) H K, (QuotientGroup.mk g : AffineGrassmannian (ZMod p) H K) = x ∧
    g⁻¹ * LoopGroup.map (ZMod p) H (Algebra.ofId (ZMod p) K) γ *
      LoopGroup.absoluteFrobenius p H K g ∈ LoopGroup.schubertLE H b cochar mu K}

end AffineGrassmannian

end AlgebraicGeometry
