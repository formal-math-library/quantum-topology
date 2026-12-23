import Canon.Lemmas.QuantumTorus.Mutation
import Canon.Lemmas.QuantumTorus.DilogTwist
import Canon.Lemmas.RingTheory.OreFractionField

/-!
# Quantum mutation as an automorphism of a skew field of fractions

Let `T` be an Ore domain over a commutative ring `K` with a twisted basis `b` indexed by a
lattice `L`: `b u * b w = c u w • b (u + w)`, `b 0 = 1` (a quantum torus, or a subalgebra of a
quantum torus spanned by a sublattice). Let `D = OreLocalization T⁰ T` be its skew field of
fractions. Fix `v : L`, a unit `q` of `K` and `s : L →+ ℤ` with `s v = 0` and
`b k * b v = q ^ (2 * s k) • (b v * b k)` for all `k`, and assume some additive functional on `L`
is positive on `v`. Then there is an automorphism of the algebra `D` with

`b k ↦ F_(s k) (b v) * b k` for all `k`,

where `F_s` is the finite dilogarithm ratio `Skein.dilogRatio q`. The parameter `q` is independent
of the structure constants of `T`: the coordinate change of Chekhov and Fock for a diagonal
exchange is the case of the quantum torus with parameter `q`, and the square root coordinate
change of Hiatt is the case of the balanced subalgebra of the quantum torus with parameter `ω`,
`q = ω ^ 4`.

## Main definitions and results

* `TwistedBasis.mutationAlgHom`: the algebra endomorphism of `D`.
* `TwistedBasis.mutationAlgHom_basis`: its values on the basis.
* `TwistedBasis.mutationEquiv`: the automorphism of `D`.
-/

open scoped nonZeroDivisors

namespace TwistedBasis

variable {K T L : Type*} [CommRing K] [Ring T] [Algebra K T] [AddCommGroup L]
  [Nontrivial T] [NoZeroDivisors T] [OreLocalization.OreSet T⁰]

/-- No factor `1 + q ^ (2 a + 1) • b v` vanishes in the skew field of fractions when `v ≠ 0`. -/
theorem dilogFactor_numeratorAlgHom_ne_zero (b : Module.Basis L K T) (h1 : b 0 = 1) (q : Kˣ)
    {v : L} (hv : v ≠ 0) (a : ℤ) :
    Skein.dilogFactor q (OreLocalization.numeratorAlgHom K T (b v)) a ≠ 0 :=
  dilogFactor_ne_zero b h1 OreLocalization.numeratorAlgHom_injective q hv a

section Mutation

variable (b : Module.Basis L K T) (c : L → L → K) (hc : ∀ u w, b u * b w = c u w • b (u + w))
  (h1 : b 0 = 1) (q : Kˣ) (v : L) (s : L →+ ℤ)
  (hs : ∀ k, b k * b v = ((q ^ (2 * s k) : Kˣ) : K) • (b v * b k))

/-- The mutation in the direction `v ≠ 0`, extended to the skew field of fractions: the algebra
endomorphism sending `b k` to `F_(s k) (b v) * b k`. It exists when some additive functional
`ℓ` is positive on `v`. -/
noncomputable def mutationAlgHom (ℓ : L →+ ℤ) (hℓ : 0 < ℓ v) :
    OreLocalization T⁰ T →ₐ[K] OreLocalization T⁰ T :=
  OreLocalization.liftInjective
    (mutationHom b c hc h1 (OreLocalization.numeratorAlgHom K T) q v s hs
      (dilogFactor_numeratorAlgHom_ne_zero b h1 q
        (fun h => by rw [h, map_zero] at hℓ; exact lt_irrefl 0 hℓ)))
    (mutationHom_injective b c hc h1 (OreLocalization.numeratorAlgHom K T) q v s hs _
      OreLocalization.numeratorAlgHom_injective ℓ hℓ)

/-- The mutation sends `b k` to `F_(s k) (b v) * b k`. -/
theorem mutationAlgHom_basis (ℓ : L →+ ℤ) (hℓ : 0 < ℓ v) (k : L) :
    mutationAlgHom b c hc h1 q v s hs ℓ hℓ (OreLocalization.numeratorHom (b k)) =
      Skein.dilogRatio q (OreLocalization.numeratorHom (b v)) (s k) *
        OreLocalization.numeratorHom (b k) := by
  rw [mutationAlgHom, OreLocalization.liftInjective_numeratorHom, mutationHom_basis]
  rfl

/-- The mutation is injective. -/
theorem mutationAlgHom_injective (ℓ : L →+ ℤ) (hℓ : 0 < ℓ v) :
    Function.Injective (mutationAlgHom b c hc h1 q v s hs ℓ hℓ) :=
  OreLocalization.liftInjective_injective _ _

/-- When `s v = 0`, the mutation fixes `b v`. -/
theorem mutationAlgHom_basis_self (ℓ : L →+ ℤ) (hℓ : 0 < ℓ v) (hsv : s v = 0) :
    mutationAlgHom b c hc h1 q v s hs ℓ hℓ (OreLocalization.numeratorHom (b v)) =
      OreLocalization.numeratorHom (b v) := by
  rw [mutationAlgHom_basis, hsv, Skein.dilogRatio_zero, one_mul]

/-- When `s v = 0`, every basis vector is a value of the mutation. -/
theorem basis_mem_range_mutationAlgHom (ℓ : L →+ ℤ) (hℓ : 0 < ℓ v) (hsv : s v = 0) (k : L) :
    (OreLocalization.numeratorHom (b k) : OreLocalization T⁰ T) ∈
      (mutationAlgHom b c hc h1 q v s hs ℓ hℓ).range := by
  have hv : v ≠ 0 := fun h => by rw [h, map_zero] at hℓ; exact lt_irrefl 0 hℓ
  have hx := dilogFactor_numeratorAlgHom_ne_zero (K := K) b h1 q hv
  refine ⟨(Skein.dilogRatio q (OreLocalization.numeratorHom (b v)) (s k))⁻¹ *
    OreLocalization.numeratorHom (b k), ?_⟩
  have h2 : mutationAlgHom b c hc h1 q v s hs ℓ hℓ
      (Skein.dilogRatio q (OreLocalization.numeratorHom (b v)) (s k)) =
      Skein.dilogRatio q (OreLocalization.numeratorHom (b v)) (s k) := by
    rw [Skein.DilogTwist.map_ratio, mutationAlgHom_basis_self b c hc h1 q v s hs ℓ hℓ hsv]
  change mutationAlgHom b c hc h1 q v s hs ℓ hℓ _ = _
  rw [map_mul, map_inv₀, h2, mutationAlgHom_basis, inv_mul_cancel_left₀]
  exact Skein.dilogRatio_ne_zero hx _

/-- When `s v = 0`, the mutation is surjective. -/
theorem mutationAlgHom_surjective (ℓ : L →+ ℤ) (hℓ : 0 < ℓ v) (hsv : s v = 0) :
    Function.Surjective (mutationAlgHom b c hc h1 q v s hs ℓ hℓ) := by
  have hT : ∀ t : T, (OreLocalization.numeratorHom t : OreLocalization T⁰ T) ∈
      (mutationAlgHom b c hc h1 q v s hs ℓ hℓ).range := by
    intro t
    have hle : (⊤ : Submodule K T) ≤
        (Subalgebra.toSubmodule (mutationAlgHom b c hc h1 q v s hs ℓ hℓ).range).comap
          (OreLocalization.numeratorAlgHom K T).toLinearMap := by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact basis_mem_range_mutationAlgHom b c hc h1 q v s hs ℓ hℓ hsv k
    exact hle (Submodule.mem_top : t ∈ ⊤)
  intro d
  obtain ⟨r, u, -, rfl⟩ := OreLocalization.exists_eq_inv_mul d
  obtain ⟨yr, hyr⟩ := hT r
  obtain ⟨yu, hyu⟩ := hT u
  refine ⟨yu⁻¹ * yr, ?_⟩
  rw [map_mul, map_inv₀]
  exact congrArg₂ (fun a b => a⁻¹ * b) hyu hyr

/-- The mutation in the direction `(v, s)` with `s v = 0` as an automorphism of the skew field
of fractions. -/
noncomputable def mutationEquiv (ℓ : L →+ ℤ) (hℓ : 0 < ℓ v) (hsv : s v = 0) :
    OreLocalization T⁰ T ≃ₐ[K] OreLocalization T⁰ T :=
  AlgEquiv.ofBijective (mutationAlgHom b c hc h1 q v s hs ℓ hℓ)
    ⟨mutationAlgHom_injective b c hc h1 q v s hs ℓ hℓ,
      mutationAlgHom_surjective b c hc h1 q v s hs ℓ hℓ hsv⟩

/-- The automorphism `mutationEquiv` sends `b k` to `F_(s k) (b v) * b k`. -/
theorem mutationEquiv_basis (ℓ : L →+ ℤ) (hℓ : 0 < ℓ v) (hsv : s v = 0) (k : L) :
    mutationEquiv b c hc h1 q v s hs ℓ hℓ hsv (OreLocalization.numeratorHom (b k)) =
      Skein.dilogRatio q (OreLocalization.numeratorHom (b v)) (s k) *
        OreLocalization.numeratorHom (b k) :=
  mutationAlgHom_basis b c hc h1 q v s hs ℓ hℓ k

end Mutation

end TwistedBasis
