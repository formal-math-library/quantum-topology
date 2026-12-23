/-
The degree formula of Friedl and Vidussi fails for homomorphisms that are not surjective.
-/
import Canon.TwistedAlexander.Basic
import Canon.TwistedAlexander.Divisibility
import Canon.Algebra.LaurentBreadth
import Canon.Lemmas.TwistedAlexander.DirectSum
import Canon.Lemmas.TwistedAlexander.Space
import Canon.Lemmas.TwistedAlexander.IntegerHom
import Canon.Lemmas.LaurentPolynomial.BreadthMul
import Canon.Lemmas.LaurentPolynomial.Units
import Mathlib.Data.ZMod.Basic

/-!
# The index factor

Let `φ : π₁(N, x₀) → ℤ` be a non-trivial homomorphism.  If a homomorphism `α` of `π₁(N, x₀)` to
a finite group `G` has its image in a subgroup `H` of index `k`, the twisted Alexander
polynomial of `α` is the `k`-th power of the polynomial of `α` regarded as a homomorphism to
`H`.  So the degree formula `deg Δ^α = |G| n + (1 + b) div φ_α`, whatever the numbers `n` and
`b` are, cannot hold both for the trivial homomorphism to the trivial group and for the trivial
homomorphism to a group of order two: the second polynomial is the square of the first, and the
formula gives `2 n + (1 + b) div φ` instead of `2 n + 2 (1 + b) div φ`.

* `TwistedAlexanderB.isModuleOrder_leftRegular_iff_isOrderB_regularRep`: in
  degree one the twisted Alexander polynomials of a homomorphism `α` to a group are the orders
  of the first homology of the fundamental group with coefficients in the free module on `G`.
* `TwistedAlexanderB.not_forall_hom_exists_isMonic_breadth`: the degree formula does not hold
  for all homomorphisms to finite groups.
-/

open scoped LaurentPolynomial TensorProduct

namespace TwistedAlexanderB

variable {N : Type} [TopologicalSpace N] {x₀ : N}

/-- In degree one, the twisted Alexander polynomials of a pointed space for the action on
`R[G]` through a homomorphism `α` of its fundamental group to `G` are the orders of the first
homology of the fundamental group with coefficients in the free `R[t^{±1}]`-module on `G`, on
which an element `g` acts by `t^{φ(g)}` and by `α(g)`. -/
theorem isModuleOrder_leftRegular_iff_isOrderB_regularRep {R : Type} [CommRing R]
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) {G : Type} [Group G]
    (α : FundamentalGroup N x₀ →* G) (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ ((Representation.leftRegular R G).comp α) 1 Δ ↔
      Module.IsOrderB R[T;T⁻¹] (groupHomology (Rep.of (regularRep R φ α)) 1) Δ := by
  rw [isModuleOrder_iff_isGroupPolynomial φ _ le_rfl Δ]
  have e := homologyEquivRegular φ α
    (coefficientRep φ ((Representation.leftRegular R G).comp α))
    (fun g p v => coefficientRep_apply_tmul φ _ g p v) 1
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv e h,
    fun h => Module.IsOrderB.map_linearEquiv e.symm h⟩

/-- **The degree formula fails for homomorphisms that are not surjective.**  Let `φ` be a
non-trivial homomorphism of the fundamental group of a pointed space to the integers.  Whatever
the numbers `n` and `b` are, it is not true that for every homomorphism `α` to a finite group
`G` some twisted Alexander polynomial of degree one for `ℤ[G]` is monic of breadth
`|G| n + (1 + b) div φ_α`: the polynomial of the trivial homomorphism to a group of order two is
the square of the polynomial of the trivial homomorphism to the trivial group. -/
theorem not_forall_hom_exists_isMonic_breadth
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (hφ : φ ≠ 1) (n : ℕ∞) (b : ℕ) :
    ¬ ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G),
      ∃ Δ : ℤ[T;T⁻¹],
        IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧
        Δ.IsMonic ∧
        WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
          ((Nat.card G * n + ((1 + b) * (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) :
            WithBot ℕ∞) := by
  intro hall
  have := LaurentPolynomial.uniqueFactorizationMonoid ℤ
  let G₂ := Multiplicative (ZMod 2)
  let α₂ : FundamentalGroup N x₀ →* G₂ := 1
  have hH : ∀ g, α₂ g ∈ (⊥ : Subgroup G₂) := fun g => Subgroup.mem_bot.2 rfl
  let α₁ : FundamentalGroup N x₀ →* ↥(⊥ : Subgroup G₂) := α₂.codRestrict ⊥ hH
  obtain ⟨Δ₁, hΔ₁, hm₁, hb₁⟩ := hall ↥(⊥ : Subgroup G₂) α₁
  obtain ⟨Δ₂, hΔ₂, -, hb₂⟩ := hall G₂ α₂
  -- the two kernels are the whole group, and the divisibility is positive
  have hk₁ : α₁.ker = ⊤ := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_top, iff_true]
    exact Subsingleton.elim _ _
  have hk₂ : α₂.ker = ⊤ := by
    ext g
    simp [α₂]
  have hk : α₁.ker = α₂.ker := hk₁.trans hk₂.symm
  have hdiv : (φ.comp α₁.ker.subtype).divisibility = (φ.comp α₂.ker.subtype).divisibility := by
    rw [hk]
  have hne : φ.comp α₂.ker.subtype ≠ 1 := by
    intro h1
    refine hφ (MonoidHom.ext fun g => ?_)
    have hg : g ∈ α₂.ker := by rw [hk₂]; exact Subgroup.mem_top g
    exact congrArg (fun ψ => ψ ⟨g, hg⟩) h1
  have hpos : 0 < (φ.comp α₂.ker.subtype).divisibility := by
    unfold MonoidHom.divisibility
    rw [if_neg hne]
    exact sSup_rootSet_pos hne
  -- the polynomial of `α₂` is the square of the polynomial of `α₁`
  rw [isModuleOrder_leftRegular_iff_isOrderB_regularRep] at hΔ₁ hΔ₂
  have hsq := isOrder_regularRep_pow_index (⊥ : Subgroup G₂) φ α₂ hH 1 hΔ₁
  have hidx : (⊥ : Subgroup G₂).index = 2 := by
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  rw [hidx] at hsq
  have hΔ₁0 : Δ₁ ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm, -⟩ := hm₁
    rw [LaurentPolynomial.degree_zero] at hm
    exact WithBot.bot_ne_coe hm
  have hbr : Δ₂.breadth = Δ₁.breadth + Δ₁.breadth := by
    rw [LaurentPolynomial.breadth_congr_of_associated (hΔ₂.associated hsq),
      LaurentPolynomial.breadth_pow_two hΔ₁0]
  obtain ⟨c, hc⟩ : ∃ c : ℕ, Δ₁.breadth = c := by
    obtain ⟨r, s, -, -, -, -, hrs⟩ := LaurentPolynomial.exists_extremes_breadth hΔ₁0
    exact ⟨_, hrs⟩
  have hcard₁ : Nat.card ↥(⊥ : Subgroup G₂) = 1 := Nat.card_unique
  have hcard₂ : Nat.card G₂ = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  rw [hc, hcard₁, hdiv] at hb₁
  rw [hbr, hc, hcard₂] at hb₂
  set D := (φ.comp α₂.ker.subtype).divisibility with hD
  have hmap : ∀ t : ℕ, WithBot.map (Nat.cast : ℕ → ℕ∞) (t : WithBot ℕ) = ((t : ℕ∞) : WithBot ℕ∞) :=
    fun t => rfl
  have e₁ : ((c : ℕ) : ℕ∞) = 1 * n + (((1 + b) * D : ℕ) : ℕ∞) := by
    have h := hb₁
    rw [hmap] at h
    exact_mod_cast h
  have e₂ : ((c + c : ℕ) : ℕ∞) = 2 * n + (((1 + b) * D : ℕ) : ℕ∞) := by
    have h := hb₂
    rw [← Nat.cast_add, hmap] at h
    exact_mod_cast h
  rw [one_mul] at e₁
  have hn : n ≠ ⊤ := by
    rintro rfl
    rw [top_add] at e₁
    exact ENat.natCast_ne_top c e₁
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 hn
  have f₁ : c = m + (1 + b) * D := by exact_mod_cast e₁
  have f₂ : c + c = 2 * m + (1 + b) * D := by exact_mod_cast e₂
  have h3 : (1 + b) * D = 0 := by omega
  have h4 : 0 < (1 + b) * D := Nat.mul_pos (by omega) hpos
  omega

end TwistedAlexanderB
