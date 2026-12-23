/-
Strong Kirby levels depend on the order of the root of unity alone.
-/
import Canon.Lemmas.QuantumInvariant.ClassicalLimitEval
import Canon.Lemmas.QuantumInvariant.StrongKirbyLevel
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Strong Kirby levels and Galois conjugation

The invariants of closed braids coloured by the Kirby colour are Laurent polynomials with integer
coefficients in `v ^ (1 / D)`.  Two primitive roots of unity of one order are roots of the same
integer polynomials, so the conditions on a strong Kirby level hold at one when they hold at the
other.

## Main results

* `QuantumInvariant.eval_eq_eval_iff_of_isPrimitiveRoot`: two integer Laurent polynomials agree at
  one primitive root of unity exactly when they agree at another of the same order.
* `WRT.Lie.IsStrongKirbyLevel.of_isPrimitiveRoot`: a conjugate of a strong Kirby level is one.
-/

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue

namespace QuantumInvariant

/-- An element of `ℤ[X, X⁻¹]` times a power of `X` is a polynomial with integer coefficients. -/
theorem exists_mul_X_pow_eq_of_mem_laurentRing {F : Type*} [Field F] {x : RatFunc F}
    (hx : x ∈ laurentRing F) : ∃ (m : ℕ) (P : Polynomial ℤ),
      x * (RatFunc.X : RatFunc F) ^ m =
        algebraMap (Polynomial F) (RatFunc F) (P.map (Int.castRingHom F)) := by
  induction hx using Subring.closure_induction with
  | mem y hy =>
    obtain ⟨n, -, rfl⟩ := hy
    obtain ⟨d, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact ⟨0, Polynomial.X ^ d, by simp⟩
    · exact ⟨d, 1, by simp [RatFunc.X_ne_zero]⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨0, 1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, P, hP⟩ := hx
    obtain ⟨b, Q, hQ⟩ := hy
    refine ⟨a + b, P * Polynomial.X ^ b + Q * Polynomial.X ^ a, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      map_add, map_mul, map_pow, RatFunc.algebraMap_X, ← hP, ← hQ]
    ring
  | neg x _ hx =>
    obtain ⟨a, P, hP⟩ := hx
    exact ⟨a, -P, by simp [← hP]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, P, hP⟩ := hx
    obtain ⟨b, Q, hQ⟩ := hy
    refine ⟨a + b, P * Q, ?_⟩
    simp only [Polynomial.map_mul, map_mul, ← hP, ← hQ]
    ring

/-- Two Laurent polynomials with integer coefficients agree at a primitive root of unity exactly
when they agree at any other of the same order. -/
theorem eval_eq_eval_iff_of_isPrimitiveRoot {n : ℕ} (hn : n ≠ 0) {ζ ζ' : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (hζ' : IsPrimitiveRoot ζ' n) {x y : RatFunc ℂ}
    (hx : x ∈ laurentRing ℂ) (hy : y ∈ laurentRing ℂ) :
    RatFunc.eval (RingHom.id ℂ) ζ x = RatFunc.eval (RingHom.id ℂ) ζ y ↔
      RatFunc.eval (RingHom.id ℂ) ζ' x = RatFunc.eval (RingHom.id ℂ) ζ' y := by
  suffices h : ∀ {η : ℂ}, IsPrimitiveRoot η n → ∀ m P,
      (x - y) * (RatFunc.X : RatFunc ℂ) ^ m =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.map (Int.castRingHom ℂ)) →
      (RatFunc.eval (RingHom.id ℂ) η x = RatFunc.eval (RingHom.id ℂ) η y ↔
        Polynomial.cyclotomic n ℤ ∣ P) by
    obtain ⟨m, P, hP⟩ := exists_mul_X_pow_eq_of_mem_laurentRing (sub_mem hx hy)
    rw [h hζ m P hP, h hζ' m P hP]
  intro η hη m P hP
  have hη0 : η ≠ 0 := hη.ne_zero hn
  have hX : (RatFunc.X : RatFunc ℂ) ^ m ∈ laurentRing ℂ := by
    simpa using zpow_mem_laurentRing (F := ℂ) (m : ℤ)
  have key : (RatFunc.eval (RingHom.id ℂ) η x - RatFunc.eval (RingHom.id ℂ) η y) * η ^ m =
      Polynomial.aeval η P := by
    have h := congrArg (RatFunc.eval (RingHom.id ℂ) η) hP
    rw [RatFunc.eval_algebraMap, Algebra.algebraMap_self_apply, Polynomial.eval₂_map] at h
    rw [← laurentEval_apply η hη0 ⟨x, hx⟩, ← laurentEval_apply η hη0 ⟨y, hy⟩, ← map_sub,
      Polynomial.aeval_def]
    refine Eq.trans ?_ (h.trans ?_)
    · rw [← laurentEval_apply η hη0 ⟨_, mul_mem (sub_mem hx hy) hX⟩,
        show (⟨_, mul_mem (sub_mem hx hy) hX⟩ : ↥(laurentRing ℂ)) =
          (⟨x, hx⟩ - ⟨y, hy⟩) * ⟨_, hX⟩ from rfl, map_mul, laurentEval_apply η hη0 ⟨_, hX⟩,
        show RatFunc.eval (RingHom.id ℂ) η ((RatFunc.X : RatFunc ℂ) ^ m) = η ^ m by
          rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.eval_algebraMap]; simp]
    · congr 1
  rw [← sub_eq_zero, Polynomial.cyclotomic_eq_minpoly hη (Nat.pos_of_ne_zero hn),
    ← minpoly.isIntegrallyClosed_dvd_iff (hη.isIntegral (Nat.pos_of_ne_zero hn)), ← key,
    mul_eq_zero, or_iff_left (pow_ne_zero m hη0)]

end QuantumInvariant

namespace WRT

namespace Lie

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
  {n : ℕ} {ζ ζ' : ℂ}

/-- The boxes of the Kirby colour at two primitive roots of unity of one order are equal. -/
theorem box_eq_of_isPrimitiveRoot (hζ : IsPrimitiveRoot ζ n) (hζ' : IsPrimitiveRoot ζ' n) :
    IsStrongKirbyLevel.box C ζ = IsStrongKirbyLevel.box C ζ' := by
  have h : orderOf (ζ ^ (2 * C.index)) = orderOf (ζ' ^ (2 * C.index)) :=
    orderOf_eq_orderOf_iff.2 fun k => by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, hζ.zpow_eq_one_iff_dvd,
        hζ'.zpow_eq_one_iff_dvd]
  unfold IsStrongKirbyLevel.box
  rw [h]

variable {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I}

/-- The coefficients of the Kirby colour are Laurent polynomials with integer coefficients. -/
theorem IsColourModule.kirbyColor_mem_laurentRing (h : IsColourModule C ζ ρ col w₀) (μ : I → ℤ) :
    IsStrongKirbyLevel.kirbyColor C ζ ρ col μ ∈ laurentRing ℂ := by
  unfold IsStrongKirbyLevel.kirbyColor IsStrongKirbyLevel.quantumDim
  split_ifs
  · exact sum_K_neg_twoRho_mem_laurentRing (CartanDatum.IsLongestWord.isFiniteType C h.2.1) h.1 μ
  · exact zero_mem _

/-- **Galois invariance of the strong Kirby levels.**  A root of unity of the order of a strong
Kirby level is a strong Kirby level. -/
theorem IsStrongKirbyLevel.of_isPrimitiveRoot (hn : n ≠ 0) (hζ : IsPrimitiveRoot ζ n)
    (hζ' : IsPrimitiveRoot ζ' n) (h : IsStrongKirbyLevel C ζ) : IsStrongKirbyLevel C ζ' := by
  classical
  obtain ⟨hC, -, ⟨N₀, ρ₀, col₀, v₀, h₀, hv₀, hbox⟩, hall⟩ := isStrongKirbyLevel_iff.1 h
  have hb := box_eq_of_isPrimitiveRoot (C := C) hζ hζ'
  refine isStrongKirbyLevel_iff.2 ⟨hC, hζ'.isOfFinOrder hn,
    ⟨N₀, ρ₀, col₀, v₀, h₀, hv₀, hb ▸ hbox⟩, fun N ρ col w₀ hmod' => ?_⟩
  have hmod : IsColourModule C ζ ρ col w₀ := ⟨hmod'.1, hmod'.2.1, hb ▸ hmod'.2.2⟩
  have hΩ : IsStrongKirbyLevel.kirbyColor C ζ' ρ col = IsStrongKirbyLevel.kirbyColor C ζ ρ col := by
    funext μ
    simp only [IsStrongKirbyLevel.kirbyColor, hb]
  have hmem : ∀ {k : ℕ} (w : List (Fin (k - 1) × Bool))
      (κ : ReshetikhinTuraev.Component w → (I → ℤ) → RatFunc ℂ),
      (∀ c μ, κ c μ ∈ laurentRing ℂ) →
      braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w κ ∈ laurentRing ℂ :=
    fun w κ hκ => braidValue_mem_laurentRing hmod.1 hmod.2.1 w κ hκ
  have hkv : ∀ {k : ℕ} (w : List (Fin (k - 1) × Bool)),
      braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
        (fun _ => IsStrongKirbyLevel.kirbyColor C ζ ρ col) ∈ laurentRing ℂ :=
    fun w => hmem w _ fun _ μ => hmod.kirbyColor_mem_laurentRing μ
  have hne : ∀ w : List (Fin (2 - 1) × Bool),
      IsStrongKirbyLevel.kirbyValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w ≠ 0 →
        IsStrongKirbyLevel.kirbyValue C ζ' ρ col (braiding C ratParam ρ ρ w₀) w ≠ 0 := by
    intro w h0 h0'
    refine h0 ?_
    simp only [IsStrongKirbyLevel.kirbyValue, IsStrongKirbyColor.value, hΩ] at h0' ⊢
    rw [← RatFunc.eval_zero (f := RingHom.id ℂ) (a := ζ)]
    rw [← RatFunc.eval_zero (f := RingHom.id ℂ) (a := ζ')] at h0'
    exact (eval_eq_eval_iff_of_isPrimitiveRoot hn hζ hζ' (hkv w) (zero_mem _)).2 h0'
  obtain ⟨hp, hm, hrest⟩ := hall N ρ col w₀ hmod
  refine ⟨hne _ hp, hne _ hm, fun k k' m m' w w' L L' e e' hcl hcl' => ?_⟩
  obtain ⟨hiso, hsl, hstrong⟩ := hrest k k' m m' w w' L L' e e' hcl hcl'
  have hev := fun {x y} => eval_eq_eval_iff_of_isPrimitiveRoot (x := x) (y := y) hn hζ hζ'
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun f i j β hat hco hβ => ?_⟩
  · simpa only [IsStrongKirbyLevel.kirbyValue, IsStrongKirbyColor.value, hΩ] using
      (hev (hkv w) (hkv w')).1 (hiso h1)
  · simpa only [IsStrongKirbyLevel.kirbyValue, IsStrongKirbyColor.value, hΩ] using
      (hev (hkv w) (hkv w')).1 (hsl h1)
  · simp only [hΩ]
    refine (hev (hmem w _ fun c μ => sum_mem fun a _ => ?_)
      (hmem w' _ fun c μ => sum_mem fun b _ => ?_)).1 (hstrong f i j β hat hco hβ)
    all_goals
      simp only [apply_ite (fun g : (I → ℤ) → RatFunc ℂ => g μ), Pi.single_apply]
      split_ifs <;>
        first
          | exact hmod.kirbyColor_mem_laurentRing μ
          | exact one_mem _
          | exact zero_mem _

end Lie

end WRT
