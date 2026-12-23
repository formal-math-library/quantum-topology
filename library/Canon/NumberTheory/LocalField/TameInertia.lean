import Canon.NumberTheory.LocalField.HenselianTrait
import Canon.NumberTheory.LocalField.RamificationFiltration
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic


noncomputable section

open IsLocalRing

namespace Representation

variable (ℓ : ℕ) [Fact ℓ.Prime] {H : Type*} [Group H] [TopologicalSpace H] {V : Type*}
  [AddCommGroup V] [Module (PadicAlgCl ℓ) V]

def IsContinuousEllAdic (ρ : Representation (PadicAlgCl ℓ) H V) : Prop :=
  ∃ (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (_ : FiniteDimensional ℚ_[ℓ] E) (n : ℕ)
    (b : Module.Basis (Fin n) (PadicAlgCl ℓ) V), ∀ i j,
      (∀ h, b.coord i (ρ h (b j)) ∈ E) ∧ Continuous fun h => b.coord i (ρ h (b j))

end Representation

abbrev ContinuousEllAdicRep (ℓ : ℕ) [Fact ℓ.Prime] (H : Type) [Group H] [TopologicalSpace H] :=
  CategoryTheory.ObjectProperty.FullSubcategory
    fun V : FDRep (PadicAlgCl ℓ) H => Representation.IsContinuousEllAdic ℓ V.ρ

def rootsOfUnityLimitOn (k : Type*) [CommMonoid k] (S : Set ℕ) : Subgroup (S → kˣ) where
  carrier := {x | ∀ N M : S, x N ^ (N : ℕ) = 1 ∧ ((N : ℕ) ∣ M → x M ^ ((M : ℕ) / N) = x N)}
  mul_mem' {x y} hx hy N M := ⟨by rw [Pi.mul_apply, mul_pow, (hx N M).1, (hy N M).1, one_mul],
    fun h => by rw [Pi.mul_apply, Pi.mul_apply, mul_pow, (hx N M).2 h, (hy N M).2 h]⟩
  one_mem' N M := ⟨one_pow _, fun _ => one_pow _⟩
  inv_mem' {x} hx N M := ⟨by rw [Pi.inv_apply, inv_pow, (hx N M).1, inv_one],
    fun h => by rw [Pi.inv_apply, Pi.inv_apply, inv_pow, (hx N M).2 h]⟩

namespace InfiniteGalois

variable (A K L : Type*) [CommRing A] [IsLocalRing A] [Field K] [Field L] [Algebra A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L]

def upperRamificationGroupPlus (v : ℝ) : Subgroup Gal(L/K) :=
  (⨆ w : Set.Ioi v, upperRamificationGroup A K L w).topologicalClosure

end InfiniteGalois

namespace HenselianLocalRing

variable (R K Ks : Type*) [CommRing R] [HenselianLocalRing R] [Field K] [Algebra R K] [Field Ks]
  [Algebra K Ks] [Algebra R Ks] [IsScalarTower R K Ks] [IsSepClosure K Ks]

local notation "𝒢" => Field.absoluteGaloisGroupOf K Ks
local notation "𝒪ₛ" => integralClosure R Ks
local notation "𝔪ₛ" => integralClosureMaximalIdeal R Ks

def wildInertiaGroup : Subgroup 𝒢 := Subgroup.normalCore {
  carrier := {σ | (∀ x : 𝒪ₛ, x ≠ 0 → ∃ m ∈ 𝔪ₛ, σ • x = x * (1 + m)) ∧
    ∀ x : 𝒪ₛ, x ≠ 0 → ∃ m ∈ 𝔪ₛ, σ⁻¹ • x = x * (1 + m)}
  mul_mem' {a b} ha hb := by
    have key : ∀ a b : 𝒢, (∀ x : 𝒪ₛ, x ≠ 0 → ∃ m ∈ 𝔪ₛ, a • x = x * (1 + m)) →
        (∀ x : 𝒪ₛ, x ≠ 0 → ∃ m ∈ 𝔪ₛ, b • x = x * (1 + m)) →
        ∀ x : 𝒪ₛ, x ≠ 0 → ∃ m ∈ 𝔪ₛ, (a * b) • x = x * (1 + m) := fun a b ha hb x hx => by
      obtain ⟨m, hm, e⟩ := hb x hx
      obtain ⟨m', hm', e'⟩ := ha (b • x) ((smul_ne_zero_iff_ne b).2 hx)
      exact ⟨m + m' + m * m', add_mem (add_mem hm hm') (Ideal.mul_mem_left _ _ hm'),
        by rw [mul_smul, e', e]; ring⟩
    exact ⟨key a b ha.1 hb.1, by rw [mul_inv_rev]; exact key _ _ hb.2 ha.2⟩
  one_mem' := ⟨fun x _ => ⟨0, zero_mem _, by simp only [one_smul, add_zero, mul_one]⟩,
    fun x _ => ⟨0, zero_mem _, by simp only [inv_one, one_smul, add_zero, mul_one]⟩⟩
  inv_mem' {a} ha := ⟨ha.2, by rw [inv_inv]; exact ha.1⟩ }

instance wildInertiaGroup_normal : (wildInertiaGroup R K Ks).Normal :=
  Subgroup.normalCore_normal _

abbrev tameGaloisGroup : Type _ := 𝒢 ⧸ wildInertiaGroup R K Ks

def IsTamelyRamified {E H V : Type*} [Field E] [Group H] [AddCommGroup V] [Module E V]
    (ι : H →* 𝒢) (ρ : Representation E H V) : Prop :=
  ∀ h, ι h ∈ wildInertiaGroup R K Ks → ρ h = 1

section Slopes

variable {E H V : Type*} [Field E] [Group H] [AddCommGroup V] [Module E V]

def slopePart (ι : H →* 𝒢) (ρ : Representation E H V) (v : ℝ) : Submodule E V :=
  sSup {W | 0 ≤ v ∧
    (∀ h, ι h ∈ InfiniteGalois.upperRamificationGroupPlus R K Ks 0 → ∀ w ∈ W, ρ h w ∈ W) ∧
    (∀ h, ι h ∈ InfiniteGalois.upperRamificationGroupPlus R K Ks v → ∀ w ∈ W, ρ h w = w) ∧
    (0 < v → ∀ w ∈ W, (∀ h, ι h ∈ InfiniteGalois.upperRamificationGroup R K Ks v →
      ρ h w = w) → w = 0)}

def slopes (ι : H →* 𝒢) (ρ : Representation E H V) : Set ℝ := {v | slopePart R K Ks ι ρ v ≠ ⊥}

def swanConductor (ι : H →* 𝒢) (ρ : Representation E H V) : ℝ :=
  ∑ᶠ v : ℝ, v * Module.finrank E (slopePart R K Ks ι ρ v)

end Slopes

variable [IsFractionRing R K]

def tameQuotientMap (S : Set ℕ) (hS : 0 ∉ S) (π : R) (hπ : Irreducible π) (ϖ : ℕ → Ks)
    (hϖ : ∀ N ∈ S, ϖ N ^ N = algebraMap R Ks π)
    (hc : ∀ N ∈ S, ∀ M ∈ S, N ∣ M → ϖ M ^ (M / N) = ϖ N) :
    inertiaGroup R K Ks →* rootsOfUnityLimitOn (𝒪ₛ ⧸ 𝔪ₛ) S := by
  have hπ0 : algebraMap R Ks π ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R K Ks]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ.ne_zero)
  have hN0 (N : S) : (N : ℕ) ≠ 0 := fun h => hS (h ▸ N.2)
  have hpow (σ : 𝒢) (N : S) : (σ (ϖ N) / ϖ N) ^ (N : ℕ) = 1 := by
    rw [div_pow, ← map_pow, hϖ N N.2, IsScalarTower.algebraMap_apply R K Ks, σ.commutes,
      ← IsScalarTower.algebraMap_apply R K Ks, div_self hπ0]
  let r (σ : 𝒢) (N : S) : 𝒪ₛ := ⟨σ (ϖ N) / ϖ N, (mem_integralClosure_iff R Ks).2
    (IsIntegral.of_pow (Nat.pos_of_ne_zero (hN0 N)) (by rw [hpow]; exact isIntegral_one))⟩
  have hr (σ : 𝒢) (N : S) : r σ N ^ (N : ℕ) = 1 :=
    Subtype.ext (by rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]; exact hpow σ N)
  let u (σ : 𝒢) (N : S) : (𝒪ₛ ⧸ 𝔪ₛ)ˣ :=
    Units.map (Ideal.Quotient.mk 𝔪ₛ : 𝒪ₛ →* 𝒪ₛ ⧸ 𝔪ₛ) (Units.ofPowEqOne _ _ (hr σ N) (hN0 N))
  refine MonoidHom.mk' (fun σ => ⟨u σ, fun N M => ⟨?_, fun h => ?_⟩⟩) fun σ τ => ?_
  · exact Units.ext (by
      show (Ideal.Quotient.mk 𝔪ₛ (r σ N)) ^ (N : ℕ) = 1; rw [← map_pow, hr, map_one])
  · refine Units.ext ?_
    show (Ideal.Quotient.mk 𝔪ₛ (r σ M)) ^ ((M : ℕ) / N) = Ideal.Quotient.mk 𝔪ₛ (r σ N)
    rw [← map_pow]
    exact congrArg _ (Subtype.ext (by
      rw [SubmonoidClass.coe_pow]
      show (σ.1 (ϖ M) / ϖ M) ^ ((M : ℕ) / N) = σ.1 (ϖ N) / ϖ N
      rw [div_pow, ← map_pow, hc N N.2 M M.2 h]))
  · refine Subtype.ext (funext fun N => Units.ext ?_)
    show Ideal.Quotient.mk 𝔪ₛ (r (σ * τ).1 N) =
      Ideal.Quotient.mk 𝔪ₛ (r σ.1 N) * Ideal.Quotient.mk 𝔪ₛ (r τ.1 N)
    have key : r (σ * τ).1 N = σ.1 • r τ.1 N * r σ.1 N := Subtype.ext (by
      show (σ.1 * τ.1) (ϖ N) / ϖ N = σ.1 (τ.1 (ϖ N) / ϖ N) * (σ.1 (ϖ N) / ϖ N)
      have h0 : ϖ N ≠ 0 := fun h => by
        have h1 := hpow 1 N
        rw [h, map_zero, zero_div, zero_pow (hN0 N)] at h1
        exact zero_ne_one h1
      rw [AlgEquiv.mul_apply, map_div₀, div_mul_div_cancel₀ ((map_ne_zero _).2 h0)])
    rw [← map_mul, Ideal.Quotient.eq, key, mul_comm (r σ.1 N), ← sub_mul]
    exact Ideal.mul_mem_right _ _ (σ.2 _)

def tameCharacter (ℓ : ℕ) [Fact ℓ.Prime] (_hℓ : IsUnit (ℓ : 𝒪ₛ ⧸ 𝔪ₛ)) (π : R)
    (hπ : Irreducible π) (ϖ : ℕ → Ks)
    (hϖ : ∀ N ∈ Set.range (ℓ ^ ·), ϖ N ^ N = algebraMap R Ks π)
    (hc : ∀ N ∈ Set.range (ℓ ^ ·), ∀ M ∈ Set.range (ℓ ^ ·), N ∣ M → ϖ M ^ (M / N) = ϖ N) :
    inertiaGroup R K Ks →* rootsOfUnityLimitOn (𝒪ₛ ⧸ 𝔪ₛ) (Set.range (ℓ ^ ·)) :=
  tameQuotientMap R K Ks _ (fun ⟨n, hn⟩ => pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero hn)
    π hπ ϖ hϖ hc

end HenselianLocalRing

namespace PowerSeries

structure CompletedDifferentialsSqrt (k : Type*) [Field k] (L : Type*) [AddCommGroup L]
    [Module (PowerSeries k) L] where
  free : Module.Free (PowerSeries k) L
  finrank_eq_one : Module.finrank (PowerSeries k) L = 1
  iso : TensorProduct (PowerSeries k) L L ≃ₗ[PowerSeries k]
    AdicCompletion (Ideal.span {(X : PowerSeries k)}) (KaehlerDifferential k (PowerSeries k))

end PowerSeries
