import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Charts
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Nakayama

/-!
# Maps to modules without torsion

A map to a module without torsion is zero if its image is finitely generated outside the common
zeros of a regular pair of functions and a fibre of its source is zero.

## Main result

* `Module.eq_zero_of_smul_top_eq_top`
-/

open nonZeroDivisors
open FurtherTheory.QuiverAzumaya (pow_dvd_of_pow_dvd_pow_mul)

namespace Module

/-- **Maps to modules without torsion are zero** if their images are finitely generated outside the
common zeros of two functions and a fibre of the source is zero. -/
theorem eq_zero_of_smul_top_eq_top {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {a b : A} (hb : b ≠ 0) (hab : ∀ x : A, b ∣ a * x → b ∣ x) {W L : Type*} [AddCommGroup W]
    [Module A W] [AddCommGroup L] [Module A L] [Module.IsTorsionFree A L] {g : W →ₗ[A] L}
    (ha : ∃ N : Submodule A L, N.FG ∧ ∀ w, ∃ n : ℕ, a ^ n • g w ∈ N)
    (hb' : ∃ N : Submodule A L, N.FG ∧ ∀ w, ∃ n : ℕ, b ^ n • g w ∈ N) {I : Ideal A}
    (hI : I ≠ ⊤) (hW : I • (⊤ : Submodule A W) = ⊤) : g = 0 := by
  let K := FractionRing A
  let m := LocalizedModule.mkLinearMap A⁰ L
  ext w
  by_contra hw
  have hm : m (g w) ≠ 0 := fun h => by
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff A⁰ m).1 h
    exact hw ((smul_eq_zero.1 hc).resolve_left (nonZeroDivisors.ne_zero c.2))
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K (LocalizedModule A⁰ L), φ (m (g w)) ≠ 0 := by
    by_contra! h
    exact hm ((Module.forall_dual_apply_eq_zero_iff K _).1 h)
  let ψ : L →ₗ[A] K := φ.restrictScalars A ∘ₗ m
  obtain ⟨N, hN, ha⟩ := ha
  obtain ⟨N', hN', hb'⟩ := hb'
  obtain ⟨d, hd, hdN⟩ := FractionalIdeal.isFractional_of_fg (S := A⁰) ((hN.sup hN').map ψ)
  let h : W →ₗ[A] K := d • ψ ∘ₗ g
  have hh : LinearMap.range h ≤ LinearMap.range (Algebra.linearMap A K) := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨n, hn⟩ := ha v
    obtain ⟨n', hn'⟩ := hb' v
    obtain ⟨x, hx⟩ := hdN _ (Submodule.mem_map_of_mem (Submodule.mem_sup_left hn))
    obtain ⟨y, hy⟩ := hdN _ (Submodule.mem_map_of_mem (Submodule.mem_sup_right hn'))
    have hx' : algebraMap A K x = algebraMap A K (a ^ n) * h v := by
      rw [hx, map_smul, smul_comm, Algebra.smul_def]; rfl
    have hy' : algebraMap A K y = algebraMap A K (b ^ n') * h v := by
      rw [hy, map_smul, smul_comm, Algebra.smul_def]; rfl
    have hxy : b ^ n' * x = a ^ n * y := FaithfulSMul.algebraMap_injective A K (by
      rw [map_mul, map_mul, hx', hy', mul_left_comm])
    obtain ⟨z, rfl⟩ := pow_dvd_of_pow_dvd_pow_mul hb hab n' n y ⟨x, hxy.symm⟩
    refine ⟨z, mul_left_cancel₀ (a := algebraMap A K (b ^ n')) ?_ ((map_mul _ _ _).symm.trans hy')⟩
    simpa using pow_ne_zero n' hb
  have hfg : (LinearMap.range h).FG := isNoetherian_submodule.1 inferInstance _ hh
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I _ hfg
    (by rw [LinearMap.range_eq_map, ← Submodule.map_smul'', hW])
  have hr₀ : r ≠ 0 := by
    rintro rfl
    exact hI ((Ideal.eq_top_iff_one I).2 (by simpa using hr))
  have := hr' _ ⟨w, rfl⟩
  exact hφ ((smul_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hr₀)).resolve_left
    (nonZeroDivisors.ne_zero hd))

end Module
