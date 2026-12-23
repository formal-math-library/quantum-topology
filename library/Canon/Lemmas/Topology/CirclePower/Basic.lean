/-
First lemmas: power maps of the circle and multiples of a class.
-/
import Canon.Lemmas.Topology.CircleBundle
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Power maps of the circle and multiples of a class: first lemmas

## Main results

* `Circle.isCoveringMap_zpow_natCast`: the power map is a covering map.
* `Circle.exists_zpow_eq_of_fundamentalGroupEquiv_map`: **roots of maps.** A map whose winding
  numbers are all divisible by `n` is an `n`-th power;
  `Circle.exists_zpow_eq_and_homeomorph`: the fibres of the root have product neighbourhoods as
  soon as a fibre of the map has one.
-/

open Real Bundle Topology

open scoped ComplexConjugate

namespace Circle

/-- The points of the circle with a given `n`-th power are finite in number. -/
theorem finite_zpow_preimage {n : ℕ} (hn : 0 < n) (q : Circle) :
    Finite ↥((fun z : Circle => z ^ (n : ℤ)) ⁻¹' {q}) := by
  have hinj : Function.Injective
      (fun z : ↥((fun z : Circle => z ^ (n : ℤ)) ⁻¹' {q}) =>
        (⟨((z : Circle) : ℂ), by
          have hz : (z : Circle) ^ (n : ℤ) = q := z.2
          rw [zpow_natCast] at hz
          rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn, ← Circle.coe_pow, hz]⟩ :
          ↥(Polynomial.nthRoots n (q : ℂ)).toFinset)) := by
    intro z w hzw
    have h1 : ((z : Circle) : ℂ) = ((w : Circle) : ℂ) := Subtype.mk.inj hzw
    exact Subtype.ext (Circle.ext h1)
  exact Finite.of_injective _ hinj

/-- There are `n` distinct points of the circle with a given `n`-th power. -/
theorem exists_injective_zpow_eq {n : ℕ} (hn : 0 < n) (q : Circle) :
    ∃ ζ : Fin n → Circle, Function.Injective ζ ∧ ∀ k, ζ k ^ (n : ℤ) = q := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hpi := Real.pi_pos
  refine ⟨fun k => Circle.exp ((Complex.arg q + 2 * π * k) / n), fun k l hkl => ?_, fun k => ?_⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hkl
    have h1 : (k : ℝ) - l = n * m := by
      field_simp at hm
      have h2 : 2 * π * ((k : ℝ) - l) = 2 * π * (n * m) := by linarith
      exact mul_left_cancel₀ (by positivity) h2
    have h3 : ((k : ℕ) : ℤ) - (l : ℕ) = n * m := by exact_mod_cast h1
    have hk := k.2
    have hl := l.2
    have hm0 : m = 0 := by
      by_contra hne
      have h4 : (n : ℤ) ≤ |(n : ℤ) * m| := by
        rw [abs_mul, Nat.abs_cast]
        have : 1 ≤ |m| := Int.one_le_abs hne
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) this
      rw [← h3] at h4
      have h5 : |((k : ℕ) : ℤ) - (l : ℕ)| < n := by
        rw [abs_lt]
        constructor <;> omega
      omega
    rw [hm0, mul_zero] at h3
    exact Fin.ext (by omega)
  · rw [← Circle.exp_zsmul, zsmul_eq_mul]
    have h1 : ((n : ℤ) : ℝ) * ((Complex.arg q + 2 * π * k) / n) =
        Complex.arg q + ((k : ℕ) : ℤ) * (2 * π) := by
      push_cast
      field_simp
    rw [h1, Circle.exp_eq_exp.2 ⟨(k : ℕ), rfl⟩, Circle.exp_arg]

/-- The `n`-th power map of the circle, `n ≥ 1`, is a covering map. -/
theorem isCoveringMap_zpow_natCast {n : ℕ} (hn : 0 < n) :
    IsCoveringMap (fun z : Circle => z ^ (n : ℤ)) := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hfin : ∀ q : Circle, Finite ↥((fun z : Circle => z ^ (n : ℤ)) ⁻¹' {q}) :=
    finite_zpow_preimage hn
  exact IsCoveringMap.mk _ (fun q => ↥((fun z : Circle => z ^ (n : ℤ)) ⁻¹' {q}))
    (fun q => (exists_trivialization_zpow hn' q).choose)
    (fun q => (exists_trivialization_zpow hn' q).choose_spec)

/-- The power map acts as the `n`-th power on fundamental groups, for any identification of
the base point of the target. -/
theorem fundamentalGroupEquiv_mapOfEq_zpow (n : ℤ) {z y : Circle} (h : zpowMap n z = y)
    (α : FundamentalGroup Circle z) :
    fundamentalGroupEquiv y (FundamentalGroup.mapOfEq (zpowMap n) h α) =
      (fundamentalGroupEquiv z α) ^ n := by
  subst h
  have h1 : FundamentalGroup.mapOfEq (zpowMap n) rfl α = FundamentalGroup.map (zpowMap n) z α := by
    simp [FundamentalGroup.mapOfEq]
  rw [h1]
  exact fundamentalGroupEquiv_map_zpow n z α

/-- **Roots of maps to the circle.** On a path-connected and locally path-connected space, a
map to the circle whose winding numbers along all loops are divisible by `n` is the `n`-th
power of a map to the circle. -/
theorem exists_zpow_eq_of_fundamentalGroupEquiv_map {N : Type*} [TopologicalSpace N]
    [PathConnectedSpace N] [LocallyPathConnectedSpace N] (f : C(N, Circle)) (x₀ : N) {n : ℕ}
    (hn : 0 < n)
    (hf : ∀ γ : FundamentalGroup N x₀, ∃ k : Multiplicative ℤ,
      fundamentalGroupEquiv (f x₀) (FundamentalGroup.map f x₀ γ) = k ^ (n : ℤ)) :
    ∃ f₁ : C(N, Circle), ∀ x, f₁ x ^ (n : ℤ) = f x := by
  have cov := isCoveringMap_zpow_natCast hn
  obtain ⟨ζ, -, hζ⟩ := exists_injective_zpow_eq hn (f x₀)
  have he : (fun z : Circle => z ^ (n : ℤ)) (ζ ⟨0, hn⟩) = f x₀ := hζ _
  have le : (FundamentalGroup.map f x₀).range ≤
      (FundamentalGroup.mapOfEq ⟨_, cov.continuous⟩ he).range := by
    rintro _ ⟨γ, rfl⟩
    obtain ⟨k, hk⟩ := hf γ
    refine ⟨(fundamentalGroupEquiv (ζ ⟨0, hn⟩)).symm k, ?_⟩
    apply (fundamentalGroupEquiv (f x₀)).injective
    rw [hk]
    have h1 := fundamentalGroupEquiv_mapOfEq_zpow n (z := ζ ⟨0, hn⟩) he
      ((fundamentalGroupEquiv (ζ ⟨0, hn⟩)).symm k)
    rw [MulEquiv.apply_symm_apply] at h1
    exact h1
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts_of_range_le he le
  exact ⟨F, fun x => congrFun hF x⟩

end Circle
