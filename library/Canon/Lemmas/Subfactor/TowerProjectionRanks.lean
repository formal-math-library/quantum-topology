import Canon.Lemmas.Subfactor.TowerFourier

/-!
# The dimensions of the products with Jones projections

In a Jones tower the spaces `((T 0)' ∩ T (k + 1)) e i` and `e i ((T 0)' ∩ T (k + 1))` with
`1 ≤ i ≤ k` all have the dimension of `(T 0)' ∩ T k`: the Temperley–Lieb relations identify those
for neighbouring `i`, the adjoint identifies the two sides, and `i = k` is the pull-down property.

## Main results

* `Subfactor.Tower.finrank_map_mulRight_e_of_le`
* `Subfactor.Tower.finrank_map_mulLeft_e_of_le`
-/

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- If `a` and `b` lie in `R` and `b a b = τ b` with `τ ≠ 0`, right multiplication by `a` embeds
`R b` in `R a`. -/
private theorem rank_map_mulRight_le {R : StarSubalgebra ℂ B} {a b : B} {τ : ℂ} (hτ : τ ≠ 0)
    (hb : b ∈ R) (hbab : b * a * b = τ • b) :
    Module.rank ℂ (R.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ b)) ≤
      Module.rank ℂ (R.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ a)) := by
  let f : R.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ b) →ₗ[ℂ]
      R.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ a) :=
    ((LinearMap.mulRight ℂ a).domRestrict _).codRestrict _ fun z => by
      obtain ⟨y, hy, hyz⟩ := z.2
      exact ⟨z, by rw [← hyz]; exact R.mul_mem hy hb, rfl⟩
  refine LinearMap.rank_le_of_injective f ?_
  rw [injective_iff_map_eq_zero]
  rintro ⟨_, y, hy, rfl⟩ h0
  have h1 : y * b * a = 0 := congrArg Subtype.val h0
  have h2 : τ • (y * b) = 0 := by
    rw [← mul_smul_comm, ← hbab, ← mul_assoc, ← mul_assoc, h1, zero_mul]
  exact Subtype.ext ((smul_eq_zero.1 h2).resolve_left hτ)

/-- A Jones projection lies in the relative commutant of `T 0` in every high enough level. -/
private theorem e_mem_commutant (h : IsAlgebraicJonesTower T e tr) {m i : ℕ} (hi : i + 2 ≤ m) :
    e (i + 1) ∈ relativeCommutant (T 0) (T m) :=
  mem_relativeCommutant_iff.2
    ⟨h.e_mem_of_le hi, fun _ hs => (h.e_commute_of_le (Nat.zero_le i) hs).symm⟩

/-- For `1 ≤ i ≤ k` the space of the products `x * e i` with `x` in `(T 0)' ∩ T (k + 1)` has the
dimension of `(T 0)' ∩ T k`. -/
theorem finrank_map_mulRight_e_of_le (h : IsAlgebraicJonesTower T e tr) {k i : ℕ} (hi : 1 ≤ i)
    (hik : i ≤ k) :
    Module.finrank ℂ ((relativeCommutant (T 0) (T (k + 1))).toSubalgebra.toSubmodule.map
        (LinearMap.mulRight ℂ (e i))) =
      Module.finrank ℂ (relativeCommutant (T 0) (T k)) := by
  set R := relativeCommutant (T 0) (T (k + 1))
  induction hik using Nat.decreasingInduction with
  | self => exact finrank_map_mulRight_e h hi
  | of_succ i hik ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    refine Eq.trans ?_ (ih (by omega))
    refine congrArg Cardinal.toNat (le_antisymm ?_ ?_)
    · exact rank_map_mulRight_le h.tau_ne_zero (e_mem_commutant h (by omega))
        (h.e_mul_e_succ_mul_e i)
    · exact rank_map_mulRight_le h.tau_ne_zero (e_mem_commutant h (by omega))
        (h.e_succ_mul_e_mul_e_succ i)

/-- For `1 ≤ i ≤ k` the space of the products `e i * x` with `x` in `(T 0)' ∩ T (k + 1)` has the
dimension of `(T 0)' ∩ T k`. -/
theorem finrank_map_mulLeft_e_of_le (h : IsAlgebraicJonesTower T e tr) {k i : ℕ} (hi : 1 ≤ i)
    (hik : i ≤ k) :
    Module.finrank ℂ ((relativeCommutant (T 0) (T (k + 1))).toSubalgebra.toSubmodule.map
        (LinearMap.mulLeft ℂ (e i))) =
      Module.finrank ℂ (relativeCommutant (T 0) (T k)) := by
  rw [← finrank_map_mulRight_e_of_le h hi hik]
  set R := relativeCommutant (T 0) (T (k + 1))
  have he : star (e i) = e i := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact h.star_e i
  let f : R.toSubalgebra.toSubmodule.map (LinearMap.mulLeft ℂ (e i)) ≃+
      R.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (e i)) :=
    { toFun := fun z => ⟨star z.1, by
        obtain ⟨y, hy, hyz⟩ := z.2
        exact ⟨star y, star_mem (s := R) hy, by simp [← hyz, star_mul, he]⟩⟩
      invFun := fun z => ⟨star z.1, by
        obtain ⟨y, hy, hyz⟩ := z.2
        exact ⟨star y, star_mem (s := R) hy, by simp [← hyz, star_mul, he]⟩⟩
      left_inv := fun z => Subtype.ext (star_star z.1)
      right_inv := fun z => Subtype.ext (star_star z.1)
      map_add' := fun z w => Subtype.ext (star_add z.1 w.1) }
  exact congrArg Cardinal.toNat
    (rank_eq_of_equiv_equiv (starRingEnd ℂ) f (star_involutive.bijective)
      fun c z => Subtype.ext (star_smul c z.1))

end Tower

end Subfactor
