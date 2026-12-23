import Canon.Lemmas.Subfactor.TowerVertical
import Canon.Lemmas.Subfactor.TowerWords

/-!
# The Fourier transform of a Jones tower and the dimensions of the relative commutants

In a Jones tower `T 0 ⊆ T 1 ⊆ ⋯` with Jones projections `e` and dual bases `a`, `b` of `T 1` over
`T 0`, the map `x ↦ ∑ k, a k * (x * e (j + 1) ⋯ e 1) * b k` carries `(T 0)' ∩ T (j + 1)` into
`(T 1)' ∩ T (j + 2)`, and the map `y ↦ E (y * e 1 ⋯ e (j + 1))`, with `E` the expectation onto
`T (j + 1)` that preserves the trace, carries it back: the two composites are multiplication by
`τ ^ (j + 1)`. So the two relative commutants are isomorphic as vector spaces, for every
inclusion, extremal or not; at a higher level this is the Markov condition
`dim (T i)' ∩ T j = dim (T (i + 1))' ∩ T (j + 1)` on the lattice of relative commutants. The
other Markov condition, `dim ((T i)' ∩ T (j + 1)) e j = dim (T i)' ∩ T j`, is the pull-down
property of the Jones projection.

## Main results

* `Subfactor.Tower.cexp_mul_e_mul_e`: the pull-down property
  `E (w * e (k + 1)) * e (k + 1) = τ • (w * e (k + 1))` for `w` in `T (k + 2)`.
* `Subfactor.Tower.exists_linearEquiv_relativeCommutant`: `(T i)' ∩ T j` and
  `(T (i + 1))' ∩ T (j + 1)` are isomorphic vector spaces, for `i + 1 ≤ j`.
* `Subfactor.Tower.finrank_map_mulRight_e`: `((T i)' ∩ T (j + 1)) e j` has the dimension of
  `(T i)' ∩ T j`, for `i + 1 ≤ j`.
-/

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### More on the horizontal expectations -/

/-- The conditional expectation of `0` is `0`. -/
theorem cexp_zero (h : IsAlgebraicJonesTower T e tr) (k : ℕ) : cexp T tr k 0 = 0 := by
  have h1 := cexp_smul h (k := k) 0 (zero_mem (T (k + 1)))
  rwa [zero_smul, zero_smul] at h1

/-- The conditional expectation is additive. -/
theorem cexp_add (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x y : B} (hx : x ∈ T (k + 1))
    (hy : y ∈ T (k + 1)) : cexp T tr k (x + y) = cexp T tr k x + cexp T tr k y :=
  cexp_eq h (add_mem hx hy) (add_mem (cexp_mem T tr k x) (cexp_mem T tr k y)) fun z hz => by
    rw [add_mul, add_mul, map_add, map_add, tr_cexp_mul h hx hz, tr_cexp_mul h hy hz]

/-- The conditional expectation onto `T k` fixes the elements of `T k`. -/
theorem cexp_of_mem (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B} (hx : x ∈ T k) :
    cexp T tr k x = x :=
  cexp_eq h (h.mono k hx) hx fun _ _ => rfl

/-- **The pull-down property** of the Jones projection:
`E (w * e (k + 1)) * e (k + 1) = τ • (w * e (k + 1))` for `w` in `T (k + 2)`, where `E` is the
conditional expectation onto `T (k + 1)`. -/
theorem cexp_mul_e_mul_e (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {w : B}
    (hw : w ∈ T (k + 2)) :
    cexp T tr (k + 1) (w * e (k + 1)) * e (k + 1) = tr (e 1) • (w * e (k + 1)) := by
  obtain ⟨c, hc, hwc⟩ := h.exists_mul_mul_e_eq k hw (one_mem (T (k + 1)))
  rw [mul_one] at hwc
  rw [hwc, cexp_mul_left h hc (h.e_mem k), cexp_e h k, mul_smul_comm, mul_one, smul_mul_assoc]

/-! ### The Fourier transform -/

/-- The Fourier transform followed by its inverse: for `x` in `(T 0)' ∩ T (j + 1)`,
`E ((∑ k, a k * (x * e (j + 1) ⋯ e 1) * b k) * e 1 ⋯ e (j + 1)) = τ ^ (j + 1) • x`. -/
theorem IsBasisPair.cexp_sum_mul_mul_up (h : IsAlgebraicJonesTower T e tr) {n : ℕ}
    {a b : Fin n → B} (hab : IsBasisPair T e a b) (j : ℕ) {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T (j + 1))) :
    cexp T tr (j + 1) ((∑ k, a k * (x * down e 1 (j + 1)) * b k) * up e 1 (j + 1)) =
      tr (e 1) ^ (j + 1) • x := by
  rw [mem_relativeCommutant_iff] at hx
  have hz : ∀ s ∈ T 0, x * down e 1 (j + 1) * s = s * (x * down e 1 (j + 1)) := fun s hs => by
    rw [mul_assoc, down_mul_comm_of_mem h le_rfl (j + 1) hs, ← mul_assoc, ← hx.2 s hs,
      mul_assoc]
  have hz2 : x * down e 1 (j + 1) * e 1 = x * down e 1 (j + 1) := by
    rw [down_succ, mul_assoc, mul_assoc, h.e_mul_self 0]
  have h1 : (∑ k, a k * (x * down e 1 (j + 1)) * b k) * up e 1 (j + 1) =
      tr (e 1) ^ j • (x * e (j + 1)) := by
    rw [up_succ, ← mul_assoc, hab.sum_mul_mul_mul_e_right h hz hz2, mul_assoc,
      down_mul_up_succ h le_rfl j, mul_smul_comm, Nat.add_comm 1 j]
  rw [h1, cexp_smul h _ (mul_mem (h.mono (j + 1) hx.1) (h.e_mem j)),
    cexp_mul_left h hx.1 (h.e_mem j), cexp_e h j, mul_smul_comm, mul_one, smul_smul, pow_succ]

/-- The inverse Fourier transform followed by the Fourier transform: for `y` in
`(T 1)' ∩ T (j + 2)`,
`∑ k, a k * (E (y * e 1 ⋯ e (j + 1)) * e (j + 1) ⋯ e 1) * b k = τ ^ (j + 1) • y`. -/
theorem IsBasisPair.sum_mul_cexp_mul_up_mul_down (h : IsAlgebraicJonesTower T e tr) {n : ℕ}
    {a b : Fin n → B} (hab : IsBasisPair T e a b) (j : ℕ) {y : B}
    (hy : y ∈ relativeCommutant (T 1) (T (j + 2))) :
    ∑ k, a k * (cexp T tr (j + 1) (y * up e 1 (j + 1)) * down e 1 (j + 1)) * b k =
      tr (e 1) ^ (j + 1) • y := by
  rw [mem_relativeCommutant_iff] at hy
  have hup : up e 1 j ∈ T (j + 2) := by
    have h1 := up_mem h (le_refl 1) j
    exact h.mono_le (by omega) h1
  have hU : up e 1 (j + 1) = up e 1 j * e (j + 1) := by rw [up_succ_right, Nat.add_comm 1 j]
  have hD : down e 1 (j + 1) = e (j + 1) * down e 1 j := by
    rw [down_succ_right, Nat.add_comm 1 j]
  have h1 : cexp T tr (j + 1) (y * up e 1 (j + 1)) * down e 1 (j + 1) =
      tr (e 1) ^ (j + 1) • (y * e 1) := by
    calc cexp T tr (j + 1) (y * up e 1 (j + 1)) * down e 1 (j + 1)
        = cexp T tr (j + 1) (y * up e 1 j * e (j + 1)) * e (j + 1) * down e 1 j := by
          rw [hU, hD, ← mul_assoc y, ← mul_assoc]
      _ = tr (e 1) • (y * (up e 1 (j + 1) * down e 1 (j + 1))) := by
          rw [cexp_mul_e_mul_e h (mul_mem hy.1 hup), smul_mul_assoc, hU, hD]
          congr 1
          calc y * up e 1 j * e (j + 1) * down e 1 j
              = y * up e 1 j * (e (j + 1) * e (j + 1)) * down e 1 j := by rw [h.e_mul_self j]
            _ = y * (up e 1 j * e (j + 1) * (e (j + 1) * down e 1 j)) := by
                simp only [mul_assoc]
      _ = tr (e 1) ^ (j + 1) • (y * e 1) := by
          rw [up_mul_down h le_rfl j, mul_smul_comm, smul_smul, ← pow_succ']
  have h2 : ∀ k, a k * (tr (e 1) ^ (j + 1) • (y * e 1)) * b k =
      tr (e 1) ^ (j + 1) • (y * (a k * e 1 * b k)) := fun k => by
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc (a k), hy.2 _ (hab.1 k)]
    simp only [mul_assoc]
  rw [h1, Finset.sum_congr rfl fun k _ => h2 k, ← Finset.smul_sum, ← Finset.mul_sum, hab.2.2,
    mul_one]

/-- The relative commutants `(T 0)' ∩ T (j + 1)` and `(T 1)' ∩ T (j + 2)` of a Jones tower are
isomorphic vector spaces: the Fourier transform is a linear bijection. -/
theorem exists_linearEquiv_relativeCommutant_zero (h : IsAlgebraicJonesTower T e tr) (j : ℕ) :
    Nonempty (relativeCommutant (T 0) (T (j + 1)) ≃ₗ[ℂ] relativeCommutant (T 1) (T (j + 2))) := by
  obtain ⟨n, a, b, hab⟩ := exists_isBasisPair h
  have hτ : tr (e 1) ^ (j + 1) ≠ 0 := pow_ne_zero _ h.tau_ne_zero
  have hdown : down e 1 (j + 1) ∈ T (j + 2) := by
    have h1 := down_mem h (le_refl 1) (j + 1)
    rwa [show 1 + (j + 1) = j + 2 by omega] at h1
  have hup : up e 1 (j + 1) ∈ T (j + 2) := by
    have h1 := up_mem h (le_refl 1) (j + 1)
    rwa [show 1 + (j + 1) = j + 2 by omega] at h1
  -- the Fourier transform, on the ambient algebra
  let F₀ : B →ₗ[ℂ] B := ∑ k, (LinearMap.mulLeft ℂ (a k)).comp
    ((LinearMap.mulRight ℂ (b k)).comp (LinearMap.mulRight ℂ (down e 1 (j + 1))))
  have hF₀ : ∀ x, F₀ x = ∑ k, a k * (x * down e 1 (j + 1)) * b k := fun x => by
    simp only [F₀, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, mul_assoc]
  have hmem : ∀ x ∈ relativeCommutant (T 0) (T (j + 1)),
      F₀ x ∈ relativeCommutant (T 1) (T (j + 2)) := fun x hx => by
    rw [mem_relativeCommutant_iff] at hx ⊢
    have hz : ∀ s ∈ T 0, x * down e 1 (j + 1) * s = s * (x * down e 1 (j + 1)) := fun s hs => by
      rw [mul_assoc, down_mul_comm_of_mem h le_rfl (j + 1) hs, ← mul_assoc, ← hx.2 s hs,
        mul_assoc]
    rw [hF₀]
    refine ⟨sum_mem fun k _ => mul_mem (mul_mem (h.mono_le (by omega) (hab.1 k))
      (mul_mem (h.mono (j + 1) hx.1) hdown)) (h.mono_le (by omega) (hab.2.1 k)),
      fun s hs => (hab.sum_mul_mul_comm h hz hs).symm⟩
  have hmem' : ∀ y ∈ relativeCommutant (T 1) (T (j + 2)),
      cexp T tr (j + 1) (y * up e 1 (j + 1)) ∈ relativeCommutant (T 0) (T (j + 1)) :=
    fun y hy => by
      refine cexp_mem_relativeCommutant h (Nat.zero_le _) ?_
      rw [mem_relativeCommutant_iff] at hy ⊢
      refine ⟨mul_mem hy.1 hup, fun s hs => ?_⟩
      rw [← mul_assoc, hy.2 s (h.mono 0 hs), mul_assoc,
        ← up_mul_comm_of_mem h le_rfl (j + 1) hs, mul_assoc]
  let F : relativeCommutant (T 0) (T (j + 1)) →ₗ[ℂ] relativeCommutant (T 1) (T (j + 2)) :=
    { toFun := fun x => ⟨F₀ x, hmem x x.2⟩
      map_add' := fun x y => Subtype.ext (map_add F₀ (x : B) y)
      map_smul' := fun c x => Subtype.ext (map_smul F₀ c (x : B)) }
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : F₀ x = 0 := congrArg Subtype.val hx
    have h2 := hab.cexp_sum_mul_mul_up h j x.2
    rw [← hF₀, h1, zero_mul, cexp_zero h] at h2
    exact Subtype.ext ((smul_eq_zero.1 h2.symm).resolve_left hτ)
  have hsurj : Function.Surjective F := by
    intro y
    refine ⟨(tr (e 1) ^ (j + 1))⁻¹ • ⟨_, hmem' y y.2⟩, Subtype.ext ?_⟩
    show F₀ ((tr (e 1) ^ (j + 1))⁻¹ • cexp T tr (j + 1) ((y : B) * up e 1 (j + 1))) = y
    rw [map_smul, hF₀, hab.sum_mul_cexp_mul_up_mul_down h j y.2, smul_smul,
      inv_mul_cancel₀ hτ, one_smul]
  exact ⟨LinearEquiv.ofBijective F ⟨hinj, hsurj⟩⟩

/-- **The Markov condition on the dimensions of the relative commutants.** For `i + 1 ≤ j` the
relative commutants `(T i)' ∩ T j` and `(T (i + 1))' ∩ T (j + 1)` of a Jones tower are
isomorphic vector spaces. -/
theorem exists_linearEquiv_relativeCommutant (h : IsAlgebraicJonesTower T e tr) {i j : ℕ}
    (hij : i + 1 ≤ j) :
    Nonempty (relativeCommutant (T i) (T j) ≃ₗ[ℂ] relativeCommutant (T (i + 1)) (T (j + 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
  exact exists_linearEquiv_relativeCommutant_zero (h.restart i) m

/-! ### The pull-down property on the relative commutants -/

/-- For `i + 1 ≤ j`, the products `x * e j` with `x` in `(T i)' ∩ T (j + 1)` are the products
`x * e j` with `x` in `(T i)' ∩ T j`. -/
theorem map_mulRight_e_relativeCommutant (h : IsAlgebraicJonesTower T e tr) {i j : ℕ}
    (hij : i + 1 ≤ j) :
    (relativeCommutant (T i) (T (j + 1))).toSubalgebra.toSubmodule.map
        (LinearMap.mulRight ℂ (e j)) =
      (relativeCommutant (T i) (T j)).toSubalgebra.toSubmodule.map
        (LinearMap.mulRight ℂ (e j)) := by
  obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hij' : i ≤ j := Nat.le_of_succ_le_succ hij
  have hτ := h.tau_ne_zero
  refine le_antisymm ?_ (Submodule.map_mono fun x hx =>
    mem_relativeCommutant_of_le le_rfl (h.mono (j + 1)) hx)
  rintro _ ⟨w, hw, rfl⟩
  have hw' : w ∈ relativeCommutant (T i) (T (j + 2)) := hw
  have hwe : w * e (j + 1) ∈ relativeCommutant (T i) (T (j + 1 + 1)) := by
    rw [mem_relativeCommutant_iff] at hw' ⊢
    refine ⟨mul_mem hw'.1 (h.e_mem j), fun s hs => ?_⟩
    rw [← mul_assoc, hw'.2 s hs, mul_assoc, mul_assoc, h.e_commute_of_le hij' hs]
  refine ⟨(tr (e 1))⁻¹ • cexp T tr (j + 1) (w * e (j + 1)),
    (relativeCommutant (T i) (T (j + 1))).smul_mem
      (cexp_mem_relativeCommutant h (Nat.le_succ_of_le hij') hwe) _, ?_⟩
  show (tr (e 1))⁻¹ • cexp T tr (j + 1) (w * e (j + 1)) * e (j + 1) = w * e (j + 1)
  rw [smul_mul_assoc, cexp_mul_e_mul_e h (mem_relativeCommutant_iff.1 hw').1, smul_smul,
    inv_mul_cancel₀ hτ, one_smul]

/-- **The Markov condition on the dimension of `((T i)' ∩ T (j + 1)) e j`.** For `i + 1 ≤ j` the
space of the products `x * e j` with `x` in `(T i)' ∩ T (j + 1)` has the dimension of
`(T i)' ∩ T j`. -/
theorem finrank_map_mulRight_e (h : IsAlgebraicJonesTower T e tr) {i j : ℕ} (hij : i + 1 ≤ j) :
    Module.finrank ℂ ((relativeCommutant (T i) (T (j + 1))).toSubalgebra.toSubmodule.map
        (LinearMap.mulRight ℂ (e j))) =
      Module.finrank ℂ (relativeCommutant (T i) (T j)) := by
  rw [map_mulRight_e_relativeCommutant h hij]
  obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hinj : Function.Injective ((LinearMap.mulRight ℂ (e (j + 1))).domRestrict
      (relativeCommutant (T i) (T (j + 1))).toSubalgebra.toSubmodule) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (h.eq_zero_of_mul_e j (mem_relativeCommutant_iff.1 x.2).1 hx)
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj hinj

end Tower

end Subfactor
