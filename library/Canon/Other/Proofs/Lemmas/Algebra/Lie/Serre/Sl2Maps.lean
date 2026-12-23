import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Sl2Injective

/-!
# Maps between integrable representations of `sl₂`

Let `e`, `f`, `h` and `e'`, `f'`, `h'` be operators with the relations of `sl₂` on two spaces, all
of `e`, `f`, `e'`, `f'` locally nilpotent. A linear map that commutes with the raising operators and
lowers weights by a positive amount kills every vector of integral weight. So a map that commutes
with the raising operators and preserves weights also commutes with the lowering operators.

## Main statements

* `Canon.SerreAlgebra.eq_zero_of_comm_e_of_weight_lt`
* `Canon.SerreAlgebra.f_comm_of_comm_e`
-/

namespace Canon.SerreAlgebra

variable {k M N : Type*} [Field k] [CharZero k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] {e f h : Module.End k M} {e' f' h' : Module.End k N}

/-- The relations of `sl₂` with the raising operator of weight two, all operators being locally
nilpotent except `h`. -/
structure IsIntegrableTriple (e f h : Module.End k M) : Prop where
  lie_h_e : h * e - e * h = (2 : k) • e
  lie_h_f : h * f - f * h = -(2 : k) • f
  lie_e_f : e * f - f * e = h
  e_nilpotent : ∀ v, ∃ n : ℕ, (e ^ n) v = 0
  f_nilpotent : ∀ v, ∃ n : ℕ, (f ^ n) v = 0

namespace IsIntegrableTriple

omit [CharZero k] in
/-- The triple with raising and lowering exchanged. -/
theorem symm (t : IsIntegrableTriple e f h) : IsIntegrableTriple f e (-h) where
  lie_h_e := by rw [neg_mul, mul_neg, neg_sub_neg, ← neg_sub, t.lie_h_f, neg_smul, neg_neg]
  lie_h_f := by rw [neg_mul, mul_neg, neg_sub_neg, ← neg_sub, t.lie_h_e, neg_smul]
  lie_e_f := by rw [← t.lie_e_f, neg_sub]
  e_nilpotent := t.f_nilpotent
  f_nilpotent := t.e_nilpotent

omit [CharZero k] in
/-- The weight of a power of the raising operator applied to a weight vector. -/
theorem h_apply_e_pow (t : IsIntegrableTriple e f h) {v : M} {μ : k} (hv : h v = μ • v) (m : ℕ) :
    h ((e ^ m) v) = (μ + 2 * m) • (e ^ m) v := by
  have := h_apply_f_pow t.symm.lie_h_f (show (-h) v = (-μ) • v by simp [hv]) m
  rw [LinearMap.neg_apply, neg_eq_iff_eq_neg, ← neg_smul] at this
  rw [this]
  congr 1
  ring

/-- `f ^ n` kills no non-zero vector of weight `n`. -/
theorem eq_zero_of_f_pow (t : IsIntegrableTriple e f h) (n : ℕ) {v : M}
    (hv : h v = (n : k) • v) (hn : (f ^ n) v = 0) : v = 0 :=
  eq_zero_of_f_pow_eq_zero t.lie_h_e t.lie_h_f t.lie_e_f t.e_nilpotent n hv hn

/-- `e ^ n` kills no non-zero vector of weight `-n`. -/
theorem eq_zero_of_e_pow (t : IsIntegrableTriple e f h) (n : ℕ) {v : M}
    (hv : h v = (-n : k) • v) (hn : (e ^ n) v = 0) : v = 0 :=
  t.symm.eq_zero_of_f_pow n (by simp [hv]) hn

end IsIntegrableTriple

/-- A map commuting with the raising operators that lowers weights by a positive amount kills the
vectors of integral weight. -/
theorem eq_zero_of_comm_e_of_weight_lt (t : IsIntegrableTriple e f h)
    (t' : IsIntegrableTriple e' f' h') (X : M →ₗ[k] N) (c : ℕ) (hc : 1 ≤ c)
    (hX : ∀ v, X (e v) = e' (X v))
    (hw : ∀ (μ : ℤ) v, h v = (μ : k) • v → h' (X v) = ((μ : k) - c) • X v)
    {v : M} {μ : ℤ} (hv : h v = (μ : k) • v) : X v = 0 := by
  have hXpow : ∀ (m : ℕ) w, X ((e ^ m) w) = (e' ^ m) (X w) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      intro w
      rw [pow_succ', Module.End.mul_apply, hX, ih, pow_succ', Module.End.mul_apply]
  obtain ⟨N, hN⟩ := t.f_nilpotent v
  induction N generalizing v with
  | zero => rw [show v = 0 by simpa using hN, map_zero]
  | succ N ih =>
    rcases lt_or_ge (N : ℤ) μ with hlt | hle
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, μ = n := ⟨μ.toNat, by omega⟩
      have : (f ^ n) v = 0 := by
        rw [show n = n - (N + 1) + (N + 1) by omega, pow_add, Module.End.mul_apply, hN, map_zero]
      rw [t.eq_zero_of_f_pow n (by simpa using hv) this, map_zero]
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (N : ℤ) - μ = d := ⟨((N : ℤ) - μ).toNat, by omega⟩
    set u := (f ^ N) v with hu
    have hfu : f u = 0 := by rwa [hu, ← Module.End.mul_apply, ← pow_succ']
    -- `u` is lowest of weight `-(N + d)`
    have huw : (-h) u = ((N + d : ℕ) : k) • u := by
      rw [LinearMap.neg_apply, hu, h_apply_f_pow t.lie_h_f hv, ← neg_smul]
      congr 1
      have : (μ : k) = (N : k) - d := by
        rw [← Int.cast_natCast (R := k) N, ← Int.cast_natCast (R := k) d, ← hd]
        push_cast
        ring
      rw [this]
      push_cast
      ring
    have hstep : ∀ m : ℕ, f ((e ^ (m + 1)) u) =
        ((m + 1 : k) * ((N + d : ℕ) - m)) • (e ^ m) u := fun m => by
      rw [e_apply_f_pow t.symm.lie_h_f t.symm.lie_e_f huw m, hfu, map_zero, zero_add]
    have hXu : X u = 0 := by
      have huw' : h u = ((-((N + d : ℕ) : ℤ) : ℤ) : k) • u := by
        rw [Int.cast_neg, Int.cast_natCast, neg_smul, ← huw, LinearMap.neg_apply, neg_neg]
      have hw' := hw _ u huw'
      have htop : (e ^ (N + d + 1)) u = 0 := by
        refine t.eq_zero_of_f_pow (N + d + 2) ?_ ?_
        · rw [t.h_apply_e_pow huw']
          congr 1
          push_cast
          ring
        · rw [pow_succ, Module.End.mul_apply, hstep (N + d), sub_self, mul_zero, zero_smul,
            map_zero]
      refine t'.eq_zero_of_e_pow (N + d + c) ?_ ?_
      · rw [hw']
        congr 1
        push_cast
        ring
      · rw [show N + d + c = c - 1 + (N + d + 1) by omega, pow_add, Module.End.mul_apply, ← hXpow,
          htop, map_zero, map_zero]
    -- descend the string
    have hprod : ∀ m ≤ N, ∃ a : k, a ≠ 0 ∧ (f ^ m) ((e ^ N) u) = a • (e ^ (N - m)) u := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨1, one_ne_zero, by simp⟩
      | succ m ihm =>
        intro hm
        obtain ⟨a, ha, hae⟩ := ihm (by omega)
        refine ⟨a * ((((N - (m + 1) : ℕ) : k) + 1) * ((N + d : ℕ) - (N - (m + 1) : ℕ))),
          mul_ne_zero ha (mul_ne_zero (Nat.cast_add_one_ne_zero _)
            (sub_ne_zero.2 (by exact_mod_cast show N + d ≠ N - (m + 1) by omega))), ?_⟩
        rw [pow_succ', Module.End.mul_apply, hae, map_smul, mul_smul,
          show N - m = N - (m + 1) + 1 by omega, hstep]
    obtain ⟨a, ha, hae⟩ := hprod N le_rfl
    have key : X (v - a⁻¹ • (e ^ N) u) = 0 := by
      refine ih ?_ ?_
      · rw [map_sub, map_smul, hv, hu, t.h_apply_e_pow (h_apply_f_pow t.lie_h_f hv N) N, smul_sub,
          smul_smul, smul_smul]
        congr 2
        ring
      · rw [map_sub, map_smul, hae, Nat.sub_self, pow_zero, Module.End.one_apply, smul_smul,
          inv_mul_cancel₀ ha, one_smul, ← hu, sub_self]
    rwa [map_sub, map_smul, hXpow, hXu, map_zero, smul_zero, sub_zero] at key

/-- A map that commutes with the raising operators and preserves weights commutes with the lowering
operators on vectors of integral weight. -/
theorem f_comm_of_comm_e (t : IsIntegrableTriple e f h) (t' : IsIntegrableTriple e' f' h')
    (φ : M →ₗ[k] N) (he : ∀ v, φ (e v) = e' (φ v)) (hh : ∀ v, φ (h v) = h' (φ v))
    {v : M} {μ : ℤ} (hv : h v = (μ : k) • v) : φ (f v) = f' (φ v) := by
  refine sub_eq_zero.1 (eq_zero_of_comm_e_of_weight_lt t t' (φ ∘ₗ f - f' ∘ₗ φ) 2 one_le_two
    (fun w => ?_) (fun ν w hw => ?_) hv)
  · have h1 := LinearMap.congr_fun t.lie_e_f w
    have h2 := LinearMap.congr_fun t'.lie_e_f (φ w)
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at h1 h2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    rw [show f (e w) = e (f w) - h w by rw [← h1]; abel, map_sub, he, he, hh,
      show f' (e' (φ w)) = e' (f' (φ w)) - h' (φ w) by rw [← h2]; abel]
    abel
  · have h1 := h_apply_f_pow t.lie_h_f hw 1
    have h2 := h_apply_f_pow t'.lie_h_f (show h' (φ w) = (ν : k) • φ w by rw [← hh, hw, map_smul]) 1
    simp only [pow_one, Nat.cast_one, mul_one] at h1 h2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, ← hh, h1, map_smul, h2,
      smul_sub]
    norm_num

end Canon.SerreAlgebra
