/-
The normalised quantum Weyl element on an integrable module of quantum `sl₂`.
-/
import Canon.Lemmas.Crystal.Sl2Tensor
import Canon.Lemmas.Crystal.Sl2Triple

/-!
# Operators that reverse the strings of quantum `sl₂`

Let `E`, `F`, `T` make `V` an integrable module of quantum `sl₂` at the parameter `v = r ^ 4`.
An operator `w` that sends `F^(a) u` to `(-1)^a r^(4 a + n²) F^(n-a) u`, for `u` of weight `n`
killed by `E` and `a ≤ n`, satisfies `w F = -v E w` and `w E = -v⁻¹ F w`, reverses the weights
and has trivial kernel on the weight spaces.

* `Crystal.IsStringReversal`: the condition on `w`.
* `Crystal.IsSl2.ext_strings`: linear maps that agree on the strings are equal.
* `Crystal.IsStringReversal.apply_lower`, `Crystal.IsStringReversal.apply_raise`,
  `Crystal.IsStringReversal.weight_apply`: the commutation rules.
* `Crystal.IsStringReversal.eq_zero_of_apply_eq_zero`: the kernel meets no weight space.
* `Crystal.IsSl2.eq_zero_of_raise_eq_zero_of_mem_range_lower`: a highest weight vector in the
  image of `F` vanishes.
-/

namespace Crystal

open QuantumGroup

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `w` sends `F^(a) u` to `(-1)^a r^(4 a + n²) F^(n-a) u` for `u` of weight `n` killed by `E`
and `a ≤ n`, the divided powers being at the parameter `r ^ 4`. -/
def IsStringReversal (r : Kˣ) (E F T w : Module.End K V) : Prop :=
  ∀ (n a : ℕ) (u : V), a ≤ n → E u = 0 → T u = (((r ^ 4) ^ (n : ℤ) : Kˣ) : K) • u →
    w (dividedPowerInt (r ^ 4) F a u) =
      ((-1) ^ a * ((r ^ (4 * a + n ^ 2) : Kˣ) : K)) •
        dividedPowerInt (r ^ 4) F ((n - a : ℕ) : ℤ) u

variable {v r : Kˣ} {E F T w : Module.End K V}

/-- A property that holds for zero, is stable under sums and holds on the strings holds for
every vector of an integrable module of quantum `sl₂`. -/
theorem IsSl2.induction_strings (h : IsSl2 v E F T) {P : V → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hstr : ∀ (n a : ℕ) (u : V), a ≤ n → E u = 0 → T u = ((v ^ (n : ℤ) : Kˣ) : K) • u →
      P (dividedPowerInt v F a u)) (x : V) : P x := by
  refine string_induction v _ _ h.bijective.2 h0 hadd (fun a u hu => ?_) x
  have h0' : P (dividedPowerInt v F a 0) := by rw [map_zero]; exact h0
  refine Submodule.iSup_induction _ (motive := fun u => P (dividedPowerInt v F a u)) hu
    (fun n u hu => ?_) h0' (fun y z hy hz => by rw [map_add]; exact hadd _ _ hy hz)
  refine Submodule.iSup_induction _ (motive := fun u => P (dividedPowerInt v F a u)) hu
    (fun han u hu => ?_) h0' (fun y z hy hz => by rw [map_add]; exact hadd _ _ hy hz)
  refine hstr n a u han (LinearMap.mem_ker.mp hu.1) ?_
  rw [Module.End.mem_eigenspace_iff.mp hu.2, zpow_natCast, Units.val_pow_eq_pow_val]

/-- Linear maps that agree on the strings of an integrable module of quantum `sl₂` are equal. -/
theorem IsSl2.ext_strings {W : Type*} [AddCommGroup W] [Module K W] (h : IsSl2 v E F T)
    {f g : V →ₗ[K] W}
    (hfg : ∀ (n a : ℕ) (u : V), a ≤ n → E u = 0 → T u = ((v ^ (n : ℤ) : Kˣ) : K) • u →
      f (dividedPowerInt v F a u) = g (dividedPowerInt v F a u)) : f = g :=
  LinearMap.ext fun x => h.induction_strings (P := fun x => f x = g x) (by simp)
    (fun x y hx hy => by rw [map_add, map_add, hx, hy]) hfg x

/-- A highest weight vector of weight `l ≥ 0` in the image of `F` vanishes. -/
theorem IsSl2.eq_zero_of_raise_eq_zero_of_mem_range_lower (h : IsSl2 v E F T) {l : ℕ} {y : V}
    (hy : E y = 0) (hT : T y = ((v ^ (l : ℤ) : Kˣ) : K) • y) (hr : y ∈ LinearMap.range F) :
    y = 0 := by
  classical
  obtain ⟨z, rfl⟩ := hr
  obtain ⟨g, hg0, hg⟩ : ∃ g : DirectSum ℕ fun n => stringHead v E T n,
      g 0 = 0 ∧ stringSum v (stringHead v E T) F 0 g = F z := by
    refine h.induction_strings
      (P := fun z => ∃ g : DirectSum ℕ fun n => stringHead v E T n,
        g 0 = 0 ∧ stringSum v (stringHead v E T) F 0 g = F z)
      ⟨0, by simp, by simp⟩ ?_ ?_ z
    · rintro x x' ⟨g, hg, hgx⟩ ⟨g', hg', hgx'⟩
      exact ⟨g + g', by rw [DirectSum.add_apply, hg, hg', add_zero],
        by rw [map_add, map_add, hgx, hgx']⟩
    · intro n a u han hu hTu
      rw [lower_dividedPowerInt h.not_root]
      rcases Nat.lt_or_ge a n with hlt | hge
      · refine ⟨qInt v ((a : ℤ) + 1) •
          DirectSum.lof K ℕ (fun n => stringHead v E T n) (a + 1) ⟨u, mem_stringHead hlt hu hTu⟩,
          ?_, ?_⟩
        · rw [DirectSum.smul_apply, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (by omega),
            smul_zero]
        · rw [map_smul, stringSum, DirectSum.toModule_lof, LinearMap.comp_apply,
            Submodule.coe_subtype, add_zero]
      · exact ⟨0, by simp, by
          rw [h.dividedPowerInt_eq_zero_of_lt hu hTu (by omega : n < a + 1), smul_zero, map_zero]⟩
  have hy0 : F z ∈ stringHead v E T 0 := mem_stringHead (Nat.zero_le l) hy hT
  have h1 : stringSum v (stringHead v E T) F 0
      (DirectSum.lof K ℕ (fun n => stringHead v E T n) 0 ⟨F z, hy0⟩) = F z := by
    rw [stringSum, DirectSum.toModule_lof, LinearMap.comp_apply, Submodule.coe_subtype,
      Nat.cast_zero, add_zero, dividedPowerInt_zero, Module.End.one_apply]
  have h2 := congrArg (fun g => ((g 0 : stringHead v E T 0) : V))
    (h.bijective.1 (h1.trans hg.symm))
  simpa [DirectSum.lof_eq_of, hg0] using h2

namespace IsStringReversal

/-- `w F = -v E w`. -/
theorem apply_lower (hw : IsStringReversal r E F T w) (h : IsSl2 (r ^ 4) E F T) (x : V) :
    w (F x) = -(((r ^ 4 : Kˣ) : K) • E (w x)) := by
  have key : w ∘ₗ F = -(((r ^ 4 : Kˣ) : K) • (E ∘ₗ w)) := by
    refine h.ext_strings fun n a u han hu hTu => ?_
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply]
    rw [hw n a u han hu hTu, lower_dividedPowerInt h.not_root, map_smul, map_smul]
    rcases Nat.lt_or_ge a n with hlt | hge
    · have hE := h.raise_dividedPowerInt_succ hu hTu (n - (a + 1))
      rw [show n - (a + 1) + 1 = n - a by omega,
        show (n : ℤ) - ((n - (a + 1) : ℕ) : ℤ) = (a : ℤ) + 1 by omega] at hE
      rw [hw n (a + 1) u hlt hu hTu, hE, smul_smul, smul_smul, smul_smul, ← neg_smul]
      congr 1
      have e : ((r ^ (4 * (a + 1) + n ^ 2) : Kˣ) : K) =
          ((r ^ 4 : Kˣ) : K) * ((r ^ (4 * a + n ^ 2) : Kˣ) : K) := by
        rw [← Units.val_mul, ← pow_add]; congr 2; ring
      rw [e, pow_succ (-1 : K)]
      ring
    · rw [h.dividedPowerInt_eq_zero_of_lt hu hTu (show n < a + 1 by omega),
        show n - a = 0 by omega, Nat.cast_zero, dividedPowerInt_zero, Module.End.one_apply, hu]
      simp
  exact LinearMap.congr_fun key x

/-- `w E = -v⁻¹ F w`. -/
theorem apply_raise (hw : IsStringReversal r E F T w) (h : IsSl2 (r ^ 4) E F T) (x : V) :
    w (E x) = -((((r ^ 4)⁻¹ : Kˣ) : K) • F (w x)) := by
  have key : w ∘ₗ E = -((((r ^ 4)⁻¹ : Kˣ) : K) • (F ∘ₗ w)) := by
    refine h.ext_strings fun n a u han hu hTu => ?_
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply]
    rw [hw n a u han hu hTu, map_smul, lower_dividedPowerInt h.not_root]
    rcases a with _ | a
    · rw [Nat.cast_zero, dividedPowerInt_zero, Module.End.one_apply, hu, map_zero, Nat.sub_zero,
        h.dividedPowerInt_eq_zero_of_lt hu hTu (Nat.lt_succ_self n)]
      simp
    · rw [h.raise_dividedPowerInt_succ hu hTu a, map_smul,
        hw n a u (by omega) hu hTu, show n - (a + 1) + 1 = n - a by omega,
        show ((n - (a + 1) : ℕ) : ℤ) + 1 = (n : ℤ) - a by omega, smul_smul, smul_smul, smul_smul,
        ← neg_smul]
      congr 1
      have e : ((r ^ (4 * (a + 1) + n ^ 2) : Kˣ) : K) =
          ((r ^ 4 : Kˣ) : K) * ((r ^ (4 * a + n ^ 2) : Kˣ) : K) := by
        rw [← Units.val_mul, ← pow_add]; congr 2; ring
      rw [e, pow_succ (-1 : K)]
      have e2 : (((r ^ 4)⁻¹ : Kˣ) : K) * ((r ^ 4 : Kˣ) : K) = 1 := Units.inv_mul _
      linear_combination
        -((-1 : K) ^ a * ((r ^ (4 * a + n ^ 2) : Kˣ) : K) * qInt (r ^ 4) ((n : ℤ) - a)) * e2
  exact LinearMap.congr_fun key x

/-- `w` maps the vectors of weight `m` to vectors of weight `-m`. -/
theorem weight_apply (hw : IsStringReversal r E F T w) (h : IsSl2 (r ^ 4) E F T) {m : ℤ} {x : V}
    (hx : T x = (((r ^ 4) ^ m : Kˣ) : K) • x) :
    T (w x) = (((r ^ 4) ^ (-m) : Kˣ) : K) • w x := by
  have key : T ∘ₗ w ∘ₗ T = w := by
    refine h.ext_strings fun n a u han hu hTu => ?_
    simp only [LinearMap.comp_apply]
    rw [torus_dividedPowerInt h hTu, map_smul, map_smul, hw n a u han hu hTu, map_smul,
      torus_dividedPowerInt h hTu, smul_smul, smul_smul]
    congr 1
    have e : (((r ^ 4) ^ ((n : ℤ) - 2 * a) : Kˣ) : K) *
        (((r ^ 4) ^ ((n : ℤ) - 2 * ((n - a : ℕ) : ℤ)) : Kˣ) : K) = 1 := by
      rw [← Units.val_mul, ← zpow_add,
        show (n : ℤ) - 2 * a + ((n : ℤ) - 2 * ((n - a : ℕ) : ℤ)) = 0 by omega, zpow_zero,
        Units.val_one]
    linear_combination ((-1 : K) ^ a * ((r ^ (4 * a + n ^ 2) : Kˣ) : K)) * e
  have h1 := LinearMap.congr_fun key x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, map_smul, map_smul] at h1
  conv_rhs => rw [← h1, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one, one_smul]

/-- A weight vector that `w` sends to zero vanishes. -/
theorem eq_zero_of_apply_eq_zero (hw : IsStringReversal r E F T w) (h : IsSl2 (r ^ 4) E F T)
    {m : ℤ} {y : V} (hy : T y = (((r ^ 4) ^ m : Kˣ) : K) • y) (h0 : w y = 0) : y = 0 := by
  obtain ⟨N, hN⟩ := h.nilpotent_raise y
  induction N generalizing m y with
  | zero => simpa using hN
  | succ N ih =>
    have hEy : E y = 0 := by
      refine ih (h.weight_raise m y hy) ?_ ?_
      · rw [hw.apply_raise h, h0, map_zero, smul_zero, neg_zero]
      · rw [← Module.End.mul_apply, ← pow_succ]; exact hN
    rcases lt_or_ge m 0 with hm | hm
    · exact eq_zero_of_raise_eq_zero_of_neg h.not_root h.weight_lower h.comm h.nilpotent_lower hm
        hy hEy
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      have h1 := hw n 0 y (Nat.zero_le n) hEy hy
      rw [Nat.cast_zero, dividedPowerInt_zero, Module.End.one_apply, h0] at h1
      have hne : (-1 : K) ^ (0 : ℕ) * ((r ^ (4 * 0 + n ^ 2) : Kˣ) : K) ≠ 0 :=
        mul_ne_zero (by simp) (Units.ne_zero _)
      have h2 : dividedPowerInt (r ^ 4) F ((n - 0 : ℕ) : ℤ) y = 0 :=
        (smul_eq_zero.mp h1.symm).resolve_left hne
      rw [Nat.sub_zero] at h2
      have h3 := dividedPowerInt_raise_lower h.not_root h.weight_lower h.comm hy hEy le_rfl
      rw [h2, map_zero, Nat.sub_self, Nat.cast_zero, dividedPowerInt_zero,
        Module.End.one_apply] at h3
      exact h3.symm

end IsStringReversal

end Crystal
