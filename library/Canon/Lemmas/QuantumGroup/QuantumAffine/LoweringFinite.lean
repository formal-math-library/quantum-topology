/-
Finite dimension of the lowering words modulo the radical.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringNilpotent
import Canon.Lemmas.QuantumGroup.QuantumAffine.HighestWeightVector
import Canon.Lemmas.QuantumLoop.DrinfeldPolynomial
import Canon.Lemmas.RootSystem.FiniteType

/-!
# Finite dimension

The zero modes of one colour act as `U_q(sl 2)` and both are locally nilpotent, so the contents
with a nonzero class are stable under the simple reflections of their weights.  For finite type
there are then finitely many of them, each with a finitely generated part.

## Main statements

* `LoweringWord.gradedBar_reflect_ne_bot`, `LoweringWord.finite_quotient`.
-/

namespace QuantumGroup

namespace QuantumAffine

namespace LoweringWord

open Module

variable {I : Type*} [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {wt : I → ℤ} {η : I → ℤ → ℂ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {e : Basis (List (I × ℤ)) ℂ V}

/-- A zero mode passes a lowering zero mode of its colour. -/
theorem kBar_mul_lowerBar (s : ℤˣ) (i : I) :
    kBar C q wt η e s i * lowerBar C q wt η e i 0 =
      ((qPow C q i : ℂ) ^ (-(2 * (s : ℤ)))) •
        (lowerBar C q wt η e i 0 * kBar C q wt η e s i) := by
  unfold kBar lowerBar
  rw [← map_mul, ← map_mul, ← map_smul]
  refine congrArg _ (Subtype.ext ?_)
  simpa [C.cartan_diag, mul_comm] using kOp_mul_lower (C := C) (q := q) (wt := wt) (e := e) s i i 0

/-- A zero mode passes a raising zero mode of its colour. -/
theorem kBar_mul_raiseBar (s : ℤˣ) (i : I) :
    kBar C q wt η e s i * raiseBar C q wt η e i 0 =
      ((qPow C q i : ℂ) ^ (2 * (s : ℤ))) •
        (raiseBar C q wt η e i 0 * kBar C q wt η e s i) := by
  unfold kBar raiseBar
  rw [← map_mul, ← map_mul, ← map_smul]
  refine congrArg _ (Subtype.ext ?_)
  simpa [C.cartan_diag, mul_comm] using
    kOp_mul_raise (C := C) (q := q) (wt := wt) (η := η) (e := e) s i i 0

/-- The zero modes of opposite signs are inverse on classes. -/
theorem kBar_mul_kBar_neg (s : ℤˣ) (i : I) :
    kBar C q wt η e (-s) i * kBar C q wt η e s i = 1 := by
  unfold kBar
  rw [← map_mul, ← map_one (onQuotient (radical C q wt η e))]
  refine congrArg _ (Subtype.ext ?_)
  simpa using kOp_mul_kOp_neg (C := C) (q := q) (wt := wt) (e := e) (-s) i

/-- The commutator of the zero modes of one colour. -/
theorem raiseBar_lowerBar_comm (i : I) :
    raiseBar C q wt η e i 0 * lowerBar C q wt η e i 0 -
        lowerBar C q wt η e i 0 * raiseBar C q wt η e i 0 =
      ((qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹)⁻¹ •
        (kBar C q wt η e 1 i - kBar C q wt η e (-1) i) := by
  unfold kBar raiseBar lowerBar
  rw [← map_mul, ← map_mul, ← map_sub, ← map_sub, ← map_smul]
  refine congrArg _ (Subtype.ext ?_)
  have h := raise_mul_lower (C := C) (q := q) (wt := wt) (η := η) (e := e) i i 0 0
  simp only [if_true, psi, add_zero, cartan_zero] at h
  simp [h]

/-- A power of lowering adds a multiple of a simple root. -/
theorem pow_lowerBar_mem_gradedBar (i : I) (k : ℕ) {ν : I → ℤ} {z : V ⧸ radical C q wt η e}
    (hz : z ∈ gradedBar C q wt η e ν) :
    (lowerBar C q wt η e i 0 ^ k) z ∈ gradedBar C q wt η e (ν + (k : ℤ) • Pi.single i 1) := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_smul, one_smul, ← add_assoc]
    exact lowerBar_mem_gradedBar i 0 ih

/-- A power of raising subtracts a multiple of a simple root. -/
theorem pow_raiseBar_mem_gradedBar (i : I) (k : ℕ) {ν : I → ℤ} {z : V ⧸ radical C q wt η e}
    (hz : z ∈ gradedBar C q wt η e ν) :
    (raiseBar C q wt η e i 0 ^ k) z ∈ gradedBar C q wt η e (ν - (k : ℤ) • Pi.single i 1) := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_smul, one_smul, ← sub_sub]
    exact raiseBar_mem_gradedBar i 0 ih

variable [Fintype I]

/-- **The contents with a nonzero class are stable under reflection.** -/
theorem gradedBar_reflect_ne_bot (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hnil : ∀ z : V ⧸ radical C q wt η e, ∃ r, (lowerBar C q wt η e i 0 ^ r) z = 0)
    {ν : I → ℤ} (hν : gradedBar C q wt η e ν ≠ ⊥) :
    gradedBar C q wt η e (ν + (wt i - C.toWeight ν i) • Pi.single i 1) ≠ ⊥ := by
  set Q : ℂ := (qPow C q i : ℂ) with hQdef
  have hQ0 : Q ≠ 0 := Units.ne_zero _
  have hQ : ∀ n : ℕ, n ≠ 0 → Q ^ n ≠ 1 := fun n hn h => hn (by
    have := qPow_zpow_injective (C := C) hq i (a₁ := (n : ℤ)) (a₂ := 0) (by simpa using h)
    exact_mod_cast this)
  have hw : ∀ k : ℤ, C.toWeight (ν + k • Pi.single i 1) i = C.toWeight ν i + 2 * k := fun k => by
    rw [C.toWeight_add, C.toWeight_smul, C.toWeight_single]
    simp [CartanDatum.simpleRoot, C.cartan_diag, mul_comm]
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hν
  set F := lowerBar C q wt η e i 0
  set E := raiseBar C q wt η e i 0
  classical
  have last : ∀ (T : Module.End ℂ (V ⧸ radical C q wt η e)), (∃ r, (T ^ r) v = 0) →
      ∃ s, (T ^ s) v ≠ 0 ∧ T ((T ^ s) v) = 0 := fun T hT => by
    obtain ⟨s, hs⟩ : ∃ s, Nat.find hT = s + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      have h := Nat.find_spec hT
      rw [h0] at h
      exact hv0 (by simpa using h)
    refine ⟨s, Nat.find_min hT (by omega), ?_⟩
    rw [← Module.End.mul_apply, ← pow_succ', ← hs]
    exact Nat.find_spec hT
  rw [Submodule.ne_bot_iff]
  rcases le_total 0 (wt i - C.toWeight ν i) with hpos | hneg
  · obtain ⟨s, hs, hEs⟩ := last E (exists_pow_raiseBar_eq_zero i 0 v)
    have hwv := pow_raiseBar_mem_gradedBar i s hv
    have hk : kBar C q wt η e 1 i ((E ^ s) v) =
        Q ^ (wt i - C.toWeight ν i + 2 * (s : ℤ)) • (E ^ s) v := by
      rw [kBar_apply 1 i hwv, Units.val_zpow_eq_zpow_val, sub_eq_add_neg ν, ← neg_smul, hw]
      congr 2
      simp only [Units.val_one]
      ring
    obtain ⟨m, hm, hmne, -⟩ := QuantumLoop.exists_natCast_eq_of_pow_apply_eq_zero hQ0 hQ
      (e := E) (f := F) (k := kBar C q wt η e 1 i) (k' := kBar C q wt η e (-1) i)
      (by rw [kBar_mul_lowerBar]; simp [Q, F, zpow_ofNat])
      (kBar_mul_kBar_neg 1 i) (raiseBar_lowerBar_comm i) hs hEs hk (hnil _)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = wt i - C.toWeight ν i + s :=
      ⟨(wt i - C.toWeight ν i + s).toNat, Int.toNat_of_nonneg (by omega)⟩
    refine ⟨(F ^ n) ((E ^ s) v), ?_, fun h => hmne ?_⟩
    · have h := pow_lowerBar_mem_gradedBar i n hwv
      rwa [hn, sub_add, ← sub_smul, show (s : ℤ) - (wt i - C.toWeight ν i + s) =
        -(wt i - C.toWeight ν i) by ring, neg_smul, sub_neg_eq_add] at h
    · rw [show m = (m - n) + n by omega, pow_add, Module.End.mul_apply, h, map_zero]
  · obtain ⟨s, hs, hFs⟩ := last F (hnil v)
    have hwv := pow_lowerBar_mem_gradedBar i s hv
    have hk : kBar C q wt η e (-1) i ((F ^ s) v) =
        Q ^ (-(wt i - C.toWeight ν i) + 2 * (s : ℤ)) • (F ^ s) v := by
      rw [kBar_apply (-1) i hwv, Units.val_zpow_eq_zpow_val, hw]
      congr 2
      simp only [Units.val_neg, Units.val_one]
      ring
    have hFE : F * E - E * F =
        (Q - Q⁻¹)⁻¹ • (kBar C q wt η e (-1) i - kBar C q wt η e 1 i) := by
      linear_combination (norm := module)
        -(raiseBar_lowerBar_comm (C := C) (q := q) (wt := wt) (η := η) (e := e) i)
    obtain ⟨m, hm, hmne, -⟩ := QuantumLoop.exists_natCast_eq_of_pow_apply_eq_zero hQ0 hQ
      (e := F) (f := E) (k := kBar C q wt η e (-1) i) (k' := kBar C q wt η e 1 i)
      (by rw [kBar_mul_raiseBar]; simp [Q, E, zpow_ofNat])
      (by simpa using kBar_mul_kBar_neg (C := C) (q := q) (wt := wt) (η := η) (e := e) (-1) i)
      hFE
      hs hFs hk (exists_pow_raiseBar_eq_zero i 0 _)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -(wt i - C.toWeight ν i) + s :=
      ⟨(-(wt i - C.toWeight ν i) + s).toNat, Int.toNat_of_nonneg (by omega)⟩
    refine ⟨(E ^ n) ((F ^ s) v), ?_, fun h => hmne ?_⟩
    · have h := pow_raiseBar_mem_gradedBar i n hwv
      rwa [hn, add_sub_assoc, ← sub_smul, show (s : ℤ) - (-(wt i - C.toWeight ν i) + s) =
        wt i - C.toWeight ν i by ring] at h
    · rw [show m = (m - n) + n by omega, pow_add, Module.End.mul_apply, h, map_zero]

/-- **Finite dimension.** -/
theorem finite_quotient (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hwt : ∀ i, 0 ≤ wt i)
    (hnil : ∀ (i : I) (z : V ⧸ radical C q wt η e), ∃ r, (lowerBar C q wt η e i 0 ^ r) z = 0)
    (hfg : ∀ ν, (gradedBar C q wt η e ν).FG) :
    Module.Finite ℂ (V ⧸ radical C q wt η e) := by
  have hS := hC.finite_of_reflection_stable (x := wt) hwt
    (S := {ν | gradedBar C q wt η e ν ≠ ⊥})
    (fun ν hν => by_contra fun h => hν (gradedBar_eq_bot_of_not_nonneg h))
    (fun ν hν i => gradedBar_reflect_ne_bot hq i (hnil i) hν)
  have : Finite {ν // gradedBar C q wt η e ν ≠ ⊥} := hS.2.to_subtype
  have htop : (⊤ : Submodule ℂ (V ⧸ radical C q wt η e)) =
      ⨆ ν : {ν // gradedBar C q wt η e ν ≠ ⊥}, gradedBar C q wt η e ν := by
    refine le_antisymm ?_ le_top
    rw [← iSup_gradedBar]
    refine iSup_le fun ν => ?_
    by_cases h : gradedBar C q wt η e ν = ⊥
    · rw [h]; exact bot_le
    · exact le_iSup (fun ν : {ν // gradedBar C q wt η e ν ≠ ⊥} => gradedBar C q wt η e ν) ⟨ν, h⟩
  exact ⟨htop ▸ Submodule.fg_iSup _ fun ν => hfg ν⟩

end LoweringWord

end QuantumAffine

end QuantumGroup
