/-
Local nilpotency of the zero modes on the lowering words modulo the radical.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringLevel
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Local nilpotency

The vectors killed by a power of `x^-_{i,0}` are stable under `x^-_{i,r}` by the quadratic
relation and under `x^-_{j,l}` by the Serre relation, so they are all vectors as soon as the
highest vector is one of them.  The raising modes shorten the words, so they are locally
nilpotent.

## Main statements

* `LoweringWord.exists_pow_lowerBar_eq_zero`, `LoweringWord.exists_pow_raiseBar_eq_zero`.
-/

namespace QuantumGroup

namespace QuantumAffine

namespace LoweringWord

open Module

section general

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {F X : Module.End ℂ W}

/-- The nilspace consists of the vectors killed by a power. -/
theorem mem_nilspace_iff {w : W} : w ∈ F.maxGenEigenspace 0 ↔ ∃ k : ℕ, (F ^ k) w = 0 := by
  rw [Module.End.mem_maxGenEigenspace]
  simp only [zero_smul, sub_zero]

/-- A vector lies in the nilspace as soon as its image does. -/
theorem mem_nilspace_of_apply_mem {w : W} (h : F w ∈ F.maxGenEigenspace 0) :
    w ∈ F.maxGenEigenspace 0 := by
  rw [mem_nilspace_iff] at h ⊢
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by rwa [pow_succ, Module.End.mul_apply]⟩

/-- An operator exchanged with `F` up to operators preserving the nilspace preserves it. -/
theorem mapsTo_nilspace_of_exchange {R : Module.End ℂ W} {c : ℂ} (h : F * X = c • (X * F) + R)
    (hR : ∀ z ∈ F.maxGenEigenspace 0, R z ∈ F.maxGenEigenspace 0) :
    ∀ z ∈ F.maxGenEigenspace 0, X z ∈ F.maxGenEigenspace 0 := by
  intro z hz
  obtain ⟨k, hk⟩ := mem_nilspace_iff.1 hz
  induction k generalizing z with
  | zero => simp_all
  | succ k ih =>
    have hk' : (F ^ k) (F z) = 0 := by rwa [← Module.End.mul_apply, ← pow_succ]
    refine mem_nilspace_of_apply_mem ?_
    have h' := LinearMap.congr_fun h z
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at h'
    rw [h']
    exact add_mem (Submodule.smul_mem _ _
      (ih (F z) (mem_nilspace_iff.2 ⟨k, hk'⟩) hk')) (hR z hz)

/-- An operator with a Serre relation against `F` preserves the nilspace. -/
theorem mapsTo_nilspace_of_serre (m : ℕ) (c : ℕ → ℂ) (hc : c m ≠ 0)
    (h : ∑ t ∈ Finset.range (m + 1), c t • (F ^ t * X * F ^ (m - t)) = 0) :
    ∀ z ∈ F.maxGenEigenspace 0, X z ∈ F.maxGenEigenspace 0 := by
  intro z hz
  obtain ⟨k, hk⟩ := mem_nilspace_iff.1 hz
  induction k using Nat.strong_induction_on generalizing z with
  | _ k ih =>
    rcases k with _ | k
    · simp_all
    have hpow : ∀ t, ∀ w ∈ F.maxGenEigenspace 0, (F ^ t) w ∈ F.maxGenEigenspace 0 := fun t w hw => by
      obtain ⟨a, ha⟩ := mem_nilspace_iff.1 hw
      refine mem_nilspace_iff.2 ⟨a, ?_⟩
      rw [← Module.End.mul_apply, ← pow_add, add_comm, pow_add, Module.End.mul_apply, ha, map_zero]
    have h' := LinearMap.congr_fun h z
    rw [Finset.sum_range_succ, LinearMap.add_apply, LinearMap.zero_apply, LinearMap.sum_apply,
      Nat.sub_self, pow_zero, mul_one, add_eq_zero_iff_eq_neg'] at h'
    have hmem : (F ^ m) (X z) ∈ F.maxGenEigenspace 0 := by
      refine (Submodule.smul_mem_iff _ hc).1 (?_ : c m • (F ^ m) (X z) ∈ _)
      rw [← Module.End.mul_apply, ← LinearMap.smul_apply, h']
      refine neg_mem (sum_mem fun t ht => ?_)
      rw [Finset.mem_range] at ht
      refine Submodule.smul_mem _ _ (hpow t _ ?_)
      have hz' : (F ^ k) ((F ^ (m - t)) z) = 0 := by
        rw [← Module.End.mul_apply, ← pow_add, show k + (m - t) = (m - t - 1) + (k + 1) by omega,
          pow_add, Module.End.mul_apply, hk, map_zero]
      exact ih k k.lt_succ_self _ (mem_nilspace_iff.2 ⟨k, hz'⟩) hz'
    obtain ⟨a, ha⟩ := mem_nilspace_iff.1 hmem
    exact mem_nilspace_iff.2 ⟨a + m, by
      rwa [pow_add, Module.End.mul_apply]⟩

end general

variable {I : Type*} [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {wt : I → ℤ} {η : I → ℤ → ℂ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {e : Basis (List (I × ℤ)) ℂ V}

/-- The Serre relation of one mode against a power of a zero mode. -/
theorem exists_serre_zero_mode {i j : I} (hij : i ≠ j) (l : ℤ) :
    ∃ (m : ℕ) (c : ℕ → ℂ), c m ≠ 0 ∧ ∑ t ∈ Finset.range (m + 1), c t •
      (lowerBar C q wt η e i 0 ^ t * lowerBar C q wt η e j l *
        lowerBar C q wt η e i 0 ^ (m - t)) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, C.serreExp i j = n + 1 := ⟨(-C.cartan i j).toNat, by
    have := C.cartan_nonpos i j hij; rw [CartanDatum.serreExp]; omega⟩
  refine ⟨n + 1, fun t => ((n + 1).factorial : ℂ) *
    ((-1 : ℂ) ^ t * qBinomial (qPow C q i) (n + 1) t), ?_, ?_⟩
  · dsimp only
    rw [qBinomial_self, mul_one]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) (pow_ne_zero _ (by simp))
  have h := (isDetecting_bar (C := C) (q := q) (wt := wt) (η := η) (e := e)).serre_eq_zero n
    (exchangeScalar_self i) (exchangeScalar_eq_pow hij hn) (fun _ => 0) l
  rw [Finset.sum_comm] at h
  refine (Eq.trans (Finset.sum_congr rfl fun t ht => ?_) h)
  rw [Finset.mem_range] at ht
  have hlist : ∀ π : Equiv.Perm (Fin (n + 1)),
      (List.ofFn fun p => (fun j l => lowerBar C q wt η e j l) i ((fun _ => (0 : ℤ)) (π p))) =
        List.replicate (n + 1) (lowerBar C q wt η e i 0) := fun _ => List.ofFn_const _ _
  rw [Finset.sum_congr rfl fun π _ => by
    rw [show (List.ofFn fun p => onQuotient (radical C q wt η e)
        ⟨lower e i ((fun _ => (0 : ℤ)) (π p)), lower_mem_preserving i _⟩) =
          List.replicate (n + 1) (lowerBar C q wt η e i 0) from hlist π, List.take_replicate,
      List.drop_replicate, List.prod_replicate, List.prod_replicate, min_eq_left (by omega)],
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rfl

/-- The nilspace of a zero mode is stable under all lowering modes. -/
theorem lowerBar_mem_nilspace (i j : I) (l : ℤ) :
    ∀ z ∈ (lowerBar C q wt η e i 0).maxGenEigenspace 0,
      lowerBar C q wt η e j l z ∈ (lowerBar C q wt η e i 0).maxGenEigenspace 0 := by
  rcases eq_or_ne i j with rfl | hij
  swap
  · obtain ⟨m, c, hc, h⟩ := exists_serre_zero_mode (C := C) (q := q) (wt := wt) (η := η) (e := e) hij l
    exact mapsTo_nilspace_of_serre m c hc h
  set t := exchangeScalar C q i i
  have ht : t ≠ 0 := Units.ne_zero _
  have hq : ∀ r s, lowerBar C q wt η e i (r + 1) * lowerBar C q wt η e i s -
      t • (lowerBar C q wt η e i s * lowerBar C q wt η e i (r + 1)) =
      t • (lowerBar C q wt η e i r * lowerBar C q wt η e i (s + 1)) -
        lowerBar C q wt η e i (s + 1) * lowerBar C q wt η e i r := lowerBar_quadratic i i
  have hone : ∀ z ∈ (lowerBar C q wt η e i 0).maxGenEigenspace 0,
      lowerBar C q wt η e i 1 z ∈ (lowerBar C q wt η e i 0).maxGenEigenspace 0 := by
    refine mapsTo_nilspace_of_exchange (c := t⁻¹) (R := 0) ?_ fun _ _ => zero_mem _
    have h := hq 0 0
    simp only [zero_add] at h
    have h2 : lowerBar C q wt η e i 1 * lowerBar C q wt η e i 0 =
        t • (lowerBar C q wt η e i 0 * lowerBar C q wt η e i 1) := by
      refine smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) ?_
      linear_combination (norm := module) h
    rw [h2, smul_smul, inv_mul_cancel₀ ht, one_smul, add_zero]
  have hneg : ∀ z ∈ (lowerBar C q wt η e i 0).maxGenEigenspace 0,
      lowerBar C q wt η e i (-1) z ∈ (lowerBar C q wt η e i 0).maxGenEigenspace 0 := by
    refine mapsTo_nilspace_of_exchange (c := t) (R := 0) ?_ fun _ _ => zero_mem _
    have h := hq (-1) (-1)
    simp only [neg_add_cancel] at h
    refine smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) ?_
    linear_combination (norm := module) h
  induction l using Int.induction_on with
  | zero =>
    intro z hz
    obtain ⟨k, hk⟩ := mem_nilspace_iff.1 hz
    refine mem_nilspace_iff.2 ⟨k, ?_⟩
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hk, map_zero]
  | succ r ih =>
    refine mapsTo_nilspace_of_exchange (c := t⁻¹)
      (R := t⁻¹ • (lowerBar C q wt η e i 1 * lowerBar C q wt η e i r) -
        lowerBar C q wt η e i r * lowerBar C q wt η e i 1) ?_ fun z hz =>
      sub_mem (Submodule.smul_mem _ _ (hone _ (ih z hz))) (ih _ (hone z hz))
    have h := congrArg (t⁻¹ • ·) (hq r 0)
    simp only [zero_add, smul_sub, smul_smul, inv_mul_cancel₀ ht, one_smul] at h
    linear_combination (norm := module) -h
  | pred r ih =>
    refine mapsTo_nilspace_of_exchange (c := t)
      (R := t • (lowerBar C q wt η e i (-1) * lowerBar C q wt η e i (-r)) -
        lowerBar C q wt η e i (-r) * lowerBar C q wt η e i (-1)) ?_ fun z hz =>
      sub_mem (Submodule.smul_mem _ _ (hneg _ (ih z hz))) (ih _ (hneg z hz))
    have h := hq (-1) (-(r : ℤ) - 1)
    rw [neg_add_cancel, sub_add_cancel] at h
    linear_combination (norm := module) h

/-- **Local nilpotency of a zero lowering mode.** -/
theorem exists_pow_lowerBar_eq_zero {i : I} {N : ℕ}
    (hvac : (lower e i 0 ^ N) (e []) ∈ radical C q wt η e) (z : V ⧸ radical C q wt η e) :
    ∃ r, (lowerBar C q wt η e i 0 ^ r) z = 0 := by
  refine mem_nilspace_iff.1 ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  have hle : Submodule.span ℂ (Set.range e) ≤ ((lowerBar C q wt η e i 0).maxGenEigenspace 0).comap
      (Submodule.mkQ (radical C q wt η e)) := Submodule.span_le.2 ?_
  · exact hle (e.mem_span y)
  rintro _ ⟨w, rfl⟩
  show (Submodule.Quotient.mk (e w) : V ⧸ radical C q wt η e) ∈
    (lowerBar C q wt η e i 0).maxGenEigenspace 0
  induction w with
  | nil =>
    refine mem_nilspace_iff.2 ⟨N, ?_⟩
    have h : ∀ k : ℕ, (lowerBar C q wt η e i 0 ^ k) (Submodule.Quotient.mk (e [])) =
        (Submodule.Quotient.mk ((lower e i 0 ^ k) (e [])) : V ⧸ radical C q wt η e) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, ih, lowerBar_mk, Module.End.mul_apply]
    rw [h]
    exact (Submodule.Quotient.mk_eq_zero _).2 hvac
  | cons a w ih =>
    rw [← lower_basis, ← lowerBar_mk]
    exact lowerBar_mem_nilspace i a.1 a.2 _ ih

/-- **Local nilpotency of a raising mode.** -/
theorem exists_pow_raiseBar_eq_zero [Fintype I] (p : I) (a : ℤ) (z : V ⧸ radical C q wt η e) :
    ∃ r, (raiseBar C q wt η e p a ^ r) z = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨n, hn⟩ : ∃ n, y ∈ atMost e n := by
    refine ⟨(e.repr y).support.sup List.length, ?_⟩
    refine Submodule.span_mono (Set.image_mono fun w hw => ?_) (e.mem_span_repr_support y)
    exact Finset.le_sup (f := List.length) (Finset.mem_coe.1 hw)
  refine ⟨n + 1, ?_⟩
  induction n generalizing y with
  | zero =>
    have h : atMost e 0 ≤ Submodule.span ℂ {e []} := Submodule.span_mono (by
      rintro _ ⟨w, hw, rfl⟩
      rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hw)]
      rfl)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (h hn)
    rw [pow_one, Submodule.mkQ_apply, raiseBar_mk, map_smul, raise_basis_nil, smul_zero,
      Submodule.Quotient.mk_zero]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, Submodule.mkQ_apply, raiseBar_mk]
    exact ih _ (raise_mem_atMost p a hn)

end LoweringWord

end QuantumAffine

end QuantumGroup
