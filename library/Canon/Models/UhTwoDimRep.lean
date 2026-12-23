import Canon.Lemmas.QuantumSl2.UhTwoDimRep
import Mathlib.Algebra.Module.Torsion.Pi
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.LaurentSeries

noncomputable section

open PowerSeries QuantumSl2 Matrix

namespace UhTwoDimRep

section

attribute [local instance] vecModule vecTower

/-- Sequences `ℕ → ℚ⟦h⟧²` as a `U_h`-module, `U_h` acting on each term by `uhRep`
(an abbrev, never registered as an instance). -/
abbrev seqModule : Module Uh (ℕ → Fin 2 → ℚ⟦X⟧) := inferInstance

/-- The scalar tower `(c • x) • s = c • (x • s)` for the termwise action on sequences. -/
theorem seqTower : @IsScalarTower ℚ⟦X⟧ Uh (ℕ → Fin 2 → ℚ⟦X⟧) _ seqModule.toSMul _ :=
  inferInstance

end

/-- Congruence modulo `I^n` in `ℚ⟦h⟧²` is congruence of both coordinates. -/
theorem smodEq_vec_iff {n : ℕ} {x y : Fin 2 → ℚ⟦X⟧} :
    x ≡ y [SMOD ((Ideal.span {X} : Ideal ℚ⟦X⟧) ^ n • ⊤ : Submodule ℚ⟦X⟧ (Fin 2 → ℚ⟦X⟧))] ↔
      ∀ i, x i ≡ y i [SMOD ((Ideal.span {X} : Ideal ℚ⟦X⟧) ^ n • ⊤ : Submodule ℚ⟦X⟧ ℚ⟦X⟧)] := by
  constructor
  · intro h i
    have h' := h.map (LinearMap.proj i : (Fin 2 → ℚ⟦X⟧) →ₗ[ℚ⟦X⟧] ℚ⟦X⟧)
    rw [Submodule.map_smul''] at h'
    exact h'.mono (Submodule.smul_mono le_rfl le_top)
  · intro h
    rw [SModEq.sub_mem]
    have hs : x - y = ∑ i, LinearMap.single ℚ⟦X⟧ (fun _ : Fin 2 => ℚ⟦X⟧) i (x i - y i) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hs]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hi := Submodule.mem_map_of_mem
      (f := LinearMap.single ℚ⟦X⟧ (fun _ : Fin 2 => ℚ⟦X⟧) i) ((SModEq.sub_mem).1 (h i))
    rw [Submodule.map_smul''] at hi
    exact Submodule.smul_mono le_rfl le_top hi

/-- `ℚ⟦h⟧²` is h-adically complete and separated. -/
theorem isAdicComplete_vec :
    IsAdicComplete (Ideal.span {X} : Ideal ℚ⟦X⟧) (Fin 2 → ℚ⟦X⟧) :=
  { toIsHausdorff := IsHausdorff.of_isTorsionFree _ _ (by
      rw [Ne, Ideal.span_singleton_eq_top]
      exact fun h => by simpa using isUnit_constantCoeff _ h)
    toIsPrecomplete := ⟨fun f hf => by
      have hc (i : Fin 2) := IsPrecomplete.prec (inferInstance :
        IsPrecomplete (Ideal.span {X} : Ideal ℚ⟦X⟧) ℚ⟦X⟧)
        (f := fun n => f n i) fun hmn => smodEq_vec_iff.1 (hf hmn) i
      choose L hL using hc
      exact ⟨L, fun n => smodEq_vec_iff.2 fun i => hL i n⟩⟩ }

/-- In `ℚ⟦h⟧`, congruence modulo `h^n` is divisibility of the difference by `h^n`. -/
theorem smodEq_pow_iff_dvd {n : ℕ} {a b : ℚ⟦X⟧} :
    a ≡ b [SMOD ((Ideal.span {X} : Ideal ℚ⟦X⟧) ^ n • ⊤ : Submodule ℚ⟦X⟧ ℚ⟦X⟧)] ↔
      (X : ℚ⟦X⟧) ^ n ∣ a - b := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

/-- A sequence in `ℚ⟦h⟧²` lies in `h^n (ℕ → ℚ⟦h⟧²)` exactly when every coordinate of every term
is divisible by `h^n`; the converse direction divides each coordinate by `h^n`. -/
theorem mem_pow_smul_top_seq_iff {n : ℕ} {x : ℕ → Fin 2 → ℚ⟦X⟧} :
    x ∈ ((Ideal.span {X} : Ideal ℚ⟦X⟧) ^ n • ⊤ : Submodule ℚ⟦X⟧ (ℕ → Fin 2 → ℚ⟦X⟧)) ↔
      ∀ k i, (X : ℚ⟦X⟧) ^ n ∣ x k i := by
  constructor
  · intro hx k i
    have h := Submodule.mem_map_of_mem
      (f := (LinearMap.proj i : (Fin 2 → ℚ⟦X⟧) →ₗ[ℚ⟦X⟧] ℚ⟦X⟧) ∘ₗ LinearMap.proj k) hx
    rw [Submodule.map_smul''] at h
    have h' := Submodule.smul_mono le_rfl le_top h
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h'
    simpa using h'
  · intro h
    choose y hy using h
    have hx : x = ((X : ℚ⟦X⟧) ^ n) • fun k i => y k i := by
      ext k i : 2
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hy k i
    rw [hx]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self X) n)
      Submodule.mem_top

/-- Congruence modulo `h^n` in `ℕ → ℚ⟦h⟧²` is congruence of every coordinate of every term. -/
theorem smodEq_seq_iff {n : ℕ} {x y : ℕ → Fin 2 → ℚ⟦X⟧} :
    x ≡ y [SMOD ((Ideal.span {X} : Ideal ℚ⟦X⟧) ^ n • ⊤ : Submodule ℚ⟦X⟧ (ℕ → Fin 2 → ℚ⟦X⟧))] ↔
      ∀ k i, x k i ≡ y k i
        [SMOD ((Ideal.span {X} : Ideal ℚ⟦X⟧) ^ n • ⊤ : Submodule ℚ⟦X⟧ ℚ⟦X⟧)] := by
  rw [SModEq.sub_mem, mem_pow_smul_top_seq_iff]
  simp only [smodEq_pow_iff_dvd, Pi.sub_apply]

/-- `ℕ → ℚ⟦h⟧²` is h-adically complete and separated, although it is not finitely generated:
both are checked on each coordinate of each term. -/
theorem isAdicComplete_seq :
    IsAdicComplete (Ideal.span {X} : Ideal ℚ⟦X⟧) (ℕ → Fin 2 → ℚ⟦X⟧) :=
  { toIsHausdorff := ⟨fun x hx => by
      ext k i j
      rw [Pi.zero_apply, Pi.zero_apply, map_zero]
      exact X_pow_dvd_iff.1 (mem_pow_smul_top_seq_iff.1 ((SModEq.zero).1 (hx (j + 1))) k i) j
        (Nat.lt_succ_self j)⟩
    toIsPrecomplete := ⟨fun {f} hf => by
      have hc (k : ℕ) (i : Fin 2) := IsPrecomplete.prec (inferInstance :
        IsPrecomplete (Ideal.span {X} : Ideal ℚ⟦X⟧) ℚ⟦X⟧)
        (f := fun n => f n k i) fun hmn => smodEq_seq_iff.1 (hf hmn) k i
      choose L hL using hc
      exact ⟨L, fun n => smodEq_seq_iff.2 fun k i => hL k i n⟩⟩ }

/-- `ℚ((h))` is not h-adically separated, hence not h-adically complete: `1 = h^n · h^{-n}` lies
in `h^n ℚ((h))` for every `n`. -/
theorem not_isAdicComplete_laurent :
    ¬ IsAdicComplete (Ideal.span {X} : Ideal ℚ⟦X⟧) (LaurentSeries ℚ) := by
  intro h
  have h1 : (1 : LaurentSeries ℚ) = 0 := h.toIsHausdorff.haus 1 fun n => by
    rw [SModEq.sub_mem, sub_zero]
    have hx : ((X : ℚ⟦X⟧) ^ n) • (HahnSeries.single (-(n : ℤ)) (1 : ℚ) : LaurentSeries ℚ) = 1 := by
      rw [Algebra.smul_def, map_pow, HahnSeries.algebraMap_apply', Algebra.algebraMap_self,
        RingHom.id_apply, HahnSeries.ofPowerSeries_X,
        HahnSeries.single_pow, HahnSeries.single_mul_single]
      simp
    rw [← hx]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self X) n)
      Submodule.mem_top
  exact one_ne_zero h1

end UhTwoDimRep

end
