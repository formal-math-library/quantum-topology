/-
Algebra of the local ring of a plane curve germ.
-/
import Canon.Lemmas.PlaneCurve.Units
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Nakayama

/-!
# Convergent series and finite colength

Modulo each power of the maximal ideal `(x, y)` the ring `ℂ{x, y}` is spanned by polynomials,
and an ideal of colength `n` in the local ring of a germ contains the
`n`-th power of the maximal ideal.

## Main results

* `PlaneCurve.exists_fg_le_adjoin_sup_pow`.
* `PlaneCurve.maximalIdeal_pow_le_of_rank_eq`.
-/

open MvPowerSeries Finset
open scoped BigOperators

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace PlaneCurve

/-- The ideal `(x, y)` of `ℂ{x, y}`. -/
noncomputable abbrev origin : Ideal convergentSeries :=
  Ideal.span {X 0, X 1}

theorem constantCoeff_eq_zero_of_mem_origin {g : convergentSeries} (hg : g ∈ origin) :
    constantCoeff (g : MvPowerSeries (Fin 2) ℂ) = 0 := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hg
  simp [X]

/-- A convergent series is its constant term plus a combination of `x` and `y`. -/
theorem exists_eq_algebraMap_add (g : convergentSeries) :
    ∃ a b : convergentSeries,
      g = algebraMap ℂ convergentSeries (constantCoeff (g : MvPowerSeries (Fin 2) ℂ)) +
        (X 0 * a + X 1 * b) := by
  classical
  obtain ⟨r, hr, C, hC⟩ := g.2
  have hshift : ∀ (i : Fin 2) (d : Fin 2 →₀ ℕ),
      ‖coeff (d + Finsupp.single i 1) (g : MvPowerSeries (Fin 2) ℂ)‖ * r ^ (d 0 + d 1) ≤
        C / r := by
    intro i d
    have h := hC (d + Finsupp.single i 1)
    have hd : (d + Finsupp.single i 1 : Fin 2 →₀ ℕ) 0 + (d + Finsupp.single i 1 : Fin 2 →₀ ℕ) 1 =
        d 0 + d 1 + 1 := by
      fin_cases i <;> simp <;> omega
    rw [hd, pow_succ, ← mul_assoc] at h
    rwa [le_div_iff₀ hr]
  have hC0 : 0 ≤ C / r := div_nonneg
    ((mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)).trans (hC 0)) hr.le
  let a : MvPowerSeries (Fin 2) ℂ := fun d => coeff (d + Finsupp.single 0 1) g.1
  let b : MvPowerSeries (Fin 2) ℂ := fun d =>
    if d 0 = 0 then coeff (d + Finsupp.single 1 1) g.1 else 0
  have ha : IsConvergent a := ⟨r, hr, C / r, fun d => hshift 0 d⟩
  have hb : IsConvergent b := ⟨r, hr, C / r, fun d => by
    show ‖if d 0 = 0 then coeff (d + Finsupp.single 1 1) g.1 else 0‖ * r ^ (d 0 + d 1) ≤ C / r
    split_ifs
    · exact hshift 1 d
    · rwa [norm_zero, zero_mul]⟩
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext (MvPowerSeries.ext fun d => ?_)⟩
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, map_add,
    MvPowerSeries.algebraMap_apply, X, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul,
    MvPowerSeries.coeff_C, Algebra.algebraMap_self, RingHom.id_apply, one_mul]
  show coeff d g.1 = (if d = 0 then constantCoeff g.1 else 0) +
    ((if Finsupp.single 0 1 ≤ d then coeff (d - Finsupp.single 0 1 + Finsupp.single 0 1) g.1 else 0) +
      if Finsupp.single 1 1 ≤ d then
        (if (d - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0 = 0 then
          coeff (d - Finsupp.single 1 1 + Finsupp.single 1 1) g.1 else 0) else 0)
  by_cases hd : d = 0
  · subst hd
    simp
  · rw [if_neg hd, zero_add]
    by_cases h0 : d 0 = 0
    · have h1 : 1 ≤ d 1 := by
        by_contra h
        exact hd (Finsupp.ext fun i => by fin_cases i <;> simp <;> omega)
      rw [if_neg (fun h => by simpa [h0] using h 0), zero_add,
        if_pos (Finsupp.single_le_iff.2 h1), if_pos (by simp [h0]),
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h1)]
    · have h1 : 1 ≤ d 0 := Nat.pos_of_ne_zero h0
      rw [if_pos (Finsupp.single_le_iff.2 h1), tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h1)]
      by_cases hs : Finsupp.single 1 1 ≤ d
      · rw [if_pos hs, if_neg (by simpa using h0), add_zero]
      · rw [if_neg hs, add_zero]

/-- A series lies in `(x, y)` when its constant term vanishes. -/
theorem mem_origin_of_constantCoeff_eq_zero {g : convergentSeries}
    (hg : constantCoeff (g : MvPowerSeries (Fin 2) ℂ) = 0) : g ∈ origin := by
  obtain ⟨a, b, h⟩ := exists_eq_algebraMap_add g
  rw [hg, map_zero, zero_add] at h
  rw [h, Ideal.mem_span_pair]
  exact ⟨a, b, by ring⟩

/-- The complex span of `x` and `y`. -/
noncomputable abbrev linearSeries : Submodule ℂ convergentSeries :=
  Submodule.span ℂ {X 0, X 1}

theorem linearSeries_le_origin : linearSeries ≤ origin.restrictScalars ℂ :=
  Submodule.span_le.2 fun _ hx => Ideal.subset_span hx

theorem linearSeries_pow_le_origin (N : ℕ) :
    linearSeries ^ N ≤ (origin ^ N).restrictScalars ℂ := by
  induction N with
  | zero => intro x _; simp [Ideal.one_eq_top]
  | succ N ih =>
    rw [pow_succ]
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    rw [Submodule.restrictScalars_mem, pow_succ]
    exact Ideal.mul_mem_mul (ih ha) (linearSeries_le_origin hb)

/-- Modulo the next power of `(x, y)`, the elements of a power are homogeneous polynomials. -/
theorem origin_pow_le (N : ℕ) : (origin ^ N).restrictScalars ℂ ≤
    linearSeries ^ N ⊔ (origin ^ (N + 1)).restrictScalars ℂ := by
  induction N with
  | zero =>
    intro g _
    obtain ⟨a, b, h⟩ := exists_eq_algebraMap_add g
    rw [h]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [Submodule.pow_zero]
      exact Submodule.algebraMap_mem _
    · rw [Submodule.restrictScalars_mem, pow_one, Ideal.mem_span_pair]
      exact ⟨a, b, by ring⟩
  | succ N ih =>
    intro x hx
    rw [Submodule.restrictScalars_mem, pow_succ] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem u hu v hv =>
      obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hv
      obtain ⟨a', a'', hA⟩ := exists_eq_algebraMap_add a
      obtain ⟨b', b'', hB⟩ := exists_eq_algebraMap_add b
      set ca := constantCoeff (a : MvPowerSeries (Fin 2) ℂ)
      set cb := constantCoeff (b : MvPowerSeries (Fin 2) ℂ)
      obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 (ih (Submodule.restrictScalars_mem _ _ _ |>.2 hu))
      have hlin : ca • X 0 + cb • X 1 ∈ linearSeries :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hrest : a * X 0 + b * X 1 - (ca • X 0 + cb • X 1) ∈ origin ^ 2 := by
        have e : a * X 0 + b * X 1 - (ca • X 0 + cb • X 1) =
            (X 0 * a' + X 1 * a'') * X 0 + (X 0 * b' + X 1 * b'') * X 1 := by
          rw [Algebra.smul_def, Algebra.smul_def]
          conv_lhs => rw [hA, hB]
          ring
        have h1 : X 0 * a' + X 1 * a'' ∈ origin := Ideal.mem_span_pair.2 ⟨a', a'', by ring⟩
        have h2 : X 0 * b' + X 1 * b'' ∈ origin := Ideal.mem_span_pair.2 ⟨b', b'', by ring⟩
        rw [e, sq]
        exact Ideal.add_mem _ (Ideal.mul_mem_mul h1 (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_mul h2 (Ideal.subset_span (by simp)))
      have hs' : s ∈ origin ^ N := linearSeries_pow_le_origin N hs
      rw [show u * (a * X 0 + b * X 1) = s * (ca • X 0 + cb • X 1) +
        (s * (a * X 0 + b * X 1 - (ca • X 0 + cb • X 1)) + t * (a * X 0 + b * X 1)) by
          rw [← hst]; ring]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [pow_succ]
        exact Submodule.mul_mem_mul hs hlin
      · rw [Submodule.restrictScalars_mem]
        refine Ideal.add_mem _ ?_ ?_
        · rw [show N + 1 + 1 = N + 2 from rfl, pow_add]
          exact Ideal.mul_mem_mul hs' hrest
        · rw [pow_succ _ (N + 1)]
          exact Ideal.mul_mem_mul ht (Ideal.mem_span_pair.2 ⟨a, b, rfl⟩)
    | add u _ v _ hu hv => exact Submodule.add_mem _ hu hv

/-- **Polynomials span modulo a power of `(x, y)`.** -/
theorem exists_fg_le_adjoin_sup_pow (N : ℕ) :
    ∃ V : Submodule ℂ convergentSeries, V.FG ∧
      V ≤ (Algebra.adjoin ℂ {X 0, X 1}).toSubmodule ∧
      ⊤ ≤ V ⊔ (origin ^ N).restrictScalars ℂ := by
  induction N with
  | zero =>
    exact ⟨⊥, Submodule.fg_bot, bot_le, fun x _ => Submodule.mem_sup_right (by simp [Ideal.one_eq_top])⟩
  | succ N ih =>
    obtain ⟨V, hV, hVA, hVN⟩ := ih
    have hfg : linearSeries.FG := Submodule.fg_span (Set.toFinite _)
    refine ⟨V ⊔ linearSeries ^ N, hV.sup (hfg.pow N), sup_le hVA ?_, ?_⟩
    · have h1 : linearSeries ≤ (Algebra.adjoin ℂ {X 0, X 1}).toSubmodule :=
        Submodule.span_le.2 Algebra.subset_adjoin
      clear hV hVA hVN hfg
      induction N with
      | zero =>
        rw [Submodule.pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
        exact one_mem (Algebra.adjoin ℂ ({X 0, X 1} : Set convergentSeries))
      | succ N ih =>
        rw [pow_succ]
        exact Submodule.mul_le.2 fun a ha b hb => Subalgebra.mul_mem _ (ih ha) (h1 hb)
    · exact hVN.trans (sup_le (le_sup_left.trans le_sup_left)
        ((origin_pow_le N).trans (sup_le (le_sup_right.trans le_sup_left) le_sup_right)))

variable {f : convergentSeries}

/-- The ideal `(x, y)` of the local ring lies in the Jacobson radical. -/
theorem maximalIdeal_le_jacobson (f : convergentSeries) :
    maximalIdeal f ≤ Ideal.jacobson ⊥ := by
  intro x hx
  rw [Ideal.mem_jacobson_bot]
  intro y
  obtain ⟨g, hg, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {f})), ← map_add]
  refine (isUnit_of_constantCoeff_ne_zero ?_).map _
  simp [constantCoeff_eq_zero_of_mem_origin hg]

/-- **An ideal of colength `n` contains the `n`-th power of the maximal ideal.** -/
theorem maximalIdeal_pow_le_of_rank_eq {n : ℕ} {I : Ideal (LocalRing f)} (hI : Module.rank ℂ (LocalRing f ⧸ I) = n) :
    maximalIdeal f ^ n ≤ I := by
  by_contra hcon
  have : Module.Finite ℂ (LocalRing f ⧸ I) :=
    Module.rank_lt_aleph0_iff.1 (hI ▸ Cardinal.natCast_lt_aleph0)
  set W : ℕ → Submodule ℂ (LocalRing f ⧸ I) := fun k =>
    ((maximalIdeal f ^ k).map (Ideal.Quotient.mk I)).restrictScalars ℂ with hW
  have hnot : ∀ k ≤ n, ¬maximalIdeal f ^ k ≤ I := fun k hk h =>
    hcon ((Ideal.pow_le_pow_right hk).trans h)
  have hstrict : ∀ k ≤ n, W (k + 1) < W k := by
    intro k hk
    have hle : W (k + 1) ≤ W k :=
      (Submodule.restrictScalars_le ℂ).2 (Ideal.map_mono (Ideal.pow_le_pow_right k.le_succ))
    refine lt_of_le_of_ne hle fun heq => hnot k hk ?_
    have h := Submodule.restrictScalars_injective ℂ _ _ heq
    rw [Ideal.map_eq_iff_sup_ker_eq_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker] at h
    refine Submodule.le_of_le_smul_of_le_jacobson_bot ?_ (maximalIdeal_le_jacobson f) ?_
    · exact (Ideal.FG.map (Submodule.fg_span (Set.toFinite _) : origin.FG)
        (Ideal.Quotient.mk (Ideal.span {f}))).pow
    · rw [smul_eq_mul, ← pow_succ', sup_comm, h]
      exact le_sup_left
  have key : ∀ k ≤ n + 1, Module.finrank ℂ (W k) + k ≤ n := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [add_zero, ← Module.finrank_eq_of_rank_eq hI]
      exact Submodule.finrank_le _
    | succ k ih =>
      intro hk
      have h1 := Submodule.finrank_lt_finrank_of_lt (hstrict k (by omega))
      have h2 := ih (by omega)
      omega
  have := key (n + 1) le_rfl
  omega

end PlaneCurve
