/-
Finitely many lowering modes span each length of lowering words modulo the radical.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringGrading
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Each length spans a finitely generated part

If the single lowering modes satisfy a two-sided linear recurrence on the empty word, finitely
many of them span all; the quadratic relation moves every mode into such a window on longer words.

## Main declarations

* `LoweringWord.level`: the span of the classes of the words of a length.
* `LoweringWord.fg_gradedBar`: every content spans a finitely generated part.
-/

namespace QuantumGroup

namespace QuantumAffine

namespace LoweringWord

open Module

variable {I : Type*} [DecidableEq I]

variable (C : CartanDatum I) (q : ℂˣ) (wt : I → ℤ) (η : I → ℤ → ℂ)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (e : Basis (List (I × ℤ)) ℂ V)

/-- The span of the classes of the words of a length. -/
noncomputable def level : ℕ → Submodule ℂ (V ⧸ radical C q wt η e)
  | 0 => Submodule.span ℂ {vacBar C q wt η e}
  | n + 1 => ⨆ a : I × ℤ, (level n).map (lowerBar C q wt η e a.1 a.2)

/-- The lowering modes of a window applied to a subspace. -/
noncomputable def window (a b : ℤ) (N : Submodule ℂ (V ⧸ radical C q wt η e)) :
    Submodule ℂ (V ⧸ radical C q wt η e) :=
  ⨆ p : I × Finset.Icc a b, N.map (lowerBar C q wt η e p.1 p.2)

variable {C q wt η} {e}

/-- Lowering raises the length. -/
theorem lowerBar_mem_level (j : I) (l : ℤ) {n : ℕ} {z : V ⧸ radical C q wt η e}
    (hz : z ∈ level C q wt η e n) : lowerBar C q wt η e j l z ∈ level C q wt η e (n + 1) :=
  le_iSup (fun a : I × ℤ => (level C q wt η e n).map (lowerBar C q wt η e a.1 a.2)) (j, l)
    (Submodule.mem_map_of_mem hz)

/-- The class of a word lies in the span of its length. -/
theorem mk_basis_mem_level (w : List (I × ℤ)) :
    (Submodule.Quotient.mk (e w) : V ⧸ radical C q wt η e) ∈ level C q wt η e w.length := by
  induction w with
  | nil => exact Submodule.mem_span_singleton_self _
  | cons a w ih =>
    rw [← lower_basis, ← lowerBar_mk]
    exact lowerBar_mem_level _ _ ih

/-- The quadratic relation on classes. -/
theorem lowerBar_quadratic (i j : I) (r l : ℤ) :
    lowerBar C q wt η e i (r + 1) * lowerBar C q wt η e j l -
        exchangeScalar C q i j • (lowerBar C q wt η e j l * lowerBar C q wt η e i (r + 1)) =
      exchangeScalar C q i j • (lowerBar C q wt η e i r * lowerBar C q wt η e j (l + 1)) -
        lowerBar C q wt η e j (l + 1) * lowerBar C q wt η e i r := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  exact (Submodule.Quotient.eq _).2 (lower_quadratic_mem i j r l y)

/-- A mode in the window maps into the window. -/
theorem lowerBar_mem_window {a b : ℤ} {N : Submodule ℂ (V ⧸ radical C q wt η e)} (j : I) {l : ℤ}
    (ha : a ≤ l) (hb : l ≤ b) {z : V ⧸ radical C q wt η e} (hz : z ∈ N) :
    lowerBar C q wt η e j l z ∈ window C q wt η e a b N :=
  le_iSup (fun p : I × Finset.Icc a b => N.map (lowerBar C q wt η e p.1 p.2))
    (j, ⟨l, Finset.mem_Icc.2 ⟨ha, hb⟩⟩) (Submodule.mem_map_of_mem hz)

/-- A two-sided recurrence on the empty word puts every mode into a window. -/
theorem lowerBar_vacBar_mem_window {i : I} {d : ℕ} {c : ℕ → ℂ} (hc0 : c 0 ≠ 0) (hcd : c d ≠ 0)
    (hrec : ∀ n : ℤ, ∑ a ∈ Finset.range (d + 1), c a • psi C q wt η e i (n - a) (e []) = 0)
    {b : ℤ} (hb : (d : ℤ) ≤ b) (l : ℤ) :
    lowerBar C q wt η e i l (vacBar C q wt η e) ∈
      window C q wt η e 0 b (level C q wt η e 0) := by
  set W := window C q wt η e 0 b (level C q wt η e 0)
  have hvac : vacBar C q wt η e ∈ level C q wt η e 0 := Submodule.mem_span_singleton_self _
  have hrel : ∀ n : ℤ, ∑ a ∈ Finset.range (d + 1),
      c a • lowerBar C q wt η e i (n - a) (vacBar C q wt η e) = 0 := fun n => by
    simp only [vacBar, lowerBar_mk, ← Submodule.Quotient.mk_smul]
    simp only [← Submodule.mkQ_apply, ← map_sum]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine mem_radical_of_raise ?_ fun p t => ?_
    · simp [Basis.coord_apply]
    · rw [map_sum]
      have h : ∀ a ∈ Finset.range (d + 1), raise C q wt η e p t (c a • lower e i (n - a) (e [])) =
          if p = i then ((qPow C q p : ℂ) - ((qPow C q p)⁻¹ : ℂˣ))⁻¹ •
            (c a • psi C q wt η e i (t + n - a) (e [])) else 0 := fun a _ => by
        rw [map_smul, ← Module.End.mul_apply, raise_mul_lower]
        split_ifs with hp
        · subst hp
          simp [smul_smul, mul_comm, add_sub_assoc]
        · simp
      rw [Finset.sum_congr rfl h]
      split_ifs
      · rw [← Finset.smul_sum, hrec, smul_zero]
        exact zero_mem _
      · simp
  have key : ∀ k : ℕ, ∀ l : ℤ, -(k : ℤ) ≤ l → l ≤ d + k →
      lowerBar C q wt η e i l (vacBar C q wt η e) ∈ W := by
    intro k
    induction k with
    | zero => exact fun l h1 h2 => lowerBar_mem_window i (by omega) (by omega) hvac
    | succ k ih =>
      intro l h1 h2
      rcases eq_or_lt_of_le h1 with h | h
      · have hr := hrel (l + d)
        rw [Finset.sum_range_succ, add_sub_cancel_right, add_eq_zero_iff_eq_neg'] at hr
        refine (Submodule.smul_mem_iff _ hcd).1 (hr ▸ neg_mem (sum_mem fun a ha => ?_))
        rw [Finset.mem_range] at ha
        exact Submodule.smul_mem _ _ (ih _ (by omega) (by omega))
      rcases eq_or_lt_of_le h2 with h' | h'
      · have hr := hrel l
        rw [Finset.sum_range_succ', Nat.cast_zero, sub_zero, add_eq_zero_iff_eq_neg'] at hr
        refine (Submodule.smul_mem_iff _ hc0).1 (hr ▸ neg_mem (sum_mem fun a ha => ?_))
        rw [Finset.mem_range] at ha
        exact Submodule.smul_mem _ _ (ih _ (by omega) (by omega))
      exact ih l (by omega) (by omega)
  exact key l.natAbs l (by omega) (by omega)

/-- The quadratic relation widens a window by one on each side. -/
theorem level_le_window_succ {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) {n : ℕ}
    (h : level C q wt η e (n + 1) ≤ window C q wt η e a b (level C q wt η e n)) :
    level C q wt η e (n + 2) ≤ window C q wt η e (a - 1) (b + 1) (level C q wt η e (n + 1)) := by
  set M := window C q wt η e (a - 1) (b + 1) (level C q wt η e (n + 1))
  have key : ∀ (r : ℤ) (i : I) (z : V ⧸ radical C q wt η e), z ∈ level C q wt η e (n + 1) →
      lowerBar C q wt η e i r z ∈ M := by
    intro r
    induction r using Int.induction_on with
    | zero => exact fun i z hz => lowerBar_mem_window i (by omega) (by omega) hz
    | succ r ih =>
      intro i z hz
      suffices hsub : (level C q wt η e (n + 1)).map (lowerBar C q wt η e i ((r : ℤ) + 1)) ≤ M from
        hsub (Submodule.mem_map_of_mem hz)
      refine (Submodule.map_mono h).trans ?_
      rw [window, Submodule.map_iSup]
      refine iSup_le fun p => ?_
      rw [← Submodule.map_comp, Submodule.map_le_iff_le_comap]
      intro u hu
      have hp := Finset.mem_Icc.1 p.2.2
      have hq := LinearMap.congr_fun (lowerBar_quadratic (C := C) (q := q) (wt := wt) (η := η)
        (e := e) i p.1 r p.2) u
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
        sub_eq_iff_eq_add] at hq
      rw [Submodule.mem_comap, LinearMap.comp_apply, hq]
      exact add_mem (sub_mem (Submodule.smul_mem _ _ (ih i _ (lowerBar_mem_level _ _ hu)))
        (lowerBar_mem_window _ (by omega) (by omega) (lowerBar_mem_level _ _ hu)))
        (Submodule.smul_mem _ _
          (lowerBar_mem_window _ (by omega) (by omega) (lowerBar_mem_level _ _ hu)))
    | pred r ih =>
      intro i z hz
      suffices hsub : (level C q wt η e (n + 1)).map (lowerBar C q wt η e i (-(r : ℤ) - 1)) ≤ M from
        hsub (Submodule.mem_map_of_mem hz)
      refine (Submodule.map_mono h).trans ?_
      rw [window, Submodule.map_iSup]
      refine iSup_le fun p => ?_
      rw [← Submodule.map_comp, Submodule.map_le_iff_le_comap]
      intro u hu
      have hp := Finset.mem_Icc.1 p.2.2
      have hq := LinearMap.congr_fun (lowerBar_quadratic (C := C) (q := q) (wt := wt) (η := η)
        (e := e) i p.1 (-(r : ℤ) - 1) (p.2 - 1)) u
      rw [sub_add_cancel, sub_add_cancel] at hq
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply] at hq
      rw [eq_sub_iff_add_eq] at hq
      rw [Submodule.mem_comap, LinearMap.comp_apply]
      refine (Submodule.smul_mem_iff _ (show exchangeScalar C q i p.1 ≠ 0 from Units.ne_zero _)).1 ?_
      rw [← hq]
      exact add_mem (sub_mem (ih i _ (lowerBar_mem_level _ _ hu)) (Submodule.smul_mem _ _
        (lowerBar_mem_window _ (by omega) (by omega) (lowerBar_mem_level _ _ hu))))
        (lowerBar_mem_window _ (by omega) (by omega) (lowerBar_mem_level _ _ hu))
  refine iSup_le fun p => ?_
  rw [Submodule.map_le_iff_le_comap]
  exact fun z hz => key p.2 p.1 z hz

variable [Fintype I]

/-- **Each length spans a finitely generated part.** -/
theorem fg_level {d : I → ℕ} {c : I → ℕ → ℂ} (hc0 : ∀ i, c i 0 ≠ 0) (hcd : ∀ i, c i (d i) ≠ 0)
    (hrec : ∀ i (n : ℤ),
      ∑ a ∈ Finset.range (d i + 1), c i a • psi C q wt η e i (n - a) (e []) = 0) (n : ℕ) :
    (level C q wt η e n).FG ∧ ∃ a b : ℤ, a ≤ 0 ∧ 0 ≤ b ∧
      level C q wt η e (n + 1) ≤ window C q wt η e a b (level C q wt η e n) := by
  induction n with
  | zero =>
    refine ⟨Submodule.fg_span_singleton _, 0, (∑ i, d i : ℕ), le_rfl, Int.natCast_nonneg _, ?_⟩
    refine iSup_le fun p => ?_
    simp only [level, Submodule.map_span, Set.image_singleton,
      Submodule.span_singleton_le_iff_mem]
    refine lowerBar_vacBar_mem_window (hc0 p.1) (hcd p.1) (hrec p.1) ?_ p.2
    exact_mod_cast Finset.single_le_sum (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ p.1)
  | succ n ih =>
    obtain ⟨hfg, a, b, ha, hb, hle⟩ := ih
    refine ⟨?_, a - 1, b + 1, by omega, by omega, level_le_window_succ ha hb hle⟩
    have heq : level C q wt η e (n + 1) = window C q wt η e a b (level C q wt η e n) :=
      le_antisymm hle (iSup_le fun p => le_iSup
        (fun a : I × ℤ => (level C q wt η e n).map (lowerBar C q wt η e a.1 a.2))
          (p.1, (p.2 : ℤ)))
    rw [heq]
    exact Submodule.fg_iSup _ fun p => hfg.map _

/-- **Every content spans a finitely generated part.** -/
theorem fg_gradedBar {d : I → ℕ} {c : I → ℕ → ℂ} (hc0 : ∀ i, c i 0 ≠ 0)
    (hcd : ∀ i, c i (d i) ≠ 0)
    (hrec : ∀ i (n : ℤ),
      ∑ a ∈ Finset.range (d i + 1), c i a • psi C q wt η e i (n - a) (e []) = 0) (ν : I → ℤ) :
    (gradedBar C q wt η e ν).FG := by
  have hle : gradedBar C q wt η e ν ≤ level C q wt η e (∑ i, ν i).toNat := by
    rw [gradedBar, graded, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨w, rfl, rfl⟩, rfl⟩
    rw [sum_content, Int.toNat_natCast]
    exact mk_basis_mem_level w
  have : Module.Finite ℂ (level C q wt η e (∑ i, ν i).toNat) :=
    Module.Finite.iff_fg.2 (fg_level hc0 hcd hrec _).1
  exact Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le hle)

end LoweringWord

end QuantumAffine

end QuantumGroup
