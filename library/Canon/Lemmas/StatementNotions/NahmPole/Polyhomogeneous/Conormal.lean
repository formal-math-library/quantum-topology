/-
Functions with all their conormal derivatives bounded by a power of the normal coordinate.
-/
import Canon.Gauge.NahmPole.Polyhomogeneous
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Conormal functions

On an open set `W` of coordinates a function is conormal of order `a` when it is smooth where
`y > 0` and each of its derivatives along `∂ₓ` and `y ∂_y` is `O(y ^ a)` on compact subsets of
`W`, up to `y = 0`.  The classes are closed under sums and products, where the orders add, and
under these derivatives.

## Main definitions

* `KapustinWitten.IsConormalUpTo n a W f`: the bounds for at most `n` derivatives.
* `KapustinWitten.IsConormal a W f`: the bounds for all of them.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The open half space of coordinates. -/
def upperPart : Set Coord := {z | 0 < z 3}

/-- It is open. -/
theorem isOpen_upperPart : IsOpen upperPart := isOpen_lt continuous_const (continuous_apply 3)

/-- The derivative taken first stands at the end of the list. -/
theorem conormalDeriv_append (l : List (Fin 4)) (μ : Fin 4) (f : Coord → E) :
    conormalDeriv (l ++ [μ]) f = conormalDeriv l (conormalDeriv [μ] f) := by
  induction l with
  | nil => rfl
  | cons ν l ih =>
    funext z
    simp only [List.cons_append, conormalDeriv, ih]

/-- Conormal derivatives of smooth functions are smooth. -/
theorem contDiffAt_conormalDeriv {f : Coord → E} {z : Coord} (hf : ContDiffAt ℝ ∞ f z)
    (l : List (Fin 4)) : ContDiffAt ℝ ∞ (conormalDeriv l f) z := by
  induction l with
  | nil => exact hf
  | cons μ l ih =>
    refine ContDiffAt.smul ?_ ((ih.fderiv_right le_rfl).clm_apply contDiffAt_const)
    split_ifs
    exacts [(contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt, contDiffAt_const]

/-- Functions that agree on an open set have the same conormal derivatives there. -/
theorem conormalDeriv_congr {O : Set Coord} (hO : IsOpen O) {f g : Coord → E} (h : EqOn f g O)
    (l : List (Fin 4)) : EqOn (conormalDeriv l f) (conormalDeriv l g) O := by
  induction l with
  | nil => exact h
  | cons μ l ih =>
    intro z hz
    simp only [conormalDeriv, (ih.eventuallyEq_of_mem (hO.mem_nhds hz)).fderiv_eq]

/-- Conormal derivatives commute with a bounded linear map. -/
theorem conormalDeriv_clm {O : Set Coord} (hO : IsOpen O) {f : Coord → E}
    (hf : ∀ z ∈ O, ContDiffAt ℝ ∞ f z) (L : E →L[ℝ] F) (l : List (Fin 4)) :
    EqOn (conormalDeriv l fun z => L (f z)) (fun z => L (conormalDeriv l f z)) O := by
  induction l with
  | nil => exact fun z _ => rfl
  | cons μ l ih =>
    intro z hz
    simp only [conormalDeriv, (ih.eventuallyEq_of_mem (hO.mem_nhds hz)).fderiv_eq,
      (show HasFDerivAt (fun w => L (conormalDeriv l f w)) _ z from L.hasFDerivAt.comp z
        ((contDiffAt_conormalDeriv (hf z hz) l).differentiableAt
          (by simp)).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, map_smul]

/-- Conormal derivatives are additive. -/
theorem conormalDeriv_add {O : Set Coord} (hO : IsOpen O) {f g : Coord → E}
    (hf : ∀ z ∈ O, ContDiffAt ℝ ∞ f z) (hg : ∀ z ∈ O, ContDiffAt ℝ ∞ g z) (l : List (Fin 4)) :
    EqOn (conormalDeriv l fun z => f z + g z)
      (fun z => conormalDeriv l f z + conormalDeriv l g z) O := by
  induction l with
  | nil => exact fun z _ => rfl
  | cons μ l ih =>
    intro z hz
    simp only [conormalDeriv, (ih.eventuallyEq_of_mem (hO.mem_nhds hz)).fderiv_eq]
    rw [fderiv_fun_add ((contDiffAt_conormalDeriv (hf z hz) l).differentiableAt (by simp))
      ((contDiffAt_conormalDeriv (hg z hz) l).differentiableAt (by simp))]
    simp [smul_add]

/-- `f` is smooth on `W` for `y > 0` and its conormal derivatives of order at most `n` are
`O(y ^ a)` on compact subsets of `W`. -/
def IsConormalUpTo (n : ℕ) (a : ℝ) (W : Set Coord) (f : Coord → E) : Prop :=
  (∀ z ∈ W ∩ upperPart, ContDiffAt ℝ ∞ f z) ∧
    ∀ l : List (Fin 4), l.length ≤ n → ∀ K, IsCompact K → K ⊆ W →
      ∃ C : ℝ, ∀ z ∈ K ∩ upperPart, ‖conormalDeriv l f z‖ ≤ C * z 3 ^ a

/-- `f` is conormal of order `a` on `W`: smooth for `y > 0`, with all conormal derivatives
`O(y ^ a)` on compact subsets of `W`. -/
def IsConormal (a : ℝ) (W : Set Coord) (f : Coord → E) : Prop :=
  ∀ n, IsConormalUpTo n a W f

variable {n : ℕ} {a b : ℝ} {W : Set Coord} {f g : Coord → E}

namespace IsConormalUpTo

/-- Fewer derivatives. -/
theorem of_le (h : IsConormalUpTo n a W f) {m : ℕ} (hm : m ≤ n) : IsConormalUpTo m a W f :=
  ⟨h.1, fun l hl => h.2 l (hl.trans hm)⟩

/-- A smaller set. -/
theorem mono_set (h : IsConormalUpTo n a W f) {V : Set Coord} (hV : V ⊆ W) :
    IsConormalUpTo n a V f :=
  ⟨fun z hz => h.1 z ⟨hV hz.1, hz.2⟩, fun l hl K hK hKV => h.2 l hl K hK (hKV.trans hV)⟩

/-- A smaller exponent. -/
theorem mono (h : IsConormalUpTo n a W f) (hb : b ≤ a) : IsConormalUpTo n b W f := by
  refine ⟨h.1, fun l hl K hK hKW => ?_⟩
  obtain ⟨C, hC⟩ := h.2 l hl K hK hKW
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_apply 3).continuousOn
  refine ⟨max C 0 * |B| ^ (a - b), fun z hz => (hC z hz).trans ?_⟩
  have hy : 0 < z 3 := hz.2
  rw [mul_assoc, show z 3 ^ a = z 3 ^ (a - b) * z 3 ^ b by rw [← Real.rpow_add hy]; simp]
  refine mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hy.le _))
    (by positivity) (le_max_right _ _)
  exact Real.rpow_le_rpow hy.le (((le_abs_self _).trans (hB z hz.1)).trans (le_abs_self _))
    (by linarith)

/-- A function equal where `y > 0`. -/
theorem congr (hW : IsOpen W) (h : IsConormalUpTo n a W f) (hfg : EqOn f g (W ∩ upperPart)) :
    IsConormalUpTo n a W g := by
  have hO := hW.inter isOpen_upperPart
  refine ⟨fun z hz => (h.1 z hz).congr_of_eventuallyEq
    (hfg.symm.eventuallyEq_of_mem (hO.mem_nhds hz)), fun l hl K hK hKW => ?_⟩
  obtain ⟨C, hC⟩ := h.2 l hl K hK hKW
  exact ⟨C, fun z hz => by
    rw [← conormalDeriv_congr hO hfg l ⟨hKW hz.1, hz.2⟩]; exact hC z hz⟩

/-- Zero. -/
protected theorem zero : IsConormalUpTo n a W (fun _ => (0 : E)) := by
  refine ⟨fun z _ => contDiffAt_const, fun l _ K _ _ => ⟨0, fun z _ => ?_⟩⟩
  suffices h : conormalDeriv l (fun _ => (0 : E)) = fun _ => 0 by simp [h]
  induction l with
  | nil => rfl
  | cons μ l ih => funext w; simp [conormalDeriv, ih ((Nat.le_succ _).trans ‹_›)]

/-- A sum. -/
theorem add (hW : IsOpen W) (hf : IsConormalUpTo n a W f) (hg : IsConormalUpTo n a W g) :
    IsConormalUpTo n a W fun z => f z + g z := by
  refine ⟨fun z hz => (hf.1 z hz).add (hg.1 z hz), fun l hl K hK hKW => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 l hl K hK hKW
  obtain ⟨C', hC'⟩ := hg.2 l hl K hK hKW
  refine ⟨C + C', fun z hz => ?_⟩
  rw [conormalDeriv_add (hW.inter isOpen_upperPart) hf.1 hg.1 l
    (show z ∈ W ∩ upperPart from ⟨hKW hz.1, hz.2⟩), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC z hz) (hC' z hz))

/-- A finite sum. -/
theorem sum (hW : IsOpen W) {κ : Type*} (s : Finset κ) {h : κ → Coord → E}
    (hh : ∀ k ∈ s, IsConormalUpTo n a W (h k)) :
    IsConormalUpTo n a W fun z => ∑ k ∈ s, h k z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsConormalUpTo.zero
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hh k (Finset.mem_insert_self _ _)).add hW
      (ih fun i hi => hh i (Finset.mem_insert_of_mem hi))

/-- A bounded linear image. -/
theorem clm (hW : IsOpen W) (hf : IsConormalUpTo n a W f) (L : E →L[ℝ] F) :
    IsConormalUpTo n a W fun z => L (f z) := by
  refine ⟨fun z hz => L.contDiff.contDiffAt.comp z (hf.1 z hz), fun l hl K hK hKW => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 l hl K hK hKW
  refine ⟨‖L‖ * C, fun z hz => ?_⟩
  rw [conormalDeriv_clm (hW.inter isOpen_upperPart) hf.1 L l
    (show z ∈ W ∩ upperPart from ⟨hKW hz.1, hz.2⟩), mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _))

/-- A conormal derivative has the bounds of one order less. -/
theorem deriv (hf : IsConormalUpTo (n + 1) a W f) (μ : Fin 4) :
    IsConormalUpTo n a W (conormalDeriv [μ] f) :=
  ⟨fun z hz => contDiffAt_conormalDeriv (hf.1 z hz) [μ], fun l hl => by
    simpa only [conormalDeriv_append] using hf.2 (l ++ [μ]) (by simpa using hl)⟩

end IsConormalUpTo

/-- The bounds of one order more are those of the function and of its first derivatives. -/
theorem isConormalUpTo_succ :
    IsConormalUpTo (n + 1) a W f ↔
      IsConormalUpTo 0 a W f ∧ ∀ μ, IsConormalUpTo n a W (conormalDeriv [μ] f) := by
  refine ⟨fun h => ⟨h.of_le (Nat.zero_le _), h.deriv⟩, fun ⟨h0, h1⟩ => ⟨h0.1, fun l hl => ?_⟩⟩
  rcases List.eq_nil_or_concat l with rfl | ⟨l', μ, rfl⟩
  · exact h0.2 [] le_rfl
  · simpa only [List.concat_eq_append, conormalDeriv_append] using
      (h1 μ).2 l' (by simpa using hl)

/-- A bilinear image: the exponents add. -/
theorem IsConormalUpTo.bilinear (hW : IsOpen W) (B : E →L[ℝ] F →L[ℝ] H) :
    ∀ {n : ℕ} {a b : ℝ} {f : Coord → E} {g : Coord → F},
      IsConormalUpTo n a W f → IsConormalUpTo n b W g →
        IsConormalUpTo n (a + b) W fun z => B (f z) (g z) := by
  intro n
  induction n with
  | zero =>
    intro a b f g hf hg
    refine ⟨fun z hz => (B.contDiff.contDiffAt.comp z (hf.1 z hz)).clm_apply (hg.1 z hz),
      fun l hl K hK hKW => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    obtain ⟨C, hC⟩ := hf.2 [] le_rfl K hK hKW
    obtain ⟨C', hC'⟩ := hg.2 [] le_rfl K hK hKW
    refine ⟨‖B‖ * C * C', fun z hz => ?_⟩
    simp only [conormalDeriv] at hC hC' ⊢
    rw [Real.rpow_add hz.2]
    calc ‖B (f z) (g z)‖ ≤ ‖B‖ * ‖f z‖ * ‖g z‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * (C * z 3 ^ a) * (C' * z 3 ^ b) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg B)) (hC' z hz)
            (norm_nonneg _) (mul_nonneg (norm_nonneg B) ((norm_nonneg _).trans (hC z hz)))
      _ = _ := by ring
  | succ n ih =>
    intro a b f g hf hg
    refine isConormalUpTo_succ.2 ⟨(ih (hf.of_le (Nat.le_succ n))
      (hg.of_le (Nat.le_succ n))).of_le (Nat.zero_le _), fun μ => ?_⟩
    refine ((ih (hf.deriv μ) (hg.of_le (Nat.le_succ n))).add hW
      (ih (hf.of_le (Nat.le_succ n)) (hg.deriv μ))).congr hW fun z hz => ?_
    have hB := B.hasFDerivAt_of_bilinear ((hf.1 z hz).differentiableAt (by simp)).hasFDerivAt
      ((hg.1 z hz).differentiableAt (by simp)).hasFDerivAt
    by_cases hμ : μ = 3 <;> simp [conormalDeriv, hμ, hB.fderiv, add_comm]

namespace IsConormal

/-- A smaller set. -/
theorem mono_set (h : IsConormal a W f) {V : Set Coord} (hV : V ⊆ W) : IsConormal a V f :=
  fun n => (h n).mono_set hV

/-- A smaller exponent. -/
theorem mono (h : IsConormal a W f) (hb : b ≤ a) : IsConormal b W f := fun n => (h n).mono hb

/-- A function equal where `y > 0`. -/
theorem congr (hW : IsOpen W) (h : IsConormal a W f) (hfg : EqOn f g (W ∩ upperPart)) :
    IsConormal a W g :=
  fun n => (h n).congr hW hfg

/-- Zero. -/
protected theorem zero : IsConormal a W (fun _ => (0 : E)) := fun _ => IsConormalUpTo.zero

/-- A sum. -/
theorem add (hW : IsOpen W) (hf : IsConormal a W f) (hg : IsConormal a W g) :
    IsConormal a W fun z => f z + g z :=
  fun n => (hf n).add hW (hg n)

/-- A finite sum. -/
theorem sum (hW : IsOpen W) {κ : Type*} (s : Finset κ) {h : κ → Coord → E}
    (hh : ∀ k ∈ s, IsConormal a W (h k)) : IsConormal a W fun z => ∑ k ∈ s, h k z :=
  fun n => IsConormalUpTo.sum hW s fun k hk => hh k hk n

/-- A bounded linear image. -/
theorem clm (hW : IsOpen W) (hf : IsConormal a W f) (L : E →L[ℝ] F) :
    IsConormal a W fun z => L (f z) :=
  fun n => (hf n).clm hW L

/-- A conormal derivative. -/
theorem deriv (hf : IsConormal a W f) (μ : Fin 4) : IsConormal a W (conormalDeriv [μ] f) :=
  fun n => (hf (n + 1)).deriv μ

/-- A bilinear image. -/
theorem bilinear (hW : IsOpen W) (B : E →L[ℝ] F →L[ℝ] H) {g : Coord → F} (hf : IsConormal a W f)
    (hg : IsConormal b W g) : IsConormal (a + b) W fun z => B (f z) (g z) :=
  fun n => IsConormalUpTo.bilinear hW B (hf n) (hg n)

end IsConormal

/-- A power of `y` is conormal of that order. -/
theorem isConormal_rpow (hW : IsOpen W) (a : ℝ) : IsConormal a W fun z => z 3 ^ a := by
  intro n
  induction n generalizing a with
  | zero =>
    refine ⟨fun z hz => (Real.contDiffAt_rpow_const_of_ne (show z 3 ≠ 0 from hz.2.ne')).comp z
      (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt, fun l hl K _ _ => ⟨1, fun z hz => ?_⟩⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    simp [conormalDeriv, abs_of_pos (Real.rpow_pos_of_pos (show 0 < z 3 from hz.2) a)]
  | succ n ih =>
    refine isConormalUpTo_succ.2 ⟨(ih a).of_le (Nat.zero_le _), fun μ => ?_⟩
    refine ((ih a).clm hW ((if μ = 3 then a else 0) •
      ContinuousLinearMap.id ℝ ℝ)).congr hW fun z hz => ?_
    have hy : 0 < z 3 := hz.2
    have hd : HasFDerivAt (fun w : Coord => w 3 ^ a)
        ((a * z 3 ^ (a - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) z :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun y : ℝ => y ^ a) z
        (Real.hasDerivAt_rpow_const (Or.inl hy.ne'))
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).hasFDerivAt
    by_cases hμ : μ = 3
    · subst hμ
      simp [conormalDeriv, hd.fderiv]
      rw [← mul_assoc, mul_comm (z 3) a, mul_assoc, mul_comm (z 3),
        ← Real.rpow_add_one hy.ne', sub_add_cancel]
    · simp [conormalDeriv, hμ, hd.fderiv, Ne.symm hμ]

end KapustinWitten
