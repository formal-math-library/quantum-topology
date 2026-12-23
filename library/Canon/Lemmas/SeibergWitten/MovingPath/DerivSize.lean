/-
Rules for the size of the derivatives of a path of functions.
-/
import Canon.Lemmas.SeibergWitten.LargeField.CovariantPath
import Canon.Lemmas.SeibergWitten.MovingPath.Basic
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The size of derivatives

The sum of the lengths of the derivatives of a path of functions up to the order `k` is subadditive,
and that of a product is at most the product, up to a factor.

## Main results

* `SeibergWitten.MovingPath.derivSize_bilin_le`: products.
* `SeibergWitten.MovingPath.exists_derivSize_const_le`: functions that do not depend on the time.
-/

open Manifold FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k m : ℕ}

theorem derivSize_nonneg (k : ℕ) (f : ℝ → Y → V) (t : ℝ) (y : Y) : 0 ≤ derivSize e k f t y := by
  induction k generalizing f with
  | zero => exact norm_nonneg _
  | succ k ih => exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => ih _)

theorem norm_le_derivSize (k : ℕ) (f : ℝ → Y → V) (t : ℝ) (y : Y) :
    ‖f t y‖ ≤ derivSize e k f t y := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => derivSize_nonneg _ _ _ _)

theorem derivSize_mono (h : k ≤ m) (f : ℝ → Y → V) (t : ℝ) (y : Y) :
    derivSize e k f t y ≤ derivSize e m f t y := by
  induction k generalizing f m with
  | zero => exact norm_le_derivSize _ _ _ _
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (k.succ_pos.trans_le h)
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => ih (Nat.succ_le_succ_iff.1 h) _)

theorem sum_derivSize_pathDeriv_le (k : ℕ) (f : ℝ → Y → V) (t : ℝ) (y : Y) :
    ∑ i, derivSize e k (pathDeriv e i f) t y ≤ derivSize e (k + 1) f t y :=
  le_add_of_nonneg_left (norm_nonneg _)

/-- A derivative costs one order. -/
theorem derivSize_pathDeriv_le (k : ℕ) (f : ℝ → Y → V) (i : Option (Fin 3)) (t : ℝ) (y : Y) :
    derivSize e k (pathDeriv e i f) t y ≤ derivSize e (k + 1) f t y :=
  (Finset.single_le_sum (f := fun i => derivSize e k (pathDeriv e i f) t y)
    (fun _ _ => derivSize_nonneg k _ t y) (Finset.mem_univ i)).trans
      (sum_derivSize_pathDeriv_le k f t y)

variable [IsManifold (𝓡 3) ∞ Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
theorem derivSize_add_le (k : ℕ) {f g : ℝ → Y → V} (hf : IsSmoothFunctionFamily f)
    (hg : IsSmoothFunctionFamily g) (t : ℝ) (y : Y) :
    derivSize e k (fun t y => f t y + g t y) t y ≤ derivSize e k f t y + derivSize e k g t y := by
  induction k generalizing f g with
  | zero => exact norm_add_le _ _
  | succ k ih =>
    have h : ∑ i, derivSize e k (pathDeriv e i fun t y => f t y + g t y) t y ≤
        ∑ i, derivSize e k (pathDeriv e i f) t y + ∑ i, derivSize e k (pathDeriv e i g) t y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [pathDeriv_add hf hg]
      exact ih (hf.pathDeriv he i) (hg.pathDeriv he i)
    exact (add_le_add (norm_add_le _ _) h).trans_eq (by simp only [derivSize]; ring)

include he in
/-- **Products.** -/
theorem derivSize_bilin_le (B : V →L[ℝ] W →L[ℝ] Z) (k : ℕ) {f : ℝ → Y → V} {g : ℝ → Y → W}
    (hf : IsSmoothFunctionFamily f) (hg : IsSmoothFunctionFamily g) (t : ℝ) (y : Y) :
    derivSize e k (fun t y => B (f t y) (g t y)) t y ≤
      (2 ^ (k + 1) - 1) * ‖B‖ * (derivSize e k f t y * derivSize e k g t y) := by
  induction k generalizing f g with
  | zero =>
    refine (B.le_opNorm₂ _ _).trans_eq ?_
    simp only [derivSize]
    ring
  | succ k ih =>
    have hc : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ one_le_two
    have hf' (i : Option (Fin 3)) := hf.pathDeriv he i
    have hg' (i : Option (Fin 3)) := hg.pathDeriv he i
    have hfk := derivSize_mono (e := e) k.le_succ f t y
    have hgk := derivSize_mono (e := e) k.le_succ g t y
    have hf0 := derivSize_nonneg (e := e) k f t y
    have hg0 := derivSize_nonneg (e := e) k g t y
    have hf1 := derivSize_nonneg (e := e) (k + 1) f t y
    have h1 : ∑ i, derivSize e k (pathDeriv e i fun t y => B (f t y) (g t y)) t y ≤
        (2 ^ (k + 1) - 1) * ‖B‖ *
          ((∑ i, derivSize e k (pathDeriv e i f) t y) * derivSize e k g t y +
            derivSize e k f t y * ∑ i, derivSize e k (pathDeriv e i g) t y) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [pathDeriv_bilin B hf hg]
      refine (derivSize_add_le he k (isSmoothFunctionFamily_bilin B (hf' i) hg)
        (isSmoothFunctionFamily_bilin B hf (hg' i)) t y).trans ?_
      rw [mul_add]
      exact add_le_add (ih (hf' i) hg) (ih hf (hg' i))
    have h2 : (∑ i, derivSize e k (pathDeriv e i f) t y) * derivSize e k g t y +
        derivSize e k f t y * ∑ i, derivSize e k (pathDeriv e i g) t y ≤
          2 * (derivSize e (k + 1) f t y * derivSize e (k + 1) g t y) := by
      rw [two_mul]
      exact add_le_add (mul_le_mul (sum_derivSize_pathDeriv_le k f t y) hgk hg0 hf1)
        (mul_le_mul hfk (sum_derivSize_pathDeriv_le k g t y)
          (Finset.sum_nonneg fun _ _ => derivSize_nonneg _ _ _ _) hf1)
    have h3 : ‖B (f t y) (g t y)‖ ≤
        ‖B‖ * (derivSize e (k + 1) f t y * derivSize e (k + 1) g t y) := by
      refine (B.le_opNorm₂ _ _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_derivSize _ _ _ _)
        (norm_le_derivSize _ _ _ _) (norm_nonneg _) hf1) B.opNorm_nonneg
    refine (add_le_add h3 (h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (sub_nonneg.2 hc)
      B.opNorm_nonneg)))).trans_eq ?_
    rw [pow_succ _ (k + 1)]
    ring

include he in
/-- Linear functions of a path. -/
theorem derivSize_clm_le (L : V →L[ℝ] W) (k : ℕ) {f : ℝ → Y → V} (hf : IsSmoothFunctionFamily f)
    (t : ℝ) (y : Y) : derivSize e k (fun t y => L (f t y)) t y ≤ ‖L‖ * derivSize e k f t y := by
  have h (f : ℝ → Y → V) (hf : IsSmoothFunctionFamily f) (i : Option (Fin 3)) :
      pathDeriv e i (fun t y => L (f t y)) = fun t y => L (pathDeriv e i f t y) := by
    cases i with
    | none =>
      funext t y
      exact (L.hasFDerivAt.comp_hasDerivAt t (hf.differentiableAt y t).hasDerivAt).deriv
    | some i =>
      funext t
      exact frameDeriv_clm_comp (hf.contMDiff t) L i
  induction k generalizing f with
  | zero => exact L.le_opNorm _
  | succ k ih =>
    simp only [derivSize, h f hf, mul_add, Finset.mul_sum]
    exact add_le_add (L.le_opNorm _) (Finset.sum_le_sum fun i _ => ih (hf.pathDeriv he i))

include he in
/-- **Functions that do not depend on the time** have bounded derivatives. -/
theorem exists_derivSize_const_le [CompactSpace Y] {f : Y → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f)
    (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ t y, derivSize e k (fun _ => f) t y ≤ C := by
  induction k generalizing f with
  | zero =>
    obtain ⟨C, hC, h⟩ := exists_norm_le_of_continuous (f := fun _ : Unit => f)
      fun _ => hf.continuous
    exact ⟨C, hC, fun t y => h () y⟩
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := exists_norm_le_of_continuous (f := fun _ : Unit => f)
      fun _ => hf.continuous
    choose K hK h1 using fun i => ih (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i) hf)
    refine ⟨C + ∑ i, K i, add_nonneg hC (Finset.sum_nonneg fun i _ => hK i), fun t y => ?_⟩
    have h0 : derivSize e k (pathDeriv e none fun _ => f) t y = 0 := by
      have h2 : (pathDeriv e none fun _ => f) = fun (_ : ℝ) (_ : Y) => (0 : V) :=
        funext fun t => funext fun y => deriv_const _ _
      rw [h2]
      clear ih h1 h2
      induction k with
      | zero => exact norm_zero
      | succ k ih => simp [derivSize, pathDeriv_const, ih]
    rw [derivSize, Fintype.sum_option, h0, zero_add]
    exact add_le_add (h () y) (Finset.sum_le_sum fun i _ => h1 i t y)

end SeibergWitten.MovingPath
