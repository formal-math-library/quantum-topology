/-
Functions near a line with exponential bounds on all derivatives.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Exponential bounds off a line

A function of a time `t` and a point `z` of the plane has the exponential bound `c` if all its
derivatives are at most multiples of `exp (c |z|)`. The bounds add up in products. A field decays
if it has a negative bound; periodic functions of the time have the bound zero, and linear ones of
`z` have every positive bound.

## Main definition

* `SeibergWitten.VortexLine.HasExpBound`: exponential bounds for all derivatives.

## Main results

* `SeibergWitten.VortexLine.isDecaying_iff`: fields decay if they have a negative bound.
* `SeibergWitten.VortexLine.HasExpBound.bilin`: the product rule.
* `SeibergWitten.VortexLine.HasExpBound.fderiv`: derivatives have the same bound.
-/

open Complex SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

variable {G G' G'' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G']
  [NormedSpace ℝ G'] [NormedAddCommGroup G''] [NormedSpace ℝ G''] {c c' : ℝ} {u v : ℝ × ℂ → G}
  {w : ℝ × ℂ → G'}

/-- The function is smooth, and all its derivatives are at most multiples of `exp (c |z|)`. -/
structure HasExpBound (c : ℝ) (u : ℝ × ℂ → G) : Prop where
  contDiff : ContDiff ℝ ∞ u
  exists_le (n : ℕ) : ∃ C : ℝ, ∀ p, ‖iteratedFDeriv ℝ n u p‖ ≤ C * Real.exp (c * ‖p.2‖)

namespace HasExpBound

theorem exists_nonneg (h : HasExpBound c u) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p,
    ‖iteratedFDeriv ℝ n u p‖ ≤ C * Real.exp (c * ‖p.2‖) := by
  obtain ⟨C, hC⟩ := h.exists_le n
  exact ⟨|C|, abs_nonneg C, fun p => (hC p).trans (by gcongr; exact le_abs_self C)⟩

theorem mono (h : HasExpBound c u) (hc : c ≤ c') : HasExpBound c' u := by
  refine ⟨h.contDiff, fun n => ?_⟩
  obtain ⟨C, h0, hC⟩ := h.exists_nonneg n
  exact ⟨C, fun p => (hC p).trans (by gcongr)⟩

/-- **The product rule** for exponential bounds. -/
theorem bilin (B : G →L[ℝ] G' →L[ℝ] G'') (hu : HasExpBound c u) (hw : HasExpBound c' w) :
    HasExpBound (c + c') fun p => B (u p) (w p) := by
  refine ⟨B.isBoundedBilinearMap.contDiff.comp (hu.contDiff.prodMk hw.contDiff), fun n => ?_⟩
  choose C hC0 hC using hu.exists_nonneg
  choose C' hC0' hC' using hw.exists_nonneg
  refine ⟨‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i * C' (n - i), fun p => ?_⟩
  refine (B.norm_iteratedFDeriv_le_of_bilinear hu.contDiff hw.contDiff p
    (n := n) (by exact_mod_cast le_top)).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (norm_nonneg B)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hC i p) (Nat.cast_nonneg _)) (hC' (n - i) p)
    (norm_nonneg _) (by have := hC0 i; positivity)).trans_eq ?_
  rw [add_mul, Real.exp_add]
  ring

/-- Linear maps keep exponential bounds. -/
theorem clm (L : G →L[ℝ] G') (h : HasExpBound c u) : HasExpBound c fun p => L (u p) := by
  refine ⟨L.contDiff.comp h.contDiff, fun n => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_le n
  refine ⟨‖L‖ * C, fun p => (L.norm_iteratedFDeriv_comp_left h.contDiff.contDiffAt
    (n := n) (by exact_mod_cast le_top)).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC p) (norm_nonneg L)

theorem add (hu : HasExpBound c u) (hv : HasExpBound c v) : HasExpBound c fun p => u p + v p := by
  refine ⟨hu.contDiff.add hv.contDiff, fun n => ?_⟩
  obtain ⟨C, hC⟩ := hu.exists_le n
  obtain ⟨C', hC'⟩ := hv.exists_le n
  refine ⟨C + C', fun p => ?_⟩
  have h : iteratedFDeriv ℝ n (fun p => u p + v p) p = _ := iteratedFDeriv_add_apply
    (hu.contDiff.contDiffAt.of_le (by exact_mod_cast le_top))
    (hv.contDiff.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [h, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC p) (hC' p))

theorem neg (h : HasExpBound c u) : HasExpBound c fun p => -u p := h.clm (-.id ℝ G)

theorem sub (hu : HasExpBound c u) (hv : HasExpBound c v) : HasExpBound c fun p => u p - v p := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Derivatives have the same exponential bound. -/
protected theorem fderiv (h : HasExpBound c u) : HasExpBound c fun p => fderiv ℝ u p := by
  refine ⟨h.contDiff.fderiv_right (by simp), fun n => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_le (n + 1)
  exact ⟨C, fun p => norm_iteratedFDeriv_fderiv.trans_le (hC p)⟩

/-- Functions of one variable with bounded derivatives. -/
private theorem comp_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → G}
    (hf : ContDiff ℝ ∞ f) (h : ∀ n, ∃ C : ℝ, ∀ t, ‖iteratedFDeriv ℝ n f t‖ ≤ C)
    (L : ℝ × ℂ →L[ℝ] E) (hL : ‖L‖ ≤ 1) : HasExpBound 0 fun p => f (L p) := by
  refine ⟨hf.comp L.contDiff, fun n => ?_⟩
  obtain ⟨C, hC⟩ := h n
  refine ⟨C, fun p => ?_⟩
  have h1 : iteratedFDeriv ℝ n (fun p => f (L p)) p = _ := L.iteratedFDeriv_comp_right
    (n := n) (hf.of_le (by exact_mod_cast le_top)) p le_rfl
  rw [h1, zero_mul, Real.exp_zero, mul_one]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hC (L p))
  exact Finset.prod_le_one (fun _ _ => norm_nonneg L) fun _ _ => hL

/-- Functions of the plane with bounded derivatives. -/
theorem of_bound {f : ℂ → G} (hf : ContDiff ℝ ∞ f)
    (h : ∀ n, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ n f z‖ ≤ C) : HasExpBound 0 fun p => f p.2 :=
  comp_of_bound hf h (.snd ℝ ℝ ℂ) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℂ)

/-- Periodic functions of the time. -/
theorem of_periodic {f : ℝ → G} (hf : ContDiff ℝ ∞ f) {l : ℝ} (hl : 0 < l)
    (h : ∀ t, f (t + l) = f t) : HasExpBound 0 fun p => f p.1 := by
  refine comp_of_bound hf (fun n => ?_) (.fst ℝ ℝ ℂ) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℂ)
  have h1 : Function.Periodic (iteratedFDeriv ℝ n f) l := fun t => by
    rw [← iteratedFDeriv_comp_add_right, funext h]
  obtain ⟨C, hC⟩ := (h1.isBounded_of_continuous hl.ne'
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top))).exists_norm_le
  exact ⟨C, fun t => hC _ ⟨t, rfl⟩⟩

theorem const (a : G) : HasExpBound 0 fun _ => a :=
  of_periodic (f := fun _ => a) contDiff_const one_pos fun _ => rfl

/-- The coordinate of the plane has every positive bound. -/
theorem snd (hc : 0 < c) : HasExpBound c fun p : ℝ × ℂ => p.2 := by
  refine ⟨contDiff_snd, fun n => ?_⟩
  cases n with
  | zero => exact ⟨c⁻¹, fun p => by
      rw [norm_iteratedFDeriv_zero, inv_mul_eq_div, le_div_iff₀' hc]
      linarith [Real.add_one_le_exp (c * ‖p.2‖)]⟩
  | succ n =>
    obtain ⟨C, hC⟩ := ((const (ContinuousLinearMap.snd ℝ ℝ ℂ)).mono hc.le).exists_le n
    refine ⟨C, fun p => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    convert hC p
    exact (ContinuousLinearMap.snd ℝ ℝ ℂ).fderiv

end HasExpBound

/-! ### Decay and slow growth -/

/-- The function decays exponentially off the line with all its derivatives. -/
def HasDecay (u : ℝ × ℂ → G) : Prop := ∃ c, 0 < c ∧ HasExpBound (-c) u

/-- All derivatives of the function grow more slowly than the exponential functions. -/
def HasSlowGrowth (u : ℝ × ℂ → G) : Prop := ∀ c, 0 < c → HasExpBound c u

theorem isDecaying_iff {x : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} :
    IsDecaying x ↔ HasDecay fun p => x p.1 p.2 :=
  ⟨fun ⟨h, c, hc, h'⟩ => ⟨c, hc, h, h'⟩, fun ⟨c, hc, h⟩ => ⟨h.1, c, hc, h.2⟩⟩

theorem HasExpBound.hasSlowGrowth (h : HasExpBound 0 u) : HasSlowGrowth u :=
  fun _ hc => h.mono hc.le

theorem HasSlowGrowth.snd : HasSlowGrowth fun p : ℝ × ℂ => p.2 := fun _ => HasExpBound.snd

theorem HasSlowGrowth.clm (L : G →L[ℝ] G') (h : HasSlowGrowth u) :
    HasSlowGrowth fun p => L (u p) := fun c hc => (h c hc).clm L

theorem HasSlowGrowth.add (hu : HasSlowGrowth u) (hv : HasSlowGrowth v) :
    HasSlowGrowth fun p => u p + v p := fun c hc => (hu c hc).add (hv c hc)

theorem HasSlowGrowth.bilin (B : G →L[ℝ] G' →L[ℝ] G'') (hu : HasSlowGrowth u)
    (hw : HasSlowGrowth w) : HasSlowGrowth fun p => B (u p) (w p) := fun c hc => by
  simpa only [add_halves] using (hu _ (half_pos hc)).bilin B (hw _ (half_pos hc))

namespace HasDecay

theorem hasSlowGrowth (h : HasDecay u) : HasSlowGrowth u := fun _ hc =>
  let ⟨_, hc', h⟩ := h
  h.mono ((neg_neg_of_pos hc').trans hc).le

theorem clm (L : G →L[ℝ] G') (h : HasDecay u) : HasDecay fun p => L (u p) :=
  let ⟨c, hc, h⟩ := h
  ⟨c, hc, h.clm L⟩

theorem add (hu : HasDecay u) (hv : HasDecay v) : HasDecay fun p => u p + v p :=
  let ⟨c, hc, hu⟩ := hu
  let ⟨c', hc', hv⟩ := hv
  ⟨min c c', lt_min hc hc', (hu.mono (neg_le_neg (min_le_left c c'))).add
    (hv.mono (neg_le_neg (min_le_right c c')))⟩

theorem neg (h : HasDecay u) : HasDecay fun p => -u p := h.clm (-.id ℝ G)

theorem sub (hu : HasDecay u) (hv : HasDecay v) : HasDecay fun p => u p - v p := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- **Products** of functions with slow growth and decaying ones decay. -/
theorem bilin (B : G →L[ℝ] G' →L[ℝ] G'') (hu : HasSlowGrowth u) (hw : HasDecay w) :
    HasDecay fun p => B (u p) (w p) :=
  let ⟨c, hc, hw⟩ := hw
  ⟨c / 2, half_pos hc, ((hu _ (half_pos hc)).bilin B hw).mono (by linarith)⟩

protected theorem zero : HasDecay fun _ => (0 : G) :=
  ⟨1, one_pos, contDiff_const, fun n => ⟨0, fun p => by
    rw [iteratedFDeriv_fun_zero, zero_mul, Pi.zero_apply, norm_zero]⟩⟩

protected theorem sum {ι : Type*} (s : Finset ι) {u : ι → ℝ × ℂ → G}
    (h : ∀ i ∈ s, HasDecay (u i)) : HasDecay fun p => ∑ i ∈ s, u i p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact HasDecay.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (s.mem_insert_self i)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem contDiff (h : HasDecay u) : ContDiff ℝ ∞ u :=
  let ⟨_, _, h⟩ := h
  h.contDiff

theorem fderiv (h : HasDecay u) : HasDecay fun p => fderiv ℝ u p :=
  let ⟨c, hc, h⟩ := h
  ⟨c, hc, h.fderiv⟩

/-- The derivative along the time decays. -/
theorem deriv_fst (h : HasDecay u) : HasDecay fun p => deriv (fun s => u (s, p.2)) p.1 := by
  have h1 (p : ℝ × ℂ) : deriv (fun s => u (s, p.2)) p.1 = _root_.fderiv ℝ u p (1, 0) := by
    have h2 := HasFDerivAt.comp (g := u) p.1 (h.contDiff.differentiable (by simp) p).hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
    exact h2.hasDerivAt.deriv
  simp only [h1]
  exact h.fderiv.clm (.apply ℝ G (1, 0))

/-- The derivative in the plane along a vector field with slow growth decays. -/
theorem fderiv_snd (h : HasDecay u) {v : ℝ × ℂ → ℂ} (hv : HasSlowGrowth v) :
    HasDecay fun p => _root_.fderiv ℝ (fun z => u (p.1, z)) p.2 (v p) := by
  have h1 (p : ℝ × ℂ) : _root_.fderiv ℝ (fun z => u (p.1, z)) p.2 (v p) =
      _root_.fderiv ℝ u p (ContinuousLinearMap.inr ℝ ℝ ℂ (v p)) :=
    DFunLike.congr_fun (((h.contDiff.differentiable (by simp)) p).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right p.1 p.2)).fderiv (v p)
  simp only [h1]
  exact bilin (ContinuousLinearMap.apply ℝ G) (hv.clm (.inr ℝ ℝ ℂ)) h.fderiv

end HasDecay

/-! ### Complex functions and pairs -/

section Complex

variable {a b : ℝ × ℂ → ℂ} {x : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}

theorem HasSlowGrowth.conj (h : HasSlowGrowth a) : HasSlowGrowth fun p => conj (a p) :=
  h.clm conjCLE.toContinuousLinearMap

theorem HasSlowGrowth.mul (ha : HasSlowGrowth a) (hb : HasSlowGrowth b) :
    HasSlowGrowth fun p => a p * b p := ha.bilin (.mul ℝ ℂ) hb

theorem HasDecay.conj (h : HasDecay a) : HasDecay fun p => conj (a p) :=
  h.clm conjCLE.toContinuousLinearMap

namespace HasDecay

theorem mul (ha : HasSlowGrowth a) (hb : HasDecay b) : HasDecay fun p => a p * b p :=
  bilin (.mul ℝ ℂ) ha hb

theorem const_mul (c : ℂ) (hb : HasDecay b) : HasDecay fun p => c * b p :=
  hb.clm (.mul ℝ ℂ c)

theorem wirtinger (h : HasDecay a) :
    HasDecay fun p => wirtinger (fun z => a (p.1, z)) p.2 := by
  have h1 (v : ℂ) := h.fderiv_snd (HasExpBound.const v).hasSlowGrowth
  simpa only [StableMappingClass.Moduli.wirtinger, div_eq_inv_mul] using
    ((h1 1).sub ((h1 I).const_mul I)).const_mul 2⁻¹

theorem wirtingerBar (h : HasDecay a) :
    HasDecay fun p => wirtingerBar (fun z => a (p.1, z)) p.2 := by
  have h1 (v : ℂ) := h.fderiv_snd (HasExpBound.const v).hasSlowGrowth
  simpa only [StableMappingClass.Moduli.wirtingerBar, div_eq_inv_mul] using
    ((h1 1).add ((h1 I).const_mul I)).const_mul 2⁻¹

theorem dbar {q : ℂ → ℂ} (hq : HasSlowGrowth fun p => q p.2) (h : HasDecay a) :
    HasDecay fun p => dbar q (fun z => a (p.1, z)) p.2 :=
  (h.wirtingerBar.const_mul 2).sub (mul ((HasExpBound.const I).hasSlowGrowth.mul hq) h)

theorem del {q : ℂ → ℂ} (hq : HasSlowGrowth fun p => q p.2) (h : HasDecay a) :
    HasDecay fun p => del q (fun z => a (p.1, z)) p.2 :=
  (h.wirtinger.const_mul 2).sub (mul ((HasExpBound.const I).hasSlowGrowth.mul hq.conj) h)

end HasDecay

theorem IsDecaying.apply (h : IsDecaying x) (i : Fin 2) : HasDecay fun p => x p.1 p.2 i :=
  (isDecaying_iff.1 h).clm ((EuclideanSpace.proj i : _ →L[ℂ] ℂ).restrictScalars ℝ)

theorem HasDecay.isDecaying (ha : HasDecay a) (hb : HasDecay b) :
    IsDecaying fun t z => !₂[a (t, z), b (t, z)] := by
  have h (c d : ℂ) : !₂[c, d] = c • !₂[(1 : ℂ), 0] + d • !₂[(0 : ℂ), 1] := by
    ext i
    fin_cases i <;> simp
  rw [isDecaying_iff, funext fun p : ℝ × ℂ => h (a (p.1, p.2)) (b (p.1, p.2))]
  exact (ha.clm ((ContinuousLinearMap.toSpanSingleton ℂ _).restrictScalars ℝ)).add
    (hb.clm ((ContinuousLinearMap.toSpanSingleton ℂ _).restrictScalars ℝ))

end Complex

end SeibergWitten.VortexLine
