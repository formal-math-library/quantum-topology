import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Winding of closed curves in the punctured plane

A loop of period one in `ℂ` winds `k` times around the origin when it has a continuous logarithm
that grows by `2πik` over a period. The winding does not change along a homotopy of nowhere
vanishing loops.
-/

noncomputable section

open Complex Filter
open scoped Topology Real

namespace Port

/-- The map `f` has a continuous logarithm that increases by `2πik` over an interval of length
one. -/
def HasLogShift (f : ℝ → ℂ) (k : ℤ) : Prop :=
  ∃ θ : ℝ → ℂ, Continuous θ ∧ (∀ t, exp (θ t) = f t) ∧ ∀ t, θ (t + 1) = θ t + k * (2 * π * I)

/-- The exponential of an affine loop winds as often as its slope says. -/
lemma hasLogShift_exp (c : ℂ) (k : ℤ) :
    HasLogShift (fun t => exp (c + t * (k * (2 * π * I)))) k :=
  ⟨fun t => c + t * (k * (2 * π * I)), by fun_prop, fun _ => rfl, fun t => by push_cast; ring⟩

/-- A loop in the slit plane has winding zero. -/
lemma hasLogShift_of_mem_slitPlane {f : ℝ → ℂ} (hc : Continuous f) (hp : Function.Periodic f 1)
    (hf : ∀ t, f t ∈ slitPlane) : HasLogShift f 0 :=
  ⟨fun t => log (f t), hc.clog hf, fun t => exp_log (slitPlane_ne_zero (hf t)),
    fun t => by simp [hp t]⟩

/-- The winding of a loop is unique. -/
lemma HasLogShift.unique {f : ℝ → ℂ} {k l : ℤ} (hk : HasLogShift f k) (hl : HasLogShift f l) :
    k = l := by
  obtain ⟨θ, hθ, eθ, pθ⟩ := hk
  obtain ⟨η, hη, eη, pη⟩ := hl
  have hd : ∀ t, ∃ n : ℤ, θ t - η t = n * (2 * π * I) := fun t => by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((eθ t).trans (eη t).symm)
    exact ⟨n, by rw [hn]; ring⟩
  choose n hn using hd
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hcn : Continuous fun t => (n t : ℝ) := by
    have : (fun t => (n t : ℝ)) = fun t => (((θ t - η t) / (2 * π * I)).re) := by
      funext t; rw [hn, mul_div_cancel_right₀ _ h2]; simp
    rw [this]; fun_prop
  have hci : Continuous n := Int.isClosedEmbedding_coe_real.continuous_iff.2 hcn
  have h01 : n 1 = n 0 := PreconnectedSpace.constant (α := ℝ) inferInstance hci
  have e1 := hn 1
  rw [h01, ← hn 0, show (1 : ℝ) = 0 + 1 by norm_num, pθ, pη] at e1
  have : ((k : ℂ) - l) * (2 * π * I) = 0 := by linear_combination e1
  rcases mul_eq_zero.1 this with h | h
  · exact_mod_cast sub_eq_zero.1 h
  · exact absurd h h2

lemma HasLogShift.comp_neg {f : ℝ → ℂ} {k : ℤ} (h : HasLogShift f k) :
    HasLogShift (fun t => f (-t)) (-k) := by
  obtain ⟨θ, hθ, eθ, pθ⟩ := h
  refine ⟨fun t => θ (-t), hθ.comp continuous_neg, fun t => eθ (-t), fun t => ?_⟩
  have := pθ (-(t + 1))
  rw [show -(t + 1) + 1 = -t by ring] at this
  simp only [this]; push_cast; ring

/-- A non-zero factor does not change the winding. -/
lemma HasLogShift.const_mul {f : ℝ → ℂ} {k : ℤ} (h : HasLogShift f k) {c : ℂ} (hc : c ≠ 0) :
    HasLogShift (fun t => c * f t) k := by
  obtain ⟨θ, hθ, eθ, pθ⟩ := h
  refine ⟨fun t => log c + θ t, continuous_const.add hθ, fun t => ?_, fun t => ?_⟩
  · rw [exp_add, exp_log hc, eθ]
  · simp only [pθ]; ring

/-- A factor in the slit plane does not change the winding. -/
lemma HasLogShift.mul_slitPlane {f g : ℝ → ℂ} {k : ℤ} (h : HasLogShift f k) (hg : Continuous g)
    (hp : Function.Periodic g 1) (hs : ∀ t, g t ∈ slitPlane) :
    HasLogShift (fun t => g t * f t) k := by
  obtain ⟨θ, hθ, eθ, pθ⟩ := h
  refine ⟨fun t => log (g t) + θ t, (hg.clog hs).add hθ, fun t => ?_, fun t => ?_⟩
  · rw [exp_add, exp_log (slitPlane_ne_zero (hs t)), eθ]
  · simp only [pθ, hp t]; ring

/-- Two nearby loops have the same winding, so winding is invariant under homotopy. -/
lemma hasLogShift_of_homotopy {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F))
    (hp : ∀ s, Function.Periodic (F s) 1) (h0 : ∀ s t, F s t ≠ 0) {k : ℤ} {a : ℝ}
    (ha : HasLogShift (F a) k) (b : ℝ) : HasLogShift (F b) k := by
  have hcont : ∀ s, Continuous (F s) := fun s => hF.comp (by fun_prop : Continuous fun t => (s, t))
  have hnear : ∀ s, ∀ᶠ s' in 𝓝 s, ∀ t, F s' t / F s t ∈ slitPlane := fun s => by
    have hr : Continuous fun p : ℝ × ℝ => F p.1 p.2 / F s p.2 :=
      hF.div ((hcont s).comp continuous_snd) fun p => h0 s p.2
    have hev : ∀ᶠ s' in 𝓝 s, ∀ t ∈ Set.Icc (0 : ℝ) 1, F s' t / F s t ∈ slitPlane := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      exact hr.continuousAt.eventually_mem
        (isOpen_slitPlane.mem_nhds (by simp [div_self (h0 s t)]))
    filter_upwards [hev] with s' h' t
    have hfr := h' (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have per : ∀ r, F r (Int.fract t) = F r t := fun r => by
      have := (hp r).sub_int_mul_eq (n := ⌊t⌋) (x := t)
      rwa [mul_one] at this
    rwa [per, per] at hfr
  let S := {s : ℝ | HasLogShift (F s) k}
  have key : ∀ s, ∀ᶠ s' in 𝓝 s, (s' ∈ S ↔ s ∈ S) := fun s => by
    filter_upwards [hnear s] with s' h'
    have hp' : ∀ {u v}, Function.Periodic (fun t => F u t / F v t) 1 := fun {u v} =>
      (hp u).div (hp v)
    refine ⟨fun hS => ?_, fun hS => ?_⟩
    · have hinv : ∀ t, F s t / F s' t ∈ slitPlane := fun t => by
        have := h' t
        rw [mem_slitPlane_iff_arg] at this ⊢
        refine ⟨?_, div_ne_zero (h0 s t) (h0 s' t)⟩
        rw [← inv_div, Ne, arg_inv, if_neg this.1]
        intro hpi
        linarith [neg_pi_lt_arg (F s' t / F s t)]
      have := hS.mul_slitPlane ((hcont s).div (hcont s') (h0 s')) hp' hinv
      simpa only [S, Set.mem_ofPred_eq, Pi.div_apply, div_mul_cancel₀ _ (h0 s' _)] using this
    · have := hS.mul_slitPlane ((hcont s').div (hcont s) (h0 s)) hp' h'
      simpa only [S, Set.mem_ofPred_eq, Pi.div_apply, div_mul_cancel₀ _ (h0 s _)] using this
  have hopen : IsOpen S := isOpen_iff_eventually.2 fun s hs =>
    (key s).mono fun s' h' => h'.2 hs
  have hclosed : IsClosed S := ⟨isOpen_iff_eventually.2 fun s hs =>
    (key s).mono fun s' h' h'' => hs (h'.1 h'')⟩
  exact (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨a, ha⟩).ge (Set.mem_univ b)

end Port
