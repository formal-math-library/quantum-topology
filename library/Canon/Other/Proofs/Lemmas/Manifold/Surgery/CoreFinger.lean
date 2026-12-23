import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Exchange
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A finger across a core

A closed curve which misses the core of a tube and meets the tube is closest to the core somewhere.
A finger pushed from there along the radius, supported inside the tube, carries the curve across
the core once. In the coordinates with the circle factors exchanged the changed arc winds once more,
or once less, along the new core.

## Main results

* `Canon.exists_isSupportedDiffeotopic_finger`: a supported diffeotopy of space carrying a point of
  an axis past the origin along the axis.
* `Canon.IsTubeSystem.exists_signed_finger`: the finger across a core, in either direction;
* `Canon.IsTubeSystem.exists_finger`: a finger across a core.
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon

theorem norm_unitPoint (t : ℝ) : ‖unitPoint t‖ = 1 := Circle.norm_coe _

theorem unitPoint_add (s t : ℝ) : unitPoint (s + t) = unitPoint s * unitPoint t := by
  simp only [unitPoint, mul_add, Circle.exp_add, Circle.coe_mul]

theorem unitPoint_half : unitPoint (1 / 2) = -1 := by
  rw [unitPoint, show 2 * π * (1 / 2) = π by ring, Circle.coe_exp, Complex.exp_pi_mul_I]

theorem unitPoint_add_one (t : ℝ) : unitPoint (t + 1) = unitPoint t := by
  rw [unitPoint, unitPoint, mul_add, mul_one, Circle.exp_add,
    show Circle.exp (2 * π) = 1 from Circle.ext (by simp [Circle.coe_exp]), mul_one]

theorem unitPoint_neg_mul_self (t : ℝ) : unitPoint (-t) * unitPoint t = 1 := by
  rw [← unitPoint_add, neg_add_cancel]
  simp [unitPoint]

theorem norm_mul_unitPoint_arg (z : ℂ) : (‖z‖ : ℂ) * unitPoint (z.arg / (2 * π)) = z := by
  rw [unitPoint, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp,
    Complex.norm_mul_exp_arg_mul_I]

theorem unitPoint_eq_exp (t : ℝ) : unitPoint t = Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) :=
  Circle.coe_exp _

theorem contDiff_unitPoint : ContDiff ℝ ∞ unitPoint := by
  rw [funext unitPoint_eq_exp]
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    contDiff_const).cexp

theorem hasDerivAt_unitPoint (t : ℝ) :
    HasDerivAt unitPoint (2 * π * Complex.I * unitPoint t) t := by
  rw [funext unitPoint_eq_exp]
  have h : HasDerivAt (fun s : ℝ => ((2 * π * s : ℝ) : ℂ) * Complex.I)
      (((2 * π * 1 : ℝ) : ℂ) * Complex.I) t :=
    (((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp).mul_const _
  refine h.cexp.congr_deriv ?_
  push_cast
  ring

/-- A small displacement against the middle axis, equal to a constant near a segment of the
axis and vanishing outside a box around it. -/
private theorem exists_axisDisplacement {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ (c : ℝ) (Y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)), 0 < c ∧
      IsSupportedDiffeotopic (fun q => q + Y q) ∧ (∀ q, Y q 0 = 0 ∧ Y q 2 = 0 ∧ Y q 1 ≤ 0) ∧
      (∀ q, Y q ≠ 0 → |q 0| < ε ∧ |q 2| < ε ∧ q 1 ∈ Ioo (-ε) (r + ε)) ∧
      ∀ q, q 0 = 0 → q 2 = 0 → q 1 ∈ Icc 0 r → Y q 1 = -c := by
  obtain ⟨b₀, hb₀in, hb₀out⟩ : ∃ b : ContDiffBump (0 : ℝ), 0 < b.rIn ∧ b.rOut = ε / 2 :=
    ⟨⟨ε / 4, ε / 2, by positivity, by linarith⟩, by positivity, rfl⟩
  obtain ⟨b₁, hb₁in, hb₁out⟩ :
      ∃ b : ContDiffBump (r / 2), b.rIn = r / 2 ∧ b.rOut = r / 2 + ε / 2 :=
    ⟨⟨r / 2, r / 2 + ε / 2, by positivity, by linarith⟩, rfl, rfl⟩
  let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => b₀ (q 0) * b₁ (q 1) * b₀ (q 2)
  have hws : ContDiff ℝ ∞ w := by
    have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q k := fun k =>
      contDiff_piLp_apply (p := 2) (i := k)
    exact ((b₀.contDiff.comp (hc 0)).mul (b₁.contDiff.comp (hc 1))).mul (b₀.contDiff.comp (hc 2))
  have hwout : ∀ q, w q ≠ 0 → |q 0| < ε ∧ |q 2| < ε ∧ q 1 ∈ Ioo (-ε) (r + ε) := by
    intro q hq
    obtain ⟨⟨h₀, h₁⟩, h₂⟩ : (q 0 ∈ ball (0 : ℝ) (ε / 2) ∧
        q 1 ∈ ball (r / 2) (r / 2 + ε / 2)) ∧ q 2 ∈ ball (0 : ℝ) (ε / 2) := by
      have h := mul_ne_zero_iff.1 hq
      have h' := mul_ne_zero_iff.1 h.1
      have e₀ : ∀ x, b₀ x ≠ 0 → x ∈ ball (0 : ℝ) (ε / 2) := fun x hx => by
        rw [← mem_support, b₀.support_eq, hb₀out] at hx
        exact hx
      have e₁ : ∀ x, b₁ x ≠ 0 → x ∈ ball (r / 2) (r / 2 + ε / 2) := fun x hx => by
        rw [← mem_support, b₁.support_eq, hb₁out] at hx
        exact hx
      exact ⟨⟨e₀ _ h'.1, e₁ _ h'.2⟩, e₀ _ h.2⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at h₀ h₂
    rw [mem_ball, Real.dist_eq, abs_lt] at h₁
    exact ⟨by linarith, by linarith, by linarith [h₁.1], by linarith [h₁.2]⟩
  have hwc : HasCompactSupport w := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
      (2 * ε + (r + ε))) fun q hq => by_contra fun hne => hq ?_
    obtain ⟨h₀, h₂, h₁⟩ := hwout q hne
    have h₁' : |q 1| ≤ r + ε := abs_le.2 ⟨by linarith [h₁.1], h₁.2.le⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by linarith)]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs]
    nlinarith [abs_nonneg (q 0), abs_nonneg (q 1), abs_nonneg (q 2)]
  obtain ⟨K, hK⟩ := (hws.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hwc.fderiv ℝ)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (2 * (K + 1)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  let v : EuclideanSpace ℝ (Fin 3) := -c • EuclideanSpace.single 1 1
  refine ⟨c, fun q => w q • v, hc0,
    isSupportedDiffeotopic_add (hws.smul contDiff_const) (fun q => ?_) hwc.smul_right,
    fun q => ⟨by simp [v], by simp [v], ?_⟩, fun q hq => hwout q fun h => hq (by simp [h]),
    fun q h₀ h₂ h₁ => ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_smul_const (hws.differentiable (by simp) q),
      ContinuousLinearMap.norm_smulRight_apply]
    have hv : ‖v‖ = c := by simp [v, norm_smul, abs_of_pos hc0]
    rw [hv]
    calc ‖fderiv ℝ w q‖ * c ≤ (K + 1) * c :=
          mul_le_mul_of_nonneg_right ((hK q).trans (by linarith)) hc0.le
      _ = ((1 / 2 : NNReal) : ℝ) := by rw [hc]; push_cast; field_simp
  · have : 0 ≤ w q * c :=
      mul_nonneg (mul_nonneg (mul_nonneg b₀.nonneg b₁.nonneg) b₀.nonneg) hc0.le
    simp [v]
    linarith
  · have e₁ : b₁ (q 1) = 1 := b₁.one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq, hb₁in]
      exact abs_le.2 ⟨by linarith [h₁.1], by linarith [h₁.2]⟩)
    have e₀ : b₀ (0 : ℝ) = 1 := b₀.one_of_mem_closedBall (mem_closedBall_self hb₀in.le)
    simp [v, w, h₀, h₂, e₀, e₁]

/-- A supported diffeotopy of space that keeps the outer coordinates, moves only points near a
segment of the middle axis, and carries the far end of the segment past the origin. -/
theorem exists_isSupportedDiffeotopic_finger {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsSupportedDiffeotopic G ∧
      (∀ q, G q 0 = q 0 ∧ G q 2 = q 2) ∧
      (∀ q, G q ≠ q → |q 0| < ε ∧ |q 2| < ε ∧ q 1 ∈ Ioo (-ε) (r + ε)) ∧
      G !₂[0, r, 0] 1 < 0 := by
  obtain ⟨c, Y, hc, hS, hY, hYout, hYc⟩ := exists_axisDisplacement hr hε
  let S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => q + Y q
  have hSk : ∀ q k, S q k = q k + Y q k := fun q k => rfl
  obtain ⟨N, hN⟩ := exists_nat_gt (r / c)
  rw [div_lt_iff₀ hc] at hN
  have hkeep : ∀ k q, S^[k] q 0 = q 0 ∧ S^[k] q 2 = q 2 := by
    intro k q
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', hSk, hSk, (hY _).1, (hY _).2.1, add_zero, add_zero]
      exact ih
  have hiter : ∀ k : ℕ, IsSupportedDiffeotopic S^[k] := fun k => by
    induction k with
    | zero => exact isSupportedDiffeotopic_id
    | succ k ih => rw [Function.iterate_succ']; exact hS.comp ih
  refine ⟨S^[N], hiter N, hkeep N, fun q hq => ?_, ?_⟩
  · by_contra hout
    refine hq (Function.IsFixedPt.iterate ?_ N)
    have : Y q = 0 := by_contra fun h => hout (hYout q h)
    simp [Function.IsFixedPt, S, this]
  · suffices key : ∀ k : ℕ, S^[k] !₂[0, r, 0] 1 ≤ r ∧
        (S^[k] !₂[0, r, 0] 1 < 0 ∨ S^[k] !₂[0, r, 0] 1 ≤ r - k * c) by
      rcases (key N).2 with h | h
      · exact h
      · linarith
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨h₀, h₂⟩ := hkeep k !₂[0, r, 0]
      rw [Function.iterate_succ_apply']
      generalize S^[k] !₂[0, r, 0] = p at h₀ h₂ ih ⊢
      rw [hSk]
      have hle := (hY p).2.2
      refine ⟨by linarith [ih.1], ?_⟩
      rcases lt_or_ge (p 1) 0 with h | h
      · exact .inl (by linarith)
      · right
        rw [hYc p (h₀.trans (by simp)) (h₂.trans (by simp)) ⟨h, ih.1⟩]
        rcases ih.2 with h' | h'
        · linarith
        · push_cast
          linarith

/-- The slab of half width a quarter about the origin as a copy of space. -/
def fingerChart (q : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  (Real.arctan (q 0) / (2 * π), ⟨q 1, q 2⟩)

theorem fingerChart_injective : Injective fingerChart := fun p q h => by
  simp only [fingerChart, Prod.mk.injEq, Complex.mk.injEq,
    div_left_inj' Real.two_pi_pos.ne'] at h
  ext k
  fin_cases k
  · exact Real.arctan_injective h.1
  · exact h.2.1
  · exact h.2.2

theorem abs_fingerChart_fst (q : EuclideanSpace ℝ (Fin 3)) : |(fingerChart q).1| < 1 / 4 := by
  have h₁ := Real.arctan_lt_pi_div_two (q 0)
  have h₂ := Real.neg_pi_div_two_lt_arctan (q 0)
  rw [fingerChart, abs_div, abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos, abs_lt]
  constructor <;> linarith

theorem fingerChart_tan {t : ℝ} (ht : |t| < 1 / 4) (z : ℂ) :
    fingerChart !₂[Real.tan (2 * π * t), z.re, z.im] = (t, z) := by
  have hpi := Real.pi_pos
  obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
  refine Prod.ext ?_ (Complex.ext rfl rfl)
  change Real.arctan (Real.tan (2 * π * t)) / (2 * π) = t
  rw [Real.arctan_tan (by nlinarith) (by nlinarith)]
  field_simp

theorem isLocalDiffeomorph_fingerChart :
    IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ fingerChart := fun q => by
  let Φ : PartialDiffeomorph (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (EuclideanSpace ℝ (Fin 3)) (ℝ × ℂ) ∞ :=
    { toFun := fingerChart
      invFun := fun p => !₂[Real.tan (2 * π * p.1), p.2.re, p.2.im]
      source := univ
      target := {p | |p.1| < 1 / 4}
      map_source' := fun q _ => abs_fingerChart_fst q
      map_target' := fun _ _ => trivial
      left_inv' := fun q _ => fingerChart_injective (fingerChart_tan (abs_fingerChart_fst q) _)
      right_inv' := fun p hp => fingerChart_tan hp p.2
      open_source := isOpen_univ
      open_target := isOpen_lt (continuous_fst.abs) continuous_const
      contMDiffOn_toFun := by
        have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q k := fun k =>
          contDiff_piLp_apply (p := 2) (i := k)
        have h : ContDiff ℝ ∞ fingerChart :=
          ((Real.contDiff_arctan.comp (hc 0)).div_const _).prodMk
            (Complex.equivRealProdCLM.symm.contDiff.comp ((hc 1).prodMk (hc 2)))
        exact h.contMDiff.contMDiffOn
      contMDiffOn_invFun := by
        intro p hp
        refine (ContDiffAt.contMDiffAt ?_).contMDiffWithinAt
        refine contDiffAt_piLp (p := 2) |>.2 fun k => ?_
        fin_cases k
        · refine (Real.contDiffAt_tan.2 ?_).comp p (contDiffAt_const.mul contDiffAt_fst)
          refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' <;>
            nlinarith [abs_lt.1 (show |p.1| < 1 / 4 from hp), Real.pi_pos]
        · exact Complex.reCLM.contDiff.contDiffAt.comp p contDiffAt_snd
        · exact Complex.imCLM.contDiff.contDiffAt.comp p contDiffAt_snd }
  exact ⟨Φ, mem_univ q, fun _ _ => rfl⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n m : ℕ} {σ : Fin n → ℝ × ℂ → M} {τ : Fin m → ℝ × ℂ → M}

/-- **The finger across a core.** A core of a system of tubes which misses the cores of another
system and meets one of its tubes is carried across the core of that tube by an isotopy inside the
tube, in either of the two directions. The two arcs that differ are given in the coordinates of
the tube, by angle, logarithm of radius and time, where their ends differ by the chosen turn. -/
theorem IsTubeSystem.exists_signed_finger [T2Space M] (h : IsTubeSystem σ) (h' : IsTubeSystem τ)
    (i : Fin n) (j : Fin m) (hav : ∀ s, τ j (s, 0) ∉ tubeCores σ)
    (hmeet : ∃ s, τ j (s, 0) ∈ range (σ i)) {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ (f : M → M) (a b : ℝ) (L L' : C(ℝ, ℝ × ℝ × ℝ)),
      IsIsotopicToIdIn (𝓡 3) (range (σ i)) f ∧ (∀ s, f (τ j (s, 0)) ∉ tubeCores σ) ∧
      a < b ∧ b < a + 1 ∧ (∀ s ∈ Icc b (a + 1), f (τ j (s, 0)) = τ j (s, 0)) ∧
      (∀ s ∈ Icc a b,
        σ i ((L s).2.2, Real.exp (L s).2.1 * unitPoint (L s).1) = τ j (s, 0)) ∧
      (∀ s ∈ Icc a b,
        σ i ((L' s).2.2, Real.exp (L' s).2.1 * unitPoint (L' s).1) = f (τ j (s, 0))) ∧
      L' a = L a ∧ L' b = L b + (e, 0, 0) := by
  set γ : ℝ → M := fun s => τ j (s, 0)
  have hγc : Continuous γ :=
    (h'.isLocalDiffeomorph j).contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hne : ∀ p s, σ i p = γ s → p.2 ≠ 0 := fun p s e h0 =>
    hav s (show γ s ∈ _ from e ▸ h.mem_tubeCores_iff.2 h0)
  have hfract : ∀ s, γ (Int.fract s) = γ s := fun s =>
    h'.congr_apply ⟨rfl, rfl, ⌊s⌋, (Int.fract_add_floor s).symm⟩
  -- the point of the curve nearest to the core
  obtain ⟨s₁, p₁, hp₁⟩ := hmeet
  set Q : Set (ℝ × ℂ) :=
    (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) ‖p₁.2‖) ∩ σ i ⁻¹' (γ '' Icc 0 1)
  have hmemQ : ∀ p s, σ i p = γ s → ‖p.2‖ ≤ ‖p₁.2‖ → (Int.fract p.1, p.2) ∈ Q := fun p s e hp =>
    ⟨⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.2 hp⟩,
      Int.fract s, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, (hfract s).trans
        (e.symm.trans (h.congr_apply (i := i) (j := i) (p := (Int.fract p.1, p.2)) (q := p)
          ⟨rfl, rfl, ⌊p.1⌋, (Int.fract_add_floor _).symm⟩).symm)⟩
  obtain ⟨⟨t₀, w₀⟩, hw₀Q, hminQ⟩ := ((isCompact_Icc.prod (isCompact_closedBall 0 _)).inter_right
    (((isCompact_Icc.image hγc).isClosed).preimage
      (h.isLocalDiffeomorph i).contMDiff.continuous)).exists_isMinOn
    ⟨_, hmemQ p₁ s₁ hp₁ le_rfl⟩ (f := fun q : ℝ × ℂ => ‖q.2‖) continuous_snd.norm.continuousOn
  obtain ⟨⟨-, hw₀le⟩, s₀, -, hs₀⟩ := hw₀Q
  rw [mem_closedBall_zero_iff] at hw₀le
  have hmin : ∀ p s, σ i p = γ s → ‖w₀‖ ≤ ‖p.2‖ := fun p s e => by
    rcases le_total ‖p.2‖ ‖p₁.2‖ with hp | hp
    · have := hminQ (hmemQ p s e hp)
      exact this
    · exact hw₀le.trans hp
  set r₀ := ‖w₀‖
  have hr₀ : 0 < r₀ := norm_pos_iff.2 (hne _ s₀ hs₀.symm)
  set θ := w₀.arg / (2 * π)
  have hw₀ : (r₀ : ℂ) * unitPoint θ = w₀ := norm_mul_unitPoint_arg w₀
  -- the lift of the curve to the tube
  obtain ⟨Φ, hq₀, hΦ⟩ := h.isLocalDiffeomorph i (t₀, w₀)
  have hmem₀ : γ s₀ ∈ Φ.target := by rw [hs₀, hΦ hq₀]; exact Φ.map_source hq₀
  set V : ℝ → ℝ × ℂ := fun s => Φ.symm (γ s)
  have hV₀ : V s₀ = (t₀, w₀) := by simp only [V]; rw [hs₀, hΦ hq₀]; exact Φ.left_inv hq₀
  have hVσ : ∀ s, γ s ∈ Φ.target → σ i (V s) = γ s := fun s hs => by
    rw [hΦ (Φ.symm.map_source hs)]; exact Φ.right_inv hs
  have hΨ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (Φ.symm ∘ τ j) (s₀, 0) :=
    (h'.isLocalDiffeomorph j (s₀, 0)).comp _ _ ⟨Φ.symm, hmem₀, fun _ _ => rfl⟩
  obtain ⟨V', hV', hV'0⟩ : ∃ V' : ℝ × ℂ, HasDerivAt V V' s₀ ∧ V' ≠ 0 := by
    have hb := bijective_differential hΨ (by simp)
    rw [differential, mfderiv_eq_fderiv] at hb
    refine ⟨fderiv ℝ (Φ.symm ∘ τ j) (s₀, 0) (1, 0), ?_, fun h0 => ?_⟩
    · exact ((contMDiffAt_iff_contDiffAt.1 hΨ.contMDiffAt).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt s₀
          ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ (0 : ℂ)))
    · have h2 := hb.1 (h0.trans (map_zero _).symm)
      simp at h2
  obtain ⟨T', W'⟩ := V'
  have hT : HasDerivAt (fun s => (V s).1) T' s₀ :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s₀ hV'
  have hW : HasDerivAt (fun s => (V s).2) W' s₀ :=
    (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s₀ hV'
  have hVt : ∀ᶠ s in 𝓝 s₀, γ s ∈ Φ.target :=
    hγc.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hmem₀)
  -- the turn of the frame, making the nearest point transversal
  set X := W' * unitPoint (-θ) with hX
  have hXre : X.re = 0 := by
    have hd := hW.norm_sq
    have hlm : IsLocalMin (fun s => ‖(V s).2‖ ^ 2) s₀ := by
      filter_upwards [hVt] with s hs
      rw [hV₀]
      exact pow_le_pow_left₀ (norm_nonneg _) (hmin _ _ (hVσ s hs)) 2
    have h0 := hlm.hasDerivAt_eq_zero hd
    rw [hV₀] at h0
    simp only [Complex.inner] at h0
    have hconj : starRingEnd ℂ w₀ = r₀ * unitPoint (-θ) := by
      rw [← hw₀, map_mul, Complex.conj_ofReal]
      congr 1
      rw [unitPoint, unitPoint, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, mul_neg]
    rw [hconj, ← mul_assoc, mul_comm W' (r₀ : ℂ), mul_assoc, ← hX,
      Complex.re_ofReal_mul] at h0
    simpa [hr₀.ne'] using h0
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, T' + c₀ * X.im ≠ 0 := by
    by_cases hT0 : T' = 0
    · refine ⟨1, ?_⟩
      rw [hT0, zero_add, one_mul]
      intro hX0
      have hW0 : W' = 0 := by
        have : X = 0 := Complex.ext hXre hX0
        simpa [hX, unitPoint] using this
      exact hV'0 (Prod.ext hT0 hW0)
    · exact ⟨0, by simpa using hT0⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, X.im - 2 * π * k * (T' + c₀ * X.im) * r₀ = -e :=
    ⟨(X.im + e) / (2 * π * (T' + c₀ * X.im) * r₀), by
      have hden : 2 * π * (T' + c₀ * X.im) * r₀ ≠ 0 :=
        mul_ne_zero (mul_ne_zero Real.two_pi_pos.ne' hc₀) hr₀.ne'
      rw [show 2 * π * ((X.im + e) / (2 * π * (T' + c₀ * X.im) * r₀)) * (T' + c₀ * X.im) * r₀ =
        (X.im + e) / (2 * π * (T' + c₀ * X.im) * r₀) * (2 * π * (T' + c₀ * X.im) * r₀) by ring,
        div_mul_cancel₀ _ hden]
      ring⟩
  -- the coordinates of the finger: a turned frame, sheared in time
  let A : ℝ × ℂ → ℝ × ℂ := fun p =>
    (p.1 + t₀ - c₀ * (p.2 * unitPoint (θ + k * p.1) * unitPoint (-θ)).im,
      p.2 * unitPoint (θ + k * p.1))
  let u₀ : ℝ × ℂ → ℝ := fun p => p.1 - t₀ + c₀ * (p.2 * unitPoint (-θ)).im
  let A' : ℝ × ℂ → ℝ × ℂ := fun p => (u₀ p, p.2 * unitPoint (-(θ + k * u₀ p)))
  have hu₀ : ContDiff ℝ ∞ u₀ := (contDiff_fst.sub contDiff_const).add
    (contDiff_const.mul (Complex.imCLM.contDiff.comp (contDiff_snd.mul contDiff_const)))
  have hturn : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2 * unitPoint (θ + k * p.1) :=
    contDiff_snd.mul
      (contDiff_unitPoint.comp (contDiff_const.add (contDiff_const.mul contDiff_fst)))
  let Ad : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) :=
    { toFun := A
      invFun := A'
      left_inv := fun p => by
        simp only [A, A', u₀]
        rw [show p.1 + t₀ - c₀ * (p.2 * unitPoint (θ + k * p.1) * unitPoint (-θ)).im - t₀ +
          c₀ * (p.2 * unitPoint (θ + k * p.1) * unitPoint (-θ)).im = p.1 by ring, mul_assoc,
          mul_comm (unitPoint (θ + k * p.1)), unitPoint_neg_mul_self, mul_one]
      right_inv := fun p => by
        have e₂ : p.2 * unitPoint (-(θ + k * u₀ p)) * unitPoint (θ + k * u₀ p) = p.2 := by
          rw [mul_assoc, unitPoint_neg_mul_self, mul_one]
        simp only [A, A']
        rw [e₂]
        exact Prod.ext (by simp only [u₀]; ring) rfl
      contMDiff_toFun := (((contDiff_fst.add contDiff_const).sub (contDiff_const.mul
        (Complex.imCLM.contDiff.comp (hturn.mul contDiff_const)))).prodMk hturn).contMDiff
      contMDiff_invFun := (hu₀.prodMk (contDiff_snd.mul (contDiff_unitPoint.comp
        (contDiff_const.add (contDiff_const.mul hu₀)).neg))).contMDiff }
  set ℓ : ℝ → ℝ × ℂ := fun s => A' (V s)
  have hℓσ : ∀ s, γ s ∈ Φ.target → σ i (A (ℓ s)) = γ s := fun s hs => by
    rw [show A (ℓ s) = V s from Ad.apply_symm_apply (V s)]; exact hVσ s hs
  have hw₀' : w₀ * unitPoint (-θ) = r₀ := by
    rw [← hw₀, mul_assoc, mul_comm (unitPoint θ), unitPoint_neg_mul_self, mul_one]
  have hu0 : u₀ (t₀, w₀) = 0 := by
    simp only [u₀, hw₀', Complex.ofReal_im, mul_zero, sub_self, add_zero]
  have hℓ₀ : ℓ s₀ = (0, (r₀ : ℂ)) := by
    simp only [ℓ, hV₀, A', hu0, mul_zero, add_zero, hw₀']
  have hℓim : HasDerivAt (fun s => (ℓ s).2.im)
      (X.im - 2 * π * k * (T' + c₀ * X.im) * r₀) s₀ := by
    have hφ : HasDerivAt (fun s => u₀ (V s)) (T' + c₀ * X.im) s₀ :=
      (hT.sub_const t₀).add
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s₀
          (hW.mul_const (unitPoint (-θ)))).const_mul c₀)
    have hg : HasDerivAt (fun s => -(θ + k * u₀ (V s))) (-(k * (T' + c₀ * X.im))) s₀ :=
      ((hφ.const_mul k).const_add θ).neg
    have hu := (hasDerivAt_unitPoint _).scomp s₀ hg
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s₀ (hW.mul hu)
    refine this.congr_deriv ?_
    simp only [hV₀, Function.comp_apply, hu0, mul_zero, add_zero, Complex.real_smul,
      Complex.imCLM_apply]
    rw [show w₀ * (((-(k * (T' + c₀ * X.im)) : ℝ) : ℂ) * (2 * π * Complex.I * unitPoint (-θ))) =
      (((-(k * (T' + c₀ * X.im)) * (2 * π) * r₀ : ℝ) : ℂ) * Complex.I) *
        (unitPoint (-θ) * unitPoint θ) from by
        rw [← hw₀]; push_cast; ring, unitPoint_neg_mul_self, mul_one, Complex.add_im, ← hX]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
    ring
  set y' := X.im - 2 * π * k * (T' + c₀ * X.im) * r₀
  have hy' : y' ≠ 0 := by rcases he with rfl | rfl <;> norm_num [hk]
  -- the window
  have hℓc : ∀ᶠ s in 𝓝 s₀, ContinuousAt ℓ s := by
    filter_upwards [hVt.eventually_nhds] with s hs
    exact (show Continuous A' from Ad.symm.continuous).continuousAt.comp
      (((Φ.symm.contMDiffOn_toFun.continuousOn.continuousAt
        (Φ.open_target.mem_nhds hs.self_of_nhds)).comp hγc.continuousAt))
  have hℓat := hℓc.self_of_nhds
  have hev : ∀ᶠ s in 𝓝 s₀, γ s ∈ Φ.target ∧ ContinuousAt ℓ s ∧ |(ℓ s).1| < 1 / 4 ∧
      0 < (ℓ s).2.re ∧ (s ≠ s₀ → 0 < y' * (ℓ s).2.im * (s - s₀)) := by
    refine hVt.and (hℓc.and (Eventually.and ?_ (Eventually.and ?_ ?_)))
    · exact ((continuous_fst.continuousAt.comp hℓat).abs).eventually_lt continuousAt_const
        (by simp [hℓ₀])
    · exact continuousAt_const.eventually_lt
        ((Complex.continuous_re.comp continuous_snd).continuousAt.comp hℓat)
        (by simp [hℓ₀, hr₀])
    · have hs := hasDerivAt_iff_tendsto_slope.1 hℓim
      have hpos : 0 < y' * y' := mul_self_pos.2 hy'
      refine eventually_nhdsWithin_iff.1 (?_ : ∀ᶠ s in 𝓝[≠] s₀, 0 < y' * (ℓ s).2.im * (s - s₀))
      filter_upwards [(hs.const_mul y').eventually (eventually_gt_nhds hpos), self_mem_nhdsWithin]
        with s hs hne
      have hsq : 0 < (s - s₀) * (s - s₀) := mul_self_pos.2 (sub_ne_zero.2 hne)
      have h0 : (ℓ s₀).2.im = 0 := by simp [hℓ₀]
      rw [slope_def_field, h0, sub_zero] at hs
      calc (0 : ℝ) < y' * ((ℓ s).2.im / (s - s₀)) * ((s - s₀) * (s - s₀)) := mul_pos hs hsq
        _ = _ := by field_simp [sub_ne_zero.2 hne]
  obtain ⟨δ₀, hδ₀, hwin⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min (δ₀ / 2) (1 / 4)
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ δ₀ / 2 := min_le_left _ _
  have hδ₂ : δ ≤ 1 / 4 := min_le_right _ _
  set a := s₀ - δ
  set b := s₀ + δ
  have hw : ∀ s ∈ Icc a b, γ s ∈ Φ.target ∧ ContinuousAt ℓ s ∧ |(ℓ s).1| < 1 / 4 ∧
      0 < (ℓ s).2.re ∧ (s ≠ s₀ → 0 < y' * (ℓ s).2.im * (s - s₀)) := fun s hs => hwin (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2])
  have haI : a ∈ Icc a b := ⟨le_rfl, by linarith⟩
  have hbI : b ∈ Icc a b := ⟨by linarith, le_rfl⟩
  have hya : 0 < |(ℓ a).2.im| := abs_pos.2 fun h0 => by
    have := (hw a haI).2.2.2.2 (by linarith)
    rw [h0, mul_zero, zero_mul] at this
    exact lt_irrefl 0 this
  have hyb : 0 < |(ℓ b).2.im| := abs_pos.2 fun h0 => by
    have := (hw b hbI).2.2.2.2 (by linarith)
    rw [h0, mul_zero, zero_mul] at this
    exact lt_irrefl 0 this
  -- room for the finger
  set C' := γ '' Icc b (a + 1)
  have hseg : ∀ x ∈ Icc 0 r₀, σ i (A (0, (x : ℂ))) ∉ C' := by
    rintro x hx ⟨s, hs, he⟩
    have hn : ‖(A (0, (x : ℂ))).2‖ = x := by
      simp [A, norm_unitPoint, abs_of_nonneg hx.1]
    have hx' : x = r₀ := le_antisymm hx.2 (hn ▸ hmin _ s he.symm)
    rw [hx', ← hℓ₀, hℓσ s₀ hmem₀] at he
    obtain ⟨-, -, q, hq⟩ := h'.eq_imp j j _ _ he.symm
    change s = s₀ + q at hq
    have h1 : (0 : ℝ) < q := by linarith [hs.1]
    have h2 : (q : ℝ) < 1 := by linarith [hs.2]
    norm_cast at h1 h2
    omega
  have hρc : Continuous fun p => σ i (A p) :=
    (h.isLocalDiffeomorph i).contMDiff.continuous.comp Ad.continuous
  obtain ⟨η, hη, hηC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := r₀)).image
      (continuous_const.prodMk Complex.continuous_ofReal :
        Continuous fun x : ℝ => ((0 : ℝ), (x : ℂ)))).exists_thickening_subset_open
    (((isCompact_Icc.image hγc).isClosed.preimage hρc).isOpen_compl)
    (image_subset_iff.2 fun x hx => hseg x hx)
  obtain ⟨η', hη', hsmall⟩ := Metric.continuous_iff.1
    (Real.continuous_arctan.div_const (2 * π)) 0 η hη
  set ε := min (min η' (η / 2)) (min |(ℓ a).2.im| |(ℓ b).2.im|)
  have hε : 0 < ε := lt_min (lt_min hη' (by positivity)) (lt_min hya hyb)
  obtain ⟨G, hG, hGk, hGs, hG₀⟩ := exists_isSupportedDiffeotopic_finger hr₀ hε
  set c : EuclideanSpace ℝ (Fin 3) → M := fun q => σ i (A (fingerChart q))
  have hcl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ c := fun q =>
    ((isLocalDiffeomorph_fingerChart q).comp _ _ (Ad.isLocalDiffeomorph _)).comp _ _
      (h.isLocalDiffeomorph i _)
  have hci : Injective c := fun p q e => by
    obtain ⟨-, hz, l, hl⟩ := h.eq_imp i i _ _ e
    refine fingerChart_injective (Ad.injective (Prod.ext ?_ hz))
    simp only [A] at hz hl ⊢
    rw [hz] at hl
    replace hl : (fingerChart q).1 + t₀ = (fingerChart p).1 + t₀ + l := by linarith
    have h1 := abs_lt.1 (abs_fingerChart_fst p)
    have h2 := abs_lt.1 (abs_fingerChart_fst q)
    have h3 : (-1 : ℝ) < l := by linarith
    have h4 : (l : ℝ) < 1 := by linarith
    norm_cast at h3 h4
    obtain rfl : l = 0 := by omega
    change (fingerChart p).1 + t₀ - _ = (fingerChart q).1 + t₀ - _
    rw [hz]
    push_cast at hl
    linarith
  set f := extendById c G
  have hf : IsIsotopicToIdIn (𝓡 3) (range (σ i)) f :=
    isIsotopicToIdIn_extendById_of_supported (U := range (σ i)) hcl hci
      (range_subset_iff.2 fun q => mem_range_self _) hG
  have hfix : ∀ s ∈ Icc b (a + 1), f (γ s) = γ s := fun s hs => by
    by_cases hr : γ s ∈ range c
    · obtain ⟨q, hq⟩ := hr
      rw [← hq]
      change extendById c G (c q) = c q
      rw [extendById_apply hci]
      by_contra hne'
      obtain ⟨h₀, h₂, h₁⟩ := hGs q fun e => hne' (by rw [e])
      refine hηC ?_ (show σ i (A (fingerChart q)) ∈ C' from ⟨s, hs, hq.symm⟩)
      have hεη : ε ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hεη' : ε ≤ η' := (min_le_left _ _).trans (min_le_left _ _)
      refine mem_thickening_iff.2 ⟨((0 : ℝ), ((max 0 (min (q 1) r₀) : ℝ) : ℂ)),
        ⟨_, ⟨le_max_left _ _, max_le hr₀.le (min_le_right _ _)⟩, rfl⟩, ?_⟩
      have hd₁ := hsmall (q 0) (by rw [Real.dist_eq, sub_zero]; linarith)
      rw [Real.arctan_zero, zero_div] at hd₁
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨hd₁, ?_⟩
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have hx : |q 1 - max 0 (min (q 1) r₀)| < ε := by
        rcases le_total (q 1) 0 with h3 | h3
        · rw [max_eq_left ((min_le_left _ _).trans h3), abs_lt]
          constructor <;> linarith [h₁.1]
        · rw [max_eq_right (le_min h3 hr₀.le)]
          rcases le_total (q 1) r₀ with h4 | h4
          · rw [min_eq_left h4, sub_self, abs_zero]; exact hε
          · rw [min_eq_right h4, abs_lt]
            constructor <;> linarith [h₁.2]
      simp only [fingerChart, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero]
      linarith
    · exact Function.extend_apply' _ _ _ hr
  -- the arc after the push
  set q : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s => !₂[Real.tan (2 * π * (ℓ s).1), (ℓ s).2.re, (ℓ s).2.im]
  set z : ℝ → ℂ := fun s => (fingerChart (G (q s))).2
  have hzim : ∀ s, (z s).im = (ℓ s).2.im := fun s => (hGk (q s)).2
  have hfγ : ∀ s ∈ Icc a b, f (γ s) = σ i (A ((ℓ s).1, z s)) := fun s hs => by
    obtain ⟨hst, -, ht, -, -⟩ := hw s hs
    have hcq : c (q s) = γ s := by
      simp only [c, q]
      rw [fingerChart_tan ht]
      exact hℓσ s hst
    rw [← hcq]
    change extendById c G (c (q s)) = _
    rw [extendById_apply hci]
    refine congrArg (fun p => σ i (A p)) (Prod.ext ?_ rfl)
    change Real.arctan (G (q s) 0) / (2 * π) = (ℓ s).1
    rw [(hGk _).1]
    exact congrArg Prod.fst (fingerChart_tan ht (ℓ s).2)
  have hzslit : ∀ s ∈ Icc a b, -z s ∈ Complex.slitPlane := fun s hs => by
    rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_pos, neg_ne_zero, hzim]
    rcases eq_or_ne s s₀ with rfl | hs0
    · left
      have : q s = !₂[0, r₀, 0] := by simp [q, hℓ₀]
      change G (q s) 1 < 0
      rw [this]
      exact hG₀
    · right
      intro h0
      have := (hw s hs).2.2.2.2 hs0
      rw [h0, mul_zero, zero_mul] at this
      exact lt_irrefl 0 this
  have hℓon : ContinuousOn ℓ (Icc a b) := fun s hs => (hw s hs).2.1.continuousWithinAt
  have hzon : ContinuousOn z (Icc a b) := by
    obtain ⟨g, -, -, hg, -, -, hg1, -⟩ := hG
    have hGc : Continuous G := hg1 ▸ (hg.continuous.comp (continuous_const.prodMk continuous_id))
    have hq : ContinuousOn q (Icc a b) := by
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun l => ?_)
      fin_cases l
      · exact Real.continuousOn_tan.comp (continuousOn_const.mul hℓon.fst) fun s hs => by
          have := abs_lt.1 (hw s hs).2.2.1
          refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' <;> nlinarith [Real.pi_pos]
      · exact Complex.continuous_re.comp_continuousOn hℓon.snd
      · exact Complex.continuous_im.comp_continuousOn hℓon.snd
    exact (continuous_snd.comp
      (isLocalDiffeomorph_fingerChart.contMDiff.continuous.comp hGc)).comp_continuousOn hq
  -- the exchanged lifts
  set d : ℝ := if 0 < y' then 1 else 0 with hd
  have hab : a ≤ b := by linarith
  let Lf : ℝ → ℝ × ℝ × ℝ := fun s => (θ + k * (ℓ s).1 + (ℓ s).2.arg / (2 * π),
    Real.log ‖(ℓ s).2‖, (A (ℓ s)).1)
  let Lf' : ℝ → ℝ × ℝ × ℝ := fun s => (θ + k * (ℓ s).1 + ((-z s).arg + π) / (2 * π) - d,
    Real.log ‖z s‖, (A ((ℓ s).1, z s)).1)
  have hAc₁ : Continuous fun p => (A p).1 :=
    continuous_fst.comp (show Continuous A from Ad.continuous)
  have hz0' : ∀ s ∈ Icc a b, z s ≠ 0 := fun s hs =>
    neg_ne_zero.1 (Complex.slitPlane_ne_zero (hzslit s hs))
  have hℓ0' : ∀ s ∈ Icc a b, (ℓ s).2 ≠ 0 := fun s hs e => by
    have := (hw s hs).2.2.2.1
    simp [e] at this
  have hLc : ContinuousOn Lf (Icc a b) := by
    refine ((continuousOn_const.add (continuousOn_const.mul hℓon.fst)).add
      (ContinuousOn.div_const ?_ _)).prodMk ((ContinuousOn.log hℓon.snd.norm fun s hs =>
        norm_ne_zero_iff.2 (hℓ0' s hs)).prodMk (hAc₁.comp_continuousOn hℓon))
    exact fun s hs => ContinuousAt.comp_continuousWithinAt (f := fun x => (ℓ x).2)
      (Complex.continuousAt_arg (.inl (hw s hs).2.2.2.1)) (hℓon.snd s hs)
  have hLc' : ContinuousOn Lf' (Icc a b) := by
    refine (((continuousOn_const.add (continuousOn_const.mul hℓon.fst)).add
      (ContinuousOn.div_const (ContinuousOn.add ?_ continuousOn_const) _)).sub
        continuousOn_const).prodMk ((ContinuousOn.log hzon.norm fun s hs =>
          norm_ne_zero_iff.2 (hz0' s hs)).prodMk
            (hAc₁.comp_continuousOn (hℓon.fst.prodMk hzon)))
    exact fun s hs => ContinuousAt.comp_continuousWithinAt (f := fun x => -z x)
      (Complex.continuousAt_arg (hzslit s hs)) (hzon s hs).neg
  let L : C(ℝ, ℝ × ℝ × ℝ) := ⟨IccExtend hab fun s => Lf s, hLc.domRestrict.Icc_extend'⟩
  let L' : C(ℝ, ℝ × ℝ × ℝ) := ⟨IccExtend hab fun s => Lf' s, hLc'.domRestrict.Icc_extend'⟩
  have hL : ∀ s ∈ Icc a b, L s = Lf s := fun s hs =>
    IccExtend_of_mem hab (fun s : Icc a b => Lf s) hs
  have hL' : ∀ s ∈ Icc a b, L' s = Lf' s := fun s hs =>
    IccExtend_of_mem hab (fun s : Icc a b => Lf' s) hs
  have hdper : ∀ x, unitPoint (x - d) = unitPoint x := fun x => by
    rw [hd]
    split_ifs
    · rw [← unitPoint_add_one (x - 1), sub_add_cancel]
    · rw [sub_zero]
  -- the ends are not moved
  have hend : ∀ s ∈ Icc a b, ε ≤ |(ℓ s).2.im| → z s = (ℓ s).2 := fun s hs hy => by
    have : G (q s) = q s := by
      by_contra hne'
      exact (hGs _ hne').2.1.not_ge (by simpa [q] using hy)
    simp only [z, this, q, fingerChart_tan (hw s hs).2.2.1]
  have hza := hend a haI ((min_le_right _ _).trans (min_le_left _ _))
  have hzb := hend b hbI ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨f, a, b, L, L', hf, fun s => ?_, by linarith, by linarith,
    hfix, fun s hs => ?_, fun s hs => ?_, ?_, ?_⟩
  · -- the pushed curve misses the cores
    set s' := a + Int.fract (s - a) with hs'
    have hper : γ s = γ s' := h'.congr_apply ⟨rfl, rfl, -⌊s - a⌋, by
      rw [hs', Int.fract]; push_cast; ring⟩
    change f (γ s) ∉ _
    rw [hper]
    rcases le_or_gt s' b with hsb | hsb
    · have hmem : s' ∈ Icc a b := ⟨by linarith [Int.fract_nonneg (s - a)], hsb⟩
      rw [hfγ s' hmem, h.mem_tubeCores_iff]
      exact mul_ne_zero (neg_ne_zero.1 (Complex.slitPlane_ne_zero (hzslit s' hmem)))
        (Circle.coe_ne_zero _)
    · rw [hfix s' ⟨hsb.le, by linarith [Int.fract_lt_one (s - a)]⟩]
      exact hav s'
  · obtain ⟨hst, -, -, -, -⟩ := hw s hs
    rw [hL s hs]
    change _ = γ s
    rw [← hℓσ s hst]
    simp only [Lf]
    rw [Real.exp_log (norm_pos_iff.2 (hℓ0' s hs))]
    refine congrArg (fun w => σ i ((A (ℓ s)).1, w)) ?_
    rw [add_comm (θ + k * (ℓ s).1), unitPoint_add, ← mul_assoc, norm_mul_unitPoint_arg]
  · rw [hL' s hs]
    change _ = f (γ s)
    rw [hfγ s hs]
    simp only [Lf', hdper]
    rw [Real.exp_log (norm_pos_iff.2 (hz0' s hs))]
    refine congrArg (fun w => σ i ((A ((ℓ s).1, z s)).1, w)) ?_
    rw [show ((-z s).arg + π) / (2 * π) = (-z s).arg / (2 * π) + 1 / 2 by field_simp,
      add_comm (θ + k * (ℓ s).1), unitPoint_add, unitPoint_add, unitPoint_half, ← norm_neg (z s),
      ← mul_assoc, ← mul_assoc, norm_mul_unitPoint_arg, neg_mul_neg, mul_one]
  · rw [hL a haI, hL' a haI]
    simp only [Lf, Lf', hza, hd]
    refine Prod.ext ?_ rfl
    have hs := (hw a haI).2.2.2.2 (by linarith)
    rw [show a - s₀ = -δ by linarith] at hs
    split_ifs with hy
    · have : (ℓ a).2.im < 0 := by
        by_contra hge
        push Not at hge
        linarith [mul_nonneg (mul_nonneg hy.le hge) hδ.le]
      rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg this]
      field_simp; ring
    · push Not at hy
      have : 0 < (ℓ a).2.im := by
        by_contra hle
        push Not at hle
        linarith [mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hy hle) hδ.le]
      rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos this]
      field_simp; ring
  · rw [hL b hbI, hL' b hbI]
    simp only [Lf, Lf', hzb, hd, Prod.mk_add_mk, add_zero]
    refine Prod.ext ?_ rfl
    have he' : e = if 0 < y' then -1 else 1 := by
      rcases he with rfl | rfl <;> simp [hk]
    simp only [he']
    have hs := (hw b hbI).2.2.2.2 (by linarith)
    rw [show b - s₀ = δ by linarith] at hs
    split_ifs with hy
    · have : 0 < (ℓ b).2.im := by
        by_contra hle
        push Not at hle
        linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hy.le hle) hδ.le]
      rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos this]
      field_simp; ring
    · push Not at hy
      have : (ℓ b).2.im < 0 := by
        by_contra hge
        push Not at hge
        linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hy hge) hδ.le]
      rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg this]
      field_simp; ring

/-- A finger across a core, the arcs in the coordinates of the tube with the circle factors
exchanged. -/
theorem IsTubeSystem.exists_finger [T2Space M] (h : IsTubeSystem σ) (h' : IsTubeSystem τ)
    (i : Fin n) (j : Fin m) (hav : ∀ s, τ j (s, 0) ∉ tubeCores σ)
    (hmeet : ∃ s, τ j (s, 0) ∈ range (σ i)) :
    ∃ (f : M → M) (a b e : ℝ) (L L' : C(ℝ, ℝ × ℂ)),
      IsIsotopicToIdIn (𝓡 3) (range (σ i)) f ∧ (∀ s, f (τ j (s, 0)) ∉ tubeCores σ) ∧
      a < b ∧ b < a + 1 ∧ (∀ s ∈ Icc b (a + 1), f (τ j (s, 0)) = τ j (s, 0)) ∧
      (∀ s ∈ Icc a b, ∃ r t : ℝ, 0 < r ∧ (L s).2 = r * unitPoint t ∧
        σ i (t, r * unitPoint (L s).1) = τ j (s, 0)) ∧
      (∀ s ∈ Icc a b, ∃ r t : ℝ, 0 < r ∧ (L' s).2 = r * unitPoint t ∧
        σ i (t, r * unitPoint (L' s).1) = f (τ j (s, 0))) ∧
      (e = 1 ∨ e = -1) ∧ L' a = L a ∧ L' b = L b + (e, 0) := by
  obtain ⟨f, a, b, L, L', hf, hc, hab, hba, hfix, hL, hL', ha, hb⟩ :=
    h.exists_signed_finger h' i j hav hmeet (e := 1) (.inl rfl)
  let P : C(ℝ × ℝ × ℝ, ℝ × ℂ) := ⟨fun v => (v.1, Real.exp v.2.1 * unitPoint v.2.2),
    continuous_fst.prodMk ((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp continuous_snd.fst)).mul
        (contDiff_unitPoint.continuous.comp continuous_snd.snd))⟩
  refine ⟨f, a, b, 1, P.comp L, P.comp L', hf, hc, hab, hba, hfix,
    fun s hs => ⟨_, _, Real.exp_pos _, rfl, hL s hs⟩,
    fun s hs => ⟨_, _, Real.exp_pos _, rfl, hL' s hs⟩, .inl rfl, ?_, ?_⟩
  · simp only [ContinuousMap.comp_apply, ha]
  · simp [P, hb]

end Canon
