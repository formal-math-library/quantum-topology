import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Loops
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumberDiagram
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.PushOff

/-!
# The closure of a clasp is linked

The loops through the two strands of a clasp have linking number plus or minus one; the loops
through straight strands have linking number zero.
-/

noncomputable section

open scoped ContDiff Real
open Real (smoothTransition)
open Set Filter Topology

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- A quarter turn about the first axis. -/
def quarterTurn : V →L[ℝ] V :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 2, -EuclideanSpace.proj 1])

lemma quarterTurn_apply (v : V) : quarterTurn v = !₂[v 0, v 2, -v 1] := by
  ext j
  fin_cases j <;> simp [quarterTurn]

/-- A quarter turn keeps the Gauss integral. -/
lemma gaussLinkingIntegral_quarterTurn {γ δ : ℝ → V} (hγ : Differentiable ℝ γ)
    (hδ : Differentiable ℝ δ) :
    gaussLinkingIntegral (fun t => quarterTurn (γ t)) (fun t => quarterTurn (δ t)) =
      gaussLinkingIntegral γ δ := by
  have hd : ∀ {η : ℝ → V}, Differentiable ℝ η → ∀ t,
      deriv (fun u => quarterTurn (η u)) t = quarterTurn (deriv η t) := fun hη t =>
    (quarterTurn.hasFDerivAt.comp_hasDerivAt t (hη t).hasDerivAt).deriv
  have hn : ∀ p q : V, ‖quarterTurn p - quarterTurn q‖ = ‖p - q‖ := fun p q => by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, quarterTurn_apply]
    congr 1
    ring
  simp only [gaussLinkingIntegral, hd hγ, hd hδ, hn]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => intervalIntegral.integral_congr fun s _ => ?_
  simp only [Matrix.det_fin_three, quarterTurn_apply]
  simp
  ring

namespace BraidWord.PureLoop

open BraidGroup StrandLoop

/-- Two strands with one full twist. -/
def clasp : BraidWord 2 := [(⟨0, by omega⟩, true), (⟨0, by omega⟩, true)]

lemma toPerm_clasp : toPerm (ofWord clasp) = 1 := by simp [clasp, ofWord, Equiv.swap_mul_self]

lemma strandX_clasp (u : ℝ) :
    strandX clasp 0 u = 1 + smoothTransition u - smoothTransition (u - 1) ∧
      strandX clasp 1 u = 2 - smoothTransition u + smoothTransition (u - 1) := by
  constructor <;> simp [clasp, strandX, BraidGroup.left, BraidGroup.right] <;> ring

lemma strandY_clasp (u : ℝ) :
    strandY clasp 0 u = (layerBump u - layerBump (u - 1)) / 2 ∧
      strandY clasp 1 u = (layerBump (u - 1) - layerBump u) / 2 := by
  constructor <;> simp [clasp, strandY, BraidGroup.left, BraidGroup.right] <;> ring

lemma layerBump_half : layerBump (1 / 2) = 1 := by
  norm_num [layerBump, smoothTransition.one_of_one_le]

/-- The strands of the clasp stand side by side at two heights only. -/
lemma crossing_depth {u : ℝ} (h0 : 0 ≤ u) (h2 : u ≤ 2)
    (h : strandX clasp 0 u = strandX clasp 1 u) : u = 1 / 2 ∨ u = 3 / 2 := by
  rw [(strandX_clasp u).1, (strandX_clasp u).2] at h
  have key : ∀ v ∈ Icc (0 : ℝ) 1, smoothTransition v = 1 / 2 → v = 1 / 2 := fun v hv e => by
    exact smoothTransition_strictMonoOn.injOn hv (by norm_num) (e.trans smoothTransition_half.symm)
  rcases le_total u 1 with hu | hu
  · rw [smoothTransition.zero_of_nonpos (sub_nonpos.2 hu)] at h
    exact Or.inl (key u ⟨h0, hu⟩ (by linarith))
  · rw [smoothTransition.one_of_one_le hu] at h
    exact Or.inr (by linarith [key (u - 1) ⟨by linarith, by linarith⟩ (by linarith)])

/-- The loop with its return path moved sideways by `a`. -/
def shifted (w : BraidWord 2) (p : Fin 2) (a t : ℝ) : V :=
  loop w p t + (a * (1 - front t)) • EuclideanSpace.single 0 1

lemma shifted_apply (w : BraidWord 2) (p : Fin 2) (a t : ℝ) :
    shifted w p a t = !₂[(p : ℝ) + 1 + front t * (strandX w p (w.length * (1 - height t)) -
        ((p : ℝ) + 1)) + a * (1 - front t),
      front t * strandY w p (w.length * (1 - height t)) + 10 * (1 - front t), height t] := by
  ext j
  fin_cases j <;> simp [shifted, loop]

lemma contDiff_shifted (w : BraidWord 2) (p : Fin 2) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => shifted w p x.1 x.2 :=
  ((contDiff_loop w p).comp contDiff_snd).add
    ((contDiff_fst.mul (contDiff_const.sub (contDiff_front.comp contDiff_snd))).smul contDiff_const)

lemma contDiff_shifted_at (w : BraidWord 2) (p : Fin 2) (a : ℝ) :
    ContDiff ℝ ∞ (shifted w p a) :=
  (contDiff_shifted w p).comp (f := fun t : ℝ => (a, t)) (contDiff_const.prodMk contDiff_id)

lemma shifted_periodic (w : BraidWord 2) (p : Fin 2) (a : ℝ) :
    Function.Periodic (shifted w p a) 1 := fun t => by
  simp [shifted, loop_periodic w p t, front, mul_add, Real.cos_add_two_pi]

lemma front_bounds (t : ℝ) : front t ≤ 1 ∧ 0 ≤ front t := by
  rcases lt_trichotomy (Real.cos (2 * π * t)) 0 with hc | hc | hc
  · have := step_pos (neg_pos.2 hc) (by linarith [Real.neg_one_le_cos (2 * π * t)])
    rw [step_neg] at this
    have h1 : -1 ≤ step (Real.cos (2 * π * t)) := by
      by_cases h : Real.cos (2 * π * t) ≤ -(1 / 2)
      · have := step_of_le (show 1 / 2 ≤ -Real.cos (2 * π * t) by linarith)
        rw [step_neg] at this
        linarith
      · have h4 := smoothTransition.le_one (-4 * Real.cos (2 * π * t) - 1)
        have h5 := smoothTransition.nonneg (-4 * Real.cos (2 * π * t) - 1)
        rw [step, smoothTransition.zero_of_nonpos (by linarith :
          4 * Real.cos (2 * π * t) - 1 ≤ 0)]
        nlinarith
    exact ⟨by rw [front]; linarith, by rw [front]; linarith⟩
  · simp [front, hc, show step 0 = 0 by simp [step, smoothTransition.zero_of_nonpos]]
    norm_num
  · have := step_pos hc (Real.cos_le_one _)
    have h1 : step (Real.cos (2 * π * t)) ≤ 1 := by
      have h4 := smoothTransition.le_one (4 * Real.cos (2 * π * t) - 1)
      have h5 := smoothTransition.nonneg (4 * Real.cos (2 * π * t) - 1)
      rw [step, smoothTransition.zero_of_nonpos (by linarith :
        -4 * Real.cos (2 * π * t) - 1 ≤ 0)]
      nlinarith [Real.cos_le_one (2 * π * t)]
    exact ⟨by rw [front]; linarith, by rw [front]; linarith⟩

/-- When the shifted loops have the same first and third coordinates they are on the strands. -/
lemma shadow_meet (w : BraidWord 2) (hw : toPerm (ofWord w) = 1) {a b s t : ℝ} (ha : a ≤ 0)
    (hb : 0 ≤ b) (h0 : shifted w 0 a s 0 = shifted w 1 b t 0)
    (h2 : shifted w 0 a s 2 = shifted w 1 b t 2) :
    height t ∈ Icc (0 : ℝ) 1 ∧
      ((0 ≤ Real.cos (2 * π * s) ∧ 0 ≤ Real.cos (2 * π * t) ∧
        strandX w 0 (w.length * (1 - height t)) = strandX w 1 (w.length * (1 - height t))) ∨
      (0 ≤ Real.cos (2 * π * s) ∧ Real.cos (2 * π * t) < 0 ∧ b = 0) ∨
      (Real.cos (2 * π * s) < 0 ∧ 0 ≤ Real.cos (2 * π * t) ∧ a = 0)) := by
  simp [shifted_apply] at h0 h2
  obtain ⟨hs1, hs0⟩ := front_bounds s
  obtain ⟨ht1, ht0⟩ := front_bounds t
  rw [h2] at h0
  have hz : height t ∈ Icc (0 : ℝ) 1 := by
    by_contra hz
    have hz' : height t ∉ Ioo (0 : ℝ) 1 := fun h => hz (Ioo_subset_Icc_self h)
    simp [(strand_outside w hw 0 hz').1, (strand_outside w hw 1 hz').1] at h0
    nlinarith [mul_nonneg (neg_nonneg.2 ha) (sub_nonneg.2 hs1), mul_nonneg hb (sub_nonneg.2 ht1)]
  refine ⟨hz, ?_⟩
  have hzs : height s ∈ Icc (0 : ℝ) 1 := h2 ▸ hz
  have hX0 := (strand_mem_box w 0 (w.length * (1 - height t))).1
  have hX1 := (strand_mem_box w 1 (w.length * (1 - height t))).1
  norm_num at hX0 hX1
  rcases lt_or_ge (Real.cos (2 * π * s)) 0 with hs | hs <;>
    rcases lt_or_ge (Real.cos (2 * π * t)) 0 with ht | ht
  · simp [front_of_neg hzs hs, front_of_neg hz ht] at h0
    linarith
  · simp [front_of_neg hzs hs, front_of_pos hz ht] at h0
    exact Or.inr (Or.inr ⟨hs, ht, by linarith⟩)
  · simp [front_of_pos hzs hs, front_of_neg hz ht] at h0
    exact Or.inr (Or.inl ⟨hs, ht, by linarith⟩)
  · simp [front_of_pos hzs hs, front_of_pos hz ht] at h0
    exact Or.inl ⟨hs, ht, h0⟩

lemma areDisjointLoops_shifted (w : BraidWord 2) (hw : toPerm (ofWord w) = 1) {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) : AreDisjointLoops (shifted w 0 a) (shifted w 1 b) := by
  have hs : ∀ p c, ContDiff ℝ 1 (shifted w p c) := fun p c =>
    ((contDiff_shifted w p).comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ ∞ fun t : ℝ => (c, t))).of_le (by simp)
  refine ⟨hs 0 a, hs 1 b, shifted_periodic w 0 a, shifted_periodic w 1 b, fun s t he => ?_⟩
  have e1 := congrArg (fun x : V => x 1) he
  obtain ⟨hz, hcase⟩ := shadow_meet w hw ha hb (congrArg (fun x : V => x 0) he)
    (congrArg (fun x : V => x 2) he)
  have h2 : height s = height t := by simpa [shifted_apply] using congrArg (fun x : V => x 2) he
  have hzs : height s ∈ Icc (0 : ℝ) 1 := h2 ▸ hz
  have hY0 := abs_le.1 (strand_mem_box w 0 (w.length * (1 - height t))).2
  have hY1 := abs_le.1 (strand_mem_box w 1 (w.length * (1 - height t))).2
  simp [shifted_apply, h2] at e1
  rcases hcase with ⟨hs', ht', hx⟩ | ⟨hs', ht', -⟩ | ⟨hs', ht', -⟩
  · simp [front_of_pos hzs hs', front_of_pos hz ht'] at e1
    exact absurd (strandXY_injective w hx e1) (by decide)
  · simp [front_of_pos hzs hs', front_of_neg hz ht'] at e1
    linarith [hY0.2]
  · simp [front_of_neg hzs hs', front_of_pos hz ht'] at e1
    linarith [hY1.2]

/-- The time at which the loops are in front and at the height of the second crossing. -/
def crossingTime : ℝ := -Real.arcsin (1 / 8) / (2 * π)

lemma crossingTime_spec : height crossingTime = 1 / 4 ∧ 0 < Real.cos (2 * π * crossingTime) := by
  have e : 2 * π * crossingTime = -Real.arcsin (1 / 8) := by rw [crossingTime]; field_simp
  refine ⟨by rw [height, e, Real.sin_neg, Real.sin_arcsin (by norm_num) (by norm_num)]; ring, ?_⟩
  rw [e, Real.cos_neg, Real.cos_arcsin]
  norm_num

lemma eq_crossingTime_add {t : ℝ} (h : height t = 1 / 4) (hc : 0 ≤ Real.cos (2 * π * t)) :
    ∃ k : ℤ, t = crossingTime + k := by
  obtain ⟨e, e'⟩ := crossingTime_spec
  have hsin : Real.sin (2 * π * crossingTime) = Real.sin (2 * π * t) := by
    simp only [height] at h e
    linarith
  have hcos : Real.cos (2 * π * crossingTime) = Real.cos (2 * π * t) := by
    refine (sq_eq_sq₀ e'.le hc).1 ?_
    rw [Real.cos_sq', Real.cos_sq', hsin]
  obtain ⟨k, hk⟩ := exists_int_of_cos_sin hcos hsin
  exact ⟨k, by linarith⟩

lemma deriv_turned_coord {p : Fin 2} {a d : ℝ}
    (hX : HasDerivAt (strandX clasp p) d (3 / 2)) :
    deriv (fun t => quarterTurn (shifted clasp p a t)) crossingTime 0 =
        d * (-2 * (4 * π * Real.cos (2 * π * crossingTime))) ∧
      deriv (fun t => quarterTurn (shifted clasp p a t)) crossingTime 1 =
        4 * π * Real.cos (2 * π * crossingTime) := by
  obtain ⟨e, e'⟩ := crossingTime_spec
  have hsm : ContDiff ℝ ∞ fun t => quarterTurn (shifted clasp p a t) :=
    quarterTurn.contDiff.comp (contDiff_shifted_at clasp p a)
  have hev : ∀ᶠ t in 𝓝 crossingTime, front t = 1 := by
    have h1 : ∀ᶠ t in 𝓝 crossingTime, height t ∈ Ioo (0 : ℝ) 1 :=
      contDiff_height.continuous.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds
        (by rw [e]; norm_num))
    have h2 : ∀ᶠ t in 𝓝 crossingTime, 0 < Real.cos (2 * π * t) :=
      (Continuous.continuousAt (by fun_prop)).eventually_mem (isOpen_Ioi.mem_nhds e')
    filter_upwards [h1, h2] with t ht hc
    exact front_of_pos (Ioo_subset_Icc_self ht) hc.le
  have hh : HasDerivAt height (4 * π * Real.cos (2 * π * crossingTime)) crossingTime :=
    (((hasDerivAt_two_pi_mul crossingTime).sin.const_mul 2).const_add (1 / 2 : ℝ)).congr_deriv
      (by ring)
  have hlen : (clasp.length : ℝ) = 2 := by simp [clasp]
  have hu : HasDerivAt (fun t => (clasp.length : ℝ) * (1 - height t))
      (-2 * (4 * π * Real.cos (2 * π * crossingTime))) crossingTime :=
    ((hh.const_sub 1).const_mul _).congr_deriv (by rw [hlen]; ring)
  have h0 : HasDerivAt (fun t => quarterTurn (shifted clasp p a t) 0)
      (d * (-2 * (4 * π * Real.cos (2 * π * crossingTime)))) crossingTime := by
    have hc : HasDerivAt (fun t => strandX clasp p ((clasp.length : ℝ) * (1 - height t)))
        (d * (-2 * (4 * π * Real.cos (2 * π * crossingTime)))) crossingTime :=
      HasDerivAt.comp (h₂ := strandX clasp p) crossingTime
        (show HasDerivAt (strandX clasp p) d ((clasp.length : ℝ) * (1 - height crossingTime)) by
          rw [hlen, e]; norm_num; exact hX) hu
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    simp [quarterTurn_apply, shifted_apply, ht]
  have h1 : HasDerivAt (fun t => quarterTurn (shifted clasp p a t) 1)
      (4 * π * Real.cos (2 * π * crossingTime)) crossingTime :=
    hh.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp [quarterTurn_apply, shifted_apply])
  have proj : ∀ j : Fin 3, HasDerivAt (fun t => quarterTurn (shifted clasp p a t) j)
      (deriv (fun t => quarterTurn (shifted clasp p a t)) crossingTime j) crossingTime := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt crossingTime
      (hsm.differentiable (by simp) crossingTime).hasDerivAt
  exact ⟨(proj 0).unique h0, (proj 1).unique h1⟩

/-- The loops through straight strands are not linked. -/
lemma gaussLinkingIntegral_nil :
    gaussLinkingIntegral (loop ([] : BraidWord 2) 0) (loop ([] : BraidWord 2) 1) = 0 := by
  have h := areDisjointLoops_shifted ([] : BraidWord 2) (by simp [ofWord]) le_rfl le_rfl
  have hl : ∀ p, shifted ([] : BraidWord 2) p 0 = loop [] p := fun p => by
    funext t; simp [shifted]
  rw [hl, hl] at h
  rw [← linkingNumber_cast h, linkingNumber_eq_sum_underSign h (ι := Empty) (fun c => c.elim)
    (fun c => c.elim) (fun c => c.elim) (fun c => c.elim) (fun c => c.elim) (fun c => c.elim)
    (fun c => c.elim) (fun s t hx _ _ => absurd hx (by simp [loop, strandX]))
    (fun c => c.elim)]
  simp

/-- The Gauss integral is the same at both ends of a smooth family of disjoint loops. -/
lemma eq_of_smooth_family {r : ℝ} (hr : 0 ≤ r) (Γ Δ : ℝ → ℝ → V)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hΔ : ContDiff ℝ ∞ (Function.uncurry Δ))
    (h : ∀ s ∈ Icc 0 r, AreDisjointLoops (Γ s) (Δ s)) :
    gaussLinkingIntegral (Γ 0) (Δ 0) = gaussLinkingIntegral (Γ r) (Δ r) := by
  have : PreconnectedSpace (Icc (0 : ℝ) r) := Subtype.preconnectedSpace isPreconnected_Icc
  have hi : Continuous fun x : Icc (0 : ℝ) r × ℝ => ((x.1 : ℝ), x.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact gaussLinkingIntegral_eq_of_homotopy (X := Icc (0 : ℝ) r) (Γ := fun s => Γ s)
    (Δ := fun s => Δ s) (hΓ.continuous.comp hi) ((contDiff_deriv_snd hΓ).continuous.comp hi)
    (hΔ.continuous.comp hi) ((contDiff_deriv_snd hΔ).continuous.comp hi) (fun s => h s s.2)
    ⟨0, left_mem_Icc.2 hr⟩ ⟨r, right_mem_Icc.2 hr⟩

/-- Moving the return paths aside keeps the Gauss integral. -/
lemma gaussLinkingIntegral_loop_eq_shifted (w : BraidWord 2) (hw : toPerm (ofWord w) = 1) {r : ℝ}
    (hr : 0 ≤ r) : gaussLinkingIntegral (loop w 0) (loop w 1) =
      gaussLinkingIntegral (shifted w 0 (-r)) (shifted w 1 r) := by
  have hΓ : ContDiff ℝ ∞ (Function.uncurry fun a t => shifted w 0 (-a) t) :=
    (contDiff_shifted w 0).comp (f := fun x : ℝ × ℝ => (-x.1, x.2))
      (contDiff_fst.neg.prodMk contDiff_snd)
  have hh := eq_of_smooth_family hr (fun a => shifted w 0 (-a)) (shifted w 1) hΓ
    (contDiff_shifted w 1) fun s hs => areDisjointLoops_shifted w hw (neg_nonpos.2 hs.1) hs.1
  have hl : ∀ p, shifted w p 0 = loop w p := fun p => by funext t; simp [shifted]
  simpa [hl] using hh

lemma quarterTurn_injective : Function.Injective quarterTurn := fun x y hxy => by
  simp [quarterTurn_apply] at hxy
  ext j
  fin_cases j <;> simp [hxy]

lemma clasp_values : front crossingTime = 1 ∧
    (shifted clasp 0 (-4) crossingTime) 1 = -1 / 2 ∧ (shifted clasp 1 4 crossingTime) 1 = 1 / 2 ∧
    (shifted clasp 0 (-4) crossingTime) 0 = 3 / 2 ∧ (shifted clasp 1 4 crossingTime) 0 = 3 / 2 ∧
    (shifted clasp 0 (-4) crossingTime) 2 = 1 / 4 ∧ (shifted clasp 1 4 crossingTime) 2 = 1 / 4 := by
  obtain ⟨e, e'⟩ := crossingTime_spec
  have hlen : (clasp.length : ℝ) = 2 := by simp [clasp]
  have hfr : front crossingTime = 1 := front_of_pos (by rw [e]; norm_num) e'.le
  have hS := smoothTransition_half
  have hS32 : smoothTransition (3 / 2) = 1 := smoothTransition.one_of_one_le (by norm_num)
  have hB32 : layerBump (3 / 2) = 0 := layerBump_outside (Or.inr (by norm_num))
  refine ⟨hfr, ?_⟩
  simp only [shifted_apply, hfr, e, hlen, strandX_clasp, strandY_clasp]
  norm_num [hS, hS32, hB32, layerBump_half]
  exact ⟨rfl, rfl⟩

/-- The shadows of the shifted loops meet at the heights of the two crossings only. -/
lemma clasp_meet {s t : ℝ} (h0 : shifted clasp 0 (-4) s 0 = shifted clasp 1 4 t 0)
    (h2 : shifted clasp 0 (-4) s 2 = shifted clasp 1 4 t 2) :
    height t = height s ∧ 0 ≤ Real.cos (2 * π * s) ∧ 0 ≤ Real.cos (2 * π * t) ∧
      (height t = 3 / 4 ∨ height t = 1 / 4) := by
  have hlen : (clasp.length : ℝ) = 2 := by simp [clasp]
  obtain ⟨hz, hcase⟩ := shadow_meet clasp toPerm_clasp (by norm_num) (by norm_num) h0 h2
  rcases hcase with ⟨hs', ht', hx⟩ | ⟨-, -, h4⟩ | ⟨-, -, h4⟩
  · refine ⟨by simpa [shifted_apply] using h2.symm, hs', ht', ?_⟩
    rw [hlen] at hx
    rcases crossing_depth (by linarith [hz.2]) (by linarith [hz.1]) hx with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · norm_num at h4
  · norm_num at h4

lemma hasDerivAt_strandX_clasp : HasDerivAt (strandX clasp 0) (-2) (3 / 2) ∧
    HasDerivAt (strandX clasp 1) 2 (3 / 2) := by
  have h1 : HasDerivAt smoothTransition 0 (3 / 2) := by
    have := ((smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
      (3 / 2)).hasDerivAt
    rwa [deriv_smoothTransition_eq_zero (Or.inr (by norm_num))] at this
  have h2 : HasDerivAt (fun v => smoothTransition (v - 1)) 2 (3 / 2) := by
    simpa [Function.comp_def] using smoothTransition_hasDerivAt_half.comp_of_eq (3 / 2)
      ((hasDerivAt_id' (3 / 2 : ℝ)).sub_const 1) (by norm_num)
  exact ⟨(((h1.const_add 1).sub h2).congr_of_eventuallyEq
      (Eventually.of_forall fun v => (strandX_clasp v).1)).congr_deriv (by norm_num),
    (((h1.const_sub 2).add h2).congr_of_eventuallyEq
      (Eventually.of_forall fun v => (strandX_clasp v).2)).congr_deriv (by norm_num)⟩

/-- The loops through a clasp are linked. -/
theorem gaussLinkingIntegral_clasp_ne_zero :
    gaussLinkingIntegral (loop clasp 0) (loop clasp 1) ≠ 0 := by
  rw [gaussLinkingIntegral_loop_eq_shifted clasp toPerm_clasp (r := 4) (by norm_num)]
  set γ := shifted clasp 0 (-4) with hγ
  set δ := shifted clasp 1 4 with hδ
  have hd : AreDisjointLoops γ δ :=
    areDisjointLoops_shifted clasp toPerm_clasp (by norm_num) (by norm_num)
  have cγ : ContDiff ℝ ∞ γ := contDiff_shifted_at clasp 0 (-4)
  have cδ : ContDiff ℝ ∞ δ := contDiff_shifted_at clasp 1 4
  have hd' : AreDisjointLoops (fun t => quarterTurn (γ t)) (fun t => quarterTurn (δ t)) :=
    ⟨(quarterTurn.contDiff.comp cγ).of_le (by simp), (quarterTurn.contDiff.comp cδ).of_le (by simp),
      hd.periodic_left.comp _, hd.periodic_right.comp _,
      fun s t e => hd.apply_ne s t (quarterTurn_injective e)⟩
  rw [← gaussLinkingIntegral_quarterTurn (cγ.differentiable (by simp))
    (cδ.differentiable (by simp)), ← linkingNumber_cast hd']
  obtain ⟨e, e'⟩ := crossingTime_spec
  obtain ⟨hfr, hy0, hy1, hx0, hx1, hz0, hz1⟩ := clasp_values
  rw [← hγ] at hy0 hx0 hz0
  rw [← hδ] at hy1 hx1 hz1
  set u := Int.fract crossingTime
  have hu : δ u = δ crossingTime := by
    have := hd.periodic_right.sub_int_mul_eq (n := ⌊crossingTime⌋) (x := crossingTime)
    rwa [mul_one] at this
  obtain ⟨a0, a1⟩ := deriv_turned_coord (a := -4) hasDerivAt_strandX_clasp.1
  obtain ⟨b0, b1⟩ := deriv_turned_coord (a := 4) hasDerivAt_strandX_clasp.2
  rw [← hγ] at a0 a1
  rw [← hδ] at b0 b1
  have hderu : deriv (fun t => quarterTurn (δ t)) u =
      deriv (fun t => quarterTurn (δ t)) crossingTime := by
    have := (GaussIntegral.periodic_deriv hd'.periodic_right).sub_int_mul_eq (n := ⌊crossingTime⌋)
      (x := crossingTime)
    rwa [mul_one] at this
  rw [linkingNumber_eq_sum_underSign hd' (ι := Unit) (fun _ => crossingTime) (fun _ => u)
    (fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun _ _ _ => rfl)
    (fun _ => by simp [quarterTurn_apply, hu, hx0, hx1, hz0, hz1])
    (fun _ => by simp [quarterTurn_apply, hu, hy0, hy1]; norm_num)
    (fun _ s h0 h1 => by
      simp [quarterTurn_apply] at h0 h1
      obtain ⟨hh', hs, -, -⟩ := clasp_meet h0 h1
      refine eq_crossingTime_add ?_ hs
      rw [hu, hz1] at h1
      simpa [hγ, shifted_apply] using h1)
    (fun s t h0 h1 hlt => by
      simp [quarterTurn_apply] at h0 h1 hlt
      obtain ⟨hh', hs, ht, hz | hz⟩ := clasp_meet h0 h1
      · exfalso
        have fs : front s = 1 := front_of_pos (by rw [← hh', hz]; norm_num) hs
        have ft : front t = 1 := front_of_pos (by rw [hz]; norm_num) ht
        have hlen : (clasp.length : ℝ) = 2 := by simp [clasp]
        simp only [hγ, hδ, shifted_apply, ← hh', hz, fs, ft, hlen, strandY_clasp] at hlt
        norm_num [layerBump_half,
          layerBump_outside (u := -(1 / 2)) (Or.inl (by norm_num))] at hlt
      · obtain ⟨k, hk⟩ := eq_crossingTime_add hz ht
        refine ⟨(), ⌊crossingTime⌋ + k, ?_⟩
        simp only [u, Int.fract]
        push_cast
        linarith)
    (fun _ => by
      simp only [Link.planeCross, hderu, a0, a1, b0, b1]
      norm_num
      intro hz
      nlinarith [mul_pos (mul_pos Real.pi_pos e') (mul_pos Real.pi_pos e')])]
  simp
  split_ifs <;> norm_num

end BraidWord.PureLoop

end Canon
