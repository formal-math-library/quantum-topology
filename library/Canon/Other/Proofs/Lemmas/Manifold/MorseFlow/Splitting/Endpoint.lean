import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.SaddleArc
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Chart
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.HeightMap
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleSides
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Reverse
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SourceBasin
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.LowCritical
import Canon.Other.Proofs.Lemmas.Manifold.Morse.IndexTransform

/-!
# A flow with one source and one sink as the gradient-like flow of a function cut by its surface

The heights in the collar and in the two basins, made constant near all zeros, rise along a given
flow off the zeros. With small quadratic forms at the zeros they give a Morse function for which
the field is gradient-like. The height in the collar alone is a cut at the middle surface.

## Main results

* `HeegaardFlow.exists_annulusHeight`: a height rising on an annulus of the basin of the source;
* `HeegaardFlow.MiddleSurface.exists_bandHeight`: a height rising on a band of the collar;
* `HeegaardFlow.MiddleSurface.exists_isGradientLike_cut`: the function and the cut;
* `HeegaardFlow.MiddleSurface.exists_isSplittingSet`: the low side is a splitting set.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

/-- The line stopped at `a + 2`, unchanged up to `a`. -/
def stopAt (a v : ℝ) : ℝ := v + smoothTransition (v - a) * (a + 2 - v)

/-- The stopped line is smooth. -/
theorem contDiff_stopAt (a : ℝ) : ContDiff ℝ ∞ (stopAt a) :=
  contDiff_id.add ((smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_const.sub contDiff_id))

/-- Up to `a` nothing changes. -/
theorem stopAt_of_le {a v : ℝ} (h : v ≤ a) : stopAt a v = v := by
  simp [stopAt, smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]

/-- From `a + 1` on the value is constant. -/
theorem stopAt_of_ge {a v : ℝ} (h : a + 1 ≤ v) : stopAt a v = a + 2 := by
  simp [stopAt, smoothTransition.one_of_one_le (show 1 ≤ v - a by linarith)]

/-- Positive numbers stay positive. -/
theorem stopAt_pos {a v : ℝ} (ha : 0 < a) (hv : 0 < v) : 0 < stopAt a v := by
  have h0 := smoothTransition.nonneg (v - a)
  have h1 := smoothTransition.le_one (v - a)
  have : stopAt a v = v * (1 - smoothTransition (v - a)) + smoothTransition (v - a) * (a + 2) := by
    rw [stopAt]; ring
  rw [this]
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simpa using hv
  · nlinarith

/-- The stopped line never falls and rises at unit rate below `a`. -/
theorem exists_hasDerivAt_stopAt (a v : ℝ) :
    ∃ d, HasDerivAt (stopAt a) d v ∧ 0 ≤ d ∧ (v < a → d = 1) := by
  set d := deriv smoothTransition (v - a) with hd
  have hS : HasDerivAt smoothTransition d (v - a) :=
    ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _ :
      DifferentiableAt ℝ smoothTransition (v - a)).hasDerivAt
  refine ⟨1 + (d * (a + 2 - v) + smoothTransition (v - a) * (-1)), ?_, ?_, fun hv => ?_⟩
  · exact (hasDerivAt_id v).fun_add
      ((hS.comp_sub_const v a).fun_mul ((hasDerivAt_id v).const_sub (a + 2)))
  · have h1 := smoothTransition.le_one (v - a)
    have : 0 ≤ d * (a + 2 - v) := by
      rcases le_or_gt v (a + 2) with h | h
      · exact mul_nonneg smoothTransition.monotone.deriv_nonneg (by linarith)
      · have : d = 0 := by
          rw [hd, Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
            (eventuallyEq_of_mem (Ioi_mem_nhds (show 1 < v - a by linarith))
              fun w hw => smoothTransition.one_of_one_le (le_of_lt hw)), deriv_const]
        simp [this]
    linarith
  · have h0 : d = 0 := by
      rw [hd, Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
        (eventuallyEq_of_mem (Iio_mem_nhds (show v - a < 0 by linarith))
          fun w hw => smoothTransition.zero_of_nonpos (le_of_lt hw)), deriv_const]
    simp [h0, smoothTransition.zero_of_nonpos (show v - a ≤ 0 by linarith)]

/-- In a linear chart the normal form rises at twice the squared length of the coordinates. -/
theorem IsLinearChart.differential_morseForm {n i : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {X : M → EuclideanSpace ℝ (Fin n)} {p : M}
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hc : IsLinearChart X p i φ)
    {x : M} (hx : x ∈ φ.source) :
    differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => morseForm i (φ z)) x (X x) =
      2 * ∑ l, φ x l ^ 2 := by
  have hd := hasFDerivAt_morseForm i 0 (φ x)
  simp only [zero_add] at hd
  have hm : MDifferentiableAt (𝓡 n) (𝓡 n) φ x :=
    (contMDiffAt_of_mem_maximalAtlas hc.mem_atlas hx).mdifferentiableAt (by simp)
  change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (morseForm i ∘ φ) x (X x) = _
  rw [mfderiv_comp x hd.differentiableAt.mdifferentiableAt hm, mfderiv_eq_fderiv, hd.fderiv]
  change (∑ l, (2 * morseSign i l * φ x l) •
    (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
      (differential (𝓡 n) (𝓡 n) φ x (X x)) = _
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hc.differential_apply x hx l]
  linear_combination 2 * φ x l ^ 2 * morseSign_mul_self i l

/-- A smooth function that is the normal form near the centre of a linear chart and zero near the
points of a given closed set. -/
theorem IsLinearChart.exists_formBump {n i : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {X : M → EuclideanSpace ℝ (Fin n)} {p : M}
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hc : IsLinearChart X p i φ)
    {s : Set M} (hs : IsClosed s) (hp : p ∉ s) :
    ∃ (w : M → ℝ) (V : Set M), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w ∧ IsOpen V ∧ p ∈ V ∧ V ⊆ φ.source ∧
      (∀ x ∈ V, w x = morseForm i (φ x)) ∧ ∀ z ∈ s, w =ᶠ[𝓝 z] 0 := by
  obtain ⟨χ, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) p).mem_iff.1
    ((φ.open_source.inter hs.isOpen_compl).mem_nhds ⟨hc.mem_source, hp⟩)
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1
    (χ.eventuallyEq_one.and (φ.open_source.eventually_mem hc.mem_source))
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => χ x * morseForm i (φ x) := by
    refine contMDiff_of_tsupport fun x hx => ?_
    have hx' := (hχ.2 (tsupport_mul_subset_left hx)).1
    have hform : ContDiff ℝ ∞ (morseForm i : EuclideanSpace ℝ (Fin n) → ℝ) :=
      ContDiff.sum fun l _ => contDiff_const.mul (((contDiff_piLp 2).1 contDiff_id l).pow 2)
    exact χ.contMDiff.contMDiffAt.mul
      (hform.contMDiff.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas hc.mem_atlas hx'))
  refine ⟨_, V, hw, hVo, hpV, fun x hx => (hV x hx).2, fun x hx => ?_, fun z hz => ?_⟩
  · simp [show χ x = 1 from (hV x hx).1]
  · filter_upwards [(isClosed_tsupport (χ : M → ℝ)).isOpen_compl.mem_nhds
      fun h => (hχ.2 h).2 hz] with x hx
    simp [image_eq_zero_of_notMem_tsupport hx]

/-- A zero has only one index. -/
theorem LinearZeroFlow.eq_of_mem_zeros {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}
    {i j : ℕ} {p : M.carrier} (hi : p ∈ H.zeros i) (hj : p ∈ H.zeros j) : i = j := by
  have key : ∀ {N : ClosedOrientedManifold 3} (G : LinearZeroFlow N) {k l : ℕ} {z : N.carrier},
      z ∈ G.zeros k → z ∈ G.zeros l → k ≤ 1 → k = l := fun G k l z hk hl hk1 => by
    rcases le_or_gt l 1 with hl1 | hl1
    · interval_cases k <;> interval_cases l
      exacts [rfl, absurd hk (notMem_zeros_zero_of_mem_zeros_one hl),
        absurd hl (notMem_zeros_zero_of_mem_zeros_one hk), rfl]
    · exact absurd hl (notMem_zeros_of_le_one hk1 hl1 hk)
  have h3 := H.le_three_of_mem_zeros hi
  have h3' := H.le_three_of_mem_zeros hj
  rcases le_or_gt i 1 with h | h
  · exact key H hi hj h
  · have e := key H.reverse (k := 3 - i) (l := 3 - j) (z := p)
      (by rw [H.reverse_zeros (Nat.sub_le 3 i), Nat.sub_sub_self h3]; exact hi)
      (by rw [H.reverse_zeros (Nat.sub_le 3 j), Nat.sub_sub_self h3']; exact hj) (by omega)
    omega

namespace HeegaardFlow

variable {M : ClosedOrientedManifold 3} (H : HeegaardFlow M)

/-- A smooth height that never falls along the flow, rises on an annulus of the basin of the
source, and is constant near the source and near every point outside the basin. -/
theorem exists_annulusHeight {E : EuclideanSpace ℝ (Fin 3) → M.carrier} (hE : H.IsBasinChart E)
    {a : ℝ} (ha : 0 < a) :
    ∃ u : M.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x, 0 ≤ differential (𝓡 3) 𝓘(ℝ, ℝ) u x (H.field x)) ∧
      (∀ y, 2 / a < ‖y‖ ^ 2 → ‖y‖ ^ 2 < a →
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) u (E y) (H.field (E y))) ∧
      (∀ x, (∀ y, E y = x → y = 0) → ∀ᶠ z in 𝓝 x, u z = u x) ∧
      u (E 0) = 0 ∧ ∀ x ∉ range E, u x = a + 2 := by
  let G : ℝ → ℝ := fun v => stopAt a (v * smoothTransition (a * v - 1))
  let R : ℝ := a + 1 + 2 / a
  have hR : 0 < R := by positivity
  have hG : ContDiff ℝ ∞ G := (contDiff_stopAt a).comp (contDiff_id.mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hG0 : ∀ v, a * v ≤ 1 → G v = 0 := fun v hv => by
    simp [G, smoothTransition.zero_of_nonpos (sub_nonpos.2 hv), stopAt_of_le ha.le]
  have hGR : ∀ v, R ≤ v → G v = a + 2 := fun v hv => by
    have h1 : 2 / a ≤ v := le_trans (by simp only [R]; linarith) hv
    have h2 : 2 ≤ a * v := by rwa [div_le_iff₀' ha] at h1
    simp only [G, smoothTransition.one_of_one_le (show 1 ≤ a * v - 1 by linarith), mul_one]
    exact stopAt_of_ge (le_trans (by simp only [R]; linarith [div_pos two_pos ha]) hv)
  have hG' : ∀ v, 0 ≤ v → ∃ d, HasDerivAt G d v ∧ 0 ≤ d ∧ (2 / a < v → v < a → d = 1) := by
    intro v hv
    obtain ⟨d, hd, hd0, hd1⟩ := exists_hasDerivAt_stopAt a (v * smoothTransition (a * v - 1))
    set e := deriv smoothTransition (a * v - 1)
    have hS : HasDerivAt smoothTransition e (a * v - 1) :=
      ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _ :
        DifferentiableAt ℝ smoothTransition (a * v - 1)).hasDerivAt
    have h1 : HasDerivAt (fun w => smoothTransition (a * w - 1)) (e * a) v :=
      HasDerivAt.comp (h := fun w : ℝ => a * w - 1) v hS ((hasDerivAt_const_mul a).sub_const 1)
    have h2 : HasDerivAt (fun w => w * smoothTransition (a * w - 1))
        (smoothTransition (a * v - 1) + v * (e * a)) v := by
      simpa using (hasDerivAt_id v).fun_mul h1
    refine ⟨d * (smoothTransition (a * v - 1) + v * (e * a)),
      HasDerivAt.comp (h := fun w => w * smoothTransition (a * w - 1)) v hd h2, ?_, ?_⟩
    · exact mul_nonneg hd0 (add_nonneg (smoothTransition.nonneg _)
        (mul_nonneg hv (mul_nonneg smoothTransition.monotone.deriv_nonneg ha.le)))
    · intro h1 h2
      rw [div_lt_iff₀' ha] at h1
      have he : e = 0 := by
        simp only [e]
        rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
          (eventuallyEq_of_mem (Ioi_mem_nhds (show 1 < a * v - 1 by linarith))
            fun w hw => smoothTransition.one_of_one_le (le_of_lt hw)), deriv_const]
      have hS1 := smoothTransition.one_of_one_le (show 1 ≤ a * v - 1 by linarith)
      rw [he, hS1, hd1 (by rwa [hS1, mul_one])]
      simp
  set u : M.carrier → ℝ := extend E (fun y => G (‖y‖ ^ 2)) fun _ => a + 2
  have huE : ∀ y, u (E y) = G (‖y‖ ^ 2) := fun y => hE.injective.extend_apply _ _ y
  have huN : ∀ x ∉ range E, u x = a + 2 := fun x hx => extend_apply' _ _ _ hx
  have hop : IsOpenMap E := hE.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap
  have hfar : ∀ x ∉ range E, ∀ᶠ z in 𝓝 x, u z = a + 2 := fun x hx => by
    filter_upwards [(((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (√R)).image
      hE.isLocalDiffeomorph.contMDiff.continuous).isClosed.isOpen_compl).mem_nhds
      fun ⟨y, _, e⟩ => hx ⟨y, e⟩] with z hz
    by_cases hzr : z ∈ range E
    · obtain ⟨y, rfl⟩ := hzr
      rw [huE, hGR]
      by_contra hlt
      exact hz ⟨y, mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le (not_le.1 hlt).le), rfl⟩
    · exact huN z hzr
  have hus : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := fun x => by
    by_cases hx : x ∈ range E
    · refine ((hG.comp (contDiff_norm_sq ℝ)).contMDiff.contMDiffAt.comp x
        (hE.isLocalDiffeomorphAt_invFun hx).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hop.isOpen_range.mem_nhds hx] with z hz
      obtain ⟨y, rfl⟩ := hz
      simp [huE, leftInverse_invFun hE.injective y]
    · exact contMDiffAt_const.congr_of_eventuallyEq (hfar x hx)
  have hrate : ∀ y, ∃ d, differential (𝓡 3) 𝓘(ℝ, ℝ) u (E y) (H.field (E y)) =
      d * (2 * ‖y‖ ^ 2) ∧ 0 ≤ d ∧ (2 / a < ‖y‖ ^ 2 → ‖y‖ ^ 2 < a → d = 1) := by
    intro y
    obtain ⟨d, hd, hd0, hd1⟩ := hG' (‖y‖ ^ 2) (sq_nonneg _)
    refine ⟨d, H.isFlow.differential_eq_of_hasDerivAt hus ?_, hd0, hd1⟩
    have he : (fun t => u (H.flow t (E y))) = fun t => G (exp (2 * t) * ‖y‖ ^ 2) :=
      funext fun t => by
      rw [← hE.map_exp_smul, huE, norm_smul, mul_pow, Real.norm_eq_abs, abs_exp, sq (exp t),
        ← exp_add, two_mul]
    rw [he]
    have h2 : HasDerivAt (fun t => exp (2 * t) * ‖y‖ ^ 2) (2 * ‖y‖ ^ 2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).exp.mul_const (‖y‖ ^ 2))
    exact HasDerivAt.comp (h := fun t => exp (2 * t) * ‖y‖ ^ 2) (0 : ℝ)
      (show HasDerivAt G d (exp (2 * (0 : ℝ)) * ‖y‖ ^ 2) by simpa using hd) h2
  refine ⟨u, hus, fun x => ?_, fun y h1 h2 => ?_, fun x hx => ?_,
    by rw [huE, hG0 _ (by simp)], huN⟩
  · by_cases hx : x ∈ range E
    · obtain ⟨y, rfl⟩ := hx
      obtain ⟨d, hd, hd0, -⟩ := hrate y
      rw [hd]
      positivity
    · refine (H.isFlow.differential_eq_of_hasDerivAt hus (d := 0) ?_).ge
      have he : (fun t => u (H.flow t x)) = fun _ => a + 2 := funext fun t => huN _ fun h =>
        hx (by simpa [H.isFlow.neg_apply] using hE.flow_mem_range h (-t))
      rw [he]
      exact hasDerivAt_const _ _
  · obtain ⟨d, hd, -, hd1⟩ := hrate y
    rw [hd, hd1 h1 h2, one_mul]
    have := (div_pos two_pos ha).trans h1
    positivity
  · by_cases hr : x ∈ range E
    · obtain ⟨y, rfl⟩ := hr
      obtain rfl := hx y rfl
      have hnb : E '' {z | a * ‖z‖ ^ 2 < 1} ∈ 𝓝 (E 0) :=
        (hop _ (isOpen_lt (continuous_const.mul (continuous_norm.pow 2)) continuous_const)).mem_nhds
          ⟨0, by simp, rfl⟩
      filter_upwards [hnb] with z hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [huE, huE, hG0 _ (le_of_lt hw), hG0 _ (by simp)]
    · filter_upwards [hfar x hr] with z hz
      rw [hz, huN x hr]

namespace MiddleSurface

variable {H} (m : H.MiddleSurface)

/-- A smooth height that never falls along the flow, rises on a band of the collar, has the sign
of the height there and is constant near both graphs, negative on the lower one only. -/
theorem exists_bandHeight {a : ℝ} (ha : 0 < a) :
    ∃ h : M.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ x, 0 ≤ differential (𝓡 3) 𝓘(ℝ, ℝ) h x (H.field x)) ∧
      (∀ p s, |s| < a →
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h (m.collar (p, s)) (H.field (m.collar (p, s)))) ∧
      (∀ p s, (h (m.collar (p, s)) < 0 ↔ s < 0) ∧ (h (m.collar (p, s)) = 0 ↔ s = 0)) ∧
      (∀ x ∈ H.lowGraph, h x = -(a + 2) ∧ ∀ᶠ z in 𝓝 x, h z = h x) ∧
      ∀ x ∈ H.highGraph, h x = a + 2 ∧ ∀ᶠ z in 𝓝 x, h z = h x := by
  classical
  let σ : ℝ → ℝ := fun s => stopAt a s - stopAt a (-s) - s
  have hσs : ContDiff ℝ ∞ σ :=
    ((contDiff_stopAt a).sub ((contDiff_stopAt a).comp contDiff_neg)).sub contDiff_id
  have hσp : ∀ s, 0 ≤ s → σ s = stopAt a s := fun s hs => by
    simp only [σ, stopAt_of_le (show -s ≤ a by linarith)]; ring
  have hσn : ∀ s, s ≤ 0 → σ s = -stopAt a (-s) := fun s hs => by
    simp only [σ, stopAt_of_le (show s ≤ a by linarith)]; ring
  have hsign : ∀ s, (σ s < 0 ↔ s < 0) ∧ (σ s = 0 ↔ s = 0) := fun s => by
    rcases lt_trichotomy s 0 with h | h | h
    · have := stopAt_pos ha (neg_pos.2 h)
      rw [hσn s h.le]
      exact ⟨iff_of_true (by linarith) h, iff_of_false (by linarith) h.ne⟩
    · subst h
      simp [σ, stopAt_of_le ha.le]
    · have := stopAt_pos ha h
      rw [hσp s h.le]
      exact ⟨iff_of_false (by linarith) h.asymm, iff_of_false this.ne' h.ne'⟩
  have hσ' : ∀ s, ∃ d, HasDerivAt σ d s ∧ 0 ≤ d ∧ (|s| < a → 0 < d) := fun s => by
    obtain ⟨d₁, hd₁, h₁, e₁⟩ := exists_hasDerivAt_stopAt a s
    obtain ⟨d₂, hd₂, h₂, e₂⟩ := exists_hasDerivAt_stopAt a (-s)
    refine ⟨d₁ - d₂ * (-1) - 1, (hd₁.sub (hd₂.comp s (hasDerivAt_neg s))).sub (hasDerivAt_id s),
      ?_, fun hs => ?_⟩
    · rcases le_or_gt 0 s with hs | hs
      · rw [e₂ (by linarith)]; linarith
      · rw [e₁ (by linarith)]; linarith
    · rw [abs_lt] at hs
      rw [e₁ hs.2, e₂ (by linarith)]
      norm_num
  set h : M.carrier → ℝ := extend m.collar (fun z => σ z.2)
    fun x => if x ∈ H.lowGraph then -(a + 2) else a + 2
  have hc : ∀ p s, h (m.collar (p, s)) = σ s := fun p s => m.injective.extend_apply _ _ (p, s)
  have hg : ∀ x ∉ range m.collar, h x = if x ∈ H.lowGraph then -(a + 2) else a + 2 :=
    fun x hx => extend_apply' _ _ _ hx
  have hdisj := LinearZeroFlow.disjoint_lowGraph_highGraph H.hasBranchesToExtrema
  have hlow : ∀ x ∈ H.lowGraph, h x = -(a + 2) ∧ ∀ᶠ z in 𝓝 x, h z = -(a + 2) := fun x hx => by
    refine ⟨by rw [hg x (m.mem_lowGraph_union_highGraph_iff.1 (.inl hx)), if_pos hx], ?_⟩
    filter_upwards [m.eventually_lt_of_mem_lowGraph hx (-(a + 1)),
      (LinearZeroFlow.isCompact_highGraph H.hasBranchesToExtrema).isClosed.isOpen_compl.mem_nhds
        (disjoint_left.1 hdisj hx)] with z hz hzh
    by_cases hzr : z ∈ range m.collar
    · obtain ⟨⟨p, s⟩, rfl⟩ := hzr
      have hs := hz p s rfl
      rw [hc, hσn s (by linarith), stopAt_of_ge (by linarith)]
    · rw [hg z hzr, if_pos ((m.mem_lowGraph_union_highGraph_iff.2 hzr).resolve_right hzh)]
  have hhigh : ∀ x ∈ H.highGraph, h x = a + 2 ∧ ∀ᶠ z in 𝓝 x, h z = a + 2 := fun x hx => by
    refine ⟨by rw [hg x (m.mem_lowGraph_union_highGraph_iff.1 (.inr hx)),
      if_neg (disjoint_right.1 hdisj hx)], ?_⟩
    filter_upwards [m.eventually_lt_of_mem_highGraph hx (a + 1),
      (LinearZeroFlow.isCompact_lowGraph H.hasBranchesToExtrema).isClosed.isOpen_compl.mem_nhds
        (disjoint_right.1 hdisj hx)] with z hz hzl
    by_cases hzr : z ∈ range m.collar
    · obtain ⟨⟨p, s⟩, rfl⟩ := hzr
      have hs := hz p s rfl
      rw [hc, hσp s (by linarith), stopAt_of_ge hs.le]
    · rw [hg z hzr, if_neg hzl]
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := fun x => by
    by_cases hx : x ∈ range m.collar
    · have := m.connectedSpace
      set C := m.isLocalDiffeomorph.toPartialDiffeomorphOfInjective m.injective
      refine (hσs.contMDiff.contMDiffAt.comp x (C.contMDiffOn_invFun.contMDiffAt
        (m.isLocalDiffeomorph.isOpen_range.mem_nhds hx)).snd).congr_of_eventuallyEq ?_
      filter_upwards [m.isLocalDiffeomorph.isOpen_range.mem_nhds hx] with z hz
      obtain ⟨⟨p, s⟩, rfl⟩ := hz
      rw [hc]
      exact congrArg σ (congrArg Prod.snd (leftInverse_invFun m.injective (p, s))).symm
    · rcases m.mem_lowGraph_union_highGraph_iff.2 hx with hl | hh
      · exact contMDiffAt_const.congr_of_eventuallyEq (hlow x hl).2
      · exact contMDiffAt_const.congr_of_eventuallyEq (hhigh x hh).2
  have hrate : ∀ p s, ∃ d, differential (𝓡 3) 𝓘(ℝ, ℝ) h (m.collar (p, s))
      (H.field (m.collar (p, s))) = d ∧ 0 ≤ d ∧ (|s| < a → 0 < d) := fun p s => by
    obtain ⟨d, hd, h0, h1⟩ := hσ' s
    refine ⟨d, H.isFlow.differential_eq_of_hasDerivAt hs ?_, h0, h1⟩
    simp only [m.flow_collar, hc]
    exact HasDerivAt.comp_add_const 0 s (by rwa [zero_add])
  refine ⟨h, hs, fun x => ?_, fun p s hps => ?_, fun p s => by simpa [hc] using hsign s,
    fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ range m.collar
    · obtain ⟨⟨p, s⟩, rfl⟩ := hx
      obtain ⟨d, hd, hd0, -⟩ := hrate p s
      rw [hd]
      exact hd0
    · refine (H.isFlow.differential_eq_of_hasDerivAt hs (d := 0) ?_).ge
      have hmem : ∀ t, H.flow t x ∉ range m.collar := fun t ht => hx <|
        by_contra fun hn => m.mem_lowGraph_union_highGraph_iff.1
          ((m.mem_lowGraph_union_highGraph_iff.2 hn).imp (H.flow_mem_lowGraph_iff t).2
            (H.flow_mem_highGraph_iff t).2) ht
      simp only [hg _ (hmem _), H.flow_mem_lowGraph_iff]
      exact hasDerivAt_const _ _
  · obtain ⟨d, hd, -, hd1⟩ := hrate p s
    rw [hd]
    exact hd1 hps
  · obtain ⟨e, he⟩ := hlow x hx
    exact ⟨e, he.mono fun z hz => hz.trans e.symm⟩
  · obtain ⟨e, he⟩ := hhigh x hx
    exact ⟨e, he.mono fun z hz => hz.trans e.symm⟩

open scoped Classical in
/-- A flow with one source and one sink is gradient-like for some Morse function, and has a cut
negative exactly on the lower graph and the negative heights of the collar, hence at the zeros of
index at most one only; the critical values are the indices. -/
theorem exists_isGradientLike_cut :
    ∃ f h : M.carrier → ℝ, IsMorseFunction (𝓡 3) f ∧ IsGradientLike f H.field ∧
      IsFlowCut H.field h ∧
      (∀ p s, (h (m.collar (p, s)) < 0 ↔ s < 0) ∧ (h (m.collar (p, s)) = 0 ↔ s = 0)) ∧
      (∀ x ∈ H.lowGraph, h x < 0) ∧ (∀ x ∈ H.highGraph, 0 < h x) ∧
      (∀ i, ∀ p ∈ H.zeros i, (h p < 0 ↔ i ≤ 1)) ∧
      (∀ i, ∀ p ∈ H.zeros i, IsCriticalPoint (𝓡 3) f p ∧ f p = i) ∧
      ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ (i : ℕ)
        (ψ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))),
        p ∈ H.zeros i ∧ IsMorseChart f p i ψ := by
  have hX := H.contMDiff_field
  obtain ⟨E, hE⟩ := H.exists_isBasinChart
  obtain ⟨E', hE'⟩ := H.reverse.exists_isBasinChart
  have hgraph : ∀ i, ∀ p ∈ H.zeros i,
      (i ≤ 1 → p ∈ H.lowGraph) ∧ (2 ≤ i → p ∈ H.highGraph) := fun i p hp => by
    have h3 := H.le_three_of_mem_zeros hp
    have hlim : ∀ l : Filter ℝ, Tendsto (fun t => H.flow t p) l (𝓝 p) := fun l =>
      tendsto_const_nhds.congr fun t => (H.flow_zero_eq hp t).symm
    constructor <;> intro hi <;> interval_cases i
    exacts [.inl hp, .inr ⟨p, hp, hlim _⟩, .inr ⟨p, hp, hlim _⟩, .inl hp]
  have hfix : ∀ x, H.field x = 0 → x ∉ range m.collar ∧ (∀ y, E y = x → y = 0) ∧
      (∀ y, E' y = x → y = 0) := fun x hx => by
    obtain ⟨i, hi⟩ := H.exists_mem_zeros x hx
    refine ⟨m.mem_lowGraph_union_highGraph_iff.1 ?_, fun y hy => ?_, fun y hy => ?_⟩
    · rcases le_or_gt i 1 with h | h
      exacts [.inl ((hgraph i x hi).1 h), .inr ((hgraph i x hi).2 h)]
    · subst hy
      have := (hE.map_exp_smul 1 y).trans (H.flow_zero_eq hi 1)
      exact (smul_eq_zero.1 (show (exp 1 - 1) • y = 0 by
        rw [sub_smul, one_smul, hE.injective this, sub_self])).resolve_left
        (sub_pos.2 (one_lt_exp_iff.2 one_pos)).ne'
    · subst hy
      have := (hE'.map_exp_smul 1 y).trans (H.flow_zero_eq hi (-1))
      exact (smul_eq_zero.1 (show (exp 1 - 1) • y = 0 by
        rw [sub_smul, one_smul, hE'.injective this, sub_self])).resolve_left
        (sub_pos.2 (one_lt_exp_iff.2 one_pos)).ne'
  set Z := H.zeros 0 ∪ H.zeros 1 ∪ H.zeros 2 ∪ H.zeros 3
  have hZ : ∀ x, x ∈ Z ↔ H.field x = 0 := fun x => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · simp only [Z, Finset.mem_union] at hx
      rcases hx with ((hx | hx) | hx) | hx <;> exact LinearZeroFlow.field_eq_zero hx
    · obtain ⟨i, hi⟩ := H.exists_mem_zeros x hx
      have h3 := H.le_three_of_mem_zeros hi
      interval_cases i <;> simp [Z, hi]
  have hdata : ∀ p : Z, ∃ (i : ℕ) (φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3)))
      (w : M.carrier → ℝ) (V : Set M.carrier), p.1 ∈ H.zeros i ∧ IsLinearChart H.field p.1 i φ ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w ∧ IsOpen V ∧ p.1 ∈ V ∧ V ⊆ φ.source ∧
        (∀ x ∈ V, w x = morseForm i (φ x)) ∧ ∀ q ∈ Z.erase p.1, w =ᶠ[𝓝 q] 0 := fun p => by
    obtain ⟨i, hi⟩ := H.exists_mem_zeros p.1 ((hZ _).1 p.2)
    obtain ⟨φ, hφ⟩ := (H.isLinearZero i p.1 hi).exists_chart
    obtain ⟨w, V, hw⟩ := hφ.exists_formBump (Z.erase p.1).finite_toSet.isClosed
      (Finset.notMem_erase p.1 Z)
    exact ⟨i, φ, w, V, hi, hφ, hw⟩
  choose idx φ w V hidx hφ hw hVo hpV hVsub hwV hw0 using hdata
  set V' : Z → Set M.carrier := fun p =>
    V p ∩ interior {z | ∀ q : Z, q ≠ p → w q z = 0}
  have hpV' : ∀ p : Z, p.1 ∈ V' p := fun p => ⟨hpV p, mem_interior_iff_mem_nhds.2 <|
    eventually_all.2 fun q => by
      by_cases hqp : q = p
      · exact .of_forall fun z h => absurd hqp h
      · exact (hw0 q p.1 (Finset.mem_erase.2 ⟨fun e => hqp (Subtype.ext e).symm, p.2⟩)).mono
          fun z hz _ => hz⟩
  set K := (⋃ p : Z, V' p)ᶜ
  have hK : IsCompact K :=
    (isOpen_iUnion fun p => (hVo p).inter isOpen_interior).isClosed_compl.isCompact
  have hKne : ∀ x ∈ K, H.field x ≠ 0 := fun x hx h0 =>
    hx (mem_iUnion.2 ⟨⟨x, (hZ x).2 h0⟩, hpV' _⟩)
  -- Every point other than the zeros is in the band or in one of the annuli for a large bound.
  let U : ℕ → Set M.carrier := fun n => m.collar '' (univ ×ˢ {s | |s| < (n : ℝ) + 1}) ∪
    (E '' {y | 2 / ((n : ℝ) + 1) < ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 < (n : ℝ) + 1} ∪
    E' '' {y | 2 / ((n : ℝ) + 1) < ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 < (n : ℝ) + 1})
  have hann : ∀ n : ℕ, IsOpen {y : EuclideanSpace ℝ (Fin 3) |
      2 / ((n : ℝ) + 1) < ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 < (n : ℝ) + 1} := fun n =>
    (isOpen_lt continuous_const (continuous_norm.pow 2)).inter
      (isOpen_lt (continuous_norm.pow 2) continuous_const)
  have hUo : ∀ n, IsOpen (U n) := fun n => (m.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _
      (isOpen_univ.prod (isOpen_lt continuous_abs continuous_const))).union
    ((hE.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _ (hann n)).union
      (hE'.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _ (hann n)))
  have hUm : Monotone U := monotone_nat_of_le_succ fun n => by
    have hdiv : 2 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 2 / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_left two_pos.le (by positivity) (by simp)
    have hsub : {y : EuclideanSpace ℝ (Fin 3) |
        2 / ((n : ℝ) + 1) < ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 < (n : ℝ) + 1} ⊆
        {y | 2 / (((n + 1 : ℕ) : ℝ) + 1) < ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 < ((n + 1 : ℕ) : ℝ) + 1} :=
      fun y hy => ⟨hdiv.trans_lt hy.1, by push_cast; linarith [hy.2]⟩
    exact union_subset_union (image_mono (prod_mono_right fun s hs => by
      simp only [mem_ofPred_eq] at hs ⊢; push_cast; linarith))
      (union_subset_union (image_mono hsub) (image_mono hsub))
  have hann' : ∀ y : EuclideanSpace ℝ (Fin 3), y ≠ 0 → ∃ n : ℕ,
      2 / ((n : ℝ) + 1) < ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 < (n : ℝ) + 1 := fun y hy => by
    have hy' : 0 < ‖y‖ ^ 2 := by positivity
    obtain ⟨n, hn⟩ := exists_nat_gt (max (2 / ‖y‖ ^ 2) (‖y‖ ^ 2))
    rw [max_lt_iff, div_lt_iff₀ hy'] at hn
    exact ⟨n, by rw [div_lt_iff₀ (by positivity)]; nlinarith [hn.1], by linarith [hn.2]⟩
  have hcov : K ⊆ ⋃ n, U n := by
    intro x hx
    by_cases hr : x ∈ range m.collar
    · obtain ⟨⟨p, s⟩, rfl⟩ := hr
      obtain ⟨n, hn⟩ := exists_nat_gt |s|
      exact mem_iUnion.2 ⟨n, .inl ⟨(p, s), ⟨mem_univ p, by simp; linarith⟩, rfl⟩⟩
    have hne : ∀ {i q}, q ∈ H.zeros i → x ≠ q := fun hq e =>
      hKne x hx (e ▸ LinearZeroFlow.field_eq_zero hq)
    rcases m.mem_lowGraph_union_highGraph_iff.2 hr with hl | hh
    · simp only [LinearZeroFlow.lowGraph, mem_union, Finset.mem_coe, mem_ofPred_eq] at hl
      obtain ⟨q, hq, hlim⟩ := hl.resolve_left fun h => hne h rfl
      obtain ⟨q', hq', hlim'⟩ := H.hasBranchesToExtrema.1 x q hq (hne hq) hlim
      rw [H.mem_zeros_zero_iff.1 hq'] at hlim'
      obtain ⟨y, rfl⟩ := hE.mem_range_iff.2 hlim'
      obtain ⟨n, hn⟩ := hann' y fun e => hne (H.mem_zeros_zero_iff.2 rfl) (by rw [e, hE.map_zero])
      exact mem_iUnion.2 ⟨n, .inr (.inl ⟨y, hn, rfl⟩)⟩
    · simp only [LinearZeroFlow.highGraph, mem_union, Finset.mem_coe, mem_ofPred_eq] at hh
      obtain ⟨q, hq, hlim⟩ := hh.resolve_left fun h => hne h rfl
      obtain ⟨q', hq', hlim'⟩ := H.hasBranchesToExtrema.2 x q hq (hne hq) hlim
      have hsink : H.reverse.source ∈ H.zeros 3 :=
        H.toLinearZeroFlow.reverse_zeros (show 0 ≤ 3 by omega) ▸
          (H.reverse.mem_zeros_zero_iff.2 rfl)
      have hq'' : q' ∈ H.reverse.zeros 0 := by
        rw [show H.reverse.zeros 0 = H.zeros 3 from
          H.toLinearZeroFlow.reverse_zeros (show 0 ≤ 3 by omega)]
        exact hq'
      rw [H.reverse.mem_zeros_zero_iff.1 hq''] at hlim'
      obtain ⟨y, rfl⟩ := hE'.mem_range_iff.2
        (H.toLinearZeroFlow.tendsto_reverse_atBot_iff.2 hlim')
      obtain ⟨n, hn⟩ := hann' y fun e => hne hsink (by rw [e, hE'.map_zero])
      exact mem_iUnion.2 ⟨n, .inr (.inr ⟨y, hn, rfl⟩)⟩
  obtain ⟨n, hn⟩ := hK.elim_directed_cover U hUo hcov hUm.directed_le
  have ha : 0 < (n : ℝ) + 1 := by positivity
  obtain ⟨u₁, hu₁, hu₁0, hu₁p, hu₁c, hu₁E, hu₁N⟩ := H.exists_annulusHeight hE ha
  obtain ⟨u₂, hu₂, hu₂0, hu₂p, hu₂c, hu₂E, hu₂N⟩ := H.reverse.exists_annulusHeight hE' ha
  obtain ⟨u₃, hu₃, hu₃0, hu₃p, -, hu₃l, hu₃h⟩ := m.exists_bandHeight ha
  obtain ⟨h, hh, -, hhp, hhs, hhl, hhh⟩ := m.exists_bandHeight one_pos
  let D : (M.carrier → ℝ) → M.carrier → ℝ := fun u x =>
    differential (𝓡 3) 𝓘(ℝ, ℝ) u x (H.field x)
  have hD : ∀ {u : M.carrier → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ x,
      HasDerivAt (fun t => u (H.flow t x)) (D u x) 0 := fun {u} hu x => by
    simpa [D, H.isFlow.map_zero] using
      H.isFlow.hasDerivAt_comp (hu.mdifferentiable (by simp)) x 0
  have hD2 : ∀ x, differential (𝓡 3) 𝓘(ℝ, ℝ) u₂ x (H.reverse.field x) = -D u₂ x := fun x =>
    map_neg (differential (𝓡 3) 𝓘(ℝ, ℝ) u₂ x : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (H.field x)
  let c : ℝ := ((n : ℝ) + 1 + 2)⁻¹
  have hc : 0 < c := by positivity
  let main : M.carrier → ℝ := fun x => 3 / 2 + c * (u₁ x + -u₂ x + u₃ x / 2)
  have hmain : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ main := contMDiff_const.add
    (contMDiff_const.mul ((hu₁.add hu₂.neg).add (hu₃.div_const 2)))
  have hmainD : ∀ x, D main x = c * (D u₁ x + -D u₂ x + D u₃ x / 2) := fun x =>
    H.isFlow.differential_eq_of_hasDerivAt hmain
      (((((hD hu₁ x).fun_add (hD hu₂ x).fun_neg).fun_add ((hD hu₃ x).div_const 2)).const_mul
        c).const_add (3 / 2))
  have hmain0 : ∀ x, 0 ≤ D main x := fun x => by
    have := hu₂0 x
    rw [hD2] at this
    rw [hmainD]
    exact mul_nonneg hc.le (by linarith [hu₁0 x, hu₃0 x])
  have hmainK : ∀ x ∈ K, 0 < D main x := fun x hx => by
    have := hu₂0 x
    rw [hD2] at this
    rw [hmainD]
    refine mul_pos hc ?_
    rcases hn hx with ⟨⟨p, s⟩, hs, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · linarith [hu₁0 (m.collar (p, s)), hu₃p p s hs.2]
    · linarith [hu₁p y hy.1 hy.2, hu₃0 (E y)]
    · have h2 := hu₂p y hy.1 hy.2
      rw [hD2] at h2
      linarith [hu₁0 (E' y), hu₃0 (E' y)]
  have hmainc : ∀ p : Z, ∀ᶠ z in 𝓝 p.1, main z = main p.1 := fun p => by
    obtain ⟨hnr, h1, h2⟩ := hfix p.1 ((hZ _).1 p.2)
    have h3 : ∀ᶠ z in 𝓝 p.1, u₃ z = u₃ p.1 :=
      (m.mem_lowGraph_union_highGraph_iff.2 hnr).elim (fun h => (hu₃l _ h).2) fun h => (hu₃h _ h).2
    filter_upwards [hu₁c p.1 h1, hu₂c p.1 h2, h3] with z e1 e2 e3
    simp only [main, e1, e2, e3]
  let W : M.carrier → ℝ := fun x => ∑ p, w p x
  have hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ W := ContMDiff.sum fun p _ => hw p
  have hWV : ∀ p : Z, ∀ x ∈ V' p, W x = morseForm (idx p) (φ p x) := fun p x hx => by
    refine (Finset.sum_eq_single p (fun q _ hq => ?_) (by simp)).trans (hwV p x hx.1)
    exact interior_subset hx.2 q hq
  have hWD : ∀ p : Z, ∀ x ∈ V' p, D W x = 2 * ∑ l, φ p x l ^ 2 := fun p x hx => by
    have e : W =ᶠ[𝓝 x] fun z => morseForm (idx p) (φ p z) :=
      eventuallyEq_of_mem (((hVo p).inter isOpen_interior).mem_nhds hx) (hWV p)
    refine Eq.trans ?_ ((hφ p).differential_morseForm (hVsub p hx.1))
    exact DFunLike.congr_fun e.mfderiv_eq _
  obtain ⟨ε, hεK, hε⟩ := (((hK.eventually_forall_of_forall_eventually
    (P := fun (e : ℝ) x => 0 < D main x + e * D W x) fun x hx =>
      ((continuous_differential_apply hX hmain).comp continuous_snd |>.add
        (continuous_fst.mul ((continuous_differential_apply hX hW).comp continuous_snd))).tendsto
        ((0 : ℝ), x) |>.eventually (eventually_gt_nhds (by simpa using hmainK x hx))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  let f : M.carrier → ℝ := fun x => main x + ε * W x
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := hmain.add (contMDiff_const.mul hW)
  have hf2 : ∀ {x}, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 2 f x :=
    hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hpos : ∀ x, H.field x ≠ 0 → 0 < D f x := fun x hx => by
    rw [show D f x = D main x + ε * D W x from H.isFlow.differential_eq_of_hasDerivAt hf
      ((hD hmain x).fun_add ((hD hW x).const_mul ε))]
    by_cases hxK : x ∈ K
    · exact hεK x hxK
    obtain ⟨p, hp⟩ := mem_iUnion.1 (notMem_compl_iff.1 hxK)
    rw [hWD p x hp]
    refine add_pos_of_nonneg_of_pos (hmain0 x) (mul_pos hε (mul_pos two_pos ?_))
    refine lt_of_le_of_ne (Finset.sum_nonneg fun l _ => sq_nonneg _) fun e => ?_
    have h0 : φ p x = φ p p.1 := by
      rw [(hφ p).map_center]
      ext l
      have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg _).1 e.symm l
        (Finset.mem_univ l)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    exact hx ((hZ x).1 ((φ p).injOn (hVsub p hp.1) (hφ p).mem_source h0 ▸ p.2))
  have hcrit : ∀ x, IsCriticalPoint (𝓡 3) f x → H.field x = 0 := fun x hc => by
    by_contra hne
    have := hpos x hne
    simp only [D, differential] at this
    rw [hc.2] at this
    exact lt_irrefl _ this
  have hchart : ∀ p : Z, ∃ ψ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3)),
      IsMorseChart f p.1 (idx p) ψ ∧ IsLinearChart H.field p.1 (idx p) ψ := fun p => by
    obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 (hmainc p)
    set L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 (√ε) (sqrt_ne_zero'.2 hε))
    set O' := V' p ∩ O
    have hO'o : IsOpen O' := ((hVo p).inter isOpen_interior).inter hOo
    have h0 : morseForm (idx p) (φ p p.1) = 0 := by simp [(hφ p).map_center, morseForm]
    have hm : IsMorseChart (fun z => morseForm (idx p) (φ p z)) p.1 (idx p) (φ p) :=
      ⟨(hφ p).mem_atlas, (hφ p).mem_source, (hφ p).map_center,
        fun x _ => by
          show morseForm (idx p) (φ p x) = morseForm (idx p) (φ p p.1) + _
          rw [h0, zero_add]
          rfl⟩
    have hm' := hm.transLinear (i' := idx p) (main p.1) ε L fun v => by
      show morseForm (idx p) (√ε • v) = _
      rw [morseForm_smul, sq_sqrt (le_of_lt hε)]
    refine ⟨_, hm'.restr hO'o ⟨hpV' p, hpO⟩ fun x hx => ?_, IsLinearChart.congr
      (GraphSplitting.isLinearChart_transHomeomorph (hφ p) fun y => ?_) hO'o ⟨hpV' p, hpO⟩
      (fun _ _ => rfl)⟩
    · simp only [f, hWV p x hx.1, hO x hx.2]
    · show √ε • rateMap (idx p) y = rateMap (idx p) (√ε • y)
      ext l
      simp [rateMap]
      ring
  refine ⟨f, h, ⟨hf, fun x hx => ?_⟩, ⟨hX, fun x hx => ?_, fun x hx => ?_⟩,
    ⟨hh, fun x hx => ?_⟩, hhs, fun x hx => by rw [(hhl x hx).1]; norm_num,
    fun x hx => by rw [(hhh x hx).1]; norm_num, fun i p hp => ?_, fun i p hp => ?_, fun x hx => ?_⟩
  · obtain ⟨ψ, hψ, -⟩ := hchart ⟨x, (hZ x).2 (hcrit x hx)⟩
    exact hψ.isNondegenerateCriticalPoint hf2
  · refine hpos x fun h0 => hx ?_
    obtain ⟨ψ, hψ, -⟩ := hchart ⟨x, (hZ x).2 h0⟩
    exact (hψ.isNondegenerateCriticalPoint hf2).2.2.1
  · obtain ⟨ψ, hψ, hψ'⟩ := hchart ⟨x, (hZ x).2 (hcrit x hx)⟩
    exact ⟨_, ψ, hψ, hψ'.differential_apply⟩
  · obtain ⟨⟨p, s⟩, rfl⟩ : x ∈ range m.collar := by
      by_contra hn
      rcases m.mem_lowGraph_union_highGraph_iff.2 hn with h' | h'
      exacts [by rw [(hhl x h').1] at hx; norm_num at hx, by rw [(hhh x h').1] at hx; norm_num at hx]
    exact hhp p s (by simp [(hhs p s).2.1 hx])
  · rcases le_or_gt i 1 with hi | hi
    · exact iff_of_true (by rw [(hhl p ((hgraph i p hp).1 hi)).1]; norm_num) hi
    · exact iff_of_false (by rw [(hhh p ((hgraph i p hp).2 hi)).1]; norm_num) hi.not_ge
  · set q : Z := ⟨p, (hZ p).2 (LinearZeroFlow.field_eq_zero hp)⟩
    obtain ⟨ψ, hψ, -⟩ := hchart q
    refine ⟨(hψ.isNondegenerateCriticalPoint hf2).2.2.1, ?_⟩
    have hW0 : W p = 0 := by
      rw [hWV q p (hpV' q), (hφ q).map_center]
      simp [morseForm]
    have h1 : p ∈ range E → i = 0 := by
      rintro ⟨y, rfl⟩
      obtain rfl := (hfix _ (LinearZeroFlow.field_eq_zero hp)).2.1 y rfl
      rw [hE.map_zero] at hp
      exact LinearZeroFlow.eq_of_mem_zeros hp (H.mem_zeros_zero_iff.2 rfl)
    have h2 : p ∈ range E' → i = 3 := by
      rintro ⟨y, rfl⟩
      obtain rfl := (hfix _ (LinearZeroFlow.field_eq_zero hp)).2.2 y rfl
      rw [hE'.map_zero] at hp
      refine LinearZeroFlow.eq_of_mem_zeros hp ?_
      rw [← H.toLinearZeroFlow.reverse_zeros (show 0 ≤ 3 by omega)]
      exact H.reverse.mem_zeros_zero_iff.2 rfl
    have h3 := H.le_three_of_mem_zeros hp
    show main p + ε * W p = i
    rw [hW0, mul_zero, add_zero]
    have hl := fun h => (hu₃l p ((hgraph i p hp).1 h)).1
    have hh' := fun h => (hu₃h p ((hgraph i p hp).2 h)).1
    have hA : c * ((n : ℝ) + 1 + 2) = 1 := inv_mul_cancel₀ (by positivity)
    simp only [main]
    interval_cases i
    · have e : p = E 0 := by rw [hE.map_zero]; exact H.mem_zeros_zero_iff.1 hp
      rw [hu₂N p fun h => by simpa using h2 h, hl (by omega), e, hu₁E]
      push_cast; linear_combination (-3 / 2 : ℝ) * hA
    · rw [hu₁N p fun h => by simpa using h1 h, hu₂N p fun h => by simpa using h2 h, hl (by omega)]
      push_cast; linear_combination (-1 / 2 : ℝ) * hA
    · rw [hu₁N p fun h => by simpa using h1 h, hu₂N p fun h => by simpa using h2 h, hh' (by omega)]
      push_cast; linear_combination (1 / 2 : ℝ) * hA
    · have e : p = E' 0 := by
        rw [hE'.map_zero]
        refine H.reverse.mem_zeros_zero_iff.1 ?_
        rwa [show H.reverse.zeros 0 = H.zeros 3 from
          H.toLinearZeroFlow.reverse_zeros (show 0 ≤ 3 by omega)]
      rw [hu₁N p fun h => by simpa using h1 h, hh' (by omega), e, hu₂E]
      push_cast; linear_combination (3 / 2 : ℝ) * hA
  · obtain ⟨ψ, hψ, -⟩ := hchart ⟨x, (hZ x).2 (hcrit x hx)⟩
    exact ⟨_, ψ, hidx _, hψ⟩

/-- The part below a middle surface is a splitting set of a Morse function, by the field of the
flow and a cut negative exactly there; the function has a Morse chart of the index of the zero
at each critical point. -/
theorem exists_isSplittingSet :
    ∃ f h : M.carrier → ℝ, IsMorseFunction (𝓡 3) f ∧ IsGradientLike f H.field ∧
      IsSplitting f H.field h ∧ {x | h x < 0} = m.lowSide ∧ IsSplittingSet f m.lowSide ∧
      ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ (i : ℕ)
        (ψ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))),
        p ∈ H.zeros i ∧ IsMorseChart f p i ψ := by
  obtain ⟨f, h, hf, hg, hcut, hsign, hlow, hhigh, hidx, -, hmorse⟩ := m.exists_isGradientLike_cut
  have hset : {x | h x < 0} = m.lowSide := by
    ext x
    by_cases hx : x ∈ range m.collar
    · obtain ⟨⟨p, s⟩, rfl⟩ := hx
      refine (hsign p s).1.trans ⟨fun hs => .inr ⟨(p, s), ⟨mem_univ p, hs⟩, rfl⟩, ?_⟩
      rintro (h' | ⟨z, hz, e⟩)
      · exact absurd ⟨_, rfl⟩ (m.mem_lowGraph_union_highGraph_iff.1 (.inl h'))
      · obtain rfl := m.injective e
        exact hz.2
    · rcases m.mem_lowGraph_union_highGraph_iff.2 hx with hl | hh
      · exact iff_of_true (hlow x hl) (.inl hl)
      · refine iff_of_false (hhigh x hh).asymm ?_
        rintro (h' | ⟨z, -, rfl⟩)
        · exact disjoint_left.1 (LinearZeroFlow.disjoint_lowGraph_highGraph
            H.hasBranchesToExtrema) h' hh
        · exact hx ⟨z, rfl⟩
  have hsplit : IsSplitting f H.field h := by
    refine ⟨⟨H.contMDiff_field, fun p hp => ?_, hg.2.1⟩, hcut, fun p hp => ?_⟩ <;>
      obtain ⟨i, ψ, hi, hψ⟩ := hmorse p hp
    · exact LinearZeroFlow.field_eq_zero hi
    · rw [hψ.isLowCritical_iff (hf.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
        hidx i p hi]
  exact ⟨f, h, hf, hg, hsplit, hset, ⟨_, _, hsplit, hset⟩, hmorse⟩

end MiddleSurface

end HeegaardFlow

end Canon

end
