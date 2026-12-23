/-
The surfaces of guides in the product of the line and a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinePlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingField

/-!
# The surfaces of guides

In the coordinates along the lines of an exact field we consider a moving field that follows a
moving curve. The surface of the curve is holomorphic for the moving field, and the field has length
one along this surface, to second order.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.leftMul_leftMul`: the square of the complex structure.
* `SeibergWitten.HeegaardPlug.ExactField.IsLineStrip.mfderiv_dotProduct_self`: the length.
* `SeibergWitten.HeegaardPlug.ExactField.IsLineStrip.isCurveAt`: the surface is holomorphic.
-/

open Complex Filter Manifold Set SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {N : ExactField o}

/-- The almost complex structure has the square `-1` where the field has length one. -/
theorem ExactField.leftMul_leftMul {x : M} (h : N.field x ⬝ᵥ N.field x = 1)
    (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    leftMul N.isFrame N.field x (leftMul N.isFrame N.field x w) = -w := by
  rw [N.leftMul_eq, N.leftMul_eq, N.coord_vector]
  set v := N.field x
  set c := N.coord x w.2 with hc
  refine Prod.ext ?_ ?_
  · change -(v ⬝ᵥ (w.1 • v + v ⨯₃ c)) = -w.1
    rw [dotProduct_add, dotProduct_smul, h, dot_self_cross]
    simp
  · change N.vector (-(v ⬝ᵥ c) • v + v ⨯₃ (w.1 • v + v ⨯₃ c)) x = -w.2
    rw [map_add, map_smul, cross_self, smul_zero, zero_add, cross_cross_eq_smul_sub_smul', h,
      one_smul, neg_smul, neg_add_eq_sub, sub_sub_cancel_left, ← N.coord_symm_apply, map_neg, hc]
    exact congrArg Neg.neg (LinearEquiv.symm_apply_apply (N.coord x) w.2)

variable {G : ℝ → ExactField o} {τ w : ℝ} {D : Set (ℂ × ℝ)} {n : ℂ × ℝ → M} {ν : ℂ × ℝ → ℂ}

/-- **Along a guide the field has length one, to second order.** -/
theorem ExactField.IsLineStrip.mfderiv_dotProduct_self (hn : N.IsLineStrip τ w D n)
    (hτ : τ = 1 ∨ τ = -1) {V : ℝ × ℂ × ℝ → ℂ × ℝ} {x : ℝ × ℂ × ℝ} (hx : x.2 ∈ D)
    (hG : ∀ᶠ y in 𝓝 x, (G y.1).frame = N.frame ∧ N.IsLineMap τ (ν y.2) n y.2 ∧ 0 < (ν y.2).im ∧
      (G y.1).vector ((G y.1).field (n y.2)) (n y.2) =
        τ • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n y.2 (V y))
    (hV : HasFDerivAt (fun x => turnSq (ν x.2) (V x)) (0 : ℝ × ℂ × ℝ →L[ℝ] ℝ) x) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun q : ℝ × M => (G q.1).field q.2 ⬝ᵥ (G q.1).field q.2) (x.1, n x.2) = 0 := by
  have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> simp
  have h1 := hn.isLocalDiffeomorphAt hτ0 hx
  set g := h1.localInverse
  have hgx : g (n x.2) = x.2 := h1.localInverse_left_inv h1.localInverse_mem_target
  let m (q : ℝ × M) : ℝ × ℂ × ℝ := (q.1, g q.2)
  have hm : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℂ × ℝ) m (x.1, n x.2) := by
    have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℝ) (fun q : ℝ × M => g q.2)
        (x.1, n x.2) :=
      MDifferentiableAt.comp (x.1, n x.2) (h1.localInverse_mdifferentiableAt (by simp))
        mdifferentiableAt_snd
    exact mdifferentiableAt_fst.prodMk_space h2
  have hmx : m (x.1, n x.2) = x := Prod.ext rfl hgx
  have h2 : (fun q : ℝ × M => (G q.1).field q.2 ⬝ᵥ (G q.1).field q.2) =ᶠ[𝓝 (x.1, n x.2)]
      (fun x => turnSq (ν x.2) (V x)) ∘ m := by
    have h3 : ∀ᶠ q : ℝ × M in 𝓝 (x.1, n x.2), n (g q.2) = q.2 :=
      (continuous_snd.tendsto (x.1, n x.2)).eventually h1.localInverse_eventuallyEq_right
    filter_upwards [h3, hm.continuousAt.eventually (hmx.symm ▸ hG)] with q hq ⟨e1, e2, e3, e4⟩
    have h4 := e2.dotProduct_eq_turnSq e1 hτ e3 e4
    simp only [m, hq] at h4
    exact h4
  have h3 := (hmx.symm ▸ hV : HasFDerivAt _ _ (m (x.1, n x.2))).hasMFDerivAt.comp _ hm.hasMFDerivAt
  rw [(h3.congr_of_eventuallyEq h2).mfderiv]
  exact ContinuousLinearMap.zero_comp _

/-- A linear map of square `-1` keeps a plane if it takes one vector of the plane into it. -/
private theorem exists_smul_add_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {L : E →ₗ[ℝ] E}
    {u v : E} {x y : ℝ} (h : L v = x • u + y • v) (hL : L (L v) = -v) (hv : v ≠ 0) (a : ℂ) :
    ∃ b : ℂ, b.re • u + b.im • v = L (a.re • u + a.im • v) := by
  have h1 : x • L u = -v - y • L v := by
    rw [← hL, h, map_add, map_smul, map_smul, h, add_sub_cancel_right]
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_smul, h, zero_smul, zero_add, smul_smul, eq_comm, sub_eq_zero, ← neg_one_smul ℝ v,
      eq_comm] at h1
    have h2 := smul_left_injective ℝ hv h1
    nlinarith [mul_self_nonneg y]
  have h2 : L u = -y • u - (x⁻¹ * (1 + y * y)) • v := by
    rw [← inv_smul_smul₀ hx (L u), h1, h]
    match_scalars
    · ring
    · field_simp
  refine ⟨⟨a.re * -y + a.im * x, a.re * -(x⁻¹ * (1 + y * y)) + a.im * y⟩, ?_⟩
  rw [map_add, map_smul, map_smul, h2, h]
  module

/-- **Small holomorphic discs**: they have to be known near the centre only. -/
theorem isCurveAt_of_le {F : ℝ → ExactField o} {S : Set (ℝ × M)} {f : ℂ → ℝ × M} {r : ℝ}
    (hr : 0 < r) (hf : ∀ᶠ z in 𝓝 (0 : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f z)
    (hi : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f 0))
    (hJ : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ a : ℂ, ∃ b : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z b =
      leftMul (F (f z).1).isFrame (F (f z).1).field (f z).2
        (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z a))
    (hS : ∀ s > 0, s ≤ r → ∀ᶠ q in 𝓝 (f 0), q ∈ S ↔ ∃ z, ‖z‖ < s ∧ f z = q) :
    IsCurveAt F S (f 0) := by
  classical
  let w (z : ℂ) : ℝ × M := if ‖z‖ < r then f z else ((f 0).1 + 1, (f 0).2)
  have hw (z : ℂ) (hz : ‖z‖ < r) : w z = f z := if_pos hz
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), w =ᶠ[𝓝 z] f := by
    refine eventually_eventually_nhds.2 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz using hw z (mem_ball_zero_iff.1 hz)
  have h0 : w 0 = f 0 := hw 0 (by simpa using hr)
  refine ⟨w, h0, (h1.and hf).mono fun z hz => hz.2.congr_of_eventuallyEq hz.1, ?_, ?_,
    fun s hs => ?_⟩
  · rw [h1.self_of_nhds.mfderiv_eq]
    exact hi
  · have h2 (q q' : ℝ × M) (h : q = q') (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
        leftMul (F q.1).isFrame (F q.1).field q.2 v =
          leftMul (F q'.1).isFrame (F q'.1).field q'.2 v := by rw [h]
    filter_upwards [h1, hJ] with z hz hz' a
    obtain ⟨b, hb⟩ := hz' a
    rw [hz.mfderiv_eq]
    exact ⟨b, hb.trans (h2 _ _ hz.eq_of_nhds.symm _)⟩
  · have h2 : ∀ᶠ q : ℝ × M in 𝓝 (f 0), q.1 ≠ (f 0).1 + 1 :=
      (continuous_fst.tendsto (f 0)).eventually (isOpen_ne.mem_nhds (by simp))
    rw [h0]
    filter_upwards [hS (min s r) (lt_min hs hr) (min_le_right s r), h2] with q hq hq'
    refine hq.trans ⟨fun ⟨z, hz, hzq⟩ => ?_, fun ⟨z, hz, hzq⟩ => ?_⟩
    · obtain ⟨h3, h4⟩ := lt_min_iff.1 hz
      exact ⟨z, h3, (hw z h4).trans hzq⟩
    · by_cases h3 : ‖z‖ < r
      · exact ⟨z, lt_min hz h3, (hw z h3).symm.trans hzq⟩
      · exact absurd (congrArg Prod.fst (hzq.symm.trans (if_neg h3))) hq'

/-- **The surface of a guide is a holomorphic curve.** -/
theorem ExactField.IsLineStrip.isCurveAt (hn : N.IsLineStrip τ w D n) (hτ : τ = 1 ∨ τ = -1)
    {ξ : ℝ × ℝ → ℂ} {V : ℝ × ℝ → ℂ × ℝ} {x : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hξ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ ξ y)
    (hD : ∀ y : ℝ × ℝ, |y.1 - x.1| < r → |y.2 - x.2| < r → (ξ y, y.2) ∈ D)
    (hG : ∀ᶠ y in 𝓝 x, let p := (ξ y, y.2)
      (G y.1).frame = N.frame ∧ N.IsLineMap τ (ν p) n p ∧ 0 < (ν p).im ∧ turnSq (ν p) (V y) = 1 ∧
        (G y.1).vector ((G y.1).field (n p)) (n p) = τ • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p (V y) ∧
        let ξ' := fderiv ℝ ξ y
        ∃ c : ℝ, 0 < c ∧ c • V y = (ξ' (0, 1) - τ * quarterTurn (ν p) (ξ' (1, 0)),
          1 + τ * (conj (ξ' (1, 0)) * ξ' (0, 1)).im)) {S : Set (ℝ × M)}
    (hS : ∀ᶠ q in 𝓝 (x.1, n (ξ x, x.2)), q ∈ S ↔ ∃ t, |t - x.2| < r ∧ n (ξ (q.1, t), t) = q.2) :
    IsCurveAt G S (x.1, n (ξ x, x.2)) := by
  have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> simp
  let y (z : ℂ) : ℝ × ℝ := (x.1 + z.re, x.2 + z.im)
  let p (z : ℂ) : ℂ × ℝ := (ξ (y z), (y z).2)
  let f (z : ℂ) : ℝ × M := ((y z).1, n (p z))
  have hy0 : y 0 = x := by simp [y]
  have hyc : ContDiff ℝ ∞ y :=
    (contDiff_const.add reCLM.contDiff).prodMk (contDiff_const.add imCLM.contDiff)
  have hy (z : ℂ) : HasFDerivAt y (reCLM.prod imCLM) z :=
    (reCLM.hasFDerivAt.const_add x.1).prodMk (imCLM.hasFDerivAt.const_add x.2)
  have hf0 : f 0 = (x.1, n (ξ x, x.2)) := by simp [f, p, hy0]
  have hpD (z : ℂ) (hz : ‖z‖ < r) : p z ∈ D := by
    refine hD (y z) ?_ ?_
    · simpa [y] using (abs_re_le_norm z).trans_lt hz
    · simpa [y] using (abs_im_le_norm z).trans_lt hz
  have hev : Tendsto y (𝓝 0) (𝓝 x) := hy0 ▸ hyc.continuous.tendsto 0
  let E (z : ℂ) : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (p z)
  let a (z : ℂ) : ℂ := fderiv ℝ ξ (y z) (1, 0)
  let b (z : ℂ) : ℂ := fderiv ℝ ξ (y z) (0, 1)
  let u (z : ℂ) : ℝ × EuclideanSpace ℝ (Fin 3) := (1, E z (a z, 0))
  let v (z : ℂ) : ℝ × EuclideanSpace ℝ (Fin 3) := (0, E z (b z, 1))
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), p z ∈ D ∧ ∀ c : ℂ,
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z c = c.re • u z + c.im • v z := by
    filter_upwards [hev.eventually hξ, Metric.ball_mem_nhds (0 : ℂ) hr] with z hz hzr
    have h2 := hpD z (mem_ball_zero_iff.1 hzr)
    refine ⟨h2, fun c => ?_⟩
    have h3 : HasFDerivAt p (((fderiv ℝ ξ (y z)).comp (reCLM.prod imCLM)).prod imCLM) z :=
      ((hz.differentiableAt (by simp)).hasFDerivAt.comp z (hy z)).prodMk
        (imCLM.hasFDerivAt.const_add x.2)
    have h4 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (p z) :=
      (hn.contMDiffAt _ h2).mdifferentiableAt (by simp)
    have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z _ :=
      (reCLM.hasFDerivAt.const_add x.1).hasMFDerivAt.prodMk
        (h4.hasMFDerivAt.comp z h3.hasMFDerivAt)
    have h6 : ((fderiv ℝ ξ (y z) (c.re, c.im), c.im) : ℂ × ℝ) =
        c.re • (a z, (0 : ℝ)) + c.im • (b z, (1 : ℝ)) := by
      have h6 : ((c.re, c.im) : ℝ × ℝ) = c.re • (1, 0) + c.im • (0, 1) := by simp
      rw [h6, map_add, map_smul, map_smul]
      simp [a, b]
    have h7 : E z (fderiv ℝ ξ (y z) (c.re, c.im), c.im) =
        c.re • E z (a z, (0 : ℝ)) + c.im • E z (b z, (1 : ℝ)) := by
      rw [h6, map_add, map_smul, map_smul]
    have h8 : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z c =
        (c.re, E z (fderiv ℝ ξ (y z) (c.re, c.im), c.im)) := congrArg (fun A => A c) h5.mfderiv
    refine h8.trans (Prod.ext ?_ h7)
    change c.re = c.re * 1 + c.im * 0
    ring
  have hv (z : ℂ) (hz : p z ∈ D) : v z ≠ 0 := fun h => by
    have h2 : Function.Injective (E z) :=
      ((hn.isLocalDiffeomorphAt hτ0 hz).mfderivToContinuousLinearEquiv (by simp)).injective
    simpa using (map_eq_zero_iff _ h2).1 (congrArg Prod.snd h)
  rw [← hf0]
  refine isCurveAt_of_le hr ?_ ?_ ?_ fun s hs hsr => ?_
  · filter_upwards [h1, hev.eventually hξ] with z hz hzξ
    exact hyc.fst.contDiffAt.contMDiffAt.prodMk ((hn.contMDiffAt _ hz.1).comp z
      ((hzξ.comp z hyc.contDiffAt).prodMk hyc.snd.contDiffAt).contMDiffAt)
  · obtain ⟨h2, h3⟩ := h1.self_of_nhds
    refine (injective_iff_map_eq_zero _).2 fun (c : ℂ) hc => ?_
    have h4 : c.re • u 0 + c.im • v 0 = 0 := (h3 c).symm.trans hc
    have h5 : c.re = 0 := by simpa [u, v] using congrArg Prod.fst h4
    rw [h5, zero_smul, zero_add] at h4
    exact Complex.ext h5 ((smul_eq_zero.1 h4).resolve_right (hv 0 h2))
  · filter_upwards [h1, hev.eventually hG] with z ⟨h2, h3⟩ ⟨e1, e2, e3, e4, e5, k, hk, e6⟩ c
    obtain ⟨X, Y, h4⟩ := e2.exists_leftMul_eq e1 hτ e3 e5 hk e6
    obtain ⟨c', hc'⟩ := exists_smul_add_smul_eq (u := u z) (v := v z)
      (L := (leftMul (G (y z).1).isFrame (G (y z).1).field (n (p z))).toLinearMap) h4
      (ExactField.leftMul_leftMul ((e2.dotProduct_eq_turnSq e1 hτ e3 e5).trans e4) _) (hv z h2) c
    exact ⟨c', (h3 c').trans (hc'.trans (congrArg _ (h3 c).symm))⟩
  · have h2 := hn.isLocalDiffeomorphAt hτ0 (hpD 0 (by simpa using hr))
    have h3 : Tendsto (fun q : ℝ × M => h2.localInverse q.2) (𝓝 (f 0)) (𝓝 (p 0)) := by
      have h3 := h2.localInverse_contMDiffAt.continuousAt.tendsto
      rw [h2.localInverse_left_inv h2.localInverse_mem_target] at h3
      exact h3.comp (continuous_snd.tendsto (f 0))
    have h4 : ∀ᶠ q : ℝ × M in 𝓝 (f 0), n (h2.localInverse q.2) = q.2 :=
      (continuous_snd.tendsto (f 0)).eventually h2.localInverse_eventuallyEq_right
    have h5 : Tendsto (fun q : ℝ × M => |q.1 - x.1|) (𝓝 (f 0)) (𝓝 0) :=
      (continuous_fst.sub continuous_const).abs.tendsto' _ _ (by simp [f, y])
    have h6 : Tendsto (fun q : ℂ × ℝ => |q.2 - x.2|) (𝓝 (p 0)) (𝓝 0) :=
      (continuous_snd.sub continuous_const).abs.tendsto' _ _ (by simp [p, y])
    have h7 := half_pos hs
    filter_upwards [hf0 ▸ hS, h4, h5.eventually (eventually_lt_nhds h7),
      h3.eventually (h6.eventually (eventually_lt_nhds h7)),
      h3.eventually (hn.isOpen.mem_nhds (hpD 0 (by simpa using hr)))] with q hq e1 e2 e3 e4
    refine hq.trans ⟨fun ⟨t, ht, htq⟩ => ⟨⟨q.1 - x.1, t - x.2⟩, ?_, ?_⟩, fun ⟨z, hz, hzq⟩ => ?_⟩
    · obtain ⟨k, hk⟩ := (hn.eq_iff _ (ξ (q.1, t), t) e4 (hD (q.1, t) (by linarith) ht)).1
        (e1.trans htq.symm)
      rw [← congrArg Prod.snd hk] at e3
      exact (norm_le_abs_re_add_abs_im _).trans_lt ((add_lt_add e2 e3).trans_eq (add_halves s))
    · simp [f, p, y, htq]
    · have h8 : q.1 = x.1 + z.re := congrArg Prod.fst hzq.symm
      refine ⟨x.2 + z.im, ?_, ?_⟩
      · simpa using (abs_im_le_norm z).trans_lt (hz.trans_le hsr)
      · rw [h8]
        exact congrArg Prod.snd hzq

end SeibergWitten.HeegaardPlug
