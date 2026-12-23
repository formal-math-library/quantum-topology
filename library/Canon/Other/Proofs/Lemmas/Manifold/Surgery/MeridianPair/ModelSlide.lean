import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ReplaceComponent
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.BandModel

/-!
# A line slid over a circle beside it

In coordinates a component `i` runs along the line `w = 3` and a component `j` is the unit circle,
both framed vertically. A handle slide of `i` over `j` sends `i` along the detour of
`Canon.SlideModel.detour` and leaves `j` where it is.

For the slide `j` is first widened to the circle of radius two, a little below the plane, in
coordinates that are linear in the height, so that its parallel copy is that circle in the plane.

## Main results

* `Canon.SlideModel.exists_isHandleSlide`
-/

noncomputable section

open Set Function Real Filter
open scoped ContDiff Topology

namespace Canon.SlideModel

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev e₃ : E3 := EuclideanSpace.single 2 1

lemma isOpen_box : IsOpen box := by
  simp only [box, ofPred_and]
  refine (isOpen_lt (by fun_prop) continuous_const).inter ((isOpen_lt (by fun_prop)
    continuous_const).inter ((isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt continuous_const (by fun_prop))))

/-- The foot of a point in the plane of the band. -/
private def flat (p : E3) : E3 := !₂[p 0, p 1, 0]

private lemma flat_add_smul (p : E3) : flat p + p 2 • e₃ = p := by
  ext i; fin_cases i <;> simp [flat]

private lemma flat_of_eq_zero {p : E3} (h : p 2 = 0) : flat p = p := by
  ext i; fin_cases i <;> simp [flat, h]

private lemma contDiff_flat : ContDiff ℝ ∞ flat := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [flat] using (contDiff_euclidean.1 contDiff_id (0 : Fin 3))
  · simpa [flat] using (contDiff_euclidean.1 contDiff_id (1 : Fin 3))
  · simpa [flat] using (contDiff_const (c := (0 : ℝ)))

/-- Between the coordinates at `u = 0` and, at `u = 1`, those linear in the height. -/
private def slab (Ψ : E3 → E3) (u : ℝ) (p : E3) : E3 :=
  Ψ (flat p) +
    ((1 - u) • (Ψ p - Ψ (flat p)) + u • (p 2 • fderiv ℝ Ψ (flat p) e₃))

private lemma slab_of_eq_zero (Ψ : E3 → E3) (u : ℝ) {p : E3} (h : p 2 = 0) :
    slab Ψ u p = Ψ p := by
  simp [slab, flat_of_eq_zero h, h]

private lemma slab_zero (Ψ : E3 → E3) (p : E3) : slab Ψ 0 p = Ψ p := by simp [slab]

private lemma slab_one (Ψ : E3 → E3) (p : E3) :
    slab Ψ 1 p = Ψ (flat p) + p 2 • fderiv ℝ Ψ (flat p) e₃ := by simp [slab]

/-- The wide and the narrow part of the plane. -/
private def wide : Set E3 := {p | |p 0| ≤ 390 ∧ |p 1| ≤ 45 ∧ 1 / 50 ≤ p 0 ^ 2 + p 1 ^ 2 ∧ p 2 = 0}

private def narrow : Set E3 :=
  {p | |p 0| ≤ 380 ∧ |p 1| ≤ 43 ∧ 1 / 6 ≤ p 0 ^ 2 + p 1 ^ 2 ∧ p 2 = 0}

private lemma wide_subset_box : wide ⊆ box := fun p hp =>
  ⟨hp.1.trans_lt (by norm_num), hp.2.1.trans_lt (by norm_num), by simp [hp.2.2.2],
    lt_of_lt_of_le (by norm_num) hp.2.2.1⟩

private lemma narrow_subset_wide : narrow ⊆ wide := fun p hp =>
  ⟨hp.1.trans (by norm_num), hp.2.1.trans (by norm_num), le_trans (by norm_num) hp.2.2.1, hp.2.2.2⟩

private lemma isCompact_wide : IsCompact wide := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [wide, ofPred_and]
    exact (isClosed_le (by fun_prop) continuous_const).inter ((isClosed_le (by fun_prop)
      continuous_const).inter ((isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_eq (by fun_prop) continuous_const)))
  · refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := 400)).subset fun p hp => ?_
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_le_left
      (by norm_num), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, hp.2.2.2, abs_zero]
    nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), hp.1, hp.2.1]

private lemma isCompact_narrow : IsCompact narrow := by
  refine isCompact_wide.of_isClosed_subset ?_ narrow_subset_wide
  simp only [narrow, ofPred_and]
  exact (isClosed_le (by fun_prop) continuous_const).inter ((isClosed_le (by fun_prop)
    continuous_const).inter ((isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_eq (by fun_prop) continuous_const)))

variable {Ψ : E3 → E3}

private lemma contDiffAt_slab (hΨ : ContDiffOn ℝ ∞ Ψ box) {x : ℝ × E3} (hx : x.2 ∈ box)
    (hf : flat x.2 ∈ box) : ContDiffAt ℝ ∞ (uncurry (slab Ψ)) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × E3 => Ψ y.2) x :=
    (hΨ.contDiffAt (isOpen_box.mem_nhds hx)).comp x contDiffAt_snd
  have hs : ContDiffAt ℝ ∞ (fun y : ℝ × E3 => flat y.2) x :=
    (contDiff_flat.comp contDiff_snd).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun y : ℝ × E3 => Ψ (flat y.2)) x :=
    (hΨ.contDiffAt (isOpen_box.mem_nhds hf)).comp x (f := fun y : ℝ × E3 => flat y.2) hs
  have h3 : ContDiffAt ℝ ∞ (fun y : ℝ × E3 => fderiv ℝ Ψ (flat y.2) e₃) x :=
    ((((hΨ.contDiffAt (isOpen_box.mem_nhds hf))).fderiv_right le_rfl).comp x
      (f := fun y : ℝ × E3 => flat y.2) hs).clm_apply contDiffAt_const
  exact h2.add (((contDiffAt_const.sub contDiffAt_fst).smul (h1.sub h2)).add
    (contDiffAt_fst.smul
      (((contDiff_euclidean.1 contDiff_id (2 : Fin 3)).comp contDiff_snd).contDiffAt.smul h3)))

/-- In the plane all the coordinates have one differential. -/
private lemma hasFDerivAt_slab (hΨ : ContDiffOn ℝ ∞ Ψ box) (u : ℝ) {p : E3} (hp : p ∈ box)
    (h : p 2 = 0) : HasFDerivAt (uncurry (slab Ψ))
      ((fderiv ℝ Ψ p).comp (ContinuousLinearMap.snd ℝ ℝ E3)) (u, p) := by
  have hf : flat p = p := flat_of_eq_zero h
  have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ p) p :=
    ((hΨ.contDiffAt (isOpen_box.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hF := (contDiff_flat.differentiable (by simp) p).hasFDerivAt
  have h1 := hΨd.comp (u, p) (f := Prod.snd) hasFDerivAt_snd
  have h2 := (hf.symm ▸ hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ p) (flat p)).comp (u, p)
    (f := fun y : ℝ × E3 => flat y.2) (hF.comp (u, p) (f := Prod.snd) hasFDerivAt_snd)
  have hD : DifferentiableAt ℝ (fun y : ℝ × E3 => fderiv ℝ Ψ (flat y.2) e₃) (u, p) :=
    ((((hΨ.contDiffAt (isOpen_box.mem_nhds (show flat p ∈ box by rwa [hf]))).fderiv_right
      (m := ∞) le_rfl).comp (u, p) (f := fun y : ℝ × E3 => flat y.2)
        (contDiff_flat.comp contDiff_snd).contDiffAt).clm_apply contDiffAt_const).differentiableAt
          (by simp)
  have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp (u, p)
    (f := Prod.snd) hasFDerivAt_snd).smul hD.hasFDerivAt
  have hfst : HasFDerivAt (fun y : ℝ × E3 => y.1) (ContinuousLinearMap.fst ℝ ℝ E3) (u, p) :=
    hasFDerivAt_fst
  have hall := h2.add (((hfst.const_sub 1).smul (h1.sub h2)).add (hfst.smul h3))
  refine hall.congr_fderiv (ContinuousLinearMap.ext fun ⟨a, v⟩ => ?_)
  have hv : fderiv ℝ flat p v = flat v := by
    have hl : HasDerivAt (fun t : ℝ => flat (p + t • v)) (flat v) 0 := by
      have e : (fun t : ℝ => flat (p + t • v)) = fun t => flat p + t • flat v := by
        funext t; ext i; fin_cases i <;> simp [flat]
      rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (flat v)).const_add (flat p)
    exact (hl.unique ((hF.congr_fderiv rfl).comp_hasDerivAt_of_eq (0 : ℝ)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p) (by simp))).symm
  have key : fderiv ℝ Ψ p v = fderiv ℝ Ψ p (flat v) + v 2 • fderiv ℝ Ψ p e₃ := by
    rw [← map_smul, ← map_add, flat_add_smul]
  simp [hv, h, hf, key]
  module

/-- Within `η` of the plane the coordinates in between are embeddings into the image of the box,
and meet a point of the plane only there. -/
private def IsThin (Ψ : E3 → E3) (η : ℝ) : Prop :=
  ∀ u ∈ Icc (0 : ℝ) 1,
    (InjOn (slab Ψ u) {p | flat p ∈ wide ∧ |p 2| ≤ η}) ∧
    (∀ p, flat p ∈ wide → |p 2| ≤ η → ContDiffAt ℝ ∞ (uncurry (slab Ψ)) (u, p) ∧
      Injective (fderiv ℝ (slab Ψ u) p)) ∧
    ∀ p, flat p ∈ narrow → |p 2| ≤ η → slab Ψ u p ∈ Ψ '' box ∧
      ∀ q ∈ box, q 2 = 0 → Ψ q = slab Ψ u p → p = q

/-- The coordinates in between are embeddings near the plane. -/
private lemma exists_slab (hΨ : ContDiffOn ℝ ∞ Ψ box) (hinj : InjOn Ψ box)
    (hd : ∀ q ∈ box, Injective (fderiv ℝ Ψ q)) :
    ∃ η > 0, IsThin Ψ η := by
  let F : ℝ × E3 → ℝ × E3 := fun y => (y.1, uncurry (slab Ψ) y)
  set s : Set (ℝ × E3) := Icc (0 : ℝ) 1 ×ˢ wide
  have hs : IsCompact s := isCompact_Icc.prod isCompact_wide
  have hsm : ∀ x ∈ s, x.2 ∈ box ∧ flat x.2 ∈ box := fun x hx =>
    ⟨wide_subset_box hx.2, (flat_of_eq_zero hx.2.2.2.2).symm ▸ wide_subset_box hx.2⟩
  have hFs : ∀ x ∈ s, ContDiffAt ℝ ∞ F x := fun x hx =>
    contDiffAt_fst.prodMk (contDiffAt_slab hΨ (hsm x hx).1 (hsm x hx).2)
  have hFd : ∀ x ∈ s, Injective (fderiv ℝ F x) := fun x hx => by
    obtain ⟨u, p⟩ := x
    rw [((hasFDerivAt_fst (𝕜 := ℝ) (p := (u, p))).prodMk
      (hasFDerivAt_slab hΨ u (hsm _ hx).1 hx.2.2.2.2)).fderiv]
    intro a b e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext (by simpa using e1) (hd p (hsm _ hx).1 (by simpa using e2))
  obtain ⟨T, hT, hTinj⟩ : ∃ T ∈ 𝓝ˢ s, InjOn F T := by
    refine InjOn.exists_mem_nhdsSet (fun x hx y hy e => ?_) hs
      (fun x hx => (hFs x hx).continuousAt) fun x hx => ?_
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      simp only [F, uncurry, slab_of_eq_zero Ψ _ hx.2.2.2.2, slab_of_eq_zero Ψ _ hy.2.2.2.2]
        at e1 e2
      exact Prod.ext e1 (hinj (hsm x hx).1 (hsm y hy).1 e2)
    · obtain ⟨G, -, hG⟩ := exists_contDiffAt_leftInverse (hFs x hx) (hFd x hx)
      exact ⟨_, hG, fun a ha b hb e => ha.symm.trans ((congrArg G e).trans hb)⟩
  have hline : ∀ x : ℝ × E3, Tendsto (fun w : ℝ × ℝ × E3 => (w.2.1, w.2.2 + w.1 • e₃))
      (𝓝 (0, x)) (𝓝 x) := fun x =>
    (by fun_prop : Continuous fun w : ℝ × ℝ × E3 => (w.2.1, w.2.2 + w.1 • e₃)).tendsto' _ _
      (by simp)
  have hA : ∀ᶠ z in 𝓝 (0 : ℝ), ∀ x ∈ s, (x.1, x.2 + z • e₃) ∈ T ∧
      ContDiffAt ℝ ∞ (uncurry (slab Ψ)) (x.1, x.2 + z • e₃) ∧
      Injective (fderiv ℝ F (x.1, x.2 + z • e₃)) := by
    refine hs.eventually_forall_of_forall_eventually fun x hx => (hline x).eventually
      (p := fun y => y ∈ T ∧ ContDiffAt ℝ ∞ (uncurry (slab Ψ)) y ∧ Injective (fderiv ℝ F y)) ?_
    have h1 : T ∈ 𝓝 x := mem_nhdsSet_iff_forall.1 hT x hx
    have h2 : ∀ᶠ y : ℝ × E3 in 𝓝 x, y.2 ∈ box ∧ flat y.2 ∈ box :=
      (continuousAt_snd.eventually (isOpen_box.eventually_mem (hsm x hx).1)).and
        ((contDiff_flat.continuous.comp continuous_snd).continuousAt.eventually
          (isOpen_box.eventually_mem (hsm x hx).2))
    have h3 : ∀ᶠ y in 𝓝 x, Injective (fderiv ℝ F y) :=
      ((hFs x hx).fderiv_right (m := ∞) le_rfl).continuousAt.eventually
        (ContinuousLinearMap.isOpen_injective.mem_nhds (hFd x hx))
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    exact ⟨hy1, contDiffAt_slab hΨ hy2.1 hy2.2, hy3⟩
  have hB : ∀ᶠ z in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ narrow,
      ∃ q ∈ box, Ψ q = slab Ψ x.1 (x.2 + z • e₃) ∧
        |q 0 - x.2 0| ≤ 1 / 10 ∧ |q 1 - x.2 1| ≤ 1 / 10 := by
    refine (isCompact_Icc.prod isCompact_narrow).eventually_forall_of_forall_eventually
      fun x hx => ?_
    have hxs : x ∈ s := ⟨hx.1, narrow_subset_wide hx.2⟩
    have hp := (hsm x hxs).1
    have hU : Ψ '' (box ∩ Metric.ball x.2 (1 / 20)) ∈ 𝓝 (uncurry (slab Ψ) x) := by
      rw [show uncurry (slab Ψ) x = Ψ x.2 from slab_of_eq_zero Ψ _ hx.2.2.2.2,
        ← map_nhds_of_injective_fderiv (hΨ.contDiffAt (isOpen_box.mem_nhds hp)) (hd _ hp)]
      exact image_mem_map (inter_mem (isOpen_box.mem_nhds hp)
        (Metric.ball_mem_nhds _ (by norm_num)))
    filter_upwards [((contDiffAt_slab hΨ hp (hsm x hxs).2).continuousAt.tendsto.comp
        (hline x)).eventually hU,
      (continuousAt_snd.comp (continuousAt_snd (p := ((0 : ℝ), x)))).eventually
        (Metric.ball_mem_nhds x.2 (by norm_num : (0 : ℝ) < 1 / 20))] with w ⟨q, ⟨hq, hq'⟩, e⟩ hw
    have hi : ∀ i, |q i - w.2.2 i| ≤ 1 / 10 := fun i => by
      have := PiLp.norm_apply_le (q - w.2.2) i
      rw [Metric.mem_ball] at hq'
      replace hw : dist w.2.2 x.2 < 1 / 20 := hw
      have h2 := dist_triangle_right q w.2.2 x.2
      rw [dist_eq_norm] at h2
      simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
      linarith
    exact ⟨q, hq, e, hi 0, hi 1⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hA.and hB)
  refine ⟨η / 2, half_pos hη, fun u hu => ?_⟩
  have hz : ∀ p : E3, |p 2| ≤ η / 2 → dist (p 2) 0 < η := fun p hp => by
    rw [Real.dist_eq, sub_zero]; linarith
  have hA' : ∀ p, flat p ∈ wide → |p 2| ≤ η / 2 → ((u, p) ∈ T ∧
      ContDiffAt ℝ ∞ (uncurry (slab Ψ)) (u, p) ∧ Injective (fderiv ℝ F (u, p))) := fun p h1 h2 => by
    simpa [flat_add_smul] using (hball (hz p h2)).1 (u, flat p) ⟨hu, h1⟩
  have hinj' : InjOn (slab Ψ u) {p | flat p ∈ wide ∧ |p 2| ≤ η / 2} := fun p hp p' hp' e =>
    (Prod.ext_iff.1 (hTinj (hA' p hp.1 hp.2).1 (hA' p' hp'.1 hp'.2).1 (Prod.ext rfl e))).2
  refine ⟨hinj', fun p h1 h2 => ?_, fun p h1 h2 => ?_⟩
  · obtain ⟨-, hs', hFi⟩ := hA' p h1 h2
    refine ⟨hs', fun a b e => ?_⟩
    have hd1 : fderiv ℝ F (u, p) = (ContinuousLinearMap.fst ℝ ℝ E3).prod
        (fderiv ℝ (uncurry (slab Ψ)) (u, p)) :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (u, p))).prodMk
        (hs'.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hd2 : ∀ v, fderiv ℝ (slab Ψ u) p v = fderiv ℝ (uncurry (slab Ψ)) (u, p) (0, v) := fun v =>
      DFunLike.congr_fun ((hs'.differentiableAt (by simp)).hasFDerivAt.comp p
        (hasFDerivAt_prodMk_right u p)).fderiv v
    exact (Prod.ext_iff.1 (hFi (a₁ := ((0 : ℝ), a)) (a₂ := ((0 : ℝ), b))
      (by simp [hd1, ← hd2, e]))).2
  · obtain ⟨q, hq, e, e0, e1⟩ :=
      (hball (hz p h2)).2 (u, flat p) ⟨hu, h1⟩
    rw [flat_add_smul] at e
    refine ⟨⟨q, hq, e⟩, fun q' hq' hq0 e' => ?_⟩
    obtain rfl := hinj hq' hq (e'.trans e.symm)
    have hwide : q' ∈ wide := by
      obtain ⟨a0, a1, a2, -⟩ := h1
      simp only [flat, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at a0 a1 a2 e0 e1
      obtain ⟨b0, b1⟩ := abs_le.1 e0
      obtain ⟨b2, b3⟩ := abs_le.1 e1
      obtain ⟨c0, c1⟩ := abs_le.1 a0
      obtain ⟨c2, c3⟩ := abs_le.1 a1
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
        by nlinarith [sq_nonneg (2 * q' 0 - p 0), sq_nonneg (2 * q' 1 - p 1)], hq0⟩
    refine hinj' ⟨narrow_subset_wide h1, h2⟩ ⟨by rwa [flat_of_eq_zero hq0], ?_⟩ ?_
    · rw [hq0, abs_zero]; positivity
    · rw [slab_of_eq_zero Ψ u hq0, e']

/-- The circle of radius `ρ` about the axis at depth `h`. -/
private def circleAt (ρ h t : ℝ) : E3 := !₂[ρ * cos (2 * π * t), ρ * sin (2 * π * t), -h]

private lemma contDiff_circleAt : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => circleAt x.1 x.2.1 x.2.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [circleAt] <;> fun_prop

private lemma circleAt_mem {ρ : ℝ} (hρ : ρ ∈ Icc (1 : ℝ) 2) (h t : ℝ) :
    flat (circleAt ρ h t) ∈ narrow := by
  have hc := sin_sq_add_cos_sq (2 * π * t)
  have h1 : |cos (2 * π * t)| ≤ 1 := abs_cos_le_one _
  have h2 : |sin (2 * π * t)| ≤ 1 := abs_sin_le_one _
  simp only [narrow, mem_ofPred_eq, flat, circleAt, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, abs_mul, abs_of_pos (show 0 < ρ by linarith [hρ.1])]
  refine ⟨by nlinarith [abs_nonneg (cos (2 * π * t)), hρ.2],
    by nlinarith [abs_nonneg (sin (2 * π * t)), hρ.2], ?_, trivial⟩
  rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  nlinarith [hρ.1]

private lemma circleAt_eq_imp {ρ h s t : ℝ} (hρ : 0 < ρ) (e : circleAt ρ h s = circleAt ρ h t) :
    ∃ k : ℤ, t = s + k := by
  have e0 : ρ * cos (2 * π * s) = ρ * cos (2 * π * t) := by
    simpa [circleAt] using congrArg (fun p : E3 => p 0) e
  have e1 : ρ * sin (2 * π * s) = ρ * sin (2 * π * t) := by
    simpa [circleAt] using congrArg (fun p : E3 => p 1) e
  have hang : ((2 * π * t : ℝ) : Real.Angle) = ((2 * π * s : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj (mul_left_cancel₀ hρ.ne' e0).symm (mul_left_cancel₀ hρ.ne' e1).symm
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  exact ⟨k, by nlinarith [Real.pi_pos]⟩

private lemma circleAt_periodic (ρ h : ℝ) : Periodic (circleAt ρ h) 1 := fun t => by
  simp [circleAt, mul_add, cos_add_two_pi, sin_add_two_pi]

private lemma hasDerivAt_circleAt (ρ h t : ℝ) :
    ∃ v : E3, HasDerivAt (circleAt ρ h) v t ∧ v 2 = 0 ∧ (0 < ρ → v ≠ 0) := by
  have hd : HasDerivAt (circleAt ρ h) (deriv (circleAt ρ h) t) t := ((contDiff_circleAt.comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable (by simp) t
      : DifferentiableAt ℝ (circleAt ρ h) t).hasDerivAt
  have hc : ∀ i, HasDerivAt (fun t => circleAt ρ h t i) (deriv (circleAt ρ h) t i) t := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
  refine ⟨_, hd, (hc 2).unique ?_, fun hρ h0 => ?_⟩
  · simpa [circleAt] using hasDerivAt_const t (-h)
  have hl := (hasDerivAt_id t).const_mul (2 * π)
  have e0 : deriv (circleAt ρ h) t 0 = ρ * (-sin (2 * π * t) * (2 * π * 1)) :=
    (hc 0).unique (by simpa [circleAt] using (hl.cos.const_mul ρ))
  have e1 : deriv (circleAt ρ h) t 1 = ρ * (cos (2 * π * t) * (2 * π * 1)) :=
    (hc 1).unique (by simpa [circleAt] using (hl.sin.const_mul ρ))
  rw [h0] at e0 e1
  simp [hρ.ne', Real.pi_ne_zero] at e0 e1
  have := sin_sq_add_cos_sq (2 * π * t)
  simp [e0, e1] at this

/-- The point of the detour over a height. -/
private def detourPoint (y : ℝ) : E3 := !₂[y, detour y, 0]

private lemma contDiff_detourPoint : ContDiff ℝ ∞ detourPoint := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simp [detourPoint]; exact contDiff_id
  · simpa [detourPoint] using contDiff_detour
  · simpa [detourPoint] using (contDiff_const (c := (0 : ℝ)))

private lemma detourPoint_mem_box {y : ℝ} (h : |y| < 400) : detourPoint y ∈ box :=
  detourLine_subset_box ⟨by simpa [detourPoint], by simp [detourPoint], by simp [detourPoint]⟩

private lemma linePoint_mem_box {y : ℝ} (h : |y| < 400) : (!₂[y, 3, 0] : E3) ∈ box :=
  ⟨by simpa, by simp; norm_num, by simp, by simp; nlinarith⟩

/-- The fields of the slid component: along the detour inside the image of the box. -/
private lemma exists_fitsAt_detour (hΨ : ContDiffOn ℝ ∞ Ψ box) (hinj : InjOn Ψ box)
    (hd : ∀ q ∈ box, Injective (fderiv ℝ Ψ q)) (L : SpatialFramedLink) (i : Fin L.numComponents)
    (hi : box ∩ Ψ ⁻¹' range (L.curve i) = box ∩ {q | q 1 = 3 ∧ q 2 = 0})
    (hiv : ∀ t, ∀ q ∈ box, Ψ q = L.curve i t → L.framing i t = fderiv ℝ Ψ q e₃) :
    ∃ c w : ℝ → E3,
      (∀ A : SpatialFramedLink, ∀ i' : Fin A.numComponents,
        (∀ k, k ≠ i' → ∀ s t, c s ≠ A.curve k t) → A.FitsAt i' c w) ∧
      (∀ t, L.curve i t ∉ Ψ '' box → c t = L.curve i t ∧ w t = L.framing i t) ∧
      ∀ t, ∀ q ∈ box, Ψ q = L.curve i t →
        c t = Ψ (detourPoint (q 0)) ∧ w t = fderiv ℝ Ψ (detourPoint (q 0)) e₃ := by
  classical
  let g : E3 → E3 := invFunOn Ψ box
  have hg : ∀ q ∈ box, g (Ψ q) = q := fun q hq => hinj.leftInvOn_invFunOn hq
  let c : ℝ → E3 := fun t =>
    if L.curve i t ∈ Ψ '' box then Ψ (detourPoint (g (L.curve i t) 0)) else L.curve i t
  let w : ℝ → E3 := fun t => if L.curve i t ∈ Ψ '' box then
    fderiv ℝ Ψ (detourPoint (g (L.curve i t) 0)) e₃ else L.framing i t
  have hlineq : ∀ {t q}, q ∈ box → Ψ q = L.curve i t → q = !₂[q 0, 3, 0] := fun {t q} hq e => by
    have h : q ∈ box ∩ {q | q 1 = 3 ∧ q 2 = 0} := hi ▸ ⟨hq, t, e.symm⟩
    ext k; fin_cases k <;> simp [h.2.1, h.2.2]
  have hin : ∀ t, ∀ q ∈ box, Ψ q = L.curve i t →
      c t = Ψ (detourPoint (q 0)) ∧ w t = fderiv ℝ Ψ (detourPoint (q 0)) e₃ := fun t q hq e => by
    have hm : L.curve i t ∈ Ψ '' box := ⟨q, hq, e⟩
    simp only [c, w, if_pos hm, ← e, hg q hq, and_self]
  have hout : ∀ t, L.curve i t ∉ Ψ '' box → c t = L.curve i t ∧ w t = L.framing i t :=
    fun t ht => ⟨if_neg ht, if_neg ht⟩
  refine ⟨c, w, fun A i' hA => ?_, hout, hin⟩
  set M : Set E3 := Ψ '' ((fun y : ℝ => (!₂[y, 3, 0] : E3)) '' Icc (-2) 2)
  have hMb : ∀ y ∈ Icc (-2 : ℝ) 2, |y| < 400 := fun y hy => by
    rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have hM : IsClosed M := by
    refine (IsCompact.image_of_continuousOn (isCompact_Icc.image (by fun_prop))
      (hΨ.continuousOn.mono ?_)).isClosed
    rintro _ ⟨y, hy, rfl⟩
    exact linePoint_mem_box (hMb y hy)
  -- away from the middle of the line nothing changes
  have hsame : ∀ t, L.curve i t ∉ M → c t = L.curve i t ∧ w t = L.framing i t := fun t ht => by
    by_cases h : L.curve i t ∈ Ψ '' box
    · obtain ⟨q, hq, e⟩ := h
      have hq' := hlineq hq e
      have hy : 39 / 20 ≤ |q 0| := by
        by_contra hy
        exact ht ⟨q, ⟨q 0, abs_le.1 (by linarith), hq'.symm⟩, e⟩
      have hp : detourPoint (q 0) = q := by rw [hq', detourPoint]; simp [detour_of_le hy]
      rw [(hin t q hq e).1, (hin t q hq e).2, hp, hiv t q hq e]
      exact ⟨e, rfl⟩
    · exact hout t h
  have hMin : ∀ t, L.curve i t ∈ M → L.curve i t ∈ Ψ '' box := fun t ⟨q, ⟨y, hy, hy'⟩, e⟩ =>
    ⟨q, hy' ▸ linePoint_mem_box (hMb y hy), e⟩
  -- inside, the height moves smoothly along the line
  have hloc : ∀ t, L.curve i t ∈ Ψ '' box → ∃ y : ℝ → ℝ, ContDiffAt ℝ ∞ y t ∧
      deriv y t ≠ 0 ∧ ∀ᶠ s in 𝓝 t, |y s| < 400 ∧
        c s = Ψ (detourPoint (y s)) ∧ w s = fderiv ℝ Ψ (detourPoint (y s)) e₃ :=
      fun t ⟨q, hq, e⟩ => by
    have hΨq := hΨ.contDiffAt (isOpen_box.mem_nhds hq)
    obtain ⟨G, hG, hGΨ⟩ := exists_contDiffAt_leftInverse hΨq (hd q hq)
    let y : ℝ → ℝ := fun s => G (L.curve i s) 0
    have hys : ContDiffAt ℝ ∞ y t :=
      (contDiff_euclidean.1 contDiff_id (0 : Fin 3)).contDiffAt.comp t
      ((e ▸ hG : ContDiffAt ℝ ∞ G (L.curve i t)).comp t (L.smooth i).contDiffAt)
    have hnear : ∀ᶠ s in 𝓝 t, ∃ q' ∈ box, Ψ q' = L.curve i s ∧ G (Ψ q') = q' := by
      refine (L.smooth i).continuous.continuousAt.eventually (?_ : ∀ᶠ p in 𝓝 (L.curve i t),
        ∃ q' ∈ box, Ψ q' = p ∧ G (Ψ q') = q')
      rw [← e, ← map_nhds_of_injective_fderiv hΨq (hd q hq)]
      exact eventually_map.2 (((isOpen_box.eventually_mem hq).and hGΨ).mono
        fun q' h => ⟨q', h.1, rfl, h.2⟩)
    refine ⟨y, hys, fun h0 => ?_, hnear.mono fun s ⟨q', hq', e', hG'⟩ => ?_⟩
    · have hev : L.curve i =ᶠ[𝓝 t] fun s => Ψ !₂[y s, 3, 0] :=
          hnear.mono fun s ⟨q', hq', e', hG'⟩ => by
        have hy : y s = q' 0 := by simp only [y, ← e', hG']
        simp only [hy, ← hlineq hq' e', e']
      have hyd := (hys.differentiableAt (by simp)).hasDerivAt
      rw [h0] at hyd
      have hγ : HasDerivAt (fun s => (!₂[y s, 3, 0] : E3)) 0 t := by
        have e : (fun s => (!₂[y s, 3, 0] : E3)) =
            fun s => y s • EuclideanSpace.single 0 1 + !₂[0, 3, 0] := by
          funext s; ext k; fin_cases k <;> simp
        rw [e]
        simpa using (hyd.smul_const (EuclideanSpace.single 0 1 : E3)).add_const !₂[0, 3, 0]
      have hq'' : (!₂[y t, 3, 0] : E3) = q := by
        have hy : y t = q 0 := by
          simp only [y, ← e, hGΨ.self_of_nhds]
        rw [hy, ← hlineq hq e]
      have hc := ((hq''.symm ▸ (hΨq.differentiableAt (by simp)).hasFDerivAt :
        HasFDerivAt Ψ (fderiv ℝ Ψ q) !₂[y t, 3, 0])).comp_hasDerivAt t hγ
      exact L.deriv_ne_zero i t ((hev.deriv_eq).trans (hc.deriv.trans (map_zero _)))
    · have hy : y s = q' 0 := by simp only [y, ← e', hG']
      rw [hy]
      exact ⟨hq'.1, hin s q' hq' e'⟩
  have hsmooth : ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ w := by
    constructor <;> refine contDiff_iff_contDiffAt.2 fun t => ?_ <;>
      by_cases ht : L.curve i t ∈ M
    rotate_left
    · exact (L.smooth i).contDiffAt.congr_of_eventuallyEq
        (((L.smooth i).continuous.continuousAt.eventually
          (hM.isOpen_compl.eventually_mem ht)).mono fun s hs => (hsame s hs).1)
    rotate_left
    · exact (L.isFraming i).smooth.contDiffAt.congr_of_eventuallyEq
        (((L.smooth i).continuous.continuousAt.eventually
          (hM.isOpen_compl.eventually_mem ht)).mono fun s hs => (hsame s hs).2)
    all_goals
      obtain ⟨y, hy, -, hev⟩ := hloc t (hMin t ht)
      have hb := detourPoint_mem_box hev.self_of_nhds.1
      have hΨb := hΨ.contDiffAt (isOpen_box.mem_nhds hb)
      have hp := contDiff_detourPoint.contDiffAt.comp t hy
    · exact (hΨb.comp t hp).congr_of_eventuallyEq (hev.mono fun s hs => hs.2.1)
    · exact ((hΨb.fderiv_right (m := ∞) le_rfl).comp t hp |>.clm_apply contDiffAt_const
        ).congr_of_eventuallyEq (hev.mono fun s hs => hs.2.2)
  have hgen : ∀ t, deriv c t ≠ 0 ∧ ∀ r : ℝ, w t ≠ r • deriv c t := fun t => by
    by_cases ht : L.curve i t ∈ M
    · obtain ⟨y, hy, hy0, hev⟩ := hloc t (hMin t ht)
      have hb := detourPoint_mem_box hev.self_of_nhds.1
      set v := deriv (fun s => detourPoint (y s)) t
      have hpd : HasDerivAt (fun s => detourPoint (y s)) v t :=
        ((contDiff_detourPoint.contDiffAt.comp t hy).differentiableAt (by simp)).hasDerivAt
      have hcd : deriv c t = fderiv ℝ Ψ (detourPoint (y t)) v :=
        (EventuallyEq.deriv_eq (hev.mono fun s hs => hs.2.1)).trans
          (((hΨ.contDiffAt (isOpen_box.mem_nhds hb)).differentiableAt
            (by simp)).hasFDerivAt.comp_hasDerivAt t hpd).deriv
      have hv : ∀ k, HasDerivAt (fun s => detourPoint (y s) k) (v k) t := fun k =>
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hpd
      have hv2 : v 2 = 0 :=
        (hv 2).unique (by simpa [detourPoint] using hasDerivAt_const t (0 : ℝ))
      have hv0 : v 0 = deriv y t := (hv 0).unique
        (by simpa [detourPoint] using (hy.differentiableAt (by simp)).hasDerivAt)
      rw [hcd, hev.self_of_nhds.2.2]
      refine ⟨fun h => hy0 ?_, fun r h => ?_⟩
      · rw [← hv0, hd _ hb (h.trans (map_zero _).symm)]; rfl
      · rw [← map_smul] at h
        simpa [hv2] using congrArg (fun p : E3 => p 2) (hd _ hb h)
    · have hd' : deriv c t = deriv (L.curve i) t := EventuallyEq.deriv_eq
        (((L.smooth i).continuous.continuousAt.eventually
          (hM.isOpen_compl.eventually_mem ht)).mono fun s hs => (hsame s hs).1)
      rw [hd', (hsame t ht).2]
      exact ⟨L.deriv_ne_zero i t, (L.isFraming i).ne_smul_deriv t⟩
  refine
    { smooth := hsmooth.1
      periodic := fun t => by simp only [c, L.periodic i t]
      deriv_ne_zero := fun t => (hgen t).1
      eq_imp := fun s t e => ?_
      ne_curve := hA
      isFraming := ⟨hsmooth.2, fun t => by
        simp only [w, L.periodic i t, (L.isFraming i).periodic t], fun t => (hgen t).2⟩ }
  by_cases hs : L.curve i s ∈ Ψ '' box <;> by_cases ht : L.curve i t ∈ Ψ '' box
  · obtain ⟨q, hq, eq⟩ := hs
    obtain ⟨q', hq', eq'⟩ := ht
    rw [(hin s q hq eq).1, (hin t q' hq' eq').1] at e
    have h0 : q 0 = q' 0 := by
      simpa [detourPoint] using congrArg (fun p : E3 => p 0)
        (hinj (detourPoint_mem_box hq.1) (detourPoint_mem_box hq'.1) e)
    refine (L.eq_imp i i s t ?_).2
    rw [← eq, ← eq', hlineq hq eq, hlineq hq' eq', h0]
  · obtain ⟨q, hq, eq⟩ := hs
    rw [(hin s q hq eq).1, (hout t ht).1] at e
    exact absurd (e ▸ mem_image_of_mem Ψ (detourPoint_mem_box hq.1)) ht
  · obtain ⟨q, hq, eq⟩ := ht
    rw [(hin t q hq eq).1, (hout s hs).1] at e
    exact absurd (e.symm ▸ mem_image_of_mem Ψ (detourPoint_mem_box hq.1)) hs
  · rw [(hout s hs).1, (hout t ht).1] at e
    exact (L.eq_imp i i s t e).2

private lemma hasFDerivAt_slab_apply {u : ℝ} {p : E3}
    (hc : ContDiffAt ℝ ∞ (uncurry (slab Ψ)) (u, p)) :
    HasFDerivAt (slab Ψ u) ((fderiv ℝ (uncurry (slab Ψ)) (u, p)).comp
      (ContinuousLinearMap.inr ℝ ℝ E3)) p :=
  (hc.differentiableAt (by simp)).hasFDerivAt.comp p (hasFDerivAt_prodMk_right u p)

private lemma flat_circleAt (ρ z t : ℝ) : flat (circleAt ρ z t) = circleAt ρ 0 t := by
  simp [flat, circleAt]

variable {η : ℝ}

/-- How far the family of circles has come down: from `0` at `u = 0` to `1` from `u = 1 / 2` on. -/
private def sink (u : ℝ) : ℝ := smoothTransition (2 * u)

private lemma sink_mem (u : ℝ) : sink u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The circle at the time `u`: first lowered to the depth `η`, then widened to radius two. -/
private def sinkingCircle (η u t : ℝ) : E3 :=
  circleAt (1 + smoothTransition (2 * u - 1)) (η * sink u) t

/-- Its image in the coordinates in between. -/
private def lowered (Ψ : E3 → E3) (η u t : ℝ) : E3 := slab Ψ (sink u) (sinkingCircle η u t)

/-- The vertical framing of `lowered`. -/
private def loweredFraming (Ψ : E3 → E3) (η u t : ℝ) : E3 :=
  fderiv ℝ (slab Ψ (sink u)) (sinkingCircle η u t) e₃

private lemma sinkingCircle_mem (hη : 0 < η) (u t : ℝ) :
    flat (sinkingCircle η u t) ∈ narrow ∧ |sinkingCircle η u t 2| ≤ η := by
  refine ⟨circleAt_mem ⟨?_, ?_⟩ _ t, ?_⟩
  · linarith [smoothTransition.nonneg (2 * u - 1)]
  · linarith [smoothTransition.le_one (2 * u - 1)]
  · simp only [sinkingCircle, circleAt, PiLp.toLp_apply, Matrix.cons_val, abs_neg, abs_mul,
      abs_of_pos hη, abs_of_nonneg (sink_mem u).1]
    exact mul_le_of_le_one_right hη.le (sink_mem u).2

private lemma contDiff_lowered (hη : 0 < η) (hslab : IsThin Ψ η) :
    ContDiff ℝ ∞ (uncurry (lowered Ψ η)) ∧ ContDiff ℝ ∞ (uncurry (loweredFraming Ψ η)) := by
  have hat : ∀ x : ℝ × ℝ,
      ContDiffAt ℝ ∞ (uncurry (slab Ψ)) (sink x.1, sinkingCircle η x.1 x.2) := fun x =>
    ((hslab _ (sink_mem x.1)).2.1 _ (narrow_subset_wide (sinkingCircle_mem hη x.1 x.2).1)
      (sinkingCircle_mem hη x.1 x.2).2).1
  have hPc : ContDiff ℝ ∞ fun x : ℝ × ℝ => (sink x.1, sinkingCircle η x.1 x.2) :=
    (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_circleAt.comp ((contDiff_const.add (smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const))).prodMk ((contDiff_const.mul
          (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst))).prodMk contDiff_snd)))
  refine ⟨contDiff_iff_contDiffAt.2 fun x => (hat x).comp x
    (f := fun x : ℝ × ℝ => (sink x.1, sinkingCircle η x.1 x.2)) hPc.contDiffAt, ?_⟩
  rw [show uncurry (loweredFraming Ψ η) = fun x : ℝ × ℝ =>
      fderiv ℝ (uncurry (slab Ψ)) (sink x.1, sinkingCircle η x.1 x.2) ((0 : ℝ), e₃) from
    funext fun x => DFunLike.congr_fun (hasFDerivAt_slab_apply (hat x)).fderiv e₃]
  exact contDiff_iff_contDiffAt.2 fun x => (((hat x).fderiv_right (m := ∞) le_rfl).comp x
    (f := fun x : ℝ × ℝ => (sink x.1, sinkingCircle η x.1 x.2)) hPc.contDiffAt).clm_apply
      contDiffAt_const

/-- At every time the sinking circle is an embedded framed curve. -/
private lemma lowered_isCurve (hη : 0 < η) (hslab : IsThin Ψ η) (u : ℝ) :
    ContDiff ℝ ∞ (lowered Ψ η u) ∧ Periodic (lowered Ψ η u) 1 ∧
      (∀ t, deriv (lowered Ψ η u) t ≠ 0) ∧
      (∀ s t, lowered Ψ η u s = lowered Ψ η u t → ∃ k : ℤ, t = s + k) ∧
      IsFraming (lowered Ψ η u) (loweredFraming Ψ η u) := by
  have hρ : 0 < 1 + smoothTransition (2 * u - 1) := by
    linarith [smoothTransition.nonneg (2 * u - 1)]
  have hP : ∀ t, flat (sinkingCircle η u t) ∈ wide ∧ |sinkingCircle η u t 2| ≤ η := fun t =>
    ⟨narrow_subset_wide (sinkingCircle_mem hη u t).1, (sinkingCircle_mem hη u t).2⟩
  obtain ⟨hinjS, hat, -⟩ := hslab _ (sink_mem u)
  have hp : Periodic (sinkingCircle η u) 1 := circleAt_periodic _ _
  have hd' : ∀ t, ∃ v : E3, deriv (lowered Ψ η u) t =
      fderiv ℝ (slab Ψ (sink u)) (sinkingCircle η u t) v ∧ v 2 = 0 ∧ v ≠ 0 := fun t => by
    obtain ⟨v, hv, hv2, hv0⟩ :=
      hasDerivAt_circleAt (1 + smoothTransition (2 * u - 1)) (η * sink u) t
    have h1 : HasDerivAt (slab Ψ (sink u) ∘ sinkingCircle η u)
        (fderiv ℝ (slab Ψ (sink u)) (sinkingCircle η u t) v) t :=
      (hasFDerivAt_slab_apply (hat _ (hP t).1 (hP t).2).1).differentiableAt.hasFDerivAt
        |>.comp_hasDerivAt t hv
    exact ⟨v, h1.deriv, hv2, hv0 hρ⟩
  refine ⟨((contDiff_lowered hη hslab).1.comp (f := fun t : ℝ => (u, t))
      (contDiff_prodMk_right u) :),
    fun t => by simp only [lowered, hp t], fun t h0 => ?_,
    fun s t e => circleAt_eq_imp hρ (hinjS (hP s) (hP t) e),
    ((contDiff_lowered hη hslab).2.comp (f := fun t : ℝ => (u, t)) (contDiff_prodMk_right u) :),
    fun t => by simp only [loweredFraming, hp t], fun t x e => ?_⟩
  · obtain ⟨v, e, -, hv⟩ := hd' t
    exact hv ((hat _ (hP t).1 (hP t).2).2 ((e.symm.trans h0).trans (map_zero _).symm))
  · obtain ⟨v, e', hv, -⟩ := hd' t
    rw [e', loweredFraming, ← map_smul] at e
    simpa [hv] using congrArg (fun p : E3 => p 2) ((hat _ (hP t).1 (hP t).2).2 e)

private lemma lowered_mem (hη : 0 < η) (hslab : IsThin Ψ η) (u t : ℝ) :
    lowered Ψ η u t ∈ Ψ '' box :=
  ((hslab _ (sink_mem u)).2.2 _ (sinkingCircle_mem hη u t).1 (sinkingCircle_mem hη u t).2).1

/-- The sinking circle meets the plane only as the unit circle. -/
private lemma sq_add_sq_of_eq_lowered (hη : 0 < η) (hslab : IsThin Ψ η) {u t : ℝ} {q : E3}
    (hq : q ∈ box) (h2 : q 2 = 0) (e : Ψ q = lowered Ψ η u t) : q 0 ^ 2 + q 1 ^ 2 = 1 := by
  obtain rfl := ((hslab _ (sink_mem u)).2.2 _ (sinkingCircle_mem hη u t).1
    (sinkingCircle_mem hη u t).2).2 q hq h2 e
  have h3 : η * sink u = 0 := by simpa [sinkingCircle, circleAt] using h2
  have hu : 2 * u ≤ 0 := le_of_not_gt fun hu =>
    (mul_pos hη (smoothTransition.pos_of_pos hu)).ne' h3
  simp [sinkingCircle, circleAt,
    smoothTransition.zero_of_nonpos (by linarith : 2 * u - 1 ≤ 0)]

private lemma lowered_zero (Ψ : E3 → E3) (η : ℝ) :
    lowered Ψ η 0 = (fun t => Ψ (baseCircle t)) ∧
      loweredFraming Ψ η 0 = fun t => fderiv ℝ Ψ (baseCircle t) e₃ := by
  have hs : sink 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
  have hP : sinkingCircle η 0 = baseCircle := funext fun t => by
    simp [sinkingCircle, hs, circleAt, baseCircle, smoothTransition.zero_of_nonpos]
  exact ⟨funext fun t => by rw [lowered, hs, hP, slab_zero],
    funext fun t => by rw [loweredFraming, hs, hP, funext (slab_zero Ψ)]⟩

/-- At the end the parallel copies are the circles of radius two at the depths in between. -/
private lemma lowered_one (hη : 0 < η) (hslab : IsThin Ψ η) (t : ℝ) :
    loweredFraming Ψ η 1 t = fderiv ℝ Ψ (circleAt 2 0 t) e₃ ∧
      ∀ s, lowered Ψ η 1 t + s • loweredFraming Ψ η 1 t = slab Ψ 1 (circleAt 2 (η - s) t) := by
  have hs : sink 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
  have hP : sinkingCircle η 1 t = circleAt 2 η t := by
    rw [sinkingCircle, hs, mul_one, smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  have hat := ((hslab _ (sink_mem 1)).2.1 _ (narrow_subset_wide (sinkingCircle_mem hη 1 t).1)
    (sinkingCircle_mem hη 1 t).2).1
  rw [hs, hP] at hat
  have hl : HasDerivAt (fun z : ℝ => circleAt 2 η t + z • e₃) e₃ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₃).const_add (circleAt 2 η t)
  have h2 := (hasFDerivAt_slab_apply hat).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)
  have e : slab Ψ 1 ∘ (fun z : ℝ => circleAt 2 η t + z • e₃) = fun z => Ψ (circleAt 2 0 t) +
      (-η + z) • fderiv ℝ Ψ (circleAt 2 0 t) e₃ := funext fun z => by
    have e' : circleAt 2 η t + z • e₃ = circleAt 2 (η - z) t := by
      ext k; fin_cases k <;> simp [circleAt]; ring
    rw [comp_apply, e', slab_one, flat_circleAt]
    simp [circleAt]
    congr 2
    ring
  rw [e] at h2
  have hf : loweredFraming Ψ η 1 t = fderiv ℝ Ψ (circleAt 2 0 t) e₃ := by
    rw [loweredFraming, hs, hP]
    exact h2.unique (by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (-η)).smul_const
        (fderiv ℝ Ψ (circleAt 2 0 t) e₃)).const_add (Ψ (circleAt 2 0 t)))
  refine ⟨hf, fun s => ?_⟩
  rw [hf, lowered, hs, hP, slab_one, slab_one, flat_circleAt, flat_circleAt]
  simp [circleAt]
  module

/-- The chart of the band, in the coordinates linear in the height. -/
private def chart (Ψ : E3 → E3) (η : ℝ) (q : E3) : E3 := slab Ψ 1 (bandMap (η / 2) q)

private lemma bandMap_mem_thin (hη : 0 < η) (q : E3) :
    flat (bandMap (η / 2) q) ∈ narrow ∧ |bandMap (η / 2) q 2| ≤ η := by
  obtain ⟨h0, h1, h2, h3⟩ := bandMap_mem (δ := η / 2) q
  rw [abs_of_pos (half_pos hη)] at h2
  refine ⟨⟨?_, ?_, ?_, by simp [flat]⟩, h2.trans (half_le_self hη.le)⟩ <;> simp [flat]
  · linarith
  · linarith
  · linarith

private lemma chart_mem (hη : 0 < η) (hslab : IsThin Ψ η) (q : E3) :
    chart Ψ η q ∈ Ψ '' box :=
  ((hslab 1 (right_mem_Icc.2 zero_le_one)).2.2 _ (bandMap_mem_thin hη q).1
    (bandMap_mem_thin hη q).2).1

private lemma bandMap_eq_of_chart_eq (hη : 0 < η) (hslab : IsThin Ψ η) {q p : E3} (hp : p ∈ box)
    (h2 : p 2 = 0) (e : chart Ψ η q = Ψ p) : bandMap (η / 2) q = p :=
  ((hslab 1 (right_mem_Icc.2 zero_le_one)).2.2 _ (bandMap_mem_thin hη q).1
    (bandMap_mem_thin hη q).2).2 p hp h2 e.symm

private lemma chart_eq {q p : E3} (e : bandMap (η / 2) q = p) (h2 : p 2 = 0) :
    chart Ψ η q = Ψ p := by
  rw [chart, e, slab_of_eq_zero Ψ _ h2]

private lemma isBandChart_chart (hη : 0 < η) (hslab : IsThin Ψ η) :
    IsBandChart (chart Ψ η) := by
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hbm := bandMap_mem_thin (η := η) hη
  have hc : ∀ q, ContDiffAt ℝ ∞ (slab Ψ 1) (bandMap (η / 2) q) := fun q =>
    ((hslab 1 h01).2.1 _ (narrow_subset_wide (hbm q).1) (hbm q).2).1.comp (bandMap (η / 2) q)
      (f := fun p : E3 => ((1 : ℝ), p)) (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨contDiff_iff_contDiffAt.2 fun q => (hc q).comp q (contDiff_bandMap _).contDiffAt,
    fun a b e => injective_bandMap (half_pos hη).ne' ((hslab 1 h01).1
      ⟨narrow_subset_wide (hbm a).1, (hbm a).2⟩ ⟨narrow_subset_wide (hbm b).1, (hbm b).2⟩ e),
    fun q => ?_⟩
  unfold chart
  rw [fderiv_fun_comp q ((hc q).differentiableAt (by simp))
    ((contDiff_bandMap _).differentiable (by simp) q)]
  exact ((hslab 1 h01).2.1 _ (narrow_subset_wide (hbm q).1) (hbm q).2).2.comp
    (injective_fderiv_bandMap (half_pos hη).ne' q)

/-- Where the band is in the plane its vertical is a multiple of that of the coordinates. -/
private lemma fderiv_chart (hη : 0 < η) (hslab : IsThin Ψ η) {q p : E3}
    (e : bandMap (η / 2) q = p) (h2 : p 2 = 0) :
    fderiv ℝ (chart Ψ η) q e₃ = (η / 2) • fderiv ℝ Ψ p e₃ := by
  have hq2 : q 2 = 0 := by
    have := congrArg (fun x : E3 => x 2) e
    simp [bandMap, h2, hη.ne'] at this
    exact (squash_eq_zero one_pos).1 this
  have hl : HasDerivAt (fun z : ℝ => q + z • e₃) e₃ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₃).const_add q
  have h1 := ((isBandChart_chart hη hslab).smooth.differentiable
    (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)
  have e' : chart Ψ η ∘ (fun z : ℝ => q + z • e₃) = fun z =>
      Ψ p + ((η / 2) * squash 1 z) • fderiv ℝ Ψ p e₃ := funext fun z => by
    have hb : bandMap (η / 2) (q + z • e₃) = p + ((η / 2) * squash 1 z) • e₃ := by
      rw [← e]; ext k; fin_cases k <;> simp [bandMap, hq2, squash_zero]
    have hfl : flat (p + ((η / 2) * squash 1 z) • e₃) = p := by
      ext k; fin_cases k <;> simp [flat, h2]
    simp [chart, hb, slab_one, hfl, h2]
  rw [e'] at h1
  have hs : HasDerivAt (squash 1) 1 0 := by
    have hd := ((contDiff_squash one_pos).differentiable (by simp) 0).hasDerivAt
    have hid : HasDerivAt (fun u : ℝ => squash 1 u * √(1 + u ^ 2)) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun u => by
        simp only [squash, id]; rw [div_mul_cancel₀ _ (by positivity)])
    have hsqrt : DifferentiableAt ℝ (fun u : ℝ => √(1 + u ^ 2)) 0 :=
      (((differentiableAt_id).pow 2).const_add 1).sqrt (by simp)
    have := (hd.mul hsqrt.hasDerivAt).unique hid
    simp [squash_zero] at this
    rwa [this] at hd
  exact h1.unique (by
    simpa using ((hs.const_mul (η / 2)).smul_const (fderiv ℝ Ψ p e₃)).const_add (Ψ p))

private lemma exists_circleAt_eq {y w : ℝ} (hyw : y ^ 2 + w ^ 2 = 4) :
    ∃ t, circleAt 2 0 t = !₂[y, w, 0] := by
  set z : ℂ := ⟨y, w⟩
  have hz : ‖z‖ = 2 := by
    rw [Complex.norm_def, Complex.normSq_apply, show y * y + w * w = 2 ^ 2 by linarith,
      Real.sqrt_sq (by norm_num)]
  refine ⟨Complex.arg z / (2 * π), ?_⟩
  have e : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by field_simp
  simp only [circleAt, e, neg_zero]
  rw [← hz, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]

private lemma exists_of_eq_detour (hinj : InjOn Ψ box) {γ c : ℝ → E3}
    (hcout : ∀ t, γ t ∉ Ψ '' box → c t = γ t)
    (hcin : ∀ t, ∀ q ∈ box, Ψ q = γ t → c t = Ψ (detourPoint (q 0))) {t : ℝ} {q : E3}
    (hq : q ∈ box) (e : Ψ q = c t) :
    ∃ q' ∈ box, Ψ q' = γ t ∧ q = detourPoint (q' 0) := by
  by_cases h : γ t ∈ Ψ '' box
  · obtain ⟨q', hq', e'⟩ := h
    exact ⟨q', hq', e', hinj hq (detourPoint_mem_box hq'.1) (e.trans (hcin t q' hq' e'))⟩
  · exact absurd ⟨q, hq, e.trans (hcout t h)⟩ h

/-- Off the cube of the band the slid component consists of the line and the wide circle. -/
private lemma range_diff_chart {γ c : ℝ → E3}
    (hi : box ∩ Ψ ⁻¹' range γ = box ∩ {q | q 1 = 3 ∧ q 2 = 0})
    (hcout : ∀ t, γ t ∉ Ψ '' box → c t = γ t)
    (hcin : ∀ t, ∀ q ∈ box, Ψ q = γ t → c t = Ψ (detourPoint (q 0))) :
    range c \ chart Ψ η '' bandCube =
      (range γ ∪ range fun t => Ψ (circleAt 2 0 t)) \ chart Ψ η '' bandCube := by
  have hlineq : ∀ {t q}, q ∈ box → Ψ q = γ t → q 1 = 3 ∧ q 2 = 0 := fun {t q} hq e =>
    (hi ▸ ⟨hq, t, e.symm⟩ : q ∈ box ∩ {q | q 1 = 3 ∧ q 2 = 0}).2
  ext x
  refine ⟨fun ⟨⟨t, e⟩, hx⟩ => ⟨?_, hx⟩, fun ⟨hx', hx⟩ => ⟨?_, hx⟩⟩
  · subst e
    by_cases h : γ t ∈ Ψ '' box
    swap
    · exact Or.inl (hcout t h ▸ mem_range_self t)
    obtain ⟨q, hq, e⟩ := h
    obtain ⟨h1, h2⟩ := hlineq hq e
    rw [hcin t q hq e] at hx ⊢
    rcases lt_or_ge |q 0| (19 / 10) with hy | hy
    · obtain ⟨s, hs⟩ := exists_circleAt_eq (y := q 0) (w := detour (q 0)) (by
        rw [detour_eq_neg_sqrt hy.le, neg_sq, Real.sq_sqrt (by
          nlinarith [sq_abs (q 0), abs_nonneg (q 0)])]
        ring)
      exact Or.inr ⟨s, congrArg Ψ hs⟩
    rcases le_or_gt |q 0| 24 with hy' | hy'
    · obtain ⟨p, hp, hpe⟩ := exists_bandMap_eq_detour hy hy' (η / 2)
      exact absurd ⟨p, hp, chart_eq (p := detourPoint (q 0)) hpe (by simp [detourPoint])⟩ hx
    · refine Or.inl ⟨t, e.symm.trans (congrArg Ψ ?_)⟩
      ext k
      fin_cases k <;> simp [detourPoint, detour_of_le (by linarith : 39 / 20 ≤ |q 0|), h1, h2]
  · rcases hx' with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · by_cases h : γ t ∈ Ψ '' box
      swap
      · exact ⟨t, hcout t h⟩
      obtain ⟨q, hq, e⟩ := h
      obtain ⟨h1, h2⟩ := hlineq hq e
      have hq' : q = !₂[q 0, 3, 0] := by ext k; fin_cases k <;> simp [h1, h2]
      rcases le_or_gt |q 0| 24 with hy | hy
      · obtain ⟨p, hp, hpe⟩ := exists_bandMap_eq_line hy (η / 2)
        exact absurd ⟨p, hp, (chart_eq (hpe.trans hq'.symm) h2).trans e⟩ hx
      · refine ⟨t, ((hcin t q hq e).trans (congrArg Ψ ?_)).trans e⟩
        rw [hq', detourPoint]
        simp [detour_of_le (by linarith : 39 / 20 ≤ |q 0|)]
    · have hb : circleAt 2 0 t ∈ box := by
          have := circleAt_mem (ρ := 2) (by norm_num) 0 t
          rw [flat_circleAt] at this
          exact wide_subset_box (narrow_subset_wide this)
      show Ψ (circleAt 2 0 t) ∈ _
      set y := circleAt 2 0 t 0
      set v := circleAt 2 0 t 1
      have hp : circleAt 2 0 t = !₂[y, v, 0] := by
        ext k; fin_cases k <;> simp [y, v, circleAt]
      have hyv : y ^ 2 + v ^ 2 = 4 := by
        simp [y, v, circleAt]
        nlinarith [sin_sq_add_cos_sq (2 * π * t)]
      rcases circle_cases hyv (η / 2) with ⟨p, hp', hpe⟩ | ⟨hy, hv⟩
      · exact absurd ⟨p, hp', (chart_eq hpe (by simp)).trans (congrArg Ψ hp.symm)⟩ hx
      · have hy' : |y| < 400 := hy.trans (by norm_num)
        have : (!₂[y, 3, 0] : E3) ∈ box ∩ Ψ ⁻¹' range (γ) :=
          hi.symm ▸ ⟨linePoint_mem_box hy', by simp⟩
        obtain ⟨s, hs⟩ := this.2
        refine ⟨s, (hcin s _ this.1 hs.symm).trans (congrArg Ψ ?_)⟩
        rw [hp, hv]
        simp [detourPoint]

/-- The widened circle, lowered, and the detour are banded. -/
private lemma isBandedAlong_replace (hη : 0 < η) (hslab : IsThin Ψ η) (hinj : InjOn Ψ box)
    {A : SpatialFramedLink} {i j : Fin A.numComponents} (hij : i ≠ j)
    (hi : box ∩ Ψ ⁻¹' range (A.curve i) = box ∩ {q | q 1 = 3 ∧ q 2 = 0})
    (hiv : ∀ t, ∀ q ∈ box, Ψ q = A.curve i t → A.framing i t = fderiv ℝ Ψ q e₃)
    (hk : ∀ k, k ≠ i → k ≠ j → Disjoint (range (A.curve k)) (Ψ '' box))
    (hAj : ∀ t, A.framing j t = fderiv ℝ Ψ (circleAt 2 0 t) e₃ ∧
      ∀ s, A.pushOff j s t = slab Ψ 1 (circleAt 2 (η - s) t))
    {c w : ℝ → E3}
    (hcout : ∀ t, A.curve i t ∉ Ψ '' box → c t = A.curve i t ∧ w t = A.framing i t)
    (hcin : ∀ t, ∀ q ∈ box, Ψ q = A.curve i t →
      c t = Ψ (detourPoint (q 0)) ∧ w t = fderiv ℝ Ψ (detourPoint (q 0)) e₃)
    (hfB : A.FitsAt i c w) :
    A.IsBandedAlong (SpatialFramedLink.replace hfB) (Equiv.refl _) i j η (chart Ψ η) := by
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hco : ∀ t, A.curve i t ∉ Ψ '' box → c t = A.curve i t := fun t h => (hcout t h).1
  have hci : ∀ t, ∀ q ∈ box, Ψ q = A.curve i t → c t = Ψ (detourPoint (q 0)) := fun t q hq e =>
    (hcin t q hq e).1
  have hlineq : ∀ {t q}, q ∈ box → Ψ q = A.curve i t → q 1 = 3 ∧ q 2 = 0 := fun {t q} hq e =>
    (hi ▸ ⟨hq, t, e.symm⟩ : q ∈ box ∩ {q | q 1 = 3 ∧ q 2 = 0}).2
  have hBe : (SpatialFramedLink.replace hfB).curve (Equiv.refl (Fin A.numComponents) i) = c :=
    SpatialFramedLink.replace_curve_self hfB
  have hBf : (SpatialFramedLink.replace hfB).framing (Equiv.refl (Fin A.numComponents) i) = w :=
    SpatialFramedLink.replace_framing_self hfB
  have hedge : ∀ t, A.pushOff j η t = Ψ (circleAt 2 0 t) ∧ circleAt 2 0 t ∈ box := fun t => by
    have := circleAt_mem (ρ := 2) (by norm_num) 0 t
    rw [flat_circleAt] at this
    refine ⟨?_, wide_subset_box (narrow_subset_wide this)⟩
    rw [(hAj t).2, sub_self, slab_of_eq_zero Ψ _ (by simp [circleAt])]
  have hs2 : ∀ s ∈ Icc (0 : ℝ) η, ∀ t, circleAt 2 (η - s) t ∈
      {p : E3 | flat p ∈ wide ∧ |p 2| ≤ η} := fun s hs t => by
    refine ⟨narrow_subset_wide (circleAt_mem (by norm_num) _ t), ?_⟩
    simp only [circleAt, PiLp.toLp_apply, Matrix.cons_val, abs_neg]
    rw [abs_of_nonneg (sub_nonneg.2 hs.2)]
    linarith [hs.1]
  refine ⟨hij, ⟨hη, fun s hs t => ?_, fun s hs s' hs' t t' e => ?_, fun k hkj s hs t t' e => ?_⟩,
    (isBandChart_chart hη hslab).smooth, (isBandChart_chart hη hslab).injective,
    (isBandChart_chart hη hslab).deriv_injective,
    fun k hki => ⟨SpatialFramedLink.replace_curve_of_ne _ hki,
      SpatialFramedLink.replace_framing_of_ne _ hki⟩,
    fun k hki => ?_, ?_, ?_, fun s hs t q hq hq2 e => ?_, ?_, ?_, fun t q hq e => ?_,
    fun t q hq e => ?_, fun t q hq e => ?_, fun t s ht e => ?_, fun t s ht e => ?_⟩
  · obtain ⟨v, hv, hv2, hv0⟩ := hasDerivAt_circleAt 2 (η - s) t
    have hc := (hs2 s hs t)
    obtain ⟨hsm, hDi⟩ := (hslab 1 h01).2.1 _ hc.1 hc.2
    have hp := (hasFDerivAt_slab_apply hsm).differentiableAt.hasFDerivAt.comp_hasDerivAt t hv
    have e3 : A.framing j t = fderiv ℝ (slab Ψ 1) (circleAt 2 (η - s) t) e₃ := by
      have hl : HasDerivAt (fun z : ℝ => circleAt 2 (η - s) t + (z - s) • e₃) e₃ s := by
        simpa using (((hasDerivAt_id s).sub_const s).smul_const e₃).const_add
          (circleAt 2 (η - s) t)
      have h2 :=
        (hasFDerivAt_slab_apply hsm).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq s hl
          (by simp)
      have e' : slab Ψ 1 ∘ (fun z : ℝ => circleAt 2 (η - s) t + (z - s) • e₃) =
          fun z => A.curve j t + z • A.framing j t := funext fun z => by
        rw [show A.curve j t + z • A.framing j t = A.pushOff j z t from rfl, (hAj t).2,
          comp_apply]
        congr 1
        ext k; fin_cases k <;> simp [circleAt]
      rw [e'] at h2
      have h3 : HasDerivAt (fun z => A.curve j t + z • A.framing j t) (A.framing j t) s := by
        simpa using ((hasDerivAt_id s).smul_const (A.framing j t)).const_add (A.curve j t)
      exact h3.unique h2
    rw [show A.pushOff j s = slab Ψ 1 ∘ circleAt 2 (η - s) from funext fun t => (hAj t).2 s,
      hp.deriv, e3, LinearIndependent.pair_iff]
    intro a b hab
    rw [← map_smul, ← map_smul, ← map_add, ← map_zero (fderiv ℝ (slab Ψ 1) _)] at hab
    have h0 := hDi hab
    have hb : b = 0 := by simpa [hv2] using congrArg (fun p : E3 => p 2) h0
    rw [hb, zero_smul, add_zero] at h0
    exact ⟨(smul_eq_zero.1 h0).resolve_right (hv0 (by norm_num)), hb⟩
  · rw [(hAj t).2, (hAj t').2] at e
    have h := (hslab 1 h01).1 (hs2 s hs t) (hs2 s' hs' t') e
    have h2 : s = s' := by
      simpa [circleAt] using congrArg (fun p : E3 => p 2) h
    subst h2
    exact ⟨rfl, circleAt_eq_imp (by norm_num) h⟩
  · rw [(hAj t).2] at e
    have hmem := (hslab 1 h01).2.2 (circleAt 2 (η - s) t)
      (circleAt_mem (by norm_num) _ t) (hs2 s hs t).2
    rcases eq_or_ne k i with rfl | hki
    · obtain ⟨q, hq, hqe⟩ := hmem.1
      obtain ⟨h1, h2⟩ := hlineq hq (hqe.trans e)
      have := congrArg (fun p : E3 => p 1) (hmem.2 q hq h2 hqe)
      simp [circleAt, h1] at this
      linarith [sin_le_one (2 * π * t)]
    · exact disjoint_left.1 (hk k hki hkj) (mem_range_self t') (e ▸ hmem.1)
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨q, -, e⟩
    rcases eq_or_ne k j with rfl | hkj
    · rw [show A.curve k t = A.pushOff k 0 t by simp [SpatialFramedLink.pushOff],
        (hAj t).2] at e
      have h := (hslab 1 h01).1 ⟨narrow_subset_wide (bandMap_mem_thin hη q).1,
        (bandMap_mem_thin hη q).2⟩
        (hs2 0 (left_mem_Icc.2 hη.le) t) e
      have h2 : bandMap (η / 2) q 2 = -η := by simpa [circleAt] using congrArg (fun p : E3 => p 2) h
      have := (bandMap_mem (δ := η / 2) q).2.2.1
      rw [h2, abs_neg, abs_of_pos hη, abs_of_pos (half_pos hη)] at this
      linarith
    · exact disjoint_left.1 (hk k hki hkj) (mem_range_self t)
        (e ▸ (chart_mem hη hslab q))
  · ext q
    refine ⟨fun ⟨⟨t, e⟩, hq⟩ => ?_, fun hq => ?_⟩
    · obtain ⟨p, hp, hpe⟩ := chart_mem hη hslab q
      obtain ⟨h1, h2⟩ := hlineq (t := t) hp (hpe.trans e.symm)
      have := bandMap_eq_of_chart_eq hη hslab hp h2 hpe.symm
      exact (bandMap_line_iff (half_pos hη).ne' hq).1 (by rw [this]; exact ⟨h1, h2⟩)
    · have hc : q ∈ bandCube := fun k => by
        fin_cases k <;> simp [hq.1, hq.2.1, hq.2.2]
      obtain ⟨h1, h2⟩ := (bandMap_line_iff (half_pos hη).ne' hc).2 hq
      refine ⟨?_, hc⟩
      have hb : bandMap (η / 2) q ∈ box := wide_subset_box
        (flat_of_eq_zero h2 ▸ narrow_subset_wide (bandMap_mem_thin hη q).1)
      have : bandMap (η / 2) q ∈ box ∩ Ψ ⁻¹' range (A.curve i) := hi.symm ▸ ⟨hb, h1, h2⟩
      show chart Ψ η q ∈ range (A.curve i)
      rw [chart_eq rfl h2]
      exact this.2
  · ext q
    refine ⟨fun ⟨⟨t, e⟩, hq⟩ => ?_, fun hq => ?_⟩
    · rw [(hedge t).1] at e
      have h := bandMap_eq_of_chart_eq hη hslab (hedge t).2 (by simp [circleAt]) e.symm
      refine (bandMap_circle_iff (half_pos hη).ne' hq).1 ?_
      rw [h]
      constructor <;> simp [circleAt]
      nlinarith [sin_sq_add_cos_sq (2 * π * t)]
    · have hc : q ∈ bandCube := fun k => by
        fin_cases k <;> simp [hq.1, hq.2.1, hq.2.2]
      obtain ⟨h1, h2⟩ := (bandMap_circle_iff (half_pos hη).ne' hc).2 hq
      obtain ⟨t, ht⟩ := exists_circleAt_eq h1
      refine ⟨⟨t, ?_⟩, hc⟩
      rw [(hedge t).1, ht]
      refine (chart_eq ?_ (by simp)).symm
      ext k; fin_cases k <;> simp [h2]
  · rw [(hAj t).2] at e
    have h := (hslab 1 h01).1 ⟨narrow_subset_wide (bandMap_mem_thin hη q).1,
        (bandMap_mem_thin hη q).2⟩
      (hs2 s (Ico_subset_Icc_self hs) t) e
    have : bandMap (η / 2) q 2 = -(η - s) := by
      simpa [circleAt] using congrArg (fun p : E3 => p 2) h
    simp [bandMap, hq2, squash_zero] at this
    linarith [hs.2]
  · refine (congrArg (fun f => range f \ _) hBe).trans ?_
    rw [funext fun t => (hedge t).1]
    exact range_diff_chart hi (fun t h => (hcout t h).1) fun t q hq e => (hcin t q hq e).1
  · rintro q ⟨⟨t, e⟩, -⟩
    replace e : c t = chart Ψ η q := (congrFun hBe t).symm.trans e
    obtain ⟨p, hp, hpe⟩ := chart_mem hη hslab q
    obtain ⟨q', -, -, rfl⟩ := exists_of_eq_detour hinj hco hci (t := t) hp (hpe.trans e.symm)
    exact ne_zero_of_bandMap_eq_detour (half_pos hη).ne'
      (bandMap_eq_of_chart_eq hη hslab hp (by simp) hpe.symm)
  · obtain ⟨p, hp, hpe⟩ := chart_mem hη hslab q
    obtain ⟨-, h2⟩ := hlineq hp (hpe.trans e)
    refine ⟨(η / 2)⁻¹, inv_pos.2 (half_pos hη), ?_⟩
    rw [hiv t p hp (hpe.trans e),
      fderiv_chart hη hslab (bandMap_eq_of_chart_eq hη hslab hp h2 hpe.symm) h2,
      inv_smul_smul₀ (half_pos hη).ne']
  · rw [(hedge t).1] at e
    refine ⟨(η / 2)⁻¹, inv_pos.2 (half_pos hη), ?_⟩
    rw [(hAj t).1, fderiv_chart hη hslab
      (bandMap_eq_of_chart_eq hη hslab (hedge t).2 (by simp [circleAt]) e)
      (by simp [circleAt]), inv_smul_smul₀ (half_pos hη).ne']
  · replace e := e.trans (congrFun hBe t)
    obtain ⟨p, hp, hpe⟩ := chart_mem hη hslab q
    obtain ⟨q', hq', hqe', rfl⟩ := exists_of_eq_detour hinj hco hci hp (hpe.trans e)
    refine ⟨(η / 2)⁻¹, inv_pos.2 (half_pos hη), (congrFun hBf t).trans ?_⟩
    rw [(hcin t q' hq' hqe').2, fderiv_chart hη hslab
      (bandMap_eq_of_chart_eq hη hslab hp (by simp [detourPoint]) hpe.symm)
      (by simp [detourPoint]), inv_smul_smul₀ (half_pos hη).ne']
  · replace e := (congrFun hBe t).symm.trans e
    refine ⟨1, one_pos, (congrFun hBf t).trans ?_⟩
    rw [one_smul]
    by_cases h : A.curve i t ∈ Ψ '' box
    · obtain ⟨q, hq, eq⟩ := h
      rw [(hcin t q hq eq).1] at e
      rw [(hcin t q hq eq).2, hiv s _ (detourPoint_mem_box hq.1) e]
    · rw [(hcout t h).1] at e
      obtain ⟨-, k, hk'⟩ := A.eq_imp i i t s e
      rw [(hcout t h).2, hk']
      simpa using ((A.isFraming i).periodic.int_mul k t).symm
  · replace e := ((congrFun hBe t).symm.trans e).trans (hedge s).1
    refine ⟨1, one_pos, (congrFun hBf t).trans ?_⟩
    rw [one_smul, (hAj s).1]
    obtain ⟨q', hq', hqe', he⟩ := exists_of_eq_detour hinj hco hci (hedge s).2 e.symm
    rw [(hcin t q' hq' hqe').2, he]

/-- A line beside a circle, both framed vertically in coordinates, is slid over the circle onto
the detour; the circle keeps its place, and its framing number is added with twice the linking
number. -/
theorem exists_isHandleSlide {L : SpatialFramedLink} {i j : Fin L.numComponents} (hij : i ≠ j)
    {Ψ : E3 → E3} (hΨ : ContDiffOn ℝ ∞ Ψ box) (hinj : InjOn Ψ box)
    (hd : ∀ q ∈ box, Injective (fderiv ℝ Ψ q))
    (hj : L.curve j = fun t => Ψ (baseCircle t))
    (hjv : L.framing j = fun t => fderiv ℝ Ψ (baseCircle t) (EuclideanSpace.single 2 1))
    (hi : box ∩ Ψ ⁻¹' range (L.curve i) = box ∩ {q | q 1 = 3 ∧ q 2 = 0})
    (hiv : ∀ t, ∀ q ∈ box, Ψ q = L.curve i t →
      L.framing i t = fderiv ℝ Ψ q (EuclideanSpace.single 2 1))
    (hk : ∀ k, k ≠ i → k ≠ j → Disjoint (range (L.curve k)) (Ψ '' box)) :
    ∃ (L' : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin L'.numComponents),
      L.IsHandleSlide L' ∧
      (∀ k, k ≠ i → range (L'.curve (e k)) = range (L.curve k) ∧
        L'.framingNumber (e k) = L.framingNumber k) ∧
      range (L'.curve (e i)) = (range (L.curve i) \ Ψ '' box) ∪ Ψ '' detourLine ∧
      ∃ σ : ℤˣ, L'.framingNumber (e i) = L.framingNumber i + L.framingNumber j +
        2 * (σ : ℤ) * L.toLink.linkingNumber hij := by
  obtain ⟨η, hη, hslab⟩ := exists_slab hΨ hinj hd
  set H := lowered Ψ η
  set W := loweredFraming Ψ η
  obtain ⟨hH, hW⟩ := contDiff_lowered hη hslab
  obtain ⟨hH0, hW0⟩ := lowered_zero Ψ η
  have hcurve := lowered_isCurve hη hslab
  have hHbox := lowered_mem hη hslab
  have hend := lowered_one hη hslab
  rw [← hj] at hH0
  rw [← hjv] at hW0
  have hlineq : ∀ {t q}, q ∈ box → Ψ q = L.curve i t → q 1 = 3 ∧ q 2 = 0 := fun {t q} hq e =>
    (hi ▸ ⟨hq, t, e.symm⟩ : q ∈ box ∩ {q | q 1 = 3 ∧ q 2 = 0}).2
  have hneI : ∀ u s t, H u s ≠ L.curve i t := fun u s t e => by
    obtain ⟨q, hq, hqe⟩ := hHbox u s
    obtain ⟨h1, h2⟩ := hlineq hq (hqe.trans e)
    nlinarith [sq_add_sq_of_eq_lowered hη hslab hq h2 hqe]
  have hneK : ∀ k, k ≠ i → k ≠ j → ∀ u s t, H u s ≠ L.curve k t := fun k hki hkj u s t e =>
    disjoint_left.1 (hk k hki hkj) (mem_range_self t) (e ▸ hHbox u s)
  have hfit : ∀ u, SpatialFramedLink.FitsAt L j (H u) (W u) := fun u =>
    ⟨(hcurve u).1, (hcurve u).2.1, (hcurve u).2.2.1, (hcurve u).2.2.2.1, fun k hkj s t => by
      rcases eq_or_ne k i with rfl | hki
      · exact hneI u s t
      · exact hneK k hki hkj u s t, (hcurve u).2.2.2.2⟩
  have hviaA := SpatialFramedLink.isIsotopicVia_replace_family hH hW hfit hH0 hW0
  set A := SpatialFramedLink.replace (hfit 1)
  have hAcurve : ∀ {k}, k ≠ j → A.curve k = L.curve k ∧ A.framing k = L.framing k := fun hkj =>
    ⟨SpatialFramedLink.replace_curve_of_ne _ hkj, SpatialFramedLink.replace_framing_of_ne _ hkj⟩
  obtain ⟨c, w, hfitc, hcout, hcin⟩ := exists_fitsAt_detour hΨ hinj hd L i hi hiv
  have hcH : ∀ u s t, c s ≠ H u t := fun u s t e => by
    obtain ⟨q, hq, hqe⟩ := hHbox u t
    obtain ⟨q', -, -, rfl⟩ := exists_of_eq_detour hinj (fun t h => (hcout t h).1)
      (fun t q hq e => (hcin t q hq e).1) hq (hqe.trans e.symm)
    have := sq_add_sq_of_eq_lowered hη hslab hq (by simp [detourPoint]) hqe
    simp [detourPoint] at this
    linarith [one_lt_sq_add_sq_detour (q' 0)]
  have hcA : ∀ k, k ≠ i → ∀ s t, c s ≠ A.curve k t := fun k hki s t => by
    rcases eq_or_ne k j with rfl | hkj
    · exact fun e => hcH 1 s t
        (e.trans (congrFun (SpatialFramedLink.replace_curve_self (hfit 1)) t))
    · rw [(hAcurve hkj).1]
      intro e
      by_cases h : L.curve i s ∈ Ψ '' box
      · obtain ⟨q, hq, e'⟩ := h
        exact disjoint_left.1 (hk k hki hkj) (mem_range_self t)
          (e ▸ (hcin s q hq e').1 ▸ mem_image_of_mem Ψ (detourPoint_mem_box hq.1))
      · exact hki (L.eq_imp i k s t ((hcout s h).1.symm.trans e)).1.symm
  have hfitB := hfitc A i hcA
  set B := SpatialFramedLink.replace hfitB
  have hBi : B.curve i = c ∧ B.framing i = w :=
    ⟨SpatialFramedLink.replace_curve_self hfitB, SpatialFramedLink.replace_framing_self hfitB⟩
  have hAi : A.curve i = L.curve i ∧ A.framing i = L.framing i := hAcurve hij
  have hband := isBandedAlong_replace hη hslab hinj (A := A) hij (by rw [hAi.1]; exact hi)
    (by rw [hAi.1, hAi.2]; exact hiv) (fun k hki hkj => by rw [(hAcurve hkj).1]; exact hk k hki hkj)
    (fun t => ⟨(congrFun (SpatialFramedLink.replace_framing_self (hfit 1)) t).trans (hend t).1,
      fun s => (congrArg₂ (fun p v => p + s • v)
        (congrFun (SpatialFramedLink.replace_curve_self (hfit 1)) t)
        (congrFun (SpatialFramedLink.replace_framing_self (hfit 1)) t)).trans ((hend t).2 s)⟩)
    (by rw [hAi.1, hAi.2]; exact hcout) (by rw [hAi.1]; exact hcin) hfitB
  -- back to the first circle
  have hfitB' : ∀ u, SpatialFramedLink.FitsAt B j (H (1 - u)) (W (1 - u)) := fun u =>
    ⟨(hcurve _).1, (hcurve _).2.1, (hcurve _).2.2.1, (hcurve _).2.2.2.1, fun k hkj s t e => by
      change Fin L.numComponents at k
      rcases eq_or_ne k i with rfl | hki
      · rw [hBi.1] at e
        exact hcH _ t s e.symm
      · rw [show B.curve k = A.curve k from SpatialFramedLink.replace_curve_of_ne _ hki,
          (hAcurve hkj).1] at e
        exact hneK k hki hkj _ s t e, (hcurve _).2.2.2.2⟩
  have hBj : B.curve j = H 1 ∧ B.framing j = W 1 :=
    ⟨(SpatialFramedLink.replace_curve_of_ne hfitB hij.symm).trans
        (SpatialFramedLink.replace_curve_self (hfit 1)),
      (SpatialFramedLink.replace_framing_of_ne hfitB hij.symm).trans
        (SpatialFramedLink.replace_framing_self (hfit 1))⟩
  have hrev : ∀ {f : ℝ → ℝ → E3}, ContDiff ℝ ∞ (uncurry f) →
      ContDiff ℝ ∞ (uncurry fun u => f (1 - u)) := fun hf =>
    hf.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  have hviaB := SpatialFramedLink.isIsotopicVia_replace_family (F := B) (i := j)
    (C := fun u => H (1 - u)) (W := fun u => W (1 - u)) (hrev hH) (hrev hW) hfitB'
    (by rw [sub_zero, hBj.1]) (by rw [sub_zero, hBj.2])
  refine ⟨SpatialFramedLink.replace (hfitB' 1), Equiv.refl _,
    ⟨A, B, hviaA.isIsotopic.isIsotopicUnoriented, ⟨_, i, j, η, _, hband⟩,
      hviaB.isIsotopic.isIsotopicUnoriented⟩, ?_⟩
  obtain ⟨a, b, hk₀, -, hk₂⟩ := SpatialFramedLink.exists_linkingMatrix_of_isBandedAlong hband
  have hfA : ∀ k, A.framingNumber k = L.framingNumber k := hviaA.framingNumber_eq
  have hfB : ∀ k, (SpatialFramedLink.replace (hfitB' 1)).framingNumber k = B.framingNumber k :=
    hviaB.framingNumber_eq
  have hMdiag : ∀ (F : SpatialFramedLink) k, F.linkingMatrix k k = F.framingNumber k := fun F k =>
    dif_pos rfl
  refine ⟨fun k hki => ⟨?_, ?_⟩, ?_, a * b, ?_⟩
  · rcases eq_or_ne k j with rfl | hkj
    · exact congrArg range ((SpatialFramedLink.replace_curve_self (hfitB' 1)).trans
        (by rw [sub_self]; exact hH0))
    · exact congrArg range ((SpatialFramedLink.replace_curve_of_ne (hfitB' 1) hkj).trans
        ((SpatialFramedLink.replace_curve_of_ne hfitB hki).trans (hAcurve hkj).1))
  · exact (hfB k).trans ((hMdiag B k).symm.trans
      ((hk₀ k k hki hki).trans ((hMdiag A k).trans (hfA k))))
  · refine (congrArg range
      ((SpatialFramedLink.replace_curve_of_ne (hfitB' 1) hij).trans hBi.1)).trans ?_
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      by_cases h : L.curve i t ∈ Ψ '' box
      · obtain ⟨q, hq, e⟩ := h
        exact Or.inr ⟨_, ⟨by simpa [detourPoint] using hq.1, by simp [detourPoint],
          by simp [detourPoint]⟩, (hcin t q hq e).1.symm⟩
      · exact Or.inl ⟨⟨t, (hcout t h).1.symm⟩, (hcout t h).1 ▸ h⟩
    · rintro (⟨⟨t, rfl⟩, h⟩ | ⟨q, ⟨h0, h1, h2⟩, rfl⟩)
      · exact ⟨t, (hcout t h).1⟩
      · have : (!₂[q 0, 3, 0] : E3) ∈ box ∩ Ψ ⁻¹' range (L.curve i) :=
          hi.symm ▸ ⟨linePoint_mem_box h0, by simp⟩
        obtain ⟨s, hs⟩ := this.2
        refine ⟨s, (hcin s _ this.1 hs.symm).1.trans (congrArg Ψ ?_)⟩
        ext k; fin_cases k <;> simp [detourPoint, h1, h2]
  · have hlink : A.linkingMatrix i j = L.toLink.linkingNumber hij := by
      obtain ⟨ψ, g, Hψ, -⟩ := hviaA
      exact (dif_neg hij).trans (Link.linkingNumber_eq_of_isotopy (L := L.toLink) (L' := A.toLink)
        (Equiv.refl _) ψ g Hψ hij)
    exact (hfB i).trans ((hMdiag B i).symm.trans (hk₂.trans (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) ((hMdiag A i).trans (hfA i)) ((hMdiag A j).trans (hfA j)))
      (congrArg _ hlink))))

end Canon.SlideModel
