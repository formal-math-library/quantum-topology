/-
A slice disc that continues a given germ across the sphere.
-/
import Canon.Lemmas.Kirby.ZeroTrace.HandleMap
import Canon.Lemmas.Knot.DiscTube
import Canon.Lemmas.Knot.SliceDiscParam

/-!
# A slice disc matched to a germ

Let `Λ` be a germ along a tube of the knot, transverse to the sphere.  A slice disc is moved by
a diffeomorphism of four-space that keeps the ball so that, read through the inversion in the
circle, it continues `Λ`.

## Main results

* `TopologicalFour.exists_matchedDisc`.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology InnerProductSpace ComplexConjugate

noncomputable section

namespace TopologicalFour

/-- The inversion in the unit circle, smoothed at the origin. -/
def planeInversion (z : ℂ) : ℂ :=
  Real.smoothTransition (4 * ‖z‖ ^ 2 - 1) • ((‖z‖ ^ 2)⁻¹ • z)

/-- The smoothed inversion is smooth. -/
theorem contDiff_planeInversion : ContDiff ℝ ∞ planeInversion := contDiff_iff_contDiffAt.2 fun z => by
  rcases eq_or_ne z 0 with rfl | hz
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun y : ℂ => 4 * ‖y‖ ^ 2 - 1) 0 := by fun_prop
    filter_upwards [hc.eventually_lt continuousAt_const (show 4 * ‖(0 : ℂ)‖ ^ 2 - 1 < 0 by simp)]
      with y hy
    simp [planeInversion, Real.smoothTransition.zero_of_nonpos hy.le]
  · have h1 : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
    exact (Real.smoothTransition.contDiff.contDiffAt.comp z
      ((contDiffAt_const.mul h1).sub contDiffAt_const)).smul
      ((h1.inv (pow_ne_zero _ (norm_ne_zero_iff.2 hz))).smul contDiffAt_id)

/-- Outside the circle of radius `√2/2` it is the inversion. -/
theorem planeInversion_eq {z : ℂ} (hz : 1 / 2 ≤ ‖z‖ ^ 2) :
    planeInversion z = (‖z‖ ^ 2)⁻¹ • z := by
  rw [planeInversion, Real.smoothTransition.one_of_one_le (by linarith), one_smul]

/-- It fixes the circle. -/
theorem planeInversion_circle (a : Circle) : planeInversion a = a := by
  rw [planeInversion_eq (by rw [a.norm_coe]; norm_num), a.norm_coe]
  simp

/-- It reverses the radii at the circle. -/
theorem fderiv_planeInversion_self (a : Circle) :
    fderiv ℝ planeInversion a (a : ℂ) = -(a : ℂ) := by
  have hl : HasDerivAt (fun t : ℝ => t • (a : ℂ)) (a : ℂ) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const (a : ℂ)
  have h1 := ((contDiff_planeInversion.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (1 : ℝ) hl)
  simp only [one_smul] at h1
  have h2 : HasDerivAt (fun t : ℝ => t⁻¹ • (a : ℂ)) (-(a : ℂ)) 1 := by
    simpa using (hasDerivAt_inv (one_ne_zero (α := ℝ))).smul_const (a : ℂ)
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_gt_nhds (show (3 / 4 : ℝ) < 1 by norm_num)] with t ht
  have hn : ‖t • (a : ℂ)‖ = t := by
    rw [norm_smul, a.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [comp_apply, planeInversion_eq (by rw [hn]; nlinarith), hn, smul_smul]
  congr 1
  field_simp

/-- Its differential at the circle is injective. -/
theorem injective_fderiv_planeInversion (a : Circle) :
    Injective (fderiv ℝ planeInversion a) := by
  have hev : planeInversion ∘ planeInversion =ᶠ[𝓝 (a : ℂ)] id := by
    have hc1 : ContinuousAt (fun y : ℂ => ‖y‖ ^ 2) a := by fun_prop
    filter_upwards [hc1.eventually_lt continuousAt_const (show ‖(a : ℂ)‖ ^ 2 < 2 by
        rw [a.norm_coe]; norm_num),
      continuousAt_const.eventually_lt hc1 (show (1 / 2 : ℝ) < ‖(a : ℂ)‖ ^ 2 by
        rw [a.norm_coe]; norm_num)] with y hy1 hy2
    have hy : 0 < ‖y‖ ^ 2 := by linarith
    have hn : ‖(‖y‖ ^ 2)⁻¹ • y‖ ^ 2 = (‖y‖ ^ 2)⁻¹ := by
      rw [norm_smul, mul_pow, norm_inv, norm_pow, norm_norm]
      field_simp
    rw [comp_apply, planeInversion_eq hy2.le, planeInversion_eq (by
      rw [hn, le_inv_comm₀ (by norm_num) hy]; linarith), hn, inv_inv, smul_smul,
      mul_inv_cancel₀ hy.ne', one_smul, id]
  have hd := contDiff_planeInversion.differentiable (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have h := congrArg (fun M : ℂ →L[ℝ] ℂ => (M : ℂ → ℂ)) (hev.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_comp _ (hd _) (hd _), planeInversion_circle, fderiv_id] at h
  intro x y e
  have hx := congrFun h x
  have hy := congrFun h y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
  rw [← hx, ← hy, e]

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The matched disc.** -/
theorem exists_matchedDisc (T : Knot.Tube K) (hK : Knot.IsSlice K) {r : ℝ} (hr : 0 < r)
    {Λ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} (hΛ : ContDiff ℝ ∞ Λ)
    (hΛT : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r → Λ ((a : ℂ), b) = Kirby.tubePoint T (a, b))
    (hΛin : ∀ a : Circle, ⟪Λ ((a : ℂ), 0), fderiv ℝ Λ ((a : ℂ), 0) ((a : ℂ), 0)⟫_ℝ < 0) :
    ∃ d : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ d ∧ InjOn d (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ d z)) ∧
      (∀ z, ‖z‖ < 1 → ‖d z‖ < 1) ∧ (∀ a : Circle, d a = Kirby.tubePoint T (a, 0)) ∧
      ∀ᶠ w in 𝓝ˢ (sphere (0 : ℂ) 1), d ((‖w‖ ^ 2)⁻¹ • w) = Λ (w, 0) := by
  obtain ⟨d₀, hd, hdi, hdd, hdin, hdK, hdout⟩ := hK.exists_disc
  obtain ⟨n, Δ, ε, hε, -, hΔ, hΔi, hΔd, hΔin, hΔT, hΔout, hΔ0⟩ :=
    T.exists_discTube hd hdi hdd hdin hdK hdout
  set g : ℂ → ℂ := fun z => conj z ^ n.toNat * z ^ (-n).toNat
  have hg : ContDiff ℝ ∞ g := by
    have : ContDiff ℝ ∞ fun z : ℂ => conj z := Complex.conjCLE.contDiff
    exact (this.pow _).mul (contDiff_id.pow _)
  have hg1 : ∀ θ : ℝ, (Circle.exp (n * θ) : ℂ) * g (Circle.exp θ) = 1 := by
    intro θ
    simp only [g, Circle.coe_exp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [Complex.exp_eq_one_iff]
    refine ⟨0, ?_⟩
    have h : (n : ℂ) = ((n.toNat : ℤ) : ℂ) - (((-n).toNat : ℤ) : ℂ) := by
      rw [← Int.cast_sub, Int.toNat_sub_toNat_neg]
    push_cast at h ⊢
    rw [h]
    ring
  set F : ℂ × ℂ → ℂ × ℂ := fun q => (planeInversion q.1, g (planeInversion q.1) * q.2)
  have hF : ContDiff ℝ ∞ F := (contDiff_planeInversion.comp contDiff_fst).prodMk
    ((hg.comp (contDiff_planeInversion.comp contDiff_fst)).mul contDiff_snd)
  set Φ := Δ ∘ F
  have hΦ : ContDiff ℝ ∞ Φ := hΔ.comp hF
  have hFc : ∀ (a : Circle) (b : ℂ), F ((a : ℂ), b) = ((a : ℂ), g a * b) := fun a b => by
    simp [F, planeInversion_circle]
  have hgn : ∀ a : Circle, ‖g (a : ℂ)‖ = 1 := fun a => by simp [g, a.norm_coe]
  have hΦT : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ ε →
      Φ ((a : ℂ), b) = Kirby.tubePoint T (a, b) := fun a b hb => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective a
    show Δ (F _) = _
    rw [hFc, hΔT θ _ (by rw [norm_mul, hgn, one_mul]; exact hb), ← mul_assoc, hg1,
      one_mul, Kirby.tubePoint_exp]
  have hb : ∀ a : Circle, Bijective (fderiv ℝ Φ ((a : ℂ), 0)) := by
    intro a
    rw [fderiv_comp _ (hΔ.differentiable (by simp) _) (hF.differentiable (by simp) _), hFc,
      mul_zero]
    refine (hΔd _ ⟨mem_closedBall_zero_iff.2 a.norm_coe.le, mem_closedBall_self hε.le⟩).comp ?_
    have hinj : Injective (fderiv ℝ F ((a : ℂ), 0)) := by
      set ι' := fderiv ℝ planeInversion (a : ℂ)
      have hι := (contDiff_planeInversion.differentiable (by simp) (a : ℂ)).hasFDerivAt.comp
        ((a : ℂ), (0 : ℂ)) (f := Prod.fst) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ))
      have hm := ((hg.differentiable (by simp) _).hasFDerivAt.comp _ hι).mul
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ) (p := ((a : ℂ), 0)))
      rw [show F = fun q => ((planeInversion ∘ Prod.fst) q,
        ((g ∘ planeInversion ∘ Prod.fst) q) * q.2) from rfl]
      erw [(hι.prodMk hm).fderiv]
      intro x y e
      have e1 : ι' x.1 = ι' y.1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp [planeInversion_circle] at e2
      refine Prod.ext (injective_fderiv_planeInversion a e1) ?_
      rcases e2 with e2 | e2
      · exact e2
      · have := hgn a; rw [e2, norm_zero] at this; exact absurd this zero_ne_one
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ F ((a : ℂ), 0)).toLinearMap)).1 hinj⟩
  -- transversality near the circle
  set P : Set (ℂ × ℂ) := {q | ⟪Φ q, fderiv ℝ Φ q (q.1, 0)⟫_ℝ < 0}
  have hP : IsOpen P := isOpen_lt (hΦ.continuous.inner ((hΦ.continuous_fderiv (by simp)).clm_apply
    (continuous_fst.prodMk continuous_const))) continuous_const
  have hP0 : sphere (0 : ℂ) 1 ×ˢ {(0 : ℂ)} ⊆ P := by
    rintro ⟨z, w⟩ ⟨hz, rfl : w = 0⟩
    set a : Circle := ⟨z, hz⟩
    show ⟪Φ ((a : ℂ), 0), fderiv ℝ Φ ((a : ℂ), 0) ((a : ℂ), 0)⟫_ℝ < 0
    have hl : HasDerivAt (fun t : ℝ => (t • (a : ℂ), (0 : ℂ))) ((a : ℂ), 0) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (a : ℂ)).prodMk (hasDerivAt_const (1 : ℝ) 0)
    have h1 := (hΦ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (1 : ℝ) hl
    have hi : HasDerivAt (fun t : ℝ => planeInversion (t • (a : ℂ))) (-(a : ℂ)) 1 := by
      have h := (contDiff_planeInversion.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
        (1 : ℝ) (f := fun t : ℝ => t • (a : ℂ))
        (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const (a : ℂ))
      simpa [fderiv_planeInversion_self, comp_def] using h
    have h2 := (hΔ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
      (hi.prodMk (hasDerivAt_const (1 : ℝ) (0 : ℂ)))
    have h3 : Φ ∘ (fun t : ℝ => (t • (a : ℂ), (0 : ℂ))) =
        Δ ∘ fun t : ℝ => (planeInversion (t • (a : ℂ)), (0 : ℂ)) := by
      ext1 t; simp [Φ, F]
    rw [h3] at h1
    simp only [one_smul, planeInversion_circle] at h1 h2
    rw [h1.unique h2, show Φ ((a : ℂ), 0) = Δ (F ((a : ℂ), 0)) from rfl, hFc, mul_zero, show ((-(a : ℂ)), (0 : ℂ)) =
      -((a : ℂ), (0 : ℂ)) by simp, map_neg, inner_neg_right, neg_lt_zero]
    exact hΔout _ 0 a.norm_coe (by simpa using hε.le)
  obtain ⟨η, hη, hηP⟩ := ((isCompact_sphere 0 1).prod isCompact_singleton).exists_thickening_subset_open
    hP hP0
  set ρ := min (min r ε) (η / 2)
  have hρ : 0 < ρ := lt_min (lt_min hr hε) (half_pos hη)
  have hρr : ρ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hρε : ρ ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨Θ, hΘ, hΘi, hΘd, hΘle, hΘeq⟩ := Kirby.HandleMap.exists_diffeomorph_eq (Φ := Φ) (Λ := Λ)
    hρ hΦ hΛ (fun a b h => (hΦT a b (h.trans hρε)).trans (hΛT a b (h.trans hρr)).symm)
    (fun a b h => by rw [hΛT a b (h.trans hρr)]; exact Kirby.norm_tubePoint T _)
    (by
      rintro ⟨z, w⟩ ⟨hz, hw⟩ ⟨z', w'⟩ ⟨hz', hw'⟩ e
      have hw := (mem_closedBall_zero_iff.1 hw).trans hρε
      have hw' := (mem_closedBall_zero_iff.1 hw').trans hρε
      have e' := Kirby.injective_tubePoint T
        ((hΦT ⟨z, hz⟩ w hw).symm.trans (e.trans (hΦT ⟨z', hz'⟩ w' hw')))
      exact Prod.ext (congrArg (fun q : Circle × ℂ => (q.1 : ℂ)) e')
        (congrArg Prod.snd e' :))
    hb (fun a b h => hηP (mem_thickening_iff.2 ⟨((a : ℂ), 0), ⟨a.2, rfl⟩, by
      rw [dist_prod_same_left, dist_zero_right]
      exact (h.trans (min_le_right _ _)).trans_lt (half_lt_self hη)⟩)) hΛin
  have hdΔ : ContDiff ℝ ∞ fun z : ℂ => Δ (z, 0) := hΔ.comp (contDiff_id.prodMk contDiff_const)
  have hcirc : ∀ a : Circle, Θ (Δ ((a : ℂ), 0)) = Kirby.tubePoint T (a, 0) := fun a => by
    have h := hΘeq.self_of_nhdsSet ((a : ℂ), (0 : ℂ)) ⟨a.2, rfl⟩
    change Θ (Δ (F _)) = _ at h
    rw [hFc, mul_zero] at h
    rw [h, hΛT a 0 (by simpa using hr.le)]
  refine ⟨fun z => Θ (Δ (z, 0)), hΘ.comp hdΔ, fun x hx y hy e => ?_, fun z hz => ?_,
    fun z hz => ?_, hcirc, ?_⟩
  · have := hΔi (show (x, (0 : ℂ)) ∈ _ from ⟨hx, mem_closedBall_self hε.le⟩)
      (show (y, (0 : ℂ)) ∈ _ from ⟨hy, mem_closedBall_self hε.le⟩) (hΘi e)
    exact congrArg Prod.fst this
  · rw [show (fun z => Θ (Δ (z, 0))) = Θ ∘ fun z => Δ (z, 0) from rfl,
      fderiv_comp _ (hΘ.differentiable (by simp) _) (hdΔ.differentiable (by simp) _)]
    refine (hΘd _).1.comp ?_
    rw [show (fun z : ℂ => Δ (z, 0)) = d₀ from funext hΔ0]
    exact hdd z hz
  · have hlt : ‖Δ (z, 0)‖ < 1 := hΔin z 0 hz (by simpa using hε.le)
    set x := Δ (z, (0 : ℂ))
    let A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (LinearEquiv.ofBijective (fderiv ℝ Θ x).toLinearMap (hΘd x)).toContinuousLinearEquiv
    have hs : HasStrictFDerivAt Θ (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) x :=
      (hΘ.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    have himg : Θ '' closedBall 0 1 ∈ 𝓝 (Θ x) := by
      rw [← hs.map_nhds_eq_of_equiv]
      exact image_mem_map (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt))
        ball_subset_closedBall)
    have hsub : Θ '' closedBall 0 1 ⊆ closedBall 0 1 := by
      rintro _ ⟨y, hy, rfl⟩
      exact mem_closedBall_zero_iff.2 ((hΘle y).2 (mem_closedBall_zero_iff.1 hy))
    have := mem_interior_iff_mem_nhds.2 (mem_of_superset himg hsub)
    rw [interior_closedBall _ one_ne_zero] at this
    exact mem_ball_zero_iff.1 this
  · have hev : ∀ᶠ w in 𝓝ˢ (sphere (0 : ℂ) 1), Θ (Φ (w, 0)) = Λ (w, 0) :=
      (Continuous.tendsto_nhdsSet (f := fun w : ℂ => (w, (0 : ℂ))) (by fun_prop)
        (show MapsTo (fun w : ℂ => (w, (0 : ℂ))) (sphere 0 1) (sphere 0 1 ×ˢ {0}) from
          fun w hw => ⟨hw, rfl⟩)).eventually hΘeq
    have hhalf : ∀ᶠ w in 𝓝ˢ (sphere (0 : ℂ) 1), 1 / 2 < ‖w‖ ^ 2 :=
      (isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhdsSet.2 fun w hw => by
        simp [mem_sphere_zero_iff_norm.1 hw]; norm_num
    filter_upwards [hev, hhalf] with w hw hh
    rw [← hw]
    simp [Φ, F, planeInversion_eq hh.le]

end TopologicalFour
