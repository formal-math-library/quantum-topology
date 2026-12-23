/-
The fundamental class of the closed disc: small holomorphic discs restrict it to their classes.
-/
import Canon.Lemmas.Analysis.Complex.LocalFibres
import Canon.Lemmas.FurtherProofs.SkeinCount.DiscBoundary
import Canon.Lemmas.SkeinCount.DiscModel

/-!
# The fundamental class of the closed disc

An injective disc in the plane, holomorphic near its centre, has the local class of the identical
disc at the image of the centre.  Hence the class of the identical disc of the closed disc restricts
at each interior point to the class of every small holomorphic disc about it.
-/

noncomputable section

open Set Metric Filter Topology AlgebraicTopology
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Disc

open JHolomorphic SkeinCount

/-- Homotopic discs whose boundaries stay in `L` have one class. -/
theorem discClass_eq_of_homotopy {M : Type} [TopologicalSpace M] {L : Set M} {u v : ℂ → M}
    (h : ℝ → ℂ → M) (hc : ContinuousOn (fun p : ℝ × ℂ => h p.1 p.2) (Icc 0 1 ×ˢ closedBall 0 1))
    (h0 : EqOn (h 0) u (closedBall 0 1)) (h1 : EqOn (h 1) v (closedBall 0 1))
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (h t) (sphere 0 1) L) :
    discClass L u = discClass L v :=
  JHolomorphic.discClass_eq_of_homotopy (H := fun s : unitInterval => h s)
    (hc.comp (f := fun p : unitInterval × ℂ => ((p.1 : ℝ), p.2)) (by fun_prop)
      fun p hp => ⟨p.1.2, hp.2⟩) (fun s => hL s s.2) h0 h1

/-- An injective holomorphic function has nonzero derivative. -/
theorem deriv_ne_zero_of_injOn {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r)) (hinj : InjOn f (ball 0 r)) : deriv f 0 ≠ 0 := by
  have hN : ball (0 : ℂ) r ∈ 𝓝 0 := ball_mem_nhds 0 hr
  have ha : AnalyticAt ℂ f 0 := hf.analyticAt hN
  have hne : ¬ ∀ᶠ z in 𝓝 0, f z = f 0 := fun h => by
    obtain ⟨s, hs, hsub⟩ := Metric.eventually_nhds_iff_ball.1 h
    have hm : 0 < min r s / 2 := half_pos (lt_min hr hs)
    have hlt : min r s / 2 < min r s := half_lt_self (lt_min hr hs)
    have hz : ∀ t, min r s ≤ t → ((min r s / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) t := fun t ht => by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
      linarith
    exact hm.ne' (Complex.ofReal_eq_zero.1
      (hinj (hz r (min_le_left _ _)) (mem_ball_self hr) (hsub _ (hz s (min_le_right _ _)))))
  obtain ⟨n', φ, hn', hφ, hφ0, hdφ, hfφ⟩ := HolomorphicLocalFibres.exists_coordinate_pow ha hne
  intro hd
  have hd' : deriv (fun z => f 0 + φ z ^ n') 0 = 0 := by
    rw [← Filter.EventuallyEq.deriv_eq hfφ, hd]
  rcases Nat.lt_or_ge 1 n' with h2 | h2
  · -- two nearby points with one value
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n' := ⟨_, Complex.isPrimitiveRoot_exp n' hn'.ne'⟩
    have hs := hφ.hasStrictDerivAt
    have hmap := hs.map_nhds_eq hdφ
    rw [hφ0] at hmap
    have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∃ z ∈ ball (0 : ℂ) r, f z = f 0 + φ z ^ n' ∧ φ z = w := by
      rw [← hmap, eventually_map]
      filter_upwards [hN, hfφ] with z h1 h2
      exact ⟨z, h1, h2, rfl⟩
    have hmul : Tendsto (fun w : ℂ => ζ * w) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul ζ).tendsto 0
    obtain ⟨w, ⟨⟨a, ha1, ha2, ha3⟩, b, hb1, hb2, hb3⟩, hw0⟩ :=
      (((hev.and (hmul.eventually hev)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
    have hab : a = b := hinj ha1 hb1 (by
      rw [ha2, hb2, ha3, hb3, mul_pow, hζ.pow_eq_one, one_mul])
    subst hab
    exact hζ.ne_one h2 (mul_right_cancel₀ hw0 ((hb3.symm.trans ha3).trans (one_mul w).symm))
  · obtain rfl : n' = 1 := by omega
    simp only [pow_one, deriv_const_add] at hd'
    exact hdφ hd'

/-- An injective disc, holomorphic near its centre, has at the image `q` of the centre the class of
the identical disc. -/
theorem discClass_compl_eq {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1))
    (hinj : InjOn f (closedBall 0 1)) {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball 0 r)) (hq : ‖f 0‖ < 1) :
    discClass ({f 0}ᶜ : Set ℂ) f = discClass ({f 0}ᶜ : Set ℂ) (fun z => z) := by
  set q := f 0 with hqdef
  set ρ := min r 1 with hρdef
  have hρ : 0 < ρ := lt_min hr one_pos
  have hd0 : deriv f 0 ≠ 0 :=
    deriv_ne_zero_of_injOn hρ (hd.mono (ball_subset_ball (min_le_left _ _)))
      (hinj.mono ((ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall))
  set a := deriv f 0 with ha
  have hf0 : HasDerivAt f a 0 := (hd.differentiableAt (ball_mem_nhds 0 hr)).hasDerivAt
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.1
    (hf0.isLittleO.def (half_pos (norm_pos_iff.2 hd0)))
  obtain ⟨ε, hε, hεδ, hε1⟩ : ∃ ε > 0, ε < δ ∧ ε < (1 : ℝ) :=
    ⟨min δ 1 / 2, by positivity, by linarith [min_le_left δ 1, lt_min hδ one_pos],
      by linarith [min_le_right δ 1, lt_min hδ one_pos]⟩
  have hcl : ∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ 1 → (s : ℂ) * z ∈ closedBall (0 : ℂ) 1 :=
    fun s h0 h1 z hz => by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      nlinarith [norm_nonneg z]
  have hne : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 → z ≠ 0 → f z ≠ q := fun z hz h0 h =>
    h0 (hinj hz (mem_closedBall_self zero_le_one) h)
  -- shrink the disc
  have e1 : discClass ({q}ᶜ : Set ℂ) f = discClass ({q}ᶜ : Set ℂ) (fun z => f (ε * z)) := by
    refine discClass_eq_of_homotopy (fun t z => f (((1 - t + t * ε : ℝ) : ℂ) * z)) ?_ ?_ ?_ ?_
    · refine hc.comp (by fun_prop) fun p hp => hcl _ ?_ ?_ _ (mem_closedBall_zero_iff.1 hp.2)
      · nlinarith [hp.1.1, hp.1.2]
      · nlinarith [hp.1.1, hp.1.2]
    · intro z _; simp
    · intro z _; simp
    · intro t ht z hz
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      have hs : 0 < 1 - t + t * ε := by nlinarith [ht.1, ht.2]
      refine hne _ (hcl _ hs.le (by nlinarith [ht.1, ht.2]) z hz1.le)
        (mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne') fun h => ?_)
      simp [h] at hz1
  -- linearise
  have e2 : discClass ({q}ᶜ : Set ℂ) (fun z => f (ε * z)) =
      discClass ({q}ᶜ : Set ℂ) (fun z => q + a * ε * z) := by
    refine discClass_eq_of_homotopy
      (fun t z => (1 - t : ℝ) • f (ε * z) + t • (q + a * ε * z)) ?_ ?_ ?_ ?_
    · have h' : ContinuousOn (fun p : ℝ × ℂ => f (ε * p.2)) (Icc 0 1 ×ˢ closedBall 0 1) :=
        hc.comp (by fun_prop) fun p hp => hcl _ hε.le hε1.le _ (mem_closedBall_zero_iff.1 hp.2)
      exact ((continuousOn_const.sub continuousOn_fst).smul h').add
        (continuousOn_fst.smul (by fun_prop))
    · intro z _; simp
    · intro z _; simp
    · intro t ht z hz hmem
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      have hn : ‖(ε : ℂ) * z‖ = ε := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, hz1, mul_one]
      have hb := hbound (y := (ε : ℂ) * z) (by rwa [dist_zero_right, hn])
      rw [sub_zero, hn] at hb
      have hkey : a * ε * z = -(((1 - t : ℝ) : ℂ) * (f (ε * z) - f 0 - (ε * z) • a)) := by
        simp only [mem_singleton_iff, Complex.real_smul] at hmem
        rw [hqdef] at hmem
        push_cast at hmem ⊢
        rw [smul_eq_mul]
        linear_combination hmem
      have hk := congrArg norm hkey
      rw [mul_assoc, norm_mul, hn, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)] at hk
      have h1 : (1 - t) * ‖f (ε * z) - f 0 - (ε * z) • a‖ ≤ 1 * (‖a‖ / 2 * ε) :=
        mul_le_mul (by linarith [ht.1]) hb (norm_nonneg _) one_pos.le
      nlinarith [mul_pos (norm_pos_iff.2 hd0) hε]
  -- turn
  have e3 : discClass ({q}ᶜ : Set ℂ) (fun z => q + a * ε * z) =
      discClass ({q}ᶜ : Set ℂ) (fun z => q + z) := by
    have hA : a * ε ≠ 0 := mul_ne_zero hd0 (Complex.ofReal_ne_zero.2 hε.ne')
    refine discClass_eq_of_homotopy
      (fun t z => q + Complex.exp ((1 - t : ℝ) * Complex.log (a * ε)) * z) (by fun_prop) ?_ ?_ ?_
    · intro z _; simp [Complex.exp_log hA]
    · intro z _; simp
    · intro t _ z hz h
      simp at h
      simp [h] at hz
  -- translate
  have e4 : discClass ({q}ᶜ : Set ℂ) (fun z => q + z) = discClass ({q}ᶜ : Set ℂ) (fun z => z) := by
    refine discClass_eq_of_homotopy (fun t z => ((1 - t : ℝ) : ℂ) * q + z) (by fun_prop) ?_ ?_ ?_
    · intro z _; simp
    · intro z _; simp
    · intro t ht z hz h
      rw [mem_singleton_iff] at h
      have hz' : z = (t : ℂ) * q := by push_cast at h; linear_combination h
      have := congrArg norm hz'
      rw [mem_sphere_zero_iff_norm.1 hz, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht.1] at this
      nlinarith [norm_nonneg q, ht.2]
  rw [e1, e2, e3, e4]

/-- The radial retraction of the plane on the disc. -/
def retract : C(ℂ, Surface) where
  toFun z := ⟨((max 1 ‖z‖)⁻¹ : ℝ) • z, mem_closedBall_zero_iff.2 (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_one₀ (by positivity)]
    exact le_max_right _ _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.max continuous_norm).inv₀ fun z => by positivity).smul continuous_id

theorem retract_val (p : Surface) : retract (val p) = p :=
  val_injective <| by
    show ((max 1 ‖val p‖)⁻¹ : ℝ) • val p = val p
    rw [max_eq_left (norm_val_le p), inv_one, one_smul]

theorem val_retract (z : ℂ) : val (retract z) = ((max 1 ‖z‖)⁻¹ : ℝ) • z := rfl

/-- The fundamental class of the disc. -/
def fundamentalClass :
    relativeHomology ℤ (univ : Set Surface) ((𝓡∂ 2).boundary Surface) (subset_univ _) 2 :=
  discClass ((𝓡∂ 2).boundary Surface) retract

theorem mapsTo_retract_sphere :
    MapsTo retract (sphere 0 1) ((𝓡∂ 2).boundary Surface) := fun z hz => by
  rw [mem_boundary_iff, val_retract, mem_sphere_zero_iff_norm.1 hz]
  simpa using hz

/-- The fundamental class restricts to the class of every small holomorphic disc. -/
theorem fundamentalClass_restrict (φ : ℂ → Surface)
    (h₀ : MapsTo (ContinuousMap.id Surface) ((𝓡∂ 2).boundary Surface) ({φ 0}ᶜ : Set Surface))
    (hc : ContinuousOn φ (closedBall 0 1)) (hinj : InjOn φ (closedBall 0 1))
    (hint : MapsTo φ (closedBall 0 1) ((𝓡∂ 2).interior Surface))
    (hhol : ∃ r > 0, DifferentiableOn ℂ
      (toComplex ∘ chartAt (EuclideanHalfSpace 2) (φ 0) ∘ φ) (ball 0 r)) :
    (relativeHomology.map ℤ (ContinuousMap.id Surface) (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) h₀ 2).hom fundamentalClass = discClass ({φ 0}ᶜ : Set Surface) φ := by
  obtain ⟨r, hr, hd⟩ := hhol
  set b := index (φ 0)
  set f := val ∘ φ with hf
  have hfc : ContinuousOn f (closedBall 0 1) := continuous_val.comp_continuousOn hc
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), val (φ z) ≠ centre b ∧ z ∈ ball (0 : ℂ) r :=
    (((hfc.continuousAt (closedBall_mem_nhds 0 one_pos)).eventually_ne
      (val_ne_centre (φ 0)))).and (ball_mem_nhds 0 hr)
  obtain ⟨r', hr', hsub⟩ := Metric.eventually_nhds_iff_ball.1 hb
  have hfd : DifferentiableOn ℂ f (ball 0 r') := by
    intro z hz
    obtain ⟨hzb, hzr⟩ := hsub z hz
    have hw : cayley b (f z) + Complex.I ≠ 0 := add_I_ne_zero (im_cayley_nonneg b (φ z))
    have he : ∀ y ∈ ball (0 : ℂ) r', f y =
        invCayley b ((toComplex ∘ chartAt (EuclideanHalfSpace 2) (φ 0) ∘ φ) y) := fun y hy => by
      simp only [Function.comp_apply, chartAt_eq]
      exact ((congrArg _ (toComplex_chart b (φ y))).trans (invCayley_cayley (hsub y hy).1)).symm
    refine DifferentiableWithinAt.congr ?_ he (he z hz)
    refine (hasDerivAt_invCayley ?_).differentiableAt.comp_differentiableWithinAt z
      ((hd z hzr).mono fun y hy => (hsub y hy).2)
    simp only [Function.comp_apply, chartAt_eq, toComplex_chart]
    exact hw
  have hq : ‖f 0‖ < 1 := by
    refine lt_of_le_of_ne (norm_val_le _) fun h => ?_
    exact Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := Surface))
      (hint (mem_closedBall_self zero_le_one)) ((mem_boundary_iff _).2 h)
  have hL : MapsTo retract ({f 0}ᶜ : Set ℂ) ({φ 0}ᶜ : Set Surface) := by
    intro z hz h
    rcases le_or_gt ‖z‖ 1 with h1 | h1
    · apply hz
      have := congrArg val (mem_singleton_iff.1 h)
      rwa [val_retract, max_eq_left h1, inv_one, one_smul] at this
    · have := congrArg (fun p => ‖val p‖) (mem_singleton_iff.1 h)
      simp only [val_retract, max_eq_right h1.le, norm_smul, Real.norm_eq_abs] at this
      rw [abs_of_pos (by positivity), inv_mul_cancel₀ (by positivity)] at this
      exact hq.ne this.symm
  have hs : MapsTo f (sphere 0 1) ({f 0}ᶜ : Set ℂ) := fun z hz h => by
    have := hinj (sphere_subset_closedBall hz) (mem_closedBall_self zero_le_one)
      (val_injective (mem_singleton_iff.1 h))
    simp [this] at hz
  have hs' : MapsTo (fun z : ℂ => z) (sphere 0 1) ({f 0}ᶜ : Set ℂ) := fun z hz h => by
    exact hq.ne ((congrArg norm (mem_singleton_iff.1 h)).symm.trans
      (mem_sphere_zero_iff_norm.1 hz))
  have e := congrArg (relativeHomology.map ℤ retract (subset_univ _) (subset_univ _)
    (mapsTo_univ _ _) hL 2).hom (discClass_compl_eq hfc
      (val_injective.comp_injOn hinj) hr' hfd hq)
  have hφ : EqOn (retract ∘ f) φ (closedBall 0 1) := fun z _ => retract_val (φ z)
  rw [map_discClass _ _ hfc hs, map_discClass _ _ (u := fun z : ℂ => z) continuousOn_id hs',
    discClass_congr (retract.continuous.comp_continuousOn hfc) (hL.comp hs) hφ] at e
  rw [fundamentalClass, map_discClass _ _ retract.continuous.continuousOn mapsTo_retract_sphere]
  exact e.symm

end SkeinsOnBranes.Disc
