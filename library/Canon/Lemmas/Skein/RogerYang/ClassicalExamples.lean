/-
Loops and arcs of the punctured sphere for tests of generalized traces.
-/
import Canon.Teichmuller.IdealArc
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.Hyperbolic.SphereThreePlane
import Canon.Lemmas.MarkedSurface.Numbering.Hom
import Canon.Lemmas.Skein.TwicePuncturedPlaneSign
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates

/-!
# Loops and arcs on punctured spheres

Round circles bound round discs; a closed curve that bounds a disc free of punctures is
null-homotopic, so has length zero; a circle separating two pairs of punctures bounds no disc
with at most one of them.

## Main statements

* `Skein.RogerYang.ClassicalExample.exists_disc_circleLoop`: round circles bound discs.
* `Skein.RogerYang.ClassicalExample.exists_loop_cosh_gt_two`: a loop that bounds no unpunctured
  disc, with `2 cosh (ℓ / 2) > 2`.
* `Skein.RogerYang.ClassicalExample.not_disc_circle_two`: a circle between `0, 1` and `4, ∞`.
* `Skein.RogerYang.ClassicalExample.isIdealArc_negativeHalfAxis`, `exists_point_lambda_three`: an
  arc and a point where its lambda length is `3`.
-/

noncomputable section

namespace Skein.RogerYang.ClassicalExample

open Set Topology Teichmuller UpperHalfPlane FareySet FareySet.IdealTriangulation

/-- The round circle of centre `a` and radius `r` in the sphere, run through with period one. -/
def circleLoop (a : ℂ) (r : ℝ) (s : ℝ) : OnePoint ℂ :=
  ((a + r * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) : ℂ) : OnePoint ℂ)

/-- A round circle bounds the round disc. -/
theorem exists_disc_circleLoop (a : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ d : C(Metric.closedBall (0 : ℂ) 1, OnePoint ℂ), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range (circleLoop a r) ∧
      ∀ p ∈ d '' {z | ‖(z : ℂ)‖ < 1}, ∃ w : ℂ, ‖w - a‖ < r ∧ (w : OnePoint ℂ) = p := by
  refine ⟨⟨fun z => ((a + r * (z : ℂ) : ℂ) : OnePoint ℂ),
    OnePoint.continuous_coe.comp (by fun_prop)⟩, ?_, ?_, ?_⟩
  · exact OnePoint.isOpenEmbedding_coe.isEmbedding.comp
      (((Homeomorph.mulLeft₀ (r : ℂ) (by exact_mod_cast hr.ne')).trans
        (Homeomorph.addLeft a)).isEmbedding.comp .subtypeVal)
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz : ‖(z : ℂ)‖ = 1, rfl⟩
      refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
      have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
      rw [hz, Complex.ofReal_one, one_mul] at h
      simp only [circleLoop, mul_div_cancel₀ (Complex.arg (z : ℂ)) (by positivity : 2 * Real.pi ≠ 0),
        h]
      rfl
    · rintro _ ⟨s, rfl⟩
      exact ⟨⟨Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I),
        mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le⟩, Complex.norm_exp_ofReal_mul_I _, rfl⟩
  · rintro _ ⟨z, hz : ‖(z : ℂ)‖ < 1, rfl⟩
    refine ⟨a + r * (z : ℂ), ?_, rfl⟩
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith

/-- The disc about `10` is free of the punctures of the twice-punctured plane. -/
theorem exists_disc_far :
    ∃ d : C(Metric.closedBall (0 : ℂ) 1, OnePoint ℂ), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range (circleLoop 10 1) ∧
      d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range Surface.TwicePuncturedPlane.toSphere := by
  obtain ⟨d, hd, hb, hi⟩ := exists_disc_circleLoop 10 one_pos
  refine ⟨d, hd, hb, fun p hp => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hi p hp
  refine ⟨⟨w, Surface.PointPush.mem_twicePuncturedPlane.2 ⟨?_, ?_⟩⟩, rfl⟩ <;>
    (intro h; rw [h] at hw; norm_num at hw)

/-- The disc of radius `1/2` about `0` has one puncture of the twice-punctured plane. -/
theorem exists_disc_zero :
    ∃ d : C(Metric.closedBall (0 : ℂ) 1, OnePoint ℂ), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range (circleLoop 0 (1 / 2)) ∧
      (d '' {z | ‖(z : ℂ)‖ < 1} \ range Surface.TwicePuncturedPlane.toSphere).Subsingleton := by
  obtain ⟨d, hd, hb, hi⟩ := exists_disc_circleLoop 0 (one_half_pos (α := ℝ))
  have h0 : ∀ p ∈ d '' {z | ‖(z : ℂ)‖ < 1} \ range Surface.TwicePuncturedPlane.toSphere,
      p = ((0 : ℂ) : OnePoint ℂ) := by
    rintro p ⟨hp, hr⟩
    obtain ⟨w, hw, rfl⟩ := hi p hp
    by_contra hne
    refine hr ⟨⟨w, Surface.PointPush.mem_twicePuncturedPlane.2 ⟨fun h => hne (congrArg _ h), fun h => ?_⟩⟩, rfl⟩
    rw [h] at hw
    norm_num at hw
  exact ⟨d, hd, hb, fun p hp q hq => (h0 p hp).trans (h0 q hq).symm⟩

/-- A closed curve bounding a disc free of punctures is null-homotopic. -/
theorem homotopic_const_of_disc {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} (hι : IsEmbedding ι) (γ : C(Circle, S))
    (d : C(Metric.closedBall (0 : ℂ) 1, Sbar)) (hd : IsEmbedding d)
    (hb : d '' {z | ‖(z : ℂ)‖ = 1} = range (fun s : ℝ => ι (γ (Circle.exp (2 * Real.pi * s)))))
    (hi : d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range ι) :
    ∃ s₀ : S, γ.Homotopic (ContinuousMap.const _ s₀) := by
  have hD : ∀ z, d z ∈ range ι := fun z => by
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
    · exact hi ⟨z, h, rfl⟩
    · obtain ⟨s, hs⟩ := hb ▸ mem_image_of_mem d (show z ∈ {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} from h)
      exact ⟨_, hs⟩
  let e : Metric.closedBall (0 : ℂ) 1 → S := fun z => (hD z).choose
  have he : ∀ z, ι (e z) = d z := fun z => (hD z).choose_spec
  have hec : Continuous e := by
    rw [hι.continuous_iff, show ι ∘ e = d from funext he]
    exact d.continuous
  have hγ : ∀ w, ι (γ w) ∈ range d := fun w => by
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = w := ⟨_, Circle.exp_arg w⟩
    have hm : ι (γ (Circle.exp θ)) ∈ range (fun s : ℝ => ι (γ (Circle.exp (2 * Real.pi * s)))) :=
      ⟨θ / (2 * Real.pi), by simp [mul_div_cancel₀ θ (by positivity : 2 * Real.pi ≠ 0)]⟩
    rw [← hb] at hm
    exact image_subset_range _ _ hm
  let φ : Circle → Metric.closedBall (0 : ℂ) 1 := fun w => (hγ w).choose
  have hφ : ∀ w, d (φ w) = ι (γ w) := fun w => (hγ w).choose_spec
  have hφc : Continuous φ := by
    rw [hd.continuous_iff, show d ∘ φ = ι ∘ γ from funext hφ]
    exact hι.continuous.comp γ.continuous
  have hm : ∀ q : unitInterval × Circle,
      (1 - (q.1 : ℝ) : ℂ) * (φ q.2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := fun q => by
    have h1 := mem_closedBall_zero_iff.1 (φ q.2).2
    rw [mem_closedBall_zero_iff, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 q.1.2.2)]
    nlinarith [q.1.2.1, norm_nonneg (φ q.2 : ℂ)]
  have hmc : Continuous fun q : unitInterval × Circle => (1 - (q.1 : ℝ) : ℂ) * (φ q.2 : ℂ) :=
    (by fun_prop : Continuous fun q : unitInterval × Circle => (1 - (q.1 : ℝ) : ℂ)).mul
      (continuous_subtype_val.comp (hφc.comp continuous_snd))
  let H : C(unitInterval × Circle, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun q => ⟨_, hm q⟩, hmc.subtype_mk hm⟩
  refine ⟨e ⟨0, by simp⟩, ⟨⟨⟨fun q => e (H q), hec.comp H.continuous⟩, fun w => ?_, fun w => ?_⟩⟩⟩
  · refine hι.injective ?_
    show ι (e (H (0, w))) = ι (γ w)
    rw [he, ← hφ]
    exact congrArg d (Subtype.ext (by simp [H]))
  · show e (H (1, w)) = e ⟨0, _⟩
    exact congrArg e (Subtype.ext (by simp [H]))

/-- At every point some closed curve has `2 cosh (ℓ / 2) > 2` and bounds no disc free of
punctures. -/
theorem exists_loop_cosh_gt_two (x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere) :
    ∃ γ : C(Circle, Surface.PointPush.twicePuncturedPlane),
      2 < 2 * Real.cosh (FiniteAreaSpace.lengthFunction γ x.forget / 2) ∧
      ¬ ∃ d : C(Metric.closedBall (0 : ℂ) 1, OnePoint ℂ), IsEmbedding d ∧
        d '' {z | ‖(z : ℂ)‖ = 1} = range (fun s : ℝ =>
          Surface.TwicePuncturedPlane.toSphere (γ (Circle.exp (2 * Real.pi * s)))) ∧
        d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range Surface.TwicePuncturedPlane.toSphere := by
  have hS := Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere
  have : ConnectedSpace Surface.PointPush.twicePuncturedPlane := hS.isOfType.connectedSpace
  obtain ⟨G', C', X, _, _, _, _, _, _, p', cusp', T, m, lam₀, π', -, hπ, hL, hedge⟩ :=
    exists_isLiftOfSide_hasFaceLifts Hyperbolic.Pleated.planeTriangulation
  obtain ⟨γ, q, q', hγ⟩ := exists_curve_lambdaLength hS T hπ hL 0
  refine ⟨γ, (hγ x).1, ?_⟩
  rintro ⟨d, hd, hb, hi⟩
  obtain ⟨s₀, hs⟩ := homotopic_const_of_disc hS.2.1.isEmbedding γ d hd hb hi
  have h0 : FiniteAreaSpace.lengthFunction γ x.forget ≤ 0 := by
    obtain ⟨⟨p, hp⟩, hx⟩ := Quot.exists_rep x.forget
    obtain ⟨⟨Δ, hΔ⟩, -⟩ := id hp
    obtain ⟨z, rfl⟩ := hΔ.2.1.surjective s₀
    exact csInf_le ⟨0, by rintro _ ⟨_, _, _, _, _, _, _, rfl⟩; exact dist_nonneg⟩
      ⟨p, hp, hx, _, ContinuousMap.const ℝ z, hs.symm, fun _ => rfl, (dist_self z).symm⟩
  have h1 : 0 ≤ FiniteAreaSpace.lengthFunction γ x.forget :=
    Real.sInf_nonneg (by rintro _ ⟨_, _, _, _, _, _, _, rfl⟩; exact dist_nonneg)
  have := (hγ x).1
  rw [le_antisymm h0 h1] at this
  simp at this

/-- Two closed curves of the twice-punctured plane with equal points at equal parameters are
equal. -/
theorem eq_of_loop_eq (γ γ' : C(Circle, Surface.PointPush.twicePuncturedPlane))
    (h : ∀ s : ℝ, Surface.TwicePuncturedPlane.toSphere (γ' (Circle.exp (2 * Real.pi * s))) =
      Surface.TwicePuncturedPlane.toSphere (γ (Circle.exp (2 * Real.pi * s)))) : γ' = γ := by
  refine ContinuousMap.ext fun w => ?_
  obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = w := ⟨_, Circle.exp_arg w⟩
  have := h (θ / (2 * Real.pi))
  rw [mul_div_cancel₀ θ (by positivity : 2 * Real.pi ≠ 0)] at this
  exact Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere.2.1.injective this

/-- The sphere without `0`, `1`, `4` and `∞`. -/
def fourPuncturedSphere : Set (OnePoint ℂ) :=
  {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((4 : ℂ) : OnePoint ℂ), OnePoint.infty}ᶜ

/-- A function that vanishes nowhere on a disc has a logarithm there, so it is not injective with
constant modulus on the boundary circle. -/
theorem false_of_log {ρ : ℝ} (d : C(Metric.closedBall (0 : ℂ) 1, OnePoint ℂ)) (hd : IsEmbedding d)
    (hb : d '' {z | ‖(z : ℂ)‖ = 1} = range (circleLoop 0 ρ)) (h : OnePoint ℂ → ℂ)
    (hc : Continuous fun z => h (d z)) (h0 : ∀ z, h (d z) ≠ 0)
    (hinj : InjOn h (range (circleLoop 0 ρ))) (c : ℝ)
    (hn : ∀ p ∈ range (circleLoop 0 ρ), ‖h p‖ = c) : False := by
  classical
  let f : ℂ → ℂ := fun w => if hw : ‖w‖ ≤ 1 then h (d ⟨w, mem_closedBall_zero_iff.2 hw⟩) else 1
  have hfc : ContinuousOn f (Metric.closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hc.congr fun z => by simp [Set.domRestrict_apply, f, mem_closedBall_zero_iff.1 z.2]
  have hf0 : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, f w ≠ 0 := fun w hw => by
    simp only [f, dif_pos (mem_closedBall_zero_iff.1 hw)]
    exact h0 _
  obtain ⟨φ, hφ, hfφ⟩ := ContinuousLog.hasLogOn_of_isCompact_starConvex (isCompact_closedBall _ _)
    ((convex_closedBall (0 : ℂ) 1).starConvex (Metric.mem_closedBall_self zero_le_one))
    (Metric.mem_closedBall_self zero_le_one) hfc hf0
  let g : Metric.closedBall (0 : ℂ) 1 → ℝ := fun z => (φ z).im
  have hgc : Continuous g := Complex.continuous_im.comp hφ.domRestrict
  have hg : InjOn g {z | ‖(z : ℂ)‖ = 1} := by
    intro z hz w hw e
    have hval : ∀ u : Metric.closedBall (0 : ℂ) 1, h (d u) = Complex.exp (φ u) := fun u => by
      rw [← hfφ u u.2]
      simp [f, mem_closedBall_zero_iff.1 u.2]
    have hre : ∀ u : Metric.closedBall (0 : ℂ) 1, ‖(u : ℂ)‖ = 1 → Real.exp (φ u).re = c :=
      fun u hu => by rw [← Complex.norm_exp, ← hval, hn _ (hb ▸ mem_image_of_mem d hu)]
    refine hd.injective (hinj (hb ▸ mem_image_of_mem d hz) (hb ▸ mem_image_of_mem d hw) ?_)
    rw [hval, hval, Complex.ext (Real.exp_injective ((hre z hz).trans (hre w hw).symm)) e]
  -- the circle less one point is connected and takes values on both sides of the middle
  set a : Metric.closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  set b : Metric.closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  set i : Metric.closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
  have ha : a ∈ {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by simp [a]
  have hb' : b ∈ {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by simp [b]
  have hi : i ∈ {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by simp [i]
  have hab : g a ≠ g b := fun e => by
    have := hg ha hb' e
    norm_num [a, b, Subtype.ext_iff] at this
  have hai : g a ≠ g i := fun e => by simpa [a, i, Subtype.ext_iff, Complex.ext_iff] using hg ha hi e
  have hbi : g b ≠ g i := fun e => by simpa [b, i, Subtype.ext_iff, Complex.ext_iff] using hg hb' hi e
  have key : ∀ m x y : Metric.closedBall (0 : ℂ) 1, ‖(m : ℂ)‖ = 1 → ‖(x : ℂ)‖ = 1 → x ≠ m →
      ‖(y : ℂ)‖ = 1 → y ≠ m → g x < g m → g m < g y → False := by
    intro m x y hm hx hxm hy hym h1 h2
    obtain ⟨w, hw, e⟩ := ((MarkedSurface.isPreconnected_circle_diff_singleton_subtype m).image g
      hgc.continuousOn).Icc_subset ⟨x, ⟨hx, hxm⟩, rfl⟩ ⟨y, ⟨hy, hym⟩, rfl⟩ ⟨h1.le, h2.le⟩
    exact hw.2 (hg hw.1 hm e)
  have hne : ∀ {x y : Metric.closedBall (0 : ℂ) 1}, g x ≠ g y → x ≠ y :=
    fun h e => h (congrArg g e)
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hai with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbi with h3 | h3
  all_goals first
    | exact key b a i hb' ha (hne hab) hi (hne hbi.symm) (by linarith) (by linarith)
    | exact key b i a hb' hi (hne hbi.symm) ha (hne hab) (by linarith) (by linarith)
    | exact key a b i ha hb' (hne hab.symm) hi (hne hai.symm) (by linarith) (by linarith)
    | exact key a i b ha hi (hne hai.symm) hb' (hne hab.symm) (by linarith) (by linarith)
    | exact key i a b hi ha (hne hai) hb' (hne hbi) (by linarith) (by linarith)
    | exact key i b a hi hb' (hne hbi) ha (hne hai) (by linarith) (by linarith)

/-- The circle of radius `2` separates `0, 1` from `4, ∞`: it bounds no disc with at most one of
the four punctures. -/
theorem not_disc_circle_two :
    ¬ ∃ d : C(Metric.closedBall (0 : ℂ) 1, OnePoint ℂ), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range (circleLoop 0 2) ∧
      (d '' {z | ‖(z : ℂ)‖ < 1} \ range (Subtype.val : fourPuncturedSphere → OnePoint ℂ)).Subsingleton := by
  classical
  rintro ⟨d, hd, hb, hsub⟩
  rw [Subtype.range_coe] at hsub
  have hcirc : ∀ p ∈ range (circleLoop 0 2), ∃ w : ℂ, ‖w‖ = 2 ∧ (w : OnePoint ℂ) = p := by
    rintro _ ⟨s, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [zero_add, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one]
    norm_num
  have hmiss : ∀ q ∈ fourPuncturedSphereᶜ, q ∈ range d → q ∈ d '' {z | ‖(z : ℂ)‖ < 1} := by
    rintro q hq ⟨z, rfl⟩
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
    · exact ⟨z, h, rfl⟩
    · obtain ⟨w, hw, e⟩ := hcirc _ (hb ▸ mem_image_of_mem d (show z ∈ {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} from h))
      rw [← e] at hq
      simp only [fourPuncturedSphere, compl_compl, mem_insert_iff, mem_singleton_iff,
        OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num at hw
  have hone : ∀ q q', q ∈ fourPuncturedSphereᶜ → q' ∈ fourPuncturedSphereᶜ →
      q ∈ range d → q' ∈ range d → q = q' :=
    fun q q' h h' hr hr' => hsub ⟨hmiss q h hr, h⟩ ⟨hmiss q' h' hr', h'⟩
  have mem : ∀ q, q ∈ ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((4 : ℂ) : OnePoint ℂ),
      OnePoint.infty} : Set (OnePoint ℂ)) → q ∈ fourPuncturedSphereᶜ := fun q hq => by
    simpa [fourPuncturedSphere] using hq
  by_cases h0i : ((0 : ℂ) : OnePoint ℂ) ∉ range d ∧ OnePoint.infty ∉ range d
  · -- the pair `0, ∞`
    let h : OnePoint ℂ → ℂ := fun p => p.getD 1
    have hcoe : ∀ z, ((h (d z) : ℂ) : OnePoint ℂ) = d z := fun z => by
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 fun e => h0i.2 ⟨z, e⟩
      rw [← hw]; rfl
    refine false_of_log d hd hb h ?_ (fun z e => h0i.1 ⟨z, by rw [← hcoe z, e]⟩) ?_ 2 ?_
    · rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
      exact d.continuous.congr fun z => (hcoe z).symm
    · intro p hp q hq e
      obtain ⟨v, -, rfl⟩ := hcirc p hp
      obtain ⟨w, -, rfl⟩ := hcirc q hq
      exact congrArg _ e
    · intro p hp
      obtain ⟨v, hv, rfl⟩ := hcirc p hp
      exact hv
  · -- the pair `1, 4`
    have h1 : ((1 : ℂ) : OnePoint ℂ) ∉ range d := fun hr => by
      rcases not_and_or.1 h0i with h | h <;> rw [not_not] at h
      · simpa using hone _ _ (mem _ (by simp)) (mem _ (by simp)) h hr
      · simpa using hone _ _ (mem _ (by simp)) (mem _ (by simp)) h hr
    have h4 : ((4 : ℂ) : OnePoint ℂ) ∉ range d := fun hr => by
      rcases not_and_or.1 h0i with h | h <;> rw [not_not] at h
      · simpa using hone _ _ (mem _ (by simp)) (mem _ (by simp)) h hr
      · simpa using hone _ _ (mem _ (by simp)) (mem _ (by simp)) h hr
    let h : OnePoint ℂ → ℂ := fun p => p.elim 1 fun z => (z - 1) / (z - 4)
    have hval : ∀ p : OnePoint ℂ, p ≠ ((4 : ℂ) : OnePoint ℂ) → ContinuousAt h p := by
      intro p hp
      induction p using OnePoint.rec with
      | infty =>
        rw [OnePoint.continuousAt_infty']
        show Filter.Tendsto (fun z : ℂ => (z - 1) / (z - 4)) (Filter.coclosedCompact ℂ) (𝓝 1)
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        have hlim : Filter.Tendsto (fun z : ℂ => 1 + 3 * (z - 4)⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
          simpa using tendsto_const_nhds.add
            ((Filter.tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded (4 : ℂ))).const_mul 3)
        refine hlim.congr' ?_
        filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 4] with z hz
        have h4 : z - 4 ≠ 0 := sub_ne_zero.2 fun e => by rw [e] at hz; norm_num at hz
        field_simp
        ring
      | coe z =>
        rw [OnePoint.continuousAt_coe]
        exact ((continuous_id.sub continuous_const).continuousAt.div
          (continuous_id.sub continuous_const).continuousAt
          (sub_ne_zero.2 fun e => hp (congrArg _ e)))
    refine false_of_log d hd hb h
      (continuous_iff_continuousAt.2 fun z =>
        (hval _ fun e => h4 ⟨z, e⟩).comp d.continuous.continuousAt) ?_ ?_ (1 / 2) ?_
    · intro z e
      generalize hp : d z = p at e
      induction p using OnePoint.rec with
      | infty => exact one_ne_zero e
      | coe w =>
        rcases div_eq_zero_iff.1 e with e | e
        · exact h1 ⟨z, by rw [hp, sub_eq_zero.1 e]⟩
        · exact h4 ⟨z, by rw [hp, sub_eq_zero.1 e]⟩
    · intro p hp q hq e
      obtain ⟨v, hv, rfl⟩ := hcirc p hp
      obtain ⟨w, hw, rfl⟩ := hcirc q hq
      have hv4 : v - 4 ≠ 0 := sub_ne_zero.2 fun e => by rw [e] at hv; norm_num at hv
      have hw4 : w - 4 ≠ 0 := sub_ne_zero.2 fun e => by rw [e] at hw; norm_num at hw
      have e' : (v - 1) * (w - 4) = (w - 1) * (v - 4) := (div_eq_div_iff hv4 hw4).1 e
      exact congrArg _ (by linear_combination -e' / 3)
    · intro p hp
      obtain ⟨v, hv, rfl⟩ := hcirc p hp
      have h2 : Complex.normSq v = 4 := by rw [Complex.normSq_eq_norm_sq, hv]; norm_num
      rw [Complex.normSq_apply] at h2
      show ‖(v - 1) / (v - 4)‖ = 1 / 2
      have hv4 : v - 4 ≠ 0 := sub_ne_zero.2 fun e => by rw [e] at hv; norm_num at hv
      rw [norm_div, div_eq_iff (norm_ne_zero_iff.2 hv4), ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
        mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp
      linarith

/-- No disc bounded by the circle of radius `1 / 2` about `0` is free of the punctures. -/
theorem not_subset_circle_zero (d : C(Metric.closedBall (0 : ℂ) 1, OnePoint ℂ)) (hd : IsEmbedding d)
    (hb : d '' {z | ‖(z : ℂ)‖ = 1} = range (circleLoop 0 (1 / 2)))
    (hi : d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range Surface.TwicePuncturedPlane.toSphere) : False := by
  classical
  have hcirc : ∀ p ∈ range (circleLoop 0 (1 / 2)), ∃ w : ℂ, ‖w‖ = 1 / 2 ∧ (w : OnePoint ℂ) = p := by
    rintro _ ⟨s, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [zero_add, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one]
    norm_num
  have hw : ∀ z, ∃ w : ℂ, w ≠ 0 ∧ d z = (w : OnePoint ℂ) := fun z => by
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
    · obtain ⟨w, hw⟩ := hi ⟨z, h, rfl⟩
      exact ⟨(w : ℂ), (Surface.PointPush.mem_twicePuncturedPlane.1 w.2).1, hw.symm⟩
    · obtain ⟨w, hw, e⟩ := hcirc _ (hb ▸ mem_image_of_mem d
        (show z ∈ {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} from h))
      exact ⟨w, fun e => by rw [e, norm_zero] at hw; norm_num at hw, e.symm⟩
  let h : OnePoint ℂ → ℂ := fun p => p.getD 1
  have hcoe : ∀ z, ((h (d z) : ℂ) : OnePoint ℂ) = d z := fun z => by
    obtain ⟨w, -, e⟩ := hw z
    rw [e]; rfl
  refine false_of_log d hd hb h ?_ (fun z e => ?_) ?_ (1 / 2) ?_
  · rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    exact d.continuous.congr fun z => (hcoe z).symm
  · obtain ⟨w, hne, e'⟩ := hw z
    rw [e'] at e
    exact hne e
  · intro p hp q hq e
    obtain ⟨v, -, rfl⟩ := hcirc p hp
    obtain ⟨w, -, rfl⟩ := hcirc q hq
    exact congrArg _ e
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := hcirc p hp
    exact hv

/-- The negative half-axis of the twice-punctured plane. -/
def negativeHalfAxis : Set Surface.PointPush.twicePuncturedPlane :=
  {w | (w : ℂ).im = 0 ∧ (w : ℂ).re < 0}

/-- The negative half-axis, run through from `0` to `∞` over `(0, 1)`. -/
def axisMap (t : ℝ) : OnePoint ℂ :=
  ((-(t / (1 - t)) : ℝ) : ℂ)

/-- The arc over `(0, 1)` is the negative half-axis. -/
theorem preimage_axisMap : Surface.TwicePuncturedPlane.toSphere ⁻¹' (axisMap '' Ioo 0 1) = negativeHalfAxis := by
  ext w
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, e⟩
    have : ((-(t / (1 - t)) : ℝ) : ℂ) = (w : ℂ) := OnePoint.coe_injective e
    refine ⟨?_, ?_⟩ <;> rw [← this]
    · exact Complex.ofReal_im _
    · rw [Complex.ofReal_re]
      exact neg_neg_iff_pos.2 (div_pos h0 (sub_pos.2 h1))
  · rintro ⟨hi, hr⟩
    set x := -(w : ℂ).re with hx
    have hxp : 0 < x := neg_pos.2 hr
    refine ⟨x / (1 + x), ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
    show (((-(x / (1 + x) / (1 - x / (1 + x))) : ℝ) : ℂ) : OnePoint ℂ) = ((w : ℂ) : OnePoint ℂ)
    refine congrArg _ (Complex.ext ?_ ((Complex.ofReal_im _).trans hi.symm))
    rw [Complex.ofReal_re, show x / (1 + x) / (1 - x / (1 + x)) = x by field_simp; ring, hx, neg_neg]

/-- The negative half-axis is the edge `2` of the triangulation by the two half-planes. -/
theorem edgeSet_two : Hyperbolic.Pleated.planeTriangulation.edgeSet 2 = negativeHalfAxis := by
  open Hyperbolic.Pleated in
  ext w
  constructor
  · rintro ⟨f, k, y, hk, hy, rfl⟩
    have hy0 := idealCoord_facts y
    have key : ∀ x : Surface.idealTriangle, (x : Fin 3 → ℝ) 1 = 0 →
        (upperPoint x).im = 0 ∧ (upperPoint x).re < 0 := by
      intro x hx
      refine ⟨upperPoint_im_eq_zero (k := 2) hx, ?_⟩
      obtain ⟨ha, hb, hc, hs, ha', hb', hc'⟩ := idealCoord_facts x
      show planeRe x < 0
      have e : distOne x = distZero x + 1 := by
        simp only [distZero, distOne]
        field_simp
        linarith
      rw [planeRe, e]
      have hp : 0 < distZero x := div_pos (by linarith) hc'
      nlinarith
    change sphereSide f k = 2 at hk
    fin_cases f <;> fin_cases k <;> simp [sphereSide] at hk <;> try exact absurd hk (by decide)
    · exact key y hy
    · have h := key (idealSwap y) (by simpa [idealSwap] using hy)
      refine ⟨?_, ?_⟩
      · show (starRingEnd ℂ (upperPoint (idealSwap y))).im = 0
        rw [Complex.conj_im, h.1, neg_zero]
      · show (starRingEnd ℂ (upperPoint (idealSwap y))).re < 0
        rw [Complex.conj_re]
        exact h.2
  · rintro ⟨hi, hr⟩
    refine ⟨0, 2, planeCoord w, rfl, ?_, ?_⟩
    · show (‖(w : ℂ)‖ + 1 - ‖(w : ℂ) - 1‖) / _ = 0
      have e : (w : ℂ) = ((w : ℂ).re : ℂ) := Complex.ext rfl (by simpa using hi)
      rw [e, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg hr, abs_of_neg (by linarith), div_eq_zero_iff]
      left
      ring
    · exact Subtype.ext ((upperPoint_planeCoord w).trans (Complex.ext rfl (by simp [hi])))

/-- Some point of decorated space gives the negative half-axis the lambda length `3`. -/
theorem exists_point_lambda_three :
    ∃ x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere,
      Real.exp (DecoratedSpace.signedLength x negativeHalfAxis / 2) = 3 := by
  obtain ⟨-, -, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength
    Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere Hyperbolic.Pleated.planeTriangulation
  refine ⟨Ψ.symm fun _ => ⟨3, three_pos⟩, ?_⟩
  rw [← edgeSet_two]
  exact (hΨ _ 2).symm.trans
    (congrArg (fun v : Fin 3 → {r : ℝ // 0 < r} => (v 2 : ℝ)) (Ψ.apply_symm_apply _))

/-- The negative half-axis is an ideal arc. -/
theorem isIdealArc_negativeHalfAxis :
    IsIdealArc Surface.TwicePuncturedPlane.toSphere negativeHalfAxis := by
  have hmem : ∀ t : ℝ, ((-Real.exp t : ℝ) : ℂ) ∈ Surface.PointPush.twicePuncturedPlane := fun t =>
    Surface.PointPush.mem_twicePuncturedPlane.2
      ⟨by exact_mod_cast (neg_ne_zero.2 (Real.exp_ne_zero t)),
        by exact_mod_cast (by linarith [Real.exp_pos t] : (-Real.exp t) ≠ 1)⟩
  let a : C(ℝ, Surface.PointPush.twicePuncturedPlane) := ⟨fun t => ⟨_, hmem t⟩, by fun_prop⟩
  have hr : ∀ t, (a t : ℂ).re < 0 := fun t => by
    show ((-Real.exp t : ℝ) : ℂ).re < 0
    rw [Complex.ofReal_re]
    linarith [Real.exp_pos t]
  have hc : Continuous fun w : {w : Surface.PointPush.twicePuncturedPlane // (w : ℂ).re < 0} =>
      Real.log (-(w.1 : ℂ).re) :=
    (by fun_prop : Continuous fun w : {w : Surface.PointPush.twicePuncturedPlane // (w : ℂ).re < 0} =>
      -(w.1 : ℂ).re).log fun w => by simpa using w.2.ne
  have he : IsEmbedding fun t => (⟨a t, hr t⟩ :
      {w : Surface.PointPush.twicePuncturedPlane // (w : ℂ).re < 0}) :=
    .of_leftInverse (fun t => by
      show Real.log (-((-Real.exp t : ℝ) : ℂ).re) = t
      rw [Complex.ofReal_re, neg_neg, Real.log_exp]) hc (a.continuous.subtype_mk hr)
  have hrange : range a = negativeHalfAxis := by
    refine Subset.antisymm ?_ fun w hw => ⟨Real.log (-(w : ℂ).re), Subtype.ext ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨Complex.ofReal_im _, hr t⟩
    · show ((-Real.exp (Real.log (-(w : ℂ).re)) : ℝ) : ℂ) = w
      rw [Real.exp_log (neg_pos.2 hw.2), neg_neg]
      exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hw.1.symm)
  have h0 : Filter.Tendsto (fun t => Surface.TwicePuncturedPlane.toSphere (a t)) Filter.atBot
      (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
    refine (OnePoint.continuous_coe.tendsto 0).comp ?_
    simpa [a, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_exp_atBot.neg
  have hinf : Filter.Tendsto (fun t => Surface.TwicePuncturedPlane.toSphere (a t)) Filter.atTop
      (𝓝 OnePoint.infty) := by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    exact Real.tendsto_exp_atTop.congr fun t => by simp [a]
  refine ⟨a, IsEmbedding.subtypeVal.comp he, hrange,
    ⟨_, Surface.TwicePuncturedPlane.coe_zero_notMem_range_toSphere, h0⟩,
    ⟨_, fun ⟨w, hw⟩ => OnePoint.coe_ne_infty _ hw, hinf⟩, ?_⟩
  rintro ⟨d, hd, hb, -⟩
  have hin : ∀ t, Surface.TwicePuncturedPlane.toSphere (a t) ∈
      closure (Surface.TwicePuncturedPlane.toSphere '' negativeHalfAxis) :=
    fun t => subset_closure ⟨_, hrange ▸ ⟨t, rfl⟩, rfl⟩
  have hcl : ∀ p ∈ closure (Surface.TwicePuncturedPlane.toSphere '' negativeHalfAxis),
      ∀ w : ℂ, p = (w : OnePoint ℂ) → w.im = 0 ∧ w.re ≤ 0 := by
    intro p hp w hw
    subst hw
    have : w ∈ closure {v : ℂ | v.im = 0 ∧ v.re ≤ 0} := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      refine closure_mono ?_ hp
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨(v : ℂ), ⟨hv.1, hv.2.le⟩, rfl⟩
    rwa [(show IsClosed {v : ℂ | v.im = 0 ∧ v.re ≤ 0} from
      (isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le Complex.continuous_re continuous_const)).closure_eq] at this
  obtain ⟨z₀, hz₀, hdz₀⟩ := hb.symm ▸ hin 0
  have hP := (MarkedSurface.isPreconnected_circle_diff_singleton_subtype z₀).image d
    d.continuous.continuousOn
  rw [image_sdiff hd.injective, hb, image_singleton, hdz₀] at hP
  set K₁ : Set (OnePoint ℂ) := (↑) '' Metric.closedBall (0 : ℂ) 1
  set K₂ : Set (OnePoint ℂ) := ((↑) '' Metric.ball (0 : ℂ) 1)ᶜ
  have e0 : Surface.TwicePuncturedPlane.toSphere (a 0) = ((-1 : ℂ) : OnePoint ℂ) :=
    congrArg (fun c : ℂ => (c : OnePoint ℂ)) (by simp [a])
  rw [e0] at hP
  obtain ⟨p, ⟨hpC, hpne⟩, ⟨w, hw, rfl⟩, hK⟩ := isPreconnected_closed_iff.1 hP K₁ K₂
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).isClosed_compl
    (fun p _ => by
      by_cases hp : p ∈ (↑) '' Metric.ball (0 : ℂ) 1
      · exact Or.inl (image_mono Metric.ball_subset_closedBall hp)
      · exact Or.inr hp)
    ⟨((0 : ℂ) : OnePoint ℂ), ⟨mem_closure_of_tendsto h0 (.of_forall fun t => ⟨_, hrange ▸ ⟨t, rfl⟩, rfl⟩),
      by simp⟩, 0, by simp, rfl⟩
    ⟨OnePoint.infty, ⟨mem_closure_of_tendsto hinf (.of_forall fun t => ⟨_, hrange ▸ ⟨t, rfl⟩, rfl⟩),
      OnePoint.infty_ne_coe _⟩, by rintro ⟨v, -, hv⟩; exact OnePoint.coe_ne_infty _ hv⟩
  obtain ⟨hi, hre⟩ := hcl _ hpC w rfl
  have h1 : ‖w‖ = 1 := le_antisymm (by simpa using hw)
    (not_lt.1 fun h => hK ⟨w, by simpa using h, rfl⟩)
  have e : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl hi
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hre] at h1
  refine hpne (congrArg _ (Complex.ext ?_ (by simpa using hi)))
  simp only [Complex.neg_re, Complex.one_re]
  linarith

end Skein.RogerYang.ClassicalExample

end
