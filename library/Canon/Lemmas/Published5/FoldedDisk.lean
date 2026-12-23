/-
A map of the disk that is constant on the upper half of the circle, and families for which it is the
only holomorphic map.
-/
import Canon.Lemmas.Published5.BrokenStrips
import Canon.Lemmas.Published5.RectangleStrip
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The folded disk

The map `x + i y ↦ exp (i x) (y - √(1 - x²))` of the disk is zero on the upper half of the circle,
so that it is a rectangle of every height.  For the families that are zero off its graph it is the
only holomorphic rectangle with these vertices.
-/

noncomputable section

open Set Metric Filter HeegaardFloer FloerAnalysis
open scoped Topology Manifold ContDiff

namespace Published5

/-- The map `x + i y ↦ exp (i x) (y - √(1 - x²))`. -/
def foldFun (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * z.re) * (z.im - √(1 - z.re ^ 2) : ℝ)

/-- This map on the closed disk. -/
def foldedDisk : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => foldFun z, by unfold foldFun; fun_prop⟩

/-- It is smooth inside. -/
theorem contDiffAt_foldFun {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ContDiffAt ℝ ∞ foldFun z := by
  have h1 : 1 - z.re ^ 2 ≠ 0 := by
    have h2 := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
    nlinarith [sq_abs z.re, abs_nonneg z.re]
  have hre : ContDiffAt ℝ ∞ (fun z : ℂ => z.re) z := Complex.reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ ∞ (fun z : ℂ => z.im) z := Complex.imCLM.contDiff.contDiffAt
  have hof : ∀ {f : ℂ → ℝ}, ContDiffAt ℝ ∞ f z → ContDiffAt ℝ ∞ (fun z => (f z : ℂ)) z := fun h =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp z h
  exact (contDiffAt_const.mul (hof hre)).cexp.mul
    (hof (him.sub ((contDiffAt_const.sub (hre.pow 2)).sqrt h1)))

/-- Its derivatives do not vanish. -/
theorem fderiv_foldFun_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    fderiv ℝ foldFun z Complex.I ≠ 0 ∧ fderiv ℝ foldFun z 1 ≠ 0 := by
  have hd : DifferentiableAt ℝ foldFun z := (contDiffAt_foldFun hz).differentiableAt (by simp)
  have h1 : 0 < 1 - z.re ^ 2 := by
    have h2 := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
    nlinarith [sq_abs z.re, abs_nonneg z.re]
  have h2 : z.im - √(1 - z.re ^ 2) < 0 := by
    have h3 : z.re ^ 2 + z.im ^ 2 < 1 := by
      have := mem_ball_zero_iff.1 hz
      have h4 := Complex.sq_norm z
      rw [Complex.normSq_apply] at h4
      nlinarith [norm_nonneg z]
    rw [sub_neg]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  constructor
  · have h3 : HasLineDerivAt ℝ foldFun (Complex.exp (Complex.I * z.re)) z Complex.I := by
      unfold HasLineDerivAt foldFun
      have h4 : HasDerivAt (fun t : ℝ => ((t + (z.im - √(1 - z.re ^ 2)) : ℝ) : ℂ)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).add_const (z.im - √(1 - z.re ^ 2))).ofReal_comp
      have h5 := h4.const_mul (Complex.exp (Complex.I * z.re))
      rw [mul_one] at h5
      refine h5.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp
      ring_nf
    rw [← hd.lineDeriv_eq_fderiv, h3.lineDeriv]
    exact Complex.exp_ne_zero _
  · have h3 : HasLineDerivAt ℝ foldFun (Complex.exp (Complex.I * z.re) *
        ((z.im - √(1 - z.re ^ 2) : ℝ) * Complex.I + (z.re / √(1 - z.re ^ 2) : ℝ))) z 1 := by
      have e1 : HasDerivAt (fun t : ℝ => z.re + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
      have e2 : HasDerivAt (fun t : ℝ => z.im - √(1 - (z.re + t) ^ 2))
          (z.re / √(1 - z.re ^ 2)) 0 := by
        have e3 : HasDerivAt (fun t : ℝ => 1 - (z.re + t) ^ 2) (-(2 * z.re)) 0 := by
          simpa using (e1.pow 2).const_sub 1
        have e4 := (e3.sqrt (by simpa using h1.ne')).const_sub z.im
        simp only [add_zero] at e4
        exact e4.congr_deriv (by rw [neg_div, neg_neg, mul_div_mul_left _ _ two_ne_zero])
      have e5 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (z.re + t : ℝ)))
          (Complex.exp (Complex.I * z.re) * Complex.I) 0 := by
        simpa using (e1.ofReal_comp.const_mul Complex.I).cexp
      have e6 := e5.mul e2.ofReal_comp
      simp only [add_zero] at e6
      exact (e6.congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [foldFun])
    rw [← hd.lineDeriv_eq_fderiv, h3.lineDeriv]
    refine mul_ne_zero (Complex.exp_ne_zero _) fun h => h2.ne ?_
    simpa using congrArg Complex.im h

/-- A map whose derivative in the direction `i` is zero has equal values at `-i` and `i`. -/
theorem eq_of_fderiv_I_eq_zero {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1))
    (hs : DifferentiableOn ℝ f (ball 0 1)) (h0 : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ f z Complex.I = 0) :
    f (-Complex.I) = f Complex.I := by
  have hm : ∀ t ∈ Icc (-1 : ℝ) 1, (t * Complex.I : ℂ) ∈ closedBall (0 : ℂ) 1 := fun t ht => by
    simpa [abs_le] using ht
  have key : ∀ L : ℂ →L[ℝ] ℝ, L (f (-Complex.I)) = L (f Complex.I) := fun L => by
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => L (f (t * Complex.I)))
      (fun _ => 0) (by norm_num : (-1 : ℝ) < 1)
      (L.continuous.comp_continuousOn (hc.comp (by fun_prop) hm)) fun t ht => by
        have hz : (t * Complex.I : ℂ) ∈ ball (0 : ℂ) 1 := by simpa [abs_lt] using ht
        have h1 : HasDerivAt (fun t : ℝ => (t * Complex.I : ℂ)) Complex.I t := by
          simpa using (hasDerivAt_id t).ofReal_comp.mul_const Complex.I
        have h2 := (hs.differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt.comp_hasDerivAt t h1
        rw [h0 _ hz] at h2
        exact (L.hasFDerivAt.comp_hasDerivAt t h2).congr_deriv (map_zero L)
    have h3 : (1 : ℝ) - -1 ≠ 0 := by norm_num
    rw [eq_comm, div_eq_zero_iff] at hc
    have := hc.resolve_right h3
    simp only [Complex.ofReal_neg, Complex.ofReal_one, one_mul, neg_mul] at this
    linarith
  exact Complex.ext (key Complex.reCLM) (key Complex.imCLM)

/-- A map that has derivative zero in the direction `i` wherever it differs from the folded disk is
the folded disk, or it has equal values at `-i` and `i`. -/
theorem eq_foldFun {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1))
    (hs : ContDiffOn ℝ ∞ f (ball 0 1))
    (hf : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ foldFun z → fderiv ℝ f z Complex.I = 0) :
    f (-Complex.I) = f Complex.I ∨ EqOn f foldFun (closedBall 0 1) := by
  have hs' : ContDiffOn ℝ ∞ foldFun (ball 0 1) := fun z hz =>
    (contDiffAt_foldFun hz).contDiffWithinAt
  have hD : ∀ {g : ℂ → ℂ}, ContDiffOn ℝ ∞ g (ball 0 1) → ∀ z ∈ ball (0 : ℂ) 1,
      ContinuousAt (fun z => fderiv ℝ g z Complex.I) z := fun hg z hz =>
    ((hg.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt
      (isOpen_ball.mem_nhds hz)).clm_apply continuousAt_const
  have hdf : ∀ {g : ℂ → ℂ}, ContDiffOn ℝ ∞ g (ball 0 1) → ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt (fun t : ℝ => g (z + t * Complex.I)) (fderiv ℝ g z Complex.I) 0 :=
      fun {g} hg z hz => by
    have h1 : HasDerivAt (fun t : ℝ => (z + t * Complex.I : ℂ)) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add z
    have h2 : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) * Complex.I) := by
      simpa using ((hg.differentiableOn (by simp)).differentiableAt
        (isOpen_ball.mem_nhds hz)).hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have key : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ f z Complex.I = 0 →
      ∀ᶠ z' in 𝓝 z, fderiv ℝ f z' Complex.I = 0 := by
    intro z hz h0
    have hb := isOpen_ball.mem_nhds hz
    by_cases hfz : f z = foldFun z
    · have h1 : fderiv ℝ f z Complex.I - fderiv ℝ foldFun z Complex.I ≠ 0 := by
        rw [h0, zero_sub, neg_ne_zero]
        exact (fderiv_foldFun_ne_zero hz).1
      filter_upwards [hb, ((hD hs z hz).sub (hD hs' z hz)).eventually_ne h1] with z' hz' h2
      by_contra h3
      have h4 : f z' = foldFun z' := not_not.1 fun h => h3 (hf z' hz' h)
      have h5 := ((hdf hs z' hz').sub (hdf hs' z' hz')).eventually_ne (c := 0) h2
      have h6 : Tendsto (fun t : ℝ => (z' + t * Complex.I : ℂ)) (𝓝[≠] 0) (𝓝 z') :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
      refine h3 (tendsto_nhds_unique ((hD hs z' hz').tendsto.comp h6)
        (tendsto_const_nhds.congr' ?_))
      filter_upwards [h5, h6.eventually (isOpen_ball.mem_nhds hz')] with t h7 h8
      exact (hf _ h8 (sub_ne_zero.1 h7)).symm
    · have h1 : ContinuousAt f z := hc.continuousAt (mem_of_superset hb ball_subset_closedBall)
      have h2 := (contDiffAt_foldFun hz).continuousAt
      filter_upwards [hb, (h1.sub h2).eventually_ne (sub_ne_zero.2 hfz)] with z' hz' h3
      exact hf z' hz' (sub_ne_zero.1 h3)
  have h0 : ∀ z, (∀ᶠ z' in 𝓝 z, fderiv ℝ f z' Complex.I = 0) → fderiv ℝ f z Complex.I = 0 :=
    fun z h => h.self_of_nhds
  have hN : IsOpen (ball (0 : ℂ) 1 ∩ {z | fderiv ℝ f z Complex.I ≠ 0}) :=
    isOpen_iff_mem_nhds.2 fun z hz => inter_mem (isOpen_ball.mem_nhds hz.1)
      ((hD hs z hz.1).eventually_ne hz.2)
  rcases IsPreconnected.subset_or_subset hN
    (isOpen_setOfPred_eventually_nhds (p := fun z => fderiv ℝ f z Complex.I = 0))
    (disjoint_left.2 fun z hz hz' => hz.2 (h0 z hz'))
    (fun z hz => (em (fderiv ℝ f z Complex.I = 0)).symm.imp (fun h => ⟨hz, h⟩) (key z hz))
    (convex_ball (0 : ℂ) 1).isPreconnected with h | h
  · refine Or.inr ?_
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hc ⊢
    refine EqOn.of_subset_closure (fun z hz => not_not.1 fun h' => (h hz).2 (hf z hz h')) hc
      ?_ subset_closure subset_rfl
    unfold foldFun
    fun_prop
  · exact Or.inl (eq_of_fderiv_I_eq_zero hc (hs.differentiableOn (by simp)) fun z hz =>
      h0 z (h hz))

/-- The structures at the points of the graph of the folded disk that carry its derivative in the
direction `1` to that in the direction `i`, and zero off the graph. -/
def foldedDiskFamily (z x : ℂ) : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
  open Classical in
  ((if x = foldFun z then fderiv ℝ foldFun z Complex.I / fderiv ℝ foldFun z 1 else 0) •
    ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

/-- Their values off the graph and on it. -/
theorem foldedDiskFamily_apply {z x : ℂ} (v : ℂ) :
    (x ≠ foldFun z → foldedDiskFamily z x v = (0 : ℂ)) ∧ (x = foldFun z →
      foldedDiskFamily z x v = fderiv ℝ foldFun z Complex.I / fderiv ℝ foldFun z 1 * v) := by
  classical
  have h : foldedDiskFamily z x v =
      (if x = foldFun z then fderiv ℝ foldFun z Complex.I / fderiv ℝ foldFun z 1 else 0) * v := by
    rw [foldedDiskFamily]
    congr!
  exact ⟨fun h' => by rw [h, if_neg h', zero_mul], fun h' => by rw [h, if_pos h']⟩

/-- For these structures the folded disk is the only holomorphic map with different values at `-i`
and `i`. -/
theorem isHolomorphic_foldedDiskFamily_iff {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : diskExtension u (-Complex.I) ≠ diskExtension u Complex.I) :
    (ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (diskExtension u) (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension u) z Complex.I =
        foldedDiskFamily z (diskExtension u z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension u) z (1 : ℂ))) ↔ u = foldedDisk := by
  simp only [mfderiv_eq_fderiv, contMDiffOn_iff_contDiffOn]
  constructor
  · rintro ⟨hs, h⟩
    refine ContinuousMap.ext fun z => ?_
    have := (eq_foldFun StripDisc.continuousOn_diskExtension hs fun z hz h' =>
      (h z hz).trans ((foldedDiskFamily_apply _).1 h')).resolve_left hu z.2
    rwa [StripDisc.diskExtension_apply z.2] at this
  · rintro rfl
    have he : EqOn (diskExtension foldedDisk) foldFun (ball 0 1) := fun z hz =>
      dif_pos (ball_subset_closedBall hz)
    have he' : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (diskExtension foldedDisk) z = fderiv ℝ foldFun z :=
      fun z hz => (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).fderiv_eq
    refine ⟨ContDiffOn.congr (fun z hz => (contDiffAt_foldFun hz).contDiffWithinAt) he,
      fun z hz => ?_⟩
    rw [he' z hz]
    exact (((foldedDiskFamily_apply _).2 (he hz)).trans
      (div_mul_cancel₀ _ (fderiv_foldFun_ne_zero hz).2)).symm

/-- For the zero family a holomorphic map has equal values at `-i` and `i`. -/
theorem eq_of_isHolomorphic_zero {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (diskExtension u) (ball 0 1))
    (h : ∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension u) z Complex.I = 0) :
    diskExtension u (-Complex.I) = diskExtension u Complex.I := by
  simp only [mfderiv_eq_fderiv, contMDiffOn_iff_contDiffOn] at hs h
  exact eq_of_fderiv_I_eq_zero StripDisc.continuousOn_diskExtension
    (hs.differentiableOn (by simp)) h

/-! ### The class of the folded disk -/

/-- The subsets of the plane for the folded disk: the last two edges go to zero. -/
abbrev foldSets : Fin 4 → Set ℂ :=
  ![univ, univ, {0}, {0}]

/-- The folded disk is zero on the upper half of the circle, and `-2` at `-i`. -/
theorem foldFun_of_im_nonneg {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.im → foldFun z = 0) ∧ (z = -Complex.I → foldFun z = -2) := by
  constructor
  · intro h
    have h1 : 1 - z.re ^ 2 = z.im ^ 2 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at this
      linarith
    rw [foldFun, h1, Real.sqrt_sq h, sub_self, Complex.ofReal_zero, mul_zero]
  · rintro rfl
    norm_num [foldFun]

/-- The folded disk is a rectangle of every height. -/
theorem isWhitneyRectangle_foldedDisk {h : ℝ} (hh : 0 < h) : IsWhitneyRectangle h (foldSets 0)
    (foldSets 1) (foldSets 2) (foldSets 3) (-2) 0 0 0 foldedDisk := by
  have h0 : ‖fourthVertex h‖ = 1 ∧ 0 ≤ (fourthVertex h).im := by
    have h1 := im_fourthVertex_le_iff.2 hh.le
    rw [← coe_stripPoint_zero 0, coe_stripPoint_zero_zero, Complex.neg_im, Complex.one_im,
      neg_zero] at h1
    exact ⟨coe_stripPoint_zero h ▸ (norm_stripPoint_edge h).1.1, h1⟩
  refine ⟨hh, ⟨fun z hz => (foldFun_of_im_nonneg (by simp [hz])).2 hz,
    fun z hz => (foldFun_of_im_nonneg (by simp [hz])).1 (by simp [hz]),
    fun z hz => (foldFun_of_im_nonneg (hz ▸ h0.1)).1 (hz ▸ h0.2),
    fun z hz => (foldFun_of_im_nonneg (by simp [hz])).1 (by simp [hz])⟩, fun _ _ _ => mem_univ _,
    fun z hz _ => ⟨fun _ => mem_univ _, fun hi _ => (foldFun_of_im_nonneg hz).1 hi,
      fun hi => (foldFun_of_im_nonneg hz).1 (h0.2.trans hi)⟩⟩

/-- The homotopy class of the folded disk. -/
def foldClass : RectangleClass (foldSets 0) (foldSets 1) (foldSets 2) (foldSets 3) (-2) 0 0 0 :=
  Quotient.mk _ ⟨(1, foldedDisk), isWhitneyRectangle_foldedDisk one_pos⟩

/-- The folded disks of all heights are in this class. -/
theorem mk_foldedDisk {h : ℝ} (hh : 0 < h) :
    Quotient.mk _ ⟨(h, foldedDisk), isWhitneyRectangle_foldedDisk hh⟩ = foldClass := by
  have hF : Continuous fun m : Ioi (0 : ℝ) =>
      (⟨(m, foldedDisk), isWhitneyRectangle_foldedDisk m.2⟩ :
        WhitneyRectangle (foldSets 0) (foldSets 1) (foldSets 2) (foldSets 3) (-2) 0 0 0) :=
    Continuous.subtype_mk (by fun_prop) _
  have hj : Joined (⟨h, hh⟩ : Ioi (0 : ℝ)) ⟨1, mem_Ioi.2 one_pos⟩ :=
    (isPathConnected_iff_pathConnectedSpace.1
      ((convex_Ioi (0 : ℝ)).isPathConnected nonempty_Ioi)).joined _ _
  exact Quotient.sound (hj.map hF)

/-- The structures of the folded disk for the heights in `S`, and zero for the others. -/
def foldRectangles (S : Set ℝ) :
    ℝ → ℂ → ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
  open Classical in fun h => if h ∈ S then foldedDiskFamily else 0

/-- The holomorphic rectangles in the class are the folded disks of the heights in `S`. -/
theorem rectangleModuli_foldClass (S : Set ℝ) :
    rectangleModuli 𝓘(ℝ, ℂ) (foldRectangles S) foldClass =
      {p | p.1 ∈ S ∧ 0 < p.1 ∧ p.2 = foldedDisk} := by
  have hv : ∀ {h : ℝ} {u : C(closedBall (0 : ℂ) 1, ℂ)}, IsWhitneyRectangle h (foldSets 0)
      (foldSets 1) (foldSets 2) (foldSets 3) (-2) 0 0 0 u →
        diskExtension u (-Complex.I) = -2 ∧ diskExtension u Complex.I = 0 := fun hu =>
    ⟨(StripDisc.diskExtension_apply (by simp)).trans (hu.2.1.1 _ rfl),
      (StripDisc.diskExtension_apply (by simp)).trans (hu.2.1.2.2.2 _ rfl)⟩
  ext ⟨h, u⟩
  constructor
  · rintro ⟨hu, -, hs, hJ⟩
    have hne : diskExtension u (-Complex.I) ≠ diskExtension u Complex.I := by
      rw [(hv hu).1, (hv hu).2]
      norm_num
    by_cases hS : h ∈ S
    · have e : foldRectangles S h = foldedDiskFamily := if_pos hS
      simp only [e] at hJ
      exact ⟨hS, hu.1, (isHolomorphic_foldedDiskFamily_iff hne).1 ⟨hs, hJ⟩⟩
    · have e : foldRectangles S h = 0 := if_neg hS
      simp only [e] at hJ
      exact absurd (eq_of_isHolomorphic_zero hs hJ) hne
  · rintro ⟨hS, hh, rfl⟩
    have hu := isWhitneyRectangle_foldedDisk hh
    have hne : diskExtension foldedDisk (-Complex.I) ≠ diskExtension foldedDisk Complex.I := by
      rw [(hv hu).1, (hv hu).2]
      norm_num
    have e : foldRectangles S h = foldedDiskFamily := if_pos hS
    refine ⟨hu, mk_foldedDisk hh, ?_⟩
    simp only [e]
    exact (isHolomorphic_foldedDiskFamily_iff hne).2 rfl

end Published5

end
