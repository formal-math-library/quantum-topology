import Canon.Other.Proofs.Lemmas.Knot.Linking.ComplementWinding
import Canon.Other.Proofs.Lemmas.Knot.Linking.MeridianLoop
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.CircleTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.TwistStep
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnknotSurgeryMove
import Canon.Other.Proofs.Lemmas.Skein.LinkingForm.ArcWinding

/-!
# Linking numbers after full twists

Two closed curves that miss the wall of a twist gain `j` times the product of their linking
numbers with the unit circle from `j` full twists. The phase of the twisted curve, pulled back and
multiplied by a power of the phase of the circle, extends over the wall, so it winds along a loop
by a multiple of the linking with the curve; a small meridian of the curve shows that the
multiple is one. Hence the linking matrix under the removal of a circle framed `±1`.

## Main results

* `Canon.linkingNumber_fullTwist`
* `Canon.SpatialFramedLink.IsCircleTwistVia.linkingMatrix_eq`
-/

noncomputable section

open Set Filter Complex Function
open scoped Topology Real ContDiff

namespace Canon

open WallTube HopfPair

private abbrev E := EuclideanSpace ℝ (Fin 3)

private lemma hasLogShift_zpow {f : ℝ → ℂ} {k : ℤ} (h : HasLogShift f k) (n : ℤ) :
    HasLogShift (fun t => f t ^ n) (n * k) := by
  obtain ⟨θ, hθ, eθ, pθ⟩ := h
  exact ⟨fun t => n * θ t, continuous_const.mul hθ, fun t => by rw [exp_int_mul, eθ],
    fun t => by simp only [pθ]; push_cast; ring⟩

variable {η : ℝ} {γ δ : ℝ → E} {j : ℤ}

private lemma horizontalCircle_mem (s : ℝ) : horizontalCircle s ∈ horizontalUnitCircle :=
  ⟨by simp [horizontalCircle], by simp [horizontalCircle]⟩

private lemma one_lt_norm (h : ∀ t, γ t ∉ solid η) (t : ℝ) : 1 < ‖meridianCoord η (γ t)‖ :=
  not_le.1 (h t)

/-- A twist carries disjoint loops off the wall to disjoint loops. -/
private lemma areDisjointLoops_fullTwist (h : AreDisjointLoops γ δ)
    (hγ : ∀ t, γ t ∉ twistWall) (hδ : ∀ t, δ t ∉ twistWall) (j : ℤ) :
    AreDisjointLoops (fun t => fullTwist j (γ t)) (fun t => fullTwist j (δ t)) where
  contDiff_left := contDiff_iff_contDiffAt.2 fun t =>
    ((contDiffAt_fullTwist j (hγ t)).of_le (by simp)).comp t h.contDiff_left.contDiffAt
  contDiff_right := contDiff_iff_contDiffAt.2 fun t =>
    ((contDiffAt_fullTwist j (hδ t)).of_le (by simp)).comp t h.contDiff_right.contDiffAt
  periodic_left := fun t => congrArg (fullTwist j) (h.periodic_left t)
  periodic_right := fun t => congrArg (fullTwist j) (h.periodic_right t)
  apply_ne s t e := h.apply_ne s t (fullTwist_injective j e)

/-- Loops off a solid torus around the wall miss the horizontal circle. -/
private lemma areDisjointLoops_circle (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hd : ContDiff ℝ 1 γ)
    (hp : Periodic γ 1) (hγ : ∀ t, γ t ∉ solid η) : AreDisjointLoops horizontalCircle γ :=
  ⟨contDiff_horizontalCircle, hd, periodic_horizontalCircle, hp, fun s t e => hγ t (by
    have h0 := (meridianCoord_eq_zero_iff hη).2 (show γ t ∈ horizontalUnitCircle from
      e ▸ horizontalCircle_mem s)
    show ‖meridianCoord η (γ t)‖ ≤ 1
    rw [h0, norm_zero]
    exact zero_le_one)⟩

/-- A twist keeps the winding around the horizontal circle. -/
private lemma hasLogShift_circle_fullTwist (hη : η ∈ Ioc (0 : ℝ) (1 / 2))
    (hd : ContDiff ℝ 1 γ) (hp : Periodic γ 1) (hγ : ∀ t, γ t ∉ solid η) (j : ℤ) :
    HasLogShift (fun t => gaussPhase horizontalCircle (fullTwist j (γ t)))
      (linkingNumber (areDisjointLoops_circle hη hd hp hγ)) := by
  set σ := fun u : ℝ => Real.smoothTransition u
  have hTc : Continuous fun t => fullTwist j (γ t) := continuous_iff_continuousAt.2 fun t =>
    (contDiffAt_fullTwist j (SpatialFramedLink.notMem_twistWall_of_le hη
      (one_lt_norm hγ t).le)).continuousAt.comp hd.continuous.continuousAt
  have hne : ∀ (u t : ℝ) s, horizontalCircle s ≠ (1 - σ u) • γ t + σ u • fullTwist j (γ t) :=
    fun u t s e => by
      by_cases h : γ t 0 ^ 2 + γ t 1 ^ 2 < 1
      · have hT := (fullTwist_radius j (γ t)).trans_lt h
        have h0 := congrArg (fun x : E => x 0) e
        have h1 := congrArg (fun x : E => x 1) e
        simp [horizontalCircle] at h0 h1
        have hσ0 : 0 ≤ σ u := Real.smoothTransition.nonneg u
        have hσ1 : σ u ≤ 1 := Real.smoothTransition.le_one u
        set x := γ t 0
        set y := γ t 1
        set X := fullTwist j (γ t) 0
        set Y := fullTwist j (γ t) 1
        set v := σ u
        have hlt : (1 - v) * (x ^ 2 + y ^ 2) + v * (X ^ 2 + Y ^ 2) < 1 := by
          rcases hσ0.eq_or_lt with h' | h'
          · rw [← h']; linarith
          · nlinarith [mul_lt_mul_of_pos_left hT h', mul_nonneg (sub_nonneg.2 hσ1) (sub_pos.2 h).le]
        have hconv : ((1 - v) * x + v * X) ^ 2 + ((1 - v) * y + v * Y) ^ 2 ≤
            (1 - v) * (x ^ 2 + y ^ 2) + v * (X ^ 2 + Y ^ 2) := by
          nlinarith [mul_nonneg (mul_nonneg hσ0 (sub_nonneg.2 hσ1))
            (add_nonneg (sq_nonneg (x - X)) (sq_nonneg (y - Y)))]
        rw [← h0, ← h1] at hconv
        linarith [Real.sin_sq_add_cos_sq (2 * π * s)]
      · rw [fullTwist_of_one_le_radius j (not_lt.1 h), ← add_smul, sub_add_cancel, one_smul] at e
        exact (areDisjointLoops_circle hη hd hp hγ).apply_ne s t e
  have := hasLogShift_of_homotopy (a := 0)
    (F := fun u t => gaussPhase horizontalCircle ((1 - σ u) • γ t + σ u • fullTwist j (γ t)))
    (continuous_gaussPhase_comp contDiff_horizontalCircle periodic_horizontalCircle
      (((continuous_const.sub (Real.smoothTransition.continuous.comp continuous_fst)).smul
        (hd.continuous.comp continuous_snd)).add
          ((Real.smoothTransition.continuous.comp continuous_fst).smul
            (hTc.comp continuous_snd)))
      fun p s => hne p.1 p.2 s)
    (fun u t => by simp [hp t]) (fun u t => gaussPhase_ne_zero _ _)
    (by simpa [σ] using hasLogShift_gaussPhase (areDisjointLoops_circle hη hd hp hγ)) 1
  simpa [σ] using this

/-- The phase of a twisted knot, pulled back and corrected by the phase of the circle: along the
loops off a solid torus around the wall the linking number after the twist is affine in the one
before. -/
private lemma exists_linkingNumber_fullTwist (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (K : Link)
    (i : Fin K.numComponents) (hone : ∀ k, k = i) (hK : ∀ t, K.curve i t ∉ solid η) (j : ℤ) :
    ∃ q : ℤ, ∀ (γ : ℝ → E) (h : AreDisjointLoops γ (K.curve i)) (hγ : ∀ t, γ t ∉ solid η),
      linkingNumber (areDisjointLoops_fullTwist h
          (fun t => SpatialFramedLink.notMem_twistWall_of_le hη (one_lt_norm hγ t).le)
          (fun t => SpatialFramedLink.notMem_twistWall_of_le hη (one_lt_norm hK t).le) j) =
        q * linkingNumber h +
          j * (linkingNumber (areDisjointLoops_circle hη h.contDiff_left h.periodic_left hγ) *
            linkingNumber (areDisjointLoops_circle hη h.contDiff_right h.periodic_right hK)) := by
  classical
  set δ := K.curve i
  have hwδ : ∀ t, δ t ∉ twistWall := fun t =>
    SpatialFramedLink.notMem_twistWall_of_le hη (one_lt_norm hK t).le
  have hδc : ContDiff ℝ 1 δ := (K.smooth i).of_le (by simp)
  set δ' := fun t => fullTwist j (δ t) with hδ'
  have hδ'c : ContDiff ℝ 1 δ' := contDiff_iff_contDiffAt.2 fun t =>
    ((contDiffAt_fullTwist j (hwδ t)).of_le (by simp)).comp t hδc.contDiffAt
  have hδ'p : Periodic δ' 1 := fun t => congrArg (fullTwist j) (K.periodic i t)
  have hout : ∀ s, δ' s ∉ solid η := fun s hs => hK s (by
    show ‖meridianCoord η (δ s)‖ ≤ 1
    rw [← meridianCoord_fullTwist j]; exact hs)
  have hsol : ∀ x ∈ solid η, ∀ s, δ' s ≠ x := fun x hx s e => hout s (e ▸ hx)
  set g := gaussPhase δ' with hg
  have hgs : ContinuousOn g (solid η) := (continuousOn_gaussPhase hδ'c hδ'p).mono hsol
  obtain ⟨H, b, a, hH⟩ := exists_isCoverLog hη (hgs.mono fun x hx => hx.1)
    fun x _ => gaussPhase_ne_zero _ x
  obtain rfl : a = 0 := by
    have := hH.meridian 0 0 0
    simp only [zero_add] at this
    exact this.unique (hasLogShift_meridian_solid hη hgs (fun x _ => gaussPhase_ne_zero _ x) 0)
  -- the winding along the longitude is the linking with the circle
  have hb : b = linkingNumber (areDisjointLoops_circle hη hδc (K.periodic i) hK) := by
    have hmem : ∀ u t : ℝ,
        tubePoint η (2 * π * t) ((Real.smoothTransition u : ℝ) * I) ∈ solid η := fun u t =>
      tubePoint_mem_solid hη _ (by
        simp [abs_of_nonneg (Real.smoothTransition.nonneg u), Real.smoothTransition.le_one u])
    have h1 := hasLogShift_of_homotopy (a := 1) (k := b)
      (F := fun u t => g (tubePoint η (2 * π * t) ((Real.smoothTransition u : ℝ) * I)))
      (hgs.comp_continuous ((continuous_tubePoint η).comp
        (f := fun p : ℝ × ℝ => (2 * π * p.2, (Real.smoothTransition p.1 : ℂ) * I))
          ((continuous_const.mul continuous_snd).prodMk ((continuous_ofReal.comp
            (Real.smoothTransition.continuous.comp continuous_fst)).mul continuous_const)))
        fun p => hmem p.1 p.2)
      (fun u t => by
        show g (tubePoint η (2 * π * (t + 1)) _) = _
        rw [mul_add, mul_one, tubePoint_add_two_pi])
      (fun u t => gaussPhase_ne_zero _ _)
      ((hH.longitude 0 (π / 2)).congr fun t => by
        simp [puncturedPoint, depth, exp_mul_I]) 0
    have hd := (areDisjointLoops_circle hη hδ'c hδ'p hout)
    rw [← linkingNumber_eq_of_hasLogShift hd (hasLogShift_circle_fullTwist hη hδc (K.periodic i)
      hK j), linkingNumber_comm hd.symm]
    refine (linkingNumber_eq_of_hasLogShift hd.symm (h1.congr fun t => congrArg g ?_)).symm
    ext k
    fin_cases k <;> simp [tubePoint, horizontalCircle]
  set c := gaussPhase horizontalCircle with hc
  obtain ⟨Hc, hHc⟩ := gaussPhase_circle_windings hη
  set f := fun x => g (fullTwist j x) * c x ^ (-(j * b)) with hf
  have hcomp : ∀ x, x ∈ K.complement ↔ ∀ t, δ t ≠ x := fun x => by
    show x ∉ ⋃ k, range (K.curve k) ↔ _
    simp only [mem_iUnion, mem_range, not_exists]
    exact ⟨fun h => h i, fun h k => hone k ▸ h⟩
  have hfc : ContinuousOn f (K.complement ∩ {x | 1 ≤ ‖meridianCoord η x‖}) := by
    refine ContinuousOn.mul ((continuousOn_gaussPhase hδ'c hδ'p).comp (fun x hx =>
      (contDiffAt_fullTwist j (SpatialFramedLink.notMem_twistWall_of_le hη
        hx.2)).continuousAt.continuousWithinAt) fun x hx s e => ?_)
      (((continuousOn_gaussPhase contDiff_horizontalCircle periodic_horizontalCircle).mono
        fun x hx s e => ?_).zpow₀ _ fun x _ => Or.inl (gaussPhase_ne_zero _ _))
    · exact (hcomp x).1 hx.1 s (fullTwist_injective j e)
    · have h0 := (meridianCoord_eq_zero_iff hη).2
        (show x ∈ horizontalUnitCircle from
          e ▸ horizontalCircle_mem s)
      have := hx.2
      simp only [Set.mem_ofPred_eq, h0, norm_zero] at this
      linarith
  have hf0 : ∀ x, f x ≠ 0 := fun x =>
    mul_ne_zero (gaussPhase_ne_zero _ _) (zpow_ne_zero _ (gaussPhase_ne_zero _ _))
  have hshell : ∀ x, ‖meridianCoord η x‖ = 1 → x ∈ K.complement := fun x hx =>
    (hcomp x).2 fun t e => hK t (show ‖meridianCoord η (δ t)‖ ≤ 1 from e ▸ hx.le)
  obtain ⟨G, hGc, hG0, hGe⟩ := exists_fill hη (g := f)
    (hfc.mono fun x hx => ⟨hshell x hx, (Eq.ge hx : _)⟩) (fun x _ => hf0 x) (by
      have h1 := hasLogShift_twisted_meridian hη hH j
      have h2 := hasLogShift_zpow ((hHc.meridian 0 0 0).congr fun t => by rw [zero_add]) (-(j * b))
      have h3 := h1.mul h2
      rwa [show -(j * b) + 0 + -(j * b) * -1 = 0 by ring] at h3)
  set F := (solid η).piecewise G f with hF
  have hmc := (continuous_meridianCoord η).norm
  have hFc : ContinuousOn F K.complement :=
    ContinuousOn.piecewise
      (fun x hx => hGe x (frontier_le_subset_eq hmc continuous_const hx.2))
      (hGc.mono fun x hx => (isClosed_le hmc continuous_const).closure_subset hx.2)
      (hfc.mono fun x hx => ⟨hx.1, closure_minimal (fun y (hy : ¬ _ ≤ _) => (not_le.1 hy).le)
        (isClosed_le continuous_const hmc) hx.2⟩)
  obtain ⟨q, hq⟩ := K.exists_forall_hasLogShift hFc fun x _ => by
    by_cases hs : x ∈ solid η
    · rw [hF, piecewise_eq_of_mem (solid η) _ _ hs]; exact hG0 x hs
    · rw [hF, piecewise_eq_of_notMem (solid η) _ _ hs]; exact hf0 x
  refine ⟨q i, fun γ h hγ => ?_⟩
  have h1 := hq γ h.contDiff_left.continuous h.periodic_left fun k => hone k ▸ h
  rw [Finset.sum_eq_single i (fun k _ hk => absurd (hone k) hk)
    (fun h' => absurd (Finset.mem_univ i) h')] at h1
  have hT := areDisjointLoops_fullTwist h
    (fun t => SpatialFramedLink.notMem_twistWall_of_le hη (one_lt_norm hγ t).le) hwδ j
  have hhγ := areDisjointLoops_circle hη h.contDiff_left h.periodic_left hγ
  have h2 := (hasLogShift_gaussPhase hT.symm).mul
    (hasLogShift_zpow (hasLogShift_gaussPhase hhγ) (-(j * b)))
  have e := h1.unique (h2.congr fun t => by
    rw [hF, piecewise_eq_of_notMem (solid η) _ _ (hγ t)])
  rw [linkingNumber_comm hT] at e
  linear_combination (-1 : ℤ) * e + j * linkingNumber hhγ * hb

/-- Curves off a solid torus around the wall: `j` full twists add `j` times the product of their
linking numbers with the horizontal circle to their linking number. -/
theorem linkingNumber_fullTwist (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (K : Link)
    (i : Fin K.numComponents) (hone : ∀ k, k = i)
    {τ : Fin K.numComponents → ℝ × ℂ → E} (hτ : K.IsOpenTubeFamily τ)
    (hK : ∀ t, K.curve i t ∉ solid η) (j : ℤ) (γ : ℝ → E) (h : AreDisjointLoops γ (K.curve i))
    (hγ : ∀ t, γ t ∉ solid η)
    (hT : AreDisjointLoops (fun t => fullTwist j (γ t)) fun t => fullTwist j (K.curve i t))
    (hcγ : AreDisjointLoops horizontalCircle γ)
    (hcK : AreDisjointLoops horizontalCircle (K.curve i)) :
    linkingNumber hT = linkingNumber h + j * (linkingNumber hcγ * linkingNumber hcK) := by
  classical
  obtain ⟨q, hq⟩ := exists_linkingNumber_fullTwist hη K i hone hK j
  suffices q = 1 by simpa [this] using hq γ h hγ
  -- thin tubes and their images
  obtain ⟨r, hr, hthin⟩ := hτ.exists_thin i (C := solid η)
    (isClosed_le (continuous_meridianCoord η).norm continuous_const) hK
  set τ₁ : Fin K.numComponents → ℝ × ℂ → E := fun k p => τ k (p.1, squeeze r p.2) with hτ₁
  have h₁ : K.IsOpenTubeFamily τ₁ := hτ.shrink fun _ => hr
  have hin : ∀ p, τ₁ i p ∉ solid η := fun p => hthin _ _ (norm_squeeze_lt hr _)
  have hwall : ∀ k p, τ₁ k p ∉ twistWall := fun k p => by
    rw [hone k]
    exact SpatialFramedLink.notMem_twistWall_of_le hη (not_le.1 (hin p)).le
  have hwK : ∀ k t, K.curve k t ∉ twistWall := fun k t => h₁.core k t ▸ hwall k _
  set τ₂ : Fin K.numComponents → ℝ × ℂ → E := fun k p => fullTwist j (τ₁ k p) with hτ₂
  have hTd : ∀ k p, HasFDerivAt (τ₂ k) ((fderiv ℝ (fullTwist j) (τ₁ k p)).comp
      (fderiv ℝ (τ₁ k) p)) p := fun k p =>
    (((contDiffAt_fullTwist j (hwall k p)).differentiableAt (by simp)).hasFDerivAt).comp p
      ((h₁.smooth k).differentiable (by simp) p).hasFDerivAt
  have h₂ : (K.fullTwisted j hwK).IsOpenTubeFamily τ₂ :=
    { smooth := fun k => contDiff_iff_contDiffAt.2 fun p =>
        (contDiffAt_fullTwist j (hwall k p)).comp p (h₁.smooth k).contDiffAt
      periodic := fun k t z => congrArg (fullTwist j) (h₁.periodic k t z)
      deriv_bijective := fun k p => by
        rw [(hTd k p).fderiv]
        have hinj := fderiv_fullTwist_injective j (hwall k p)
        show Bijective (⇑(fderiv ℝ (fullTwist j) (τ₁ k p)) ∘ ⇑(fderiv ℝ (τ₁ k) p))
        exact Bijective.comp ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
          (h₁.deriv_bijective k p)
      eq_imp := fun k l p p' e => h₁.eq_imp k l p p' (fullTwist_injective j e)
      core := fun k t => congrArg (fullTwist j) (h₁.core k t) }
  obtain ⟨ε, hε, hdet⟩ := h₁.exists_det_pos i
  have hdet₂ : 0 < LinearMap.det (fderiv ℝ (fun x : E =>
      τ₂ i (Real.arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩)) 0).toLinearMap := by
    have hd : DifferentiableAt ℝ (fun x : E =>
        τ₁ i (Real.arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩)) 0 := by
      have hat : ContDiff ℝ 1 Real.arctan := Real.contDiff_arctan
      have h0 : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
      have hc : ContDiff ℝ 1 fun x : E =>
          (Real.arctan (x 2) / (2 * π), (⟨x 0, ε * x 1⟩ : ℂ)) := by
        simp only [Complex.mk_eq_add_mul_I]
        fun_prop
      exact ((h₁.smooth i).differentiable (by simp) _).comp (0 : E)
        (hc.differentiable one_ne_zero (0 : E))
    have e : fderiv ℝ (fun x : E => τ₂ i (Real.arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩)) 0 =
        (fderiv ℝ (fullTwist j) (τ₁ i (Real.arctan ((0 : E) 2) / (2 * π),
          ⟨(0 : E) 0, ε * (0 : E) 1⟩))).comp (fderiv ℝ (fun x : E =>
          τ₁ i (Real.arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩)) 0) :=
      (HasFDerivAt.comp (0 : E) (g := fullTwist j)
        ((contDiffAt_fullTwist j (hwall i _)).differentiableAt (by simp)).hasFDerivAt
        hd.hasFDerivAt).fderiv
    rw [e, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      show LinearMap.det (fderiv ℝ (fullTwist j) _).toLinearMap = _ from
        det_fderiv_fullTwist j (hwall i _), one_mul]
    exact hdet
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨m₁, hm₁, hw₁⟩ := h₁.isMeridianLoop_tube i hε0 hdet
  obtain ⟨m₂, hm₂, hw₂⟩ := h₂.isMeridianLoop_tube (i : Fin (K.fullTwisted j hwK).numComponents)
    hε0 hdet₂
  set Γ : ℝ × ℝ → E := fun p =>
    τ₁ i (0, ⟨p.1 * Real.cos (2 * π * p.2), ε * (p.1 * Real.sin (2 * π * p.2))⟩) with hΓ
  have hΓc : ContDiff ℝ 1 Γ := by
    refine ((h₁.smooth i).of_le (by simp)).comp ?_
    simp only [Complex.mk_eq_add_mul_I]
    have h0 : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
    fun_prop
  have hΓp : ∀ u, Periodic (fun t => Γ (u, t)) 1 := fun u t => by simp [hΓ, mul_add]
  set μ := fun t => Γ (1, t) with hμ
  have hμe : ∀ t, (m₁ (Circle.exp (2 * π * t)) : E) = μ t := fun t => by
    rw [hw₁]; simp [hμ, hΓ, Circle.coe_exp, exp_re, exp_im]
  have hμd : AreDisjointLoops μ (K.curve i) :=
    ⟨hΓc.comp (contDiff_const.prodMk contDiff_id), (K.smooth i).of_le (by simp), hΓp 1,
      K.periodic i, fun t s e => by
        rw [← hμe] at e
        exact (m₁ _).2 (mem_iUnion.2 ⟨i, s, e.symm⟩)⟩
  have hμ1 : linkingNumber hμd = 1 := by
    have hd : AreDisjointLoops (fun t => (m₁ (Circle.exp (2 * π * t)) : E)) (K.curve i) := by
      rw [funext hμe]; exact hμd
    have := Link.linkingNumber_isMeridianLoop hm₁ i hd
    simp only [funext hμe, if_true] at this
    exact this
  have hμs : ∀ t, μ t ∉ solid η := fun t => hin _
  have hμT := areDisjointLoops_fullTwist hμd
    (fun t => SpatialFramedLink.notMem_twistWall_of_le hη (one_lt_norm hμs t).le) (hwK i) j
  have hμ2 : linkingNumber hμT = 1 := by
    have e : (fun t => (m₂ (Circle.exp (2 * π * t)) : E)) = fun t => fullTwist j (μ t) :=
      funext fun t => by rw [hw₂]; simp [hτ₂, hμ, hΓ, Circle.coe_exp, exp_re, exp_im]
    have hd : AreDisjointLoops (fun t => (m₂ (Circle.exp (2 * π * t)) : E))
        ((K.fullTwisted j hwK).curve i) := by rw [e]; exact hμT
    have := Link.linkingNumber_isMeridianLoop hm₂ (i : Fin (K.fullTwisted j hwK).numComponents) hd
    simp only [e] at this
    exact this.trans (if_pos rfl)
  -- the meridian shrinks to a point off the circle
  have hμ0 : linkingNumber (areDisjointLoops_circle hη hμd.contDiff_left hμd.periodic_left hμs) =
      0 := by
    refine linkingNumber_eq_of_hasLogShift _ ?_
    have := hasLogShift_of_homotopy (a := 0) (k := 0)
      (F := fun u t => gaussPhase horizontalCircle (Γ (Real.smoothTransition u, t)))
      (continuous_gaussPhase_comp contDiff_horizontalCircle periodic_horizontalCircle
        (hΓc.continuous.comp ((Real.smoothTransition.continuous.comp continuous_fst).prodMk
          continuous_snd)) fun p s e => hin _ (by
            show ‖meridianCoord η _‖ ≤ 1
            rw [show τ₁ i _ = horizontalCircle s from e.symm, (meridianCoord_eq_zero_iff hη).2
              (horizontalCircle_mem s), norm_zero]
            exact zero_le_one))
      (fun u t => congrArg _ (hΓp _ t)) (fun u t => gaussPhase_ne_zero _ _)
      (by simpa [hΓ] using hasLogShift_of_const (gaussPhase_ne_zero horizontalCircle _)) 1
    simpa [hμ] using this
  have key := hq μ hμd hμs
  rw [hμ0, hμ2, hμ1] at key
  linarith

namespace SpatialFramedLink

variable {A B : SpatialFramedLink}

/-- Removing a circle changes the linking matrix by the products of the linking numbers with it. -/
theorem IsCircleTwistVia.linkingMatrix_eq
    {e : Option (Fin B.numComponents) ≃ Fin A.numComponents} {ε : ℤ}
    (h : A.IsCircleTwistVia B e ε) (k l : Fin B.numComponents) :
    B.linkingMatrix k l = A.linkingMatrix (e (some k)) (e (some l)) -
      ε * (A.linkingMatrix (e none) (e (some k)) * A.linkingMatrix (e none) (e (some l))) := by
  obtain ⟨hC, -, hk⟩ := h
  obtain ⟨η, hη, hout⟩ := exists_solid_avoiding (fun k => e (some k)) fun k t => (hk k t).1
  have hcd : ∀ k, AreDisjointLoops horizontalCircle (A.curve (e (some k))) := fun k =>
    areDisjointLoops_circle hη ((A.smooth _).of_le (by simp)) (A.periodic _) (hout k)
  -- the direction of the circle
  obtain ⟨σ, hσ, hlk⟩ : ∃ σ : ℤ, σ * σ = 1 ∧ ∀ k,
      linkingNumber (hcd k) = σ * A.linkingMatrix (e none) (e (some k)) := by
    obtain ⟨r, g, hg, -⟩ := exists_horizontal_reparam hC
    refine ⟨if r (e none) then -1 else 1, by split <;> rfl, fun k => ?_⟩
    have hd := A.toLink.areDisjointLoops (e.injective.ne (Option.some_ne_none k))
    rw [linkingMatrix, dif_neg (e.injective.ne (Option.some_ne_none k).symm),
      show A.toLink.linkingNumber (e.injective.ne (Option.some_ne_none k).symm) = _ from
        linkingNumber_comm hd, linkingNumber_comm (hcd k).symm]
    refine linkingNumber_eq_of_hasLogShift _ ?_
    set h' := fun t => if r (e none) then -((g (e none)).toFun t) else (g (e none)).toFun t
    have h2 := (hasLogShift_gaussPhase hd).comp_lift (h := h')
      (σ := if r (e none) then -1 else 1)
      (by
        simp only [h']
        split <;> [exact (g _).smooth.continuous.neg; exact (g _).smooth.continuous])
      fun t => by simp only [h']; split <;> simp [(g _).map_add_one]; ring
    refine h2.congr fun t => congrArg _ ?_
    rw [← hg t]
    show A.curve (e none) (h' t) =
      if r (e none) then A.curve (e none) (-_) else A.curve (e none) _
    simp only [h']
    split <;> rfl
  have hcur : ∀ k, B.curve k = fun t => fullTwist (-ε) (A.curve (e (some k)) t) := fun k =>
    funext fun t => (hk k t).2.1
  -- the tube around one component
  let one := fun l => (⟨(A.toLink.componentKnot (e (some l))).1, fun _ => A.framing (e (some l)),
    fun _ => A.isFraming (e (some l))⟩ : SpatialFramedLink)
  have hprod : ∀ x y : ℤ, σ * x * (σ * y) = x * y := fun x y => by linear_combination x * y * hσ
  rcases eq_or_ne k l with rfl | hkl
  · obtain ⟨τ, hτ, -⟩ := (one k).exists_hasTubeFramings
    set δ := A.curve (e (some k))
    set v := A.framing (e (some k))
    rw [linkingMatrix, dif_pos rfl, linkingMatrix, dif_pos rfl]
    refine framingNumber_eq_of_hasPushOffLinking B k ?_
    have hline := isShift_line ((A.smooth (e (some k))).of_le (m := 1) (by simp))
      ((A.isFraming (e (some k))).smooth.of_le (m := 1) (by simp)) (A.periodic _)
      (A.isFraming (e (some k))).periodic
    have hP : IsShift (B.curve k) (B.framing k)
        fun p : ℝ × ℝ => fullTwist (-ε) (δ p.1 + p.2 • v p.1) := by
      have := hline.map fun t => (contDiffAt_fullTwist (-ε) (hk k t).1).of_le (by simp)
      simpa only [δ, v, ← (hk k _).2.1, ← (hk k _).2.2] using this
    have hQ := isShift_line ((B.smooth k).of_le (m := 1) (by simp))
      ((B.isFraming k).smooth.of_le (m := 1) (by simp)) (B.periodic _) (B.isFraming _).periodic
    set M := A.linkingMatrix (e none) (e (some k))
    have hshift : ∀ᶠ s in 𝓝[>] (0 : ℝ), HasLogShift
        (fun t => gaussPhase (B.curve k) (fullTwist (-ε) (δ t + s • v t)))
        (A.framingNumber (e (some k)) - ε * (M * M)) := by
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
        (hline.eventually_segment_mem hline (U := (solid η)ᶜ)
          (isClosed_le (continuous_meridianCoord η).norm continuous_const).isOpen_compl (hout k))
      filter_upwards [A.eventually_areDisjointLoops_pushOff_framing (e (some k)),
        A.hasPushOffLinking_framingNumber (e (some k)), Ioo_mem_nhdsGT hr] with s hd hs hsr
      have hsmall : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, δ t + (u * s) • v t ∉ solid η := fun u hu t => by
        simpa using hball (y := u * s) (by
          rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu.1 hsr.1.le)]
          exact (mul_le_of_le_one_left hsr.1.le hu.2).trans_lt hsr.2) 0
            (left_mem_Icc.2 zero_le_one) t
      have hμ : ∀ t, δ t + s • v t ∉ solid η := fun t => by
        simpa using hsmall 1 (right_mem_Icc.2 zero_le_one) t
      have hc2 := areDisjointLoops_circle hη hd.contDiff_right hd.periodic_right hμ
      have hac : linkingNumber hc2 = linkingNumber (hcd k) := by
        refine linkingNumber_eq_of_hasLogShift _ ?_
        have := hasLogShift_of_homotopy (a := 0)
          (F := fun u t => gaussPhase horizontalCircle
            (δ t + (Real.smoothTransition u * s) • v t))
          (continuous_gaussPhase_comp contDiff_horizontalCircle periodic_horizontalCircle
            (((A.smooth _).continuous.comp continuous_snd).add
              (((Real.smoothTransition.continuous.comp continuous_fst).mul continuous_const).smul
                ((A.isFraming _).smooth.continuous.comp continuous_snd))) fun p x e => ?_)
          (fun u t => by simp [δ, v, A.periodic _ t, (A.isFraming _).periodic t])
          (fun u t => gaussPhase_ne_zero _ _)
          (by simpa [δ] using hasLogShift_gaussPhase (hcd k)) 1
        · simpa [SpatialFramedLink.pushOff] using this
        · refine hsmall (Real.smoothTransition p.1)
            ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ p.2 ?_
          show ‖meridianCoord η _‖ ≤ 1
          rw [← e, (meridianCoord_eq_zero_iff hη).2 (horizontalCircle_mem x), norm_zero]
          exact zero_le_one
      have hT := areDisjointLoops_fullTwist hd.symm
        (fun t => notMem_twistWall_of_le hη (one_lt_norm hμ t).le) (fun t => (hk k t).1) (-ε)
      have key := linkingNumber_fullTwist hη (one k).toLink (0 : Fin 1)
        (fun _ => Subsingleton.elim (α := Fin 1) _ _) hτ (hout k) (-ε) _ hd.symm hμ hT hc2 (hcd k)
      have hl : linkingNumber hd.symm = A.framingNumber (e (some k)) := by
        rw [linkingNumber_comm hd]
        exact linkingNumber_eq_of_eq_intCast hd hs
      change linkingNumber hT =
        linkingNumber hd.symm + -ε * (linkingNumber hc2 * linkingNumber (hcd k)) at key
      rw [hac, hlk, hprod, hl, neg_mul] at key
      have h3 := hasLogShift_gaussPhase hT.symm
      rw [linkingNumber_comm hT, key, ← sub_eq_add_neg] at h3
      rw [hcur k]
      exact h3
    have hmoved := hP.eventually_hasLogShift hQ (B.smooth k).continuous (B.periodic k)
      (fun a b h => (B.eq_imp k k a b h).2) (B.deriv_ne_zero k) (B.isFraming k).ne_smul_deriv
      isOpen_univ (fun _ => mem_univ _)
      ((continuousOn_gaussPhase ((B.smooth k).of_le (by simp)) (B.periodic k)).mono
        fun x hx s e => hx.2 ⟨s, e⟩)
      (fun x _ => gaussPhase_ne_zero _ x) hshift
    filter_upwards [hmoved, B.eventually_areDisjointLoops_pushOff_framing k] with s hs hd
    rw [← linkingNumber_cast hd, linkingNumber_eq_of_hasLogShift hd hs]
  · obtain ⟨τ, hτ, -⟩ := (one l).exists_hasTubeFramings
    have hd := A.toLink.areDisjointLoops (e.injective.ne ((Option.some_injective _).ne hkl))
    have hT := areDisjointLoops_fullTwist hd (fun t => (hk k t).1) (fun t => (hk l t).1) (-ε)
    have key := linkingNumber_fullTwist hη (one l).toLink (0 : Fin 1)
      (fun _ => Subsingleton.elim (α := Fin 1) _ _) hτ (hout l) (-ε) _ hd (hout k) hT (hcd k)
      (hcd l)
    rw [linkingMatrix, dif_neg hkl, linkingMatrix,
      dif_neg (e.injective.ne ((Option.some_injective _).ne hkl))]
    change linkingNumber _ = linkingNumber hd - _
    change linkingNumber hT = linkingNumber hd +
      -ε * (linkingNumber (hcd k) * linkingNumber (hcd l)) at key
    rw [hlk, hlk, hprod, neg_mul, ← sub_eq_add_neg] at key
    simp only [hcur]
    exact key

end SpatialFramedLink

end Canon

end
