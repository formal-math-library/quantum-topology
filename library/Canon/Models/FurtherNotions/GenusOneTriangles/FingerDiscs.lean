/-
Holomorphic discs between a circle of the torus and the finger of the other one.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.CliffordMoves
import Canon.Lemmas.StatementNotions.LensInvolution.SlopedDisks
import Canon.Lemmas.FloerAnalysis.Naturality.TorusConstantDiscs
import Canon.Models.FurtherNotions.GenusOneTriangles.ConstantDiscs
import Canon.Models.FurtherNotions.GenusOneTriangles.Steps

/-!
# Discs of the diagrams with a finger

A holomorphic disc of the torus between the meridian and the finger `x = π + cos y` of the longitude
lifts to the plane with its boundary on a horizontal line and a graph over the vertical axis.  It is
constant, as the product of the distances from the two has no maximum on an open set.  The same
holds after the exchange of the angles and for the two standard circles.

## Main results

* `FurtherNotions.GenusOneTriangles.exists_eq_of_mem_graph`: the statement in the plane.
* `FurtherNotions.GenusOneTriangles.hasConstantDiscs_upperImage`, `hasConstantDiscs_lowerImage`: the
  discs of the two diagrams with a finger are constant.
-/

open scoped Manifold ContDiff Real Topology
open Set Metric HeegaardFloer FloerAnalysis AngleTorus TorusDisk ModelDisk
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.CliffordMoves
open StatementNotions.LensInvolution

noncomputable section

namespace FurtherNotions.GenusOneTriangles

/-- **A holomorphic function on the disc with boundary values on a horizontal line and a graph over
the vertical axis is constant**: the product of the distances from the two, both measured
horizontally and vertically, has no maximum on an open set. -/
theorem exists_eq_of_mem_graph {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 1))
    (hd : DifferentiableOn ℂ g (ball 0 1)) {h : ℝ → ℝ} (hh : Continuous h) {c : ℝ}
    (hb : ∀ z, ‖z‖ = 1 → (g z).im = c ∨ (g z).re = h (g z).im) :
    ∃ q, EqOn g (fun _ => q) (closedBall 0 1) := by
  rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball (0 : ℂ) 1).isPreconnected with ⟨q, hq⟩ | hopen
  · exact ⟨q, EqOn.of_subset_closure hq hg continuousOn_const ball_subset_closedBall
      (closure_ball (0 : ℂ) one_ne_zero).ge⟩
  exfalso
  have hU := hopen _ subset_rfl isOpen_ball
  set A : ℂ → ℝ := fun w => w.im - c with hA
  set B : ℂ → ℝ := fun w => w.re - h w.im with hB
  have hF : Continuous fun w => |A w * B w| := by fun_prop
  -- a point of the image off the line and the graph
  obtain ⟨w, ⟨z₀, hz₀, rfl⟩, hw⟩ : ∃ w ∈ g '' ball 0 1, 0 < |A w * B w| := by
    obtain ⟨w₁, hw₁, h1⟩ : ∃ w ∈ g '' ball 0 1, A w ≠ 0 := by
      by_contra! hc
      have h1 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, g 0 + ε • Complex.I ∈ g '' ball 0 1 := by
        refine nhdsWithin_le_nhds ((Continuous.continuousAt (by fun_prop)).preimage_mem_nhds
          (hU.mem_nhds ?_))
        rw [zero_smul, add_zero]
        exact mem_image_of_mem g (mem_ball_self one_pos)
      obtain ⟨ε, e1, e2⟩ := (h1.and self_mem_nhdsWithin).exists
      have h2 := hc _ e1
      have h3 := hc _ (mem_image_of_mem g (mem_ball_self one_pos))
      simp only [hA, Complex.add_im, Complex.smul_im, Complex.I_im, smul_eq_mul] at h2 h3
      exact e2 (by linarith : ε = 0)
    have h1' : ∀ᶠ ε : ℝ in 𝓝[≠] 0, w₁ + (ε : ℂ) ∈ g '' ball 0 1 := by
      refine nhdsWithin_le_nhds ((Continuous.continuousAt (by fun_prop)).preimage_mem_nhds
        (hU.mem_nhds ?_))
      simpa using hw₁
    have h2 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ∈ ({-B w₁} : Set ℝ)ᶜ :=
      Filter.Eventually.filter_mono (nhdsNE_le_cofinite 0) (toFinite _).compl_mem_cofinite
    obtain ⟨ε, e1, e2⟩ := (h1'.and h2).exists
    refine ⟨_, e1, abs_pos.2 (mul_ne_zero (by simpa [hA] using h1) fun e => e2 ?_)⟩
    simp only [hB, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      add_zero] at e
    show ε = -(w₁.re - h w₁.im)
    linarith
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, by simp⟩
    (hF.comp_continuousOn hg)
  have hpos : 0 < |A (g z) * B (g z)| := hw.trans_le (hmax (ball_subset_closedBall hz₀))
  have hzb : z ∈ ball (0 : ℂ) 1 := by
    refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun e => hpos.ne' ?_)
    rcases hb z e with e | e
    · simp [hA, e]
    · simp [hB, e]
  have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, g z + ((ε * B (g z) : ℝ) : ℂ) ∈ g '' ball 0 1 := by
    refine nhdsWithin_le_nhds ((Continuous.continuousAt (by fun_prop)).preimage_mem_nhds
      (hU.mem_nhds ?_))
    simpa using mem_image_of_mem g hzb
  obtain ⟨ε, ⟨z', hz', e⟩, hε⟩ := (h3.and self_mem_nhdsWithin).exists
  have h4 : |A (g z') * B (g z')| ≤ |A (g z) * B (g z)| := hmax (ball_subset_closedBall hz')
  have h5 : A (g z') * B (g z') = (1 + ε) * (A (g z) * B (g z)) := by
    rw [e]
    simp only [hA, hB, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      add_zero]
    ring
  have hε' : (0 : ℝ) < ε := hε
  rw [h5, abs_mul, abs_of_pos (by positivity)] at h4
  nlinarith [mul_pos hε' hpos]

/-- Along a half of the boundary of a disc in the torus that stays in a set on which the exponential
of a function of the plane is constant, this function is constant on a lift. -/
theorem exists_eq_on_arc {u : C(closedBall (0 : ℂ) 1, AngleTorus)} {v : C(closedBall (0 : ℂ) 1, ℂ)}
    (hv : ∀ z, proj (v z) = u z) {A : Set AngleTorus} {F : ℂ → ℝ} (hF : Continuous F) {c : Circle}
    (hA : ∀ w, proj w ∈ A → Circle.exp (F w) = c) :
    ((∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → u z ∈ A) →
      ∃ r, ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → F (v z) = r) ∧
    ((∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → u z ∈ A) →
      ∃ r, ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → F (v z) = r) := by
  have key : ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → (∀ θ ∈ Icc t₀ t₁, u (circlePt θ) ∈ A) →
      ∀ θ ∈ Icc t₀ t₁, F (v (circlePt θ)) = F (v (circlePt t₀)) := fun t₀ t₁ h hu θ hθ =>
    apply_circlePt_eq ⟨fun z => F (v z), hF.comp v.continuous⟩ (c := c)
      (fun θ hθ => hA _ (by rw [hv]; exact hu θ hθ)) hθ ⟨le_rfl, h⟩
  have hπ := Real.pi_pos
  refine ⟨fun hu => ⟨F (v (circlePt (-(π / 2)))), fun z hz hre => ?_⟩,
    fun hu => ⟨F (v (circlePt (π / 2))), fun z hz hre => ?_⟩⟩
  · obtain ⟨θ, hθ, rfl⟩ := exists_circlePt_of_re_nonneg hz hre
    exact key _ _ (by linarith) (fun θ hθ => hu _ (norm_circlePt θ) (by
      rw [re_circlePt]; exact Real.cos_nonneg_of_mem_Icc hθ)) θ hθ
  · obtain ⟨θ, hθ, rfl⟩ := exists_circlePt_of_re_nonpos hz hre
    exact key _ _ (by linarith) (fun θ hθ => hu _ (norm_circlePt θ) (by
      rw [re_circlePt]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2]))) θ hθ

/-- A disc in the torus whose lift is constant is constant. -/
theorem eq_of_exists_eq {u : C(closedBall (0 : ℂ) 1, AngleTorus)} {v : C(closedBall (0 : ℂ) 1, ℂ)}
    (hv : ∀ z, proj (v z) = u z) {c : ℂ} (hc : c ≠ 0)
    (h : ∃ q, EqOn (fun z => c * diskExtension v z) (fun _ => q) (closedBall 0 1)) (z z') :
    u z = u z' := by
  obtain ⟨q, hq⟩ := h
  have e := mul_left_cancel₀ hc ((hq z.2).trans (hq z'.2).symm)
  rw [PlaneModel.diskExtension_of_mem v z.2, PlaneModel.diskExtension_of_mem v z'.2] at e
  rw [← hv, ← hv]
  exact congrArg proj e

/-- **Discs between the meridian and the finger of the longitude are constant.** -/
theorem eq_of_upper {J : ℝ → ∀ p : AngleTorus, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p}
    (hJ : ∀ (s : ℝ) (p : AngleTorus) (w : ℂ), J s p w = Complex.I * w) {x y : AngleTorus}
    {u : C(closedBall (0 : ℂ) 1, AngleTorus)}
    (hu : IsWhitneyDisk (range (lowerCircle 0)) (range (finger 0)) x y u)
    (hh : IsHolomorphicDisk 𝓘(ℝ, ℂ) J u) (z z') : u z = u z' := by
  obtain ⟨p, hp⟩ : ∃ p, proj p = u (circlePt 0) := ⟨⟨((u (circlePt 0)).1 : ℂ).arg,
    ((u (circlePt 0)).2 : ℂ).arg⟩, Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)⟩
  obtain ⟨v, -, hv⟩ := exists_lift u _ p hp
  obtain ⟨c, hc⟩ := (exists_eq_on_arc hv (A := range (lowerCircle 0)) (F := fun w => w.im)
    (by fun_prop) (c := Circle.exp π) (by
      rintro w ⟨t, ht⟩
      exact (congrArg Prod.snd ht).symm)).1 hu.2.2.1
  obtain ⟨r, hr⟩ := (exists_eq_on_arc hv (A := range (finger 0))
    (F := fun w => w.re - Real.cos w.im) (by fun_prop) (c := Circle.exp π) (by
      rintro w ⟨t, ht⟩
      have h2 : t = Circle.exp w.im := congrArg Prod.snd ht
      have h1 : Circle.exp (fingerHeight 1 t) = Circle.exp w.re := congrArg Prod.fst ht
      rw [Circle.exp_sub, ← h1, h2, fingerHeight, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        one_mul, Circle.exp_add, mul_div_cancel_right])).2 hu.2.2.2
  refine eq_of_exists_eq hv one_ne_zero ?_ z z'
  refine exists_eq_of_mem_graph (h := fun t => r + Real.cos t) (c := c) ?_ ?_ (by fun_prop)
    fun z hz => ?_
  · exact continuousOn_const.mul (PlaneModel.continuousOn_diskExtension v)
  · exact ((isHolomorphicDisk_iff hJ hv).1 hh).const_mul 1
  · have hz' : z ∈ closedBall (0 : ℂ) 1 := by simp [hz]
    simp only [one_mul]
    rw [PlaneModel.diskExtension_of_mem v hz']
    exact (le_total 0 z.re).imp (fun h => hc ⟨z, hz'⟩ hz h) fun h => by
      have := hr ⟨z, hz'⟩ hz h
      linarith

/-- **Discs between the finger of the meridian and the longitude are constant.** -/
theorem eq_of_lower {J : ℝ → ∀ p : AngleTorus, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p}
    (hJ : ∀ (s : ℝ) (p : AngleTorus) (w : ℂ), J s p w = Complex.I * w) {x y : AngleTorus}
    {u : C(closedBall (0 : ℂ) 1, AngleTorus)}
    (hu : IsWhitneyDisk (range (finger' 0)) (range (upperCircle 0)) x y u)
    (hh : IsHolomorphicDisk 𝓘(ℝ, ℂ) J u) (z z') : u z = u z' := by
  obtain ⟨p, hp⟩ : ∃ p, proj p = u (circlePt 0) := ⟨⟨((u (circlePt 0)).1 : ℂ).arg,
    ((u (circlePt 0)).2 : ℂ).arg⟩, Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)⟩
  obtain ⟨v, -, hv⟩ := exists_lift u _ p hp
  obtain ⟨c, hc⟩ := (exists_eq_on_arc hv (A := range (upperCircle 0)) (F := fun w => w.re)
    (by fun_prop) (c := Circle.exp π) (by
      rintro w ⟨t, ht⟩
      exact (congrArg Prod.fst ht).symm)).2 hu.2.2.2
  obtain ⟨r, hr⟩ := (exists_eq_on_arc hv (A := range (finger' 0))
    (F := fun w => w.im - Real.cos w.re) (by fun_prop) (c := Circle.exp π) (by
      rintro w ⟨t, ht⟩
      have h2 : t = Circle.exp w.re := congrArg Prod.fst ht
      have h1 : Circle.exp (fingerHeight 1 t) = Circle.exp w.im := congrArg Prod.snd ht
      rw [Circle.exp_sub, ← h1, h2, fingerHeight, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        one_mul, Circle.exp_add, mul_div_cancel_right])).1 hu.2.2.1
  refine eq_of_exists_eq hv Complex.I_ne_zero ?_ z z'
  refine exists_eq_of_mem_graph (h := fun t => -(r + Real.cos t)) (c := c) ?_ ?_ (by fun_prop)
    fun z hz => ?_
  · exact continuousOn_const.mul (PlaneModel.continuousOn_diskExtension v)
  · exact ((isHolomorphicDisk_iff hJ hv).1 hh).const_mul Complex.I
  · have hz' : z ∈ closedBall (0 : ℂ) 1 := by simp [hz]
    rw [PlaneModel.diskExtension_of_mem v hz', Complex.I_mul_re, Complex.I_mul_im]
    exact (le_total 0 z.re).symm.imp (fun h => hc ⟨z, hz'⟩ hz h) fun h => by
      have := hr ⟨z, hz'⟩ hz h
      linarith

/-- Discs of the first symmetric product of the torus are constant where those of the torus are. -/
theorem eq_of_symmetric {α β : Fin 1 → Set AngleTorus} {x y : SymmetricProductSpace AngleTorus 1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (h : ∀ {x y : AngleTorus} {u : C(closedBall (0 : ℂ) 1, AngleTorus)},
      IsWhitneyDisk (α 0) (β 0) x y u → IsHolomorphicDisk 𝓘(ℝ, ℂ)
        (fun _ _ => ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ)) u →
        ∀ z z', u z = u z')
    (hu : IsWhitneyDisk (torus α) (torus β) x y u)
    (hh : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ)
      (complexStructurePath (SymmetricProductSpace AngleTorus 1)) u) (z z') : u z = u z' := by
  have hc : ∀ {γ : Fin 1 → Set AngleTorus}, ∀ q ∈ torus γ, coordinate q ∈ γ 0 := by
    rintro γ _ ⟨p, hp, rfl⟩
    exact (coordinate_mk p).symm ▸ hp 0
  have key := h (u := coordinate.comp u) ⟨fun z hz => congrArg coordinate (hu.1 z hz),
    fun z hz => congrArg coordinate (hu.2.1 z hz), fun z hz hre => hc _ (hu.2.2.1 z hz hre),
    fun z hz hre => hc _ (hu.2.2.2 z hz hre)⟩ (isHolomorphicDisk_comp_of_contMDiff
      (TorusModel.contMDiff_eval.comp TorusModel.symmDiffeomorph.symm.contMDiff) hh) z z'
  rw [← mk_coordinate (u z), ← mk_coordinate (u z')]
  exact congrArg (fun p => SymmetricProductSpace.mk fun _ => p) key

/-- The discs of the standard diagram are constant. -/
theorem hasConstantDiscs_upperBase : HasConstantDiscs upperBase := fun x y u hu hh z z' => by
  obtain rfl := TorusDiscs.eq_const π π (x := x.1) (y := y.1) (u := u)
    (by rw [← range_lowerCircle, ← range_upperCircle]; exact hu) hh
  rfl

/-- The discs of the standard diagram with the other basepoint are constant. -/
theorem hasConstantDiscs_lowerBase : HasConstantDiscs lowerBase := hasConstantDiscs_upperBase

/-- The discs of the diagram with the finger of the longitude are constant. -/
theorem hasConstantDiscs_upperImage : HasConstantDiscs upperImage := fun x y u hu hh z z' => by
  refine eq_of_symmetric (α := range ∘ upperImage.lower) (β := range ∘ upperImage.upper)
    (fun {x y u} hu => eq_of_upper (x := x) (y := y) (fun _ _ _ => rfl) ?_) hu hh z z'
  rw [← FingerSteps.range_twist_standard.1, finger_eq]
  exact hu

/-- The discs of the diagram with the finger of the meridian are constant. -/
theorem hasConstantDiscs_lowerImage : HasConstantDiscs lowerImage := fun x y u hu hh z z' => by
  refine eq_of_symmetric (α := range ∘ lowerImage.lower) (β := range ∘ lowerImage.upper)
    (fun {x y u} hu => eq_of_lower (x := x) (y := y) (fun _ _ _ => rfl) ?_) hu hh z z'
  rw [← FingerSteps.range_twist_standard.2, finger'_eq]
  exact hu

end FurtherNotions.GenusOneTriangles

end
