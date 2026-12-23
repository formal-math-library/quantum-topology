/-
The potential of a spinor field, whose exterior derivative is half the area form of its direction.
-/
import Canon.Lemmas.SeibergWitten.AreaPrimitive

/-!
# Potentials of spinors

For a complex function `f` on a manifold with a frame `e` the one-form `Im (conj f df)` has the
components `Re f * e l (Im f) - Im f * e l (Re f)`.  For a pair `s` of such functions with
`|s| = 1` the sum of the two one-forms is a potential of the pull-back of the area form of the
sphere by the direction of the spinor `s`: the pull-back is twice its exterior derivative.  When
`s` is multiplied by a function of modulus one the potential changes by the one-form of the
function.

## Main definitions

* `SeibergWitten.phaseForm`: the one-form `Im (conj f df)`.
* `SeibergWitten.spinorPotential`: the potential of a spinor.
* `SeibergWitten.spinorDirection`: the direction of a spinor.

## Main results

* `SeibergWitten.phaseForm_mul`, `SeibergWitten.spinorPotential_mul`: factors.
* `SeibergWitten.areaComponent_spinorDirection`: the area form is exact where a lift exists.
-/

open scoped Manifold ContDiff Topology
open Set Matrix Manifold Filter

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The components `Re f * e l (Im f) - Im f * e l (Re f)` of the one-form `Im (conj f df)`. -/
def phaseForm (e : Fin 3 → (x : M) → TangentSpace I x) (f : M → ℂ) (l : Fin 3) (x : M) : ℝ :=
  (f x).re * frameDeriv e l (fun y => (f y).im) x -
    (f x).im * frameDeriv e l (fun y => (f y).re) x

/-- The potential of a pair of complex functions: the sum of their one-forms. -/
def spinorPotential (e : Fin 3 → (x : M) → TangentSpace I x) (s : M → ℂ × ℂ) (l : Fin 3)
    (x : M) : ℝ :=
  phaseForm e (fun y => (s y).1) l x + phaseForm e (fun y => (s y).2) l x

/-- The direction of a spinor of length one. -/
def spinorDirection (p : ℂ × ℂ) : Fin 3 → ℝ :=
  ![p.1.re * p.1.re + p.1.im * p.1.im - (p.2.re * p.2.re + p.2.im * p.2.im),
    2 * (p.1.re * p.2.re + p.1.im * p.2.im), 2 * (p.1.re * p.2.im - p.1.im * p.2.re)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [CompactSpace M] in
/-- The one-form near a point depends on the function near the point. -/
theorem phaseForm_congr {f g : M → ℂ} {x : M} (h : f =ᶠ[𝓝 x] g) (l : Fin 3) :
    phaseForm e f l =ᶠ[𝓝 x] phaseForm e g l := by
  filter_upwards [h.eventually_nhds] with y hy
  have hy' : f =ᶠ[𝓝 y] g := hy
  have hre : (fun z => (f z).re) =ᶠ[𝓝 y] fun z => (g z).re := hy'.fun_comp Complex.re
  have him : (fun z => (f z).im) =ᶠ[𝓝 y] fun z => (g z).im := hy'.fun_comp Complex.im
  unfold phaseForm frameDeriv
  rw [hre.mfderiv_eq, him.mfderiv_eq, hy'.self_of_nhds]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [CompactSpace M] in
/-- The one-form of a product. -/
theorem phaseForm_mul {f g : M → ℂ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) (l : Fin 3) :
    phaseForm e (fun y => f y * g y) l x =
      Complex.normSq (g x) * phaseForm e f l x + Complex.normSq (f x) * phaseForm e g l x := by
  have hre : ∀ {h : M → ℂ}, MDifferentiableAt I 𝓘(ℝ, ℂ) h x →
      MDifferentiableAt I 𝓘(ℝ) (fun y => (h y).re) x := fun hh =>
    Complex.reCLM.differentiableAt.comp_mdifferentiableAt hh
  have him : ∀ {h : M → ℂ}, MDifferentiableAt I 𝓘(ℝ, ℂ) h x →
      MDifferentiableAt I 𝓘(ℝ) (fun y => (h y).im) x := fun hh =>
    Complex.imCLM.differentiableAt.comp_mdifferentiableAt hh
  have h1 : frameDeriv e l (fun y => (f y * g y).re) x =
      (f x).re * frameDeriv e l (fun y => (g y).re) x
        + frameDeriv e l (fun y => (f y).re) x * (g x).re
        - ((f x).im * frameDeriv e l (fun y => (g y).im) x
          + frameDeriv e l (fun y => (f y).im) x * (g x).im) := by
    simp only [Complex.mul_re]
    exact frameDeriv_mul_sub_mul l (hre hf) (hre hg) (him hf) (him hg)
  have h2 : frameDeriv e l (fun y => (f y * g y).im) x =
      (f x).re * frameDeriv e l (fun y => (g y).im) x
        + frameDeriv e l (fun y => (f y).re) x * (g x).im
        + ((f x).im * frameDeriv e l (fun y => (g y).re) x
          + frameDeriv e l (fun y => (f y).im) x * (g x).re) := by
    simp only [Complex.mul_im]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e l x))
      (((hre hf).hasMFDerivAt.mul' (him hg).hasMFDerivAt).add
        ((him hf).hasMFDerivAt.mul' (hre hg).hasMFDerivAt)).mfderiv
  simp only [phaseForm, Complex.normSq_apply]
  rw [h1, h2]
  simp only [Complex.mul_re, Complex.mul_im]
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [CompactSpace M] in
/-- The one-form of a constant vanishes. -/
theorem phaseForm_const (c : ℂ) (l : Fin 3) (x : M) : phaseForm e (fun _ => c) l x = 0 := by
  simp [phaseForm, frameDeriv_fun_const]

omit [BoundarylessManifold I M] in
/-- The one-form of a function which is smooth near a point is smooth at the point. -/
theorem contMDiffAt_phaseForm (he : IsLocalFrameOn I E ∞ e univ) {f : M → ℂ} {x : M}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y) (l : Fin 3) :
    ContMDiffAt I 𝓘(ℝ) ∞ (phaseForm e f l) x := by
  obtain ⟨g, hg, hgf⟩ := exists_contMDiff_eventuallyEq hf
  have hE := contMDiff_totalSpace_of_isLocalFrameOn he l
  have hre : ContMDiff I 𝓘(ℝ) ∞ fun y => (g y).re := Complex.reCLM.contDiff.comp_contMDiff hg
  have him : ContMDiff I 𝓘(ℝ) ∞ fun y => (g y).im := Complex.imCLM.contDiff.comp_contMDiff hg
  have h : ContMDiff I 𝓘(ℝ) ∞ (phaseForm e g l) :=
    (hre.mul (contMDiff_frameDeriv hE him)).sub (him.mul (contMDiff_frameDeriv hE hre))
  exact (h x).congr_of_eventuallyEq (phaseForm_congr hgf l).symm

/-- The exterior derivative of the one-form of a function. -/
theorem frameCurl_phaseForm (he : IsLocalFrameOn I E ∞ e univ) {f : M → ℂ} {x : M}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y) (k : Fin 3) :
    frameCurl he (phaseForm e f) k x =
      2 * (frameDeriv e (k + 1) (fun y => (f y).re) x * frameDeriv e (k + 2) (fun y => (f y).im) x
        - frameDeriv e (k + 1) (fun y => (f y).im) x
          * frameDeriv e (k + 2) (fun y => (f y).re) x) := by
  obtain ⟨g, hg, hgf⟩ := exists_contMDiff_eventuallyEq hf
  rw [← frameCurl_congr he (fun l => phaseForm_congr hgf l) k]
  have hcr : (fun y => (g y).re) =ᶠ[𝓝 x] fun y => (f y).re := hgf.fun_comp Complex.re
  have hci : (fun y => (g y).im) =ᶠ[𝓝 x] fun y => (f y).im := hgf.fun_comp Complex.im
  have ec : ∀ i, frameDeriv e i (fun y => (f y).re) x = frameDeriv e i (fun y => (g y).re) x ∧
      frameDeriv e i (fun y => (f y).im) x = frameDeriv e i (fun y => (g y).im) x := fun i =>
    ⟨(congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) hcr.mfderiv_eq).symm,
      (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) hci.mfderiv_eq).symm⟩
  simp only [(ec _).1, (ec _).2]
  have hE := fun l => contMDiff_totalSpace_of_isLocalFrameOn he l
  set a : M → ℝ := fun y => (g y).re
  set b : M → ℝ := fun y => (g y).im
  have ha : ContMDiff I 𝓘(ℝ) ∞ a := Complex.reCLM.contDiff.comp_contMDiff hg
  have hb : ContMDiff I 𝓘(ℝ) ∞ b := Complex.imCLM.contDiff.comp_contMDiff hg
  have md : ∀ {h : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ h → MDifferentiableAt I 𝓘(ℝ) h x :=
    fun hh => (hh x).mdifferentiableAt (by simp)
  have hd : ∀ i j, frameDeriv e i (phaseForm e g j) x =
      a x * frameDeriv e i (frameDeriv e j b) x + frameDeriv e i a x * frameDeriv e j b x
        - (b x * frameDeriv e i (frameDeriv e j a) x + frameDeriv e i b x * frameDeriv e j a x) :=
    fun i j => frameDeriv_mul_sub_mul i (md ha) (md (contMDiff_frameDeriv (hE j) hb)) (md hb)
      (md (contMDiff_frameDeriv (hE j) ha))
  have hA := frameDeriv_frameDeriv_sub he (k + 1) (k + 2) ha x
  have hB := frameDeriv_frameDeriv_sub he (k + 1) (k + 2) hb x
  simp only [smul_eq_mul] at hA hB
  have hsum : ∑ l, structureFunction he (k + 1) (k + 2) l x * phaseForm e g l x =
      a x * ∑ l, structureFunction he (k + 1) (k + 2) l x * frameDeriv e l b x
        - b x * ∑ l, structureFunction he (k + 1) (k + 2) l x * frameDeriv e l a x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [phaseForm, a, b]; ring
  rw [frameCurl, hd, hd, hsum, ← hA, ← hB]
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [CompactSpace M] in
/-- A factor of modulus one adds its one-form to the potential of a spinor of length one. -/
theorem spinorPotential_mul {μ : M → ℂ} {s : M → ℂ × ℂ} {x : M}
    (hμ : MDifferentiableAt I 𝓘(ℝ, ℂ) μ x) (hs : MDifferentiableAt I 𝓘(ℝ, ℂ × ℂ) s x)
    (hμ1 : Complex.normSq (μ x) = 1)
    (hs1 : Complex.normSq (s x).1 + Complex.normSq (s x).2 = 1) (l : Fin 3) :
    spinorPotential e (fun y => (μ y * (s y).1, μ y * (s y).2)) l x =
      phaseForm e μ l x + spinorPotential e s l x := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (s y).1) x :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).differentiableAt.comp_mdifferentiableAt hs
  have h2 : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (s y).2) x :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).differentiableAt.comp_mdifferentiableAt hs
  unfold spinorPotential
  rw [phaseForm_mul hμ h1, phaseForm_mul hμ h2, hμ1]
  linear_combination (phaseForm e μ l x) * hs1

/-- **The area form of the direction of a spinor is exact.**  Near a point where a pair `s` of
functions of length one is smooth, the pull-back of the area form by the direction of `s` is
twice the exterior derivative of the potential of `s`. -/
theorem areaComponent_spinorDirection (he : IsLocalFrameOn I E ∞ e univ) {s : M → ℂ × ℂ} {x : M}
    (hs : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ × ℂ) ∞ s y)
    (hs1 : ∀ᶠ y in 𝓝 x, Complex.normSq (s y).1 + Complex.normSq (s y).2 = 1) (k : Fin 3) :
    areaComponent e (fun y => spinorDirection (s y)) (k + 1) (k + 2) x =
      2 * frameCurl he (spinorPotential e s) k x := by
  have h1 : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun z => (s z).1) y := hs.mono fun y hy =>
    (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contDiffAt.comp_contMDiffAt hy
  have h2 : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun z => (s z).2) y := hs.mono fun y hy =>
    (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.contDiffAt.comp_contMDiffAt hy
  have hcurl : frameCurl he (spinorPotential e s) k x =
      frameCurl he (phaseForm e fun y => (s y).1) k x
        + frameCurl he (phaseForm e fun y => (s y).2) k x := by
    have hd1 := fun l => (contMDiffAt_phaseForm he h1 l).mdifferentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have hd2 := fun l => (contMDiffAt_phaseForm he h2 l).mdifferentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    simp only [frameCurl, spinorPotential]
    rw [show (spinorPotential e s (k + 2)) = fun y => phaseForm e (fun y => (s y).1) (k + 2) y
        + phaseForm e (fun y => (s y).2) (k + 2) y from rfl,
      show (spinorPotential e s (k + 1)) = fun y => phaseForm e (fun y => (s y).1) (k + 1) y
        + phaseForm e (fun y => (s y).2) (k + 1) y from rfl,
      frameDeriv_fun_add e _ (hd1 _) (hd2 _), frameDeriv_fun_add e _ (hd1 _) (hd2 _)]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  rw [hcurl, frameCurl_phaseForm he h1 k, frameCurl_phaseForm he h2 k]
  -- the derivatives of the direction
  set a : M → ℝ := fun y => (s y).1.re
  set b : M → ℝ := fun y => (s y).1.im
  set c : M → ℝ := fun y => (s y).2.re
  set d : M → ℝ := fun y => (s y).2.im
  have m1 := h1.self_of_nhds.mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have m2 := h2.self_of_nhds.mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have ma : MDifferentiableAt I 𝓘(ℝ) a x :=
    Complex.reCLM.differentiableAt.comp_mdifferentiableAt m1
  have mb : MDifferentiableAt I 𝓘(ℝ) b x :=
    Complex.imCLM.differentiableAt.comp_mdifferentiableAt m1
  have mc : MDifferentiableAt I 𝓘(ℝ) c x :=
    Complex.reCLM.differentiableAt.comp_mdifferentiableAt m2
  have mdd : MDifferentiableAt I 𝓘(ℝ) d x :=
    Complex.imCLM.differentiableAt.comp_mdifferentiableAt m2
  have hN : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (fun y => spinorDirection (s y)) x := by
    have hcd : ContDiff ℝ ∞ spinorDirection := by
      refine contDiff_pi.2 fun i => ?_
      have hr1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
      have hi1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
      have hr2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
      have hi2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
      fin_cases i
      · exact ((hr1.mul hr1).add (hi1.mul hi1)).sub ((hr2.mul hr2).add (hi2.mul hi2))
      · exact contDiff_const.mul ((hr1.mul hr2).add (hi1.mul hi2))
      · exact contDiff_const.mul ((hr1.mul hi2).sub (hi1.mul hr2))
    exact (hcd.differentiable (by simp) _).comp_mdifferentiableAt
      (hs.self_of_nhds.mdifferentiableAt (by simp))
  have md : ∀ {f g : M → ℝ}, MDifferentiableAt I 𝓘(ℝ) f x → MDifferentiableAt I 𝓘(ℝ) g x →
      MDifferentiableAt I 𝓘(ℝ) (fun y => f y * g y) x := fun hf hg =>
    (hf.hasMFDerivAt.mul' hg.hasMFDerivAt).mdifferentiableAt
  have madd : ∀ {f g : M → ℝ}, MDifferentiableAt I 𝓘(ℝ) f x → MDifferentiableAt I 𝓘(ℝ) g x →
      MDifferentiableAt I 𝓘(ℝ) (fun y => f y + g y) x := fun hf hg => hf.add hg
  have msub : ∀ {f g : M → ℝ}, MDifferentiableAt I 𝓘(ℝ) f x → MDifferentiableAt I 𝓘(ℝ) g x →
      MDifferentiableAt I 𝓘(ℝ) (fun y => f y - g y) x := fun hf hg => hf.sub hg
  have hsub : ∀ {f g : M → ℝ}, MDifferentiableAt I 𝓘(ℝ) f x → MDifferentiableAt I 𝓘(ℝ) g x →
      ∀ i, frameDeriv e i (fun y => f y - g y) x = frameDeriv e i f x - frameDeriv e i g x :=
    fun hf hg i => congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x))
      (hf.hasMFDerivAt.sub hg.hasMFDerivAt).mfderiv
  have htwo : ∀ {f : M → ℝ}, MDifferentiableAt I 𝓘(ℝ) f x →
      ∀ i, frameDeriv e i (fun y => 2 * f y) x = 2 * frameDeriv e i f x := fun hf i => by
    rw [frameDeriv_fun_mul e i mdifferentiableAt_const hf, frameDeriv_fun_const]
    ring
  have hdir : ∀ i, frameDeriv e i (fun y => spinorDirection (s y)) x =
      ![2 * (a x * frameDeriv e i a x + b x * frameDeriv e i b x
          - (c x * frameDeriv e i c x + d x * frameDeriv e i d x)),
        2 * (a x * frameDeriv e i c x + frameDeriv e i a x * c x
          + (b x * frameDeriv e i d x + frameDeriv e i b x * d x)),
        2 * (a x * frameDeriv e i d x + frameDeriv e i a x * d x
          - (b x * frameDeriv e i c x + frameDeriv e i b x * c x))] := by
    intro i
    funext j
    have hj := frameDeriv_clm_apply e i
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) hN
    simp only [ContinuousLinearMap.proj_apply] at hj
    rw [← hj]
    fin_cases j
    · show frameDeriv e i (fun y => a y * a y + b y * b y - (c y * c y + d y * d y)) x = 2 * _
      rw [hsub (madd (md ma ma) (md mb mb)) (madd (md mc mc) (md mdd mdd)),
        frameDeriv_fun_add e i (md ma ma) (md mb mb),
        frameDeriv_fun_add e i (md mc mc) (md mdd mdd),
        frameDeriv_fun_mul e i ma ma, frameDeriv_fun_mul e i mb mb, frameDeriv_fun_mul e i mc mc,
        frameDeriv_fun_mul e i mdd mdd]
      ring
    · show frameDeriv e i (fun y => 2 * (a y * c y + b y * d y)) x = 2 * _
      rw [htwo (madd (md ma mc) (md mb mdd)), frameDeriv_fun_add e i (md ma mc) (md mb mdd),
        frameDeriv_fun_mul e i ma mc, frameDeriv_fun_mul e i mb mdd]
    · show frameDeriv e i (fun y => 2 * (a y * d y - b y * c y)) x = 2 * _
      rw [htwo (msub (md ma mdd) (md mb mc)), frameDeriv_mul_sub_mul i ma mdd mb mc]
  -- the derivatives are orthogonal to the spinor
  have hlen : ∀ i, a x * frameDeriv e i a x + b x * frameDeriv e i b x
      + (c x * frameDeriv e i c x + d x * frameDeriv e i d x) = 0 := fun i => by
    have hc : (fun y => a y * a y + b y * b y + (c y * c y + d y * d y)) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hs1] with y hy
      simpa [a, b, c, d, Complex.normSq_apply] using hy
    have h : frameDeriv e i (fun y => a y * a y + b y * b y + (c y * c y + d y * d y)) x =
        frameDeriv e i (fun _ : M => (1 : ℝ)) x :=
      congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) hc.mfderiv_eq
    rw [frameDeriv_fun_const, frameDeriv_fun_add e i (madd (md ma ma) (md mb mb))
        (madd (md mc mc) (md mdd mdd)),
      frameDeriv_fun_add e i (md ma ma) (md mb mb), frameDeriv_fun_add e i (md mc mc) (md mdd mdd),
      frameDeriv_fun_mul e i ma ma, frameDeriv_fun_mul e i mb mb, frameDeriv_fun_mul e i mc mc,
      frameDeriv_fun_mul e i mdd mdd] at h
    linarith
  have hone : a x * a x + b x * b x + (c x * c x + d x * d x) = 1 := by
    simpa [a, b, c, d, Complex.normSq_apply] using hs1.self_of_nhds
  unfold areaComponent
  rw [hdir, hdir]
  have hX := hlen (k + 1)
  have hY := hlen (k + 2)
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, spinorDirection, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination
    (4 * (a x * a x + b x * b x + (c x * c x + d x * d x) + 1)
      * (frameDeriv e (k + 1) a x * frameDeriv e (k + 2) b x
        - frameDeriv e (k + 1) b x * frameDeriv e (k + 2) a x
        + (frameDeriv e (k + 1) c x * frameDeriv e (k + 2) d x
          - frameDeriv e (k + 1) d x * frameDeriv e (k + 2) c x))) * hone
      - 4 * (a x * a x + b x * b x + (c x * c x + d x * d x))
        * (a x * frameDeriv e (k + 2) b x - b x * frameDeriv e (k + 2) a x
          + (c x * frameDeriv e (k + 2) d x - d x * frameDeriv e (k + 2) c x)) * hX
      + 4 * (a x * a x + b x * b x + (c x * c x + d x * d x))
        * (a x * frameDeriv e (k + 1) b x - b x * frameDeriv e (k + 1) a x
          + (c x * frameDeriv e (k + 1) d x - d x * frameDeriv e (k + 1) c x)) * hY

end SeibergWitten
