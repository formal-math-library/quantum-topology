import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.Satellite.LoopPattern
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlideChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Meridian discs of a component

A curve round a component `i` of a link is a meridian when it is the edge of an embedded disc
that meets the link only at its centre, across `i`. All meridians of one component are carried to
one another by ambient isotopies that keep the link pointwise, so a framed link made of a link and
a meridian is determined up to isotopy by the link and the framing numbers.

## Main definitions

* `Canon.Link.IsMeridian`: the edges of meridian discs.
* `Canon.Link.snoc`: a link with one more component.

## Main results

* `Canon.Link.IsMeridianDisc.exists_ambientIsotopy`
-/

noncomputable section

open Set Filter Function Complex Metric
open scoped ContDiff Topology Real ComplexConjugate Matrix

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The point of the unit circle at the time `u`. -/
def rimPoint (u : ℝ) : ℂ := circleMap 0 1 (2 * π * u)

lemma rimPoint_eq (u : ℝ) : rimPoint u = Complex.exp ((2 * π * u : ℝ) * I) := by
  simp [rimPoint, circleMap]

lemma contDiff_rimPoint : ContDiff ℝ ∞ rimPoint :=
  (contDiff_circleMap _ _).comp (contDiff_const.mul contDiff_id)

lemma norm_rimPoint (u : ℝ) : ‖rimPoint u‖ = 1 := by simp [rimPoint]

lemma rimPoint_mem (u : ℝ) : rimPoint u ∈ closedBall (0 : ℂ) 1 := by simp [norm_rimPoint]

lemma periodic_rimPoint : Periodic rimPoint 1 := fun u => by
  simp only [rimPoint, mul_add, mul_one]
  exact periodic_circleMap _ _ _

lemma deriv_rimPoint (u : ℝ) : HasDerivAt rimPoint ((2 * π : ℝ) • (rimPoint u * I)) u := by
  have h := (hasDerivAt_circleMap 0 1 (2 * π * u)).scomp u ((hasDerivAt_id u).const_mul (2 * π))
  rw [mul_one] at h
  exact h

lemma rimPoint_eq_imp {s t : ℝ} (h : rimPoint s = rimPoint t) : ∃ k : ℤ, t = s + k := by
  rw [rimPoint_eq, rimPoint_eq, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨-n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  push_cast
  nlinarith [Real.pi_pos]

lemma range_rimPoint : range rimPoint = sphere (0 : ℂ) 1 := by
  have h : range rimPoint = range (circleMap 0 1) :=
    Surjective.range_comp (fun x => ⟨x / (2 * π), by field_simp⟩) _
  rw [h, range_circleMap, abs_one]

namespace Link

variable (M : Link) {i : Fin M.numComponents} {c : ℝ → E}

/-- A closed curve that can be added to a link as one more component. -/
structure IsExtraCurve (c : ℝ → E) : Prop where
  smooth : ContDiff ℝ ∞ c
  periodic : Periodic c 1
  deriv_ne_zero : ∀ t, deriv c t ≠ 0
  eq_imp : ∀ s t, c s = c t → ∃ k : ℤ, t = s + k
  ne_curve : ∀ k s t, c s ≠ M.curve k t

variable {M}

/-- The link with one more component, the last. -/
def snoc (h : M.IsExtraCurve c) : Link where
  numComponents := M.numComponents + 1
  curve := Fin.snoc (α := fun _ => ℝ → E) M.curve c
  smooth k := by
    cases k using Fin.lastCases <;> simp [h.smooth, M.smooth]
  periodic k := by
    cases k using Fin.lastCases with
    | last => simpa using h.periodic
    | cast k => simpa using M.periodic k
  deriv_ne_zero k t := by
    cases k using Fin.lastCases with
    | last => simpa using h.deriv_ne_zero t
    | cast k => simpa using M.deriv_ne_zero k t
  eq_imp k l s t e := by
    cases k using Fin.lastCases with
    | last =>
      cases l using Fin.lastCases with
      | last => exact ⟨rfl, h.eq_imp s t (by simpa using e)⟩
      | cast l => exact absurd (by simpa using e) (h.ne_curve l s t)
    | cast k =>
      cases l using Fin.lastCases with
      | last => exact absurd (by simpa using e.symm) (h.ne_curve k t s)
      | cast l =>
        obtain ⟨rfl, hk⟩ := M.eq_imp k l s t (by simpa using e)
        exact ⟨rfl, hk⟩

variable (M) in
/-- A disc that meets the link only at its centre, across the component `i`. -/
structure IsMeridianDisc (i : Fin M.numComponents) (η : ℂ → E) : Prop where
  smooth : ContDiff ℝ ∞ η
  immersed : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ η z)
  injOn : InjOn η (closedBall 0 1)
  crosses : ∃ t, η 0 = M.curve i t ∧ ∀ z, fderiv ℝ η 0 z ≠ deriv (M.curve i) t
  avoids : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → η z ∉ M.image

variable (M) in
/-- A curve that runs along the edge of a meridian disc of the component `i`. -/
def IsMeridian (i : Fin M.numComponents) (c : ℝ → E) : Prop :=
  ∃ η, M.IsMeridianDisc i η ∧ range c = η '' sphere 0 1

/-- Every circle about the centre of a meridian disc is an extra curve. -/
theorem IsMeridianDisc.isExtraCurve {η : ℂ → E} (h : M.IsMeridianDisc i η) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : M.IsExtraCurve fun u => η (s • rimPoint u) := by
  have hmem : ∀ u, s • rimPoint u ∈ closedBall (0 : ℂ) 1 := fun u => by
    simp [norm_rimPoint, abs_of_pos hs.1, hs.2]
  have hne : ∀ u, s • rimPoint u ≠ 0 := fun u e => by
    have := congrArg norm e
    simp [norm_rimPoint, hs.1.ne'] at this
  refine ⟨h.smooth.comp (contDiff_rimPoint.const_smul s),
    fun u => by simp only [periodic_rimPoint u], fun u e => ?_, fun a b e => ?_,
    fun k a b e => h.avoids _ (hmem a) (hne a) (e ▸ mem_iUnion.2 ⟨k, b, rfl⟩)⟩
  · have hd := (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      ((deriv_rimPoint u).const_smul s)
    replace hd : HasDerivAt (fun u => η (s • rimPoint u))
        (fderiv ℝ η (s • rimPoint u) (s • (2 * π : ℝ) • (rimPoint u * I))) u := hd
    rw [hd.deriv] at e
    have := h.immersed _ (hmem u) (e.trans (map_zero _).symm)
    have h' := congrArg norm this
    simp [norm_rimPoint, hs.1.ne', Real.pi_ne_zero] at h'
  · exact rimPoint_eq_imp
      (smul_right_injective ℂ hs.1.ne' (h.injOn (hmem a) (hmem b) e))

/-- A smooth family of extra curves is followed by an ambient isotopy that keeps the link. -/
theorem exists_ambientIsotopy_of_extraFamily {H : ℝ → ℝ → E} (hH : ContDiff ℝ ∞ (uncurry H))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, M.IsExtraCurve (H u)) :
    ∃ ψ : AmbientIsotopy, (∀ k t, ψ.toFun 1 (M.curve k t) = M.curve k t) ∧
      ∀ t, ψ.toFun 1 (H 0 t) = H 1 t := by
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_of_family
    (H := fun k u => Fin.snoc (α := fun _ => ℝ → E) M.curve (H u) k) (a := 0) (b := 1)
    (fun k => by
      cases k using Fin.lastCases with
      | last => simpa using hH
      | cast k =>
        simp only [Fin.snoc_castSucc]
        exact (M.smooth k).comp contDiff_snd)
    (fun u hu => ⟨M.snoc (h u (by rwa [uIcc_of_le zero_le_one] at hu)), Equiv.refl _,
      fun k => rfl⟩)
  exact ⟨ψ, fun k t => by simpa using hψ k.castSucc t,
    fun t => by simpa using hψ (Fin.last _) t⟩

/-- Every component has coordinates that keep clear of the other components. -/
theorem exists_frameMap (M : Link) (i : Fin M.numComponents) :
    ∃ (G : ℝ → ℂ → E) (ρ : ℝ), IsFrameMap G ∧ 0 < ρ ∧ (∀ t, G t 0 = M.curve i t) ∧
      IsEmbeddedNear G {p | ‖p.2‖ ≤ ρ} ∧
      ∀ k, k ≠ i → ∀ t x w, ‖w‖ ≤ ρ → G x w ≠ M.curve k t := by
  obtain ⟨v, hv, -⟩ := SpatialFramedLink.exists_framingNumber_eq_apply M fun _ => 0
  set γ := M.curve i
  set n : ℝ → E := fun x => crossLeft (deriv γ x) (v i x)
  set G : ℝ → ℂ → E := fun x w => γ x + w.re • v i x + w.im • n x
  have hγ : ContDiff ℝ ∞ γ := M.smooth i
  have hn : ContDiff ℝ ∞ n := by
    have hd := contDiff_euclidean.1 (contDiff_infty_iff_deriv.1 hγ).2
    have hw := contDiff_euclidean.1 (hv i).smooth
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [n, crossLeft, cross_apply] <;>
      exact ((hd _).mul (hw _)).sub ((hd _).mul (hw _))
  have hG : ContDiff ℝ ∞ (uncurry G) :=
    ((hγ.comp contDiff_fst).add ((reCLM.contDiff.comp contDiff_snd).smul
      ((hv i).smooth.comp contDiff_fst))).add
        ((imCLM.contDiff.comp contDiff_snd).smul (hn.comp contDiff_fst))
  have hper : ∀ x, n (x + 1) = n x := fun x => by
    have : deriv γ (x + 1) = deriv γ x := by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · x) (funext (M.periodic i))
    simp [n, this, (hv i).periodic x]
  have hfd : ∀ x p, fderiv ℝ (uncurry G) (x, 0) p =
      p.1 • deriv γ x + p.2.re • v i x + p.2.im • n x := fun x p => by
    have h1 : HasFDerivAt (fun p : ℝ × ℂ => γ p.1)
        ((fderiv ℝ γ x).comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) (x, 0) :=
      (hγ.differentiable (by simp) x).hasFDerivAt.comp (x, (0 : ℂ))
        (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt
    have h2 := ((reCLM.hasFDerivAt (x := (0 : ℂ))).comp (x, (0 : ℂ))
        (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt).smul
      (((hv i).smooth.differentiable (by simp) x).hasFDerivAt.comp (x, (0 : ℂ))
        (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt)
    have h3 := ((imCLM.hasFDerivAt (x := (0 : ℂ))).comp (x, (0 : ℂ))
        (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt).smul
      ((hn.differentiable (by simp) x).hasFDerivAt.comp (x, (0 : ℂ))
        (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt)
    have h : HasFDerivAt (uncurry G) _ (x, 0) := (h1.add h2).add h3
    rw [h.fderiv]
    simp [fderiv_eq_smul_deriv]
  have hframe : IsFrameMap G := by
    refine ⟨hG, fun x w => by simp [G, γ, M.periodic i x, (hv i).periodic x, hper x],
      fun x x' e => (M.eq_imp i i x x' (by simpa [G] using e)).2, fun x => ?_⟩
    simp only [hfd]
    simp only [one_smul, zero_smul, Complex.zero_re, Complex.zero_im, Complex.one_re,
      Complex.one_im, I_re, I_im, add_zero, zero_add]
    have hne : n x ≠ 0 := by
      intro e
      have hcr : (deriv γ x).ofLp ⨯₃ (v i x).ofLp = 0 := by
        simpa [n, crossLeft] using e
      have hind : LinearIndependent ℝ ![(deriv γ x).ofLp, (v i x).ofLp] := by
        refine (LinearIndependent.pair_iff' fun h0 => M.deriv_ne_zero i x ?_).2 fun c hc =>
          (hv i).ne_smul_deriv x c ?_
        · ext j; exact congrFun h0 j
        · ext j; exact (congrFun hc j).symm
      exact (crossProduct_ne_zero_iff_linearIndependent.2 hind) hcr
    have : GaussIntegral.triple (deriv γ x) (v i x) (n x) = n x 0 ^ 2 + n x 1 ^ 2 + n x 2 ^ 2 := by
      simp [GaussIntegral.triple_def, n, crossLeft, cross_apply]
      ring
    rw [this]
    by_contra h
    refine hne ?_
    have h0 : n x 0 ^ 2 = 0 := by nlinarith [sq_nonneg (n x 0), sq_nonneg (n x 1), sq_nonneg (n x 2)]
    have h1 : n x 1 ^ 2 = 0 := by nlinarith [sq_nonneg (n x 0), sq_nonneg (n x 1), sq_nonneg (n x 2)]
    have h2 : n x 2 ^ 2 = 0 := by nlinarith [sq_nonneg (n x 0), sq_nonneg (n x 1), sq_nonneg (n x 2)]
    ext j
    fin_cases j <;> simp [pow_eq_zero_iff two_ne_zero |>.1 h0, pow_eq_zero_iff two_ne_zero |>.1 h1,
      pow_eq_zero_iff two_ne_zero |>.1 h2]
  have hemb := eventually_isEmbeddedNear (G := fun _ => G) (hG.comp contDiff_snd)
    fun _ _ => hframe
  -- keep clear of the other components
  have hav : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ k, k ≠ i →
      G p.1 w ≠ M.curve k p.2 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p _ => ?_
    refine eventually_all.2 fun k => ?_
    rcases eq_or_ne k i with hk | hk
    · exact Eventually.of_forall fun q h => absurd hk h
    have h0 : G p.1 0 ≠ M.curve k p.2 := fun e =>
      hk (M.eq_imp i k p.1 p.2 (by simpa [G] using e)).1.symm
    have hc : Continuous fun q : ℂ × ℝ × ℝ => G q.2.1 q.1 :=
      hG.continuous.comp (continuous_snd.fst.prodMk continuous_fst)
    filter_upwards [(isOpen_ne_fun hc ((M.smooth k).continuous.comp continuous_snd.snd)).mem_nhds
      (show ((0 : ℂ), p) ∈ _ from h0)] with q hq _ using hq
  obtain ⟨r, hr, hav⟩ := Metric.eventually_nhds_iff.1 hav
  obtain ⟨δ, ⟨hδ, hδr⟩, hδ0⟩ :=
    (((hemb.filter_mono nhdsWithin_le_nhds).and ((eventually_lt_nhds hr).filter_mono
      nhdsWithin_le_nhds)).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨G, δ, hframe, hδ0, fun t => by simp [G, γ], hδ 0 (by simp), fun k hk t x w hw e => ?_⟩
  refine hav (y := w) (by simpa using lt_of_le_of_lt hw hδr) (Int.fract x, Int.fract t)
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩ k hk ?_
  have hGp : Periodic (fun x => G x w) 1 := fun x => hframe.periodic x w
  show G (x - ⌊x⌋) w = M.curve k (t - ⌊t⌋)
  rw [show x - (⌊x⌋ : ℝ) = x - (⌊x⌋ : ℤ) * 1 by simp, show t - (⌊t⌋ : ℝ) = t - (⌊t⌋ : ℤ) * 1 by simp,
    hGp.sub_int_mul_eq, (M.periodic k).sub_int_mul_eq, e]

section Normalise

variable {G : ℝ → ℂ → E} {ρ : ℝ} (hG : IsFrameMap G) (hax : ∀ t, G t 0 = M.curve i t)
  (hemb : IsEmbeddedNear G {p | ‖p.2‖ ≤ ρ})
  (hav : ∀ k, k ≠ i → ∀ t x w, ‖w‖ ≤ ρ → G x w ≠ M.curve k t)
include hG hax hemb hav

/-- A loop in the coordinates, off the axis, that is embedded in its plane part is an extra
curve. -/
lemma isExtraCurve_tube {W : ℂ → ℝ × ℂ} (hW : ContDiff ℝ ∞ W)
    (hbd : ∀ z ∈ sphere (0 : ℂ) 1, (W z).2 ≠ 0 ∧ ‖(W z).2‖ ≤ ρ)
    (hinj : InjOn (fun z => (W z).2) (sphere (0 : ℂ) 1))
    (himm : ∀ u, (fderiv ℝ W (rimPoint u) (rimPoint u * I)).2 ≠ 0) :
    M.IsExtraCurve fun u => uncurry G (W (rimPoint u)) := by
  have hs : ∀ u, rimPoint u ∈ sphere (0 : ℂ) 1 := fun u => by simp [norm_rimPoint]
  refine ⟨hG.contDiff.comp (hW.comp contDiff_rimPoint),
    fun u => by simp only [periodic_rimPoint u], fun u e => ?_, fun a b e => ?_,
    fun k a b e => ?_⟩
  · have hd : HasDerivAt (fun u => uncurry G (W (rimPoint u))) _ u :=
      (hG.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
        ((hW.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u (deriv_rimPoint u))
    rw [hd.deriv] at e
    have h0 := congrArg Prod.snd (hemb.2 _ (hbd _ (hs u)).2 (e.trans (map_zero _).symm))
    simp only [map_smul, Prod.smul_snd, Prod.snd_zero, smul_eq_zero, mul_eq_zero,
      OfNat.ofNat_ne_zero, Real.pi_ne_zero, or_self, false_or] at h0
    exact himm u h0
  · obtain ⟨k, hk⟩ := hemb.1 _ (hbd _ (hs a)).2 _ (hbd _ (hs b)).2 e
    have := congrArg Prod.snd hk
    exact rimPoint_eq_imp (hinj (hs a) (hs b) (by simpa using this.symm))
  · rcases eq_or_ne k i with rfl | hk
    · obtain ⟨m, hm⟩ := hemb.1 _ (hbd _ (hs a)).2 (b, 0)
        (by simpa using (norm_nonneg _).trans (hbd _ (hs a)).2) (e.trans (hax b).symm)
      exact (hbd _ (hs a)).1 (by simpa using (congrArg Prod.snd hm).symm)
    · exact hav k hk b _ _ (hbd _ (hs a)).2 e

/-- A smooth family of loops in the coordinates is followed by an ambient isotopy that keeps the
link. -/
lemma exists_ambientIsotopy_tubeFamily {W : ℝ → ℂ → ℝ × ℂ} (hW : ContDiff ℝ ∞ (uncurry W))
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1, (W s z).2 ≠ 0 ∧ ‖(W s z).2‖ ≤ ρ)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun z => (W s z).2) (sphere (0 : ℂ) 1))
    (himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, (fderiv ℝ (W s) (rimPoint u) (rimPoint u * I)).2 ≠ 0) :
    ∃ ψ : AmbientIsotopy, (∀ k t, ψ.toFun 1 (M.curve k t) = M.curve k t) ∧
      ψ.toFun 1 '' ((fun z => uncurry G (W 0 z)) '' sphere 0 1) =
        (fun z => uncurry G (W 1 z)) '' sphere 0 1 := by
  obtain ⟨ψ, hM, hψ⟩ := exists_ambientIsotopy_of_extraFamily (M := M)
    (H := fun u t => uncurry G (W u (rimPoint t)))
    (hG.contDiff.comp (hW.comp (contDiff_fst.prodMk (contDiff_rimPoint.comp contDiff_snd))))
    fun u hu => isExtraCurve_tube hG hax hemb hav
      (hW.comp (contDiff_const.prodMk contDiff_id)) (hbd u hu) (hinj u hu) (himm u hu)
  refine ⟨ψ, hM, ?_⟩
  rw [← range_rimPoint, ← range_comp, ← range_comp, ← range_comp]
  exact congrArg range (funext hψ)

/-- The standard loop in the coordinates is the edge of a meridian disc. -/
lemma isMeridianDisc_tube (hρ : 0 < ρ) :
    M.IsMeridianDisc i fun z => G 0 ((ρ / 2) • z) := by
  have hle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖(ρ / 2) • z‖ ≤ ρ := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg z]
  have hfd : ∀ z v, fderiv ℝ (fun z => G 0 ((ρ / 2) • z)) z v =
      fderiv ℝ (uncurry G) (0, (ρ / 2) • z) (0, (ρ / 2) • v) := fun z v =>
    DFunLike.congr_fun ((hG.contDiff.differentiable (by simp) _).hasFDerivAt.comp z
      ((hasFDerivAt_const (0 : ℝ) z).prodMk ((hasFDerivAt_id z).const_smul (ρ / 2)))).fderiv v
  refine ⟨hG.contDiff.comp (contDiff_const.prodMk (contDiff_id.const_smul _)),
    fun z hz v v' e => ?_, fun z hz z' hz' e => ?_, ⟨0, by simpa using hax 0, fun v e => ?_⟩,
    fun z hz hz0 h => ?_⟩
  · rw [hfd, hfd] at e
    simpa [hρ.ne'] using hemb.2 _ (hle z hz) e
  · obtain ⟨k, hk⟩ := hemb.1 (_, _) (hle z hz) (_, _) (hle z' hz') e
    simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at hk
    exact smul_right_injective ℂ (half_pos hρ).ne' hk.2.symm
  · have hK : deriv (M.curve i) 0 = fderiv ℝ (uncurry G) (0, 0) (1, 0) := by
      have h := (hG.contDiff.differentiable (by simp) ((0 : ℝ), (0 : ℂ))).hasFDerivAt
        |>.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℂ)))
      rw [show uncurry G ∘ (fun x : ℝ => (id x, (0 : ℂ))) = M.curve i from funext hax] at h
      exact h.deriv
    rw [hfd, smul_zero, hK] at e
    simpa using hemb.2 (0, 0) (by simpa using hρ.le) e
  · obtain ⟨k, t, e⟩ := mem_iUnion.1 h
    rcases eq_or_ne k i with rfl | hk
    · obtain ⟨m, hm⟩ := hemb.1 (_, _) (hle z hz) (t, 0) (by simpa using hρ.le)
        (e.symm.trans (hax t).symm)
      simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at hm
      simp [hρ.ne', hz0] at hm
    · exact hav k hk t _ _ (hle z hz) e.symm

/-- The small circles of a meridian disc become linear loops in the coordinates. -/
lemma IsMeridianDisc.exists_linear (hρ : 0 < ρ) {η : ℂ → E} (h : M.IsMeridianDisc i η) :
    ∃ (t₀ r : ℝ) (A : ℂ →L[ℝ] ℝ × ℂ) (ψ : AmbientIsotopy),
      0 < r ∧ Injective ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp A) ∧
      r * ‖(ContinuousLinearMap.snd ℝ ℝ ℂ).comp A‖ ≤ ρ / 4 ∧
      (∀ k t, ψ.toFun 1 (M.curve k t) = M.curve k t) ∧
      ψ.toFun 1 '' (η '' sphere 0 1) =
        (fun z => uncurry G ((t₀, 0) + r • A z)) '' sphere 0 1 := by
  obtain ⟨t₀, hc0, hcr⟩ := h.crosses
  set p₀ : ℝ × ℂ := (t₀, 0) with hp
  have hp₀ : uncurry G p₀ = η 0 := (hax t₀).trans hc0.symm
  have hF : ContDiffAt ℝ ∞ (uncurry G) p₀ := hG.contDiff.contDiffAt
  have hequiv : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ ρ →
      ∃ D : (ℝ × ℂ) ≃L[ℝ] E, HasFDerivAt (uncurry G) (D : (ℝ × ℂ) →L[ℝ] E) p := fun p hp' => by
    have hinj := hemb.2 p hp'
    refine ⟨(LinearEquiv.ofBijective (fderiv ℝ (uncurry G) p).toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        simp [Complex.finrank_real_complex])).1 hinj⟩).toContinuousLinearEquiv, ?_⟩
    exact (hG.contDiff.differentiable (by simp) p).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v => rfl)
  obtain ⟨D, hD⟩ := hequiv p₀ (by simp [p₀, hρ.le])
  set inv := hF.localInverse hD (by simp)
  have hinv : ContDiffAt ℝ ∞ inv (η 0) := hp₀ ▸ hF.to_localInverse hD (by simp)
  set Ω : ℂ → ℝ × ℂ := inv ∘ η
  have hΩs : ContDiffAt ℝ ∞ Ω 0 := hinv.comp 0 h.smooth.contDiffAt
  have hΩ0 : Ω 0 = p₀ := by
    simp only [Ω, comp_apply, ← hp₀]
    exact hF.localInverse_apply_image hD (by simp)
  have hΩG : ∀ᶠ z in 𝓝 (0 : ℂ), uncurry G (Ω z) = η z :=
    (h.smooth.continuous.tendsto' 0 _ hp₀.symm).eventually
      (hF.hasStrictFDerivAt' hD (by simp)).eventually_right_inverse
  set A := fderiv ℝ Ω 0
  have hAd : ∀ z, fderiv ℝ (uncurry G) p₀ (A z) = fderiv ℝ η 0 z := fun z => by
    have h1 := (hG.contDiff.differentiable (by simp) (Ω 0)).hasFDerivAt.comp (0 : ℂ)
      (hΩs.differentiableAt (by simp)).hasFDerivAt
    have h2 := (h1.congr_of_eventuallyEq
      ((hΩG.mono fun _ e => e.symm) : η =ᶠ[𝓝 0] uncurry G ∘ Ω)).fderiv
    rw [h2, hΩ0]
    rfl
  set B : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp A
  have hB : Injective B := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hK : deriv (M.curve i) t₀ = fderiv ℝ (uncurry G) p₀ (1, 0) := by
      have h1 := (hG.contDiff.differentiable (by simp) p₀).hasFDerivAt.comp_hasDerivAt t₀
        ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (0 : ℂ)))
      rw [show uncurry G ∘ (fun x : ℝ => (id x, (0 : ℂ))) = M.curve i from funext hax] at h1
      exact h1.deriv
    have hA : A z = (A z).1 • ((1 : ℝ), (0 : ℂ)) := Prod.ext (by simp) (by simpa [B] using hz)
    by_contra hz0
    rcases eq_or_ne (A z).1 0 with hl | hl
    · refine hz0 (h.immersed 0 (by simp) ?_)
      rw [map_zero, ← hAd, hA, hl, zero_smul, map_zero]
    · refine hcr ((A z).1⁻¹ • z) ?_
      rw [map_smul, ← hAd]
      rw [show fderiv ℝ (uncurry G) p₀ (A z) = (A z).1 • fderiv ℝ (uncurry G) p₀ (1, 0) by
        rw [← map_smul, ← hA], smul_smul, inv_mul_cancel₀ hl, one_smul, hK]
  obtain ⟨κ, hκ, hκA⟩ := B.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hB)
  have hκB : ∀ z, ‖z‖ ≤ (κ : ℝ) * ‖B z‖ := fun z => by simpa using hκA.le_mul_dist z 0
  have hκpos : (0 : ℝ) < κ := hκ
  set δ : ℝ := 1 / (4 * κ) with hδdef
  have hδ : 0 < δ := by positivity
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), (uncurry G (Ω z) = η z ∧ ContDiffAt ℝ ∞ Ω z) ∧
      ‖fderiv ℝ Ω z - A‖ ≤ δ ∧ ‖(Ω z).2‖ ≤ ρ / 2 ∧ ‖A z‖ ≤ ρ / 4 := by
    set e := hF.toOpenPartialHomeomorph (uncurry G) hD (by simp)
    have hsm : ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ Ω z := by
      filter_upwards [(h.smooth.continuous.tendsto' 0 _ hp₀.symm).eventually
        (e.open_target.mem_nhds (hF.image_mem_toOpenPartialHomeomorph_target hD (by simp))),
        hΩs.continuousAt.snd.eventually (closedBall_mem_nhds _ hρ)] with z hz hz'
      obtain ⟨D', hD'⟩ := hequiv (Ω z) (by simpa [hΩ0, hp] using hz')
      exact (e.contDiffAt_symm (n := ∞) hz hD' hG.contDiff.contDiffAt).comp z h.smooth.contDiffAt
    refine (hΩG.and hsm).and
      ((hΩs.continuousAt_fderiv (by simp)).eventually (closedBall_mem_nhds A hδ) |>.mono
        (fun z hz => mem_closedBall_iff_norm.1 hz) |>.and ((Eventually.and ?_ ?_)))
    · filter_upwards [hΩs.continuousAt.snd.eventually (closedBall_mem_nhds _ (half_pos hρ))]
        with z hz
      simpa [hΩ0, hp] using hz
    · filter_upwards [(A.continuous.tendsto' 0 0 (map_zero _)).eventually (closedBall_mem_nhds
        (0 : ℝ × ℂ) (show 0 < ρ / 4 by positivity))] with z hz
      simpa using hz
  obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨r, hr, hrr', hr1, hrB⟩ : ∃ r, 0 < r ∧ r < r' ∧ r ≤ 1 ∧ r * ‖B‖ ≤ ρ / 4 := by
    refine ⟨min (min (r' / 2) 1) (ρ / 4 / (‖B‖ + 1)),
      lt_min (lt_min (half_pos hr') one_pos) (by positivity),
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith),
      (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg B]
  have hin : ∀ z, ‖z‖ ≤ r → dist z (0 : ℂ) < r' := fun z hz => by
    simpa using lt_of_le_of_lt hz hrr'
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, ‖r • z‖ ≤ r := fun z hz => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hz, Real.norm_of_nonneg hr.le, mul_one]
  set σ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  obtain ⟨ψ₁, hM₁, hψ₁⟩ := exists_ambientIsotopy_of_extraFamily (M := M)
    (H := fun u t => η (((1 - σ u) + σ u * r) • rimPoint t))
    (h.smooth.comp ((((contDiff_const (c := (1 : ℝ))).sub
      (Real.smoothTransition.contDiff.comp contDiff_fst)).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)).smul
          (contDiff_rimPoint.comp contDiff_snd)))
    fun u _ => h.isExtraCurve ⟨by nlinarith [(hσ u).1, (hσ u).2],
      by nlinarith [(hσ u).1, (hσ u).2]⟩
  -- a cutoff makes the map of the disc smooth everywhere
  let χ : ContDiffBump (0 : ℂ) := ⟨(2 * r + r') / 3, (r + 2 * r') / 3, by linarith, by linarith⟩
  set Ω' : ℂ → ℝ × ℂ := fun z => χ z • Ω z
  have hΩ's : ContDiff ℝ ∞ Ω' := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport (χ : ℂ → ℝ)
    · rw [χ.tsupport_eq, mem_closedBall] at hz
      exact χ.contDiff.contDiffAt.smul
        (hball (lt_of_le_of_lt hz (show (r + 2 * r') / 3 < r' by linarith))).1.2
    · exact (contDiffAt_const (c := (0 : ℝ × ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hz)
          fun y hy => by simp [Ω', image_eq_zero_of_notMem_tsupport hy])
  have hΩ'eq : ∀ z, ‖z‖ ≤ r → Ω' =ᶠ[𝓝 z] Ω := fun z hz => by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (x := z)
      (show z ∈ ball (0 : ℂ) ((2 * r + r') / 3) by simpa using by linarith)] with y hy
    simp [Ω', hy]
  set W : ℝ → ℂ → ℝ × ℂ := fun s z => (1 - σ s) • Ω' (r • z) + σ s • (p₀ + A (r • z))
  have hd : ∀ s z, ‖r • z‖ ≤ r → HasFDerivAt (W s)
      (((1 - σ s) • fderiv ℝ Ω (r • z) + σ s • A).comp (r • ContinuousLinearMap.id ℝ ℂ)) z := by
    intro s z hz
    have h1 : HasFDerivAt Ω' (fderiv ℝ Ω (r • z)) (r • z) :=
      ((hball (hin _ hz)).1.2.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq
        (hΩ'eq _ hz)
    exact ((h1.const_smul (1 - σ s)).add ((A.hasFDerivAt.const_add p₀).const_smul (σ s))).comp z
      ((hasFDerivAt_id z).const_smul r)
  have hclose : ∀ s, ∀ y, ‖y‖ ≤ r →
      ‖(1 - σ s) • fderiv ℝ Ω y + σ s • A - A‖ ≤ δ := fun s y hy => by
    rw [show (1 - σ s) • fderiv ℝ Ω y + σ s • A - A = (1 - σ s) • (fderiv ℝ Ω y - A) by module,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hσ s).2)]
    nlinarith [(hball (hin _ hy)).2.1, (hσ s).1, (hσ s).2, norm_nonneg (fderiv ℝ Ω y - A)]
  have hsmall : ∀ v w : ℂ, B v = w → ‖w‖ ≤ δ * ‖v‖ → v = 0 := fun v w hv hw => by
    have h1 : ‖v‖ ≤ ‖v‖ / 4 := by
      refine (hκB v).trans ((mul_le_mul_of_nonneg_left (hv ▸ hw) hκpos.le).trans_eq ?_)
      simp only [δ]
      field_simp
    exact norm_le_zero_iff.1 (by linarith)
  have hWsnd : ∀ s z z', ‖r • z‖ ≤ r → ‖r • z'‖ ≤ r → (W s z).2 = (W s z').2 → z = z' := by
    intro s z z' hz hz' e
    have hb := (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := Ω) (f' := fderiv ℝ Ω) (φ := A) (C := δ) (fun y hy =>
        (((hball (hin y (by simpa using hy))).1.2).differentiableAt
          (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => (hball (hin y (by simpa using hy))).2.1) (x := r • z') (y := r • z)
      (mem_closedBall_zero_iff.2 hz') (mem_closedBall_zero_iff.2 hz)
    have h1 : (1 - σ s) • (Ω (r • z) - Ω (r • z') - A (r • z - r • z')).2 =
        -B (r • z - r • z') := by
      simp only [W, (hΩ'eq _ hz).eq_of_nhds, (hΩ'eq _ hz').eq_of_nhds, Prod.snd_add,
        Prod.smul_snd] at e
      simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', map_sub,
        Prod.snd_sub, smul_sub]
      linear_combination (norm := module) e
    have h2 := hsmall (r • z - r • z') _ rfl (by
      rw [← norm_neg, ← h1, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hσ s).2)]
      have h3 := (norm_snd_le _).trans hb
      nlinarith [(hσ s).1, (hσ s).2,
        norm_nonneg (Ω (r • z) - Ω (r • z') - A (r • z - r • z')).2])
    exact smul_right_injective ℂ hr.ne' (sub_eq_zero.1 h2)
  have hWs : ContDiff ℝ ∞ (uncurry W) :=
    (((contDiff_const (c := (1 : ℝ))).sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
      (hΩ's.comp (contDiff_snd.const_smul r))).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        (contDiff_const.add (A.contDiff.comp (contDiff_snd.const_smul r))))
  have hne0 : ∀ s, ∀ z ∈ sphere (0 : ℂ) 1, (W s z).2 ≠ 0 := fun s z hz e => by
    have h0 : (W s 0).2 = 0 := by
      simp [W, (hΩ'eq 0 (by simpa using hr.le)).eq_of_nhds, hΩ0, hp]
    have := hWsnd s z 0 (hsph z hz) (by simpa using hr.le) (e.trans h0.symm)
    simp [this] at hz
  have hle : ∀ s, ∀ z ∈ sphere (0 : ℂ) 1, ‖(W s z).2‖ ≤ ρ := fun s z hz => by
    obtain ⟨-, -, h4, h6⟩ := hball (hin _ (hsph z hz))
    simp only [W, (hΩ'eq _ (hsph z hz)).eq_of_nhds, hp, Prod.snd_add, Prod.smul_snd, zero_add]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hσ s).1,
      abs_of_nonneg (sub_nonneg.2 (hσ s).2)]
    nlinarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 (hσ s).2),
      mul_le_mul_of_nonneg_left ((norm_snd_le _).trans h6) (hσ s).1, (hσ s).1, (hσ s).2]
  have himm : ∀ s u, (fderiv ℝ (W s) (rimPoint u) (rimPoint u * I)).2 ≠ 0 := fun s u e => by
    have hn := hsph (rimPoint u) (by simp [norm_rimPoint])
    rw [(hd s _ hn).fderiv] at e
    have h1 : r • (rimPoint u * I) = 0 := by
      refine hsmall _ _ rfl ?_
      refine le_trans ?_ ((ContinuousLinearMap.le_of_opNorm_le _ (hclose s _ hn)
        (r • (rimPoint u * I))))
      refine le_trans (le_of_eq ?_) (norm_snd_le _)
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply] at e
      rw [sub_apply, Prod.snd_sub, e, zero_sub, norm_neg]
      rfl
    have := congrArg norm h1
    simp [norm_rimPoint, hr.ne'] at this
  obtain ⟨ψ₂, hM₂, hψ₂⟩ := exists_ambientIsotopy_tubeFamily hG hax hemb hav hWs
    (fun s _ z hz => ⟨hne0 s z hz, hle s z hz⟩)
    (fun s _ z hz z' hz' e => hWsnd s z z' (hsph z hz) (hsph z' hz') e) (fun s _ => himm s)
  refine ⟨t₀, r, A, ψ₁.trans ψ₂, hr, hB, hrB, fun k t => ?_, ?_⟩
  · show ψ₂.toFun 1 (ψ₁.toFun 1 _) = _
    rw [hM₁, hM₂]
  · have h1 : ψ₁.toFun 1 '' (η '' sphere 0 1) = (fun z => uncurry G (W 0 z)) '' sphere 0 1 := by
      rw [← range_rimPoint, ← range_comp, ← range_comp, ← range_comp]
      refine congrArg range (funext fun t => ?_)
      have hn := hsph (rimPoint t) (by simp [norm_rimPoint])
      simp only [W, σ, comp_apply, Real.smoothTransition.zero, sub_zero, one_smul, zero_smul,
        add_zero, (hΩ'eq _ hn).eq_of_nhds, (hball (hin _ hn)).1.1]
      simpa [σ] using hψ₁ t
    show (ψ₂.toFun 1 ∘ ψ₁.toFun 1) '' _ = _
    rw [image_comp, h1, hψ₂]
    simp only [W, σ, Real.smoothTransition.one, sub_self, zero_smul, one_smul, zero_add, map_smul]
    rfl

/-- Linear loops in the coordinates are carried to the standard loop. -/
lemma exists_linear_to_standard (hρ : 0 < ρ) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) (A : ℂ →L[ℝ] ℝ × ℂ)
    (hB : Injective ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp A))
    (hrB : r * ‖(ContinuousLinearMap.snd ℝ ℝ ℂ).comp A‖ ≤ ρ / 4) :
    ∃ ψ : AmbientIsotopy, (∀ k t, ψ.toFun 1 (M.curve k t) = M.curve k t) ∧
      ψ.toFun 1 '' ((fun z => uncurry G ((t₀, 0) + r • A z)) '' sphere 0 1) =
        (fun z => G 0 ((ρ / 2) • z)) '' sphere 0 1 := by
  set B := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp A
  set σ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hrim : ∀ u, rimPoint u * I ≠ 0 := fun u =>
    mul_ne_zero (fun e => by simpa [e] using norm_rimPoint u) I_ne_zero
  have hb1 : B 1 ≠ 0 := fun e => one_ne_zero (hB (e.trans (map_zero B).symm))
  set a : ℂ := (r : ℂ) * B 1
  have ha : a ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hr.ne') hb1
  have han : ‖a‖ ≤ ρ / 4 := by
    have := B.le_opNorm 1
    simp only [norm_one, mul_one] at this
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left this hr.le).trans hrB
  set β : ℂ := B I / B 1
  have hBz : ∀ z, (r : ℂ) * B z = a * (z.re + z.im * β) := fun z => by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul, show B I = B 1 * β by simp [β, mul_div_cancel₀ _ hb1]]
    simp only [Complex.real_smul, a]
    ring
  have hβ : β.im ≠ 0 := fun e => by
    have h0 : (-β.re : ℂ) + β = 0 := by apply Complex.ext <;> simp [e]
    have h1 : (r : ℂ) * B ⟨-β.re, 1⟩ = 0 := by rw [hBz]; simp [h0]
    have := hB (((mul_eq_zero.1 h1).resolve_left (ofReal_ne_zero.2 hr.ne')).trans (map_zero B).symm)
    simpa using congrArg Complex.im this
  obtain ⟨ε, hε, hεβ⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * β.im := by
    rcases lt_or_gt_of_ne hβ with h | h
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  have hnb : ‖a * β‖ ≤ ρ / 4 := by
    have h1 : a * β = (r : ℂ) * B I := by simp [a, β, mul_assoc, mul_div_cancel₀ _ hb1]
    have := B.le_opNorm I
    simp only [norm_I, mul_one] at this
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left this hr.le).trans hrB
  -- the plane part becomes conformal
  set T : ℝ → ℂ → ℂ := fun s z => (z.re : ℂ) * a +
    (z.im : ℂ) * (((1 - σ s : ℝ) : ℂ) * (a * β) + ((σ s * ε : ℝ) : ℂ) * (a * I))
  have hTd : ∀ s z v, fderiv ℝ (T s) z v = T s v := fun s z v => by
    let L : ℂ →L[ℝ] ℂ := ((ContinuousLinearMap.mul ℝ ℂ).flip a).comp (ofRealCLM.comp reCLM) +
      ((ContinuousLinearMap.mul ℝ ℂ).flip (((1 - σ s : ℝ) : ℂ) * (a * β) +
        ((σ s * ε : ℝ) : ℂ) * (a * I))).comp (ofRealCLM.comp imCLM)
    have hL : T s = L := funext fun z => by
      simp [T, L]
      ring
    rw [hL, L.fderiv]
  have hTinj : ∀ s, Injective (T s) := fun s p q e => by
    have e' : ((p - q).re : ℂ) + (p - q).im * (((1 - σ s : ℝ) : ℂ) * β +
        ((σ s * ε : ℝ) : ℂ) * I) = 0 := by
      refine mul_left_cancel₀ ha ?_
      simp only [T] at e
      push_cast at e ⊢
      simp only [Complex.sub_re, Complex.sub_im]
      push_cast
      linear_combination e
    have him := congrArg Complex.im e'
    simp at him
    have hpos : (1 - σ s) * β.im + σ s * ε ≠ 0 := fun h0 => by
      rcases (hσ s).1.eq_or_lt with h | h
      · simp [← h, hβ] at h0
      · rcases hε with rfl | rfl <;> nlinarith [mul_nonneg (sub_nonneg.2 (hσ s).2) hεβ.le]
    obtain hi : p.im - q.im = 0 := (him.resolve_right fun h0 => hpos (by linarith))
    have hre := congrArg Complex.re e'
    simp [hi] at hre
    exact Complex.ext (by linarith) (by linarith)
  have hTn : ∀ s z, ‖z‖ = 1 → ‖T s z‖ ≤ ρ := fun s z hz => by
    have hre := abs_re_le_norm z
    have him := abs_im_le_norm z
    rw [hz] at hre him
    have hεn : |σ s * ε| = σ s := by
      rcases hε with rfl | rfl <;> simp [abs_of_nonneg (hσ s).1]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(z.re : ℂ) * a‖ ≤ ρ / 4 := by
      rw [norm_mul, Complex.norm_real]
      exact (mul_le_of_le_one_left (norm_nonneg _) hre).trans han
    have h2 : ‖((1 - σ s : ℝ) : ℂ) * (a * β) + ((σ s * ε : ℝ) : ℂ) * (a * I)‖ ≤ ρ / 4 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul ((σ s * ε : ℝ) : ℂ), norm_mul a I, norm_I, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hεn,
        abs_of_nonneg (sub_nonneg.2 (hσ s).2)]
      nlinarith [mul_le_mul_of_nonneg_left hnb (sub_nonneg.2 (hσ s).2),
        mul_le_mul_of_nonneg_left han (hσ s).1]
    rw [norm_mul (z.im : ℂ), Complex.norm_real]
    have h3 := (mul_le_of_le_one_left (norm_nonneg _) him).trans h2
    simp only [Real.norm_eq_abs] at h3 ⊢
    linarith
  set W₁ : ℝ → ℂ → ℝ × ℂ := fun s z => (t₀ + (1 - σ s) * (r * (A z).1), T s z)
  have hW₁ : ContDiff ℝ ∞ (uncurry W₁) := by
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => σ p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    refine (contDiff_const.add ((contDiff_const.sub hs).mul (contDiff_const.mul
      (A.contDiff.comp contDiff_snd).fst))).prodMk ?_
    exact ((ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_snd)).mul contDiff_const).add
      ((ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_snd)).mul
        (((ofRealCLM.contDiff.comp (contDiff_const.sub hs)).mul contDiff_const).add
          ((ofRealCLM.contDiff.comp (hs.mul contDiff_const)).mul contDiff_const)))
  have h0 : ∀ s, T s 0 = 0 := fun s => by simp [T]
  obtain ⟨ψ₁, hM₁, hψ₁⟩ := exists_ambientIsotopy_tubeFamily hG hax hemb hav hW₁
    (fun s _ z hz => ⟨fun e => by
      have := hTinj s (e.trans (h0 s).symm)
      simp [this] at hz, hTn s z (mem_sphere_zero_iff_norm.1 hz)⟩)
    (fun s _ z _ z' _ e => hTinj s e) (fun s _ u e => by
      have hd : DifferentiableAt ℝ (W₁ s) (rimPoint u) :=
        ((hW₁.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
      have h1 : (fderiv ℝ (W₁ s) (rimPoint u) (rimPoint u * I)).2 =
          T s (rimPoint u * I) := by
        rw [← hTd s (rimPoint u), show T s = fun z => (W₁ s z).2 from rfl,
          hd.hasFDerivAt.snd.fderiv]
        rfl
      exact hrim u (hTinj s ((h1.symm.trans e).trans (h0 s).symm)))
  -- it turns and slides to the standard loop
  set refl : ℂ → ℂ := fun z => z.re + z.im * ((ε : ℂ) * I)
  have hrefl : ∀ z, ‖refl z‖ = ‖z‖ ∧ refl (refl z) = z := fun z => by
    rcases hε with h | h
    · have e : ∀ z, refl z = z := fun z => by simp [refl, h]
      simp [e]
    · have e : ∀ z, refl z = conj z := fun z => by apply Complex.ext <;> simp [refl, h]
      simp [e]
  set q : ℝ → ℂ := fun s => Complex.exp (((1 - σ s : ℝ) : ℂ) * Complex.log a +
    ((σ s : ℝ) : ℂ) * (Real.log (ρ / 2) : ℂ))
  have hqn : ∀ s, ‖q s‖ ≤ ρ := fun s => by
    have h1 : Real.log (ρ / 2) ≤ Real.log ρ := Real.log_le_log (half_pos hρ) (by linarith)
    have h2 : Real.log ‖a‖ ≤ Real.log ρ := Real.log_le_log (norm_pos_iff.2 ha) (by linarith)
    rw [Complex.norm_exp]
    refine le_of_le_of_eq (Real.exp_le_exp.2 ?_) (Real.exp_log hρ)
    simp [Complex.log_re]
    nlinarith [(hσ s).1, (hσ s).2]
  set W₂ : ℝ → ℂ → ℝ × ℂ := fun s z => ((1 - σ s) * t₀, q s * refl z)
  have hW₂ : ContDiff ℝ ∞ (uncurry W₂) := by
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => σ p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub hs).mul contDiff_const).prodMk
      (((((ofRealCLM.contDiff.comp (contDiff_const.sub hs)).mul contDiff_const).add
        ((ofRealCLM.contDiff.comp hs).mul contDiff_const)).cexp).mul
          ((ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_snd)).add
            ((ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_snd)).mul contDiff_const)))
  have hq0 : ∀ s z, q s * refl z = 0 → z = 0 := fun s z e => by
    rw [← norm_eq_zero, ← (hrefl z).1, norm_eq_zero]
    exact (mul_eq_zero.1 e).resolve_left (Complex.exp_ne_zero _)
  obtain ⟨ψ₂, hM₂, hψ₂⟩ := exists_ambientIsotopy_tubeFamily hG hax hemb hav hW₂
    (fun s _ z hz => ⟨fun e => by
      have := hq0 s z e
      simp [this] at hz, by
      show ‖q s * refl z‖ ≤ ρ
      rw [norm_mul, (hrefl z).1, mem_sphere_zero_iff_norm.1 hz, mul_one]
      exact hqn s⟩)
    (fun s _ z _ z' _ e => by
      have := congrArg refl (mul_left_cancel₀ (Complex.exp_ne_zero _) e)
      rwa [(hrefl z).2, (hrefl z').2] at this)
    (fun s _ u e => by
      let R : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ (q s)).comp
        (ofRealCLM.comp reCLM + ((ContinuousLinearMap.mul ℝ ℂ).flip ((ε : ℂ) * I)).comp
          (ofRealCLM.comp imCLM))
      have hRz : ∀ z, R z = q s * refl z := fun z => by
        simp [R, refl]
        ring
      have hd : HasFDerivAt (W₂ s) ((0 : ℂ →L[ℝ] ℝ).prod R) (rimPoint u) := by
        have hR : W₂ s = fun z => ((1 - σ s) * t₀, R z) := funext fun z => by simp [W₂, hRz]
        rw [hR]
        exact (hasFDerivAt_const _ _).prodMk R.hasFDerivAt
      rw [hd.fderiv] at e
      exact hrim u (hq0 s _ ((hRz _).symm.trans e)))
  refine ⟨ψ₁.trans ψ₂, fun k t => ?_, ?_⟩
  · show ψ₂.toFun 1 (ψ₁.toFun 1 _) = _
    rw [hM₁, hM₂]
  have hz0 : ∀ z, W₁ 0 z = (t₀, 0) + r • A z := fun z => by
    refine Prod.ext (by simp [W₁, σ]) ?_
    have := hBz z
    simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at this
    simp [W₁, T, σ, this]
    ring
  have hz1 : ∀ z, W₁ 1 z = W₂ 0 z := fun z => by
    refine Prod.ext (by simp [W₁, W₂, σ]) ?_
    simp [W₁, W₂, T, σ, q, refl, Complex.exp_log ha]
    ring
  have hz2 : ∀ z, uncurry G (W₂ 1 z) = G 0 ((ρ / 2) • refl z) := fun z => by
    simp [W₂, σ, q, ← Complex.ofReal_exp, Real.exp_log (half_pos hρ), Complex.real_smul]
  show (ψ₂.toFun 1 ∘ ψ₁.toFun 1) '' _ = _
  simp only [← hz0]
  rw [image_comp, hψ₁]
  simp only [hz1]
  rw [hψ₂]
  simp only [hz2]
  have hr' : refl '' sphere (0 : ℂ) 1 = sphere 0 1 :=
    Subset.antisymm (image_subset_iff.2 fun z hz => by simpa [(hrefl z).1] using hz)
      fun z hz => ⟨refl z, by simpa [(hrefl z).1] using hz, (hrefl z).2⟩
  conv_rhs => rw [← hr', ← image_comp]
  rfl

/-- Every meridian disc has its edge carried to the standard loop by an ambient isotopy that
keeps the link. -/
theorem IsMeridianDisc.exists_ambientIsotopy (hρ : 0 < ρ) {η : ℂ → E}
    (h : M.IsMeridianDisc i η) :
    ∃ ψ : AmbientIsotopy, (∀ k t, ψ.toFun 1 (M.curve k t) = M.curve k t) ∧
      ψ.toFun 1 '' (η '' sphere 0 1) = (fun z => G 0 ((ρ / 2) • z)) '' sphere 0 1 := by
  obtain ⟨t₀, r, A, ψ₁, hr, hB, hrB, hM₁, hψ₁⟩ := h.exists_linear hG hax hemb hav hρ
  obtain ⟨ψ₂, hM₂, hψ₂⟩ := exists_linear_to_standard hG hax hemb hav hρ t₀ hr A hB hrB
  refine ⟨ψ₁.trans ψ₂, fun k t => ?_, ?_⟩
  · show ψ₂.toFun 1 (ψ₁.toFun 1 _) = _
    rw [hM₁, hM₂]
  · show (ψ₂.toFun 1 ∘ ψ₁.toFun 1) '' _ = _
    rw [image_comp, hψ₁, hψ₂]

end Normalise

end Link

end Canon
