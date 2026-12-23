import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.RadialShift
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.RingIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Any meridian beside a link is a small meridian of a fixed tube

In the complement of a knot the meridian of one tube beside a link that misses the tube moves to
the meridian of any other tube at any small enough distance from the knot: it shrinks to where the
first tube is nearly linear in the coordinates of the second, straightens, and turns its framing
through the direction of the knot.

## Main results

* `Canon.Knot.IsSmoothTube.exists_coordinates`
* `Canon.Knot.IsMeridianExtension.exists_isIsotopic_small`
-/

noncomputable section

open Set Function
open Canon.SolidTorus (cover contMDiff_cover bijective_differential_cover shellRadius
  shellRadius_pos contDiffAt_shellRadius tubeProfile isRadialProfile_tubeProfile)
open scoped Manifold ContDiff Topology

namespace Canon.Knot

variable {K : Knot} {f g : Circle × ℂ → SphereThree}

/-- The differential of a smooth tube is bijective. -/
lemma IsSmoothTube.bijective_mfderiv (hg : K.IsSmoothTube g) (p : Circle × ℂ) :
    Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) g p) :=
  ⟨hg.2.2.1 p, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) g p).toLinearMap)
    (SolidTorus.finrank_torus.trans finrank_euclideanSpace_fin.symm)).1 (hg.2.2.1 p)⟩

/-- A thin enough part of a tube misses a closed set off the knot. -/
lemma IsSmoothTube.exists_thin_notMem (hg : K.IsSmoothTube g) {C : Set SphereThree}
    (hC : IsClosed C) (hK : ∀ x ∈ C, x ∈ K.sphereComplement) :
    ∃ η > 0, ∀ p : Circle × ℂ, ‖p.2‖ ≤ η → g p ∉ C := by
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) (hC.isOpen_compl.preimage hg.1.continuous) fun p hp hx =>
        by
      refine hK _ hx ?_
      rw [show p = (p.1, 0) from Prod.ext rfl hp.2]
      exact hg.2.2.2 ▸ ⟨p.1, rfl⟩
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  exact ⟨e / 2, half_pos he, fun p hp => huv ⟨hu (mem_univ p.1),
    hball (mem_ball_zero_iff.2 (hp.trans_lt (half_lt_self he)))⟩⟩

/-- Near the knot a slice of one tube has coordinates along another, the last two of which have
bijective derivative on the knot. -/
theorem IsSmoothTube.exists_coordinates (hf : K.IsSmoothTube f) (hg : K.IsSmoothTube g) :
    ∃ (a₀ r : ℝ) (Q : ℂ → ℝ × ℂ), 0 < r ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) r, ContDiffAt ℝ ∞ Q ζ ∧ g (cover (Q ζ)) = f (1, ζ)) ∧
      Q 0 = (a₀, 0) ∧ Injective fun v => (fderiv ℝ Q 0 v).2 := by
  obtain ⟨z₀, hz₀⟩ : f (1, 0) ∈ range fun z => g (z, 0) := by
    rw [hg.2.2.2, ← hf.2.2.2]; exact mem_range_self _
  set a₀ := Complex.arg (z₀ : ℂ)
  have hg0 : g (cover (a₀, 0)) = f (1, 0) := by
    rw [← hz₀]
    exact congrArg g (Prod.ext (Circle.exp_arg z₀) rfl)
  set U : Set (ℝ × ℂ) := Ioo (a₀ - Real.pi) (a₀ + Real.pi) ×ˢ univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have h0U : (a₀, (0 : ℂ)) ∈ U :=
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, trivial⟩
  have hΦ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (g ∘ cover) := hg.2.1.comp contMDiff_cover
  have hΦd : ∀ x, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (g ∘ cover) x) := fun x => by
    rw [mfderiv_comp x (hg.2.1.mdifferentiableAt (by simp))
      (contMDiff_cover.mdifferentiableAt (by simp))]
    exact (hg.bijective_mfderiv _).comp (bijective_differential_cover x)
  have hΦi : InjOn (g ∘ cover) U := fun x hx y hy e => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hg.1.injective e)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    refine Prod.ext ?_ h2
    have hlt : |x.1 - y.1| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hx.1.1, hx.1.2, hy.1.1, hy.1.2]
    rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos,
      mul_lt_iff_lt_one_left Real.two_pi_pos] at hlt
    have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    rw [hm, this]
    simp
  have key := fun x (hx : x ∈ U) =>
    map_nhds_and_contMDiffAt_invFunOn hU hΦ.contMDiffOn hΦi hx (hΦd x)
  have hj : ContMDiff 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ fun ζ : ℂ => ((1 : Circle), ζ) :=
    contMDiff_const.prodMk contMDiff_id
  set q : ℂ → SphereThree := fun ζ => f (1, ζ) with hqdef
  have hq : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ q := hf.2.1.comp hj
  have hnhds : g ∘ cover '' U ∈ 𝓝 (q 0) := by
    rw [show q 0 = (g ∘ cover) (a₀, 0) from hg0.symm, ← (key _ h0U).1]
    exact Filter.image_mem_map (hU.mem_nhds h0U)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hq.continuous.continuousAt.preimage_mem_nhds
      hnhds)
  set Q : ℂ → ℝ × ℂ := invFunOn (g ∘ cover) U ∘ q
  have hQ : ∀ ζ ∈ Metric.ball (0 : ℂ) r, ContDiffAt ℝ ∞ Q ζ ∧ g (cover (Q ζ)) = f (1, ζ) :=
    fun ζ hζ => by
      obtain ⟨x, hx, e⟩ := hball hζ
      refine ⟨contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp ζ ?_ (hq ζ)),
        invFunOn_eq ⟨x, hx, e⟩⟩
      exact e ▸ (key x hx).2
  have hQ0 : Q 0 = (a₀, 0) := by
    show invFunOn (g ∘ cover) U (f (1, 0)) = _
    rw [← hg0]
    exact hΦi.leftInvOn_invFunOn h0U
  refine ⟨a₀, r, Q, hr, hQ, hQ0, ?_⟩
  have hQd : DifferentiableAt ℝ Q 0 :=
    (hQ 0 (Metric.mem_ball_self hr)).1.differentiableAt (by simp)
  -- the core of the second tube near the slice, in the coordinates of the first
  set w : ℝ → Circle := fun t => (invFun f (g (cover (t, 0)))).1
  set γ : ℝ → Circle × ℂ := fun t => (w t, 0)
  have hcore : ∀ t, f (γ t) = g (cover (t, 0)) := fun t => by
    obtain ⟨z, hz⟩ : g (cover (t, 0)) ∈ range fun z => f (z, 0) := by
      rw [hf.2.2.2, ← hg.2.2.2]; exact mem_range_self _
    have : invFun f (g (cover (t, 0))) = (z, 0) := by
      rw [← hz]; exact leftInverse_invFun hf.1.injective _
    simp only [γ, w, this]
    exact hz
  have hinv : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (invFun f) (g (cover (a₀, 0))) := by
    have h := (map_nhds_and_contMDiffAt_invFunOn isOpen_univ hf.2.1.contMDiffOn
      hf.1.injective.injOn (mem_univ ((1 : Circle), (0 : ℂ))) (hf.bijective_mfderiv _)).2
    rw [hg0]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hf.1.isOpen_range.mem_nhds (mem_range_self _)] with y hy
    obtain ⟨p, rfl⟩ := hy
    rw [leftInverse_invFun hf.1.injective p,
      hf.1.injective.injOn.leftInvOn_invFunOn (mem_univ p)]
  have hline : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℂ) ∞ fun t : ℝ => (t, (0 : ℂ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hw : ContMDiffAt 𝓘(ℝ) (𝓡 1) ∞ w a₀ :=
    contMDiffAt_fst.comp a₀ (hinv.comp a₀ (((hΦ _).comp a₀ (hline a₀))))
  have hγ : HasMFDerivAt 𝓘(ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) γ a₀
      ((mfderiv 𝓘(ℝ) (𝓡 1) w a₀).prod 0) :=
    (hw.mdifferentiableAt (by simp)).hasMFDerivAt.prodMk (hasMFDerivAt_const (0 : ℂ) a₀)
  have hγ0 : γ a₀ = ((1 : Circle), (0 : ℂ)) := hf.1.injective (by rw [hcore, hg0])
  have hslice : HasMFDerivAt 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun ζ : ℂ => ((1 : Circle), ζ)) 0
      ((0 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod (ContinuousLinearMap.id ℝ ℂ)) :=
    (hasMFDerivAt_const (1 : Circle) (0 : ℂ)).prodMk (hasMFDerivAt_id (0 : ℂ))
  have hline' : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℂ) (fun t : ℝ => (t, (0 : ℂ))) a₀
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) :=
    ((hasFDerivAt_id a₀).prodMk (hasFDerivAt_const (0 : ℂ) a₀)).hasMFDerivAt
  -- both ways of differentiating
  have e1 : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (g ∘ cover) (a₀, 0) (fderiv ℝ Q 0 v) =
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (1, 0) (0, v) := fun v => by
    have he : (g ∘ cover) ∘ Q =ᶠ[𝓝 0] q :=
      Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 hr) fun ζ hζ => (hQ ζ hζ).2
    have hc := mfderiv_comp 0 (hΦ.mdifferentiableAt (by simp)) hQd.mdifferentiableAt
      (g := g ∘ cover) (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ × ℂ)) (I'' := 𝓡 3)
    rw [he.mfderiv_eq, mfderiv_eq_fderiv] at hc
    have hq' := ((hf.2.1.mdifferentiableAt (by simp) (x := ((1 : Circle),
        (0 : ℂ)))).hasMFDerivAt.comp
      0 hslice).mfderiv
    rw [show q = f ∘ fun ζ : ℂ => ((1 : Circle), ζ) from rfl, hq'] at hc
    have := DFunLike.congr_fun hc v
    rw [← hQ0]
    exact this.symm
  have e2 : ∀ c : ℝ, ∃ u : EuclideanSpace ℝ (Fin 1),
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (g ∘ cover) (a₀, 0) (c, 0) =
        mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (1, 0) (u, 0) := fun c => by
    have h1 := ((hΦ.mdifferentiableAt (by simp) (x := (a₀, (0 : ℂ)))).hasMFDerivAt.comp
      a₀ hline').mfderiv
    have h2 := ((hf.2.1.mdifferentiableAt (by simp) (x := γ a₀)).hasMFDerivAt.comp a₀ hγ).mfderiv
    rw [show f ∘ γ = (g ∘ cover) ∘ fun t : ℝ => (t, (0 : ℂ)) from funext hcore, h1] at h2
    refine ⟨mfderiv 𝓘(ℝ) (𝓡 1) w a₀ c, ?_⟩
    have := DFunLike.congr_fun h2 c
    rw [← hγ0]
    exact this
  have hlin : ∀ v, (fderiv ℝ Q 0 v).2 = 0 → v = 0 := fun v hv => by
    obtain ⟨u, hu⟩ := e2 (fderiv ℝ Q 0 v).1
    have h := e1 v
    rw [show fderiv ℝ Q 0 v = ((fderiv ℝ Q 0 v).1, (0 : ℂ)) from Prod.ext rfl hv, hu] at h
    exact (congrArg Prod.snd (hf.2.2.1 (1, 0) h)).symm
  intro x y e
  refine sub_eq_zero.1 (hlin _ ?_)
  rw [map_sub, Prod.snd_sub, sub_eq_zero]
  exact e

/-- A profile that blends a positive slope into a decreasing one. -/
def turnProfile (c : ℝ) (φ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 - Real.smoothTransition q.1) * (c * q.2) + Real.smoothTransition q.1 * φ q.2

/-- The coordinates of a ring that turns its framing through the direction of the knot. -/
def turningRing (a₀ c : ℝ) (φ : ℝ → ℝ) (s : ℝ) (ζ : ℂ) : ℝ × ℂ :=
  ((1 - Real.smoothTransition s) * a₀ +
      Real.smoothTransition s * (1 - Real.smoothTransition s) * (‖ζ‖ - 1),
    (turnProfile c φ (s, ‖ζ‖) / ‖ζ‖) • ζ)

/-- The height of the shell at a point of the annulus, as a distance from the core. -/
def meridianProfile (ε : ℝ) (r : ℝ) : ℝ := ε * tubeProfile (shellRadius (r - 1 / 2))

lemma mem_Ioo_sub_half {r : ℝ} (h : 1 / 2 < r) (h' : r < 3 / 2) :
    r - 1 / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩

/-- The profile of the small meridian is smooth, positive, decreasing and below its radius. -/
lemma meridianProfile_spec {ε r : ℝ} (hε : 0 < ε) (h : 1 / 2 < r) (h' : r < 3 / 2) :
    ContDiffAt ℝ ∞ (meridianProfile ε) r ∧ 0 < meridianProfile ε r ∧ meridianProfile ε r ≤ ε ∧
      deriv (meridianProfile ε) r < 0 := by
  have hm := mem_Ioo_sub_half h h'
  have hs := shellRadius_pos hm
  have hT := isRadialProfile_tubeProfile
  have hsm : ContDiffAt ℝ ∞ (fun r => shellRadius (r - 1 / 2)) r :=
    (contDiffAt_shellRadius hm).comp (f := fun r => r - 1 / 2) r
      (contDiffAt_id.sub contDiffAt_const)
  refine ⟨contDiffAt_const.mul ((hT.contDiffAt _ hs).comp (f := fun r => shellRadius (r - 1 / 2)) r
    hsm), mul_pos hε (hT.pos hs),
    mul_le_of_le_one_right hε.le (SolidTorus.tubeProfile_lt_one _).le, ?_⟩
  set h₀ := r - 1 / 2
  have hd0 : HasDerivAt (fun h : ℝ => (1 - h) / h) (-1 / h₀ ^ 2) h₀ :=
    (((hasDerivAt_id h₀).const_sub 1).fun_div (hasDerivAt_id h₀) hm.1.ne').congr_deriv
      (by simp only [id]; ring)
  have hd1 : HasDerivAt shellRadius (-1 / h₀ ^ 2 / (2 * √((1 - h₀) / h₀))) h₀ :=
    hd0.sqrt (div_pos (sub_pos.2 hm.2) hm.1).ne'
  have hd2 := ((((hT.contDiffAt _ hs).differentiableAt (by simp)).hasDerivAt.comp r
    (hd1.comp r ((hasDerivAt_id r).sub_const (1 / 2)))).const_mul ε)
  rw [show deriv (meridianProfile ε) r = _ from hd2.deriv, mul_one]
  refine mul_neg_of_pos_of_neg hε (mul_neg_of_pos_of_neg (hT.deriv_pos _ hs)
    (div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (pow_pos hm.1 2)) ?_))
  exact mul_pos two_pos (Real.sqrt_pos.2 (div_pos (sub_pos.2 hm.2) hm.1))

/-- The turning rings keep off the knot within a thin tube. -/
lemma isRingFamily_turningRing (hg : K.IsSmoothTube g) {L : FramedLink (𝓡 3) K.sphereComplement}
    {η c ε : ℝ} (hL : ∀ p : Circle × ℂ, ‖p.2‖ ≤ η → g p ∉ Subtype.val '' L.image) (a₀ : ℝ)
    (hc : 0 < c) (hcη : c * (3 / 2) ≤ η) (hε : 0 < ε) (hεη : ε ≤ η) :
    IsRingFamily L fun s => coordinateRing g (turningRing a₀ c (meridianProfile ε) s) := by
  set φ := meridianProfile ε
  have hP : ∀ s r, 1 / 2 < r → r < 3 / 2 →
      ContDiffAt ℝ ∞ (turnProfile c φ) (s, r) ∧ 0 < turnProfile c φ (s, r) ∧
        turnProfile c φ (s, r) ≤ η := fun s r h h' => by
    obtain ⟨h1, h2, h3, -⟩ := meridianProfile_spec hε h h'
    have hw0 := Real.smoothTransition.nonneg s
    have hw1 := Real.smoothTransition.le_one s
    have hwd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.smoothTransition q.1) (s, r) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt
    refine ⟨((contDiffAt_const.sub hwd).mul (contDiffAt_const.mul contDiffAt_snd)).add
      (hwd.mul (h1.comp (f := Prod.snd) (s, r) contDiffAt_snd)), ?_, ?_⟩
    · have hpos : 0 < min (c * r) (φ r) := lt_min (mul_pos hc (by linarith)) h2
      refine hpos.trans_le ?_
      simp only [turnProfile]
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left (c * r) (φ r)) (sub_nonneg.2 hw1),
        mul_le_mul_of_nonneg_left (min_le_right (c * r) (φ r)) hw0]
    · simp only [turnProfile]
      nlinarith [mul_le_mul_of_nonneg_left (show c * r ≤ η by nlinarith) (sub_nonneg.2 hw1),
        mul_le_mul_of_nonneg_left (h3.trans hεη) hw0]
  have hsecond : ∀ s, ∀ ζ ∈ ringDomain,
      ‖(turningRing a₀ c φ s ζ).2‖ = turnProfile c φ (s, ‖ζ‖) := fun s ζ hζ => by
    rw [turningRing, norm_smul, Real.norm_of_nonneg
      (div_pos (hP s _ hζ.1 hζ.2).2.1 (norm_pos_iff.2 (ne_zero_of_mem_ringDomain hζ))).le,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 (ne_zero_of_mem_ringDomain hζ))]
  refine IsRingFamily.of_coordinates hg hL (fun s ζ hζ => ?_) (fun s => ?_) (fun s ζ hζ => ?_)
    fun s ζ hζ => ⟨norm_pos_iff.1 ((hsecond s ζ hζ).symm ▸ (hP s _ hζ.1 hζ.2).2.1),
      (hsecond s ζ hζ).trans_le (hP s _ hζ.1 hζ.2).2.2⟩
  · have hn : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ‖q.2‖) (s, ζ) :=
      (contDiffAt_norm ℝ (ne_zero_of_mem_ringDomain hζ)).comp (f := Prod.snd) (s, ζ) contDiffAt_snd
    have hwd : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => Real.smoothTransition q.1) (s, ζ) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt
    exact (((contDiffAt_const.sub hwd).mul contDiffAt_const).add
      ((hwd.mul (contDiffAt_const.sub hwd)).mul (hn.sub contDiffAt_const))).prodMk
        ((((hP s _ hζ.1 hζ.2).1.comp (f := fun q : ℝ × ℂ => (q.1, ‖q.2‖)) (s, ζ)
          (contDiffAt_fst.prodMk hn)).div hn
            (norm_ne_zero_iff.2 (ne_zero_of_mem_ringDomain hζ))).smul contDiffAt_snd)
  · intro x hx y hy e
    have e' := Prod.ext_iff.1 e
    have hn : turnProfile c φ (s, ‖x‖) = turnProfile c φ (s, ‖y‖) := by
      rw [← hsecond s x hx, ← hsecond s y hy]; exact congrArg (fun z : ℂ => ‖z‖) e'.2
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e'.1
    simp only [turningRing] at hm
    have hw0 := Real.smoothTransition.nonneg s
    have hw1 := Real.smoothTransition.le_one s
    set w := Real.smoothTransition s with hw
    have hm0 : m = 0 := by
      by_contra hne
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have : |(m : ℝ) * (2 * Real.pi)| ≤ 1 := by
        rw [show (m : ℝ) * (2 * Real.pi) = w * (1 - w) * (‖x‖ - ‖y‖) by linarith, abs_mul,
          abs_of_nonneg (mul_nonneg hw0 (sub_nonneg.2 hw1))]
        refine mul_le_one₀ (by nlinarith) (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
          linarith [hx.1, hx.2, hy.1, hy.2]
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at this
      nlinarith [Real.pi_gt_three]
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    have hr : ‖x‖ = ‖y‖ := by
      rcases eq_or_ne (w * (1 - w)) 0 with h | h
      · rcases mul_eq_zero.1 h with h | h
        · simp only [turnProfile, ← hw, h] at hn
          exact mul_left_cancel₀ hc.ne' (by linarith)
        · have h1 : w = 1 := by linarith
          simp only [turnProfile, ← hw, h1, sub_self, zero_mul, zero_add, one_mul] at hn
          have hanti : StrictAntiOn φ (Ioo (1 / 2) (3 / 2)) := by
            refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
              (fun r hr => (meridianProfile_spec hε hr.1 hr.2).1.continuousAt.continuousWithinAt)
              fun r hr => ?_
            rw [interior_Ioo] at hr
            exact (meridianProfile_spec hε hr.1 hr.2).2.2.2
          exact hanti.injOn hx hy hn
      · exact mul_left_cancel₀ h (by linarith)
    have h2 : (turnProfile c φ (s, ‖x‖) / ‖x‖) • x = (turnProfile c φ (s, ‖y‖) / ‖y‖) • y := e'.2
    rw [hr] at h2
    exact smul_right_injective ℂ (div_pos (hP s _ hy.1 hy.2).2.1
      (norm_pos_iff.2 (ne_zero_of_mem_ringDomain hy))).ne' h2
  · set r := ‖ζ‖ with hr
    have hrpos : 0 < r := norm_pos_iff.2 (ne_zero_of_mem_ringDomain hζ)
    set w := Real.smoothTransition s with hw
    obtain ⟨-, hppos, -⟩ := hP s r hζ.1 hζ.2
    set p := turnProfile c φ (s, r) with hp
    set d := (1 - w) * c + w * deriv φ r with hd'
    have hφ := meridianProfile_spec hε hζ.1 hζ.2
    have hn : HasFDerivAt (fun z : ℂ => ‖z‖) (r⁻¹ • innerSL ℝ ζ) ζ :=
      SolidTorus.hasFDerivAt_norm_plane (ne_zero_of_mem_ringDomain hζ)
    have hdp : HasDerivAt (fun t => turnProfile c φ (s, t)) d r := by
      refine ((((hasDerivAt_id r).const_mul c).const_mul (1 - w)).add
        ((hφ.1.differentiableAt (by simp)).hasDerivAt.const_mul w)).congr_deriv ?_
      rw [mul_one]
    have hdiv : HasDerivAt (fun t => turnProfile c φ (s, t) / t) ((d * r - p) / r ^ 2) r :=
      (hdp.fun_div (hasDerivAt_id r) hrpos.ne').congr_deriv (by simp [hp])
    have hD : HasFDerivAt (turningRing a₀ c φ s)
        (((w * (1 - w)) • (r⁻¹ • innerSL ℝ ζ)).prod ((p / r) • ContinuousLinearMap.id ℝ ℂ +
          (((d * r - p) / r ^ 2) • (r⁻¹ • innerSL ℝ ζ)).smulRight ζ)) ζ :=
      (((hn.sub_const 1).const_mul (w * (1 - w))).const_add ((1 - w) * a₀)).prodMk
        ((HasDerivAt.comp_hasFDerivAt (h₂ := fun t => turnProfile c φ (s, t) / t) ζ hdiv
          hn).fun_smul (hasFDerivAt_id ζ))
    rw [hD.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    simp only [ContinuousLinearMap.prod_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      Prod.fst_zero, Prod.snd_zero] at h1 h2
    set i : ℝ := inner ℝ ζ v with hi
    have hi0 : i = 0 := by
      by_contra hne
      have hw01 : w * (1 - w) = 0 :=
        (mul_eq_zero.1 h1).resolve_right (mul_ne_zero (inv_ne_zero hrpos.ne') hne)
      have hd0 : d ≠ 0 := by
        rcases mul_eq_zero.1 hw01 with h | h
        · rw [hd', h]; simp [hc.ne']
        · rw [hd', show w = 1 by linarith]; simpa using hφ.2.2.2.ne
      have h3 := congrArg (inner ℝ ζ) h2
      simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq, ← hr, ← hi] at h3
      refine hd0 ?_
      field_simp at h3
      exact (mul_eq_zero.1 (show i * r * d = 0 by linear_combination h3)).resolve_left
        (mul_ne_zero hne hrpos.ne')
    rw [hi0, mul_zero, mul_zero, zero_smul, add_zero] at h2
    exact (smul_eq_zero.1 h2).resolve_left (div_ne_zero hppos.ne' hrpos.ne')

/-- A linear map in its complex coordinates. -/
lemma apply_eq_mul_add_conj (P : ℂ →L[ℝ] ℂ) (v : ℂ) :
    P v = (P 1 - Complex.I * P Complex.I) / 2 * v +
      (P 1 + Complex.I * P Complex.I) / 2 * (starRingEnd ℂ) v := by
  conv_lhs => rw [← Complex.re_add_im v, map_add,
    show ((v.re : ℝ) : ℂ) = v.re • (1 : ℂ) by simp,
    show (v.im : ℂ) * Complex.I = v.im • Complex.I by simp, map_smul, map_smul,
    Complex.real_smul, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im v]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  linear_combination (v.im : ℂ) * P Complex.I * Complex.I_mul_I

/-- The two complex coordinates of an injective linear map have different norms. -/
lemma norm_ne_norm_of_injective {P : ℂ →L[ℝ] ℂ} (hP : Injective P) :
    ‖(P 1 - Complex.I * P Complex.I) / 2‖ ≠ ‖(P 1 + Complex.I * P Complex.I) / 2‖ := fun h => by
  have hdet : LinearMap.det P.toLinearMap ≠ 0 := fun h0 => by
    have := LinearMap.bot_lt_ker_of_det_eq_zero h0
    rw [LinearMap.ker_eq_bot.2 hP] at this
    exact lt_irrefl _ this
  refine hdet ?_
  have h2 := congrArg (· ^ 2) h
  simp only [Complex.sq_norm, Complex.normSq_apply] at h2
  simp at h2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  nlinarith

/-- A map `ζ ↦ α ζ + β ζ̄` with coordinates of different norms kills only zero. -/
lemma eq_zero_of_mul_add_conj {α β v : ℂ} (h : ‖α‖ ≠ ‖β‖)
    (hv : α * v + β * (starRingEnd ℂ) v = 0) : v = 0 := by
  have := congrArg norm (eq_neg_of_add_eq_zero_left hv)
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_conj] at this
  by_contra hne
  exact h (mul_right_cancel₀ (norm_ne_zero_iff.2 hne) this)

/-- The coordinates of a straight ring. -/
def straightRing (a₀ : ℝ) (α β : ℂ) (ζ : ℂ) : ℝ × ℂ := (a₀, α * ζ + β * (starRingEnd ℂ) ζ)

lemma contDiff_straightRing (a₀ : ℝ) :
    ContDiff ℝ ∞ fun q : (ℂ × ℂ) × ℂ => straightRing a₀ q.1.1 q.1.2 q.2 :=
  contDiff_const.prodMk (((contDiff_fst.comp contDiff_fst).mul contDiff_snd).add
    ((contDiff_snd.comp contDiff_fst).mul (Complex.conjCLE.contDiff.comp contDiff_snd)))

/-- The ring of a straight map that is a rotation or a reflection times a scale is the circle of
that scale. -/
lemma ringSupport_coordinateRing_straight (hg : K.IsSmoothTube g) (a₀ : ℝ) {α β : ℂ}
    (h : α = 0 ∨ β = 0) (hne : ‖α‖ ≠ ‖β‖) :
    ringSupport (coordinateRing g (straightRing a₀ α β)) =
      ringSupport (coordinateRing g (straightRing a₀ ((‖α‖ + ‖β‖ : ℝ) : ℂ) 0)) := by
  set G : ℂ → SphereThree := fun z => g (cover (a₀, z))
  have hG : ∀ z, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) G z := fun z =>
    ((hg.2.1.comp contMDiff_cover).comp
      (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp)
  have key : ∀ a b : ℂ, (a = 0 ∨ b = 0) → ‖a‖ ≠ ‖b‖ →
      ringSupport (coordinateRing g (straightRing a₀ a b)) =
        (fun w : ℂ => tangentMap 𝓘(ℝ, ℂ) (𝓡 3) G ⟨w, w⟩) ''
          Metric.sphere 0 (‖a‖ + ‖b‖) := by
    intro a b hab hnab
    let M : ℂ →L[ℝ] ℂ := a • ContinuousLinearMap.id ℝ ℂ + b • (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    have hM : ∀ v, M v = a * v + b * (starRingEnd ℂ) v := fun v => by simp [M]
    have hcomp : coordinateRing g (straightRing a₀ a b) = G ∘ M := funext fun v => by
      simp [G, coordinateRing, straightRing, hM]
    have hnorm : ∀ v, ‖M v‖ = (‖a‖ + ‖b‖) * ‖v‖ := fun v => by
      rcases hab with rfl | rfl <;> simp [hM]
    have hz : ‖a‖ + ‖b‖ ≠ 0 := fun h0 => hnab (by linarith [norm_nonneg a, norm_nonneg b])
    have himg : M '' Metric.sphere 0 1 = Metric.sphere 0 (‖a‖ + ‖b‖) := by
      refine subset_antisymm (image_subset_iff.2 fun v hv => ?_) fun z hzs => ?_
      · rw [mem_sphere_zero_iff_norm] at hv
        rw [mem_preimage, mem_sphere_zero_iff_norm, hnorm, hv, mul_one]
      · obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective (f := M.toLinearMap)).1
          ((injective_iff_map_eq_zero M.toLinearMap).2 fun v hv =>
            eq_zero_of_mul_add_conj hnab (hM v ▸ hv)) z
        rw [mem_sphere_zero_iff_norm] at hzs
        refine ⟨v, ?_, rfl⟩
        rw [mem_sphere_zero_iff_norm]
        exact mul_left_cancel₀ hz (by rw [mul_one, ← hnorm]; exact hzs)
    rw [ringSupport, hcomp, ← himg, image_image]
    refine image_congr fun w _ => ?_
    rw [tangentMap_comp_at _ (hG _) M.differentiableAt.mdifferentiableAt]
    refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
    show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M w w = M w
    rw [mfderiv_eq_fderiv, M.fderiv]
    rfl
  rw [key α β h hne, key _ 0 (.inr rfl) ?_]
  · rw [norm_zero, add_zero, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg α) (norm_nonneg β))]
  · simp only [norm_zero, Complex.norm_real, Real.norm_eq_abs, ne_eq, abs_eq_zero]
    exact fun h0 => hne (by linarith [norm_nonneg α, norm_nonneg β])

/-- The rings in a straight position keep off the knot within a thin tube. -/
lemma isRingFamily_straightRing (hg : K.IsSmoothTube g) {L : FramedLink (𝓡 3) K.sphereComplement}
    {η : ℝ} (hL : ∀ p : Circle × ℂ, ‖p.2‖ ≤ η → g p ∉ Subtype.val '' L.image) (a₀ : ℝ)
    {α β : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (hne : ∀ s, ‖α s‖ ≠ ‖β s‖)
    (hη : ∀ s, (‖α s‖ + ‖β s‖) * (3 / 2) ≤ η) :
    IsRingFamily L fun s => coordinateRing g (straightRing a₀ (α s) (β s)) := by
  refine IsRingFamily.of_coordinates hg hL
    (fun s ζ _ => ((contDiff_straightRing a₀).comp (((hα.comp contDiff_fst).prodMk
      (hβ.comp contDiff_fst)).prodMk contDiff_snd)).contDiffAt)
    (fun s x _ y _ e => ?_) (fun s ζ _ => ?_) fun s ζ hζ => ⟨fun h =>
      ne_zero_of_mem_ringDomain hζ (eq_zero_of_mul_add_conj (hne s) h), ?_⟩
  · have h2 := (Prod.ext_iff.1 e).2
    refine sub_eq_zero.1 (eq_zero_of_mul_add_conj (hne s) ?_)
    simp only [cover, straightRing] at h2
    rw [map_sub]
    linear_combination h2
  · have hd : HasFDerivAt (straightRing a₀ (α s) (β s)) ((0 : ℂ →L[ℝ] ℝ).prod
        (α s • ContinuousLinearMap.id ℝ ℂ + β s • (Complex.conjCLE : ℂ →L[ℝ] ℂ))) ζ :=
      (hasFDerivAt_const a₀ ζ).prodMk (((hasFDerivAt_id ζ).const_mul (α s)).add
        (Complex.conjCLE.hasFDerivAt.const_mul (β s)))
    rw [hd.fderiv]
    exact (injective_iff_map_eq_zero _).2 fun v hv => eq_zero_of_mul_add_conj (hne s)
      (by simpa using congrArg Prod.snd hv)
  · calc ‖α s * ζ + β s * (starRingEnd ℂ) ζ‖
        ≤ ‖α s‖ * ‖ζ‖ + ‖β s‖ * ‖ζ‖ := (norm_add_le _ _).trans (by simp)
      _ = (‖α s‖ + ‖β s‖) * ‖ζ‖ := by ring
      _ ≤ (‖α s‖ + ‖β s‖) * (3 / 2) := by gcongr; exact hζ.2.le
      _ ≤ η := hη s

/-- The ring of the small meridian of radius `ε` about the point `1` of the core. -/
def smallMeridianRing (g : Circle × ℂ → SphereThree) (ε : ℝ) (ζ : ℂ) : SphereThree :=
  g (1, (meridianProfile ε ‖ζ‖ / ‖ζ‖) • ζ)

/-- In a meridian extension the meridian may be any small meridian of any tube. -/
theorem IsMeridianExtension.exists_isIsotopic_small {L U : FramedLink (𝓡 3) K.sphereComplement}
    (h : K.IsMeridianExtension L U) (hg : K.IsSmoothTube g) :
    ∃ η > 0, (∀ p : Circle × ℂ, ‖p.2‖ ≤ η → g p ∉ Subtype.val '' L.image) ∧
      ∀ ε, 0 < ε → ε ≤ η → ∃ U' : FramedLink (𝓡 3) K.sphereComplement,
        tangentMap (𝓡 3) (𝓡 3) Subtype.val '' U'.support =
          ringSupport (smallMeridianRing g ε) ∪
            tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support ∧
        U.IsIsotopic U' := by
  obtain ⟨f, hf, hdisj, μ, hμ, hμs⟩ := h
  -- a thin tube that the link misses
  obtain ⟨η₀, hη₀, hη₀L⟩ := hg.exists_thin_notMem
    (((FramedLink.isCompact_image L).image continuous_subtype_val).isClosed)
    (by rintro _ ⟨x, -, rfl⟩; exact x.2)
  refine ⟨η₀, hη₀, hη₀L, fun ε hε hεη => ?_⟩
  obtain ⟨a₀, r, Q, hr, hQ, hQ0, hinj⟩ := hf.exists_coordinates hg
  have hQd : DifferentiableAt ℝ Q 0 :=
    (hQ 0 (Metric.mem_ball_self hr)).1.differentiableAt (by simp)
  set P : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (fderiv ℝ Q 0) with hPdef
  have hPi : Injective P := hinj
  set Z : ℂ → ℂ := fun ζ => (Q ζ).2
  have hZ : ∀ ζ ∈ Metric.ball (0 : ℂ) r, ContDiffAt ℝ ∞ Z ζ := fun ζ hζ =>
    contDiffAt_snd.comp ζ (hQ ζ hζ).1
  have hZ0 : fderiv ℝ Z 0 = P := (hQd.hasFDerivAt.snd).fderiv
  let e := (LinearEquiv.ofBijective P.toLinearMap
    ⟨hPi, (LinearMap.injective_iff_surjective (f := P.toLinearMap)).1 hPi⟩).toContinuousLinearEquiv
  -- a radius on which the coordinates are nearly linear
  set k : ℝ := (2 * ‖(e.symm : ℂ →L[ℝ] ℂ)‖ + 2)⁻¹ with hk
  have hk0 : 0 < k := by positivity
  have hlow : ∀ v, 2 * k * ‖v‖ ≤ ‖P v‖ := fun v => by
    have h1 : ‖v‖ ≤ ‖(e.symm : ℂ →L[ℝ] ℂ)‖ * ‖P v‖ := by
      conv_lhs => rw [← e.symm_apply_apply v]
      exact (e.symm : ℂ →L[ℝ] ℂ).le_opNorm _
    rw [hk, ← le_div_iff₀' (by positivity)]
    field_simp
    nlinarith [norm_nonneg (P v)]
  obtain ⟨r₁, hr₁, hr₁r, hclose⟩ : ∃ r₁ > 0, r₁ ≤ r ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) r₁, ‖fderiv ℝ Z ζ - P‖ ≤ k := by
    have hc : ContinuousAt (fderiv ℝ Z) 0 :=
      (hZ 0 (Metric.mem_ball_self hr)).continuousAt_fderiv (by simp)
    obtain ⟨d, hd, hd'⟩ := Metric.continuousAt_iff.1 hc k hk0
    refine ⟨min d r, lt_min hd hr, min_le_right _ _, fun ζ hζ => ?_⟩
    have := hd' (lt_of_lt_of_le (Metric.mem_ball.1 hζ) (min_le_left _ _))
    rw [dist_eq_norm, hZ0] at this
    exact this.le
  obtain ⟨δ, hδ, hδr, hδη⟩ : ∃ δ > 0, δ * (3 / 2) < r₁ ∧ (‖P‖ + k) * (δ * (3 / 2)) ≤ η₀ := by
    refine ⟨min (r₁ / 3) (η₀ / (2 * (‖P‖ + k))), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · linarith [min_le_left (r₁ / 3) (η₀ / (2 * (‖P‖ + k)))]
    · have h1 := min_le_right (r₁ / 3) (η₀ / (2 * (‖P‖ + k)))
      have h2 : 0 < min (r₁ / 3) (η₀ / (2 * (‖P‖ + k))) := lt_min (by positivity) (by positivity)
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [mul_pos h2 (add_pos_of_nonneg_of_pos (norm_nonneg P) hk0)]
  have hball : ∀ ζ ∈ ringDomain, δ • ζ ∈ Metric.ball (0 : ℂ) r₁ := fun ζ hζ => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hδ.le]
    nlinarith [hζ.2]
  have hball' : ∀ ζ ∈ ringDomain, δ • ζ ∈ Metric.ball (0 : ℂ) r := fun ζ hζ =>
    Metric.ball_subset_ball hr₁r (hball ζ hζ)
  -- the start: the meridian of the first tube shrinks
  set ρ : ℝ → ℝ := fun s => (1 - Real.smoothTransition s) * (1 / 2) + Real.smoothTransition s * δ
  have hρ : ∀ s, 0 < ρ s := fun s => by
    have hw0 := Real.smoothTransition.nonneg s
    have hw1 := Real.smoothTransition.le_one s
    refine (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hδ).trans_le ?_
    simp only [ρ]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (1 / 2 : ℝ) δ) (sub_nonneg.2 hw1),
      mul_le_mul_of_nonneg_left (min_le_right (1 / 2 : ℝ) δ) hw0]
  have hρ0 : ρ 0 = 1 / 2 := by simp [ρ, Real.smoothTransition.zero]
  have hρ1 : ρ 1 = δ := by simp [ρ, Real.smoothTransition.one]
  have hf1 : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ fun z : ℂ => f (1, z) :=
    hf.2.1.comp (contMDiff_const.prodMk contMDiff_id)
  have hfam₁ : IsRingFamily L fun s ζ => f (1, ρ s • ζ) := by
    refine ⟨fun s ζ _ => ?_, fun s x _ y _ e => smul_right_injective ℂ (hρ s).ne'
      (congrArg Prod.snd (hf.1.injective e)), fun s ζ _ => ?_, fun s ζ hζ =>
      ⟨hf.mem_sphereComplement (smul_ne_zero (hρ s).ne' (ne_zero_of_mem_ringDomain hζ)),
        fun hm => hdisj.notMem_of_mem_left hm (mem_range_self _)⟩⟩
    · refine (hf1 _).comp (f := fun q : ℝ × ℂ => ρ q.1 • q.2) (s, ζ) ?_
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact ((((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
        contDiff_const).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
          contDiff_const)).smul contDiff_snd).contMDiff.contMDiffAt
    · have hd : HasMFDerivAt 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun z : ℂ => ((1 : Circle), ρ s • z))
          ζ ((0 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod (ρ s • ContinuousLinearMap.id ℝ ℂ)) :=
        (hasMFDerivAt_const (1 : Circle) ζ).prodMk
          ((hasFDerivAt_id ζ).const_smul (ρ s)).hasMFDerivAt
      rw [show (fun z : ℂ => f (1, ρ s • z)) = f ∘ fun z : ℂ => ((1 : Circle), ρ s • z) from rfl,
        mfderiv_comp ζ (hf.2.1.mdifferentiableAt (by simp)) hd.mdifferentiableAt, hd.mfderiv]
      refine (hf.2.2.1 _).comp fun v w hvw => ?_
      exact smul_right_injective ℂ (hρ s).ne' (congrArg Prod.snd hvw)
  have hU : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' U.support =
      ringSupport (fun ζ => f (1, ρ 0 • ζ)) ∪
        tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support := by
    rw [hμ.2, image_union, hμs, union_comm]
    congr 1
    set M : ℂ →L[ℝ] ℂ := ρ 0 • ContinuousLinearMap.id ℝ ℂ
    have hM : M '' Metric.sphere 0 1 = Metric.sphere 0 (1 / 2) := by
      ext z
      simp only [M, mem_image, mem_sphere_zero_iff_norm, hρ0, smul_apply,
        ContinuousLinearMap.id_apply]
      refine ⟨fun ⟨x, hx, e⟩ => ?_, fun hz => ⟨(2 : ℝ) • z, ?_, ?_⟩⟩
      · rw [← e, norm_smul, hx]; norm_num
      · rw [norm_smul, hz]; norm_num
      · rw [smul_smul]; norm_num
    rw [← hM, image_image, ringSupport]
    refine image_congr fun w _ => ?_
    rw [show (fun ζ => f (1, ρ 0 • ζ)) = (fun v => f (1, v)) ∘ M from rfl]
    refine Eq.trans ?_ (tangentMap_comp_at _ (hf1.mdifferentiableAt (by simp))
      M.differentiableAt.mdifferentiableAt).symm
    refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
    show M w = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M w w
    rw [mfderiv_eq_fderiv, M.fderiv]
    rfl
  obtain ⟨U₁, hU₁, hi₁⟩ := exists_ringUnion_isIsotopic hfam₁ hU
  -- the coordinates straighten
  set H : ℝ → ℂ → ℝ × ℂ := fun s x => ((1 - Real.smoothTransition s) * (Q x).1 +
    Real.smoothTransition s * a₀, (1 - Real.smoothTransition s) • Z x +
      Real.smoothTransition s • P x)
  have hH2 : ∀ s, ∀ x ∈ Metric.ball (0 : ℂ) r₁, ∀ y ∈ Metric.ball (0 : ℂ) r₁,
      ‖(H s x).2 - (H s y).2 - P (x - y)‖ ≤ k * ‖x - y‖ := fun s x hx y hy => by
    have hb := Convex.norm_image_sub_le_of_norm_fderiv_le' (f := Z) (φ := P)
      (fun z hz => (hZ z (Metric.ball_subset_ball hr₁r hz)).differentiableAt (by simp)) hclose
      (convex_ball 0 r₁) hy hx
    rw [show (H s x).2 - (H s y).2 - P (x - y) =
      (1 - Real.smoothTransition s) • (Z x - Z y - P (x - y)) by
      simp only [H, map_sub]; module, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one s))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _
      (Real.smoothTransition.nonneg s))).trans hb
  have hH0 : ∀ s, (H s 0).2 = 0 := fun s => by simp [H, Z, hQ0]
  have hbound : ∀ s, ∀ x ∈ Metric.ball (0 : ℂ) r₁, k * ‖x‖ ≤ ‖(H s x).2‖ ∧
      ‖(H s x).2‖ ≤ (‖P‖ + k) * ‖x‖ := fun s x hx => by
    have h := hH2 s x hx 0 (Metric.mem_ball_self hr₁)
    rw [hH0, sub_zero, sub_zero] at h
    exact ⟨by linarith [hlow x, norm_le_norm_add_norm_sub' (P x) (H s x).2,
        norm_sub_rev (P x) (H s x).2],
      by linarith [norm_le_norm_add_norm_sub' (H s x).2 (P x), P.le_opNorm x]⟩
  have hfam₂ : IsRingFamily L fun s => coordinateRing g fun ζ => H s (δ • ζ) := by
    refine IsRingFamily.of_coordinates hg hη₀L (fun s ζ hζ => ?_) (fun s x hx y hy e => ?_)
      (fun s ζ hζ => ?_) fun s ζ hζ => ?_
    · have hx : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => δ • q.2) (s, ζ) :=
        contDiffAt_snd.const_smul δ
      have hwd : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => Real.smoothTransition q.1) (s, ζ) :=
        (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt
      have hQx := (hQ _ (hball' ζ hζ)).1.comp (f := fun q : ℝ × ℂ => δ • q.2) (s, ζ) hx
      exact (((contDiffAt_const.sub hwd).mul (contDiffAt_fst.comp _ hQx)).add
        (hwd.mul contDiffAt_const)).prodMk (((contDiffAt_const.sub hwd).smul
          (contDiffAt_snd.comp _ hQx)).add (hwd.smul (P.contDiff.contDiffAt.comp _ hx)))
    · have h2 : (H s (δ • x)).2 = (H s (δ • y)).2 := (Prod.ext_iff.1 e).2
      have h := hH2 s _ (hball x hx) _ (hball y hy)
      rw [h2, sub_self, zero_sub, norm_neg] at h
      have h0 := hlow (δ • x - δ • y)
      have hz : ‖δ • x - δ • y‖ = 0 := by nlinarith [norm_nonneg (δ • x - δ • y)]
      exact smul_right_injective ℂ hδ.ne' (sub_eq_zero.1 (norm_eq_zero.1 hz))
    · set x := δ • ζ
      have hx := hball ζ hζ
      have hQx := ((hQ x (hball' ζ hζ)).1.differentiableAt (by simp)).hasFDerivAt
      have hsc : HasFDerivAt (fun z : ℂ => δ • z) (δ • ContinuousLinearMap.id ℝ ℂ) ζ :=
        (hasFDerivAt_id ζ).const_smul δ
      have hD : HasFDerivAt (fun z => H s (δ • z))
          ((((1 - Real.smoothTransition s) • (ContinuousLinearMap.fst ℝ ℝ ℂ).comp
              (fderiv ℝ Q x)).prod ((1 - Real.smoothTransition s) •
              (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (fderiv ℝ Q x) +
              Real.smoothTransition s • P)).comp (δ • ContinuousLinearMap.id ℝ ℂ)) ζ :=
        (((hQx.fst.const_mul (1 - Real.smoothTransition s)).add_const
          (Real.smoothTransition s * a₀)).prodMk
          ((hQx.snd.fun_const_smul (1 - Real.smoothTransition s)).fun_add
            (P.hasFDerivAt.fun_const_smul (Real.smoothTransition s)))).comp ζ hsc
      rw [hD.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h2 := congrArg Prod.snd hv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.id_apply, add_apply, ContinuousLinearMap.coe_snd',
        Prod.snd_zero] at h2
      have hZx : fderiv ℝ Z x = (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (fderiv ℝ Q x) :=
        hQx.snd.fderiv
      have h3 : P (δ • v) = -((1 - Real.smoothTransition s) • ((fderiv ℝ Z x - P) (δ • v))) := by
        have he : (fderiv ℝ Z x - P) (δ • v) = (fderiv ℝ Q x (δ • v)).2 - P (δ • v) := by
          rw [hZx]; rfl
        rw [he]
        linear_combination (norm := module) h2
      have h4 : ‖P (δ • v)‖ ≤ k * ‖δ • v‖ := by
        rw [h3, norm_neg, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one s))]
        exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _
          (Real.smoothTransition.nonneg s))).trans
            (((fderiv ℝ Z x - P).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hclose x hx) (norm_nonneg _)))
      have h5 := hlow (δ • v)
      have hz : ‖δ • v‖ = 0 := by nlinarith [norm_nonneg (δ • v)]
      exact (smul_eq_zero.1 (norm_eq_zero.1 hz)).resolve_left hδ.ne'
    · obtain ⟨h1, h2⟩ := hbound s _ (hball ζ hζ)
      have hn : ‖δ • ζ‖ = δ * ‖ζ‖ := by rw [norm_smul, Real.norm_of_nonneg hδ.le]
      refine ⟨norm_pos_iff.1 (lt_of_lt_of_le ?_ h1), h2.trans (le_trans ?_ hδη)⟩
      · rw [hn]
        exact mul_pos hk0 (mul_pos hδ (norm_pos_iff.2 (ne_zero_of_mem_ringDomain hζ)))
      · rw [hn]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hζ.2.le hδ.le)
          (add_nonneg (norm_nonneg _) hk0.le)
  have h12 : ringSupport (fun ζ => f (1, ρ 1 • ζ)) =
      ringSupport (coordinateRing g fun ζ => H 0 (δ • ζ)) := ringSupport_congr fun ζ hζ => by
    simp only [hρ1, coordinateRing, H, Z, Real.smoothTransition.zero, sub_zero, one_mul, zero_mul,
      add_zero, one_smul, zero_smul]
    exact ((hQ _ (hball' ζ hζ)).2).symm
  obtain ⟨U₂, hU₂, hi₂⟩ := exists_ringUnion_isIsotopic hfam₂ (h12 ▸ hU₁)
  -- the straight ring becomes round
  set α : ℂ := δ * ((P 1 - Complex.I * P Complex.I) / 2) with hα
  set β : ℂ := δ * ((P 1 + Complex.I * P Complex.I) / 2) with hβ
  have hαβ : ‖α‖ ≠ ‖β‖ := by
    rw [hα, hβ, norm_mul, norm_mul]
    exact fun h => norm_ne_norm_of_injective hPi
      (mul_left_cancel₀ (by simpa using hδ.ne') h)
  have hαβη : (‖α‖ + ‖β‖) * (3 / 2) ≤ η₀ := by
    refine le_trans ?_ hδη
    have hh : ‖(P 1 - Complex.I * P Complex.I) / 2‖ + ‖(P 1 + Complex.I * P Complex.I) / 2‖ ≤
        ‖P‖ + k := by
      -- a unit vector on which both coordinates point the same way
      obtain ⟨v, hv, he⟩ : ∃ v : ℂ, ‖v‖ = 1 ∧
          ‖(P 1 - Complex.I * P Complex.I) / 2‖ + ‖(P 1 + Complex.I * P Complex.I) / 2‖ ≤
            ‖P v‖ := by
        set a := (P 1 - Complex.I * P Complex.I) / 2
        set b := (P 1 + Complex.I * P Complex.I) / 2
        set u : ℝ := (Complex.arg b - Complex.arg a) / 2
        refine ⟨Complex.exp (u * Complex.I), Complex.norm_exp_ofReal_mul_I u, le_of_eq ?_⟩
        rw [apply_eq_mul_add_conj P, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
          Complex.conj_I]
        have e1 : a * Complex.exp (u * Complex.I) =
            ‖a‖ * Complex.exp ((((Complex.arg a + Complex.arg b) / 2 : ℝ) : ℂ) * Complex.I) := by
          conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I a]
          rw [mul_assoc, ← Complex.exp_add]
          simp only [u]
          push_cast
          ring_nf
        have e2 : b * Complex.exp (u * -Complex.I) =
            ‖b‖ * Complex.exp ((((Complex.arg a + Complex.arg b) / 2 : ℝ) : ℂ) * Complex.I) := by
          conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I b]
          rw [mul_assoc, ← Complex.exp_add]
          simp only [u]
          push_cast
          ring_nf
        rw [e1, e2, ← add_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
      have := P.le_opNorm v
      rw [hv, mul_one] at this
      linarith [hk0]
    rw [hα, hβ, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    nlinarith
  -- remove the smaller of the two coordinates
  set wA : ℝ → ℂ := fun s => if ‖β‖ < ‖α‖ then α else
    ((1 - Real.smoothTransition s : ℝ) : ℂ) * α with hwA
  set wB : ℝ → ℂ := fun s => if ‖β‖ < ‖α‖ then
    ((1 - Real.smoothTransition s : ℝ) : ℂ) * β else β with hwB
  have hone : ∀ s, ‖((1 - Real.smoothTransition s : ℝ) : ℂ)‖ ≤ 1 := fun s => by
    rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one s))]
    exact sub_le_self _ (Real.smoothTransition.nonneg s)
  have hfam₃ : IsRingFamily L fun s => coordinateRing g (straightRing a₀ (wA s) (wB s)) := by
    have hc : ContDiff ℝ ∞ fun s => ((1 - Real.smoothTransition s : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.sub Real.smoothTransition.contDiff)
    refine isRingFamily_straightRing hg hη₀L a₀ ?_ ?_ (fun s => ?_) (fun s => ?_)
    · simp only [hwA]; split_ifs
      exacts [contDiff_const, hc.mul contDiff_const]
    · simp only [hwB]; split_ifs
      exacts [hc.mul contDiff_const, contDiff_const]
    · simp only [hwA, hwB]
      split_ifs with hlt
      · exact (lt_of_le_of_lt ((norm_mul_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg β) (hone s))) hlt).ne'
      · exact (lt_of_le_of_lt ((norm_mul_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg α) (hone s)))
            (lt_of_le_of_ne (not_lt.1 hlt) hαβ)).ne
    · refine le_trans (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by norm_num)) hαβη
      · simp only [hwA]; split_ifs
        exacts [le_rfl, (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg α) (hone s))]
      · simp only [hwB]; split_ifs
        exacts [(norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg β) (hone s)), le_rfl]
  have h23 : ringSupport (coordinateRing g fun ζ => H 1 (δ • ζ)) =
      ringSupport (coordinateRing g (straightRing a₀ (wA 0) (wB 0))) := by
    refine ringSupport_congr fun ζ _ => congrArg (g ∘ cover) (Prod.ext ?_ ?_)
    · simp [H, straightRing, Real.smoothTransition.one]
    · have h0 : wA 0 = α ∧ wB 0 = β := by
        constructor <;> simp only [hwA, hwB] <;> split_ifs <;>
          simp [Real.smoothTransition.zero]
      simp only [H, straightRing, Real.smoothTransition.one, sub_self, zero_smul, one_smul,
        zero_add, h0]
      rw [map_smul, apply_eq_mul_add_conj P ζ, hα, hβ, Complex.real_smul]
      ring
  obtain ⟨U₃, hU₃, hi₃⟩ := exists_ringUnion_isIsotopic hfam₃ (h23 ▸ hU₂)
  set c : ℝ := ‖wA 1‖ + ‖wB 1‖
  have h1 : wA 1 = 0 ∨ wB 1 = 0 := by
    simp only [hwA, hwB]
    split_ifs
    exacts [.inr (by simp [Real.smoothTransition.one]), .inl (by simp [Real.smoothTransition.one])]
  have hne1 : ‖wA 1‖ ≠ ‖wB 1‖ := by
    simp only [hwA, hwB, Real.smoothTransition.one, sub_self, Complex.ofReal_zero, zero_mul]
    split_ifs with hlt
    · simpa using (lt_of_le_of_lt (norm_nonneg β) hlt).ne'
    · simpa using (lt_of_le_of_lt (norm_nonneg α) (lt_of_le_of_ne (not_lt.1 hlt) hαβ)).ne
  have hc : 0 < c := lt_of_le_of_ne (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun h =>
    hne1 (by linarith [norm_nonneg (wA 1), norm_nonneg (wB 1)])
  have hcη : c * (3 / 2) ≤ η₀ := by
    refine le_trans (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by norm_num)) hαβη
    · simp only [hwA]; split_ifs
      exacts [le_rfl, (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg α) (hone 1))]
    · simp only [hwB]; split_ifs
      exacts [(norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg β) (hone 1)), le_rfl]
  -- the framing turns
  have hfam₄ := isRingFamily_turningRing hg hη₀L a₀ hc hcη hε hεη
  have h34 : ringSupport (coordinateRing g (straightRing a₀ (wA 1) (wB 1))) =
      ringSupport (coordinateRing g (turningRing a₀ c (meridianProfile ε) 0)) := by
    rw [ringSupport_coordinateRing_straight hg a₀ h1 hne1]
    refine ringSupport_congr fun ζ hζ => congrArg (g ∘ cover) (Prod.ext ?_ ?_)
    · simp [straightRing, turningRing, Real.smoothTransition.zero]
    · have := norm_ne_zero_iff.2 (ne_zero_of_mem_ringDomain hζ)
      simp only [straightRing, turningRing, turnProfile, Real.smoothTransition.zero, sub_zero,
        one_mul, zero_mul, add_zero]
      rw [mul_div_cancel_right₀ _ this, Complex.real_smul]
  obtain ⟨U₄, hU₄, hi₄⟩ := exists_ringUnion_isIsotopic hfam₄ (h34 ▸ hU₃)
  refine ⟨U₄, ?_, hi₁.trans _ _ _ (hi₂.trans _ _ _ (hi₃.trans _ _ _ hi₄))⟩
  rw [hU₄]
  congr 1
  refine ringSupport_congr fun ζ _ => congrArg g (Prod.ext ?_ ?_)
  · simp [cover, turningRing, Real.smoothTransition.one]
  · simp [cover, turningRing, turnProfile, Real.smoothTransition.one]

end Canon.Knot

end
