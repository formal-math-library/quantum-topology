/-
Coordinates of `ℂ × ℂ` along holomorphic maps.
-/
import Canon.Lemmas.EmbeddedContact.Regularity.SmallImage
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Boxes
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.UniformBounds

/-!
# Coordinates along holomorphic maps

Let `J` be an almost complex structure on `ℂ × ℂ` that is standard at the origin. A holomorphic map
`f` of a disc near the inclusion of `ℂ × {0}` is part of coordinates of `ℂ × ℂ` in which `J` is
standard along `ℂ × {0}`. Their derivatives are bounded independently of `f`.

## Main definitions

* `SeibergWitten.VortexPosition.axisMap J f`: these coordinates.
* `SeibergWitten.VortexPosition.axisStructure J f`: the structure `J` in them.
* `SeibergWitten.VortexPosition.nearAxis J ε`: the holomorphic maps near the inclusion.

## Main results

* `SeibergWitten.VortexPosition.exists_axisMap_bounds`: the coordinates are nearly the identity.
* `SeibergWitten.VortexPosition.exists_axisStructure_bounds`: the structure in them.
-/

open Complex EmbeddedContact FloerAnalysis HolomorphicCurve Metric Set
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The map of `ℂ × ℂ` that is `f` on `ℂ × {0}` and complex linear on the discs across. -/
def axisMap (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (f : ℂ → ℂ × ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  f p.1 + complexSpan (J (f p.1)) (0, 1) p.2

/-- The structure `J` in the coordinates `axisMap J f`. -/
def axisStructure (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (f : ℂ → ℂ × ℂ) (p : ℂ × ℂ) :
    ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (fderiv ℝ (axisMap J f) p).inverse ∘L J (axisMap J f p) ∘L fderiv ℝ (axisMap J f) p

/-- The holomorphic maps of the disc of radius one near the inclusion of `ℂ × {0}`. -/
def nearAxis (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (ε : ℝ) : Set (ℂ → ℂ × ℂ) :=
  {f | IsHolomorphicOn J f (ball 0 1) ∧ ∀ a ∈ ball (0 : ℂ) 1, ‖f a - (a, 0)‖ ≤ ε}

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {f : ℂ → ℂ × ℂ} {O : Set (ℂ × ℂ)}

theorem axisMap_apply_zero (a : ℂ) : axisMap J f (a, 0) = f a := by simp [axisMap]

/-- The derivative along `ℂ × {0}`. -/
theorem hasFDerivAt_axisMap {a : ℂ} (hf : DifferentiableAt ℝ f a)
    (hJ : DifferentiableAt ℝ (fun a => J (f a)) a) :
    HasFDerivAt (axisMap J f) ((fderiv ℝ f a).coprod (complexSpan (J (f a)) (0, 1))) (a, 0) := by
  let p : ℂ × ℂ := (a, 0)
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => f p.1) _ p := hf.hasFDerivAt.comp (f := Prod.fst) p
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℂ × ℂ => J (f p.1)) _ p := hJ.hasFDerivAt.comp (f := Prod.fst) p
    hasFDerivAt_fst
  have h3 := (reCLM.hasFDerivAt.comp p hasFDerivAt_snd).smul_const ((0, 1) : ℂ × ℂ)
  have h4 := (imCLM.hasFDerivAt.comp p hasFDerivAt_snd).smul
    (h2.clm_apply (hasFDerivAt_const ((0, 1) : ℂ × ℂ) p))
  refine (h1.add (h3.add h4)).congr_fderiv ?_
  ext x <;> simp [complexSpan_apply, p]

/-- Families of maps of a disc as maps of a ball. -/
private theorem hasUniformDerivBounds_fst {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : ι → ℂ → X} {ρ : ℝ} (h : HasUniformDerivBounds ⊤ g (ball 0 ρ)) :
    HasUniformDerivBounds ⊤ (fun i (p : ℂ × ℂ) => g i p.1) (ball 0 ρ) := by
  refine (h.comp_affine isOpen_ball.uniqueDiffOn isOpen_ball.uniqueDiffOn
    (fun _ => ContinuousLinearMap.fst ℝ ℂ ℂ) (fun _ => 0) (fun _ => le_rfl) fun _ p hp => ?_).congr
      fun i p _ => by simp
  simpa using (norm_fst_le p).trans_lt (mem_ball_zero_iff.1 hp)

variable (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O) (hJ2 : ∀ x ∈ O, ∀ v, J x (J x v) = -v)
  (h0 : (0 : ℂ × ℂ) ∈ O)

include hO hJ hJ2 h0

/-- **The derivatives** of the coordinates are bounded. -/
private theorem exists_hasUniformDerivBounds_axisMap {R : ℝ} (hR : closedBall (0 : ℂ × ℂ) R ⊆ O)
    (hR0 : 0 < R) : ∃ ρ > 0, ∃ ε > 0,
    (∀ f ∈ nearAxis J ε, ∀ a ∈ ball (0 : ℂ) ρ, DifferentiableAt ℝ f a ∧ f a ∈ ball 0 R) ∧
      HasUniformDerivBounds ⊤ (fun f : nearAxis J ε => axisMap J f.1) (ball 0 ρ) := by
  obtain ⟨ε, hε, h⟩ := exists_hasUniformDerivBounds hO hJ hJ2 h0
  set m := min ε R with hm
  have hm0 : 0 < m := lt_min hε hR0
  set s := min 1 (m / 2) with hs
  have hs0 : 0 < s := lt_min one_pos (half_pos hm0)
  obtain ⟨r, hr, h⟩ := h s hs0
  have h1 (f : ℂ → ℂ × ℂ) (hf : f ∈ nearAxis J (m / 2)) (a : ℂ) (ha : a ∈ ball (0 : ℂ) s) :
      f a ∈ ball (0 : ℂ × ℂ) m := by
    have h2 := hf.2 a (ball_subset_ball (min_le_left _ _) ha)
    have h3 : ‖((a, 0) : ℂ × ℂ)‖ = ‖a‖ := by simp
    have h4 := norm_sub_norm_le (f a) (a, 0)
    rw [mem_ball_zero_iff] at ha ⊢
    linarith [min_le_right 1 (m / 2)]
  set ρ := min r s
  have h2 : HasUniformDerivBounds ⊤ (fun f : nearAxis J (m / 2) => f.1) (ball 0 ρ) :=
    (h.comp_index fun f : nearAxis J (m / 2) =>
      ⟨f.1, f.2.1.mono (ball_subset_ball (min_le_left _ _)),
        fun a ha => ball_subset_ball (min_le_left _ _) (h1 f.1 f.2 a ha)⟩).mono
      (ball_subset_ball (min_le_left _ _)) isOpen_ball.uniqueDiffOn isOpen_ball.uniqueDiffOn
  have h3 (f : ℂ → ℂ × ℂ) (hf : f ∈ nearAxis J (m / 2)) (a : ℂ) (ha : a ∈ ball (0 : ℂ) ρ) :
      f a ∈ ball (0 : ℂ × ℂ) R :=
    ball_subset_ball (min_le_right _ _) (h1 f hf a (ball_subset_ball (min_le_right _ _) ha))
  have h4 : HasUniformDerivBounds ⊤ (fun (f : nearAxis J (m / 2)) a => J (f.1 a)) (ball 0 ρ) :=
    HasUniformDerivBounds.comp (φ := fun _ => J) (.of_contDiffOn_isCompact hJ hO.uniqueDiffOn
      (isCompact_closedBall 0 R) hR ball_subset_closedBall isOpen_ball.uniqueDiffOn) h2
        isOpen_ball.uniqueDiffOn isOpen_ball.uniqueDiffOn fun f a ha => h3 f.1 f.2 a ha
  have hu : UniqueDiffOn ℝ (ball (0 : ℂ × ℂ) ρ) := isOpen_ball.uniqueDiffOn
  refine ⟨ρ, lt_min hr hs0, m / 2, half_pos hm0, fun f hf a ha => ⟨?_, h3 f hf a ha⟩, ?_⟩
  · exact ((h2.1 ⟨f, hf⟩).contDiffAt (isOpen_ball.mem_nhds ha)).differentiableAt (by simp)
  refine ((hasUniformDerivBounds_fst h2).add ((HasUniformDerivBounds.of_clm
    ((reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight ((0, 1) : ℂ × ℂ)) isBounded_ball hu).add
      ((HasUniformDerivBounds.of_clm (imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) isBounded_ball
        hu).bilinear ((hasUniformDerivBounds_fst h4).clm_comp
          (ContinuousLinearMap.apply ℝ (ℂ × ℂ) ((0, 1) : ℂ × ℂ)) hu)
            (ContinuousLinearMap.lsmul ℝ ℝ) hu) hu) hu).congr fun f p _ => ?_
  rfl

/-- **The coordinates** are nearly the identity, with bounded derivatives. -/
theorem exists_axisMap_bounds (hJ0 : ∀ x, J 0 x = I • x) {R : ℝ}
    (hR : closedBall (0 : ℂ × ℂ) R ⊆ O) (hR0 : 0 < R) : ∃ ρ ∈ Ioc (0 : ℝ) 1, ∃ ε > 0,
      HasUniformDerivBounds ⊤ (fun f : nearAxis J ε => axisMap J f.1) (ball 0 ρ) ∧
      ∀ f ∈ nearAxis J ε, ∀ p ∈ ball (0 : ℂ × ℂ) ρ, axisMap J f p ∈ ball 0 R ∧
        ‖fderiv ℝ (axisMap J f) p - ContinuousLinearMap.id ℝ (ℂ × ℂ)‖ ≤ 1 / 2 := by
  obtain ⟨ρ, hρ, ε, hε, h1, h2⟩ := exists_hasUniformDerivBounds_axisMap hO hJ hJ2 h0 hR hR0
  have hu : UniqueDiffOn ℝ (ball (0 : ℂ × ℂ) ρ) := isOpen_ball.uniqueDiffOn
  obtain ⟨C, hC0, hC⟩ := (h2.fderivWithin hu le_top).exists_lipschitz hu (convex_ball _ _)
  obtain ⟨δ, hδ, hδJ⟩ := Metric.eventually_nhds_iff_ball.1
    ((hJ.contDiffAt (hO.mem_nhds h0)).continuousAt.eventually
      (ball_mem_nhds (J 0) (show (0 : ℝ) < 1 / 16 by norm_num)))
  obtain ⟨t, ⟨htρ, htR, htδ, htC⟩, ht⟩ :
      ∃ t : ℝ, (1 * t < min ρ 1 ∧ 2 * t < R ∧ 2 * t < δ ∧ C * t < 1 / 16) ∧ 0 < t := by
    have h3 (a b : ℝ) (hb : 0 < b) : ∀ᶠ t : ℝ in 𝓝[>] 0, a * t < b :=
      (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually_lt_const hb).filter_mono
        nhdsWithin_le_nhds
    exact (((h3 1 _ (lt_min hρ one_pos)).and ((h3 2 R hR0).and ((h3 2 δ hδ).and
      (h3 C _ (by norm_num))))).and eventually_mem_nhdsWithin).exists
  rw [one_mul, lt_min_iff] at htρ
  have hsub : closedBall (0 : ℂ × ℂ) t ⊆ ball 0 ρ := closedBall_subset_ball htρ.1
  have hι (f : nearAxis J (min ε (t / 16))) : f.1 ∈ nearAxis J ε :=
    ⟨f.2.1, fun a ha => (f.2.2 a ha).trans (min_le_left _ _)⟩
  refine ⟨t, ⟨ht, htρ.2.le⟩, min ε (t / 16), by positivity,
    (h2.comp_index fun f => ⟨f.1, hι f⟩).mono (ball_subset_closedBall.trans hsub)
      isOpen_ball.uniqueDiffOn hu, fun f hf p hp => ?_⟩
  have hf' := hι ⟨f, hf⟩
  have hd (q : ℂ × ℂ) (hq : q ∈ closedBall (0 : ℂ × ℂ) t) : HasFDerivAt (fun q => axisMap J f q - q)
      (fderiv ℝ (axisMap J f) q - ContinuousLinearMap.id ℝ (ℂ × ℂ)) q :=
    (((h2.1 ⟨f, hf'⟩).contDiffAt (isOpen_ball.mem_nhds (hsub hq))).differentiableAt
      (by simp)).hasFDerivAt.sub (hasFDerivAt_id q)
  have h3 (q : ℂ × ℂ) (hq : q ∈ closedBall (0 : ℂ × ℂ) t) : ‖axisMap J f q - q‖ ≤ t / 8 := by
    obtain ⟨a, b⟩ := q
    have hq' := mem_closedBall_zero_iff.1 hq
    have ha : ‖a‖ ≤ t := (norm_fst_le _).trans hq'
    have hb : |b.im| ≤ t := (abs_im_le_norm b).trans ((norm_snd_le _).trans hq')
    have h4 := (hf.2 a (mem_ball_zero_iff.2 (ha.trans_lt htρ.2))).trans (min_le_right _ _)
    have h5 : f a ∈ ball (0 : ℂ × ℂ) δ := by
      have h5 := norm_sub_norm_le (f a) (a, 0)
      have h6 : ‖((a, 0) : ℂ × ℂ)‖ = ‖a‖ := by simp
      rw [mem_ball_zero_iff]
      linarith
    have h6 : axisMap J f (a, b) - (a, b) = f a - (a, 0) + b.im • (J (f a) - J 0) (0, 1) := by
      have h6 : ((a, b) : ℂ × ℂ) = (a, 0) + (b.re • (0, 1) + b.im • J 0 (0, 1)) := by
        rw [hJ0]
        exact Prod.ext (by simp) (by simp [re_add_im])
      rw [sub_apply, smul_sub, sub_eq_iff_eq_add]
      conv_rhs => rw [h6]
      rw [axisMap, complexSpan_apply]
      abel
    have h7 := (J (f a) - J 0).le_of_opNorm_le (dist_eq_norm (J (f a)) _ ▸ (hδJ _ h5).le) (0, 1)
    have h8 : ‖((0, 1) : ℂ × ℂ)‖ = 1 := by simp
    rw [h8, mul_one] at h7
    have h9 := mul_le_mul hb h7 (norm_nonneg _) ht.le
    rw [h6]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith
  have h4 (q : ℂ × ℂ) (hq : q ∈ closedBall (0 : ℂ × ℂ) t) :
      ‖fderiv ℝ (fun q => axisMap J f q - q) q - fderiv ℝ (fun q => axisMap J f q - q) 0‖ ≤
        1 / 16 := by
    have h0 := mem_closedBall_self (x := (0 : ℂ × ℂ)) ht.le
    have h4 := hC ⟨f, hf'⟩ q (hsub hq) 0 (hsub h0)
    rw [fderivWithin_of_isOpen isOpen_ball (hsub hq), fderivWithin_of_isOpen isOpen_ball (hsub h0),
      sub_zero] at h4
    rw [(hd q hq).fderiv, (hd 0 h0).fderiv, sub_sub_sub_cancel_right]
    exact h4.trans ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hq) hC0).trans htC.le)
  have h5 := norm_fderiv_zero_le (u := fun q => axisMap J f q - q) (δ := t / 4) ht
    (fun q hq => (hd q hq).differentiableAt) h4 fun q hq => (norm_sub_le _ _).trans (by
      linarith [h3 q hq, h3 0 (mem_closedBall_self ht.le)])
  have hp' := ball_subset_closedBall hp
  constructor
  · have h6 := norm_sub_norm_le (axisMap J f p) p
    rw [mem_ball_zero_iff] at hp ⊢
    linarith [h3 p hp']
  · have h6 := norm_sub_norm_le (fderiv ℝ (fun q => axisMap J f q - q) p)
      (fderiv ℝ (fun q => axisMap J f q - q) 0)
    rw [← (hd p hp').fderiv]
    rw [div_right_comm, div_self ht.ne'] at h5
    linarith [h4 p hp']

omit hO hJ hJ2 h0 in
/-- Linear maps near the identity are invertible. -/
theorem isInvertible_of_norm_sub_id_le {D : ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hD : ‖D - ContinuousLinearMap.id ℝ (ℂ × ℂ)‖ ≤ 1 / 2) :
    D.IsInvertible ∧ ∀ x, 1 / 2 * ‖x‖ ≤ ‖D x‖ := by
  have h1 (x : ℂ × ℂ) : 1 / 2 * ‖x‖ ≤ ‖D x‖ := by
    have h1 := (D - ContinuousLinearMap.id ℝ (ℂ × ℂ)).le_of_opNorm_le hD x
    have h2 := norm_sub_norm_le x (D x)
    rw [norm_sub_rev] at h2
    rw [sub_apply, ContinuousLinearMap.id_apply] at h1
    linarith
  have h2 : Function.Injective D.toLinearMap := (injective_iff_map_eq_zero _).2 fun x hx => by
    have h2 := h1 x
    rw [show D x = 0 from hx, norm_zero] at h2
    exact norm_le_zero_iff.1 (by linarith)
  exact ⟨⟨(LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap h2 rfl).toContinuousLinearEquiv,
    rfl⟩, h1⟩

/-- **The structure in the coordinates** has bounded derivatives and is standard along `ℂ × {0}`. -/
theorem exists_axisStructure_bounds (hJ0 : ∀ x, J 0 x = I • x) {R : ℝ}
    (hR : closedBall (0 : ℂ × ℂ) R ⊆ O) (hR0 : 0 < R) : ∃ ρ ∈ Ioc (0 : ℝ) 1, ∃ ε > 0,
      HasUniformDerivBounds ⊤ (fun f : nearAxis J ε => axisMap J f.1) (ball 0 ρ) ∧
      HasUniformDerivBounds ⊤ (fun f : nearAxis J ε => axisStructure J f.1) (ball 0 ρ) ∧
      ∀ f ∈ nearAxis J ε, (∀ a ∈ ball (0 : ℂ) ρ, ∀ x, axisStructure J f (a, 0) x = I • x) ∧
        ∀ p ∈ ball (0 : ℂ × ℂ) ρ, axisMap J f p ∈ ball 0 R ∧
          ‖fderiv ℝ (axisMap J f) p - ContinuousLinearMap.id ℝ (ℂ × ℂ)‖ ≤ 1 / 2 ∧
          ∀ x, fderiv ℝ (axisMap J f) p (axisStructure J f p x) =
            J (axisMap J f p) (fderiv ℝ (axisMap J f) p x) := by
  obtain ⟨ρ, hρ, ε, hε, h1, h2⟩ := exists_axisMap_bounds hO hJ hJ2 h0 hJ0 hR hR0
  have hu : UniqueDiffOn ℝ (ball (0 : ℂ × ℂ) ρ) := isOpen_ball.uniqueDiffOn
  have hd (f : nearAxis J ε) (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) ρ) :
      fderivWithin ℝ (axisMap J f.1) (ball 0 ρ) p = fderiv ℝ (axisMap J f.1) p :=
    fderivWithin_of_isOpen isOpen_ball hp
  have h3 : HasUniformDerivBounds ⊤ (fun f : nearAxis J ε => fderiv ℝ (axisMap J f.1)) (ball 0 ρ) :=
    (h1.fderivWithin hu le_top).congr fun f p hp => (hd f p hp).symm
  have h4 := h3.inverse hu one_half_pos fun f p hp =>
    isInvertible_of_norm_sub_id_le (h2 f.1 f.2 p hp).2
  have h5 : HasUniformDerivBounds ⊤ (fun (f : nearAxis J ε) p => J (axisMap J f.1 p)) (ball 0 ρ) :=
    HasUniformDerivBounds.comp (φ := fun _ => J) (.of_contDiffOn_isCompact hJ hO.uniqueDiffOn
      (isCompact_closedBall 0 R) hR ball_subset_closedBall isOpen_ball.uniqueDiffOn) h1
        isOpen_ball.uniqueDiffOn hu fun f p hp => (h2 f.1 f.2 p hp).1
  refine ⟨ρ, hρ, ε, hε, h1, h4.bilinear (h5.bilinear h3
    (ContinuousLinearMap.compL ℝ (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ)) hu)
      (ContinuousLinearMap.compL ℝ (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ)) hu, fun f hf => ⟨fun a ha x => ?_,
        fun p hp => ⟨(h2 f hf p hp).1, (h2 f hf p hp).2, fun x => ?_⟩⟩⟩
  · have ha0 : (a, 0) ∈ ball (0 : ℂ × ℂ) ρ := by simpa using ha
    have ha1 : a ∈ ball (0 : ℂ) 1 := ball_subset_ball hρ.2 ha
    obtain ⟨h6, h7⟩ := h2 f hf _ ha0
    rw [axisMap_apply_zero] at h6
    have hfO := hR (ball_subset_closedBall h6)
    have hfd := (hf.1.1.contDiffAt (isOpen_ball.mem_nhds ha1)).differentiableAt (by simp)
    have h8 : fderiv ℝ (axisMap J f) (a, 0) (I • x) =
        J (axisMap J f (a, 0)) (fderiv ℝ (axisMap J f) (a, 0) x) := by
      rw [(hasFDerivAt_axisMap hfd (((hJ.contDiffAt (hO.mem_nhds hfO)).differentiableAt
        (by simp)).comp a hfd)).fderiv, axisMap_apply_zero]
      simp only [ContinuousLinearMap.coprod_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        map_add, hf.1.fderiv_mul_I ha1 (hJ2 _ hfO), complexSpan_I_mul (hJ2 _ hfO)]
    rw [axisStructure, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← h8]
    exact (isInvertible_of_norm_sub_id_le h7).1.inverse_apply_self _
  · exact (isInvertible_of_norm_sub_id_le (h2 f hf p hp).2).1.self_apply_inverse _

end SeibergWitten.VortexPosition
