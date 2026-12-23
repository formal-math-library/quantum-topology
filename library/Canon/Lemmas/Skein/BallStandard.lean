/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Surface.PlaneMaps
import Canon.Lemmas.Skein.BallStandard.Basic

/-!
# Slides of Euclidean 3-space and the standard position of a coordinate ball

The skein relations of a 3-manifold are stated with an arbitrary oriented coordinate ball
`φ : ℝ³ → M` (`Skein.IsOrientedBall`).  In `ℝ³` itself every such ball can be moved to the
identity chart by an ambient motion: there is a *slide* `J`, a diffeomorphism onto its image
which carries every framed link to an isotopic one, with `J (φ x) = x` on the standard ball.
This file builds the slides used for this and for later normalisations of links in `ℝ³`.

## Main definitions

* `Skein.BallStandard.gauge`, `Skein.BallStandard.shrink`: the gauge `∑ x_k ^ (2 m)`, whose
  sublevel sets are rounded cubes, and the radial contraction of a rounded cube which is the
  identity outside a larger one.
* `Skein.BallStandard.IsSlide`: smooth injective maps of `ℝ³` with positive Jacobian determinant
  which move every framed link to an isotopic framed link.

## Main results

* `Skein.BallStandard.preserves_iff`: a differentiable map of `ℝ³` preserves the standard
  orientation if and only if its Jacobian determinant is positive everywhere.
* `Skein.BallStandard.isSlide_of_family`: the end of a smooth family of injective immersions of
  `ℝ³` starting from the identity is a slide.
* `Skein.BallStandard.isSlide_affine`, `Skein.BallStandard.isSlide_id_add`: affine maps with
  positive determinant and small perturbations of the identity are slides.
* `Skein.BallStandard.exists_isSlide_comp_eq`: every oriented coordinate ball of `ℝ³` is carried
  to the identity chart by a slide.
-/

open Set Function Metric
open scoped ContDiff Manifold Topology NNReal

noncomputable section

namespace Skein

namespace BallStandard

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A linear endomorphism of a finite-dimensional space with trivial kernel has nonzero
determinant. -/
theorem det_ne_zero_of_injective {A : E →L[ℝ] E} (hA : Injective A) : A.det ≠ 0 := by
  intro h
  have h1 : (⊥ : Submodule ℝ E) < LinearMap.ker (A : E →ₗ[ℝ] E) :=
    LinearMap.bot_lt_ker_of_det_eq_zero h
  have h2 : LinearMap.ker (A : E →ₗ[ℝ] E) = ⊥ := LinearMap.ker_eq_bot.2 hA
  rw [h2] at h1
  exact lt_irrefl _ h1

/-- In a jointly `C¹` family of maps `G (u, ·)` which starts from the identity and whose
derivatives in the space variable are injective for all times in `[0, 1]`, these derivatives
have positive determinant. -/
theorem det_fderiv_pos_of_family {G : ℝ × E → E} (hG : ContDiff ℝ 1 G) (h0 : ∀ x, G (0, x) = x)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, Injective (fderiv ℝ (fun y => G (u, y)) x))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (x : E) : 0 < (fderiv ℝ (fun y => G (u, y)) x).det := by
  have hdiff : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hcont : Continuous fun v : ℝ => (fderiv ℝ (fun y => G (v, y)) x).det := by
    have h1 : (fun v : ℝ => (fderiv ℝ (fun y => G (v, y)) x).det) =
        fun v : ℝ => ((fderiv ℝ G (v, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)).det := by
      funext v
      rw [IsotopyExtension.fderiv_snd_eq_comp_inr hdiff]
    rw [h1]
    have h2 : Continuous fun v : ℝ => fderiv ℝ G (v, x) :=
      (hG.continuous_fderiv one_ne_zero).comp (by fun_prop)
    exact ContinuousLinearMap.continuous_det.comp
      (h2.clm_comp continuous_const)
  have hne : ∀ v ∈ Icc (0 : ℝ) 1, (fderiv ℝ (fun y => G (v, y)) x).det ≠ 0 := fun v hv =>
    det_ne_zero_of_injective (hd v hv x)
  have h00 : (fderiv ℝ (fun y => G ((0 : ℝ), y)) x).det = 1 := by
    have : (fun y => G ((0 : ℝ), y)) = id := funext h0
    rw [this, fderiv_id]
    exact LinearMap.det_id
  by_contra hneg
  rw [not_lt] at hneg
  have hsub : Icc (0 : ℝ) u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hu.2
  have hivt := intermediate_value_Icc' (f := fun v : ℝ => (fderiv ℝ (fun y => G (v, y)) x).det)
    hu.1 hcont.continuousOn
  have hmem : (0 : ℝ) ∈ Icc ((fderiv ℝ (fun y => G (u, y)) x).det)
      ((fderiv ℝ (fun y => G ((0 : ℝ), y)) x).det) := ⟨hneg, by rw [h00]; exact zero_le_one⟩
  obtain ⟨v, hv, hv0⟩ := hivt hmem
  exact hne v (hsub hv) hv0

end General

section Gauge

theorem gauge_le_of_abs_le (m : ℕ) {ρ : ℝ} {x : E3} (h : ∀ k, |x k| ≤ ρ) :
    gauge m x ≤ 3 * ρ ^ (2 * m) := by
  unfold gauge
  have h1 : ∀ k ∈ (Finset.univ : Finset (Fin 3)), x k ^ (2 * m) ≤ ρ ^ (2 * m) := by
    intro k _
    rw [← (even_two_mul m).pow_abs (x k)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h k) _
  have h2 := Finset.sum_le_sum h1
  simpa using h2

theorem abs_le_of_gauge_le {m : ℕ} (hm : m ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) {x : E3}
    (h : gauge m x ≤ ρ ^ (2 * m)) (k : Fin 3) : |x k| ≤ ρ := by
  have h1 : x k ^ (2 * m) ≤ gauge m x :=
    Finset.single_le_sum (f := fun k => x k ^ (2 * m))
      (fun j _ => (even_two_mul m).pow_nonneg (x j)) (Finset.mem_univ k)
  have h2 : |x k| ^ (2 * m) ≤ ρ ^ (2 * m) := by
    rw [(even_two_mul m).pow_abs (x k)]
    exact h1.trans h
  exact le_of_pow_le_pow_left₀ (by omega) hρ h2

/-! ### The radial shrinking family -/

theorem profile_of_le {a b r τ : ℝ} (hab : a < b) (h : τ ≤ a) : profile a b r τ = r := by
  unfold profile
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

variable {m : ℕ} {a b r : ℝ}

theorem factor_le_one (hr : r ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : E3) :
    factor m a b r s x ≤ 1 := by
  unfold factor
  have h2 := profile_le_one (a := a) (b := b) hr (gauge m x)
  nlinarith [hs.1, hs.2]

theorem shrink_of_gauge_le (hab : a < b) {x : E3} (h : gauge m x ≤ a) :
    shrink m a b r (1, x) = r • x := by
  simp [shrink, factor, profile_of_le hab h]

theorem gauge_shrink_le (hr0 : 0 < r) (hr : r ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : E3) :
    gauge m (shrink m a b r (s, x)) ≤ gauge m x := by
  show gauge m (factor m a b r s x • x) ≤ gauge m x
  rw [gauge_smul]
  have h1 : factor m a b r s x ^ (2 * m) ≤ 1 :=
    pow_le_one₀ (hr0.le.trans (le_factor hr hs x)) (factor_le_one hr hs x)
  have h2 := gauge_nonneg m x
  nlinarith

/-! ### Rounded cubes between a cube and a neighbourhood of it -/

/-- Between the cube of half-side `ρ` and any open set containing it there are two sublevel sets
of a gauge: the cube lies in the smaller one and the larger one lies in the open set. -/
theorem exists_gauge_between {ρ : ℝ} (hρ : 0 < ρ) {U : Set E3} (hU : IsOpen U)
    (hQ : {x : E3 | ∀ k, |x k| ≤ ρ} ⊆ U) :
    ∃ (m : ℕ) (a b : ℝ), 0 < a ∧ a < b ∧ (∀ x : E3, (∀ k, |x k| ≤ ρ) → gauge m x ≤ a) ∧
      (∀ x : E3, gauge m x ≤ b → x ∈ U) ∧ IsCompact {x : E3 | gauge m x ≤ b} := by
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_cube ρ).exists_thickening_subset_open hU hQ
  -- a slightly larger cube inside the open set
  have hbig : {x : E3 | ∀ k, |x k| ≤ ρ + δ / 2} ⊆ U := by
    intro x hx
    refine hthick (mem_thickening_iff.2 ?_)
    let y : E3 := WithLp.toLp 2 fun k => max (-ρ) (min ρ (x k))
    have hy : ∀ k, y k = max (-ρ) (min ρ (x k)) := fun k => rfl
    refine ⟨y, fun k => ?_, ?_⟩
    · rw [hy, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    · rw [EuclideanSpace.dist_eq]
      have h1 : ∀ k ∈ (Finset.univ : Finset (Fin 3)), dist (x k) (y k) ^ 2 ≤ (δ / 2) ^ 2 := by
        intro k _
        have h2 : |x k - y k| ≤ δ / 2 := by
          have hxk := abs_le.1 (hx k)
          rw [hy, abs_le]
          constructor
          · rcases le_total (x k) ρ with h | h
            · rw [min_eq_right h]
              rcases le_total (-ρ) (x k) with h' | h'
              · rw [max_eq_right h']; linarith
              · rw [max_eq_left h']; linarith
            · rw [min_eq_left h, max_eq_right (by linarith)]; linarith
          · rcases le_total (x k) ρ with h | h
            · rw [min_eq_right h]
              rcases le_total (-ρ) (x k) with h' | h'
              · rw [max_eq_right h']; linarith
              · rw [max_eq_left h']; linarith
            · rw [min_eq_left h, max_eq_right (by linarith)]; linarith
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have h3 : ∑ k : Fin 3, dist (x k) (y k) ^ 2 ≤ 3 * (δ / 2) ^ 2 := by
        simpa using Finset.sum_le_sum h1
      have h4 : Real.sqrt (∑ k : Fin 3, dist (x k) (y k) ^ 2) ≤ Real.sqrt (3 * (δ / 2) ^ 2) :=
        Real.sqrt_le_sqrt h3
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)] at h4
      have h5 : Real.sqrt 3 < 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      nlinarith
  -- the exponent
  have hratio : 1 < (ρ + δ / 2) / ρ := by
    rw [one_lt_div hρ]
    linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt 3 hratio
  have hn0 : n ≠ 0 := by
    rintro rfl
    norm_num at hn
  have hpow : 3 * ρ ^ (2 * n) < (ρ + δ / 2) ^ (2 * n) := by
    have h1 : ((ρ + δ / 2) / ρ) ^ n ≤ ((ρ + δ / 2) / ρ) ^ (2 * n) :=
      pow_le_pow_right₀ hratio.le (by omega)
    have h2 : 3 < ((ρ + δ / 2) / ρ) ^ (2 * n) := hn.trans_le h1
    rw [div_pow, lt_div_iff₀ (by positivity)] at h2
    exact h2
  refine ⟨n, 3 * ρ ^ (2 * n), (ρ + δ / 2) ^ (2 * n), by positivity, hpow,
    fun x hx => gauge_le_of_abs_le n hx,
    fun x hx => hbig fun k => abs_le_of_gauge_le hn0 (by positivity) hx k, ?_⟩
  refine (isCompact_closedBall (0 : E3) _).of_isClosed_subset
    (isClosed_le (contDiff_gauge n).continuous continuous_const)
    (fun x hx => cube_subset_closedBall (ρ + δ / 2) fun k =>
      abs_le_of_gauge_le hn0 (by positivity) hx k)

end Gauge

section Slide

/-- A differentiable map of `ℝ³` preserves the standard orientation exactly when its Jacobian
determinant is positive everywhere. -/
theorem preserves_iff {g : E3 → E3} (hg : Differentiable ℝ g) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) g ↔
      ∀ x, 0 < (fderiv ℝ g x).det :=
  Manifold.Orientation.preserves_ofModel_iff _ hg.continuous hg fun _ _ => rfl

/-- A differentiable map of `ℝ³` with positive Jacobian determinant has injective differentials,
as a map of manifolds. -/
theorem injective_mfderiv_of_det_pos {J : E3 → E3} (hJ : ∀ x, 0 < (fderiv ℝ J x).det) (x : E3) :
    Injective (mfderiv (𝓡 3) (𝓡 3) J x) := by
  rw [mfderiv_eq_fderiv]
  have h : LinearMap.ker ((fderiv ℝ J x : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) = ⊥ := by
    by_contra hne
    exact (hJ x).ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hne)
  exact LinearMap.ker_eq_bot.1 h

/-- A *slide* of `ℝ³`: a smooth injective map with positive Jacobian determinant which moves
every framed link to an isotopic framed link, and every parametrized link to an isotopic
parametrized link. -/
def IsSlide (J : E3 → E3) : Prop :=
  ContDiff ℝ ∞ J ∧ Injective J ∧ (∀ x, 0 < (fderiv ℝ J x).det) ∧
    (∀ L : FramedLink (𝓡 3) E3, L.IsotopicB (L.map J)) ∧
    ∀ (n : ℕ) (K K' : Knot.Link (𝓡 3) E3 n), (∀ i t, K' i t = J (K i t)) → K.IsotopicB K'

variable {J J₁ J₂ : E3 → E3}

/-- A slide is a smooth map of manifolds. -/
theorem IsSlide.contMDiff (h : IsSlide J) : ContMDiff (𝓡 3) (𝓡 3) ∞ J :=
  h.1.contMDiff

/-- A slide preserves the standard orientation of `ℝ³`. -/
theorem IsSlide.preserves (h : IsSlide J) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) J :=
  (preserves_iff (h.1.differentiable (by simp))).2 h.2.2.1

/-- The image of a framed link under a slide has the image set as underlying set. -/
theorem IsSlide.coe_map (h : IsSlide J) (L : FramedLink (𝓡 3) E3) :
    ((L.map J : FramedLink (𝓡 3) E3) : Set E3) = J '' (L : Set E3) :=
  FramedLink.coe_map h.contMDiff h.2.1 h.preserves L

/-- The image of a parametrized link under a slide. -/
def IsSlide.mapLink (h : IsSlide J) {n : ℕ} (K : Knot.Link (𝓡 3) E3 n) : Knot.Link (𝓡 3) E3 n :=
  K.map J h.contMDiff h.2.1 (injective_mfderiv_of_det_pos h.2.2.1)

@[simp] theorem IsSlide.mapLink_apply (h : IsSlide J) {n : ℕ} (K : Knot.Link (𝓡 3) E3 n)
    (i : Fin n) (t : ℝ) : h.mapLink K i t = J (K i t) := rfl

/-- A slide moves every parametrized link to an isotopic one. -/
theorem IsSlide.isotopic_mapLink (h : IsSlide J) {n : ℕ} (K : Knot.Link (𝓡 3) E3 n) :
    K.IsotopicB (h.mapLink K) :=
  h.2.2.2.2 n K _ fun _ _ => rfl

/-- The identity is a slide. -/
theorem isSlide_id : IsSlide (id : E3 → E3) := by
  refine ⟨contDiff_id, injective_id, fun x => ?_, fun L => ?_, fun n K K' hK => ?_⟩
  · rw [fderiv_id, show (ContinuousLinearMap.id ℝ E3).det = 1 from LinearMap.det_id]
    exact zero_lt_one
  · rw [FramedLink.map_id]
    exact Relation.EqvGen.refl _
  · rw [show K' = K from Knot.Link.ext hK]
    exact Knot.Link.IsotopicB.refl K

/-- The composite of two slides is a slide. -/
theorem IsSlide.comp (h₂ : IsSlide J₂) (h₁ : IsSlide J₁) : IsSlide (J₂ ∘ J₁) := by
  refine ⟨h₂.1.comp h₁.1, h₂.2.1.comp h₁.2.1, fun x => ?_, fun L => ?_, fun n K K' hK => ?_⟩
  · rw [fderiv_comp x (h₂.1.differentiable (by simp) _) (h₁.1.differentiable (by simp) _)]
    have e : ((fderiv ℝ J₂ (J₁ x)).comp (fderiv ℝ J₁ x)).det =
        (fderiv ℝ J₂ (J₁ x)).det * (fderiv ℝ J₁ x).det := LinearMap.det_comp _ _
    rw [e]
    exact mul_pos (h₂.2.2.1 _) (h₁.2.2.1 _)
  · rw [← FramedLink.map_map (h₁.coe_map L) J₂]
    exact Relation.EqvGen.trans _ _ _ (h₁.2.2.2.1 L) (h₂.2.2.2.1 _)
  · exact (h₁.isotopic_mapLink K).trans (h₂.2.2.2.2 n (h₁.mapLink K) K' fun i t => hK i t)

/-- A smooth right inverse of a slide is a slide. -/
theorem IsSlide.of_rightInverse (h : IsSlide J) {K : E3 → E3} (hK : ContDiff ℝ ∞ K)
    (h2 : RightInverse K J) : IsSlide K := by
  have hpos : ∀ y, 0 < (fderiv ℝ K y).det := by
    intro y
    have hc : fderiv ℝ (J ∘ K) y = (fderiv ℝ J (K y)).comp (fderiv ℝ K y) :=
      fderiv_comp y (h.1.differentiable (by simp) _) (hK.differentiable (by simp) _)
    have hid : J ∘ K = id := funext h2
    rw [hid, fderiv_id] at hc
    have e : (1 : ℝ) = (fderiv ℝ J (K y)).det * (fderiv ℝ K y).det := by
      have := congrArg ContinuousLinearMap.det hc
      rw [show (ContinuousLinearMap.id ℝ E3).det = 1 from LinearMap.det_id] at this
      exact this.trans (LinearMap.det_comp _ _)
    have hJ := h.2.2.1 (K y)
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith
  have hKs : ContMDiff (𝓡 3) (𝓡 3) ∞ K := hK.contMDiff
  have hKo : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) K :=
    (preserves_iff (hK.differentiable (by simp))).2 hpos
  refine ⟨hK, h2.injective, hpos, fun L => ?_, fun n L L' hL => ?_⟩
  · have e : ((L.map K : FramedLink (𝓡 3) E3).map J : FramedLink (𝓡 3) E3) = L := by
      rw [FramedLink.map_map (FramedLink.coe_map hKs h2.injective hKo L) J,
        show J ∘ K = id from funext h2, FramedLink.map_id]
    have := h.2.2.2.1 (L.map K)
    rw [e] at this
    exact Relation.EqvGen.symm _ _ this
  · exact (h.2.2.2.2 n L' L fun i t => by rw [hL i t, h2 (L i t)]).symm

/-- The stage at time `1` of a smooth family of injective maps of `ℝ³` with injective
derivatives which starts from the identity is a slide. -/
theorem isSlide_of_family {G : ℝ × E3 → E3} (hG : ContDiff ℝ ∞ G) (h0 : ∀ x, G (0, x) = x)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, Injective fun y => G (u, y))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, Injective (fderiv ℝ (fun y => G (u, y)) x)) :
    IsSlide fun y => G (1, y) := by
  have hGu : ∀ u : ℝ, ContDiff ℝ ∞ fun y => G (u, y) := fun u =>
    hG.comp (contDiff_const.prodMk contDiff_id)
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, 0 < (fderiv ℝ (fun y => G (u, y)) x).det :=
    fun u hu x => det_fderiv_pos_of_family (hG.of_le (by simp)) h0 hd hu x
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ho : ∀ u ∈ Icc (0 : ℝ) 1, (Manifold.Orientation.euclidean 3).Preserves
      (Manifold.Orientation.euclidean 3) fun y => G (u, y) := fun u hu =>
    (preserves_iff ((hGu u).differentiable (by simp))).2 (hpos u hu)
  refine ⟨hGu 1, hinj 1 h1, hpos 1 h1, fun L => ?_, fun n K K' hK => ?_⟩
  · obtain ⟨m, c, hc, hce⟩ := (∅ : FramedLink (𝓡 3) E3).exists_bands
    have hce : (∅ : Set E3) = bandSet c := hce
    refine FramedLink.BandIsotopic.isotopic
      (FramedLink.bandIsotopic_of_family_union (G := fun u y => G (u, y))
        (Surface.Plane.contMDiff_prod_of_contDiff hG) hinj ho hc
        (fun u _ => by rw [← hce]; exact disjoint_empty _) L ?_ ?_)
    · rw [← hce, Set.union_empty]
      have : (fun y => G ((0 : ℝ), y)) = id := funext h0
      rw [this, image_id]
    · rw [FramedLink.coe_map (hGu 1).contMDiff (hinj 1 h1) (ho 1 h1), ← hce, Set.union_empty]
  · -- the links `G (u, ·) ∘ K` for `u` in `[0, 1]`
    classical
    let F : ℝ → Knot.Link (𝓡 3) E3 n := fun u =>
      if hu : u ∈ Icc (0 : ℝ) 1 then
        K.map (fun y => G (u, y)) (hGu u).contMDiff (hinj u hu)
          (injective_mfderiv_of_det_pos (hpos u hu))
      else K
    have hF : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (fun p : ℝ × ℝ => F p.1 i p.2)
        (Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
      intro i
      have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => G (p.1, K i p.2) :=
        Surface.Plane.contMDiff_prod_of_contDiff
          (hG.comp (contDiff_fst.prodMk ((K.contDiff i).comp contDiff_snd)))
      refine hsm.contMDiffOn.congr fun p hp => ?_
      show F p.1 i p.2 = G (p.1, K i p.2)
      simp only [F, dif_pos hp.1]
      rfl
    have h01 := Knot.Link.isotopic_of_contMDiffOn_family (J := Icc (0 : ℝ) 1) Set.ordConnected_Icc
      hF (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ h1
    have e0 : F 0 = K := by
      refine Knot.Link.ext fun i t => ?_
      simp only [F, dif_pos (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)]
      exact h0 _
    have e1 : F 1 = K' := by
      refine Knot.Link.ext fun i t => ?_
      simp only [F, dif_pos h1]
      exact (hK i t).symm
    rwa [e0, e1] at h01

/-! ### Affine slides -/

/-- A translation of `ℝ³` is a slide. -/
theorem isSlide_add_const (v : E3) : IsSlide fun y : E3 => y + v := by
  have h := isSlide_of_family (G := fun p : ℝ × E3 => p.2 + p.1 • v) (by fun_prop)
    (fun x => by simp) (fun u _ y y' h => by simpa using h) (fun u _ x => by
      have e : (fun y : E3 => y + u • v) = fun y => id y + u • v := rfl
      have hf : fderiv ℝ (fun y : E3 => y + u • v) x = ContinuousLinearMap.id ℝ E3 := by
        rw [e, fderiv_add_const, fderiv_id]
      rw [hf]
      exact injective_id)
  simpa using h

/-- A linear map of `ℝ³` at distance less than `1` from the identity is a slide. -/
theorem isSlide_of_norm_sub_one_lt {C : E3 →L[ℝ] E3} (hC : ‖C - 1‖ < 1) : IsSlide C := by
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y : E3, y + u • (C y - y) = 0 → y = 0 := by
    intro u hu y hy
    have h1 : ‖y‖ ≤ ‖C - 1‖ * ‖y‖ := by
      have h2 : y = -(u • ((C - 1) y)) := by
        have : (C - 1) y = C y - y := rfl
        rw [this]
        exact eq_neg_of_add_eq_zero_left hy
      calc ‖y‖ = ‖u • ((C - 1) y)‖ := by
            conv_lhs => rw [h2]
            rw [norm_neg]
        _ = |u| * ‖(C - 1) y‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖(C - 1) y‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [abs_of_nonneg hu.1]
          exact hu.2
        _ ≤ ‖C - 1‖ * ‖y‖ := by
          rw [one_mul]
          exact (C - 1).le_opNorm y
    by_contra hne
    have hpos : 0 < ‖y‖ := norm_pos_iff.2 hne
    nlinarith
  have hlin : ∀ u : ℝ, ∀ y y' : E3, (y + u • (C y - y)) - (y' + u • (C y' - y')) =
      (y - y') + u • (C (y - y') - (y - y')) := by
    intro u y y'
    rw [map_sub]
    module
  have h := isSlide_of_family (G := fun p : ℝ × E3 => p.2 + p.1 • (C p.2 - p.2))
    (by fun_prop) (fun x => by simp)
    (fun u hu y y' h => by
      have h' : (y - y') + u • (C (y - y') - (y - y')) = 0 := by
        rw [← hlin]
        exact sub_eq_zero.2 h
      exact sub_eq_zero.1 (key u hu _ h'))
    (fun u hu x => by
      have hf : fderiv ℝ (fun y : E3 => y + u • (C y - y)) x =
          ContinuousLinearMap.id ℝ E3 + u • (C - ContinuousLinearMap.id ℝ E3) := by
        have hd : HasFDerivAt (fun y : E3 => y + u • (C y - y))
            (ContinuousLinearMap.id ℝ E3 + u • (C - ContinuousLinearMap.id ℝ E3)) x :=
          (hasFDerivAt_id x).add ((C.hasFDerivAt.sub (hasFDerivAt_id x)).const_smul u)
        exact hd.fderiv
      rw [hf]
      refine (injective_iff_map_eq_zero _).2 fun y hy => key u hu y ?_
      simpa using hy)
  have e : (fun y : E3 => y + (1 : ℝ) • (C y - y)) = C := by
    funext y
    simp
  rw [← e]
  exact h

/-- A linear map of `ℝ³` with positive determinant is a slide. -/
theorem isSlide_of_det_pos {A : E3 →L[ℝ] E3} (hA : 0 < A.det) : IsSlide A := by
  obtain ⟨γ, hγ, hγ0, hγ1, hdet⟩ := ContinuousLinearMap.exists_path_of_det_pos A hA
  have h01 : IsPreconnected (Icc (0 : ℝ) 1) := isPreconnected_Icc
  have hP := h01.induction₂' (fun t t' => IsSlide (γ t) → IsSlide (γ t')) ?_
    (fun x y z _ _ _ hxy hyz h => hyz (hxy h))
    (x := 1) (y := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  · rw [hγ0, hγ1] at hP
    exact hP isSlide_id
  · intro t₀ _
    let e₀ : E3 ≃L[ℝ] E3 := (γ t₀).toContinuousLinearEquivOfDetNeZero (hdet t₀)
    have he₀ : ∀ y, e₀ y = γ t₀ y := fun y =>
      ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply _ _ y
    have hcont : Continuous fun t : ℝ => (γ t).comp (e₀.symm : E3 →L[ℝ] E3) :=
      hγ.clm_comp continuous_const
    have h0 : (γ t₀).comp (e₀.symm : E3 →L[ℝ] E3) = 1 := by
      refine ContinuousLinearMap.ext fun y => ?_
      show γ t₀ (e₀.symm y) = y
      rw [← he₀, e₀.apply_symm_apply]
    have hnear : ∀ᶠ t in 𝓝 t₀, ‖(γ t).comp (e₀.symm : E3 →L[ℝ] E3) - 1‖ < 1 := by
      have hc2 : Continuous fun t : ℝ => ‖(γ t).comp (e₀.symm : E3 →L[ℝ] E3) - 1‖ :=
        (hcont.sub continuous_const).norm
      have : (fun t : ℝ => ‖(γ t).comp (e₀.symm : E3 →L[ℝ] E3) - 1‖) t₀ < 1 := by
        show ‖(γ t₀).comp (e₀.symm : E3 →L[ℝ] E3) - 1‖ < 1
        rw [h0, sub_self, norm_zero]
        exact zero_lt_one
      exact hc2.continuousAt.eventually_lt continuousAt_const this
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnear] with t ht
    have hC : IsSlide ((γ t).comp (e₀.symm : E3 →L[ℝ] E3)) := isSlide_of_norm_sub_one_lt ht
    let e : E3 ≃L[ℝ] E3 := (γ t).toContinuousLinearEquivOfDetNeZero (hdet t)
    have he : ∀ y, e y = γ t y := fun y =>
      ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply _ _ y
    have hC' : IsSlide ((γ t₀).comp (e.symm : E3 →L[ℝ] E3)) := by
      refine hC.of_rightInverse ((γ t₀).comp (e.symm : E3 →L[ℝ] E3)).contDiff fun y => ?_
      show γ t (e₀.symm (γ t₀ (e.symm y))) = y
      rw [← he₀, e₀.symm_apply_apply, ← he, e.apply_symm_apply]
    constructor
    · intro h
      have e1 : (γ t : E3 → E3) = ((γ t).comp (e₀.symm : E3 →L[ℝ] E3)) ∘ γ t₀ := by
        funext y
        show γ t y = γ t (e₀.symm (γ t₀ y))
        rw [← he₀, e₀.symm_apply_apply]
      rw [e1]
      exact hC.comp h
    · intro h
      have e1 : (γ t₀ : E3 → E3) = ((γ t₀).comp (e.symm : E3 →L[ℝ] E3)) ∘ γ t := by
        funext y
        show γ t₀ y = γ t₀ (e.symm (γ t y))
        rw [← he, e.symm_apply_apply]
      rw [e1]
      exact hC'.comp h

/-- An affine map of `ℝ³` whose linear part has positive determinant is a slide. -/
theorem isSlide_affine {A : E3 →L[ℝ] E3} (hA : 0 < A.det) (v : E3) :
    IsSlide fun y : E3 => A y + v :=
  (isSlide_add_const v).comp (isSlide_of_det_pos hA)

/-! ### Perturbations of the identity -/

/-- A smooth perturbation `x ↦ x + g x` of the identity of `ℝ³`, where the derivative of `g` has
norm at most `1/2` everywhere, is a slide, and it has a two-sided inverse which is a slide. -/
theorem isSlide_id_add {g : E3 → E3} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ x, ‖fderiv ℝ g x‖ ≤ 1 / 2) :
    IsSlide (fun x => x + g x) ∧ ∃ K : E3 → E3, IsSlide K ∧ LeftInverse K fun x => x + g x := by
  have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
  have hnn : ∀ x, ‖fderiv ℝ g x‖₊ ≤ (1 / 2 : ℝ≥0) := by
    intro x
    rw [← NNReal.coe_le_coe]
    simpa using hg' x
  have hlip : LipschitzWith (1 / 2 : ℝ≥0) g := lipschitzWith_of_nnnorm_fderiv_le hdiff hnn
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, Injective fun y : E3 => y + u • g y := by
    intro u hu y y' h
    have h' : y + u • g y = y' + u • g y' := h
    have h1 : y - y' = u • (g y' - g y) := by
      rw [smul_sub]
      have := sub_eq_zero.2 h'
      rw [← sub_eq_zero]
      rw [← this]
      abel
    have h2 : ‖y - y'‖ ≤ 1 / 2 * ‖y - y'‖ := by
      have h3 := hlip.dist_le_mul y' y
      rw [dist_eq_norm, dist_eq_norm, ← norm_neg (y' - y), neg_sub] at h3
      calc ‖y - y'‖ = |u| * ‖g y' - g y‖ := by rw [h1, norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖g y' - g y‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [abs_of_nonneg hu.1]
          exact hu.2
        _ ≤ 1 / 2 * ‖y - y'‖ := by
          rw [one_mul]
          simpa using h3
    have h4 : ‖y - y'‖ = 0 := by
      have := norm_nonneg (y - y')
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, Injective (fderiv ℝ (fun y : E3 => y + u • g y) x) := by
    intro u hu x
    have hf : fderiv ℝ (fun y : E3 => y + u • g y) x =
        ContinuousLinearMap.id ℝ E3 + u • fderiv ℝ g x :=
      ((hasFDerivAt_id x).add ((hdiff x).hasFDerivAt.const_smul u)).fderiv
    rw [hf]
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have hw' : w + u • fderiv ℝ g x w = 0 := by simpa using hw
    have h1 : ‖w‖ ≤ 1 / 2 * ‖w‖ := by
      have h2 : w = -(u • fderiv ℝ g x w) := eq_neg_of_add_eq_zero_left hw'
      calc ‖w‖ = |u| * ‖fderiv ℝ g x w‖ := by
            conv_lhs => rw [h2]
            rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖fderiv ℝ g x w‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [abs_of_nonneg hu.1]
          exact hu.2
        _ ≤ 1 / 2 * ‖w‖ := by
          rw [one_mul]
          exact ((fderiv ℝ g x).le_opNorm w).trans
            (mul_le_mul_of_nonneg_right (hg' x) (norm_nonneg _))
    have h3 : ‖w‖ = 0 := by
      have := norm_nonneg w
      linarith
    exact norm_eq_zero.1 h3
  have h := isSlide_of_family (G := fun p : ℝ × E3 => p.2 + p.1 • g p.2)
    (by
      have h1 : ContDiff ℝ ∞ fun p : ℝ × E3 => g p.2 := hg.comp contDiff_snd
      fun_prop)
    (fun x => by simp) hinj hd
  have e : (fun y : E3 => y + (1 : ℝ) • g y) = fun x => x + g x := by
    funext y
    simp
  rw [e] at h
  obtain ⟨K, hK, hKl, hKr⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (n := ∞)
    (by simp) hg (c := (1 / 2 : ℝ≥0)) (by norm_num) hnn
  exact ⟨h, K, h.of_rightInverse hK hKr, hKl⟩

/-! ### Linearising a map near a point -/

/-- Let `φ` be a smooth map of `ℝ³` whose derivative at the origin has positive determinant.
For every small enough `r > 0` some slide `J` satisfies `J (φ (r • x)) = x` for all `x` of norm
at most `6`: up to a slide, `φ` is a homothety on a small ball. -/
theorem exists_isSlide_comp_smul_eq {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ)
    (hdet : 0 < (fderiv ℝ φ 0).det) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ J : E3 → E3, IsSlide J ∧ ∀ x : E3, ‖x‖ ≤ 6 → J (φ (r • x)) = x := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  let A : E3 ≃L[ℝ] E3 := (fderiv ℝ φ 0).toContinuousLinearEquivOfDetNeZero hdet.ne'
  have hA : ∀ y, A y = fderiv ℝ φ 0 y := fun y =>
    ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply _ _ y
  -- the cut-off
  let χ : ContDiffBump (0 : E3) := ⟨6, 12, by norm_num, by norm_num⟩
  have hχs : ContDiff ℝ ∞ (χ : E3 → ℝ) := χ.contDiff
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) 13).exists_bound_of_continuousOn
    ((hχs.continuous_fderiv (by simp)).continuousOn)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self (by norm_num)))
  -- smallness
  set ε : ℝ := 1 / (2 * (1 + 13 * C)) with hε
  have hεpos : 0 < ε := by positivity
  have hεle : ε + C * (13 * ε) ≤ 1 / 2 := by
    rw [hε]
    have h1 : (0 : ℝ) < 1 + 13 * C := by positivity
    have h2 : 1 / (2 * (1 + 13 * C)) + C * (13 * (1 / (2 * (1 + 13 * C)))) = 1 / 2 := by
      field_simp
    exact h2.le
  have hcont : ContinuousAt (fderiv ℝ φ) 0 := (hφ.continuous_fderiv (by simp)).continuousAt
  obtain ⟨δ, hδ, hδφ⟩ := Metric.continuousAt_iff.1 hcont (ε / (‖(A.symm : E3 →L[ℝ] E3)‖ + 1))
    (by positivity)
  refine ⟨δ / 14, by positivity, fun r hr hr₀ => ?_⟩
  -- the rescaled map and its derivative
  let ψ : E3 → E3 := fun x => r⁻¹ • A.symm (φ (r • x) - φ 0)
  have hψs : ContDiff ℝ ∞ ψ := by
    have h1 : ContDiff ℝ ∞ fun x : E3 => φ (r • x) - φ 0 :=
      (hφ.comp (contDiff_const_smul r)).sub contDiff_const
    exact (A.symm.contDiff.comp h1).const_smul r⁻¹
  have hψd : ∀ x, HasFDerivAt ψ ((A.symm : E3 →L[ℝ] E3).comp (fderiv ℝ φ (r • x))) x := by
    intro x
    have h1 : HasFDerivAt (fun x : E3 => r • x) (r • ContinuousLinearMap.id ℝ E3) x :=
      (hasFDerivAt_id x).const_smul r
    have h2 : HasFDerivAt (fun x : E3 => φ (r • x) - φ 0)
        ((fderiv ℝ φ (r • x)).comp (r • ContinuousLinearMap.id ℝ E3)) x :=
      ((hφd (r • x)).hasFDerivAt.comp x h1).sub_const _
    have h3 := ((A.symm : E3 →L[ℝ] E3).hasFDerivAt.comp x h2).const_smul r⁻¹
    refine h3.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, map_smul, smul_smul]
    rw [inv_mul_cancel₀ hr.ne', one_smul]
  let h : E3 → E3 := fun x => ψ x - x
  have hhs : ContDiff ℝ ∞ h := hψs.sub contDiff_id
  have hhd : ∀ x, fderiv ℝ h x =
      (A.symm : E3 →L[ℝ] E3).comp (fderiv ℝ φ (r • x) - fderiv ℝ φ 0) := by
    intro x
    have h1 : HasFDerivAt h ((A.symm : E3 →L[ℝ] E3).comp (fderiv ℝ φ (r • x)) -
        ContinuousLinearMap.id ℝ E3) x := (hψd x).sub (hasFDerivAt_id x)
    rw [h1.fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, map_sub]
    rw [← hA, A.symm_apply_apply]
  have hhbound : ∀ x : E3, ‖x‖ ≤ 13 → ‖fderiv ℝ h x‖ ≤ ε := by
    intro x hx
    have h1 : dist (r • x) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have : r * ‖x‖ ≤ δ / 14 * 13 := mul_le_mul hr₀ hx (norm_nonneg _) (by positivity)
      linarith
    have h2 := hδφ h1
    rw [dist_eq_norm] at h2
    rw [hhd]
    calc ‖(A.symm : E3 →L[ℝ] E3).comp (fderiv ℝ φ (r • x) - fderiv ℝ φ 0)‖
        ≤ ‖(A.symm : E3 →L[ℝ] E3)‖ * ‖fderiv ℝ φ (r • x) - fderiv ℝ φ 0‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(A.symm : E3 →L[ℝ] E3)‖ * (ε / (‖(A.symm : E3 →L[ℝ] E3)‖ + 1)) :=
          mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
      _ ≤ ε := by
          have hn := norm_nonneg (A.symm : E3 →L[ℝ] E3)
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have hh0 : h 0 = 0 := by
    show r⁻¹ • A.symm (φ (r • (0 : E3)) - φ 0) - 0 = 0
    simp
  have hhnorm : ∀ x : E3, ‖x‖ ≤ 13 → ‖h x‖ ≤ 13 * ε := by
    intro x hx
    have h1 := (convex_closedBall (0 : E3) 13).norm_image_sub_le_of_norm_fderiv_le (f := h)
      (fun y _ => (hhs.differentiable (by simp)) y)
      (fun y hy => hhbound y (by simpa using hy)) (mem_closedBall_self (by norm_num))
      (show x ∈ closedBall (0 : E3) 13 by simpa using hx)
    rw [hh0, sub_zero, sub_zero] at h1
    calc ‖h x‖ ≤ ε * ‖x‖ := h1
      _ ≤ ε * 13 := mul_le_mul_of_nonneg_left hx hεpos.le
      _ = 13 * ε := mul_comm _ _
  -- the perturbation of the identity
  let g : E3 → E3 := fun x => χ x • h x
  have hgs : ContDiff ℝ ∞ g := hχs.smul hhs
  have hg' : ∀ x, ‖fderiv ℝ g x‖ ≤ 1 / 2 := by
    intro x
    by_cases hx : ‖x‖ ≤ 13
    · have h1 : fderiv ℝ g x = χ x • fderiv ℝ h x + (fderiv ℝ χ x).smulRight (h x) :=
        fderiv_fun_smul (hχs.differentiable (by simp) x) (hhs.differentiable (by simp) x)
      rw [h1]
      have h2 : ‖χ x • fderiv ℝ h x‖ ≤ ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
        calc χ x * ‖fderiv ℝ h x‖ ≤ 1 * ε :=
              mul_le_mul χ.le_one (hhbound x hx) (norm_nonneg _) zero_le_one
          _ = ε := one_mul _
      have h3 : ‖(fderiv ℝ χ x).smulRight (h x)‖ ≤ C * (13 * ε) := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hC x (by simpa using hx)) (hhnorm x hx) (norm_nonneg _) hC0
      exact (norm_add_le _ _).trans ((add_le_add h2 h3).trans hεle)
    · rw [not_le] at hx
      have h1 : g =ᶠ[𝓝 x] fun _ => (0 : E3) := by
        have hopen : IsOpen {y : E3 | 12 < ‖y‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds (show (12 : ℝ) < ‖x‖ by linarith)] with y hy
        have : χ y = 0 := χ.zero_of_le_dist (by
          rw [dist_zero_right]
          exact (le_of_lt hy))
        show χ y • h y = 0
        rw [this, zero_smul]
      rw [h1.fderiv_eq, fderiv_const_apply, norm_zero]
      norm_num
  obtain ⟨-, K, hK, hKl⟩ := isSlide_id_add hgs hg'
  -- the affine part
  have hTdet : 0 < (r • (A : E3 →L[ℝ] E3)).det := by
    have e : (r • (A : E3 →L[ℝ] E3)).det =
        r ^ Module.finrank ℝ E3 * (fderiv ℝ φ 0).det := by
      have h1 : ((r • (A : E3 →L[ℝ] E3) : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) =
          r • ((fderiv ℝ φ 0 : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) := by
        ext v
        simp [hA]
      show LinearMap.det ((r • (A : E3 →L[ℝ] E3) : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) = _
      rw [h1, LinearMap.det_smul]
    rw [e]
    exact mul_pos (pow_pos hr _) hdet
  have hT : IsSlide fun z : E3 => (r • (A : E3 →L[ℝ] E3)) z + φ 0 := isSlide_affine hTdet _
  have hTinv : IsSlide fun y : E3 => r⁻¹ • A.symm (y - φ 0) := by
    refine hT.of_rightInverse ?_ fun y => ?_
    · exact (A.symm.contDiff.comp (contDiff_id.sub contDiff_const)).const_smul r⁻¹
    · show (r • (A : E3 →L[ℝ] E3)) (r⁻¹ • A.symm (y - φ 0)) + φ 0 = y
      simp only [_root_.smul_apply, ContinuousLinearEquiv.coe_coe, map_smul,
        smul_smul, ContinuousLinearEquiv.apply_symm_apply]
      rw [inv_mul_cancel₀ hr.ne', one_smul, sub_add_cancel]
  refine ⟨K ∘ fun y : E3 => r⁻¹ • A.symm (y - φ 0), hK.comp hTinv, fun x hx => ?_⟩
  have hχ1 : χ x = 1 := χ.one_of_mem_closedBall (by simpa using hx)
  have e : r⁻¹ • A.symm (φ (r • x) - φ 0) = x + g x := by
    show ψ x = x + χ x • (ψ x - x)
    rw [hχ1, one_smul, add_sub_cancel]
  show K (r⁻¹ • A.symm (φ (r • x) - φ 0)) = x
  rw [e]
  exact hKl x

/-! ### Conjugating a family by a chart -/

/-- Let `φ` be a smooth map of `ℝ³` with positive Jacobian determinant which is injective on an
open set `U`, and let `D (s, ·)` be a smooth family of maps of `ℝ³`, starting from the identity,
injective with injective derivatives for `s` in `[0, 1]`, and equal to the identity outside a
compact subset `C` of `U`.  Then some slide `J` satisfies `J (φ x) = φ (D (1, x))` on `U`: the
family, transported by `φ` and extended by the identity, is a family of the same kind. -/
theorem exists_isSlide_conj {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ)
    (hdet : ∀ x, 0 < (fderiv ℝ φ x).det) {U C : Set E3} (hU : IsOpen U) (hC : IsCompact C)
    (hCU : C ⊆ U) (hinj : InjOn φ U) {D : ℝ × E3 → E3} (hD : ContDiff ℝ ∞ D)
    (hD0 : ∀ x, D (0, x) = x) (hDC : ∀ s x, x ∉ C → D (s, x) = x)
    (hDinj : ∀ s ∈ Icc (0 : ℝ) 1, Injective fun x => D (s, x))
    (hDd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, Injective (fderiv ℝ (fun y => D (s, y)) x)) :
    ∃ J : E3 → E3, IsSlide J ∧ ∀ x ∈ U, J (φ x) = φ (D (1, x)) := by
  classical
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  let ψ : E3 → E3 := invFunOn φ U
  have hψ : ∀ x ∈ U, ψ (φ x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hψU : ∀ y ∈ φ '' U, ψ y ∈ U ∧ φ (ψ y) = y := fun y hy =>
    ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  let H : ℝ × E3 → E3 := fun p => if p.2 ∈ φ '' U then φ (D (p.1, ψ p.2)) else p.2
  have hHin : ∀ s, ∀ x ∈ U, H (s, φ x) = φ (D (s, x)) := by
    intro s x hx
    show (if φ x ∈ φ '' U then φ (D (s, ψ (φ x))) else φ x) = _
    rw [if_pos (mem_image_of_mem φ hx), hψ x hx]
  have hHout : ∀ s, ∀ y, y ∉ φ '' C → H (s, y) = y := by
    intro s y hy
    show (if y ∈ φ '' U then φ (D (s, ψ y)) else y) = y
    split_ifs with h
    · obtain ⟨-, he⟩ := hψU y h
      have hc : ψ y ∉ C := fun hc => hy ⟨ψ y, hc, he⟩
      rw [hDC s _ hc, he]
    · rfl
  have hDU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, D (s, x) ∈ U := by
    intro s hs x hx
    by_cases hxC : x ∈ C
    · by_contra hcon
      have h1 : D (s, x) ∉ C := fun h => hcon (hCU h)
      have h3 : D (s, x) = x := hDinj s hs (hDC s _ h1)
      exact hcon (by rw [h3]; exact hx)
    · rw [hDC s x hxC]
      exact hx
  have hclosed : IsClosed (φ '' C) := (hC.image hφ.continuous).isClosed
  have hnear : ∀ y₀, y₀ ∉ φ '' U → ∀ᶠ y in 𝓝 y₀, y ∉ φ '' C := fun y₀ hy₀ =>
    hclosed.isOpen_compl.mem_nhds fun h => hy₀ (image_mono hCU h)
  -- the local inverse of the chart
  have hloc : ∀ x₀ ∈ U, ∃ ψ₀ : E3 → E3, ContDiffAt ℝ ∞ ψ₀ (φ x₀) ∧
      ∀ᶠ y in 𝓝 (φ x₀), y ∈ φ '' U ∧ ψ y = ψ₀ y := by
    intro x₀ hx₀
    let A : E3 ≃L[ℝ] E3 := (fderiv ℝ φ x₀).toContinuousLinearEquivOfDetNeZero (hdet x₀).ne'
    have hA : HasFDerivAt φ (A : E3 →L[ℝ] E3) x₀ := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (hφd x₀).hasFDerivAt
    have hs : HasStrictFDerivAt φ (A : E3 →L[ℝ] E3) x₀ :=
      hφ.contDiffAt.hasStrictFDerivAt' hA (by simp)
    refine ⟨hs.localInverse φ A x₀, hφ.contDiffAt.to_localInverse hA (by simp), ?_⟩
    have hcont : ContinuousAt (hs.localInverse φ A x₀) (φ x₀) :=
      (hφ.contDiffAt.to_localInverse hA (by simp)).continuousAt
    have h1 : ∀ᶠ y in 𝓝 (φ x₀), hs.localInverse φ A x₀ y ∈ U :=
      hcont.preimage_mem_nhds (hU.mem_nhds (by rw [hs.localInverse_apply_image]; exact hx₀))
    filter_upwards [h1, hs.eventually_right_inverse] with y hy1 hy2
    have hyU : y ∈ φ '' U := ⟨_, hy1, hy2⟩
    exact ⟨hyU, hinj (hψU y hyU).1 hy1 ((hψU y hyU).2.trans hy2.symm)⟩
  have hH : ContDiff ℝ ∞ H := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    obtain ⟨s₀, y₀⟩ := p
    by_cases hy : y₀ ∈ φ '' U
    · obtain ⟨x₀, hx₀, rfl⟩ := hy
      obtain ⟨ψ₀, hψ₀, hev⟩ := hloc x₀ hx₀
      have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × E3 => φ (D (p.1, ψ₀ p.2))) (s₀, φ x₀) := by
        have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × E3 => ψ₀ p.2) (s₀, φ x₀) :=
          ContDiffAt.comp (s₀, φ x₀) hψ₀ contDiffAt_snd
        have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × E3 => (p.1, ψ₀ p.2)) (s₀, φ x₀) :=
          contDiffAt_fst.prodMk h2
        exact (hφ.comp hD).contDiffAt.comp (s₀, φ x₀) h3
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hev.prod_inr_nhds s₀] with p hp
      show (if p.2 ∈ φ '' U then φ (D (p.1, ψ p.2)) else p.2) = _
      rw [if_pos hp.1, hp.2]
    · refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hnear y₀ hy).prod_inr_nhds s₀] with p hp
      exact hHout p.1 p.2 hp
  have hH0 : ∀ y, H (0, y) = y := by
    intro y
    show (if y ∈ φ '' U then φ (D (0, ψ y)) else y) = y
    split_ifs with h
    · rw [hD0, (hψU y h).2]
    · rfl
  have hHinj : ∀ s ∈ Icc (0 : ℝ) 1, Injective fun y => H (s, y) := by
    intro s hs y y' h
    have h' : (if y ∈ φ '' U then φ (D (s, ψ y)) else y) =
        if y' ∈ φ '' U then φ (D (s, ψ y')) else y' := h
    by_cases hy : y ∈ φ '' U <;> by_cases hy' : y' ∈ φ '' U
    · rw [if_pos hy, if_pos hy'] at h'
      have h1 := hinj (hDU s hs _ (hψU y hy).1) (hDU s hs _ (hψU y' hy').1) h'
      have h2 : ψ y = ψ y' := hDinj s hs h1
      rw [← (hψU y hy).2, ← (hψU y' hy').2, h2]
    · rw [if_pos hy, if_neg hy'] at h'
      exact absurd ⟨_, hDU s hs _ (hψU y hy).1, h'⟩ hy'
    · rw [if_neg hy, if_pos hy'] at h'
      exact absurd ⟨_, hDU s hs _ (hψU y' hy').1, h'.symm⟩ hy
    · rw [if_neg hy, if_neg hy'] at h'
      exact h'
  have hHd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, Injective (fderiv ℝ (fun z => H (s, z)) y) := by
    intro s hs y₀
    have hHs : Differentiable ℝ fun z => H (s, z) :=
      (hH.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    by_cases hy : y₀ ∈ φ '' U
    · obtain ⟨x₀, hx₀, rfl⟩ := hy
      let A : E3 ≃L[ℝ] E3 := (fderiv ℝ φ x₀).toContinuousLinearEquivOfDetNeZero (hdet x₀).ne'
      have hA : ∀ v, A v = fderiv ℝ φ x₀ v := fun v =>
        ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply _ _ v
      have hDs : Differentiable ℝ fun z => D (s, z) :=
        (hD.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      have e1 : fderiv ℝ ((fun z => H (s, z)) ∘ φ) x₀ =
          (fderiv ℝ (fun z => H (s, z)) (φ x₀)).comp (fderiv ℝ φ x₀) :=
        fderiv_comp x₀ (hHs _) (hφd x₀)
      have e2 : fderiv ℝ (φ ∘ fun z => D (s, z)) x₀ =
          (fderiv ℝ φ (D (s, x₀))).comp (fderiv ℝ (fun z => D (s, z)) x₀) :=
        fderiv_comp x₀ (hφd _) (hDs x₀)
      have e3 : ((fun z => H (s, z)) ∘ φ) =ᶠ[𝓝 x₀] (φ ∘ fun z => D (s, z)) := by
        filter_upwards [hU.mem_nhds hx₀] with x hx
        exact hHin s x hx
      have e4 : fderiv ℝ ((fun z => H (s, z)) ∘ φ) x₀ = fderiv ℝ (φ ∘ fun z => D (s, z)) x₀ :=
        e3.fderiv_eq
      rw [e1, e2] at e4
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      have h1 : (fderiv ℝ φ (D (s, x₀))) (fderiv ℝ (fun z => D (s, z)) x₀ (A.symm w)) = 0 := by
        have := congrArg (fun L : E3 →L[ℝ] E3 => L (A.symm w)) e4
        simp only [ContinuousLinearMap.comp_apply] at this
        rw [← this, ← hA, A.apply_symm_apply, hw]
      have hφinj : Injective (fderiv ℝ φ (D (s, x₀))) := by
        let B : E3 ≃L[ℝ] E3 :=
          (fderiv ℝ φ (D (s, x₀))).toContinuousLinearEquivOfDetNeZero (hdet _).ne'
        have hB : ∀ v, B v = fderiv ℝ φ (D (s, x₀)) v := fun v =>
          ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply _ _ v
        intro v v' hv
        exact B.injective ((hB v).trans (hv.trans (hB v').symm))
      have h2 : fderiv ℝ (fun z => D (s, z)) x₀ (A.symm w) = 0 :=
        hφinj (h1.trans (map_zero (fderiv ℝ φ (D (s, x₀)))).symm)
      have h3 : A.symm w = 0 :=
        hDd s hs x₀ (h2.trans (map_zero (fderiv ℝ (fun z => D (s, z)) x₀)).symm)
      simpa using h3
    · have e1 : (fun z => H (s, z)) =ᶠ[𝓝 y₀] id := by
        filter_upwards [hnear y₀ hy] with y hy'
        exact hHout s y hy'
      rw [e1.fderiv_eq, fderiv_id]
      exact injective_id
  exact ⟨fun y => H (1, y), isSlide_of_family hH hH0 hHinj hHd, fun x hx => hHin 1 x hx⟩

/-! ### The standard chart -/

/-- The norm of a point of the standard ball is at most `6`. -/
theorem norm_le_six_of_mem_standardBall {x : E3} (hx : x ∈ standardBall) : ‖x‖ ≤ 6 := by
  have h1 := cube_subset_closedBall 3 hx
  rw [mem_closedBall, dist_zero_right] at h1
  have h2 : Real.sqrt 3 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

/-- **Standard position of a coordinate ball.**  For every oriented coordinate ball `φ` of `ℝ³`
some slide `J` carries it to the identity chart: `J (φ x) = x` for all `x` of the standard
ball. -/
theorem exists_isSlide_comp_eq {φ : E3 → E3}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ) :
    ∃ J : E3 → E3, IsSlide J ∧ ∀ x ∈ standardBall, J (φ x) = x := by
  have hs : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 hφ.1
  have hdet : ∀ x, 0 < (fderiv ℝ φ x).det :=
    (preserves_iff (hs.differentiable (by simp))).1 hφ.2.1
  have hloc : ∀ x ∈ standardBall, ∃ u ∈ 𝓝 x, InjOn φ u := by
    intro x _
    let A : E3 ≃L[ℝ] E3 := (fderiv ℝ φ x).toContinuousLinearEquivOfDetNeZero (hdet x).ne'
    have hA : HasFDerivAt φ (A : E3 →L[ℝ] E3) x := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (hs.differentiable (by simp) x).hasFDerivAt
    have hst : HasStrictFDerivAt φ (A : E3 →L[ℝ] E3) x :=
      hs.contDiffAt.hasStrictFDerivAt' hA (by simp)
    refine ⟨(hst.toOpenPartialHomeomorph φ).source,
      (hst.toOpenPartialHomeomorph φ).open_source.mem_nhds hst.mem_toOpenPartialHomeomorph_source,
      ?_⟩
    have := (hst.toOpenPartialHomeomorph φ).injOn
    rwa [hst.toOpenPartialHomeomorph_coe] at this
  obtain ⟨U₀, hU₀, hQU₀, hinjU₀⟩ := hφ.2.2.exists_isOpen_superset (isCompact_cube 3)
    (fun x _ => hs.continuous.continuousAt) hloc
  obtain ⟨m, a, b, -, hab, hQa, hbU, hcomp⟩ := exists_gauge_between (ρ := 3) (by norm_num)
    hU₀ hQU₀
  -- the shrinking stage
  obtain ⟨r₀, hr₀, hlin⟩ := exists_isSlide_comp_smul_eq hs (hdet 0)
  have hr : 0 < min r₀ 1 := lt_min hr₀ zero_lt_one
  have hab' : a < (a + b) / 2 := by linarith
  have hb' : (a + b) / 2 < b := by linarith
  obtain ⟨J₁, hJ₁, hJ₁e⟩ := exists_isSlide_conj hs hdet
    (U := {x : E3 | gauge m x < b}) (C := {x : E3 | gauge m x ≤ (a + b) / 2})
    (isOpen_lt (contDiff_gauge m).continuous continuous_const)
    (hcomp.of_isClosed_subset (isClosed_le (contDiff_gauge m).continuous continuous_const)
      fun x hx => le_of_lt (lt_of_le_of_lt hx hb'))
    (fun x hx => lt_of_le_of_lt hx hb') (hinjU₀.mono fun x hx => hbU x (le_of_lt hx))
    (contDiff_shrink m a ((a + b) / 2) (min r₀ 1)) shrink_zero
    (fun s x hx => shrink_of_le_gauge hab' s (le_of_lt (not_le.1 hx)))
    (fun s hs => injective_shrink hab' hr (min_le_right _ _) hs)
    (fun s hs x => injective_fderiv_shrink hab' hr (min_le_right _ _) hs x)
  obtain ⟨J₂, hJ₂, hJ₂e⟩ := hlin (min r₀ 1) hr (min_le_left _ _)
  refine ⟨J₂ ∘ J₁, hJ₂.comp hJ₁, fun x hx => ?_⟩
  have hxa : gauge m x ≤ a := hQa x hx
  show J₂ (J₁ (φ x)) = x
  rw [hJ₁e x (lt_of_le_of_lt hxa hab), shrink_of_gauge_le hab' hxa]
  exact hJ₂e x (norm_le_six_of_mem_standardBall hx)

end Slide

end BallStandard

end Skein
