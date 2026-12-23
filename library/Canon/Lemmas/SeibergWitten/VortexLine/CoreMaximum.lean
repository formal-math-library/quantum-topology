/-
The maximum principle for an equation whose mass may vanish near closed orbits.
-/
import Canon.Lemmas.Manifold.FrameHodge.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Weitzenbock
import Canon.Lemmas.FurtherProofs.PropertyP.Number.RealLaplacian
import Canon.Lemmas.SeibergWitten.VortexLine.Cutoff
import Canon.Lemmas.SeibergWitten.VortexLine.TubeJets

/-!
# The maximum principle with vortices

On a closed three-manifold with linear tubes about closed orbits we consider the equation
`d* df + m f = g` with a mass `m ≥ 0` that is at least `c ρ²` at distance `R / ρ` from the orbits.
The solutions are bounded by `g / ρ²`, uniformly for large `ρ`: a function of the distance from the
orbits makes up for the mass near them.

## Main results

* `SeibergWitten.VortexLine.exists_abs_le_of_codifferential`: the bound.
-/

open Complex Manifold Metric Set
open FurtherProofs.MonopoleKnot (frameDeriv_frameDeriv_nonpos)
open FurtherProofs.PropertyP (laplacian laplacian_comp continuous_laplacian)
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

section Laplacian

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {f g : Y → ℝ}

/-- The Laplacian of a difference. -/
private theorem laplacian_sub_const_mul (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (c : ℝ) (y : Y) :
    laplacian he (fun y => f y - c * g y) y = laplacian he f y - c * laplacian he g y := by
  have h {f g : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
      (i : Fin 3) : frameDeriv e i (fun y => f y - c * g y) =
        fun y => frameDeriv e i f y - c * frameDeriv e i g y := funext fun y =>
    congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L (e i y))
      ((hf.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt.sub
        ((hg.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt.const_smul c)).mfderiv
  have hi (i : Fin 3) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf
  simp only [laplacian, h hf hg, h (hi _ hf) (hi _ hg), Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The second derivative test. -/
private theorem laplacian_nonpos (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {y : Y} (hy : ∀ x, f x ≤ f y) :
    laplacian he f y ≤ 0 := Finset.sum_nonpos fun i _ => by
  obtain ⟨h1, h2⟩ := frameDeriv_frameDeriv_nonpos (contMDiff_totalSpace_of_isLocalFrameOn he i y)
    (hf y) (Filter.Eventually.of_forall hy)
  rwa [h1, mul_zero, add_zero]

end Laplacian

variable {ι : Type*} {T : ι → LinearTube e}

/-- **A function that grows like the square of the distance** from the orbits. -/
private theorem exists_core [Fintype ι] [T2Space Y] [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius)) :
    ∃ (r : Y → ℝ) (C δ : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r ∧ 0 < C ∧ 0 < δ ∧ (∀ y, 0 ≤ r y) ∧
      (∀ y, ∑ k, frameDeriv e k r y ^ 2 ≤ C * r y) ∧ (∀ y, r y < δ → 1 ≤ laplacian he r y) ∧
      ∀ i d, d ≤ δ → ∀ y ∈ (T i).image d, r y < d ^ 2 := by
  set r : Y → ℝ := glue T (fun _ => 1) fun _ p => ‖p.2‖ ^ 2 with hr
  have hrs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r := contMDiff_glue he hd (fun _ _ _ => rfl)
    (fun _ => (contDiff_norm_sq ℝ).comp contDiff_snd) fun _ _ => contMDiffAt_const
  have h1 (i) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) :
      r (T i p) = 1 - (T i).cutoff p.2 + (T i).cutoff p.2 * ‖p.2‖ ^ 2 := by
    rw [hr, glue_apply hd (fun _ _ => rfl) hp, smul_eq_mul, smul_eq_mul, mul_one]
  have h2 (i) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius / 3) : r (T i p) = ‖p.2‖ ^ 2 := by
    rw [h1 i p (by linarith [(T i).radius_pos]), (T i).cutoff_eq_one hp.le, sub_self, zero_add,
      one_mul]
  have h3 (y) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hy : ∀ i, y ∉ (T i).image d) :
      d ^ 2 ≤ r y := by
    have hd2 : d ^ 2 ≤ 1 := pow_le_one₀ hd0 hd1
    by_cases h : ∃ i, y ∈ (T i).image (T i).radius
    · obtain ⟨i, p, hp, rfl⟩ := h
      have h4 : d ^ 2 ≤ ‖p.2‖ ^ 2 :=
        pow_le_pow_left₀ hd0 (not_lt.1 fun h => hy i ⟨p, h, rfl⟩) 2
      obtain ⟨h5, h6⟩ := (T i).cutoff_mem_Icc p.2
      rw [h1 i p hp]
      nlinarith
    · have h4 : r y = 1 :=
        (glue_eventuallyEq (fun _ _ _ => rfl) fun i hi => h ⟨i, hi⟩).eq_of_nhds
      rwa [h4]
  have h0 (y) : 0 ≤ r y := by
    simpa using h3 y 0 le_rfl zero_le_one fun i ⟨p, hp, _⟩ => (norm_nonneg _).not_gt hp
  obtain ⟨d, hdr, hd0, hd1⟩ : ∃ d : ℝ, (∀ i, d ≤ (T i).radius / 3) ∧ 0 < d ∧ d ≤ 1 :=
    ((Filter.eventually_all.2 fun i => (eventually_le_nhds (div_pos (T i).radius_pos
      three_pos)).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
  have h4 (y) (hy : r y < d ^ 2) : ∃ i p, ‖p.2‖ < (T i).radius / 3 ∧ T i p = y := by
    by_contra h
    refine (h3 y d hd0.le hd1 fun i ⟨p, hp, hpy⟩ => h ⟨i, p, ?_, hpy⟩).not_gt hy
    exact lt_of_lt_of_le hp (hdr i)
  have h5 (i) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius / 3) (k : Fin 3) :
      frameDeriv e k r (T i p) = 2 * ⟪p.2, ((T i).field k p).2⟫ := by
    have h : (fun p => r (T i p)) =ᶠ[𝓝 p] fun p => ‖p.2‖ ^ 2 := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with q hq
        using h2 i q hq
    rw [LinearTube.frameDeriv_apply (hrs.mdifferentiableAt (by simp))
      (by linarith [(T i).radius_pos]), h.fderiv_eq, hasFDerivAt_snd.norm_sq.fderiv]
    simp [mul_add]
  have hrk (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (frameDeriv e k r) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hrs
  have h6 (i) (p : ℝ × ℂ) (hp : p.2 = 0) : 2 ≤ laplacian he r (T i p) := by
    have hp' : ‖p.2‖ < (T i).radius / 3 := by
      rw [hp, norm_zero]
      exact div_pos (T i).radius_pos three_pos
    have h (k : Fin 3) : frameDeriv e k (frameDeriv e k r) (T i p) =
        2 * ‖((T i).field k p).2‖ ^ 2 := by
      have h : (fun p => frameDeriv e k r (T i p)) =ᶠ[𝓝 p]
          fun p => 2 * ⟪p.2, ((T i).field k p).2⟫ := by
        filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp'] with q hq
          using h5 i q hq k
      have hf : DifferentiableAt ℝ (fun p => ((T i).field k p).2) p :=
        ((LinearTube.contDiff_field (T := T i) k).snd.differentiable (by simp)) p
      rw [LinearTube.frameDeriv_apply ((hrk k).mdifferentiableAt (by simp))
        (by linarith [(T i).radius_pos]), h.fderiv_eq,
        fderiv_const_mul (differentiableAt_snd.inner ℝ hf), smul_apply,
        fderiv_inner_apply ℝ differentiableAt_snd hf, hp, inner_zero_left, zero_add, fderiv_snd]
      exact congrArg (2 * ·) (real_inner_self_eq_norm_sq _)
    calc (2 : ℝ) = 2 * ‖((T i).field 1 p).2‖ ^ 2 := by simp [LinearTube.field]
      _ ≤ ∑ k, 2 * ‖((T i).field k p).2‖ ^ 2 :=
        Finset.single_le_sum (f := fun k => 2 * ‖((T i).field k p).2‖ ^ 2)
          (fun k _ => by positivity) (Finset.mem_univ 1)
      _ = _ := Finset.sum_congr rfl fun k _ => by
        rw [h, h5 i p hp', hp, inner_zero_left, mul_zero, mul_zero, add_zero]
  obtain ⟨δ, hδ0, hδ⟩ := ((isClosed_le (continuous_laplacian (he := he) hrs)
    continuous_const).isCompact (s := {y | laplacian he r y ≤ 1})).exists_forall_le'
      hrs.continuous.continuousOn (a := 0) fun y hy => (h0 y).lt_of_ne' fun h => by
        obtain ⟨i, p, hp, rfl⟩ := h4 y (h ▸ by positivity)
        rw [h2 i p hp] at h
        exact absurd ((h6 i p (by simpa using h)).trans hy) (by norm_num)
  choose M hM0 hM using fun i => (T i).exists_norm_iteratedFDeriv_field_le ((T i).radius / 3) 0
  obtain ⟨C, hC⟩ := (isCompact_univ (X := Y)).exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun k _ => (hrk k).continuous.pow 2).continuousOn
  refine ⟨r, 12 * (∑ i, M i) ^ 2 + |C| / d ^ 2 + 1, min d δ, hrs, by positivity, lt_min hd0 hδ0, h0,
    fun y => ?_, fun y hy => ?_, ?_⟩
  · have hry := h0 y
    rcases lt_or_ge (r y) (d ^ 2) with h | h
    · obtain ⟨i, p, hp, rfl⟩ := h4 y h
      have hk (k : Fin 3) : frameDeriv e k r (T i p) ^ 2 ≤ 4 * (∑ i, M i) ^ 2 * r (T i p) := by
        have h7 : ‖((T i).field k p).2‖ ≤ ∑ i, M i :=
          ((norm_snd_le _).trans (by simpa using hM i k 0 le_rfl p hp.le)).trans
            (Finset.single_le_sum (fun i _ => hM0 i) (Finset.mem_univ i))
        have h8 := (abs_real_inner_le_norm p.2 ((T i).field k p).2).trans
          (mul_le_mul_of_nonneg_left h7 (norm_nonneg _))
        rw [h5 i p hp, h2 i p hp]
        nlinarith [sq_le_sq' (abs_le.1 h8).1 (abs_le.1 h8).2]
      calc _ ≤ ∑ _k : Fin 3, 4 * (∑ i, M i) ^ 2 * r (T i p) := Finset.sum_le_sum fun k _ => hk k
        _ = 12 * (∑ i, M i) ^ 2 * r (T i p) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
        _ ≤ _ := by gcongr; linarith [show 0 ≤ |C| / d ^ 2 by positivity]
    · calc _ ≤ |C| := (le_abs_self _).trans ((hC y (mem_univ y)).trans (le_abs_self C))
        _ = |C| / d ^ 2 * d ^ 2 := by field_simp
        _ ≤ |C| / d ^ 2 * r y := by gcongr
        _ ≤ _ := by gcongr; nlinarith [sq_nonneg (∑ i, M i)]
  · exact (not_le.1 fun h => (hδ y h).not_gt (hy.trans_le (min_le_right _ _))).le
  · rintro i d' hd' _ ⟨p, hp, rfl⟩
    have hp' : ‖p.2‖ < d' := hp
    rw [h2 i p (hp'.trans_le (hd'.trans ((min_le_left _ _).trans (hdr i))))]
    exact pow_lt_pow_left₀ hp' (norm_nonneg _) two_ne_zero

variable [Finite ι] [T2Space Y] [CompactSpace Y]

/-- **A supersolution**: a bounded function for which the equation has a large right hand side. -/
private theorem exists_supersolution
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {R c : ℝ} (hR : 0 < R) (hc : 0 < c) : ∃ A κ ρ₀ : ℝ, 0 < κ ∧ 0 < ρ₀ ∧ ∀ ρ, ρ₀ ≤ ρ →
      ∃ u : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧ (∀ y, 0 < u y ∧ u y ≤ A) ∧
        ∀ (y) (m : ℝ), 0 ≤ m → ((∀ i, y ∉ (T i).image (R / ρ)) → c * ρ ^ 2 ≤ m) →
          κ * ρ ^ 2 ≤ m * u y - laplacian he u y := by
  cases nonempty_fintype ι
  obtain ⟨r, C₀, δ, hr, hC₀, hδ, h0, h1, h2, h3⟩ := exists_core he hd
  obtain ⟨C₂, hC₂⟩ := (isCompact_univ (X := Y)).exists_bound_of_continuousOn
    (continuous_laplacian (he := he) hr).continuousOn
  set a := 2 * C₀ * R ^ 2 with ha
  have ha0 : 0 < a := by positivity
  set κ := Real.exp (-(1 / (2 * C₀))) / (2 * a) with hκ
  set A := (κ + (|C₂| + C₀) / a) / c with hA
  have hκ0 : 0 < κ := by positivity
  have hA0 : 0 < A := by positivity
  have hm : 0 < min δ 1 := lt_min hδ one_pos
  refine ⟨A + 1, κ, R / min δ 1, hκ0, by positivity, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := (by positivity : 0 < R / min δ 1).trans_le hρ
  have hRρ : R / ρ ≤ min δ 1 := (div_le_comm₀ hm hρ0).1 hρ
  set s := ρ ^ 2 / a with hs
  have hs0 : 0 < s := by positivity
  set G : ℝ → ℝ := fun t => A + Real.exp (-(s * t)) with hG
  have hGs : ContDiff ℝ ∞ G := by fun_prop
  have hG1 : deriv G = fun t => -s * Real.exp (-(s * t)) := by
    funext t
    have h : HasDerivAt G (Real.exp (-(s * t)) * -(s * 1)) t :=
      (((hasDerivAt_id t).const_mul s).neg.exp).const_add A
    rw [h.deriv]
    ring
  have hG2 (t : ℝ) : deriv (deriv G) t = s ^ 2 * Real.exp (-(s * t)) := by
    have h : HasDerivAt (deriv G) (-s * (Real.exp (-(s * t)) * -(s * 1))) t := by
      rw [hG1]
      exact (((hasDerivAt_id t).const_mul s).neg.exp).const_mul (-s)
    rw [h.deriv]
    ring
  refine ⟨fun y => G (r y), hGs.contMDiff.comp hr, fun y => ⟨by positivity, ?_⟩,
    fun y m hm0 hm => ?_⟩
  · have h4 : Real.exp (-(s * r y)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs0.le (h0 y)))
    exact add_le_add_right h4 A
  · rw [laplacian_comp hr (fun z => hGs.contDiffAt) y, hG2, hG1]
    change _ ≤ m * (A + Real.exp (-(s * r y))) - (_ + -s * Real.exp (-(s * r y)) * _)
    set x := s * r y with hx
    set E := Real.exp (-x) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hx0 : 0 ≤ x := mul_nonneg hs0.le (h0 y)
    have h5 : s ^ 2 * E * ∑ k, frameDeriv e k r y ^ 2 ≤ s * (C₀ * (x * E)) := by
      refine (mul_le_mul_of_nonneg_left (h1 y) (by positivity)).trans_eq ?_
      rw [hx]
      ring
    have hmE : 0 ≤ m * E := by positivity
    by_cases h : ∀ i, y ∉ (T i).image (R / ρ)
    · have h7 : x * E ≤ 1 := by
        rw [hE, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith [Real.add_one_le_exp x]
      have h8 : -|C₂| ≤ E * laplacian he r y := by
        refine (abs_le.1 ?_).1
        rw [abs_mul, abs_of_pos hE0]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2
          hx0))).trans ((hC₂ y (mem_univ y)).trans (le_abs_self _))
      have h9 : κ * ρ ^ 2 + s * (|C₂| + C₀) ≤ m * A := by
        refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hm h) hA0.le)
        rw [hA, hs]
        field_simp
      have h10 := mul_le_mul_of_nonneg_left h8 hs0.le
      have h11 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 hC₀.le) hs0.le
      linarith
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have h7 := h3 i _ (hRρ.trans (min_le_left _ _)) y hi
      have h8 : (R / ρ) ^ 2 ≤ δ := by
        refine (pow_le_of_le_one (by positivity) (hRρ.trans (min_le_right _ _)) two_ne_zero).trans
          (hRρ.trans (min_le_left _ _))
      have h9 : x ≤ 1 / (2 * C₀) := by
        refine (mul_le_mul_of_nonneg_left h7.le hs0.le).trans_eq ?_
        rw [hs, ha]
        field_simp
      have h10 : s * (C₀ * (x * E)) ≤ s * (E / 2) := by
        refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h9 hE0.le) hC₀.le).trans_eq ?_) hs0.le
        field_simp
      have h11 : κ * ρ ^ 2 ≤ s * (E / 2) := by
        refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (Real.exp_le_exp.2 (neg_le_neg h9)) two_pos.le) hs0.le)
        rw [hκ, hs]
        field_simp
      have h12 : s * E ≤ s * E * laplacian he r y :=
        le_mul_of_one_le_right (by positivity) (h2 y (h7.trans_le h8))
      have h13 : 0 ≤ m * A := by positivity
      linarith

/-- **The maximum principle with vortices.**  Solutions of an equation whose mass is large off the
orbits are small, uniformly for large `ρ`. -/
theorem exists_abs_le_of_codifferential
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {R c : ℝ} (hR : 0 < R) (hc : 0 < c) :
    ∃ C ρ₀ : ℝ, 0 < C ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ (m f : Y → ℝ) (B : ℝ), (∀ y, 0 ≤ m y) →
      (∀ y, (∀ i, y ∉ (T i).image (R / ρ)) → c * ρ ^ 2 ≤ m y) → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      (∀ y, |FrameHodge.codifferential he (fun k => frameDeriv e k f) y + m y * f y| ≤ B) →
      ∀ y, |f y| * ρ ^ 2 ≤ C * B := by
  obtain ⟨A, κ, ρ₀, hκ, hρ₀, h⟩ := exists_supersolution he hd hR hc
  refine ⟨(|A| + 1) / κ, ρ₀, by positivity, fun ρ hρ m f B hm0 hm hf hB y => ?_⟩
  obtain ⟨u, hu, hu1, hu2⟩ := h ρ hρ
  have hρ0 : 0 < ρ := hρ₀.trans_le hρ
  have hA : 0 < A := (hu1 y).1.trans_le (hu1 y).2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y)
  have key {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
      (hB : ∀ y, m y * f y - laplacian he f y ≤ B) : f y * (κ * ρ ^ 2) ≤ A * B := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set β := (B + ε / A) / (κ * ρ ^ 2) with hβ
    have hβ0 : 0 ≤ β := by positivity
    have hβ1 : β * (κ * ρ ^ 2) = B + ε / A := div_mul_cancel₀ _ (by positivity)
    have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => f y - β * u y :=
      hf.sub (contMDiff_const.mul hu)
    obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn ⟨y, mem_univ y⟩ hg.continuous.continuousOn
    have h1 : f z - β * u z ≤ 0 := by
      by_contra! h1
      have h2 := laplacian_nonpos (he := he) hg fun x => hz (mem_univ x)
      rw [laplacian_sub_const_mul hf hu] at h2
      have h3 := mul_le_mul_of_nonneg_left (hu2 z (m z) (hm0 z) (hm z)) hβ0
      have h4 := mul_nonneg (hm0 z) h1.le
      have h5 : 0 < ε / A := by positivity
      linarith [hB z]
    have h2 : f y ≤ β * A := by
      have h3 : f y - β * u y ≤ f z - β * u z := hz (mem_univ y)
      have h4 := mul_le_mul_of_nonneg_left (hu1 y).2 hβ0
      linarith
    calc f y * (κ * ρ ^ 2) ≤ β * A * (κ * ρ ^ 2) := by gcongr
      _ = A * B + ε := by
        rw [mul_right_comm, hβ1]
        field_simp
  have hL (y : Y) : FrameHodge.codifferential he (fun k => frameDeriv e k f) y =
      -laplacian he f y := rfl
  have h1 := key hf fun y => by linarith [le_abs_self _ |>.trans (hB y), hL y]
  have h2 := key (f := fun y => f y - 2 * f y) (hf.sub (contMDiff_const.mul hf)) fun y => by
    rw [laplacian_sub_const_mul hf hf]
    linarith [neg_le_abs _ |>.trans (hB y), hL y]
  have h3 : |f y| * (κ * ρ ^ 2) ≤ A * B := by
    rw [← abs_of_pos (show 0 < κ * ρ ^ 2 by positivity), ← abs_mul]
    exact abs_le'.2 ⟨h1, by linarith⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
  nlinarith [le_abs_self A]

end SeibergWitten.VortexLine
