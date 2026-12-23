/-
Germs of self-maps of the closed ball along a compact part of the sphere.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Extending a germ of a self-map of the ball

Let `F` be defined and smooth near a compact part `C` of the unit sphere, inside the closed ball and
up to the sphere, with injective differentials on `C`.  If `F` keeps the sphere and the ball and
fixes the points of `C`, and `C` is not the whole sphere, then `F` agrees near `C` with a
diffeomorphism of the space that keeps the ball and is isotopic to the identity.

An inversion with centre a point of the sphere makes the sphere a hyperplane.  There the map is
extended across the hyperplane by Seeley's theorem, the linear family from the identity to the
extension consists of local diffeomorphisms which keep the two sides, and its germ is followed by
a family of diffeomorphisms.

## Main results

* `Manifold.exists_supportedFamily_halfSpaceGerm`: the extension for a half-space.
* `Manifold.exists_supportedFamily_ballGerm`: the extension for the ball.
-/

open Set Function Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold

section HalfSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map smooth on one side of a hyperplane near a compact set agrees there near the set with a
smooth map. -/
theorem exists_contDiff_eq_near_halfSpace {K W : Set E} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {ℓ : E →L[ℝ] ℝ} {e : E} (he : ℓ e = 1) {a : ℝ} {f : E → E}
    (hf : ContDiffOn ℝ ∞ f (W ∩ {y | a ≤ ℓ y})) :
    ∃ G : E → E, ContDiff ℝ ∞ G ∧ ∀ᶠ y in 𝓝ˢ K, a ≤ ℓ y → G y = f y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨L, hL, hKL, hLW⟩ := exists_compact_between hK hW hKW
  obtain ⟨G, hG, hGf⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓘(ℝ, E))
    (hL.isClosed.inter (isClosed_le continuous_const ℓ.continuous)) (f := f) fun x hx => by
      obtain ⟨g, O, hO, hxO, hg, hgf⟩ :=
        SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds ℓ he hf (hW.mem_nhds (hLW hx.1))
      exact ⟨O, hO.mem_nhds hxO, g, contMDiffOn_iff_contDiffOn.2 hg, fun y hy => hgf y hy.1 hy.2.2⟩
  refine ⟨G, contMDiff_iff_contDiff.1 hG, ?_⟩
  filter_upwards [isOpen_interior.mem_nhdsSet.2 hKL] with y hy hay
    using hGf ⟨interior_subset hy, hay⟩

omit [FiniteDimensional ℝ E] in
/-- A half-space has unique derivatives. -/
theorem uniqueDiffWithinAt_halfSpace {ℓ : E →L[ℝ] ℝ} {e : E} (he : ℓ e = 1) {a : ℝ} {y : E}
    (hy : a ≤ ℓ y) : UniqueDiffWithinAt ℝ {y | a ≤ ℓ y} y := by
  refine uniqueDiffWithinAt_convex ((convex_Ici a).linear_preimage (ℓ : E →ₗ[ℝ] ℝ))
    ⟨y + e, mem_interior.2 ⟨{z | a < ℓ z}, fun z hz => le_of_lt (α := ℝ) hz,
      isOpen_lt continuous_const ℓ.continuous, ?_⟩⟩ (subset_closure hy)
  show a < ℓ (y + e)
  rw [map_add, he]
  linarith

/-- **Extension of a germ at a hyperplane.**  A map `f` smooth near a compact set `K` on one side
of a hyperplane and up to it, which keeps that side and the hyperplane, has injective differentials
on `K`, and fixes the points of the hyperplane near a dense part of `K`, agrees near `K` with the
end of a family of diffeomorphisms keeping the sides. -/
theorem exists_supportedFamily_halfSpaceGerm {K W O : Set E} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {ℓ : E →L[ℝ] ℝ} {e : E} (he : ℓ e = 1) (hle : ‖ℓ‖ * ‖e‖ ≤ 1) {a : ℝ} {f : E → E}
    (hf : ContDiffOn ℝ ∞ f (W ∩ {y | a ≤ ℓ y})) (hline : ∀ y ∈ W, ℓ y = a → ℓ (f y) = a)
    (hside : ∀ y ∈ W, a ≤ ℓ y → a ≤ ℓ (f y))
    (hfix : K ⊆ closure {y | ℓ y = a ∧ ∀ᶠ z in 𝓝 y, ℓ z = a → f z = z})
    (hder : ∀ y ∈ K, Injective (fderivWithin ℝ f {y | a ≤ ℓ y} y)) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily O Θ ∧ KeepsSides ℓ a Θ ∧
      ∀ᶠ y in 𝓝ˢ K, a ≤ ℓ y → Θ 1 y = f y := by
  have hKa : ∀ y ∈ K, ℓ y = a := fun y hy =>
    closure_minimal (fun z hz => hz.1) (isClosed_eq ℓ.continuous continuous_const) (hfix hy)
  obtain ⟨G, hG, hGf⟩ := exists_contDiff_eq_near_halfSpace hK hW hKW he hf
  obtain ⟨N, hN, hKN, hNf⟩ := (eventually_nhdsSet_iff_exists.1 (hGf.and (hW.mem_nhdsSet.2 hKW)))
  have hGd : ∀ y, HasFDerivAt G (fderiv ℝ G y) y := fun y =>
    (hG.differentiable (by simp) y).hasFDerivAt
  have hG' : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  have hlineder : ∀ y v : E, HasDerivAt (fun t : ℝ => G (y + t • v)) (fderiv ℝ G y v) 0 :=
    fun y v => by
      have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
      exact (hGd y).comp_hasDerivAt_of_eq 0 hl (by simp)
  -- on `K` the extension is the identity to first order along the hyperplane
  have hid : ∀ y ∈ K, G y = y ∧ ∀ v, ℓ v = 0 → fderiv ℝ G y v = v := by
    have hcl : IsClosed {y | G y = y ∧ ∀ v, ℓ v = 0 → fderiv ℝ G y v = v} := by
      have h : {y | G y = y ∧ ∀ v, ℓ v = 0 → fderiv ℝ G y v = v} =
          {y | G y = y} ∩ ⋂ v, ⋂ (_ : ℓ v = 0), {y | fderiv ℝ G y v = v} := by
        ext y
        simp
      rw [h]
      exact (isClosed_eq hG.continuous continuous_id).inter (isClosed_iInter fun v =>
        isClosed_iInter fun _ => isClosed_eq (hG'.clm_apply continuous_const) continuous_const)
    intro y hy
    refine closure_minimal ?_ hcl (mem_closure_iff_nhdsWithin_neBot.2 ?_ :
      y ∈ closure (N ∩ {y | ℓ y = a ∧ ∀ᶠ z in 𝓝 y, ℓ z = a → f z = z}))
    · rintro z ⟨hzN, hza, hz⟩
      have hGz : ∀ᶠ x in 𝓝 z, ℓ x = a → G x = x := by
        filter_upwards [hz, hN.mem_nhds hzN] with x hx hxN hxa
        rw [(hNf x hxN).1 hxa.ge, hx hxa]
      refine ⟨hGz.self_of_nhds hza, fun v hv => ?_⟩
      have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      refine (hlineder z v).unique (hl.congr_of_eventuallyEq ?_)
      have hc : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
        simpa using hl.continuousAt.tendsto
      filter_upwards [hc.eventually hGz] with t ht using ht (by simp [hv, hza])
    · have h := mem_closure_iff_nhdsWithin_neBot.1 (hfix hy)
      rwa [inter_comm, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
        (hN.mem_nhds (hKN hy)))]
  -- and across it is positive
  have hinj : ∀ y ∈ K, Injective (fderiv ℝ G y) := fun y hy => by
    have heq : f =ᶠ[𝓝[{y | a ≤ ℓ y}] y] G := by
      filter_upwards [nhdsWithin_le_nhds (hN.mem_nhds (hKN hy)), self_mem_nhdsWithin] with z hz hza
        using ((hNf z hz).1 hza).symm
    have h := hder y hy
    rwa [heq.fderivWithin_eq ((hNf y (hKN hy)).1 (hKa y hy).ge).symm,
      (hGd y).differentiableAt.fderivWithin (uniqueDiffWithinAt_halfSpace he (hKa y hy).ge)] at h
  have hpos : ∀ y ∈ K, 0 < ℓ (fderiv ℝ G y e) := fun y hy => by
    have hd : HasDerivAt (fun t : ℝ => ℓ (G (y + t • e))) (ℓ (fderiv ℝ G y e)) 0 :=
      ℓ.hasFDerivAt.comp_hasDerivAt 0 (hlineder y e)
    refine lt_of_le_of_ne (ge_of_tendsto hd.tendsto_slope_zero_right ?_) fun h0 => ?_
    · have hc : Tendsto (fun t : ℝ => y + t • e) (𝓝[>] 0) (𝓝 y) := by
        have : Continuous fun t : ℝ => y + t • e := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [hc.eventually (hN.mem_nhds (hKN hy)), self_mem_nhdsWithin]
        with t ht (htpos : 0 < t)
      have hya : a ≤ ℓ (y + t • e) := by simp [hKa y hy, he, htpos.le]
      have h1 := hside _ (hNf _ ht).2 hya
      rw [← (hNf _ ht).1 hya] at h1
      simp only [zero_add, zero_smul, add_zero, (hid y hy).1, hKa y hy, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 htpos.le) (sub_nonneg.2 h1)
    · have h1 := hinj y hy ((hid y hy).2 _ h0.symm)
      rw [h1, he] at h0
      exact zero_ne_one h0
  -- near `K` the extension keeps the sides
  have hP : IsOpen (N ∩ {y | 0 < ℓ (fderiv ℝ G y e)}) := hN.inter
    (isOpen_lt continuous_const (ℓ.continuous.comp (hG'.clm_apply continuous_const)))
  obtain ⟨ε, hε, hεP⟩ := hK.exists_thickening_subset_open hP fun y hy => ⟨hKN hy, hpos y hy⟩
  have hsign : ∀ y ∈ thickening (ε / 2) K,
      SignType.sign (ℓ (G y) - a) = SignType.sign (ℓ y - a) := by
    intro y hy
    obtain ⟨k, hk, hyk⟩ := mem_thickening_iff.1 hy
    set τ := ℓ y - a with hτ
    have hτk : |τ| * ‖e‖ < ε / 2 := by
      have h1 : τ = ℓ (y - k) := by rw [map_sub, hKa k hk]
      calc |τ| * ‖e‖ ≤ ‖ℓ‖ * ‖y - k‖ * ‖e‖ := by
            rw [h1, ← Real.norm_eq_abs]
            gcongr
            exact ℓ.le_opNorm _
        _ = ‖ℓ‖ * ‖e‖ * ‖y - k‖ := by ring
        _ ≤ 1 * ‖y - k‖ := by gcongr
        _ < ε / 2 := by rwa [one_mul, ← dist_eq_norm]
    -- the segment from the hyperplane to `y`
    let γ : ℝ → E := fun t => y + (t - τ) • e
    have hγP : ∀ t ∈ uIcc 0 τ, γ t ∈ N ∩ {y | 0 < ℓ (fderiv ℝ G y e)} := fun t ht => by
      refine hεP (mem_thickening_iff.2 ⟨k, hk, ?_⟩)
      have h1 : |t - τ| ≤ |τ| := by
        have := abs_sub_right_of_mem_uIcc ht
        rwa [sub_zero, abs_sub_comm] at this
      calc dist (γ t) k ≤ dist (γ t) y + dist y k := dist_triangle _ _ _
        _ = |t - τ| * ‖e‖ + dist y k := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        _ ≤ |τ| * ‖e‖ + dist y k := by gcongr
        _ < ε / 2 + ε / 2 := add_lt_add hτk hyk
        _ = ε := add_halves ε
    have hd : ∀ t, HasDerivAt (fun t => ℓ (G (γ t))) (ℓ (fderiv ℝ G (γ t) e)) t := fun t => by
      have hl : HasDerivAt γ e t :=
        ((((hasDerivAt_id t).sub_const τ).smul_const e).const_add y).congr_deriv (one_smul _ _)
      exact ℓ.hasFDerivAt.comp_hasDerivAt t ((hGd _).comp_hasDerivAt t hl)
    have hmono : StrictMonoOn (fun t => ℓ (G (γ t))) (uIcc 0 τ) :=
      strictMonoOn_of_deriv_pos (convex_uIcc _ _)
        (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => by
          rw [(hd t).deriv]
          exact (hγP t (interior_subset ht)).2
    have hγ0 : ℓ (G (γ 0)) = a := by
      have h0 : ℓ (γ 0) = a := by simp [γ, he, hτ]
      have h1 := hNf _ (hγP 0 left_mem_uIcc).1
      rw [h1.1 h0.ge, hline _ h1.2 h0]
    have hγτ : γ τ = y := by simp [γ]
    rcases lt_trichotomy τ 0 with h | h | h
    · have := hmono right_mem_uIcc left_mem_uIcc h
      simp only [hγ0, hγτ] at this
      rw [sign_neg h, sign_neg (sub_neg.2 this)]
    · rw [h] at hγτ
      rw [← hγτ, hγ0, h, sub_self]
    · have := hmono left_mem_uIcc right_mem_uIcc h
      simp only [hγ0, hγτ] at this
      rw [sign_pos h, sign_pos (sub_pos.2 this)]
  -- the linear family
  let F : ℝ → E → E := fun s y => y + s • (G y - y)
  have hF : ContDiff ℝ ∞ (uncurry F) := contDiff_snd.add
    (contDiff_fst.smul ((hG.comp contDiff_snd).sub contDiff_snd))
  obtain ⟨Θ, τ, hΘ, hΘs, -, -, hτ1, -, hag⟩ := exists_supportedFamily_extending hK
    isOpen_thickening (self_subset_thickening (half_pos hε) K) (f := F) hF.contDiffOn
    (fun y _ => by simp [F]) hO isOpen_empty (fun s y hy => hy.1.elim)
    (fun s _ x hx y hy h => by simpa [F, (hid x hx).1, (hid y hy).1] using h)
    (fun s hs y hy => by
      have hd : HasFDerivAt (F s) (ContinuousLinearMap.id ℝ E +
          s • (fderiv ℝ G y - ContinuousLinearMap.id ℝ E)) y :=
        (hasFDerivAt_id y).add (((hGd y).sub (hasFDerivAt_id y)).const_smul s)
      rw [hd.fderiv]
      set L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E +
        s • (fderiv ℝ G y - ContinuousLinearMap.id ℝ E) with hL
      have hLv : ∀ v, L v = v + s • (fderiv ℝ G y v - v) := fun v => by simp [hL]
      have hi : Injective L.toLinearMap := by
        refine (injective_iff_map_eq_zero L.toLinearMap).2 fun v hv => ?_
        have hv' : v + s • (fderiv ℝ G y v - v) = 0 := (hLv v).symm.trans hv
        have hv0 : ℓ v = 0 := by
          have h1 : fderiv ℝ G y v = (v - ℓ v • e) + ℓ v • fderiv ℝ G y e := by
            rw [← (hid y hy).2 (v - ℓ v • e) (by simp [he]), ← map_smul, ← map_add, sub_add_cancel]
          have h2 := congrArg ℓ hv'
          rw [h1] at h2
          simp only [map_add, map_smul, map_sub, he, smul_eq_mul, map_zero] at h2
          have h3 : ℓ v * ((1 - s) + s * ℓ (fderiv ℝ G y e)) = 0 := by linear_combination h2
          refine (mul_eq_zero.1 h3).resolve_right (ne_of_gt ?_)
          rcases hs.1.eq_or_lt with h | h
          · rw [← h]
            norm_num
          · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hs.2) (mul_pos h (hpos y hy))
        rwa [(hid y hy).2 v hv0, sub_self, smul_zero, add_zero] at hv'
      exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩)
    fun s _ y hy => Or.inl (by simpa [F, (hid y hy).1] using hKO hy)
  refine ⟨Θ, hΘ, hΘs ℓ a e he hle fun r hr y hy => ?_, ?_⟩
  · have h1 : ℓ (F r y) - a = (1 - r) * (ℓ y - a) + r * (ℓ (G y) - a) := by
      simp only [F, map_add, map_smul, map_sub, smul_eq_mul]
      ring
    rw [← sub_eq_zero, h1, ← sub_eq_zero (a := ℓ y)]
    have h2 := hsign y hy
    rcases lt_trichotomy (ℓ y - a) 0 with h | h | h
    · rw [sign_neg h, sign_eq_neg_one_iff] at h2
      exact iff_of_false (ne_of_lt (convex_Iio (0 : ℝ) h h2 (sub_nonneg.2 hr.2) hr.1
        (sub_add_cancel 1 r))) h.ne
    · rw [h, sign_zero, sign_eq_zero_iff] at h2
      simp [h, h2]
    · rw [sign_pos h, sign_eq_one_iff] at h2
      exact iff_of_false (ne_of_gt (convex_Ioi (0 : ℝ) h h2 (sub_nonneg.2 hr.2) hr.1
        (sub_add_cancel 1 r))) h.ne'
  · filter_upwards [hag, hGf] with y hy hy' hya
    rw [hy, hτ1, ← hy' hya]
    simp [F]

end HalfSpace

section Ball

open EuclideanGeometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : E}

/-- The inversion with centre a point of the unit sphere carries the ball to a half-space. -/
theorem inner_inversion_add_half (hc : ‖c‖ = 1) {x : E} (hx : x ≠ c) :
    -inner ℝ c (inversion c 1 x) - -(1 / 2) = (1 - ‖x‖ ^ 2) / (2 * ‖x - c‖ ^ 2) := by
  have h0 : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  have h1 : ‖x‖ ^ 2 = ‖x - c‖ ^ 2 + 2 * inner ℝ c (x - c) + 1 := by
    have h := norm_add_sq_real (x - c) c
    rw [sub_add_cancel, hc, real_inner_comm] at h
    linarith
  have h2 : inner ℝ c c = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
  rw [h1, inversion, dist_eq_norm, vsub_eq_sub, vadd_eq_add, inner_add_right, inner_smul_right, h2]
  field_simp
  ring

/-- The side of the hyperplane on which the inverted point lies. -/
theorem sign_inversion (hc : ‖c‖ = 1) {x : E} (hx : x ≠ c) :
    SignType.sign ((-innerSL ℝ c) (inversion c 1 x) - -(1 / 2)) = SignType.sign (1 - ‖x‖) := by
  have h0 : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have h1 : (1 - ‖x‖ ^ 2) / (2 * ‖x - c‖ ^ 2) = (1 - ‖x‖) * ((1 + ‖x‖) / (2 * ‖x - c‖ ^ 2)) := by
    field_simp
    ring
  show SignType.sign (-inner ℝ c (inversion c 1 x) - -(1 / 2)) = _
  rw [inner_inversion_add_half hc hx, h1, sign_mul,
    sign_pos (a := (1 + ‖x‖) / (2 * ‖x - c‖ ^ 2)) (by positivity), mul_one]

variable [FiniteDimensional ℝ E]

/-- **Extension of a germ of the ball.** -/
theorem exists_supportedFamily_ballGerm {C U : Set E} (hC : IsCompact C) (hU : IsOpen U)
    (hCU : C ⊆ U) (hc : ‖c‖ = 1) (hcC : c ∉ C) {F : E → E}
    (hF : ContDiffOn ℝ ∞ F (U ∩ closedBall 0 1)) (hsphere : ∀ x ∈ U, ‖x‖ = 1 → ‖F x‖ = 1)
    (hball : ∀ x ∈ U, ‖x‖ ≤ 1 → ‖F x‖ ≤ 1)
    (hfix : C ⊆ closure {x | ‖x‖ = 1 ∧ ∀ᶠ z in 𝓝 x, ‖z‖ = 1 → F z = z})
    (hder : ∀ x ∈ C, Injective (fderivWithin ℝ F (closedBall 0 1) x)) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily {c}ᶜ Θ ∧
      (∀ t x, SignType.sign (1 - ‖Θ t x‖) = SignType.sign (1 - ‖x‖)) ∧
      ∀ᶠ x in 𝓝ˢ C, ‖x‖ ≤ 1 → Θ 1 x = F x := by
  classical
  set I : E → E := inversion c 1 with hI
  have hII : ∀ x, I (I x) = x := inversion_inversion c one_ne_zero
  have hIc : ∀ {x}, I x = c ↔ x = c := fun {x} => inversion_eq_center one_ne_zero
  have hIs : ∀ {x}, x ≠ c → ContDiffAt ℝ ∞ I x := fun hx =>
    contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx
  have hIb : ∀ {x}, x ≠ c → Bijective (fderiv ℝ I x) := fun {x} hx => by
    have hr : (1 / dist x c) ^ 2 ≠ 0 := pow_ne_zero _ (one_div_ne_zero (dist_ne_zero.2 hx))
    rw [(hasFDerivAt_inversion hx).fderiv]
    exact ((LinearEquiv.smulOfNeZero ℝ E _ hr).bijective.comp
      (ℝ ∙ (x - c))ᗮ.reflection.bijective :)
  set ℓ : E →L[ℝ] ℝ := -innerSL ℝ c with hℓ
  have hℓc : ℓ c = -1 := by
    show -inner ℝ c c = (-1 : ℝ)
    rw [real_inner_self_eq_norm_sq, hc, one_pow]
  have hsign : ∀ {y}, y ≠ c → SignType.sign (ℓ y - -(1 / 2)) = SignType.sign (1 - ‖I y‖) :=
    fun {y} hy => by
      have h := sign_inversion hc (mt hIc.1 hy)
      rwa [show inversion c 1 (I y) = y from hII y] at h
  have hline : ∀ {y}, y ≠ c → (ℓ y = -(1 / 2) ↔ ‖I y‖ = 1) := fun {y} hy => by
    rw [← sub_eq_zero, ← sign_eq_zero_iff, hsign hy, sign_eq_zero_iff, sub_eq_zero, eq_comm]
  have hside : ∀ {y}, y ≠ c → (-(1 / 2) ≤ ℓ y ↔ ‖I y‖ ≤ 1) := fun {y} hy => by
    rw [← sub_nonneg, ← sign_nonneg_iff, hsign hy, sign_nonneg_iff, sub_nonneg]
  -- the points of `C` are fixed
  have hC1 : ∀ x ∈ C, ‖x‖ = 1 := fun x hx =>
    closure_minimal (fun z hz => hz.1) (isClosed_eq continuous_norm continuous_const) (hfix hx)
  have hFC : ∀ x ∈ C, F x = x := fun x hx => by
    set D := {x | ‖x‖ = 1 ∧ ∀ᶠ z in 𝓝 x, ‖z‖ = 1 → F z = z}
    have hD : (𝓝[U ∩ D] x).NeBot := by
      rw [inter_comm, nhdsWithin_inter_of_mem'
        (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hCU hx)))]
      exact mem_closure_iff_nhdsWithin_neBot.1 (hfix hx)
    have h1 : Tendsto F (𝓝[U ∩ D] x) (𝓝 (F x)) :=
      (hF.continuousOn x ⟨hCU hx, mem_closedBall_zero_iff.2 (hC1 x hx).le⟩).mono
        fun z hz => ⟨hz.1, mem_closedBall_zero_iff.2 hz.2.1.le⟩
    refine tendsto_nhds_unique h1 ((tendsto_id'.2 nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz using (hz.2.2.self_of_nhds hz.2.1).symm
  obtain ⟨V, hV, hVF⟩ := continuousOn_iff'.1 hF.continuousOn {c}ᶜ isOpen_compl_singleton
  -- the inverted data
  set W : Set E := {c}ᶜ ∩ I ⁻¹' (U ∩ V ∩ {c}ᶜ) with hWdef
  have hIo : ContinuousOn I {c}ᶜ := fun x hx => (hIs hx).continuousAt.continuousWithinAt
  have hW : IsOpen W := hIo.isOpen_inter_preimage isOpen_compl_singleton
    ((hU.inter hV).inter isOpen_compl_singleton)
  have hWF : ∀ y ∈ W, ‖I y‖ ≤ 1 → F (I y) ≠ c := fun y hy h1 =>
    ((Set.ext_iff.1 hVF (I y)).2 ⟨hy.2.1.2, hy.2.1.1, mem_closedBall_zero_iff.2 h1⟩).1
  have hCc : C ⊆ {c}ᶜ := fun x hx h => hcC (h ▸ hx)
  have hK : IsCompact (I '' C) := hC.image_of_continuousOn (hIo.mono hCc)
  have hKW : I '' C ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨mt hIc.1 (hCc hx), ?_⟩
    show I (I x) ∈ U ∩ V ∩ {c}ᶜ
    rw [hII]
    exact ⟨⟨hCU hx, ((Set.ext_iff.1 hVF x).1 ⟨by
      show F x ≠ c
      rw [hFC x hx]
      exact hCc hx, hCU hx, mem_closedBall_zero_iff.2 (hC1 x hx).le⟩).1⟩, hCc hx⟩
  obtain ⟨Θ, hΘ, hΘs, hΘf⟩ := exists_supportedFamily_halfSpaceGerm (O := {c}ᶜ) hK hW hKW
    (ℓ := ℓ) (e := -c) (a := -(1 / 2)) (f := fun y => I (F (I y))) (by rw [map_neg, hℓc, neg_neg])
    (by rw [hℓ, norm_neg, norm_neg, innerSL_apply_norm, hc, one_mul])
    (fun y hy => by
      have h1 : ‖I y‖ ≤ 1 := (hside hy.1.1).1 hy.2
      exact (hIs (hWF y hy.1 h1)).comp_contDiffWithinAt y
        ((hF (I y) ⟨hy.1.2.1.1, mem_closedBall_zero_iff.2 h1⟩).comp y
          (s := W ∩ {y | -(1 / 2) ≤ ℓ y}) (hIs hy.1.1).contDiffWithinAt fun z hz =>
            ⟨hz.1.2.1.1, mem_closedBall_zero_iff.2 ((hside hz.1.1).1 hz.2)⟩))
    (fun y hy hya => by
      have h1 := (hline hy.1).1 hya
      refine (hline (mt hIc.1 (hWF y hy h1.le))).2 ?_
      rw [hII]
      exact hsphere _ hy.2.1.1 h1)
    (fun y hy hya => by
      have h1 := (hside hy.1).1 hya
      refine (hside (mt hIc.1 (hWF y hy h1))).2 ?_
      rw [hII]
      exact hball _ hy.2.1.1 h1)
    (by
      rintro _ ⟨x, hx, rfl⟩
      refine closure_mono ?_ (mem_closure_image (hIs (hCc hx)).continuousAt
        (isOpen_compl_singleton.inter_closure ⟨hCc hx, hfix hx⟩))
      rintro _ ⟨z, ⟨hzc, hz1, hz⟩, rfl⟩
      have hIz : I z ≠ c := mt hIc.1 hzc
      refine ⟨(hline hIz).2 (by rwa [hII]), ?_⟩
      have h1 : ∀ᶠ w in 𝓝 (I z), ‖I w‖ = 1 → F (I w) = I w :=
        (hIs hIz).continuousAt.eventually (by rwa [hII])
      filter_upwards [h1, isOpen_compl_singleton.mem_nhds hIz] with w hw hwc hwa
      rw [hw ((hline hwc).1 hwa), hII])
    (by
      rintro _ ⟨x, hx, rfl⟩
      have hxc := hCc hx
      have hIx : I x ≠ c := mt hIc.1 hxc
      have hxb : x ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.2 (hC1 x hx).le
      have h1 : HasFDerivWithinAt F (fderivWithin ℝ F (closedBall 0 1) x) (closedBall 0 1)
          (I (I x)) := by
        rw [hII]
        exact (((hF x ⟨hCU hx, hxb⟩).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
          (inter_mem (nhdsWithin_le_nhds (hU.mem_nhds (hCU hx)))
            self_mem_nhdsWithin)).hasFDerivWithinAt
      have h2 : HasFDerivAt I (fderiv ℝ I x) (F (I (I x))) := by
        rw [hII, hFC x hx]
        exact ((hIs hxc).differentiableAt (by simp)).hasFDerivAt
      have h3 := h2.comp_hasFDerivWithinAt (I x) (h1.comp (I x) (s := {y | -(1 / 2) ≤ ℓ y})
        ((hIs hIx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt fun y hy =>
          mem_closedBall_zero_iff.2 ((hside (by
            rintro rfl
            rw [mem_ofPred_eq, hℓc] at hy
            norm_num at hy)).1 hy))
      have hya : -(1 / 2) ≤ ℓ (I x) := (hside hIx).2 (by rw [hII]; exact (hC1 x hx).le)
      have h4 := h3.fderivWithin (uniqueDiffWithinAt_halfSpace (e := -c)
        (by rw [map_neg, hℓc, neg_neg]) hya)
      intro v w hvw
      rw [show (fun y => I (F (I y))) = I ∘ F ∘ I from rfl, h4] at hvw
      exact (hIb hIx).1 (hder x hx ((hIb hxc).1 hvw)))
    isOpen_compl_singleton (hKW.trans inter_subset_left)
  obtain ⟨R, hR, hRΘ⟩ := hΘ.exists_conj isOpen_compl_singleton
    (fun x hx => (hIs hx).contDiffWithinAt) (fun x _ y _ h => by rw [← hII x, h, hII])
    fun x hx => hIb hx
  have hRc : IsSupportedFamily {c}ᶜ R := hR.mono (by rintro _ ⟨x, hx, rfl⟩; exact mt hIc.1 hx)
  refine ⟨R, hRc, fun t x => ?_, ?_⟩
  · rcases eq_or_ne x c with rfl | hx
    · rw [hRc.eq_of_notMem t (by simp)]
    · have hIx : I x ≠ c := mt hIc.1 hx
      rw [← hII x, hRΘ t (I x) hIx, hII, ← hsign ((hΘ.mem_iff t (I x)).2 hIx), hΘs t, hsign hIx,
        hII]
  · rw [eventually_nhdsSet_iff_forall] at hΘf ⊢
    intro x hx
    filter_upwards [(hIs (hCc hx)).continuousAt.eventually (hΘf _ (mem_image_of_mem I hx)),
      isOpen_compl_singleton.mem_nhds (hCc hx)] with z hz hzc hz1
    have hIz : I z ≠ c := mt hIc.1 hzc
    have h1 := hRΘ 1 (I z) hIz
    rwa [hz ((hside hIz).2 (by rwa [hII])), hII, hII] at h1

end Ball

end Manifold

end
