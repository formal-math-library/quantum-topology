/-
Connected oriented one-manifolds with a regular end are lines.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.SmoothFlow

/-!
# One-manifolds with a regular end are lines

Let `s` be a proper function on a connected oriented manifold of dimension one which is regular and
one to one where its absolute value is at least `R`, and let there be such points.  The manifold is
the image of a line `σ : ℝ → M` with `s (σ t) = t` where `|t|` is large.

The line is an integral curve of a positive field along which `s` changes with speed at most one.
Such a field is complete, so its integral curves are onto, and they are not closed since `|s|` would
have a regular maximum.

## Main results

* `Manifold.exists_isMIntegralCurve_of_abs_mfderiv_le`: a field along which a proper function
  changes with speed at most one is complete.
* `Manifold.exists_line_of_regular_end`: the line.
-/

open Set Function Module Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Complete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

/-- A smooth field along which a proper function changes with speed at most one is complete. -/
theorem exists_isMIntegralCurve_of_abs_mfderiv_le {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M))) {s : M → ℝ}
    (hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ s) (hK : ∀ r, IsCompact {x | |s x| ≤ r})
    (hsv : ∀ x, |mvfderiv I s x (v x)| ≤ 1) (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  refine exists_isMIntegralCurve_of_isMIntegralCurveOn (hv.of_le (by simp)) one_pos (fun x => ?_) x
  let χ : ContDiffBump (0 : ℝ) := ⟨|s x| + 1, |s x| + 2, by positivity, by linarith⟩
  obtain ⟨Θ, -, h0, hΘ, -⟩ := exists_contMDiff_flow (v := fun y => χ (s y) • v y)
    (ContMDiff.smul_section (χ.contDiff.contMDiff.comp hs) hv) (hK (|s x| + 2))
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun y hy => by
      rw [χ.zero_of_le_dist (by simpa using (not_le.1 hy).le), zero_smul]
  have hd : ∀ t, HasDerivAt (fun t => s (Θ t x))
      (χ (s (Θ t x)) * mvfderiv I s (Θ t x) (v (Θ t x))) t := fun t => by
    rw [← smul_eq_mul, ← map_smul]
    exact hasDerivAt_comp_of_hasMFDerivAt (hs.mdifferentiableAt (by simp)) (hΘ x t)
  have hle : ∀ t, |s (Θ t x) - s x| ≤ |t| := fun t => by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) (s := univ) (x := 0)
      (y := t) (fun u _ => (hd u).hasDerivWithinAt) (fun u _ => by
        rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
        exact mul_le_one₀ χ.le_one (norm_nonneg _) (hsv _)) convex_univ (mem_univ _) (mem_univ _)
    simpa [h0] using h
  refine ⟨fun t => Θ t x, h0 x, fun t ht => ?_⟩
  have h2 : χ (s (Θ t x)) = 1 := χ.one_of_mem_closedBall <| by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have := abs_sub_abs_le_abs_sub (s (Θ t x)) (s x)
    have := hle t
    have := abs_lt.2 ht
    show _ ≤ |s x| + 1
    linarith
  have h1 : χ (s (Θ t x)) • v (Θ t x) = v (Θ t x) := by rw [h2, one_smul]
  exact h1 ▸ (hΘ x t).hasMFDerivWithinAt

end Complete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {s : M → ℝ} {R : ℝ}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A function on a manifold of dimension one that is regular at a point changes in all directions
there. -/
theorem mvfderiv_apply_ne_zero (hE : finrank ℝ E = 1) {x : M} (h : mvfderiv 𝓘(ℝ, E) s x ≠ 0)
    {u : TangentSpace 𝓘(ℝ, E) x} (hu : u ≠ 0) : mvfderiv 𝓘(ℝ, E) s x u ≠ 0 := fun h0 => by
  refine h (ContinuousLinearMap.ext fun w => ?_)
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, c • u = w := (finrank_eq_one_iff_of_nonzero' u hu).1 hE w
  rw [map_smul, h0, smul_zero, zero_apply]

omit [FiniteDimensional ℝ E] in
/-- A nowhere vanishing field on a manifold of dimension one is rescaled so that a function, regular
where its absolute value is at least `R`, changes along it with speed at most one, and with speed
one where its absolute value is at least `R + 1`. -/
theorem exists_unit_speed_vectorField (hE : finrank ℝ E = 1) {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hv0 : ∀ x, v x ≠ 0) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ s) (hR : 0 < R)
    (hreg : ∀ x, R ≤ |s x| → mvfderiv 𝓘(ℝ, E) s x ≠ 0) :
    ∃ w : (x : M) → TangentSpace 𝓘(ℝ, E) x,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
      (∀ x, w x ≠ 0) ∧ (∀ x, |mvfderiv 𝓘(ℝ, E) s x (w x)| ≤ 1) ∧
      ∀ x, R + 1 ≤ |s x| → |mvfderiv 𝓘(ℝ, E) s x (w x)| = 1 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by linarith⟩
  let g : M → ℝ := fun x => mvfderiv 𝓘(ℝ, E) s x (v x)
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g := fun x => contMDiffAt_mfderiv_apply (hs x) (hv x)
  let q : M → ℝ := fun x => g x ^ 2 + χ (s x)
  have hq0 : ∀ x, 0 < q x := fun x => by
    by_cases hx : |s x| < R + 1
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (χ.pos_of_mem_ball (by simpa using hx))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero
        (mvfderiv_apply_ne_zero hE (hreg x (by linarith)) (hv0 x))) χ.nonneg
  have hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun x => (Real.sqrt (q x))⁻¹ := fun x =>
    ContDiffAt.contMDiffAt (f := fun y : ℝ => (Real.sqrt y)⁻¹)
      ((Real.contDiffAt_sqrt (hq0 x).ne').inv (Real.sqrt_pos.2 (hq0 x)).ne') |>.comp x
      ((hg x).pow 2 |>.add (χ.contDiff.contMDiff.comp hs x))
  have hw : ∀ x, |mvfderiv 𝓘(ℝ, E) s x ((Real.sqrt (q x))⁻¹ • v x)| =
      |g x| / Real.sqrt (q x) := fun x => by
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 (hq0 x))),
      inv_mul_eq_div]
  refine ⟨fun x => (Real.sqrt (q x))⁻¹ • v x, hq.smul_section hv, fun x =>
    smul_ne_zero (inv_pos.2 (Real.sqrt_pos.2 (hq0 x))).ne' (hv0 x), fun x => ?_, fun x hx => ?_⟩
  · rw [hw, div_le_one (Real.sqrt_pos.2 (hq0 x))]
    exact Real.abs_le_sqrt (le_add_of_nonneg_right χ.nonneg)
  · have h1 : q x = g x ^ 2 := by
      show g x ^ 2 + χ (s x) = _
      rw [χ.zero_of_le_dist (by simpa using hx), add_zero]
    rw [hw, h1, Real.sqrt_sq_eq_abs]
    refine div_self fun h0 => (hq0 x).ne' ?_
    rw [h1, abs_eq_zero.1 h0, zero_pow two_ne_zero]

variable [T2Space M] [ConnectedSpace M]

/-- On a connected manifold of dimension one the integral curves of a complete nowhere vanishing
field are onto. -/
theorem surjective_of_forall_exists_isMIntegralCurve (hE : finrank ℝ E = 1) {γ : ℝ → M}
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hγ : IsMIntegralCurve γ v)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hv0 : ∀ x, v x ≠ 0) (hc : ∀ x, ∃ β : ℝ → M, β 0 = x ∧ IsMIntegralCurve β v) :
    Surjective γ := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  -- two integral curves that meet have the same range
  have hm : ∀ {β : ℝ → M}, IsMIntegralCurve β v → ∀ a b, β a = γ b → range β ⊆ range γ := by
    rintro β hβ a b hab _ ⟨t, rfl⟩
    have h := congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv
      (hβ.comp_add a) (hγ.comp_add b) (by simpa using hab)) (t - a)
    simp only [comp_apply, sub_add_cancel] at h
    exact ⟨_, h.symm⟩
  refine range_eq_univ.1 (IsClopen.eq_univ ⟨⟨isOpen_iff_mem_nhds.2 fun y hy => ?_⟩,
    (isOpenMap_of_isMIntegralCurve hE hγ hv hv0).isOpen_range⟩ (range_nonempty γ))
  obtain ⟨β, rfl, hβ⟩ := hc y
  refine mem_of_superset ((isOpenMap_of_isMIntegralCurve hE hβ hv hv0).range_mem_nhds 0) ?_
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  exact hy (hm hβ a b hb.symm ⟨0, rfl⟩)

/-- **A connected oriented manifold of dimension one with a regular end is a line.** -/
theorem exists_line_of_regular_end (hE : finrank ℝ E = 1) (o : Orientation 𝓘(ℝ, E) M)
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ s) (hK : ∀ r, IsCompact {x | |s x| ≤ r}) (hR0 : 0 < R)
    {b : M} (hb : R ≤ |s b|) (hR : ∀ x y, R ≤ |s x| → s x = s y → x = y)
    (hreg : ∀ x, R ≤ |s x| → mvfderiv 𝓘(ℝ, E) s x ≠ 0) :
    ∃ σ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ σ ∧ Bijective σ ∧
      (∀ t, Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) σ t)) ∧ ∃ R', ∀ t, R' ≤ |t| → s (σ t) = t := by
  have : SigmaCompactSpace M := ⟨⟨fun k : ℕ => {x | |s x| ≤ k}, fun _ => hK _,
    eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_ge |s x|)⟩⟩
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨v₀, hv₀, hv₀0⟩ := o.exists_contMDiff_positive_vectorField hE
  obtain ⟨v, hv, hv0, hsv, hsv1⟩ := exists_unit_speed_vectorField hE hv₀ (fun x => by
    obtain ⟨b, hb, -⟩ := hv₀0 x
    exact hb ▸ b.ne_zero 0) hs hR0 hreg
  have hv1 := hv.of_le (m := 1) (by simp)
  have hc := exists_isMIntegralCurve_of_abs_mfderiv_le hv hs hK hsv
  obtain ⟨γ, hγb, hγ⟩ := hc b
  have hγs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ := contMDiff_of_isMIntegralCurve (n := ⊤) hγ hv
  have hsurj := surjective_of_forall_exists_isMIntegralCurve hE hγ hv1 hv0 hc
  -- the speed of `s` along the curve
  let k : ℝ → ℝ := fun t => mvfderiv 𝓘(ℝ, E) s (γ t) (v (γ t))
  have hk : Continuous k := (ContMDiff.continuous (n := ∞) fun x =>
    contMDiffAt_mfderiv_apply (hs x) (hv x)).comp hγ.continuous
  have hu : ∀ t, HasDerivAt (fun t => s (γ t)) (k t) t := fun t =>
    hasDerivAt_comp_of_hasMFDerivAt (hs.mdifferentiableAt (by simp)) (hγ t)
  have hinj : Injective γ := by
    by_contra hni
    obtain ⟨T, hT, hper⟩ := exists_pos_forall_eq_iff_of_isMIntegralCurve hγ hv1 (hv0 _) hni
    have hp : Periodic γ T := fun t => (hper _ _).2 ⟨1, by simp⟩
    obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT.le)
      ((hs.continuous.comp hγ.continuous).pow 2).continuousOn
    have hmax : ∀ u, s (γ u) ^ 2 ≤ s (γ t) ^ 2 := fun u => by
      obtain ⟨w, hw, h⟩ := hp.exists_mem_Ico₀ hT u
      rw [h]
      exact ht (Ico_subset_Icc_self hw)
    have htR : R ≤ |s (γ t)| := hb.trans (hγb ▸ sq_le_sq.1 (hmax 0))
    have h1 := IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall hmax) ((hu t).pow 2)
    have h2 : k t ≠ 0 := mvfderiv_apply_ne_zero hE (hreg _ htR) (hv0 _)
    have h3 : s (γ t) ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at htR
      linarith
    simp [h2, h3] at h1
  have hγ0 : ∀ t, Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) := fun t =>
    (bijective_of_apply_one_ne_zero hE (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) fun h0 =>
      hv0 (γ t) ((mfderiv_apply_one_of_isMIntegralCurve hγ t).symm.trans h0)).1
  have hend : ∀ S : Set ℝ, Convex ℝ S → S.Nonempty → (∀ t ∈ S, R + 1 ≤ |s (γ t)|) →
      ∃ c, (∀ t ∈ S, s (γ t) = t + c) ∨ ∀ t ∈ S, s (γ t) = -t + c := by
    rintro S hS ⟨a, ha⟩ hSR
    have hsq : ∀ t ∈ S, k t ^ 2 = 1 := fun t ht => by
      rw [← sq_abs, show |k t| = 1 from hsv1 _ (hSR t ht), one_pow]
    have hlin : ∀ ε : ℝ, (∀ t ∈ S, k t = ε) → ∀ t ∈ S, s (γ t) = ε * t + (s (γ a) - ε * a) :=
      fun ε hε t ht => by
        have h := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
          (fun t _ => ((hu t).sub ((hasDerivAt_id t).const_mul ε)).hasDerivWithinAt)
          (fun t ht => by simp [hε t ht]) ha ht
        rw [zero_mul, norm_le_zero_iff] at h
        simp only [Pi.sub_apply, id] at h
        linarith
    rcases hS.isPreconnected.eq_or_eq_neg_of_sq_eq hk.continuousOn
      (continuousOn_const (c := (1 : ℝ))) (fun t ht => by simpa using hsq t ht) (by simp)
      with h | h
    · exact ⟨_, .inl fun t ht => by simpa using hlin 1 h t ht⟩
    · exact ⟨_, .inr fun t ht => by simpa using hlin (-1) h t ht⟩
  -- the ends of the curve
  let e : ℝ ≃ₜ M := (Equiv.ofBijective γ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hγ.continuous
    (isOpenMap_of_isMIntegralCurve hE hγ hv1 hv0)
  obtain ⟨T, hT⟩ : ∃ T, ∀ t, T ≤ |t| → R + 1 ≤ |s (γ t)| := by
    obtain ⟨T, hT⟩ := (e.isCompact_preimage.2 (hK (R + 1))).isBounded.subset_closedBall 0
    refine ⟨T + 1, fun t ht => le_of_not_ge fun h => ?_⟩
    have := mem_closedBall_zero_iff.1 (hT (show t ∈ e ⁻¹' {x | |s x| ≤ R + 1} from h))
    rw [Real.norm_eq_abs] at this
    linarith
  wlog hT0 : 0 < T generalizing T
  · exact this (max T 1) (fun t ht => hT t ((le_max_left _ _).trans ht)) (by positivity)
  obtain ⟨c₁, h₁⟩ := hend (Ici T) (convex_Ici T) ⟨T, self_mem_Ici⟩ fun t ht =>
    hT t ((mem_Ici.1 ht).trans (le_abs_self t))
  obtain ⟨c₂, h₂⟩ := hend (Iic (-T)) (convex_Iic (-T)) ⟨-T, self_mem_Iic⟩ fun t ht =>
    hT t ((le_neg_of_le_neg (mem_Iic.1 ht)).trans (neg_le_abs t))
  -- no value is taken at both ends
  have hne : ∀ t₁ t₂, T ≤ t₁ → t₂ ≤ -T → s (γ t₁) ≠ s (γ t₂) := fun t₁ t₂ h1 h2 h3 => by
    have := hT t₁ (h1.trans (le_abs_self _))
    have := hinj (hR _ _ (by linarith) h3)
    linarith
  -- the parameter is changed
  have hcomp : ∀ β : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ β →
      (∀ t, Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β t)) → ∀ (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (t : ℝ),
      Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (β ∘ Φ) t) := by
    intro β hβ hβ0 Φ t
    rw [mfderiv_comp t (hβ.mdifferentiableAt (by simp)) (Φ.contMDiff.mdifferentiableAt (by simp))]
    exact (hβ0 _).comp (Φ.mfderivToContinuousLinearEquiv (by simp) t).injective
  have hfin : ∀ β : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ β → Bijective β →
      (∀ t, Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β t)) → ∀ c₁ c₂,
      (∀ t, T ≤ t → s (β t) = t + c₁) → (∀ t, t ≤ -T → s (β t) = t + c₂) →
      ∃ σ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ σ ∧ Bijective σ ∧
        (∀ t, Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) σ t)) ∧ ∃ R', ∀ t, R' ≤ |t| → s (σ t) = t := by
    intro β hβ hβb hβ0 c₁ c₂ h1 h2
    have h3 := neg_abs_le c₁
    have h4 := le_abs_self c₁
    have h5 := neg_abs_le c₂
    have h6 := le_abs_self c₂
    obtain ⟨Φ, -, -, -, -, hl, hr⟩ := SmoothReparam.exists_diffeomorph_eq_affine
      (a := -(T + |c₁| + |c₂|)) (b := T + |c₁| + |c₂|) (α₀ := 1) (β₀ := c₂) (α₁ := 1) (β₁ := c₁)
      (by linarith) one_pos one_pos (by linarith)
    refine ⟨β ∘ Φ.symm, hβ.comp Φ.symm.contMDiff, hβb.comp Φ.symm.bijective, fun t => ?_,
      T + 2 * |c₁| + 2 * |c₂|, fun t ht => ?_⟩
    · exact hcomp β hβ hβ0 Φ.symm t
    · rcases le_abs.1 ht with h | h
      · rw [comp_apply, hr t (by linarith), div_one, h1 _ (by linarith), sub_add_cancel]
      · rw [comp_apply, hl t (by linarith), div_one, h2 _ (by linarith), sub_add_cancel]
  have h3 := abs_nonneg (c₁ - c₂)
  have h4 := le_abs_self (c₁ - c₂)
  have h5 := neg_abs_le (c₁ - c₂)
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact hfin γ hγs ⟨hinj, hsurj⟩ hγ0 c₁ c₂ h₁ h₂
  · refine absurd ?_ (hne (T + |c₁ - c₂|) (c₂ - c₁ - (T + |c₁ - c₂|)) (by linarith) (by linarith))
    rw [h₁ _ (mem_Ici.2 (by linarith)), h₂ _ (mem_Iic.2 (by linarith))]
    ring
  · refine absurd ?_ (hne (T + |c₁ - c₂|) (c₁ - c₂ - (T + |c₁ - c₂|)) (by linarith) (by linarith))
    rw [h₁ _ (mem_Ici.2 (by linarith)), h₂ _ (mem_Iic.2 (by linarith))]
    ring
  · let Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ := (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph
    refine hfin (γ ∘ Φ) (hγs.comp Φ.contMDiff) (Bijective.comp ⟨hinj, hsurj⟩ Φ.bijective)
      (hcomp γ hγs hγ0 Φ) c₂ c₁ (fun t ht => ?_) fun t ht => ?_
    · exact (h₂ (-t) (mem_Iic.2 (by linarith))).trans (by rw [neg_neg])
    · exact (h₁ (-t) (mem_Ici.2 (by linarith))).trans (by rw [neg_neg])

end Manifold
