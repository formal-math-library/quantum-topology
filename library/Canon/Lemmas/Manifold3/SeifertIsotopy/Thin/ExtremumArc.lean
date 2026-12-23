/-
The low arc just above a minimum of the knot.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Chain

/-!
# Arcs next to an extremum of the knot

At a minimum of the knot where the height is regular, one sheet of the band leaves upwards. On it
the height increases inwards and is convex along the edge, so each level just above the minimum
cuts off a half disc: a low arc with a short segment. Just below a maximum there is a high arc.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsBandMap.exists_upward_sheet`
* `Manifold3.SeifertIsotopy.Thin.eventually_hasLowArc_of_isLocalMin`
* `Manifold3.SeifertIsotopy.Thin.IsGeneralPosition.neg`
* `Manifold3.SeifertIsotopy.Thin.eventually_hasLowArc_of_isLocalMax`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- **A half disc of a sublevel.** Where the height increases into the strip and is strictly
convex along the edge at a critical point, the levels just above have short low arcs. -/
theorem eventually_hasLowArc_of_convex {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {e θ₀ p : ℝ}
    (he : |e| = 1) (hp : 0 < p) (hin : 0 < fderiv ℝ g (e, θ₀) (-e, 0))
    (hd : deriv (fun θ => g (e, θ)) θ₀ = 0)
    (hdd : 0 < deriv (deriv fun θ => g (e, θ)) θ₀)
    (hreg : ∀ᶠ t in 𝓝[>] g (e, θ₀), IsRegularLevel g t) :
    ∀ᶠ t in 𝓝[>] g (e, θ₀), HasLowArc g p t := by
  set f := fun θ => g (e, θ)
  set D : ℝ × ℝ → ℝ := fun q => g (e - e * q.1, q.2)
  have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  have hf : ContDiff ℝ ∞ f := hg.comp (contDiff_const.prodMk contDiff_id)
  have hgc : Continuous g := hg.continuous
  have hD : ∀ θ r, HasDerivAt (fun r => D (r, θ)) (fderiv ℝ g (e - e * r, θ) (-e, 0)) r :=
    fun θ r => (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      (((hasDerivAt_id' r).const_mul e |>.const_sub e |>.congr_deriv (by ring)).prodMk
        (hasDerivAt_const r θ))
  have hc₁ : Continuous fun q : ℝ × ℝ => fderiv ℝ g (e - e * q.1, q.2) (-e, 0) :=
    ((hg.continuous_fderiv (by simp)).comp
      ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk
        continuous_snd)).clm_apply
        continuous_const
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hN := ((hc₁.tendsto ((0 : ℝ), θ₀)).eventually (lt_mem_nhds (a := (0 : ℝ))
    (by simpa using hin))).and ((((hf'.continuous_deriv (by simp)).comp continuous_snd).tendsto
      ((0 : ℝ), θ₀)).eventually (lt_mem_nhds (a := (0 : ℝ)) (by simpa [f] using hdd)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hN
  set δ := min (ε / 2) (min (1 / 2) (p / 4))
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδ1 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδp : δ ≤ p / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hbox : ∀ r θ, r ∈ Icc (0 : ℝ) δ → θ ∈ Icc (θ₀ - δ) (θ₀ + δ) →
      0 < fderiv ℝ g (e - e * r, θ) (-e, 0) ∧ 0 < deriv (deriv f) θ := fun r θ hr hθ =>
    hball (y := (r, θ)) (by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩,
        abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩)
  have hrise : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), StrictMonoOn (fun r => D (r, θ)) (Icc 0 δ) :=
    fun θ hθ => strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun r _ => (hD θ r).continuousAt.continuousWithinAt) fun r hr => by
        rw [interior_Icc] at hr
        rw [(hD θ r).deriv]
        exact (hbox r θ (Ioo_subset_Icc_self hr) hθ).1
  have hD0 : ∀ θ, D (0, θ) = f θ := fun θ => by simp [D, f]
  have hθ₀ : θ₀ ∈ Icc (θ₀ - δ) (θ₀ + δ) := ⟨by linarith, by linarith⟩
  have hf'm : StrictMonoOn (deriv f) (Icc (θ₀ - δ) (θ₀ + δ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hf'.continuous.continuousOn fun θ hθ =>
      (hbox 0 θ (left_mem_Icc.2 hδ.le) (interior_subset hθ)).2
  have hanti : StrictAntiOn f (Icc (θ₀ - δ) θ₀) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hf.continuous.continuousOn fun θ hθ => by
      rw [interior_Icc] at hθ
      exact (hf'm ⟨hθ.1.le, by linarith [hθ.2]⟩ hθ₀ hθ.2).trans_eq hd
  have hmono : StrictMonoOn f (Icc θ₀ (θ₀ + δ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuous.continuousOn fun θ hθ => by
      rw [interior_Icc] at hθ
      exact hd.symm.trans_lt (hf'm hθ₀ ⟨by linarith [hθ.1], hθ.2.le⟩ hθ.1)
  have hmin : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), f θ₀ ≤ f θ := fun θ hθ => by
    rcases le_total θ θ₀ with h | h
    · exact hanti.antitoneOn ⟨hθ.1, h⟩ (right_mem_Icc.2 (by linarith)) h
    · exact hmono.monotoneOn (left_mem_Icc.2 (by linarith)) ⟨h, hθ.2⟩ h
  obtain ⟨θm, hθm, htop⟩ := isCompact_Icc.exists_isMinOn (nonempty_of_mem hθ₀)
    (f := fun θ => D (δ, θ))
    (show Continuous fun θ => g (e - e * δ, θ) by fun_prop).continuousOn
  have htop0 : f θ₀ < D (δ, θm) := (hmin θm hθm).trans_lt
    (hD0 θm ▸ hrise θm hθm (left_mem_Icc.2 hδ.le) (right_mem_Icc.2 hδ.le) hδ)
  have hl : f θ₀ < f (θ₀ - δ) :=
    hanti (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  have hr : f θ₀ < f (θ₀ + δ) :=
    hmono (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  filter_upwards [hreg, Ioo_mem_nhdsGT (lt_min htop0 (lt_min hl hr))] with t ht htI
  obtain ⟨ht0, htm⟩ := htI
  obtain ⟨htt, htl, htr⟩ := by simpa only [lt_min_iff] using htm
  obtain ⟨A, hA, hfA⟩ := intermediate_value_Ioo' (by linarith : θ₀ - δ ≤ θ₀)
    hf.continuous.continuousOn ⟨ht0, htl⟩
  obtain ⟨C, hC, hfC⟩ := intermediate_value_Ioo (by linarith : θ₀ ≤ θ₀ + δ)
    hf.continuous.continuousOn ⟨ht0, htr⟩
  -- the part of the level in the box
  have hlevel : ∀ r θ, r ∈ Icc (0 : ℝ) δ → θ ∈ Icc (θ₀ - δ) (θ₀ + δ) → D (r, θ) = t →
      r < δ ∧ θ ∈ Icc A C ∧ (r = 0 → θ = A ∨ θ = C) := by
    intro r θ hr' hθ hrt
    have hle : f θ ≤ t := hrt ▸ hD0 θ ▸
      (hrise θ hθ).monotoneOn (left_mem_Icc.2 hδ.le) hr' hr'.1
    refine ⟨hr'.2.lt_of_ne fun he => ?_, ⟨?_, ?_⟩, fun hr0 => ?_⟩
    · subst he
      exact (htt.trans_le (htop hθ)).ne' hrt
    · by_contra hlt
      rw [not_le] at hlt
      have := hanti ⟨hθ.1, hlt.le.trans hA.2.le⟩ (Ioo_subset_Icc_self hA) hlt
      linarith
    · by_contra hlt
      rw [not_le] at hlt
      have := hmono (Ioo_subset_Icc_self hC) ⟨(hC.1.trans hlt).le, hθ.2⟩ hlt
      linarith
    · subst hr0
      have hft : f θ = t := hD0 θ ▸ hrt
      rcases le_total θ θ₀ with h | h
      · exact Or.inl (hanti.injOn ⟨hθ.1, h⟩ (Ioo_subset_Icc_self hA) (hft.trans hfA.symm))
      · exact Or.inr (hmono.injOn ⟨h, hθ.2⟩ (Ioo_subset_Icc_self hC) (hft.trans hfC.symm))
  have hAC : A < C := hA.2.trans hC.1
  -- the arc from the left end stays in the box
  obtain ⟨w, hw, hwA⟩ := exists_isBandArc ht (p := (e, A)) he hfA
  set N : Set (ℝ × ℝ) := {z | |e * (e - z.1)| < δ ∧ z.2 ∈ Ioo (θ₀ - δ) (θ₀ + δ)}
  set K : Set (ℝ × ℝ) := {z | |e * (e - z.1)| ≤ δ ∧ z.2 ∈ Icc (θ₀ - δ) (θ₀ + δ)}
  have hfst : Continuous fun z : ℝ × ℝ => |e * (e - z.1)| :=
    (continuous_const.mul (continuous_const.sub continuous_fst)).abs
  have hNo : IsOpen N := (isOpen_lt hfst continuous_const).inter
    (isOpen_Ioo.preimage continuous_snd)
  have hKc : IsClosed K := (isClosed_le hfst continuous_const).inter
    (isClosed_Icc.preimage continuous_snd)
  have hKN : ∀ y ∈ Icc (-1 : ℝ) 1, w y ∈ K → w y ∈ N ∧
      (|(w y).1| = 1 → w y = (e, A) ∨ w y = (e, C)) := by
    intro y hy hK
    have hs : e * (e - (w y).1) = 1 - e * (w y).1 := by rw [mul_sub, hee]
    have hx : |(w y).1| ≤ 1 := by
      rcases hy.1.eq_or_lt with rfl | h1
      · exact hw.start.le
      rcases hy.2.eq_or_lt with rfl | h2
      · exact hw.finish.le
      · exact (hw.inside y ⟨h1, h2⟩).le
    have h0 : 0 ≤ e * (e - (w y).1) := by
      rw [hs, sub_nonneg]
      exact (le_abs_self _).trans (by rw [abs_mul, he, one_mul]; exact hx)
    have hback : e - e * (e * (e - (w y).1)) = (w y).1 := by rw [← mul_assoc, hee]; ring
    have hval : D (e * (e - (w y).1), (w y).2) = t := by
      show g (e - e * (e * (e - (w y).1)), (w y).2) = t
      rw [hback]
      exact hw.level y hy
    obtain ⟨h1, h2, h3⟩ :=
      hlevel _ _ ⟨h0, (le_abs_self _).trans hK.1⟩ hK.2 hval
    refine ⟨⟨(abs_of_nonneg h0).trans_lt h1, hA.1.trans_le h2.1, h2.2.trans_lt hC.2⟩,
      fun hedge => ?_⟩
    have hr0 : e * (e - (w y).1) = 0 := by
      rcases (abs_eq zero_le_one).1 (show |e * (w y).1| = 1 by rw [abs_mul, he, hedge, one_mul])
        with h' | h'
      · rw [hs, h', sub_self]
      · rw [hs, h'] at h1
        linarith
    have hwe : (w y).1 = e := by
      rcases mul_eq_zero.1 hr0 with h' | h'
      · rw [h'] at he
        norm_num at he
      · linarith
    rcases h3 hr0 with h' | h'
    exacts [Or.inl (Prod.ext hwe h'), Or.inr (Prod.ext hwe h')]
  have hstart : w (-1) ∈ N := by
    rw [hwA]
    exact ⟨by simp [hδ], hA.1, by linarith [hA.2]⟩
  have hall : w '' Icc (-1) 1 ⊆ N := by
    refine (isPreconnected_Icc.image w
      hw.smooth.continuous.continuousOn).subset_left_of_subset_union
      hNo hKc.isOpen_compl (disjoint_left.2 fun z hz hz' => hz' ⟨hz.1.le,
        Ioo_subset_Icc_self hz.2⟩) ?_ ⟨_, mem_image_of_mem w (left_mem_Icc.2 (by norm_num)), hstart⟩
    rintro _ ⟨y, hy, rfl⟩
    by_cases hK : w y ∈ K
    exacts [Or.inl (hKN y hy hK).1, Or.inr hK]
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hfin : w 1 = (e, C) := by
    have hN1 := hall (mem_image_of_mem w h1)
    refine ((hKN 1 h1 ⟨hN1.1.le, Ioo_subset_Icc_self hN1.2⟩).2 hw.finish).resolve_left fun he' => ?_
    have := (hw.injOn 1 h1 (-1) (left_mem_Icc.2 (by norm_num)) 0 (by simp [he', hwA])).1
    norm_num at this
  refine ⟨e, A, C, w, ⟨hw, hwA, hfin, hAC, fun θ hθ => ?_⟩, by linarith [hA.1, hC.2]⟩
  show f θ < t
  rcases le_total θ θ₀ with h | h
  · exact (hanti (Ioo_subset_Icc_self hA) ⟨(hA.1.trans hθ.1).le, h⟩ hθ.1).trans_eq hfA
  · exact (hmono ⟨h, (hθ.2.trans hC.2).le⟩ (Ioo_subset_Icc_self hC) hθ.2).trans_eq hfC

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M}

/-- Over a critical point of the knot where the height is regular some sheet leaves upwards. -/
theorem IsBandMap.exists_upward_sheet (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (B : IsBandMap γ α a)
    {s : ℝ} (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ s) ≠ 0) (hs : deriv (h ∘ γ) s = 0) :
    ∃ z : ℝ × ℝ, |z.1| = 1 ∧ a z = γ s ∧ 0 < fderiv ℝ (h ∘ a) z (-z.1, 0) := by
  set φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := -(mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ s))
  have hchain : deriv (h ∘ γ) s = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ s) (curveVelocity γ s) := by
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv,
      mfderiv_comp s (hh.mdifferentiableAt (by simp)) (B.knot_smooth.mdifferentiableAt (by simp))]
    rfl
  obtain ⟨z, hz, haz, hlt⟩ := B.spread s φ (neg_ne_zero.2 hreg)
    ((congrArg Neg.neg (hchain.symm.trans hs)).trans neg_zero)
  refine ⟨z, (abs_eq zero_le_one).2 hz, haz, ?_⟩
  have hband : fderiv ℝ (h ∘ a) z (-z.1, 0) =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) (inwardDirection a z) := by
    rw [← mfderiv_eq_fderiv,
      mfderiv_comp z (hh.mdifferentiableAt (by simp)) (B.smooth.mdifferentiableAt (by simp))]
    rfl
  rw [hband, haz]
  exact neg_lt_zero.1 hlt

variable (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (B : IsBandMap γ α a)
  (G : IsGeneralPosition h γ a)
include hh B G

/-- **Just above a minimum of the knot the levels have low arcs.** -/
theorem eventually_hasLowArc_of_isLocalMin {s : ℝ} (hs : IsLocalMin (h ∘ γ) s) :
    ∀ᶠ t in 𝓝[>] h (γ s), HasLowArc (h ∘ a) (α : ℝ)⁻¹ t := by
  have hsm : ContDiff ℝ ∞ (h ∘ γ) := (hh.comp B.knot_smooth).contDiff
  have hα : (0 : ℝ) < α := Nat.cast_pos.2 (by have := B.two_le; omega)
  have hd0 := hs.deriv_eq_zero
  obtain ⟨⟨e, θ⟩, he, hz, hin⟩ := B.exists_upward_sheet hh (G.knot_regular s) hd0
  dsimp only at he
  obtain ⟨μ, hμ⟩ := B.exists_edgeLine ((abs_eq zero_le_one).1 he)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (θ - μ) * α = s + k := by
    refine B.knot_injective s _ ?_
    rw [← hz, ← hμ]
    congr 2
    field_simp
    ring
  have hper : Periodic (h ∘ γ) 1 := B.knot_period.comp h
  have hfun : (fun r => (h ∘ a) (e, r)) = fun r => (h ∘ γ) (α * (r - θ) + s) := funext fun r => by
    show h (a (e, r)) = h (γ _)
    rw [show r = (α : ℝ)⁻¹ * ((r - μ) * α) + μ by field_simp; ring, hμ,
      ← B.knot_period.sub_int_mul_eq k (x := (r - μ) * α)]
    congr 2
    field_simp
    linear_combination hk
  have hline : ∀ r, HasDerivAt (fun r => (α : ℝ) * (r - θ) + s) α r := fun r => by
    simpa using (((hasDerivAt_id r).sub_const θ).const_mul (α : ℝ)).add_const s
  have hd1 : deriv (fun r => (h ∘ a) (e, r)) =
      fun r => deriv (h ∘ γ) (α * (r - θ) + s) * α := funext fun r => by
    rw [hfun]
    exact ((hsm.differentiable (by simp) _).hasDerivAt.comp r (hline r)).deriv
  have hdd : 0 < deriv (deriv (h ∘ γ)) s := by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (G.knot_morse s hd0).symm
    have hmax := isLocalMax_of_deriv_deriv_neg hlt hd0 hsm.continuous.continuousAt
    have hconst : h ∘ γ =ᶠ[𝓝 s] fun _ => (h ∘ γ) s :=
      (hs.and hmax).mono fun r hr => le_antisymm hr.2 hr.1
    rw [hconst.deriv.deriv_eq] at hlt
    simp at hlt
  rw [← hz]
  refine eventually_hasLowArc_of_convex (B.contDiff_height hh).1 he (inv_pos.2 hα) hin ?_ ?_ ?_
  · rw [hd1]
    simp [hd0]
  · have h2 : HasDerivAt (fun r => deriv (h ∘ γ) (α * (r - θ) + s) * α)
        (deriv (deriv (h ∘ γ)) (α * (θ - θ) + s) * α * α) θ :=
      ((((contDiff_infty_iff_deriv.1 hsm).2.differentiable (by simp) _).hasDerivAt.comp θ
        (hline θ))).mul_const _
    rw [hd1, h2.deriv]
    simp only [sub_self, mul_zero, zero_add]
    positivity
  · have hX := (B.finite_eventValues hh G).1
    filter_upwards [nhdsWithin_le_nhds ((hX.sdiff (t :=
      {(h ∘ a) (e, θ)})).isClosed.isOpen_compl.mem_nhds
      fun h' => h'.2 rfl), self_mem_nhdsWithin] with t ht htgt
    exact B.isRegularLevel_of_notMem hh fun htX => ht ⟨htX, ne_of_gt htgt⟩

omit hh B in
/-- General position for the opposite height. -/
theorem IsGeneralPosition.neg : IsGeneralPosition (fun y => -h y) γ a := by
  have hmf := mfderiv_neg_eq_zero_iff (h := h)
  have hγ : ((fun y => -h y) ∘ γ) = -(h ∘ γ) := rfl
  have ha : ((fun y => -h y) ∘ a) = -(h ∘ a) := rfl
  have hdγ : deriv ((fun y => -h y) ∘ γ) = -deriv (h ∘ γ) := funext fun r => deriv.fun_neg
  have hda : fderiv ℝ ((fun y => -h y) ∘ a) = -fderiv ℝ (h ∘ a) := funext fun z => fderiv_neg
  have hcrit : {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -h y) x = 0} =
      {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0} := by
    ext x
    exact hmf x
  have hnot : ∀ x, h x ∉ h '' {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0} →
      -h x ∉ (fun y => -h y) '' {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0} :=
    fun x hx ⟨y, hy, he⟩ => hx ⟨y, hy, neg_injective he⟩
  constructor
  · intro r
    exact mt (hmf _).1 (G.knot_regular r)
  · intro r hr
    rw [hdγ, Pi.neg_apply, neg_eq_zero] at hr
    rw [hdγ, deriv.neg, neg_ne_zero]
    exact G.knot_morse r hr
  · intro z hz hd
    rw [hda, Pi.neg_apply, neg_eq_zero] at hd
    refine ⟨(G.band_morse z hz hd).1, fun u hu => ?_⟩
    obtain ⟨v, hv⟩ := (G.band_morse z hz hd).2 u hu
    exact ⟨v, by rw [hda, fderiv_neg]; simpa using hv⟩
  · intro r hr
    rw [hdγ, Pi.neg_apply, neg_eq_zero] at hr
    rw [hcrit]
    exact hnot _ (G.knot_value r hr)
  · intro z hz hd hne
    rw [hda, Pi.neg_apply, neg_eq_zero] at hd
    rw [hcrit]
    exact hnot _ (G.band_value z hz hd (mt (hmf _).2 hne))
  · intro r q hr hq he
    rw [hdγ, Pi.neg_apply, neg_eq_zero] at hr hq
    exact G.knot_separated r q hr hq (neg_injective he)
  · intro z w hz hw hd hd' hne hne' he
    rw [hda, Pi.neg_apply, neg_eq_zero] at hd hd'
    exact G.band_separated z w hz hw hd hd' (mt (hmf _).2 hne) (mt (hmf _).2 hne')
      (neg_injective he)
  · intro r z hr hz hd hne he
    rw [hdγ, Pi.neg_apply, neg_eq_zero] at hr
    rw [hda, Pi.neg_apply, neg_eq_zero] at hd
    exact G.knot_band_separated r z hr hz hd (mt (hmf _).2 hne) (neg_injective he)

/-- **Just below a maximum of the knot the levels have high arcs.** -/
theorem eventually_hasLowArc_of_isLocalMax {s : ℝ} (hs : IsLocalMax (h ∘ γ) s) :
    ∀ᶠ t in 𝓝[<] h (γ s), HasLowArc (fun z => -(h ∘ a) z) (α : ℝ)⁻¹ (-t) := by
  exact tendsto_neg_nhdsLT.eventually
    (eventually_hasLowArc_of_isLocalMin (h := fun y => -h y) hh.neg B G.neg hs.neg)

end Manifold3.SeifertIsotopy.Thin
