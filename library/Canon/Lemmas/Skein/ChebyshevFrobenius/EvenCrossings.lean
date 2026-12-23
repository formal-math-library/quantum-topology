/-
Transverse crossings of a smooth curve with an even diagram of a surface.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Skein.ChebyshevFrobenius.BandCollapse
import Canon.Lemmas.Surface.EvenParity

/-!
# Transverse crossings with an even diagram

An even diagram of a surface (`Surface.IsEvenDiagram`) has an even geometric intersection
number with every topological simple closed curve.  For a smooth multicurve this controls the
honest count of common points with every transverse smooth curve: the count is even.

The proof reads a crossing chart of the two curves against the collapse of the multicurve
(`Skein.KCF.exists_collapse_of_isLoop`): in the chart the multicurve is the first axis, the
imaginary part of the collapse has opposite signs on the two sides of the axis, and the second
curve is the second axis.  So every common point is a crossing, and the number of crossings has
the parity of the geometric intersection number
(`Surface.even_ncard_inter_add_of_geometricIntersection`).

## Main results

* `Skein.KCF.exists_im_pos_and_neg_of_isCrossingChart`: a crossing in a chart is a crossing of
  a fibre of a map to the circle.
* `Skein.KCF.planarAt_iUnion_range`: a smooth multicurve is a line in a chart of the surface at
  each of its points.
* `Skein.KCF.even_sum_ncard_inter_of_isEvenDiagram`: a smooth simple closed curve transverse to
  an even smooth multicurve meets it in an even number of points.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **A crossing in a chart is a crossing of the fibre.**  Let `f` be a map of the surface to
the circle which is `1` along the curve `γ`, and whose imaginary part takes both signs near
the point `γ t₀`.  Let `ψ` be a chart in which `γ` and a second curve `c` are the coordinate
axes near their common point `γ t₀ = c t₁`, and suppose that near this point the chart meets
the fibre of `f` over `1` only along the first axis.  Then the imaginary part of `f` takes both
signs along `c` in every neighbourhood of the common point. -/
theorem exists_im_pos_and_neg_of_isCrossingChart (hE : Module.finrank ℝ E = 2)
    {f : C(S, Circle)} {γ c : ℝ → S} {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ}
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) (hγ : ∀ t, f (γ t) = 1)
    (hloc : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), f (ψ p) = 1 → p.2 = 0)
    (hsign : ∀ U ∈ 𝓝 (γ t₀),
      (∃ x ∈ U, 0 < ((f x : Circle) : ℂ).im) ∧ ∃ x ∈ U, ((f x : Circle) : ℂ).im < 0)
    {U : Set S} (hU : U ∈ 𝓝 (c t₁)) :
    (∃ t, c t ∈ U ∧ 0 < ((f (c t) : Circle) : ℂ).im) ∧
      ∃ t, c t ∈ U ∧ ((f (c t) : Circle) : ℂ).im < 0 := by
  have ha := hψ.pos
  have h0γ : ψ (0, 0) = γ t₀ := by simpa using hψ.map_left 0 (by simpa using ha.le)
  have h0c : ψ (0, 0) = c t₁ := by simpa using hψ.map_right 0 (by simpa using ha.le)
  have hψc : Continuous ψ := hψ.contMDiff.continuous
  have hopen : IsOpenMap ψ := IsLocalDiffeomorph.isOpenMap fun p =>
    isLocalDiffeomorphAt_of_injective_mfderiv hE hψ.contMDiff (hψ.mfderiv_injective p)
  have hgc : Continuous fun p : ℝ × ℝ => ((f (ψ p) : Circle) : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp (f.continuous.comp hψc))
  -- a small disc of the chart
  have hre : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), 0 < ((f (ψ p) : Circle) : ℂ).re := by
    have hc : Continuous fun p : ℝ × ℝ => ((f (ψ p) : Circle) : ℂ).re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp (f.continuous.comp hψc))
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    change 0 < ((f (ψ (0, 0)) : Circle) : ℂ).re
    rw [h0γ, hγ]
    simp
  have hUψ : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ψ p ∈ U := by
    refine hψc.continuousAt.eventually ?_
    change U ∈ 𝓝 (ψ (0, 0))
    rwa [h0c]
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.eventually_nhds_iff_ball.1 (hre.and (hUψ.and hloc))
  set ε := min ε₀ a with hε
  have hε0 : 0 < ε := lt_min hε₀ ha
  have hmemB : ∀ y : ℝ, |y| < ε → ((0, y) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ε := by
    intro y hy
    rw [mem_ball_zero_iff, Prod.norm_def]
    simpa using hy
  have hB : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) ε, 0 < ((f (ψ p) : Circle) : ℂ).re ∧ ψ p ∈ U ∧
      (f (ψ p) = 1 → p.2 = 0) := fun p hp =>
    hball₀ p (Metric.ball_subset_ball (min_le_left _ _) hp)
  -- the zeros of the imaginary part in the disc are the points of the first axis
  have hzero : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) ε, ((f (ψ p) : Circle) : ℂ).im = 0 ↔ p.2 = 0 := by
    intro p hp
    constructor
    · intro him
      refine (hB p hp).2.2 ?_
      have hnorm := Circle.normSq_coe (f (ψ p))
      rw [Complex.normSq_apply, him] at hnorm
      have hre1 : ((f (ψ p) : Circle) : ℂ).re = 1 := by nlinarith [(hB p hp).1]
      exact Circle.ext (Complex.ext (by simpa using hre1) (by simpa using him))
    · intro h2
      have hp1 : |p.1| ≤ a := by
        have h3 : ‖p‖ < ε := mem_ball_zero_iff.1 hp
        have h4 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
        rw [Real.norm_eq_abs] at h4
        linarith [min_le_right ε₀ a]
      have hpe : p = (p.1, 0) := Prod.ext rfl h2
      rw [hpe, hψ.map_left _ hp1, hγ]
      simp
  -- the sign is constant on each of the two half discs
  have key : ∀ T : Set (ℝ × ℝ), IsPreconnected T → T ⊆ Metric.ball (0 : ℝ × ℝ) ε →
      (∀ p ∈ T, p.2 ≠ 0) →
      (∀ p ∈ T, 0 < ((f (ψ p) : Circle) : ℂ).im) ∨ ∀ p ∈ T, ((f (ψ p) : Circle) : ℂ).im < 0 := by
    intro T hT hTB hT0
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨p, hp, hp0⟩, q, hq, hq0⟩ := hcon
    obtain ⟨u, hu, hu0⟩ := hT.intermediate_value hp hq hgc.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hp0, hq0⟩)
    exact hT0 u hu ((hzero u (hTB hu)).1 hu0)
  have hup := key (Metric.ball (0 : ℝ × ℝ) ε ∩ {p | 0 < p.2})
    ((convex_ball (0 : ℝ × ℝ) ε).inter
      (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)).isPreconnected
    inter_subset_left fun p hp => (ne_of_gt hp.2)
  have hlow := key (Metric.ball (0 : ℝ × ℝ) ε ∩ {p | p.2 < 0})
    ((convex_ball (0 : ℝ × ℝ) ε).inter
      (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)).isPreconnected
    inter_subset_left fun p hp => (ne_of_lt hp.2)
  -- both signs occur in the disc
  have hnhds : ψ '' Metric.ball (0 : ℝ × ℝ) ε ∈ 𝓝 (γ t₀) := by
    rw [← h0γ]
    exact hopen.image_mem_nhds (Metric.ball_mem_nhds _ hε0)
  obtain ⟨⟨_, ⟨p₁, hp₁, rfl⟩, hpos⟩, _, ⟨p₂, hp₂, rfl⟩, hneg⟩ := hsign _ hnhds
  -- the two points of the second axis at the height `ε / 2`
  have hy : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε0)]; exact half_lt_self hε0
  have hy' : |-(ε / 2)| < ε := by rw [abs_neg]; exact hy
  have hya : |ε / 2| ≤ a := (hy.trans_le (min_le_right _ _)).le
  have hya' : |-(ε / 2)| ≤ a := (hy'.trans_le (min_le_right _ _)).le
  have hc1 : ψ (0, ε / 2) = c (t₁ + ε / 2) := hψ.map_right _ hya
  have hc2 : ψ (0, -(ε / 2)) = c (t₁ + -(ε / 2)) := hψ.map_right _ hya'
  have hU1 : c (t₁ + ε / 2) ∈ U := hc1 ▸ (hB _ (hmemB _ hy)).2.1
  have hU2 : c (t₁ + -(ε / 2)) ∈ U := hc2 ▸ (hB _ (hmemB _ hy')).2.1
  have hm1 : ((0, ε / 2) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ε ∩ {p | 0 < p.2} :=
    ⟨hmemB _ hy, half_pos hε0⟩
  have hm2 : ((0, -(ε / 2)) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ε ∩ {p | p.2 < 0} :=
    ⟨hmemB _ hy', neg_lt_zero.2 (half_pos hε0)⟩
  -- a point of the disc lies on the axis or in one of the half discs
  have htri : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) ε, p.2 = 0 ∨
      p ∈ Metric.ball (0 : ℝ × ℝ) ε ∩ {p | 0 < p.2} ∨
      p ∈ Metric.ball (0 : ℝ × ℝ) ε ∩ {p | p.2 < 0} := by
    intro p hp
    rcases lt_trichotomy p.2 0 with h | h | h
    · exact Or.inr (Or.inr ⟨hp, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hp, h⟩)
  rcases hup with hup | hup <;> rcases hlow with hlow | hlow
  · exfalso
    rcases htri p₂ hp₂ with h | h | h
    · rw [(hzero p₂ hp₂).2 h] at hneg
      exact lt_irrefl _ hneg
    · exact lt_asymm hneg (hup p₂ h)
    · exact lt_asymm hneg (hlow p₂ h)
  · refine ⟨⟨t₁ + ε / 2, hU1, ?_⟩, t₁ + -(ε / 2), hU2, ?_⟩
    · rw [← hc1]
      exact hup _ hm1
    · rw [← hc2]
      exact hlow _ hm2
  · refine ⟨⟨t₁ + -(ε / 2), hU2, ?_⟩, t₁ + ε / 2, hU1, ?_⟩
    · rw [← hc2]
      exact hlow _ hm2
    · rw [← hc1]
      exact hup _ hm1
  · exfalso
    rcases htri p₁ hp₁ with h | h | h
    · rw [(hzero p₁ hp₁).2 h] at hpos
      exact lt_irrefl _ hpos
    · exact lt_asymm hpos (hup p₁ h)
    · exact lt_asymm hpos (hlow p₁ h)

/-- **A smooth multicurve is locally a line.**  The union of finitely many pairwise disjoint
smooth simple closed curves of an oriented Hausdorff surface is, near each of its points, the
real axis in a chart of the surface with values in the plane. -/
theorem planarAt_iUnion_range [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {n : ℕ} {γ : Fin n → ℝ → S} (hγ : ∀ i, IsLoop I (γ i))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (γ i))) {p : S}
    (hp : p ∈ ⋃ i, range (γ i)) :
    MarkedSurface.PlanarAt (⋃ i, range (γ i)) p {z | z.im = 0} := by
  obtain ⟨i, t₀, rfl⟩ := mem_iUnion.1 hp
  -- a band round the curve `γ i` which misses the other curves
  have hL : IsClosed (⋃ j ∈ {j : Fin n | j ≠ i}, range (γ j)) :=
    (toFinite {j : Fin n | j ≠ i}).isClosed_biUnion fun j _ => (hγ j).isCompact_range.isClosed
  obtain ⟨τ, hτ, hcore, hτL⟩ := Surface.AnnulusExtension.exists_band_of_isLoop hE o (hγ i) hL
    (fun t hmem => by
      obtain ⟨j, hji, hmem'⟩ := mem_iUnion₂.1 hmem
      exact Set.disjoint_left.1 (hdisj hji) hmem' (mem_range_self t))
  have hτc : Continuous τ := (hτ.1 0).continuous
  -- the local inverse of the band at the point
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) I ∞ τ (t₀, 0) :=
    isLocalDiffeomorphAt_of_injective_mfderiv hE (hτ.1 0) (hτ.2.2.1 0 t₀ 0 (by simp))
  have hΦc : ContinuousOn hloc.localInverse hloc.localInverse.source :=
    hloc.localInverse_contMDiffOn.continuousOn
  have hright : ∀ y ∈ hloc.localInverse.source, τ (hloc.localInverse y) = y := fun y hy =>
    hloc.localInverse_right_inv hy
  have hleft : ∀ q ∈ hloc.localInverse.target, hloc.localInverse (τ q) = q := fun q hq =>
    hloc.localInverse_left_inv hq
  have hτsrc : ∀ q ∈ hloc.localInverse.target, τ q ∈ hloc.localInverse.source := by
    intro q hq
    have h1 := hloc.localInverse.toPartialEquiv.map_target hq
    have h2 : hloc.localInverse (hloc.localInverse.toPartialEquiv.symm q) = q :=
      hloc.localInverse.toPartialEquiv.right_inv hq
    have h3 := hright _ h1
    rw [h2] at h3
    rw [h3]
    exact h1
  have hcθ : Continuous fun z : ℂ => ((z.re + t₀, z.im) : ℝ × ℝ) :=
    (Complex.continuous_re.add continuous_const).prodMk Complex.continuous_im
  have hcθ' : Continuous fun q : ℝ × ℝ => (⟨q.1 - t₀, q.2⟩ : ℂ) := by
    have h1 : (fun q : ℝ × ℝ => (⟨q.1 - t₀, q.2⟩ : ℂ)) =
        fun q : ℝ × ℝ => ((q.1 - t₀ : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I := by
      funext q
      apply Complex.ext <;> simp
    rw [h1]
    fun_prop
  have hopen2 : IsOpen {q : ℝ × ℝ | |q.2| < 1} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  -- the chart
  let e : OpenPartialHomeomorph S ℂ :=
    { toFun := fun y => ⟨(hloc.localInverse y).1 - t₀, (hloc.localInverse y).2⟩
      invFun := fun z => τ (z.re + t₀, z.im)
      source := hloc.localInverse.source ∩ hloc.localInverse ⁻¹' {q : ℝ × ℝ | |q.2| < 1}
      target := {z : ℂ | ((z.re + t₀, z.im) : ℝ × ℝ) ∈ hloc.localInverse.target ∧ |z.im| < 1}
      map_source' := by
        intro y hy
        refine ⟨?_, hy.2⟩
        simp only [sub_add_cancel]
        exact hloc.localInverse.toPartialEquiv.map_source hy.1
      map_target' := by
        intro z hz
        refine ⟨hτsrc _ hz.1, ?_⟩
        change |(hloc.localInverse (τ (z.re + t₀, z.im))).2| < 1
        rw [hleft _ hz.1]
        exact hz.2
      left_inv' := by
        intro y hy
        simp only [sub_add_cancel]
        exact hright y hy.1
      right_inv' := by
        intro z hz
        rw [hleft _ hz.1]
        apply Complex.ext <;> simp
      open_source := hΦc.isOpen_inter_preimage hloc.localInverse_open_source hopen2
      open_target := (hloc.localInverse.open_target.preimage hcθ).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
      continuousOn_toFun := by
        have h1 : ContinuousOn (fun y => hloc.localInverse y)
            (hloc.localInverse.source ∩ hloc.localInverse ⁻¹' {q : ℝ × ℝ | |q.2| < 1}) :=
          hΦc.mono inter_subset_left
        exact hcθ'.comp_continuousOn h1
      continuousOn_invFun := (hτc.comp hcθ).continuousOn }
  have hpΦ : hloc.localInverse (γ i t₀) = (t₀, 0) := by
    rw [← hcore t₀]
    exact hleft _ hloc.localInverse_mem_target
  have hpsrc : γ i t₀ ∈ hloc.localInverse.source := by
    rw [← hcore t₀]
    exact hloc.localInverse_mem_source
  refine ⟨e, ⟨hpsrc, ?_⟩, ?_, ?_⟩
  · change |(hloc.localInverse (γ i t₀)).2| < 1
    rw [hpΦ]
    simp
  · change (⟨(hloc.localInverse (γ i t₀)).1 - t₀, (hloc.localInverse (γ i t₀)).2⟩ : ℂ) = 0
    rw [hpΦ]
    apply Complex.ext <;> simp
  · apply Subset.antisymm
    · rintro _ ⟨x, ⟨hxα, hxs⟩, rfl⟩
      refine ⟨?_, e.map_source hxs⟩
      change (hloc.localInverse x).2 = 0
      -- the point lies on the curve `γ i`, at the height `0` of the band
      have hx2 : |(hloc.localInverse x).2| < 1 := hxs.2
      have hxτ : τ ((hloc.localInverse x).1, (hloc.localInverse x).2) = x := hright x hxs.1
      obtain ⟨j, s, hs⟩ := mem_iUnion.1 hxα
      have hji : j = i := by
        by_contra hne
        refine hτL (hloc.localInverse x).1 (hloc.localInverse x).2 hx2.le ?_
        rw [hxτ]
        exact mem_iUnion₂.2 ⟨j, hne, s, hs⟩
      subst hji
      have h1 : τ ((hloc.localInverse x).1, (hloc.localInverse x).2) = τ (s, 0) := by
        rw [hxτ, hcore s, hs]
      exact (hτ.2.2.2.1 0 0 _ _ _ _ hx2.le (by simp) h1).2.1
    · rintro z ⟨hz0, hzt⟩
      have hz0' : z.im = 0 := hz0
      refine ⟨e.symm z, ⟨?_, e.map_target hzt⟩, e.right_inv hzt⟩
      change τ (z.re + t₀, z.im) ∈ ⋃ j, range (γ j)
      rw [hz0', hcore]
      exact mem_iUnion.2 ⟨i, mem_range_self _⟩

/-- **Transverse crossings with an even diagram.**  Let `γ i` be finitely many pairwise disjoint
smooth simple closed curves of an oriented surface whose union is an even diagram, and let `c`
be a smooth simple closed curve which is transverse to each `γ i` wherever they meet.  Then the
total number of common points of `c` with the curves `γ i` is even. -/
theorem even_sum_ncard_inter_of_isEvenDiagram [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {n : ℕ} {γ : Fin n → ℝ → S} (hγ : ∀ i, IsLoop I (γ i))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (γ i)))
    (heven : Surface.IsEvenDiagram (⋃ i, range (γ i))) {c : ℝ → S} (hc : IsLoop I c)
    (htr : ∀ i t t', γ i t = c t' → IsTransverseAt I (γ i) c t t') :
    Even (∑ i, (range (γ i) ∩ range c).ncard) := by
  obtain ⟨f, hone, hsign⟩ := exists_collapse_of_isLoop hE o hγ hdisj
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  -- the curve `c` as an embedded circle
  have hper : Function.Periodic (fun θ : ℝ => c (θ / (2 * Real.pi))) (2 * Real.pi) := by
    intro θ
    change c ((θ + 2 * Real.pi) / (2 * Real.pi)) = c (θ / (2 * Real.pi))
    rw [add_div, div_self hπ]
    exact hc.periodic _
  have hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun θ : ℝ => c (θ / (2 * Real.pi)) :=
    hc.contMDiff.comp (contMDiff_iff_contDiff.2 (contDiff_id.div_const _) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun θ : ℝ => θ / (2 * Real.pi))
  set δ : C(Circle, S) := ⟨Manifold.circleDescent fun θ : ℝ => c (θ / (2 * Real.pi)),
    (Manifold.contMDiff_circleDescent hsm hper).continuous⟩ with hδ
  have hδc : ∀ t, δ (Circle.exp (2 * Real.pi * t)) = c t := by
    intro t
    have h1 := Manifold.circleDescent_exp hper (2 * Real.pi * t)
    simp only [mul_div_cancel_left₀ _ hπ] at h1
    exact h1
  have hδinj : Function.Injective δ := by
    change Function.Injective (Manifold.circleDescent fun θ : ℝ => c (θ / (2 * Real.pi)))
    refine Manifold.injective_circleDescent fun s t hst => ?_
    obtain ⟨k, hk⟩ := hc.eq_add_int _ _ hst
    refine ⟨-k, ?_⟩
    field_simp at hk
    push_cast
    linarith
  have hδr : range δ = range c := by
    change range (Manifold.circleDescent fun θ : ℝ => c (θ / (2 * Real.pi))) = range c
    rw [Manifold.range_circleDescent hper]
    apply Subset.antisymm
    · rintro _ ⟨θ, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨t, rfl⟩
      exact ⟨2 * Real.pi * t, by simp [mul_div_cancel_left₀ _ hπ]⟩
  -- the common points
  have hinter : (⋃ i, range (γ i)) ∩ range δ = ⋃ i, (range (γ i) ∩ range c) := by
    rw [hδr, iUnion_inter]
  have hfin_i : ∀ i, (range (γ i) ∩ range c).Finite := fun i =>
    finite_range_inter_range hE (hγ i) hc (htr i)
  have hfin : ((⋃ i, range (γ i)) ∩ range δ).Finite := by
    rw [hinter]
    exact finite_iUnion hfin_i
  -- every common point is a crossing
  have hcross : ∀ ζ, δ ζ ∈ ⋃ i, range (γ i) → ∀ U ∈ 𝓝 ζ,
      (∃ x ∈ U, 0 < ((f (δ x) : Circle) : ℂ).im) ∧
        ∃ x ∈ U, ((f (δ x) : Circle) : ℂ).im < 0 := by
    intro ζ hζ U hU
    obtain ⟨i, t₀, ht₀⟩ := mem_iUnion.1 hζ
    set t₁ : ℝ := Complex.arg (ζ : ℂ) / (2 * Real.pi) with ht₁
    have hζt : δ ζ = c t₁ := rfl
    have hj : γ i t₀ = c t₁ := ht₀.trans hζt
    obtain ⟨ψ, a₀, ha₀, hψ, hd, hinj, hint, hl, hr⟩ := exists_chart_of_isTransverseAt hE
      (hγ i).contMDiff hc.contMDiff hj ((hγ i).isInteriorPoint _) (htr i _ _ hj)
    obtain ⟨a, hch⟩ := exists_isCrossingChart (hγ i) hc ha₀ hψ hd hinj hint hl hr
    have hγf : ∀ t, f (γ i t) = 1 := fun t => by
      have h1 : γ i t ∈ f ⁻¹' {1} := hone ▸ mem_iUnion.2 ⟨i, mem_range_self t⟩
      exact h1
    have h00 : ψ (0, 0) = γ i t₀ := by simpa using hch.map_left 0 (by simpa using hch.pos.le)
    -- near the crossing the chart meets the other curves nowhere
    have hL : IsClosed (⋃ j ∈ {j : Fin n | j ≠ i}, range (γ j)) :=
      (toFinite {j : Fin n | j ≠ i}).isClosed_biUnion fun j _ => (hγ j).isCompact_range.isClosed
    have h0L : ψ (0, 0) ∉ ⋃ j ∈ {j : Fin n | j ≠ i}, range (γ j) := by
      rw [h00]
      intro hmem
      obtain ⟨j, hji, hmem'⟩ := mem_iUnion₂.1 hmem
      exact Set.disjoint_left.1 (hdisj hji) hmem' (mem_range_self t₀)
    have hev1 : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ψ p ∉ ⋃ j ∈ {j : Fin n | j ≠ i}, range (γ j) :=
      hψ.continuous.continuousAt.eventually (hL.isOpen_compl.mem_nhds h0L)
    have hev2 : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), p ∈ Icc (-a) a ×ˢ Icc (-a) a := by
      refine Filter.mem_of_superset (prod_mem_nhds (Icc_mem_nhds (neg_lt_zero.2 hch.pos) hch.pos)
        (Icc_mem_nhds (neg_lt_zero.2 hch.pos) hch.pos)) fun p hp => hp
    have hloc : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), f (ψ p) = 1 → p.2 = 0 := by
      filter_upwards [hev1, hev2] with p hp1 hp2 hfp
      have hα : ψ p ∈ ⋃ j, range (γ j) := by
        rw [hone]
        exact hfp
      obtain ⟨j, s, hs⟩ := mem_iUnion.1 hα
      have hji : j = i := by
        by_contra hne
        exact hp1 (mem_iUnion₂.2 ⟨j, hne, s, hs⟩)
      subst hji
      obtain ⟨k, hk⟩ := hch.left_mem s (hs ▸ mem_image_of_mem ψ hp2)
      have h1 : γ j s = γ j (t₀ + (s - t₀ - k)) := by
        have h2 := (hγ j).apply_add_intCast (t₀ + (s - t₀ - k)) k
        rw [← h2]
        congr 1
        ring
      have h3 : ψ p = ψ (s - t₀ - k, 0) := by
        rw [hch.map_left _ hk, ← h1, hs]
      rw [hch.injective h3]
    obtain ⟨⟨s₁, hs₁O, hs₁⟩, s₂, hs₂O, hs₂⟩ := exists_im_pos_and_neg_of_isCrossingChart hE hch
      hγf hloc (hsign _ (mem_iUnion.2 ⟨i, mem_range_self t₀⟩))
      (U := (δ '' (interior U)ᶜ)ᶜ) (by
        refine (isOpen_interior.isClosed_compl.isCompact.image
          δ.continuous).isClosed.isOpen_compl.mem_nhds ?_
        rintro ⟨ξ, hξ, hξζ⟩
        rw [← hζt] at hξζ
        exact hξ (hδinj hξζ ▸ mem_interior_iff_mem_nhds.2 hU))
    have hmemU : ∀ s, c s ∈ (δ '' (interior U)ᶜ)ᶜ → Circle.exp (2 * Real.pi * s) ∈ U := by
      intro s hs
      by_contra hnot
      exact hs ⟨_, fun h => hnot (interior_subset h), hδc s⟩
    refine ⟨⟨_, hmemU s₁ hs₁O, ?_⟩, _, hmemU s₂ hs₂O, ?_⟩
    · rwa [hδc]
    · rwa [hδc]
  -- the parity of the geometric intersection number
  obtain ⟨m, hm, hgi⟩ := heven.2 (range δ)
    ⟨δ, (δ.continuous.isClosedEmbedding hδinj).isEmbedding, rfl⟩
  have hpar := Surface.even_ncard_inter_add_of_geometricIntersection
    (fun p hp => planarAt_iUnion_range hE o hγ hdisj hp) hone hsign hδinj hfin hcross hgi
  have hcount : ((⋃ i, range (γ i)) ∩ range δ).ncard = ∑ i, (range (γ i) ∩ range c).ncard := by
    rw [hinter, ncard_iUnion_of_finite hfin_i, finsum_eq_sum_of_fintype]
    intro i j hij
    exact (hdisj hij).mono inter_subset_left inter_subset_left
  rw [← hcount]
  exact (Nat.even_add.1 hpar).2 hm

end Skein.KCF
