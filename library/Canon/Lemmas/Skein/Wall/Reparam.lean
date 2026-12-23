/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.BoundaryTangle
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.BandPatching
import Canon.Lemmas.Skein.BandTransition
import Canon.Lemmas.Skein.HelixBand
import Canon.Lemmas.Skein.Wall.StripSlice
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Two parametrisations of one band: the change of parameters

A band of a tangle is a subset of the manifold, and it is swept out by many maps.  This file
compares two of them on the whole band, for the two kinds of bands.

* A rectangle: if the image of the rectangle `[0, 1] × [-1, 1]` under `f` lies in its image under
  an embedding `f'` with injective differential, then `f = f' ∘ ψ` on the rectangle for a map
  `ψ` of the rectangle into itself which is smooth on the rectangle, up to its boundary
  (`Skein.exists_contDiffOn_rect_transition`).
* An annulus: if the `i`-th band of a family `b` lies in the `i'`-th band of a family `b'`, then
  `b i = b' i' ∘ Φ` on the strip `ℝ × [-1, 1]` for a smooth map `Φ` of the plane which commutes
  with the translations of the first variable up to an integer
  (`Skein.IsBandFamily.exists_contDiff_transition`).

The maps of a rectangle are smooth on the closed rectangle only.  The change of parameters is,
near each point, the composition of `f`, a chart, a linear projection and a local inverse of the
second map read in the chart and projected; this local inverse comes from the inverse function
theorem after the projected map has been extended from the rectangle to the plane by Seeley's
theorem (`Skein.exists_contMDiffAt_leftInverse`).  For an annulus the change of parameters is
first lifted continuously from the annulus to the strip, the plane being simply connected; it is
smooth on the closed strip, is extended to the plane by Seeley's theorem, and is then made
equivariant off the strip.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### A local left inverse of an immersed rectangle -/

/-- The rectangle `[0, 1] × [-1, 1]` is compact. -/
theorem isCompact_bandRect : IsCompact bandRect :=
  isCompact_Icc.prod isCompact_Icc

/-- **A local left inverse.**  A map of the rectangle `[0, 1] × [-1, 1]` into a manifold which is
smooth on the rectangle and whose differential within the rectangle is injective at the point
`q₀` has a left inverse near `q₀`, defined on the manifold and smooth at the image of `q₀`. -/
theorem exists_contMDiffAt_leftInverse {f : ℝ × ℝ → M}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f bandRect) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ bandRect)
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f bandRect q₀)) :
    ∃ h : M → ℝ × ℝ, ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ h (f q₀) ∧
      ∀ᶠ q in 𝓝[bandRect] q₀, h (f q) = q := by
  set χ := extChartAt I (f q₀) with hχ
  have hsrc : f q₀ ∈ χ.source := mem_extChartAt_source (I := I) (f q₀)
  obtain ⟨O, hO, hOeq, hg⟩ := KRel.exists_isOpen_contDiffOn_extChartAt_comp hf (f q₀)
  have hq₀O : q₀ ∈ bandRect ∩ O := hOeq ▸ ⟨hq₀, hsrc⟩
  have hud := uniqueDiffOn_bandRect q₀ hq₀
  -- the derivative within the rectangle of the map read in the chart, and a left inverse of it
  have hDinj : Function.Injective (fderivWithin ℝ (χ ∘ f) bandRect q₀) :=
    (KRel.injective_mfderivWithin_iff_fderivWithin_extChartAt_comp uniqueDiffOn_bandRect hf
      (f q₀) hq₀ hsrc).1 hinj
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_leftInverse _ hDinj
  have hcd : DifferentiableWithinAt ℝ (χ ∘ f) bandRect q₀ :=
    ((hg q₀ hq₀O).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (hO.mem_nhds hq₀O.2))
  -- the projected map, cut off near `q₀`, is smooth on the rectangle
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO q₀ hq₀O.2
  let ρ : ContDiffBump q₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  set g : ℝ × ℝ → ℝ × ℝ := fun q => ρ q • L (χ (f q)) with hgdef
  have hgs : ContDiffOn ℝ ∞ g bandRect := by
    refine contDiffOn_of_locally_contDiffOn fun q _ => ?_
    by_cases hqb : q ∈ Metric.ball q₀ δ
    · refine ⟨Metric.ball q₀ δ, Metric.isOpen_ball, hqb, ?_⟩
      have h1 : ContDiffOn ℝ ∞ (fun q => L (χ (f q))) (bandRect ∩ Metric.ball q₀ δ) :=
        L.contDiff.comp_contDiffOn (hg.mono fun x hx => ⟨hx.1, hball hx.2⟩)
      exact ρ.contDiff.contDiffOn.smul h1
    · refine ⟨(Metric.closedBall q₀ (δ / 2))ᶜ, Metric.isClosed_closedBall.isOpen_compl,
        fun hq' => hqb (Metric.closedBall_subset_ball (by linarith) hq'), ?_⟩
      refine (contDiffOn_const (c := (0 : ℝ × ℝ))).congr fun x hx => ?_
      have hx' : δ / 2 ≤ dist x q₀ := by
        have := hx.2
        rw [mem_compl_iff, Metric.mem_closedBall, not_le] at this
        exact this.le
      have h0 : ρ x = 0 := ρ.zero_of_le_dist hx'
      simp only [hgdef, h0, zero_smul]
  obtain ⟨G, hG, hGg⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn g hgs
  have hnear : ∀ᶠ q in 𝓝[bandRect] q₀, G q = L (χ (f q)) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds q₀ (by positivity : 0 < δ / 4))]
      with q hq hqb
    rw [hGg q hq]
    have h1 : ρ q = 1 := ρ.one_of_mem_closedBall hqb
    simp only [hgdef, h1, one_smul]
  have hG0 : G q₀ = L (χ (f q₀)) := hnear.self_of_nhdsWithin hq₀
  -- the derivative of the extension at `q₀` is the identity
  have hGat : ContDiffAt ℝ ∞ G q₀ := hG.contDiffAt
  have hGd : HasFDerivAt G
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) q₀ := by
    have hGdiff : DifferentiableAt ℝ G q₀ := hGat.differentiableAt (by simp)
    have h1 : fderivWithin ℝ G bandRect q₀ = fderiv ℝ G q₀ := hGdiff.fderivWithin hud
    have h2 : fderivWithin ℝ G bandRect q₀ = fderivWithin ℝ (fun q => L (χ (f q))) bandRect q₀ :=
      Filter.EventuallyEq.fderivWithin_eq
        (show G =ᶠ[𝓝[bandRect] q₀] fun q => L (χ (f q)) from hnear) hG0
    have h3 : HasFDerivWithinAt (fun q => L (χ (f q)))
        (L.comp (fderivWithin ℝ (χ ∘ f) bandRect q₀)) bandRect q₀ :=
      L.hasFDerivAt.comp_hasFDerivWithinAt q₀ hcd.hasFDerivWithinAt
    have h4 : L.comp (fderivWithin ℝ (χ ∘ f) bandRect q₀) =
        ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
      ext <;> simp [hL]
    rw [← h4, ← h3.fderivWithin hud, ← h2, h1]
    exact hGdiff.hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set hloc := hGat.localInverse hGd hn with hhloc
  have hleft : ∀ᶠ q in 𝓝 q₀, hloc (G q) = q :=
    (hGat.hasStrictFDerivAt' hGd hn).eventually_left_inverse
  have hhs : ContDiffAt ℝ ∞ hloc (G q₀) := hGat.to_localInverse hGd hn
  refine ⟨fun x => hloc (L (χ x)), ?_, ?_⟩
  · have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ χ (f q₀) := contMDiffAt_extChartAt
    have h2 : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ (fun x => L (χ x)) (f q₀) :=
      L.contDiff.contMDiff.contMDiffAt.comp (f q₀) h1
    rw [hG0] at hhs
    exact hhs.contMDiffAt.comp (f q₀) h2
  · filter_upwards [hnear, nhdsWithin_le_nhds hleft] with q h1 h2
    show hloc (L (χ (f q))) = q
    rw [← h1]
    exact h2

/-! ### Two parametrisations of a rectangle -/

/-- **The change of parameters of a rectangle.**  Let `f` and `f'` be maps of the rectangle
`[0, 1] × [-1, 1]` into a Hausdorff manifold, smooth on the rectangle, `f'` injective with
injective differential.  If the image of `f` lies in the image of `f'`, then `f = f' ∘ ψ` on the
rectangle for a map `ψ` of the rectangle into itself which is smooth on the rectangle. -/
theorem exists_contDiffOn_rect_transition [T2Space M] {f f' : ℝ × ℝ → M}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f bandRect)
    (hf' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f' bandRect) (hinj : InjOn f' bandRect)
    (hd : ∀ q ∈ bandRect, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f' bandRect q))
    (himg : f '' bandRect ⊆ f' '' bandRect) :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ ψ bandRect ∧ MapsTo ψ bandRect bandRect ∧
      ∀ p ∈ bandRect, f' (ψ p) = f p := by
  have hex : ∀ p ∈ bandRect, ∃ q, q ∈ bandRect ∧ f' q = f p := fun p hp =>
    himg ⟨p, hp, rfl⟩
  choose! ψ hψmem hψ using hex
  -- the change of parameters is continuous: `f'` is a closed embedding of the rectangle
  have hcont : ContinuousOn ψ bandRect := by
    have : CompactSpace bandRect := isCompact_iff_compactSpace.1 isCompact_bandRect
    have hemb : IsClosedEmbedding (bandRect.domRestrict f') :=
      (continuousOn_iff_continuous_domRestrict.1 hf'.continuousOn).isClosedEmbedding
        (injOn_iff_injective.1 hinj)
    rw [continuousOn_iff_continuous_domRestrict]
    let ψ' : bandRect → bandRect := fun p => ⟨ψ p, hψmem p p.2⟩
    have hψ' : Continuous ψ' := by
      rw [hemb.isEmbedding.continuous_iff]
      have : bandRect.domRestrict f' ∘ ψ' = bandRect.domRestrict f := funext fun p => hψ p p.2
      rw [this]
      exact continuousOn_iff_continuous_domRestrict.1 hf.continuousOn
    exact continuous_subtype_val.comp hψ'
  refine ⟨ψ, fun p₀ hp₀ => ?_, hψmem, hψ⟩
  obtain ⟨h, hh, hleft⟩ :=
    exists_contMDiffAt_leftInverse hf' (hψmem p₀ hp₀) (hd _ (hψmem p₀ hp₀))
  have htend : Tendsto ψ (𝓝[bandRect] p₀) (𝓝[bandRect] (ψ p₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hcont p₀ hp₀)
      (eventually_mem_nhdsWithin.mono hψmem)
  have hev : ∀ᶠ p in 𝓝[bandRect] p₀, ψ p = h (f p) := by
    filter_upwards [htend.eventually hleft, self_mem_nhdsWithin] with p hp hpm
    rw [← hψ p hpm]
    exact hp.symm
  have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (h ∘ f) bandRect p₀ := by
    refine ContMDiffAt.comp_contMDiffWithinAt p₀ ?_ (hf p₀ hp₀)
    rw [← hψ p₀ hp₀]
    exact hh
  exact (contMDiffWithinAt_iff_contDiffWithinAt.1 h1).congr_of_eventuallyEq hev
    (hev.self_of_nhdsWithin hp₀)

/-! ### Two parametrisations of an annulus -/

/-- A continuous real function with integer values on a preconnected set is constant. -/
theorem eq_of_continuousOn_of_forall_exists_intCast {Y : Type*} [TopologicalSpace Y] {s : Set Y}
    (hs : IsPreconnected s) {d : Y → ℝ} (hd : ContinuousOn d s)
    (hint : ∀ x ∈ s, ∃ k : ℤ, d x = k) {x y : Y} (hx : x ∈ s) (hy : y ∈ s) : d x = d y := by
  have key : ∀ x ∈ s, ∀ y ∈ s, ¬ d x < d y := by
    intro x hx y hy hlt
    obtain ⟨kx, hkx⟩ := hint x hx
    obtain ⟨ky, hky⟩ := hint y hy
    have h1 : kx + 1 ≤ ky := by
      have : (kx : ℝ) < ky := by rwa [hkx, hky] at hlt
      exact Int.add_one_le_iff.2 (by exact_mod_cast this)
    have h2 : d x + 1 ≤ d y := by
      rw [hkx, hky]
      exact_mod_cast h1
    obtain ⟨z, hz, hzv⟩ := hs.intermediate_value₂ hx hy hd
      (continuousOn_const (c := d x + 1 / 2)) (by linarith) (by linarith)
    obtain ⟨kz, hkz⟩ := hint z hz
    rw [hkz, hkx] at hzv
    have h3 : (2 * kz : ℝ) = 2 * kx + 1 := by linarith
    have h4 : 2 * kz = 2 * kx + 1 := by exact_mod_cast h3
    omega
  exact le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))

variable {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

omit [IsManifold I ∞ M] in
/-- **The change of parameters of an annulus, continuously.**  If the `i`-th band of a family
`b` lies in the `i'`-th band of a family `b'`, there is a continuous map `φ` of the plane which
sends the strip `ℝ × [-1, 1]` into itself and satisfies `b' i' (φ p) = b i p` there: the second
band is an embedded annulus, and the first one, read in it, lifts from the annulus to the
strip. -/
theorem IsBandFamily.exists_continuous_transition [T2Space M] (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i ⊆ band b' i') :
    ∃ φ : ℝ × ℝ → ℝ × ℝ, Continuous φ ∧
      ∀ s t, |t| ≤ 1 → |(φ (s, t)).2| ≤ 1 ∧ b' i' (φ (s, t)) = b i (s, t) := by
  -- the transversal variable is clamped to `[-1, 1]`
  let cl : ℝ → Icc (-1 : ℝ) 1 := fun t =>
    ⟨max (-1) (min 1 t), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcl : Continuous cl :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hcl1 : ∀ t : ℝ, |t| ≤ 1 → (cl t : ℝ) = t := fun t ht => by
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    show max (-1) (min 1 t) = t
    rw [min_eq_right h2, max_eq_right h1]
  -- the first band read in the second annulus
  have hemb : IsClosedEmbedding (hb'.annulus i') :=
    (hb'.annulus i').continuous.isClosedEmbedding (hb'.annulus_injective i')
  have hex : ∀ p : ℝ × ℝ, ∃ z : Circle × Icc (-1 : ℝ) 1,
      hb'.annulus i' z = b i (p.1, cl p.2) := fun p => by
    have hmem : b i (p.1, cl p.2) ∈ Set.range (hb'.annulus i') := by
      rw [hb'.range_annulus]
      exact h ⟨(p.1, cl p.2), ⟨mem_univ _, (cl p.2).2⟩, rfl⟩
    exact hmem
  choose Q hQ using hex
  have hQc : Continuous Q := by
    rw [hemb.isEmbedding.continuous_iff]
    have : hb'.annulus i' ∘ Q = fun p : ℝ × ℝ => b i (p.1, cl p.2) := funext hQ
    rw [this]
    exact (hb.continuous i).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp (hcl.comp continuous_snd)))
  -- its first coordinate lifts from the circle to the line
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (Q (0, 0)).1
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun p => (Q p).1, continuous_fst.comp hQc⟩ (0, 0) e₀ he₀
  have hF' : ∀ p, Circle.exp (F p) = (Q p).1 := fun p => congrFun hF p
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨fun p => (F p / (2 * Real.pi), ((Q p).2 : ℝ)), ?_,
    fun s t ht => ⟨abs_le.2 (Q (s, t)).2.2, ?_⟩⟩
  · exact (F.continuous.div_const _).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp hQc))
  · have h1 := hb'.annulus_exp i' (F (s, t) / (2 * Real.pi)) (Q (s, t)).2
    rw [mul_div_cancel₀ _ hpi, hF'] at h1
    have h2 := hQ (s, t)
    simp only [hcl1 t ht] at h2
    rw [← h1]
    exact h2

/-- **The change of parameters of an annulus.**  If the `i`-th band of a family `b` lies in the
`i'`-th band of a family `b'` of a Hausdorff manifold, there are a smooth map `Φ` of the plane
and an integer `k` such that `Φ (s + 1, t) = Φ (s, t) + (k, 0)` everywhere, and such that `Φ`
sends the strip `ℝ × [-1, 1]` into itself with `b' i' (Φ p) = b i p` there. -/
theorem IsBandFamily.exists_contDiff_transition [T2Space M] (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i ⊆ band b' i') :
    ∃ (Φ : ℝ × ℝ → ℝ × ℝ) (k : ℤ), ContDiff ℝ ∞ Φ ∧
      (∀ s t, Φ (s + 1, t) = Φ (s, t) + ((k : ℝ), 0)) ∧
      ∀ s t, |t| ≤ 1 → |(Φ (s, t)).2| ≤ 1 ∧ b' i' (Φ (s, t)) = b i (s, t) := by
  obtain ⟨φ, hφc, hφ⟩ := hb.exists_continuous_transition hb' h
  set strip : Set (ℝ × ℝ) := univ ×ˢ Icc (-1 : ℝ) 1 with hstrip
  have hmem : ∀ {p : ℝ × ℝ}, p ∈ strip → |p.2| ≤ 1 := fun hp => abs_le.2 hp.2
  -- the continuous change of parameters is smooth on the closed strip
  have hφs : ContDiffOn ℝ ∞ φ strip := by
    rintro ⟨s₀, t₀⟩ hp₀
    obtain ⟨h1, h2⟩ := hφ s₀ t₀ (hmem hp₀)
    obtain ⟨θ, hθ, hθ0, N', hN', hθN⟩ := exists_contDiffAt_transition (hb.1 i) (hb'.1 i')
      h2.symm (hb'.2.2.1 i' (φ (s₀, t₀)).1 (φ (s₀, t₀)).2 h1)
    have hev : ∀ᶠ p in 𝓝[strip] (s₀, t₀), φ p = θ p := by
      filter_upwards [nhdsWithin_le_nhds (hφc.continuousAt.preimage_mem_nhds hN'),
        self_mem_nhdsWithin] with p hpN hp
      exact (hθN p (φ p) hpN (hφ p.1 p.2 (hmem hp)).2).symm
    exact hθ.contDiffWithinAt.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp₀)
  -- the translation by `1` of the first variable is a translation by an integer `k`
  have hint : ∀ p ∈ strip, ∃ k : ℤ, (φ (p.1 + 1, p.2)).1 - (φ p).1 = k := by
    rintro ⟨s, t⟩ hp
    obtain ⟨h1, h2⟩ := hφ s t (hmem hp)
    obtain ⟨h3, h4⟩ := hφ (s + 1) t (hmem hp)
    obtain ⟨-, -, k, hk⟩ := hb'.2.2.2.1 i' i' _ _ _ _ h1 h3
      (by rw [h2, h4, hb.2.1 i s t])
    exact ⟨k, by rw [hk]; ring⟩
  have hdc : ContinuousOn (fun p : ℝ × ℝ => (φ (p.1 + 1, p.2)).1 - (φ p).1) strip :=
    (((continuous_fst.comp hφc).comp ((continuous_fst.add continuous_const).prodMk
      continuous_snd)).sub (continuous_fst.comp hφc)).continuousOn
  have hpre : IsPreconnected strip := isPreconnected_univ.prod isPreconnected_Icc
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ strip := ⟨mem_univ _, by norm_num, by norm_num⟩
  obtain ⟨k, hk⟩ := hint (0, 0) h00
  have hshift : ∀ s t, |t| ≤ 1 → φ (s + 1, t) = φ (s, t) + ((k : ℝ), 0) := by
    intro s t ht
    have hp : ((s, t) : ℝ × ℝ) ∈ strip := ⟨mem_univ _, abs_le.1 ht⟩
    have h1 := eq_of_continuousOn_of_forall_exists_intCast hpre hdc hint hp h00
    rw [hk] at h1
    obtain ⟨h2, h3⟩ := hφ s t ht
    obtain ⟨h4, h5⟩ := hφ (s + 1) t ht
    obtain ⟨-, h6, -⟩ := hb'.2.2.2.1 i' i' _ _ _ _ h2 h4 (by rw [h3, h5, hb.2.1 i s t])
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      linarith
    · simp only [Prod.snd_add, add_zero]
      exact h6.symm
  -- the part of period `1`, extended to the plane and made periodic off the strip
  have hlin : ContDiff ℝ ∞ fun p : ℝ × ℝ => (((k : ℝ) * p.1, (0 : ℝ)) : ℝ × ℝ) :=
    (contDiff_const.mul contDiff_fst).prodMk contDiff_const
  obtain ⟨β₀, hβ₀, hβ₀φ⟩ := SeeleyExtension.exists_contDiff_extension_strip
    (fun p : ℝ × ℝ => φ p - ((k : ℝ) * p.1, 0)) (hφs.sub hlin.contDiffOn)
  obtain ⟨β, hβ, hβper, hββ₀⟩ := exists_contDiff_periodic_eqOn_strip hβ₀ fun s t ht => by
    rw [hβ₀φ _ _ ht, hβ₀φ _ _ ht, hshift s t ht]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, Prod.fst_add]
      ring
    · simp only [Prod.snd_sub, Prod.snd_add, add_zero]
  have hΦφ : ∀ s t, |t| ≤ 1 → β (s, t) + ((k : ℝ) * s, 0) = φ (s, t) := fun s t ht => by
    rw [hββ₀ s t ht, hβ₀φ s t ht]
    simp
  refine ⟨fun p => β p + ((k : ℝ) * p.1, 0), k, hβ.add hlin, fun s t => ?_, fun s t ht => ?_⟩
  · show β (s + 1, t) + ((k : ℝ) * (s + 1), 0) = β (s, t) + ((k : ℝ) * s, 0) + ((k : ℝ), 0)
    rw [hβper s t]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      ring
    · simp only [Prod.snd_add, add_zero]
  · show |(β (s, t) + ((k : ℝ) * s, 0)).2| ≤ 1 ∧ b' i' (β (s, t) + ((k : ℝ) * s, 0)) = b i (s, t)
    rw [hΦφ s t ht]
    exact hφ s t ht

end Skein
