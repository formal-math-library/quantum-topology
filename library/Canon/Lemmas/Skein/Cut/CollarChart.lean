/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CollarDefs
import Canon.Lemmas.Skein.Cut.CollarExtension
import Canon.Lemmas.Skein.Wall.Reparam

/-!
# The collar of an end of a rectangle in a band chart

Let `b` be a band chart of a subset `B` of a thickened surface and `f` an injective rectangle
with a transition `θ` into `b`.  If `θ`, read backwards in its first variable, extends across
its end `t = 0` to a smooth map `q` of the plane which is a local diffeomorphism of strips near
the end curve, then `Q (y, s) = b (q (η y, s))` is, for small `η`, a collar of the end of `f`.
Such an extension exists when the end curve of `θ` meets the edges of the strip only in its end
points (`Skein.exists_collar_extension`).

## Main statements

* `Skein.IsBandChart.exists_pos_injOn_comp`: the chart after the extension is injective on a
  rectangle `[-1, η] × [-1, 1]`.
* `Skein.IsBandChart.exists_collar_of_extension`: the collar, from an extension.
* `Skein.IsBandChart.exists_collar`: the collar of an end whose end curve meets the edges of the
  strip only in its end points.
-/

open scoped Manifold ContDiff Topology
open Set Function

universe u

namespace Skein

/-! ### Plane lemmas -/

/-- An open set of the plane which contains the rectangle `[a, 0] × [c, d]` contains the wider
rectangle `[a - η, η] × [c, d]` for some `η > 0`. -/
theorem exists_pos_Icc_prod_subset {V : Set (ℝ × ℝ)} (hV : IsOpen V) {a c d : ℝ} (ha : a ≤ 0)
    (h : Icc a 0 ×ˢ Icc c d ⊆ V) : ∃ η > 0, Icc (a - η) η ×ˢ Icc c d ⊆ V := by
  obtain ⟨u, v, hu, -, hau, hcv, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_Icc hV h
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.isOpen_iff.1 hu a (hau ⟨le_rfl, ha⟩)
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.isOpen_iff.1 hu 0 (hau ⟨ha, le_rfl⟩)
  have hm1 : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
  have hm2 : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
  have hm : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  refine ⟨min ε₁ ε₂ / 2, by positivity, fun p hp => huv ⟨?_, hcv hp.2⟩⟩
  obtain ⟨hp1, hp2⟩ := hp.1
  by_cases hpa : p.1 < a
  · refine h1 ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · by_cases hp0 : 0 < p.1
    · refine h2 ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    · exact hau ⟨not_lt.1 hpa, not_lt.1 hp0⟩

/-- The differential of a map of the plane after an affine change of the first variable is
injective where the differential of the map is. -/
theorem injective_fderiv_comp_affine {q : ℝ × ℝ → ℝ × ℝ} (hq : Differentiable ℝ q) {c : ℝ}
    (hc : c ≠ 0) (d : ℝ) {x : ℝ × ℝ} (hinj : Injective (fderiv ℝ q (c * x.1 + d, x.2))) :
    Injective (fderiv ℝ (fun x : ℝ × ℝ => q (c * x.1 + d, x.2)) x) := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => (c * x.1 + d, x.2))
      ((c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
    ((hasFDerivAt_fst.const_mul c).add_const d).prodMk hasFDerivAt_snd
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => q (c * x.1 + d, x.2))
      ((fderiv ℝ q (c * x.1 + d, x.2)).comp
        ((c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) x :=
    (hq (c * x.1 + d, x.2)).hasFDerivAt.comp x h1
  rw [h2.fderiv]
  have h5 : Injective ((c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) := fun v w hvw => by
    have h3 := congrArg Prod.fst hvw
    have h4 := congrArg Prod.snd hvw
    simp only [ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul] at h3 h4
    exact Prod.ext (mul_left_cancel₀ hc h3) h4
  exact hinj.comp h5

section Downstairs

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A band chart after a smooth map of the plane which sends a set into the strip is smooth on
this set. -/
theorem IsBandChart.contMDiffOn_comp {B : Set (S × ℝ)} {b : ℝ × ℝ → S × ℝ}
    (hb : IsBandChart B b) {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ g) {D : Set (ℝ × ℝ)}
    (hD : MapsTo g D ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (b ∘ g) D :=
  hb.contMDiffOn.comp hg.contMDiff.contMDiffOn hD

/-- A band chart after a smooth map of the plane which sends a set into the strip has an
injective differential along this set where the differential of the map is injective. -/
theorem IsBandChart.injective_mfderivWithin_comp {B : Set (S × ℝ)} {b : ℝ × ℝ → S × ℝ}
    (hb : IsBandChart B b) {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ g) {D : Set (ℝ × ℝ)}
    (hD : MapsTo g D ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)) (hu : UniqueDiffOn ℝ D) {p : ℝ × ℝ}
    (hp : p ∈ D) (hinj : Injective (fderiv ℝ g p)) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (b ∘ g) D p) := by
  have hd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b
      ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) (g p) :=
    (hb.contMDiffOn.mdifferentiableOn (by simp)) _ (hD hp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p :=
    hg.contMDiff.mdifferentiableAt (by simp)
  have hup : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) D p :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hu p hp)
  rw [mfderivWithin_comp p hd1 hd2.mdifferentiableWithinAt hD hup,
    mfderivWithin_eq_mfderiv hup hd2, mfderiv_eq_fderiv]
  exact (hb.injective_mfderivWithin _ (hD hp)).comp hinj

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- **Injectivity near the end.**  Let `b` be a band chart, `f` an injective rectangle with a
transition `θ` into `b`, and `q` a smooth map of the plane which is `θ` read backwards in the
first variable and which, on the rectangle `[-η₀, η₀] × [-1, 1]`, has its values in the strip
and an injective differential.  Then `b ∘ q` is injective on the rectangle `[-1, η] × [-1, 1]`
for some `η > 0`: it is injective on the compact rectangle `[-1, 0] × [-1, 1]`, where it is
`f` read backwards, and locally injective at the points of the segment `{0} × [-1, 1]`. -/
theorem IsBandChart.exists_pos_injOn_comp [T2Space S] {B : Set (S × ℝ)}
    {b f : ℝ × ℝ → S × ℝ} {θ : ℝ × ℝ → ℝ × ℝ} (hb : IsBandChart B b)
    (hθ : IsBandTransition b f θ) (hf : InjOn f bandRect) {q : ℝ × ℝ → ℝ × ℝ} {η₀ : ℝ}
    (hη₀ : 0 < η₀) (hq : ContDiff ℝ ∞ q)
    (hqθ : ∀ p ∈ bandRect, q (-p.1, p.2) = θ p)
    (hqs : ∀ p ∈ Icc (-η₀) η₀ ×ˢ Icc (-1 : ℝ) 1, |(q p).2| ≤ 1 ∧ Injective (fderiv ℝ q p)) :
    ∃ η, 0 < η ∧ η ≤ η₀ ∧ InjOn (b ∘ q) (Icc (-1 : ℝ) η ×ˢ Icc (-1 : ℝ) 1) := by
  set R' : Set (ℝ × ℝ) := Icc (-1 : ℝ) η₀ ×ˢ Icc (-1 : ℝ) 1 with hR'
  -- on the half `y ≤ 0` the map `b ∘ q` is `f` read backwards
  have hneg : ∀ p ∈ R', p.1 ≤ 0 → (-p.1, p.2) ∈ bandRect ∧ q p = θ (-p.1, p.2) := by
    intro p hp hp0
    have hm : (-p.1, p.2) ∈ bandRect := ⟨⟨by linarith, by linarith [hp.1.1]⟩, hp.2⟩
    refine ⟨hm, ?_⟩
    have h1 := hqθ _ hm
    rwa [neg_neg] at h1
  have hmaps : MapsTo q R' ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := by
    intro p hp
    refine ⟨mem_univ _, abs_le.1 ?_⟩
    by_cases hp0 : p.1 ≤ 0
    · rw [(hneg p hp hp0).2]
      exact hθ.abs_snd_le _ (hneg p hp hp0).1
    · exact (hqs p ⟨⟨by linarith, hp.1.2⟩, hp.2⟩).1
  have hcont : ContinuousOn (b ∘ q) R' :=
    hb.contMDiffOn.continuousOn.comp hq.continuous.continuousOn hmaps
  have hval : ∀ p ∈ R', p.1 ≤ 0 → b (q p) = f (-p.1, p.2) := fun p hp hp0 => by
    rw [(hneg p hp hp0).2, hθ.apply_eq _ (hneg p hp hp0).1]
  -- a local left inverse of `b ∘ q` at the points of the end
  have hloc0 : ∀ σ ∈ Icc (-1 : ℝ) 1, ∃ h : S × ℝ → ℝ × ℝ, ∀ᶠ p in 𝓝[R'] (0, σ),
      h (b (q p)) = ((p.1 / η₀ + 1) / 2, p.2) := by
    intro σ hσ
    set g : ℝ × ℝ → ℝ × ℝ := fun x => q (η₀ * 2 * x.1 + -η₀, x.2) with hg
    have hgs : ContDiff ℝ ∞ g := hq.comp (by fun_prop)
    have hmem : ∀ x ∈ bandRect,
        (η₀ * 2 * x.1 + -η₀, x.2) ∈ Icc (-η₀) η₀ ×ˢ Icc (-1 : ℝ) 1 := fun x hx =>
      ⟨⟨by nlinarith [hx.1.1], by nlinarith [hx.1.2]⟩, hx.2⟩
    have hgm : MapsTo g bandRect ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := fun x hx =>
      ⟨mem_univ _, abs_le.1 (hqs _ (hmem x hx)).1⟩
    have hx₀ : ((1 / 2 : ℝ), σ) ∈ bandRect := ⟨⟨by norm_num, by norm_num⟩, hσ⟩
    obtain ⟨h, -, hh⟩ := exists_contMDiffAt_leftInverse (hb.contMDiffOn_comp hgs hgm) hx₀
      (hb.injective_mfderivWithin_comp hgs hgm uniqueDiffOn_bandRect hx₀
        (injective_fderiv_comp_affine (hq.differentiable (by simp)) (by positivity) _
          (hqs _ (hmem _ hx₀)).2))
    refine ⟨h, ?_⟩
    have htend : Filter.Tendsto (fun p : ℝ × ℝ => ((p.1 / η₀ + 1) / 2, p.2)) (𝓝[R'] (0, σ))
        (𝓝[bandRect] ((1 / 2 : ℝ), σ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous fun p : ℝ × ℝ => ((p.1 / η₀ + 1) / 2, p.2) := by fun_prop
        have h1 := (hc.tendsto ((0 : ℝ), σ)).mono_left
          (nhdsWithin_le_nhds (s := R'))
        have h0 : ((((0 : ℝ), σ).1 / η₀ + 1) / 2, ((0 : ℝ), σ).2) = ((1 / 2 : ℝ), σ) := by
          norm_num
        rwa [h0] at h1
      · have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), σ), -η₀ < p.1 :=
          continuous_fst.continuousAt.eventually (lt_mem_nhds (by simpa using hη₀))
        filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with p hp1 hp
        refine ⟨⟨?_, ?_⟩, hp.2⟩
        · have h2 : -1 ≤ p.1 / η₀ := by
            rw [le_div_iff₀ hη₀]
            linarith
          linarith
        · have h2 : p.1 / η₀ ≤ 1 := (div_le_one hη₀).2 hp.1.2
          linarith
    filter_upwards [htend.eventually hh] with p hp
    have hcancel : η₀ * 2 * ((p.1 / η₀ + 1) / 2) + -η₀ = p.1 := by
      field_simp
      ring
    simp only [comp_apply, hg, hcancel] at hp
    exact hp
  -- the compactness argument, on the rectangle `[-1, η₀] × [-1, 1]`
  have hcomp : CompactSpace R' := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  set G : R' → S × ℝ := fun x => b (q x.1) with hG
  have hGc : Continuous G := continuousOn_iff_continuous_domRestrict.1 hcont
  set s : Set R' := {x | x.1.1 ≤ 0} with hs
  have hsc : IsCompact s :=
    (isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const).isCompact
  have hinj : InjOn G s := by
    intro x hx x' hx' hxx'
    have h1 : f (-x.1.1, x.1.2) = f (-x'.1.1, x'.1.2) := by
      rw [← hval x.1 x.2 hx, ← hval x'.1 x'.2 hx']
      exact hxx'
    have h2 := hf (hneg x.1 x.2 hx).1 (hneg x'.1 x'.2 hx').1 h1
    exact Subtype.ext (Prod.ext (neg_injective (Prod.ext_iff.1 h2).1) (Prod.ext_iff.1 h2).2)
  have hloc : ∀ x ∈ s, ∃ u ∈ 𝓝 x, InjOn G u := by
    intro x hx
    rcases lt_or_eq_of_le (show x.1.1 ≤ 0 from hx) with hlt | heq
    · have hsub : {z : R' | z.1.1 < 0} ⊆ s := fun z hz =>
        show z.1.1 ≤ 0 from le_of_lt (show z.1.1 < 0 from hz)
      exact ⟨{z : R' | z.1.1 < 0},
        (isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).mem_nhds hlt,
        hinj.mono hsub⟩
    · obtain ⟨h, hh⟩ := hloc0 x.1.2 x.2.2
      have hx0 : ((0 : ℝ), x.1.2) = x.1 := Prod.ext heq.symm rfl
      rw [hx0] at hh
      refine ⟨{z : R' | h (b (q z.1)) = ((z.1.1 / η₀ + 1) / 2, z.1.2)}, ?_, ?_⟩
      · rw [mem_nhds_subtype_iff_nhdsWithin]
        filter_upwards [hh, self_mem_nhdsWithin] with p hp hpR
        exact ⟨⟨p, hpR⟩, hp, rfl⟩
      · intro z hz z' hz' hzz'
        have h1 : ((z.1.1 / η₀ + 1) / 2, z.1.2) = ((z'.1.1 / η₀ + 1) / 2, z'.1.2) := by
          rw [← show h (b (q z.1)) = _ from hz, ← show h (b (q z'.1)) = _ from hz']
          exact congrArg h hzz'
        have h3 : (z.1.1 / η₀ + 1) / 2 = (z'.1.1 / η₀ + 1) / 2 := (Prod.ext_iff.1 h1).1
        have h4 : z.1.2 = z'.1.2 := (Prod.ext_iff.1 h1).2
        have h5 : z.1.1 / η₀ = z'.1.1 / η₀ := by linarith
        exact Subtype.ext (Prod.ext ((div_left_inj' hη₀.ne').1 h5) h4)
  obtain ⟨t, ht, htinj⟩ := hinj.exists_mem_nhdsSet hsc (fun x _ => hGc.continuousAt) hloc
  obtain ⟨U, hU, hsU, hUt⟩ := mem_nhdsSet_iff_exists.1 ht
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  have hKV : Icc (-1 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1 ⊆ V := fun p hp =>
    hsU (show (⟨p, ⟨⟨hp.1.1, hp.1.2.trans hη₀.le⟩, hp.2⟩⟩ : R') ∈ s from hp.1.2)
  obtain ⟨η₁, hη₁, hsub⟩ := exists_pos_Icc_prod_subset hV (by norm_num) hKV
  have hmemR : ∀ z ∈ Icc (-1 : ℝ) (min η₁ η₀) ×ˢ Icc (-1 : ℝ) 1, z ∈ R' := fun z hz =>
    ⟨⟨hz.1.1, hz.1.2.trans (min_le_right _ _)⟩, hz.2⟩
  have hmemV : ∀ z ∈ Icc (-1 : ℝ) (min η₁ η₀) ×ˢ Icc (-1 : ℝ) 1, z ∈ V := fun z hz =>
    hsub ⟨⟨by linarith [hz.1.1], hz.1.2.trans (min_le_left _ _)⟩, hz.2⟩
  refine ⟨min η₁ η₀, lt_min hη₁ hη₀, min_le_right _ _, fun p hp p' hp' hpp' => ?_⟩
  exact congrArg Subtype.val (htinj
    (hUt (show (⟨p, hmemR p hp⟩ : R') ∈ Subtype.val ⁻¹' V from hmemV p hp))
    (hUt (show (⟨p', hmemR p' hp'⟩ : R') ∈ Subtype.val ⁻¹' V from hmemV p' hp')) hpp')

/-- **The collar from an extension of the transition.**  Let `b` be a band chart of `B`, `f` an
injective rectangle with a transition `θ` into `b`, and `N` an open set which contains the end
`t = 0` of `f`.  Let `q` be a smooth map of the plane which is `θ` read backwards in the first
variable and which, on a rectangle `[-η₀, η₀] × [-1, 1]`, has its values in the strip, an
injective differential, and is open into the strip.  Then `Q (y, s) = b (q (η y, s))` is, for a
small `η`, a collar of the end of `f`: it is smooth on the square `[-1, 1]²` with injective
differential, injective, with values in `B ∩ N`, its half `y ≤ 0` is the part `t ≤ η` of `f`
read backwards, its half `y > 0` misses `f`, and it is open into `B`. -/
theorem IsBandChart.exists_collar_of_extension [T2Space S] {B N : Set (S × ℝ)}
    {b f : ℝ × ℝ → S × ℝ} {θ : ℝ × ℝ → ℝ × ℝ} (hb : IsBandChart B b)
    (hθ : IsBandTransition b f θ) (hf : InjOn f bandRect) (hN : IsOpen N)
    (hfN : ∀ s ∈ Icc (-1 : ℝ) 1, f (0, s) ∈ N) {q : ℝ × ℝ → ℝ × ℝ} {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hη₀1 : η₀ ≤ 1) (hq : ContDiff ℝ ∞ q) (hqθ : ∀ p ∈ bandRect, q (-p.1, p.2) = θ p)
    (hqs : ∀ p ∈ Icc (-η₀) η₀ ×ˢ Icc (-1 : ℝ) 1, |(q p).2| ≤ 1 ∧ Injective (fderiv ℝ q p))
    (hqo : ∀ p ∈ Ioo (-η₀) η₀ ×ˢ Icc (-1 : ℝ) 1, ∀ U ∈ 𝓝 p, ∃ O ∈ 𝓝 (q p),
      O ∩ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆ q '' (U ∩ Icc (-η₀) η₀ ×ˢ Icc (-1 : ℝ) 1)) :
    ∃ (Q : ℝ × ℝ → S × ℝ) (η : ℝ), 0 < η ∧ η ≤ 1 ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Q (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Q
          (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p)) ∧
      InjOn Q (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      Q '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ B ∩ N ∧
      (∀ p ∈ bandRect, Q (-p.1, p.2) = f (η * p.1, p.2)) ∧
      (∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 0 < p.1 → Q p ∉ f '' bandRect) ∧
      ∀ p ∈ Ioo (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ U ∈ 𝓝 p, ∃ O ∈ 𝓝 (Q p),
        O ∩ B ⊆ Q '' (U ∩ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  obtain ⟨η₁, hη₁, hη₁₀, hinj⟩ := hb.exists_pos_injOn_comp hθ hf hη₀ hq hqθ hqs
  have hmaps : MapsTo q (Icc (-η₀) η₀ ×ˢ Icc (-1 : ℝ) 1) ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
    fun p hp => ⟨mem_univ _, abs_le.1 (hqs p hp).1⟩
  -- the points near the end go to `N`
  have hcont : ContinuousOn (b ∘ q) (Icc (-η₀) η₀ ×ˢ Icc (-1 : ℝ) 1) :=
    hb.contMDiffOn.continuousOn.comp hq.continuous.continuousOn hmaps
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1 hcont N hN
  have h0V : Icc (0 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1 ⊆ V := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    obtain rfl : y = 0 := le_antisymm hy.2 hy.1
    have hm : ((0 : ℝ), s) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    have h1 := hqθ _ hm
    rw [neg_zero] at h1
    have h2 : ((0 : ℝ), s) ∈ (b ∘ q) ⁻¹' N ∩ Icc (-η₀) η₀ ×ˢ Icc (-1 : ℝ) 1 := by
      refine ⟨?_, ⟨by simpa using hη₀.le, hη₀.le⟩, hs⟩
      show b (q (0, s)) ∈ N
      rw [h1, hθ.apply_eq _ hm]
      exact hfN s hs
    rw [hVeq] at h2
    exact h2.1
  obtain ⟨η₂, hη₂, hsub⟩ := exists_pos_Icc_prod_subset hV le_rfl h0V
  -- the collar
  set η := min η₁ η₂ with hη
  have hηpos : 0 < η := lt_min hη₁ hη₂
  have hη1 : η ≤ η₁ := min_le_left _ _
  have hη2 : η ≤ η₂ := min_le_right _ _
  set g : ℝ × ℝ → ℝ × ℝ := fun p => q (η * p.1, p.2) with hg
  have hgs : ContDiff ℝ ∞ g := hq.comp (by fun_prop)
  have hgR : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (η * p.1, p.2) ∈ Icc (-η) η ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
    ⟨⟨by nlinarith [hp.1.1], by nlinarith [hp.1.2]⟩, hp.2⟩
  have hR₀ : Icc (-η) η ×ˢ Icc (-1 : ℝ) 1 ⊆ Icc (-η₀) η₀ ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have hR₁ : Icc (-η) η ×ˢ Icc (-1 : ℝ) 1 ⊆ Icc (-1 : ℝ) η₁ ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have hgm : MapsTo g (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
      ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := fun p hp => hmaps (hR₀ (hgR p hp))
  have hud : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc (by norm_num))
  refine ⟨b ∘ g, η, hηpos, by linarith, hb.contMDiffOn_comp hgs hgm, fun p hp => ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · -- the differential is injective
    refine hb.injective_mfderivWithin_comp hgs hgm hud hp ?_
    have h1 := injective_fderiv_comp_affine (hq.differentiable (by simp)) hηpos.ne' 0 (x := p)
      (by simpa only [add_zero] using (hqs _ (hR₀ (hgR p hp))).2)
    simpa only [add_zero] using h1
  · -- the collar is injective
    intro p hp p' hp' hpp'
    have h1 := hinj (hR₁ (hgR p hp)) (hR₁ (hgR p' hp')) hpp'
    exact Prod.ext (mul_left_cancel₀ hηpos.ne' (Prod.ext_iff.1 h1).1) (Prod.ext_iff.1 h1).2
  · -- its values are in `B ∩ N`
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨hb.image_subset ⟨g p, hgm hp, rfl⟩, ?_⟩
    have hpV : (η * p.1, p.2) ∈ V :=
      hsub ⟨⟨by linarith [(hgR p hp).1.1], by linarith [(hgR p hp).1.2]⟩, hp.2⟩
    have h2 : (η * p.1, p.2) ∈ V ∩ Icc (-η₀) η₀ ×ˢ Icc (-1 : ℝ) 1 := ⟨hpV, hR₀ (hgR p hp)⟩
    rw [← hVeq] at h2
    exact h2.1
  · -- the half `y ≤ 0` is `f` read backwards
    intro p hp
    have hm : (η * p.1, p.2) ∈ bandRect :=
      ⟨⟨mul_nonneg hηpos.le hp.1.1, by nlinarith [hp.1.1, hp.1.2]⟩, hp.2⟩
    show b (q (η * -p.1, p.2)) = f (η * p.1, p.2)
    rw [mul_neg, hqθ _ hm, hθ.apply_eq _ hm]
  · -- the half `y > 0` misses `f`
    rintro p hp hp0 ⟨x, hx, hxe⟩
    have hxm : (-x.1, x.2) ∈ Icc (-1 : ℝ) η₁ ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, hx.2⟩
    have h1 : (b ∘ q) (-x.1, x.2) = (b ∘ q) (η * p.1, p.2) := by
      show b (q (-x.1, x.2)) = b (q (η * p.1, p.2))
      rw [hqθ x hx, hθ.apply_eq x hx, hxe]
      rfl
    have h2 := hinj hxm (hR₁ (hgR p hp)) h1
    have h3 : -x.1 = η * p.1 := (Prod.ext_iff.1 h2).1
    nlinarith [hx.1.1, mul_pos hηpos hp0]
  · -- the collar is open into `B`
    intro p hp U hU
    have hp1 : η * p.1 ∈ Ioo (-η) η := ⟨by nlinarith [hp.1.1], by nlinarith [hp.1.2]⟩
    have hp' : (η * p.1, p.2) ∈ Ioo (-η₀) η₀ ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨by linarith [hp1.1], by linarith [hp1.2]⟩, hp.2⟩
    have hU' : (fun z : ℝ × ℝ => (z.1 / η, z.2)) ⁻¹' U ∩ Ioo (-η) η ×ˢ (univ : Set ℝ) ∈
        𝓝 (η * p.1, p.2) := by
      refine Filter.inter_mem ?_ ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp1, mem_univ _⟩)
      have hc : Continuous fun z : ℝ × ℝ => (z.1 / η, z.2) := by fun_prop
      refine hc.continuousAt.preimage_mem_nhds ?_
      have h1 : (η * p.1 / η, p.2) = p := Prod.ext (mul_div_cancel_left₀ _ hηpos.ne') rfl
      show U ∈ 𝓝 (η * p.1 / η, p.2)
      rw [h1]
      exact hU
    obtain ⟨O₁, hO₁, hO₁s⟩ := hqo _ hp' _ hU'
    obtain ⟨O, hO, hOs⟩ := hb.exists_nhds _ (hgm ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩) O₁ hO₁
    refine ⟨O, hO, fun x hx => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hOs hx
    obtain ⟨z, hz, rfl⟩ := hO₁s hw
    have hz1 : z.1 ∈ Ioo (-η) η := hz.1.2.1
    refine ⟨(z.1 / η, z.2), ⟨hz.1.1, ⟨?_, ?_⟩, hz.2.2⟩, ?_⟩
    · rw [le_div_iff₀ hηpos]
      linarith [hz1.1]
    · exact (div_le_one hηpos).2 hz1.2.le
    · show b (q (η * (z.1 / η), z.2)) = b (q z)
      rw [mul_div_cancel₀ _ hηpos.ne']

/-- **The collar of an end of a rectangle in a band chart.**  Let `b` be a band chart of `B`,
`f` an injective rectangle with a transition `θ` into `b` whose end curve meets the edges of the
strip only in its end points, and `N` an open set which contains the end `t = 0` of `f`.  Then
there is a collar `Q` of this end, smooth on the square `[-1, 1]²` with injective differential,
injective, with values in `B ∩ N`, whose half `y ≤ 0` is the part `t ≤ η` of `f` read backwards,
whose half `y > 0` misses `f`, and which is open into `B`. -/
theorem IsBandChart.exists_collar [T2Space S] {B N : Set (S × ℝ)} {b f : ℝ × ℝ → S × ℝ}
    {θ : ℝ × ℝ → ℝ × ℝ} (hb : IsBandChart B b) (hθ : IsBandTransition b f θ)
    (hf : InjOn f bandRect) (hlt : ∀ s ∈ Ioo (-1 : ℝ) 1, |(θ (0, s)).2| < 1)
    (hN : IsOpen N) (hfN : ∀ s ∈ Icc (-1 : ℝ) 1, f (0, s) ∈ N) :
    ∃ (Q : ℝ × ℝ → S × ℝ) (η : ℝ), 0 < η ∧ η ≤ 1 ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Q (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Q
          (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p)) ∧
      InjOn Q (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      Q '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ B ∩ N ∧
      (∀ p ∈ bandRect, Q (-p.1, p.2) = f (η * p.1, p.2)) ∧
      (∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 0 < p.1 → Q p ∉ f '' bandRect) ∧
      ∀ p ∈ Ioo (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ U ∈ 𝓝 p, ∃ O ∈ 𝓝 (Q p),
        O ∩ B ⊆ Q '' (U ∩ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  obtain ⟨q, η₀, hη₀, hη₀1, hq, hqθ, hqs, hqo⟩ := exists_collar_extension hθ.contDiffOn
    hθ.injective_fderivWithin hθ.abs_snd_le hθ.abs_snd_eq_one hlt
  exact hb.exists_collar_of_extension hθ hf hN hfN hη₀ hη₀1 hq hqθ
    (fun p hp => ⟨(hqs p hp).1, (hqs p hp).2.2⟩) hqo

end Downstairs

end Skein
