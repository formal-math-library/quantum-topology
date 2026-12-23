/-
Horizontal and vertical segments of a flat structure.
-/
import Canon.Lemmas.Surface.FlatCover.Natural
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Segments

A segment is a natural map of a set of parameters on the real or on the imaginary axis. Segments
restrict, translate, reverse and glue, agree on preconnected sets of parameters once they agree
nearby, and a segment with compact parameters lies in a strip. Exchanging the foliations turns
horizontal segments into vertical ones with the same parameter, and vertical ones into reversed
horizontal ones; an irreducible structure stays irreducible.

* `Surface.FlatCover.isHSeg_iff`, `isHSeg_rotate`, `isVSeg_rotate`, `IsStretch.rotate`.
* `Surface.FlatCover.IsHSeg.eqOn`, `eventuallyEq_or_reverse`, `exists_strip`, `IsVSeg.exists_strip`.
* `Surface.FlatCover.IsIrreducible.rotate`.
-/

open Complex Filter Topology Set
open scoped Pointwise

namespace Surface

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X} {g g' : ℝ → X} {f : ℂ → X} {s s' : Set ℝ}

namespace FlatCover

/-- Neighbourhoods within a set of reals are the images of the real ones. -/
theorem nhdsWithin_real (s : Set ℝ) (t : ℝ) :
    𝓝[ofReal '' s] (t : ℂ) = map ofReal (𝓝[s] t) :=
  (isometry_ofReal.isEmbedding.map_nhdsWithin_eq s t).symm

/-- Neighbourhoods within a set on the imaginary axis are the images of the real ones. -/
theorem nhdsWithin_imaginary (s : Set ℝ) (t : ℝ) :
    𝓝[(fun u : ℝ => (u : ℂ) * I) '' s] ((t : ℂ) * I) = map (fun u : ℝ => (u : ℂ) * I) (𝓝[s] t) := by
  have : IsEmbedding fun u : ℝ => (u : ℂ) * I :=
    (Homeomorph.mulRight₀ I I_ne_zero).isEmbedding.comp isometry_ofReal.isEmbedding
  exact (this.map_nhdsWithin_eq s t).symm

/-- A horizontal segment reads as `t ↦ ± t + c` in the charts. -/
theorem isHSeg_iff : D.IsHSeg g s ↔ ∀ t ∈ s, ∃ e ∈ D.charts, ∃ (σ : ℤˣ) (c : ℂ), g t ∈ e.source ∧
    ∀ᶠ u in 𝓝[s] t, g u ∈ e.source ∧ e (g u) = ((σ : ℤ) : ℂ) * u + c := by
  simp only [IsHSeg, IsNatural, forall_mem_image, nhdsWithin_real, eventually_map, ofReal_re]

/-- A vertical segment reads as `t ↦ ± t i + c` in the charts. -/
theorem isVSeg_iff : D.IsVSeg g s ↔ ∀ t ∈ s, ∃ e ∈ D.charts, ∃ (σ : ℤˣ) (c : ℂ), g t ∈ e.source ∧
    ∀ᶠ u in 𝓝[s] t, g u ∈ e.source ∧ e (g u) = ((σ : ℤ) : ℂ) * (u * I) + c := by
  simp only [IsVSeg, IsNatural, forall_mem_image, nhdsWithin_imaginary, eventually_map, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]

/-- A horizontal segment restricts to smaller sets of parameters. -/
theorem IsHSeg.mono (h : D.IsHSeg g s) (hs : s' ⊆ s) : D.IsHSeg g s' :=
  IsNatural.mono h (image_mono hs)

/-- A vertical segment restricts to smaller sets of parameters. -/
theorem IsVSeg.mono (h : D.IsVSeg g s) (hs : s' ⊆ s) : D.IsVSeg g s' :=
  IsNatural.mono h (image_mono hs)

/-- A map equal to a horizontal segment on the parameters is one. -/
theorem IsHSeg.congr (h : D.IsHSeg g s) (he : EqOn g g' s) : D.IsHSeg g' s :=
  IsNatural.congr h (forall_mem_image.2 fun t ht => by simpa using he ht)

/-- A map equal to a vertical segment on the parameters is one. -/
theorem IsVSeg.congr (h : D.IsVSeg g s) (he : EqOn g g' s) : D.IsVSeg g' s :=
  IsNatural.congr h (forall_mem_image.2 fun t ht => by simpa using he ht)

/-- A horizontal segment is continuous. -/
theorem IsHSeg.continuousOn (h : D.IsHSeg g s) : ContinuousOn g s := by
  have := (IsNatural.continuousOn h).comp continuous_ofReal.continuousOn (mapsTo_image ofReal s)
  exact this.congr fun t _ => by simp

/-- A vertical segment is continuous. -/
theorem IsVSeg.continuousOn (h : D.IsVSeg g s) : ContinuousOn g s := by
  have := (IsNatural.continuousOn h).comp
    (f := fun u : ℝ => (u : ℂ) * I) (by fun_prop) (mapsTo_image _ s)
  exact this.congr fun t _ => by simp

/-- A translate of a horizontal segment. -/
theorem IsHSeg.smul (h : D.IsHSeg g s) (γ : G) : D.IsHSeg (fun t => γ • g t) s :=
  D.natural_smul h γ

/-- A translate of a vertical segment. -/
theorem IsVSeg.smul (h : D.IsVSeg g s) (γ : G) : D.IsVSeg (fun t => γ • g t) s :=
  D.natural_smul h γ

/-- Reversing and shifting the parameter of a horizontal segment. -/
theorem IsHSeg.comp_affine (h : D.IsHSeg g s) (σ : ℤˣ) (c : ℝ)
    (hm : MapsTo (fun u => ((σ : ℤ) : ℝ) * u + c) s' s) :
    D.IsHSeg (fun u => g (((σ : ℤ) : ℝ) * u + c)) s' := by
  have := IsNatural.comp_affine h σ (c : ℂ) (U := ofReal '' s') (forall_mem_image.2 fun u hu =>
    ⟨_, hm hu, by push_cast; ring⟩)
  refine this.congr (forall_mem_image.2 fun u _ => ?_)
  simp

/-- Reversing and shifting the parameter of a vertical segment. -/
theorem IsVSeg.comp_affine (h : D.IsVSeg g s) (σ : ℤˣ) (c : ℝ)
    (hm : MapsTo (fun u => ((σ : ℤ) : ℝ) * u + c) s' s) :
    D.IsVSeg (fun u => g (((σ : ℤ) : ℝ) * u + c)) s' := by
  have := IsNatural.comp_affine h σ ((c : ℂ) * I) (U := (fun u : ℝ => (u : ℂ) * I) '' s')
    (forall_mem_image.2 fun u hu => ⟨_, hm hu, by push_cast; ring⟩)
  refine this.congr (forall_mem_image.2 fun u _ => ?_)
  simp

/-- The reversed horizontal segment. -/
theorem IsHSeg.comp_const_sub (h : D.IsHSeg g s) (c : ℝ) (hm : MapsTo (c - ·) s' s) :
    D.IsHSeg (fun u => g (c - u)) s' := by
  simpa [neg_add_eq_sub] using h.comp_affine (-1) c (s' := s')
    fun u hu => by simpa [neg_add_eq_sub] using hm hu

/-- The reversed vertical segment. -/
theorem IsVSeg.comp_const_sub (h : D.IsVSeg g s) (c : ℝ) (hm : MapsTo (c - ·) s' s) :
    D.IsVSeg (fun u => g (c - u)) s' := by
  simpa [neg_add_eq_sub] using h.comp_affine (-1) c (s' := s')
    fun u hu => by simpa [neg_add_eq_sub] using hm hu

/-- The shifted horizontal segment. -/
theorem IsHSeg.comp_add_const (h : D.IsHSeg g s) (c : ℝ) (hm : MapsTo (· + c) s' s) :
    D.IsHSeg (fun u => g (u + c)) s' := by
  simpa using h.comp_affine 1 c (s' := s') fun u hu => by simpa using hm hu

/-- The shifted vertical segment. -/
theorem IsVSeg.comp_add_const (h : D.IsVSeg g s) (c : ℝ) (hm : MapsTo (· + c) s' s) :
    D.IsVSeg (fun u => g (u + c)) s' := by
  simpa using h.comp_affine 1 c (s' := s') fun u hu => by simpa using hm hu

/-- **Uniqueness of segments.** -/
theorem IsHSeg.eqOn [T2Space X] (h : D.IsHSeg g s) (h' : D.IsHSeg g' s) (hs : IsPreconnected s)
    {t : ℝ} (ht : t ∈ s) (he : g =ᶠ[𝓝[s] t] g') : EqOn g g' s := fun u hu => by
  have := D.eqOn_of_eventuallyEq h h' (hs.image _ continuous_ofReal.continuousOn)
    (mem_image_of_mem _ ht) (by
      rw [EventuallyEq, nhdsWithin_real, eventually_map]
      exact he.mono fun v hv => by simpa using hv)
    (mem_image_of_mem _ hu)
  simpa using this

/-- The horizontal lines of a natural map are horizontal segments. -/
theorem isHSeg_comp {U : Set ℂ} (hf : IsNatural D.charts f U) (σ : ℤˣ) (z : ℂ)
    (hm : MapsTo (fun u : ℝ => ((σ : ℤ) : ℂ) * u + z) s U) :
    D.IsHSeg (fun u => f (((σ : ℤ) : ℂ) * u + z)) s := by
  have := hf.comp_affine σ z (U := ofReal '' s) (forall_mem_image.2 hm)
  exact this.congr (forall_mem_image.2 fun u _ => by simp)

/-- The vertical lines of a natural map are vertical segments. -/
theorem isVSeg_comp {U : Set ℂ} (hf : IsNatural D.charts f U) (σ : ℤˣ) (z : ℂ)
    (hm : MapsTo (fun u : ℝ => ((σ : ℤ) : ℂ) * (u * I) + z) s U) :
    D.IsVSeg (fun u => f (((σ : ℤ) : ℂ) * (u * I) + z)) s := by
  have := hf.comp_affine σ z (U := (fun u : ℝ => (u : ℂ) * I) '' s) (forall_mem_image.2 hm)
  exact this.congr (forall_mem_image.2 fun u _ => by simp)

/-- Two horizontal segments through one point agree near it, or one reverses the other. -/
theorem IsHSeg.eventuallyEq_or_reverse (h : D.IsHSeg g s) (h' : D.IsHSeg g' s') {t t' : ℝ}
    (ht : s ∈ 𝓝 t) (ht' : s' ∈ 𝓝 t') (he : g t = g' t') :
    (∀ᶠ u in 𝓝 t, g' (t' + (u - t)) = g u) ∨ ∀ᶠ u in 𝓝 t, g' (t' - (u - t)) = g u := by
  obtain ⟨e, hec, σ, c, hs, hev⟩ := isHSeg_iff.1 h t (mem_of_mem_nhds ht)
  rw [nhdsWithin_eq_nhds.2 ht] at hev
  have hev' := D.exists_reading h' (mem_image_of_mem _ (mem_of_mem_nhds ht')) hec
    (show g' ((t' : ℂ)).re ∈ e.source by simpa [← he] using hs)
  obtain ⟨τ, d, hev'⟩ := hev'
  rw [nhdsWithin_real, eventually_map, nhdsWithin_eq_nhds.2 ht'] at hev'
  simp only [ofReal_re] at hev'
  have h0 : ((σ : ℤ) : ℂ) * t + c = ((τ : ℤ) : ℂ) * t' + d := by
    rw [← hev.self_of_nhds.2, ← hev'.self_of_nhds.2, he]
  have fin : ∀ σ' : ℤˣ, τ = σ * σ' →
      ∀ᶠ u in 𝓝 t, g' (t' + ((σ' : ℤ) : ℝ) * (u - t)) = g u := fun σ' hσ => by
    have hlim : Tendsto (fun u => t' + ((σ' : ℤ) : ℝ) * (u - t)) (𝓝 t) (𝓝 t') :=
      (Continuous.tendsto' (by fun_prop) _ _ (by ring))
    filter_upwards [hev, hlim.eventually hev'] with u ⟨hu, hu'⟩ ⟨hv, hv'⟩
    refine e.injOn hv hu ?_
    rw [hv', hu', hσ]
    rw [hσ] at h0
    push_cast at h0 ⊢
    linear_combination ((σ : ℤ) : ℂ) * ((u : ℂ) - t) * sign_mul_self σ' - h0
  have hsign : τ = σ ∨ τ = -σ := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl <;>
      simp
  rcases hsign with h1 | h1
  · exact Or.inl ((fin 1 (by rw [h1, mul_one])).mono fun u hu => by simpa using hu)
  · exact Or.inr ((fin (-1) (by simp [h1])).mono fun u hu => by simpa [sub_eq_add_neg] using hu)

section Rotate

/-- Multiplying by `-i` carries real parameters to reversed imaginary ones. -/
theorem image_neg_I_mul_real (s : Set ℝ) :
    (-I * ·) '' (ofReal '' s) = (fun u : ℝ => (u : ℂ) * I) '' (-s) := by
  rw [image_image, ← Set.image_neg_eq_neg, image_image]
  refine image_congr fun u _ => ?_
  push_cast
  ring

/-- Multiplying by `-i` carries imaginary parameters to real ones. -/
theorem image_neg_I_mul_imaginary (s : Set ℝ) :
    (-I * ·) '' ((fun u : ℝ => (u : ℂ) * I) '' s) = ofReal '' s := by
  rw [image_image]
  refine image_congr fun u _ => ?_
  linear_combination (-(u : ℂ)) * I_mul_I

/-- The horizontal segments after a quarter turn are the reversed vertical ones. -/
theorem isHSeg_rotate : D.rotate.IsHSeg g s ↔ D.IsVSeg (fun t => g (-t)) (-s) := by
  show IsNatural (turnChart '' D.charts) _ _ ↔ _
  rw [isNatural_turnChart, image_neg_I_mul_real]
  simp [IsVSeg]

/-- The vertical segments after a quarter turn are the horizontal ones. -/
theorem isVSeg_rotate : D.rotate.IsVSeg g s ↔ D.IsHSeg g s := by
  show IsNatural (turnChart '' D.charts) _ _ ↔ _
  rw [isNatural_turnChart, image_neg_I_mul_imaginary]
  simp [IsHSeg]

/-- Complete horizontal segments of the rotated structure are the complete vertical ones. -/
theorem isHSeg_rotate_univ : D.rotate.IsHSeg g univ ↔ D.IsVSeg g univ := by
  rw [isHSeg_rotate, Set.neg_univ]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using h.comp_const_sub 0 (s' := univ) (mapsTo_univ _ _)
  · simpa using h.comp_const_sub 0 (s' := univ) (mapsTo_univ _ _)

/-- Two quarter turns change no segment. -/
theorem isHSeg_rotate_rotate : D.rotate.rotate.IsHSeg g s ↔ D.IsHSeg g s := by
  rw [isHSeg_rotate, isVSeg_rotate]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using h.comp_const_sub 0 (s' := s) fun u hu => by simpa using hu
  · simpa using h.comp_const_sub 0 (s' := -s) fun u hu => by simpa using hu

/-- Two quarter turns change no segment. -/
theorem isVSeg_rotate_rotate : D.rotate.rotate.IsVSeg g s ↔ D.IsVSeg g s := by
  rw [isVSeg_rotate, isHSeg_rotate]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using h.comp_const_sub 0 (s' := s) fun u hu => by simpa using hu
  · simpa using h.comp_const_sub 0 (s' := -s) fun u hu => by simpa using hu

/-- Exchanging the foliations fixes the same stars. -/
theorem fixes_rotate {γ : G} {q : D.Special} : D.rotate.Fixes γ q ↔ D.Fixes γ q := by
  refine exists_congr fun s => ⟨fun h k z hz => ?_, fun h k z hz => ?_⟩
  · have := h (k + 1) z hz
    simp only [FlatCover.rotate] at this
    rwa [add_sub_cancel_right, show k + 1 + s - 1 = k + s by ring] at this
  · show γ • D.quarter q (k - 1) z = D.quarter q (k + s - 1) z
    rw [h (k - 1) z hz, show k - 1 + s = k + s - 1 by ring]

/-- A stretch map stretches the exchanged structure by the inverse factor. -/
theorem IsStretch.rotate {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ} (h : D.IsStretch Φ θ c) :
    D.rotate.IsStretch Φ θ c⁻¹ := by
  refine ⟨h.1, fun f U hf => ?_⟩
  change IsNatural (turnChart '' D.charts) _ _ at hf
  rw [isNatural_turnChart] at hf
  show IsNatural (turnChart '' D.charts) _ _
  rw [isNatural_turnChart]
  convert h.2 _ _ hf using 1
  · funext z
    congr 2
    refine Complex.ext ?_ ?_ <;> simp [div_eq_mul_inv]
  · simp only [image_image]
    refine image_congr fun z _ => ?_
    refine Complex.ext ?_ ?_ <;> simp [div_eq_mul_inv, mul_comm]

/-- An irreducible structure stays irreducible when the foliations are exchanged. -/
theorem IsIrreducible.rotate (P : D.IsIrreducible) : D.rotate.IsIrreducible where
  noSaddle := P.noSaddle_rotate
  noInvariantLeaf := P.noInvariantLeaf_rotate
  isMinimal := P.isMinimal_rotate
  noSaddle_rotate g a q q' k k' ha hg h h' := by
    simp only [FlatCover.rotate] at h h'
    exact P.noSaddle g a q q' (k - 1 - 1) (k' - 1 - 1) ha (isHSeg_rotate_rotate.1 hg) h h'
  noInvariantLeaf_rotate g hg := P.noInvariantLeaf g (isHSeg_rotate_rotate.1 hg)
  isMinimal_rotate ε hε := by
    obtain ⟨H, hH, h⟩ := P.isMinimal ε hε
    exact ⟨H, hH, fun g m hg hm =>
      h g m (isHSeg_rotate_rotate.1 hg) (isVSeg_rotate_rotate.1 hm)⟩

end Rotate

/-- **The strip.** A horizontal segment with parameters a compact interval lies in a natural map
of a rectangle with it in the interior. -/
theorem IsHSeg.exists_strip [T2Space X] {a b : ℝ} (hab : a ≤ b) (h : D.IsHSeg g (Icc a b)) :
    ∃ δ > 0, ∃ F : ℂ → X, IsNatural D.charts F {z | z.re ∈ Ioo (a - δ) (b + δ) ∧ |z.im| < δ} ∧
      ∀ t ∈ Icc a b, F t = g t := by
  classical
  choose F r hr hF heq using fun t : Icc a b =>
    D.exists_natural_nhds h (mem_image_of_mem ofReal t.2)
  -- squares inside the discs
  let Q : Icc a b → Set ℂ := fun t =>
    re ⁻¹' Ioo ((t : ℝ) - r t / 2) (t + r t / 2) ∩ im ⁻¹' Ioo (-(r t / 2)) (r t / 2)
  have hQ : ∀ t, Q t ⊆ Metric.ball ((t : ℝ) : ℂ) (r t) := fun t z hz => by
    rw [Metric.mem_ball, Complex.dist_eq]
    refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    have := abs_lt.2 ⟨(by linarith : -(r t / 2) < z.re - t), (by linarith)⟩
    have := abs_lt.2 ⟨h3, h4⟩
    linarith
  have hQo : ∀ t, IsOpen (Q t) := fun t =>
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
  have hQc : ∀ t, Convex ℝ (Q t) := fun t =>
    ((convex_Ioo _ _).linear_preimage reLm).inter ((convex_Ioo _ _).linear_preimage imLm)
  have hagree : ∀ t t', EqOn (F t) (F t') (Q t ∩ Q t') := by
    intro t t' z hz
    by_cases hab' : a = b
    · have e : t = t' := Subtype.ext (by linarith [t.2.1, t.2.2, t'.2.1, t'.2.2])
      rw [e]
    -- the squares share a piece of the segment
    obtain ⟨x, hxab, hxQ⟩ : ∃ x ∈ Ioo a b, (x : ℂ) ∈ Q t ∩ Q t' := by
      have hmid : ((max a (min b z.re) : ℝ) : ℂ) ∈ Q t ∩ Q t' := by
        obtain ⟨⟨⟨h1, h2⟩, -⟩, ⟨⟨h1', h2'⟩, -⟩⟩ := hz
        have := t.2.1; have := t.2.2; have := t'.2.1; have := t'.2.2; have := hr t; have := hr t'
        simp only [Q, mem_inter_iff, mem_preimage, ofReal_re, ofReal_im, mem_Ioo]
        rcases max_cases a (min b z.re) with ⟨e, e1⟩ | ⟨e, e1⟩ <;>
          rcases min_cases b z.re with ⟨e', e2⟩ | ⟨e', e2⟩ <;>
          refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      have hcl : max a (min b z.re) ∈ closure (Ioo a b) := by
        rw [closure_Ioo hab']
        exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hcl _
        (((hQo t).inter (hQo t')).preimage continuous_ofReal) hmid
      exact ⟨y, hy', hy⟩
    refine D.eqOn_of_eventuallyEq ((hF t).mono fun w hw => hQ t hw.1)
      ((hF t').mono fun w hw => hQ t' hw.2) ((hQc t).inter (hQc t')).isPreconnected hxQ
      (D.eventuallyEq_of_frequently
        ((hF t).mono fun w hw => hQ t hw.1) ((hF t').mono fun w hw => hQ t' hw.2) hxQ ?_) hz
    -- they agree with the segment on a real interval around `x`
    have hreal : ∀ᶠ y : ℝ in 𝓝[≠] x, y ∈ Ioo a b ∧ (y : ℂ) ∈ Q t ∩ Q t' := by
      refine (eventually_nhdsWithin_of_eventually_nhds ?_)
      exact (isOpen_Ioo.eventually_mem hxab).and
        ((((hQo t).inter (hQo t')).preimage continuous_ofReal).mem_nhds hxQ)
    have htend : Tendsto ofReal (𝓝[≠] x) (𝓝[(Q t ∩ Q t') \ {(x : ℂ)}] (x : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [hreal, self_mem_nhdsWithin] with y hy hy'
      exact ⟨hy.2, fun e => hy' (ofReal_injective e)⟩
    refine htend.frequently (hreal.mono fun y hy => ?_).frequently
    rw [heq t _ ⟨mem_image_of_mem _ (Ioo_subset_Icc_self hy.1), hQ t hy.2.1⟩,
      heq t' _ ⟨mem_image_of_mem _ (Ioo_subset_Icc_self hy.1), hQ t' hy.2.2⟩]
  -- finitely many squares cover the segment
  obtain ⟨T, hT⟩ := (isCompact_Icc.image continuous_ofReal).elim_finite_subcover Q hQo
    (forall_mem_image.2 fun t ht => mem_iUnion.2
      ⟨⟨t, ht⟩, by simp [Q, half_pos (hr ⟨t, ht⟩)]⟩)
  have hWo : IsOpen (⋃ t ∈ T, Q t) := isOpen_biUnion fun t _ => hQo t
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.image continuous_ofReal).exists_thickening_subset_open
    hWo hT
  let F' : ℂ → X := fun z => if hz : ∃ t ∈ T, z ∈ Q t then F hz.choose z else g z.re
  have hF' : ∀ t ∈ T, EqOn (F t) F' (Q t) := fun t ht z hz => by
    have hz' : ∃ t ∈ T, z ∈ Q t := ⟨t, ht, hz⟩
    simp only [F', dif_pos hz']
    exact hagree t _ ⟨hz, hz'.choose_spec.2⟩
  refine ⟨δ / 2, half_pos hδ, F', IsNatural.of_nhdsWithin fun z hz => ?_, fun t ht => ?_⟩
  · have hzW : z ∈ Metric.thickening δ (ofReal '' Icc a b) := by
      refine Metric.mem_thickening_iff.2
        ⟨(max a (min b z.re) : ℝ), mem_image_of_mem _ ⟨le_max_left _ _,
          max_le hab (min_le_left _ _)⟩, ?_⟩
      rw [Complex.dist_eq]
      refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
      obtain ⟨⟨h1, h2⟩, h3⟩ := hz
      have : |z.re - max a (min b z.re)| ≤ δ / 2 := by
        rw [abs_le]
        rcases max_cases a (min b z.re) with ⟨e, e1⟩ | ⟨e, e1⟩ <;>
          rcases min_cases b z.re with ⟨e', e2⟩ | ⟨e', e2⟩ <;> constructor <;> linarith
      linarith
    obtain ⟨t, ht, hzt⟩ : ∃ t ∈ T, z ∈ Q t := by simpa using mem_iUnion₂.1 (hsub hzW)
    exact ⟨Q t, hzt, mem_nhdsWithin_of_mem_nhds ((hQo t).mem_nhds hzt),
      ((hF t).mono (hQ t)).congr (hF' t ht)⟩
  · obtain ⟨t', ht', hzt⟩ := mem_iUnion₂.1 (hT (mem_image_of_mem _ ht))
    rw [← hF' t' ht' hzt, heq t' _ ⟨mem_image_of_mem _ ht, hQ t' hzt⟩, ofReal_re]

/-- **The strip** of a vertical segment. -/
theorem IsVSeg.exists_strip [T2Space X] {a b : ℝ} (hab : a ≤ b) (h : D.IsVSeg g (Icc a b)) :
    ∃ δ > 0, ∃ F : ℂ → X, IsNatural D.charts F {z | z.im ∈ Ioo (a - δ) (b + δ) ∧ |z.re| < δ} ∧
      ∀ t ∈ Icc a b, F (t * I) = g t := by
  obtain ⟨δ, hδ, F, hF, hFg⟩ := IsHSeg.exists_strip (D := D.rotate) (g := fun t => g (-t))
    (neg_le_neg hab) (isHSeg_rotate.2 (by simpa using h))
  refine ⟨δ, hδ, fun z => F (I * z), (isNatural_turnChart.1 hF).mono fun z hz => ?_, fun t ht => ?_⟩
  · refine ⟨I * z, ?_, by linear_combination (-z) * I_mul_I⟩
    simp only [mem_ofPred_eq, mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add]
    exact ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩
  · have := hFg (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
    rw [neg_neg] at this
    rw [← this, show (((-t : ℝ) : ℂ)) = I * (t * I) by
      push_cast; linear_combination (-(t : ℂ)) * I_mul_I]

end FlatCover

end Surface
