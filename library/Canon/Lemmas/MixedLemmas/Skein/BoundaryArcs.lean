/-
Two smooth curves in the boundary of a surface which meet running in the same direction.
-/
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Arcs of the boundary of a surface

Near a parameter where its speed does not vanish, a smooth curve in the boundary of a surface runs
through all points of the boundary.  So another curve in the boundary, followed back from a common
point at which both run in the same direction, stays on the first curve up to its starting point.

## Main definitions

* `MixedLemmas.Skein.edgeSpeed γ s`: the speed of the curve `γ` along the boundary.

## Main results

* `MixedLemmas.Skein.exists_reparam_near`: the change of parameter near a common point.
* `MixedLemmas.Skein.image_Icc_subset_of_edgeSpeed_mul_pos`: the second arc lies on the first.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {γ γ' : ℝ → F}

/-- The speed of the curve `γ` along the boundary: the derivative of its second coordinate in the
preferred chart. -/
def edgeSpeed (γ : ℝ → F) (s : ℝ) : ℝ :=
  deriv (fun x => extChartAt (𝓡∂ 2) (γ s) (γ x) 1) s

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The second coordinate of a smooth curve, in the preferred chart at one of its points. -/
theorem hasStrictDerivAt_extChartAt_one (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (s : ℝ) :
    HasStrictDerivAt (fun x => extChartAt (𝓡∂ 2) (γ s) (γ x) 1) (edgeSpeed γ s) s := by
  have h1 : ContDiffAt ℝ ∞ (fun x => extChartAt (𝓡∂ 2) (γ s) (γ x)) s :=
    ((contMDiffAt_extChartAt' (mem_chart_source _ (γ s))).comp s (hγ s)).contDiffAt
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp s h1).hasStrictDerivAt
    (by simp)

/-- **The change of parameter near a common point.**  If two smooth curves in the boundary meet and
the speed of the first one does not vanish there, the second one runs along the first. -/
theorem exists_reparam_near (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hγ' : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ') (hb : ∀ x, (𝓡∂ 2).IsBoundaryPoint (γ x))
    (hb' : ∀ x, (𝓡∂ 2).IsBoundaryPoint (γ' x)) {r s : ℝ} (he : γ r = γ' s)
    (hd : edgeSpeed γ r ≠ 0) :
    ∃ θ : ℝ → ℝ, θ s = r ∧ HasDerivAt θ (edgeSpeed γ' s / edgeSpeed γ r) s ∧
      ∀ᶠ x in 𝓝 s, γ' x = γ (θ x) := by
  have hf := hasStrictDerivAt_extChartAt_one hγ r
  have hg := hasStrictDerivAt_extChartAt_one hγ' s
  rw [← he] at hg
  set f : ℝ → ℝ := fun x => extChartAt (𝓡∂ 2) (γ r) (γ x) 1
  set g : ℝ → ℝ := fun x => extChartAt (𝓡∂ 2) (γ r) (γ' x) 1
  have hfg : f r = g s := by simp only [f, g, he]
  have hl := hf.to_localInverse hd
  have hgc : Tendsto g (𝓝 s) (𝓝 (f r)) := hfg ▸ hg.hasDerivAt.continuousAt
  have hr : hf.localInverse f _ r hd (g s) = r := by
    rw [← hfg]
    exact (hf.hasStrictFDerivAt_equiv hd).localInverse_apply_image
  have hθ : HasDerivAt (hf.localInverse f _ r hd ∘ g) (edgeSpeed γ' s / edgeSpeed γ r) s := by
    rw [div_eq_inv_mul]
    exact HasDerivAt.comp s (hfg ▸ hl.hasDerivAt) hg.hasDerivAt
  refine ⟨hf.localInverse f _ r hd ∘ g, hr, hθ, ?_⟩
  have hs : ∀ {δ : ℝ → F} {x : ℝ}, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ δ → δ x = γ r →
      ∀ᶠ y in 𝓝 x, δ y ∈ (chartAt (EuclideanHalfSpace 2) (γ r)).source := fun hδ hx =>
    hδ.continuous.continuousAt.eventually_mem
      ((chartAt _ _).open_source.mem_nhds (hx ▸ mem_chart_source _ _))
  have hθc : Tendsto (hf.localInverse f _ r hd ∘ g) (𝓝 s) (𝓝 r) := by
    simpa only [Function.comp_apply, hr] using hθ.continuousAt.tendsto
  filter_upwards [hgc.eventually (hf.eventually_right_inverse hd), hs hγ' he.symm,
    hθc.eventually (hs hγ rfl)] with x h1 h2 h3
  refine (extChartAt (𝓡∂ 2) (γ r)).injOn (by simpa using h2) (by simpa using h3) ?_
  ext i
  fin_cases i
  · exact ((HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero h2).1 (hb' x)).trans
      ((HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero h3).1 (hb _)).symm
  · exact h1.symm

/-- **Two arcs of the boundary with a common end.**  Let the arcs `γ` on `[0, t]` and `γ'` on
`[0, t']` lie in the boundary, stop at the same point and run there in the same direction.  If the
speed of `γ` does not vanish, and `γ'` does not pass through the ends of `γ` before it stops, it
lies on `γ`. -/
theorem image_Icc_subset_of_edgeSpeed_mul_pos [T2Space F] (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hγ' : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ') (hb : ∀ x, (𝓡∂ 2).IsBoundaryPoint (γ x))
    (hb' : ∀ x, (𝓡∂ 2).IsBoundaryPoint (γ' x)) {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t')
    (he : γ t = γ' t') (hd : ∀ r ∈ Icc 0 t, edgeSpeed γ r ≠ 0)
    (hs : 0 < edgeSpeed γ t * edgeSpeed γ' t')
    (h0 : ∀ s ∈ Ioo 0 t', γ' s ≠ γ 0) (h1 : ∀ s ∈ Ioo 0 t', γ' s ≠ γ t) :
    γ' '' Icc 0 t' ⊆ γ '' Icc 0 t := by
  have hK : IsClosed (γ' ⁻¹' (γ '' Icc 0 t)) :=
    (isCompact_Icc.image hγ.continuous).isClosed.preimage hγ'.continuous
  set U := γ' ⁻¹' (γ '' Ioo 0 t) with hU
  have hUK : closure U ⊆ γ' ⁻¹' (γ '' Icc 0 t) :=
    closure_minimal (preimage_mono (image_mono Ioo_subset_Icc_self)) hK
  have hUo : IsOpen U := by
    refine isOpen_iff_mem_nhds.2 fun s hsU => ?_
    obtain ⟨r, hr, hrs⟩ := hsU
    obtain ⟨θ, hθ, hθd, hev⟩ :=
      exists_reparam_near hγ hγ' hb hb' hrs (hd r (Ioo_subset_Icc_self hr))
    filter_upwards [hev, hθd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (hθ ▸ hr))]
      with x hx h
    exact ⟨θ x, h, hx.symm⟩
  have hsub : Ioo 0 t' ⊆ U := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset hUo ?_ fun s hs => ?_
    · obtain ⟨θ, hθ, hθd, hev⟩ := exists_reparam_near hγ hγ' hb hb' he (hd t ⟨ht.le, le_rfl⟩)
      have hpos : 0 < edgeSpeed γ' t' / edgeSpeed γ t :=
        div_pos_iff.2 ((pos_and_pos_or_neg_and_neg_of_mul_pos hs).imp And.symm And.symm)
      have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun x => θ x - t) (x₀ := t')
        ((hθd.sub_const t).deriv ▸ hpos) (sub_eq_zero.2 hθ)
      have hall := ((hsign.and (hev.and ((hθd.continuousAt.eventually_mem (Ioi_mem_nhds
        (hθ ▸ ht))).and (Ioi_mem_nhds ht')))).filter_mono (nhdsWithin_le_nhds (s := Iio t'))).and
          self_mem_nhdsWithin
      obtain ⟨x, ⟨hx, hxe, hx0, hx0'⟩, hxt⟩ := hall.exists
      rw [sign_neg (sub_neg.2 hxt), sign_eq_neg_one_iff, sub_neg] at hx
      exact ⟨x, ⟨hx0', hxt⟩, θ x, ⟨hx0, hx⟩, hxe.symm⟩
    · obtain ⟨r, hr, hrs⟩ := hUK hs.1
      refine ⟨r, ⟨hr.1.lt_of_ne ?_, hr.2.lt_of_ne ?_⟩, hrs⟩
      · rintro rfl
        exact h0 s hs.2 hrs.symm
      · rintro rfl
        exact h1 s hs.2 hrs.symm
  rw [image_subset_iff, ← closure_Ioo ht'.ne]
  exact (closure_mono hsub).trans hUK

end MixedLemmas.Skein
