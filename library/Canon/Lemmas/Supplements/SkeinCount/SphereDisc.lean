/-
The discs about zero in the Riemann sphere, as copies of the closed unit disc.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicRestrict
import Canon.Lemmas.FurtherProofs.SkeinCount.Unbordered
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# Discs in the Riemann sphere

Division by `r` carries the open disc of radius `r` about zero in the Riemann sphere to the open
unit disc.  It is a holomorphic open embedding into the closed unit disc.

## Main results

* `Supplements.SphereDisc.isHolomorphic_of_contMDiffOn`: maps to the closed disc are holomorphic
  if their values are holomorphic functions.
* `Supplements.SphereDisc.isHolomorphic_shrink`: division by `r` is holomorphic.
* `Supplements.SphereDisc.isOpenEmbedding_shrink`: it is an open embedding.
-/

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.SphereDisc

open SkeinCount Canon.Models.CayleyDisc EuclideanHalfSpace BorderedRiemannSurface
open SkeinsOnBranes.Disc (middle)
open Canon.Models.RiemannSphereOnePoint

/-- A map of a Riemann surface to the closed disc is holomorphic on an open set if its value is a
holomorphic function there. -/
theorem isHolomorphic_of_contMDiffOn {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R]
    [RiemannSurface R] {O : Opens (Unbordered R)} {f : Unbordered R → Surface}
    (h : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (fun x : R => val (f x))
      {x : R | (show Unbordered R from x) ∈ O}) :
    IsHolomorphic fun p : O => f p := by
  have hi : IsInducing val := IsInducing.subtypeVal
  refine ⟨hi.continuous_iff.2 (continuousOn_iff_continuous_domRestrict.1 h.continuousOn), ?_⟩
  rintro e he _ ⟨c, rfl⟩
  obtain ⟨x, hx⟩ := mem_iUnion.1 he
  obtain rfl := mem_singleton_iff.1 hx
  refine isHolomorphicInside_of_eventuallyEq fun z hz hs => ?_
  have ho := (((chartAt (EuclideanHalfSpace 2) (x : Unbordered R)).subtypeRestr
    ⟨x⟩).open_target.mem_nhds hs.1)
  -- the point and its coordinate
  let x' : R := (x : Unbordered R)
  let a : ℂ := -(Complex.I - chartAt ℂ x' x')
  have hsymm (w : ℂ) (hw : 0 ≤ w.im) : (chartAt (EuclideanHalfSpace 2) (x : Unbordered R)).symm
      (ofComplex w) = (chartAt ℂ x').symm (w + a) := by
    show (chartAt ℂ x').symm (toComplex (ofComplex w) + _) = _
    rw [toComplex_ofComplex hw]
    rfl
  have ht : z + a ∈ (chartAt ℂ x').target := by
    obtain ⟨-, -, h1⟩ := OpenPartialHomeomorph.subtypeRestr_target_subset _ _ hs.1
    have h1 : toComplex (ofComplex z) + a ∈ (chartAt ℂ x').target := h1
    rwa [toComplex_ofComplex hz.le] at h1
  have hm : (show Unbordered R from (chartAt ℂ x').symm (z + a)) ∈ O := by
    rw [← hsymm z hz.le, ← subtypeRestr_symm_coe x hs.1]
    exact Subtype.property _
  have hd : DifferentiableAt ℂ (fun w => val (f ((chartAt ℂ x').symm (w + a)))) z := by
    have h1 : ContDiffAt ℂ ω (fun w => val (f ((chartAt ℂ x').symm w))) (z + a) :=
      ((h.contMDiffAt (O.isOpen.mem_nhds hm)).comp (z + a) (contMDiffOn_chart_symm.contMDiffAt
        ((chartAt ℂ x').open_target.mem_nhds ht))).contDiffAt
    exact (h1.comp z (contDiffAt_id.add contDiffAt_const)).differentiableAt (by simp)
  have hv : val (f ((chartAt (EuclideanHalfSpace 2) (x : Unbordered R)).symm (ofComplex z))) ≠
      centre c := subtypeRestr_symm_coe x hs.1 ▸ hs.2
  rw [hsymm z hz.le] at hv
  refine ⟨fun w => cayley c (val (f ((chartAt ℂ x').symm (w + a)))),
    ((hd.const_add _).const_mul _).div (hd.const_sub _) (sub_ne_zero.2 hv.symm), ?_⟩
  filter_upwards [continuous_ofComplex.continuousAt.eventually ho,
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw hw'
  rw [← hsymm w (le_of_lt hw'), ← subtypeRestr_symm_coe x hw]
  exact toComplex_chart c _

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The point of the closed unit disc that goes to `z` when the disc is stretched by `r`; points
outside the disc of radius `r` are moved to its boundary. -/
def shrink (r : ℝ) (x : Unbordered (OnePoint ℂ)) : Surface :=
  (show OnePoint ℂ from x).elim middle fun z => ⟨z / (max r ‖z‖ : ℝ), mem_closedBall_zero_iff.2 (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ((norm_nonneg z).trans (le_max_right _ _))]
    exact div_le_one_of_le₀ (le_max_right _ _) ((norm_nonneg z).trans (le_max_right _ _)))⟩

/-- The value of the map to the unit disc on the disc of radius `r`. -/
theorem val_shrink {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r) :
    val (shrink r (show OnePoint ℂ from z)) = z / r := by
  show z / (max r ‖z‖ : ℝ) = _
  rw [max_eq_left hz]

/-- The open disc of radius `r` in the sphere. -/
def ball (r : ℝ) : Opens (Unbordered (OnePoint ℂ)) :=
  ⟨show Set (OnePoint ℂ) from (fun z : ℂ => (z : OnePoint ℂ)) '' Metric.ball 0 r,
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball⟩

/-- On the open disc of radius `r` the map to the unit disc is holomorphic. -/
theorem isHolomorphic_shrink (r : ℝ) : IsHolomorphic fun p : ball r => shrink r p := by
  refine isHolomorphic_of_contMDiffOn ?_
  have h : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (fun x : OnePoint ℂ => chartZero x / r) chartZero.source :=
    (contDiff_id.div_const (r : ℂ)).contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas chartZero_mem_atlas))
  refine (h.mono ?_).congr ?_
  · rintro _ ⟨z, -, rfl⟩
    exact chartZero_source ▸ mem_range_self z
  · rintro _ ⟨z, hz, rfl⟩
    exact (val_shrink (mem_ball_zero_iff.1 hz).le).trans (by rw [chartZero_coe])

/-- The map to the unit disc embeds the open disc of radius `r`. -/
theorem isOpenEmbedding_shrink {r : ℝ} (hr : 0 < r) :
    IsOpenEmbedding fun p : ball r => shrink r p := by
  have hs : ball r ≤ ⟨chartZero.source, chartZero.open_source⟩ := by
    rintro _ ⟨z, -, rfl⟩
    show _ ∈ chartZero.source
    rw [chartZero_source]
    exact mem_range_self z
  have h := ((Homeomorph.mulRight₀ (r : ℂ)⁻¹ (inv_ne_zero (Complex.ofReal_ne_zero.2 hr.ne'))
    ).isOpenEmbedding.comp chartZero.isOpenEmbedding_restrict).comp (Opens.isOpenEmbedding_of_le hs)
  have e : (fun p : ball r => val (shrink r p)) = fun p : ball r =>
      chartZero (show OnePoint ℂ from (p : Unbordered (OnePoint ℂ))) * (r : ℂ)⁻¹ := by
    funext ⟨_, z, hz, rfl⟩
    exact (val_shrink (mem_ball_zero_iff.1 hz).le).trans
      ((div_eq_mul_inv _ _).trans (congrArg (· * (r : ℂ)⁻¹) (chartZero_coe z).symm))
  have h1 : IsOpenEmbedding (val ∘ fun p : ball r => shrink r p) := by
    show IsOpenEmbedding fun p : ball r => val (shrink r p)
    rw [e]
    exact h
  have hi : IsEmbedding val := IsEmbedding.subtypeVal
  refine ⟨hi.of_comp_iff.1 h1.isEmbedding, ?_⟩
  convert h1.isOpen_range.preimage continuous_val using 1
  exact Set.ext fun q => ⟨fun ⟨p, h⟩ => ⟨p, congrArg val h⟩, fun ⟨p, h⟩ => ⟨p, val_injective h⟩⟩

end Supplements.SphereDisc

end
