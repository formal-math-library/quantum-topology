import Canon.Lemmas.Skein.TrivialCurve
import Canon.Lemmas.Surface.Annulus
import Canon.Sutured.DecomposingSurface
import Canon.Sutured.Models.BallLevels
import Canon.Sutured.Models.TwoSuturesNotTaut

/-!
# A disc between two sutures

In the ball with two parallel sutures, the part `R₋` of the boundary between them is an annulus.
The equatorial disc is a decomposing surface with its rim in this annulus, where it bounds no disc.

## Main definitions

* `Published5.SuturedDecomposition.Test.middleDisc`
-/

open Function Set Topology Manifold Sutured Sutured.Test
open scoped Manifold ContDiff

noncomputable section

namespace Published5.SuturedDecomposition.Test

/-- Over its rim, the neighbourhood of the equatorial disc stays between the sutures. -/
theorem narrowMap_strata {x : ClosedBall 2} (hx : x ∈ (𝓡∂ 2).boundary (ClosedBall 2)) (t : ℝ) :
    narrowMap 1 0 (x, t) ∈ twoSutures.rMinus ∧ narrowMap 1 0 (x, t) ∉ twoSutures.rPlus ∧
      narrowMap 1 0 (x, t) ∉ twoSutures.annuli := by
  have hn : ‖(narrowMap 1 0 (x, t)).val‖ = 1 := by
    have := (narrowMap_mem_boundary_iff 1 0 (x, t)).2 hx
    rwa [ClosedBall.boundary_eq] at this
  have hlt : |(narrowMap 1 0 (x, t)).val 2| < bandHeight (1 / 2) := by
    simp only [narrowMap, val_slice_height]
    rw [abs_lt, ← bandHeight_neg, bandHeight_lt_iff, bandHeight_lt_iff, signVal_one]
    have := abs_lt.1 (abs_meridianWidth_lt t)
    constructor <;> linarith [this.1, this.2]
  refine ⟨⟨hn, hlt.le⟩, fun h => ?_, fun hA => ?_⟩
  · linarith [h.2, bandHeight_lt_iff.2 (show (1 / 2 : ℝ) < 1 by norm_num)]
  · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 hA
    rw [← he] at hlt
    change |(sideCollar (sideOf i) p).val 2| < _ at hlt
    rw [abs_val_sideCollar_two, bandHeight_lt_iff, ← collarParam_neg_one,
      strictMono_collarParam.lt_iff_lt] at hlt
    exact hlt.not_ge hp.1

/-- The equatorial disc of the ball with two sutures. -/
def middleDisc : DecomposingSurface twoSutures where
  Surface := ClosedBall 2
  tube := narrowMap 1 0
  isDecomposingTube := by
    refine ⟨contMDiff_narrowMap 1 0, isOpenEmbedding_narrowMap 1 0, bijective_mfderiv_narrowMap 1 0,
      narrowMap_mem_boundary_iff 1 0,
      fun y hy => (show y ∈ (∅ : Set (ClosedBall 3)) from hy.2).elim,
      fun x hx t _ => ?_, fun i y hy => ?_⟩
    · obtain ⟨a, b, c⟩ := narrowMap_strata hx t
      obtain ⟨a', b', c'⟩ := narrowMap_strata hx 0
      exact ⟨iff_of_false b b', iff_of_true a a', iff_of_false c c'⟩
    · obtain ⟨⟨⟨x, t⟩, -, rfl⟩, hA⟩ := hy
      refine absurd (mem_iUnion.2 ⟨i, hA⟩) (narrowMap_strata (x := x) ?_ t).2.2
      obtain ⟨p, -, hp⟩ := hA
      exact (narrowMap_mem_boundary_iff 1 0 (x, t)).1
        (hp ▸ twoSutures.collar_subset i (mem_range_self p))

/-- Its rim is the equator. -/
theorem rim_middleDisc : middleDisc.carrier ∩ (𝓡∂ 3).boundary (ClosedBall 3) = levelCircle 0 := by
  have h0 : ∀ z, narrowMap 1 0 (rimPoint z, 0) = band (z, 0) := fun z => by
    rw [narrowMap_rimPoint, meridianWidth_zero, mul_zero, add_zero]
  ext q
  constructor
  · rintro ⟨⟨⟨x, t⟩, rfl : t = 0, rfl⟩, hq⟩
    have hx := (narrowMap_mem_boundary_iff 1 0 (x, 0)).1 hq
    rw [ClosedBall.boundary_eq] at hx
    obtain ⟨z, hz⟩ := exists_circle_eq hx
    obtain rfl : x = rimPoint z := ClosedBall.ext hz
    exact ⟨(z, 0), by simp, (h0 z).symm⟩
  · rintro ⟨⟨z, s⟩, ⟨-, rfl⟩, rfl⟩
    refine ⟨⟨(rimPoint z, 0), rfl, h0 z⟩, ?_⟩
    rw [ClosedBall.boundary_eq]
    exact norm_bandPoint _

/-- The equator bounds no disc in `R(γ)`. -/
theorem not_boundsDisk_equator : ¬ Surface.BoundsDisk (X := ↥twoSutures.surfaceR)
    (Subtype.val ⁻¹' {q | ‖q.val‖ = 1 ∧ q.val 2 = 0}) := by
  rintro ⟨f, hf, hC⟩
  have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  have heq : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      ‖(f z).1.val‖ = 1 ∧ (f z).1.val 2 = 0 := fun z hz => hC.subset (mem_image_of_mem f hz)
  have h0 : ∀ x : ClosedBall 3, ‖x.val‖ = 1 → x.val 2 = 0 → x ∈ twoSutures.rMinus :=
    fun x h1 h2 => ⟨h1, by rw [h2, abs_zero, ← bandHeight_zero, bandHeight_le_iff]; norm_num⟩
  have hR : ∀ z, (f z).1 ∈ twoSutures.rMinus := by
    have hp : IsPreconnected (range fun z => (f z).1) :=
      isPreconnected_range (continuous_subtype_val.comp hf.continuous)
    have hs := isPreconnected_iff_subset_of_disjoint_closed.1 hp _ _ twoSutures.isClosed_rPlus
      twoSutures.isClosed_rMinus (by rintro _ ⟨z, rfl⟩; exact (f z).2)
      (by rw [twoSutures.disjoint_rPlus_rMinus.inter_eq, inter_empty])
    refine hs.elim (fun h => ?_) fun h z => h (mem_range_self z)
    let z : Metric.closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
    obtain ⟨h1, h2⟩ := heq z (by simp [z])
    exact (disjoint_left.1 twoSutures.disjoint_rPlus_rMinus (h (mem_range_self z))
      (h0 _ h1 h2)).elim
  have hn : ∀ x : {x : ClosedBall 3 // horizontal x ≠ 0},
      horizontal x / (‖horizontal x‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 x.2)]
  have hh : Continuous fun x : {x : ClosedBall 3 // horizontal x ≠ 0} => horizontal x :=
    continuous_horizontal.comp continuous_subtype_val
  let p : C({x : ClosedBall 3 // horizontal x ≠ 0}, Circle) :=
    ⟨fun x => ⟨horizontal x / (‖horizontal x‖ : ℂ), hn x⟩, Continuous.subtype_mk
      (hh.div₀ (Complex.continuous_ofReal.comp hh.norm) fun x =>
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2)) hn⟩
  refine not_isTrivialCurve_of_injOn p ?_ ⟨fun z => ⟨(f z).1, horizontal_ne_zero (hR z)⟩,
    (IsEmbedding.subtypeVal.comp hf).codRestrict {x | horizontal x ≠ 0} _, rfl⟩
  have hp : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      (p ⟨(f z).1, horizontal_ne_zero (hR z)⟩ : ℂ) = horizontal (f z).1 := fun z hz => by
    obtain ⟨h1, h2⟩ := heq z hz
    have h3 := sum_sq_of_norm_eq_one h1
    have h4 : ‖horizontal (f z).1‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
      simpa [horizontal, h2] using h3
    show horizontal (f z).1 / (‖horizontal (f z).1‖ : ℂ) = _
    rw [h4, Complex.ofReal_one, div_one]
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
  have h5 : horizontal (f z).1 = horizontal (f w).1 := by
    rw [← hp z hz, ← hp w hw]; exact congrArg Subtype.val h
  refine Subtype.ext (ClosedBall.ext ?_)
  ext i
  fin_cases i
  exacts [congrArg Complex.re h5, congrArg Complex.im h5, (heq z hz).2.trans (heq w hw).2.symm]

/-- So no curve of the disc bounds a disc in `R(γ)`. -/
theorem not_boundsDisk_of_subset_middleDisc {C : Set (ClosedBall 3)} (hC : C ⊆ middleDisc.carrier) :
    ¬ Surface.BoundsDisk (X := ↥twoSutures.surfaceR) (Subtype.val ⁻¹' C) := by
  intro h
  have h1 := (h.image IsEmbedding.subtypeVal).isSimpleClosedCurve
  have h2 : (Subtype.val '' (Subtype.val ⁻¹' C : Set twoSutures.surfaceR) : Set (ClosedBall 3)) ⊆
      levelCircle 0 := by
    rintro _ ⟨x, hx, rfl⟩
    refine rim_middleDisc.le ⟨hC hx, ?_⟩
    rw [twoSutures.boundary_eq]
    exact .inl (.inl x.2)
  obtain ⟨e⟩ := nonempty_levelCircle_homeomorph 0
  have h3 := Surface.Annulus.eq_of_subset ⟨fun z => (e.symm z).1,
    IsEmbedding.subtypeVal.comp e.symm.isEmbedding, by
      rw [range_comp' Subtype.val e.symm, e.symm.surjective.range_eq, image_univ,
        Subtype.range_coe]⟩ h1 h2
  have h4 := congrArg (fun A => (Subtype.val ⁻¹' A : Set twoSutures.surfaceR)) h3
  simp only [preimage_image_eq _ Subtype.val_injective, levelCircle_eq, bandHeight_zero] at h4
  exact not_boundsDisk_equator (h4 ▸ h)

end Published5.SuturedDecomposition.Test
