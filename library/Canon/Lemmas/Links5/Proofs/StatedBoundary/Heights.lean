/-
The pictures of the boundary relations at standard heights.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Analysis.PeriodicReparam
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Pictures
import Canon.Lemmas.QuantumTrace.Unique.ArcPeel
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.StatedStack

/-!
# Boundary relations at standard heights

The pictures of the boundary relations stand at heights given by some change of heights.  Up to
isotopy of the tangles it can be taken to be `slotHeight`, and the tangles lie between the heights
`1/4` and `3/4`.

## Main results

* `Links5.exists_isExchangeIn_slotHeight`: exchanges of states.
* `Links5.exists_isArcUnionIn_slotHeight`: trivial arcs.
-/

noncomputable section

open Set Function Skein
open scoped Manifold ContDiff

namespace Links5

/-- Some change of heights with values near `1/2` takes the heights `f h` of the pictures to their
standard places. -/
theorem exists_isHeightChange_slotHeight {f : ℝ → ℝ} (hf : IsHeightChange f) :
    ∃ g : ℝ → ℝ, IsHeightChange g ∧ (∀ h ∈ Icc (-3 : ℝ) 3, g (f h) = slotHeight h) ∧
      ∀ t, g t ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  -- `f` with values on the whole line
  obtain ⟨σ, hσ, hd, hσf, c', d', -, -, hl, hr⟩ := SmoothReparam.exists_contDiff_eq_on_Icc
    (a := -3) (b := 3) (c := min (-4) (f (-3) - 1)) (d := max 4 (f 3 + 1)) hf.1
    (fun x _ => hf.2 x) (by simp; norm_num) (by norm_num) (by simp; norm_num) (by simp) (by simp)
  have hs (y) : y ∈ range σ := hσ.continuous.surjective
    (Filter.tendsto_id.congr' ((Filter.eventually_ge_atTop d').mono fun x hx => (hr x hx).symm))
    (Filter.tendsto_id.congr' ((Filter.eventually_le_atBot c').mono fun x hx => (hl x hx).symm)) y
  have hi : IsHeightChange (invFun σ) :=
    ⟨contDiff_iff_contDiffAt.2 fun y => MonotoneInterpolation.contDiffAt_invFun hσ hd (hs y),
      fun y => MonotoneInterpolation.deriv_invFun_pos hσ hd (hs y)⟩
  have hc : IsHeightChange (compressLine 1) :=
    ⟨contDiff_compressLine 1, deriv_compressLine_pos one_pos⟩
  have comp {u v : ℝ → ℝ} (hu : IsHeightChange u) (hv : IsHeightChange v) :
      IsHeightChange (v ∘ u) :=
    ⟨hv.1.comp hu.1, StatedStack.deriv_comp_pos hu.1 hv.1 hu.2 hv.2⟩
  refine ⟨_, comp hi (comp hc isHeightChange_slotHeight), fun h hh => ?_, fun t => ?_⟩
  · show slotHeight (compressLine 1 (invFun σ (f h))) = slotHeight h
    rw [← hσf h hh, MonotoneInterpolation.invFun_apply hd,
      compressLine_of_abs_le one_pos (abs_le.2 hh)]
  · have h := abs_lt.1 (abs_compressLine_lt one_pos (invFun σ t))
    show 1 / 2 + compressLine 1 (invFun σ t) / 16 ∈ _
    constructor <;> linarith [h.1, h.2]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {μ ν : ℤˣ} {g f f' : ℝ → ℝ}
  {ψ : EuclideanHalfSpace 2 → F} {T T' T₁ T₂ T₃ U U' U₁ U₂ U₃ : StatedSurfaceTangle (𝓡∂ 2) F}

/-- A change of heights carries a stated tangle to an isotopic one. -/
theorem exists_isotopicB_heightChange (hg : IsHeightChange g) (T : StatedSurfaceTangle (𝓡∂ 2) F) :
    ∃ U : StatedSurfaceTangle (𝓡∂ 2) F, T.IsotopicB U ∧
      U.1 = (Prod.map id g '' T.1.1, fun l => Prod.map id g '' T.1.2 l) := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  refine ⟨⟨_, n, m, _, _, σ, TangleStack.isTangleParam_push h hg.1 hg.2, ?_, ?_⟩,
    StatedTangle.isotopicB_of_heightChange hg.1 hg.2 rfl, rfl⟩
  · rw [hB, TangleStack.bandSystemSet_comp]
  · funext l
    rw [he, TangleStack.bandEnds_comp]

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A part of the pictures after a change of heights. -/
theorem image_heightChange (hf : ∀ h ∈ Icc (-3 : ℝ) 3, g (f h) = f' h)
    {A : Set (EuclideanHalfSpace 2 × ℝ)} (hA : A ⊆ Prod.snd ⁻¹' Icc (-3) 3) :
    Prod.map ψ f' '' A = Prod.map id g '' (Prod.map ψ f '' A) := by
  rw [image_image]
  exact image_congr fun p hp => Prod.ext rfl (hf _ (hA hp)).symm

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- States with two further ends after a change of heights. -/
theorem addEnds_heightChange (e : ℤˣ → Set (F × ℝ)) (A B : Set (F × ℝ)) :
    (fun l => Prod.map id g '' addEnds e A B μ ν l) =
      addEnds (fun l => Prod.map id g '' e l) (Prod.map id g '' A) (Prod.map id g '' B) μ ν := by
  simpa only [union_empty] using
    StatedStack.addEnds_image_union (Prod.map id g) e (fun _ => ∅) A B μ ν

/-- The heights of the upper end. -/
theorem upperEnd_subset : upperEnd ⊆ Prod.snd ⁻¹' Icc (-3) 3 := fun p hp => by
  have := abs_le.1 hp.2.2
  constructor <;> linarith

/-- The heights of the lower end. -/
theorem lowerEnd_subset : lowerEnd ⊆ Prod.snd ⁻¹' Icc (-3) 3 := fun p hp => by
  have := abs_le.1 hp.2.2
  constructor <;> linarith

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Consecutive ends after a change of heights. -/
theorem noEndBetween_heightChange (hg : IsHeightChange g)
    (hf : ∀ h ∈ Icc (-3 : ℝ) 3, g (f h) = f' h) {B : Set (F × ℝ)}
    (h : NoEndBetween (𝓡∂ 2) B (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd)) :
    NoEndBetween (𝓡∂ 2) (Prod.map id g '' B) (ψ 0) (Prod.map ψ f' '' lowerEnd)
      (Prod.map ψ f' '' upperEnd) := by
  rw [image_heightChange hf lowerEnd_subset, image_heightChange hf upperEnd_subset]
  simpa only [union_empty] using StatedStack.noEndBetween_push_union (W := ∅)
    (strictMono_of_deriv_pos hg.2) h fun _ h => h.elim

/-- The picture of an exchange of states after a change of heights. -/
theorem IsExchangeIn.heightChange (h : IsExchangeIn ψ f μ ν T₁ T₂ T₃) (hg : IsHeightChange g)
    (hf : ∀ h ∈ Icc (-3 : ℝ) 3, g (f h) = f' h)
    (h₁ : U₁.1 = (Prod.map id g '' T₁.1.1, fun l => Prod.map id g '' T₁.1.2 l))
    (h₂ : U₂.1 = (Prod.map id g '' T₂.1.1, fun l => Prod.map id g '' T₂.1.2 l))
    (h₃ : U₃.1 = (Prod.map id g '' T₃.1.1, fun l => Prod.map id g '' T₃.1.2 l)) :
    IsExchangeIn ψ f' μ ν U₁ U₂ U₃ := by
  have hi : Injective (Prod.map (id : F → F) g) :=
    injective_id.prodMap (strictMono_of_deriv_pos hg.2).injective
  have hb (A : Set (EuclideanHalfSpace 2 × ℝ)) :
      Prod.map ψ f' '' (A ∩ standardHalfBall) =
        Prod.map id g '' (Prod.map ψ f '' (A ∩ standardHalfBall)) :=
    image_heightChange hf fun p hp => hp.2.2
  have hb' : Prod.map ψ f' '' standardHalfBall =
      Prod.map id g '' (Prod.map ψ f '' standardHalfBall) :=
    image_heightChange hf fun p hp => hp.2
  have he := image_heightChange (ψ := ψ) hf upperEnd_subset
  have he' := image_heightChange (ψ := ψ) hf lowerEnd_subset
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h₁, hb, hb', ← image_inter hi, h.strands]
  · rw [h₃, hb, hb', ← image_inter hi, h.cap]
  · rw [h₁, h₃, hb', ← image_sdiff hi, ← image_sdiff hi, h.outside]
  · rw [h₁, h₂, h.bands]
  · rw [h₃]
    exact noEndBetween_heightChange hg hf h.gap
  · rw [h₁, h₃, he, he', h.states]
    exact addEnds_heightChange _ _ _
  · rw [h₂, h₃, he, he', h.states']
    exact addEnds_heightChange _ _ _

/-- **Exchanges of states at standard heights.**  Up to isotopy the pictures of an exchange of
states are at the heights `slotHeight`. -/
theorem exists_isExchangeIn_slotHeight (h : StatedTangle.IsStateExchange o μ ν T₁ T₂ T₃) :
    ∃ (ψ : EuclideanHalfSpace 2 → F) (U₁ U₂ U₃ : StatedSurfaceTangle (𝓡∂ 2) F),
      IsOrientedHalfDisc o ψ ∧ IsExchangeIn ψ slotHeight μ ν U₁ U₂ U₃ ∧
      T₁.IsotopicB U₁ ∧ T₂.IsotopicB U₂ ∧ T₃.IsotopicB U₃ ∧
      ∀ x ∈ U₁.1.1 ∪ U₃.1.1, x.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨ψ, f, hψ, hf, h⟩ := isStateExchange_iff.1 h
  obtain ⟨g, hg, hgf, hm⟩ := exists_isHeightChange_slotHeight hf
  obtain ⟨U₁, i₁, e₁⟩ := exists_isotopicB_heightChange hg T₁
  obtain ⟨U₂, i₂, e₂⟩ := exists_isotopicB_heightChange hg T₂
  obtain ⟨U₃, i₃, e₃⟩ := exists_isotopicB_heightChange hg T₃
  refine ⟨ψ, U₁, U₂, U₃, hψ, h.heightChange hg hgf e₁ e₂ e₃, i₁, i₂, i₃, ?_⟩
  rw [e₁, e₃, ← image_union]
  rintro _ ⟨x, -, rfl⟩
  exact hm x.2

/-- **Trivial arcs at standard heights.**  Up to isotopy the picture of a union with a trivial arc
is at the heights `slotHeight`. -/
theorem exists_isArcUnionIn_slotHeight (h : StatedTangle.IsTrivialArcUnion o μ ν T T') :
    ∃ (ψ : EuclideanHalfSpace 2 → F) (U U' : StatedSurfaceTangle (𝓡∂ 2) F),
      IsOrientedHalfDisc o ψ ∧ IsArcUnionIn ψ slotHeight μ ν U U' ∧
      T.IsotopicB U ∧ T'.IsotopicB U' ∧ ∀ x ∈ U'.1.1, x.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨ψ, f, hψ, hf, h⟩ := isTrivialArcUnion_iff.1 h
  obtain ⟨g, hg, hgf, hm⟩ := exists_isHeightChange_slotHeight hf
  obtain ⟨U, i, e⟩ := exists_isotopicB_heightChange hg T
  obtain ⟨U', i', e'⟩ := exists_isotopicB_heightChange hg T'
  have hi : Injective (Prod.map (id : F → F) g) :=
    injective_id.prodMap (strictMono_of_deriv_pos hg.2).injective
  have hr : returnArc ⊆ Prod.snd ⁻¹' Icc (-3) 3 := fun p hp => by
    have h0 : 0 ≤ p.1.1 0 := p.1.2
    have h1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hp.1] : p.1.1 1 * p.1.1 1 ≤ 1)
    have h2 := abs_le.1 hp.2
    constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  refine ⟨ψ, U, U', hψ, ⟨?_, ?_, ?_, ?_⟩, i, i', ?_⟩
  · rw [e, image_heightChange hgf fun p hp => hp.2]
    exact (disjoint_image_iff hi).2 h.disjoint
  · rw [e]
    exact noEndBetween_heightChange hg hgf h.gap
  · rw [e, e', image_heightChange hgf hr, h.bands, image_union]
  · rw [e, e', image_heightChange hgf upperEnd_subset, image_heightChange hgf lowerEnd_subset,
      h.states]
    exact addEnds_heightChange _ _ _
  · rw [e']
    rintro _ ⟨x, -, rfl⟩
    exact hm x.2

end Links5
