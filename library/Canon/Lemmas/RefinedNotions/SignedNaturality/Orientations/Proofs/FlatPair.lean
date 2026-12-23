/-
The circles before and after a handleslide, up to isotopy, on a flat frame.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.FrameExists
import Canon.Lemmas.FloerApplications.Signs.Slide.NiceModel
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.PushIsotopy
import Canon.Lemmas.FloerAnalysis.HS.NiceModelAdmissible
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.FlatFrame
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.PairProperties

/-!
# The pair of a handleslide on a flat frame

On a surface with one basepoint the circles before and after a handleslide are isotopic, off the
basepoint, to the circles of a flat frame and to those of its nice model.  These two families make
an admissible diagram.

## Main results

* `RefinedNotions.SignedNaturality.exists_isFlatFrame_pair`: the frame of a handleslide.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy
open FloerAnalysis.HS FarFloer.Signs FurtherTheory.FloerNaturality
open FloerTheory.BorderedUniqueness.Glue (isSmoothCircleIsotopy_of_ambient)

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Small parameters of the thin family of a frame. -/
theorem exists_isThinParam {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [CompactSpace S] {d : ℕ} {K : Set S} (B : SlideFrame S d K) : ∃ ν η, IsThinParam B ν η := by
  obtain ⟨hδ, b1, b2, -⟩ := widthBounds B
  have key : ∀ a {b : ℝ}, 0 < b → ∀ᶠ ν in 𝓝[>] (0 : ℝ), ν * a < b := fun a b hb =>
    nhdsWithin_le_nhds (((continuous_mul_const a).tendsto' 0 0 (zero_mul a)).eventually_lt_const hb)
  obtain ⟨ν, ⟨h1, h2, h3⟩, h0⟩ := (((key 1 (by norm_num : (0 : ℝ) < 1 / 2)).and
    ((key (oldWidth B) hδ).and (key (16 * outWidth B ^ 2)
      (mul_pos (by linarith) (by linarith) : 0 < oldWidth B * keptWidth B)))).and
        self_mem_nhdsWithin).exists
  obtain ⟨η, ⟨h4, h5⟩, h6⟩ := (((key 1 hδ).and (key 1 one_pos)).and self_mem_nhdsWithin).exists
  exact ⟨ν, η, h0, by linarith, h2.le, by linarith, h6, by linarith, by linarith⟩

variable {E : PointedDiagram}

/-- **The frame of a handleslide.** -/
theorem exists_isFlatFrame_pair (hk : E.k = 1) {c c' : Fin E.d → Circle → E.Surface}
    (hc : IsDiagramFamily E c) (hc' : IsDiagramFamily E c')
    (h : IsSmoothHandleslide (range E.w) c c') :
    ∃ (B : SlideFrame E.Surface E.d (range E.w)) (e δ : ℝ) (F : ℂ → ℂ)
      (χ : OpenPartialHomeomorph E.Surface ℂ), B.shape.IsPictureSmall e (frameMargin B) ∧
        e < B.δ ∧ 0 < δ ∧ IsFlatFrame B e δ F χ ∧
        IsSmoothCircleIsotopy (range E.w) c B.coreCurve ∧
        IsSmoothCircleIsotopy (range E.w) c' (niceAt B e 1) ∧
        IsJoinedPair E B.coreCurve (niceAt B e 1) := by
  have hs := fun {b : Fin E.d → Circle → E.Surface} (h : IsDiagramFamily E b) =>
    (isDiagramFamily_iff_isSystem hk).1 h
  have hK : IsClosed (range E.w) := (finite_range E.w).isClosed
  have := HeegaardFloer.SmoothEmbedding.isManifold_real E.Surface
  obtain ⟨B₀, π, hB, hslid, hother⟩ := exists_slideFrame hK hc.isSmoothEmbedding hc.disjoint
    (hs hc).disjoint_avoid h
  obtain ⟨e, he, heδ⟩ := (eventually_isPictureSmall B₀).exists
  obtain ⟨A, -, δ, hδ, F, χ, hF⟩ := exists_isFlatFrame B₀ he
  obtain ⟨ν, η, P⟩ := exists_isThinParam B₀
  -- circles carried along by the isotopy of the surface
  have hmove : ∀ {b : Fin E.d → Circle → E.Surface}, IsDiagramFamily E b →
      IsSmoothCircleIsotopy (range E.w) b (fun l => A.map 1 ∘ b l) ∧
        IsDiagramFamily E fun l => A.map 1 ∘ b l := fun {b} hb => by
    have hi := isSmoothCircleIsotopy_of_ambient A hb.isSmoothEmbedding hb.disjoint
      (disjoint_iUnion_right.2 fun l => ((hs hb).disjoint_avoid l).symm)
    refine ⟨hi, hb.move hK subset_rfl hi
      (fun l => (hb.isSmoothEmbedding l).diffeomorph_comp (A.map 1)) fun i j hij => ?_⟩
    simp only [range_comp]
    exact disjoint_image_of_injective (A.map 1).injective (hb.disjoint hij)
  -- the circles before the slide
  have hr : range (range ∘ B₀.coreCurve) = range (range ∘ c) := by
    rw [hB, ← comp_assoc, π.surjective.range_comp]
  have hic := (hs hc).isSmoothCircleIsotopy hr
  have hcore : IsDiagramFamily E B₀.coreCurve := hc.move hK subset_rfl hic
    B₀.isSmoothEmbedding_coreCurve fun i j hij => by
      rw [hB]
      exact hc.disjoint (π.injective.ne hij)
  -- the circles after it
  obtain ⟨hspec, hdisj⟩ := niceAt_spec he.pos heδ (right_mem_Icc.2 zero_le_one)
  have hin := MOV.isSmoothCircleIsotopy_trans (isSmoothCircleIsotopy_thinFamily P hslid hother)
    (isSmoothCircleIsotopy_thin_nice he.pos heδ P)
  have hnice : IsDiagramFamily E (niceAt B₀ e 1) :=
    hc'.move hK subset_rfl hin (fun l => (hspec l).1) hdisj
  obtain ⟨hi, hb⟩ := hmove hcore
  obtain ⟨hi', hb'⟩ := hmove hnice
  rw [← funext (niceAt_movedFrame B₀ A e 1)] at hi' hb'
  set B := movedFrame B₀ A
  have hx : CurveFamily.Crosses B.coreCurve (niceAt B e 1) := crosses_core_nice he.pos heδ
  have hic₁ := MOV.isSmoothCircleIsotopy_trans hic hi
  have hin₁ := MOV.isSmoothCircleIsotopy_trans hin hi'
  refine ⟨B, e, δ, F, χ, he, heδ, hδ, hF, hic₁, hin₁, hb, hb', hx, ?_, ?_⟩
  · obtain ⟨T, h₁, h₂, h₃, -⟩ := exists_niceTable (B := B) he heδ (W := range E.w) subset_rfl
      fun p hp => let ⟨m, hm, _⟩ := hb.component p hp
        ⟨_, mem_range_self m, hm⟩
    exact NiceModel.Realisation.isAdmissible (D := withCircles hb hb' hx)
      ⟨niceIndex B, T, h₁, h₂, fun x => .inl (h₃ x)⟩
  · exact .head ⟨hs hb, hs hc, .inl (MOV.isSmoothCircleIsotopy_symm hic₁)⟩
      (.head ⟨hs hc, hs hc', .inr h⟩ (.single ⟨hs hc', hs hb', .inl hin₁⟩))

end RefinedNotions.SignedNaturality
