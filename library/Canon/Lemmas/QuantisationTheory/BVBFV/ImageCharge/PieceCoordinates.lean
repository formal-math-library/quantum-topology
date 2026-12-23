/-
Forms on pairs of pieces in coordinates of the points.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossSmooth
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPairDifferential
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamExtension
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CollarForm
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CrossLeaf

/-!
# Forms on pairs in coordinates

In coordinates of two pieces a form on their pairs is a form on pairs of vectors of the model
space, and a form on pairs of points at a seam point a family at the seam.  Cut off away from the
diagonal both extend smoothly to all coordinates.  When maps of a glued manifold give the arguments
of the coordinates, the glued form is the pull-back of this form by them.

## Main definitions

* `QuantisationTheory.BVBFV.piecePairForm`, `QuantisationTheory.BVBFV.seamPairForm`: the forms in
  coordinates.

## Main results

* `QuantisationTheory.BVBFV.exists_contDiff_piecePairForm`, `exists_seamFamily_cut`: the extensions.
* `QuantisationTheory.BVBFV.eq_pullback_piecePairForm`: the glued form.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- **Extension from a quadrant.**  A map smooth where two of the coordinates are not negative
agrees there with a smooth map. -/
theorem exists_contDiff_extension_quadrant {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : (E × ℝ) × ℝ → V}
    (hf : ContDiffOn ℝ ∞ f (((univ : Set E) ×ˢ Ici (0 : ℝ)) ×ˢ Ici (0 : ℝ))) :
    ∃ g : (E × ℝ) × ℝ → V, ContDiff ℝ ∞ g ∧
      ∀ p, ∀ a : ℝ, 0 ≤ a → ∀ b : ℝ, 0 ≤ b → g ((p, a), b) = f ((p, a), b) := by
  have hS : Convex ℝ ((univ : Set E) ×ˢ Ici (0 : ℝ)) := convex_univ.prod (convex_Ici 0)
  obtain ⟨g₁, hg₁, he₁⟩ := SeeleyExtension.exists_contDiffOn_extension_Ici hS
    ⟨(0, 1), by rw [interior_prod_eq, interior_univ, interior_Ici]; exact ⟨trivial, by norm_num⟩⟩
    (isClosed_univ.prod isClosed_Ici) 0 hf
  have hσ : ContDiff ℝ ∞ fun q : (E × ℝ) × ℝ => ((q.1.1, q.2), q.1.2) :=
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst)
  obtain ⟨g₂, hg₂, he₂⟩ := SeeleyExtension.exists_contDiffOn_extension_Ici
    (convex_univ (𝕜 := ℝ) (E := E × ℝ)) ⟨0, by simp⟩ isClosed_univ 0
    (f := fun q : (E × ℝ) × ℝ => g₁ ((q.1.1, q.2), q.1.2))
    (hg₁.comp hσ.contDiffOn fun q hq => ⟨⟨mem_univ _, hq.2⟩, mem_univ _⟩)
  refine ⟨fun q => g₂ ((q.1.1, q.2), q.1.2),
    contDiffOn_univ.1 (hg₂.comp hσ.contDiffOn fun q _ => ⟨mem_univ _, mem_univ _⟩),
    fun p a ha b hb => ?_⟩
  show g₂ ((p, b), a) = _
  rw [he₂ _ (mem_univ _) a ha]
  exact he₁ (p, a) ⟨mem_univ _, ha⟩ b hb

variable {n k : ℕ} {Q₁ Q₂ P : PolarisedManifold n}

/-- A form on pairs of two pieces in coordinates of the two points. -/
def piecePairForm
    (η : (z : Q₁.M × Q₂.M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin k]→L[ℝ] ℝ)
    (x₀ : Q₁.M) (Φ : PointVector n → PointVector n) (y₀ : Q₂.M)
    (Ψ : PointVector n → PointVector n) (q : PointVector n × PointVector n) :
    (PointVector n × PointVector n) [⋀^Fin k]→L[ℝ] ℝ :=
  (show (PointVector n × PointVector n) [⋀^Fin k]→L[ℝ] ℝ from
    η ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ q.1),
      (extChartAt (𝓡∂ (n + 1)) y₀).symm (Ψ q.2))).compContinuousLinearMap
    ((collarTangent x₀ Φ q.1).prodMap (collarTangent y₀ Ψ q.2))

/-- The pairs of coordinates with both heights not negative. -/
def pairQuadrant : Set (PointVector n × PointVector n) :=
  {q | 0 ≤ q.1 0 ∧ 0 ≤ q.2 0}

/-- **The cut-off form in coordinates extends smoothly.** -/
theorem exists_contDiff_piecePairForm
    {η : (z : Q₁.M × Q₂.M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin k]→L[ℝ] ℝ}
    {O : Set (Q₁.M × Q₂.M)}
    (hη : ∀ z ∈ O, ∀ x₀ y₀, z ∈ (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, y₀)).source →
      ContDiffWithinAt ℝ ∞ (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, y₀) η)
        (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, y₀) z))
    {x₀ : Q₁.M} {y₀ : Q₂.M} {Φ Ψ : PointVector n → PointVector n} {T T' : Set (PointVector n)}
    (hT : IsOpen T) (hT' : IsOpen T') (hΦ : ContDiffOn ℝ ∞ Φ T) (hΨ : ContDiffOn ℝ ∞ Ψ T')
    (hmem : ∀ u ∈ T, 0 ≤ u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hmem' : ∀ u ∈ T', 0 ≤ u 0 → Ψ u ∈ (extChartAt (𝓡∂ (n + 1)) y₀).target)
    {κ κ' : PointVector n → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκ' : ContDiff ℝ ∞ κ')
    (hκT : tsupport κ ⊆ T) (hκT' : tsupport κ' ⊆ T')
    (hsep : ∀ u ∈ tsupport κ, ∀ w ∈ tsupport κ', 0 ≤ u 0 → 0 ≤ w 0 →
      ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u), (extChartAt (𝓡∂ (n + 1)) y₀).symm (Ψ w)) ∈ O) :
    ∃ g : PointVector n × PointVector n → (PointVector n × PointVector n) [⋀^Fin k]→L[ℝ] ℝ,
      ContDiff ℝ ∞ g ∧ ∀ q ∈ pairQuadrant,
        g q = (κ q.1 * κ' q.2) • piecePairForm η x₀ Φ y₀ Ψ q := by
  set F : PointVector n × PointVector n → (PointVector n × PointVector n) [⋀^Fin k]→L[ℝ] ℝ :=
    fun q => (κ q.1 * κ' q.2) • piecePairForm η x₀ Φ y₀ Ψ q
  have hF : ContDiffOn ℝ ∞ F pairQuadrant := fun q hq => by
    by_cases hs : q.1 ∈ tsupport κ ∧ q.2 ∈ tsupport κ'
    swap
    · refine (contDiffWithinAt_const
        (c := (0 : (PointVector n × PointVector n) [⋀^Fin k]→L[ℝ] ℝ))).congr_of_eventuallyEq ?_ ?_
      · rcases not_and_or.1 hs with h | h
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt.preimage_mem_nhds
            ((isClosed_tsupport κ).isOpen_compl.mem_nhds h))] with r hr
          simp [F, image_eq_zero_of_notMem_tsupport (show r.1 ∉ tsupport κ from hr)]
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
            ((isClosed_tsupport κ').isOpen_compl.mem_nhds h))] with r hr
          simp [F, image_eq_zero_of_notMem_tsupport (show r.2 ∉ tsupport κ' from hr)]
      · rcases not_and_or.1 hs with h | h <;> simp [F, image_eq_zero_of_notMem_tsupport h]
    set D := pairQuadrant ∩ T ×ˢ T'
    have hq1 := hκT hs.1
    have hq2 := hκT' hs.2
    have hin := hsep _ hs.1 _ hs.2 hq.1 hq.2
    set z₀ := ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ q.1), (extChartAt (𝓡∂ (n + 1)) y₀).symm (Ψ q.2))
    have hsrc : z₀ ∈ (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, y₀)).source := by
      rw [extChartAt_prod]
      exact ⟨(extChartAt (𝓡∂ (n + 1)) x₀).map_target (hmem _ hq1 hq.1),
        (extChartAt (𝓡∂ (n + 1)) y₀).map_target (hmem' _ hq2 hq.2)⟩
    have hz : extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, y₀) z₀ = (Φ q.1, Ψ q.2) := by
      rw [extChartAt_prod]
      exact Prod.ext ((extChartAt (𝓡∂ (n + 1)) x₀).right_inv (hmem _ hq1 hq.1))
        ((extChartAt (𝓡∂ (n + 1)) y₀).right_inv (hmem' _ hq2 hq.2))
    have hmaps : MapsTo (fun q : PointVector n × PointVector n => (Φ q.1, Ψ q.2)) D
        (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))) := fun r hr => by
      rw [ModelWithCorners.range_prod]
      exact ⟨extChartAt_target_subset_range x₀ (hmem _ hr.2.1 hr.1.1),
        extChartAt_target_subset_range y₀ (hmem' _ hr.2.2 hr.1.2)⟩
    have hd := hΦ.fderiv_of_isOpen hT (m := ∞) le_rfl
    have hd' := hΨ.fderiv_of_isOpen hT' (m := ∞) le_rfl
    have hform := hη _ hin x₀ y₀ hsrc
    rw [hz] at hform
    have h0 := hform.comp q (((hΦ.contDiffAt (hT.mem_nhds hq1)).comp q contDiffAt_fst).prodMk
      ((hΨ.contDiffAt (hT'.mem_nhds hq2)).comp q contDiffAt_snd)).contDiffWithinAt hmaps
    have hlin := ((ContinuousLinearMap.prodMapL ℝ (PointVector n) (PointVector n) (PointVector n)
      (PointVector n)).contDiff.contDiffAt.comp q
        (((hd.contDiffAt (hT.mem_nhds hq1)).comp q contDiffAt_fst).prodMk
          ((hd'.contDiffAt (hT'.mem_nhds hq2)).comp q contDiffAt_snd))).contDiffWithinAt (s := D)
    have h1 := Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt
      |>.comp_contDiffWithinAt q (h0.prodMk hlin)
    refine ((((hκ.comp contDiff_fst).mul (hκ'.comp contDiff_snd)).contDiffWithinAt.smul h1).congr
      (fun r hr => ?_) ?_).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds ((hT.prod hT').mem_nhds ⟨hq1, hq2⟩)))
    all_goals
      simp only [F, Pi.smul_apply', comp_apply]
      refine congrArg _ ?_
      rw [piecePairForm, Manifold.formInChartB, extChartAt_prod]
      refine ContinuousAlternatingMap.ext fun v => congrArg (η _) (funext fun i => ?_)
      rw [tangentCoordChange_prod (I := 𝓡∂ (n + 1)) (J := 𝓡∂ (n + 1)) (p := (x₀, y₀))]
      · rfl
      all_goals
        first
          | exact ⟨(extChartAt (𝓡∂ (n + 1)) x₀).map_target (hmem _ hq1 hq.1),
              mem_extChartAt_source _⟩
          | exact ⟨(extChartAt (𝓡∂ (n + 1)) y₀).map_target (hmem' _ hq2 hq.2),
              mem_extChartAt_source _⟩
          | exact ⟨(extChartAt (𝓡∂ (n + 1)) x₀).map_target (hmem _ hr.2.1 hr.1.1),
              mem_extChartAt_source _⟩
          | exact ⟨(extChartAt (𝓡∂ (n + 1)) y₀).map_target (hmem' _ hr.2.2 hr.1.2),
              mem_extChartAt_source _⟩
  -- straighten the quadrant
  let P₀ : PointVector n →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (n + 1))
  let A : ((SeamVector n × SeamVector n) × ℝ) × ℝ → PointVector n × PointVector n :=
    fun r => (polarPoint r.1.2 r.1.1.1, polarPoint r.2 r.1.1.2)
  have hA : ContDiff ℝ ∞ A := by
    refine ContDiff.prodMk ?_ ?_ <;> unfold polarPoint <;> fun_prop
  obtain ⟨g, hg, hge⟩ := exists_contDiff_extension_quadrant (f := F ∘ A)
    (hF.comp hA.contDiffOn fun r hr => ⟨by simpa [A] using hr.1.2, by simpa [A] using hr.2⟩)
  refine ⟨fun q => g (((horizontal q.1, horizontal q.2), q.1 0), q.2 0), hg.comp
    ((((horizontal.contDiff.comp contDiff_fst).prodMk
      (horizontal.contDiff.comp contDiff_snd)).prodMk
      (P₀.contDiff.comp contDiff_fst)).prodMk (P₀.contDiff.comp contDiff_snd)), fun q hq => ?_⟩
  beta_reduce
  rw [hge _ _ hq.1 _ hq.2]
  have hid : ∀ u : PointVector n, polarPoint (u 0) (horizontal u) = u := fun u =>
    PiLp.ext fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp [polarPoint]
  simp [A, F, hid]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (SeamVector n) S] [IsManifold (𝓡 n) ∞ S]

/-- A form on pairs at coordinates of a point and a seam point. -/
def seamPairForm (η : Q₁.PairForm n) (j : S → Q₁.M) (x₀ : Q₁.M)
    (Φ : PointVector n → PointVector n) (w : PointVector n) (s : S) :
    (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ :=
  (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
    η ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ w), j s)).compContinuousLinearMap
    ((collarTangent x₀ Φ w).prodMap
      (show SeamVector n →L[ℝ] PointVector n from mfderiv (𝓡 n) (𝓡∂ (n + 1)) j s))

/-- In a chart it is the collar leg. -/
theorem familyReading_seamPairForm (η : Q₁.PairForm n) {j : S → Q₁.M}
    (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j) {x₀ : Q₁.M} {Φ : PointVector n → PointVector n}
    {c : S} {u : PointVector n} {z : SeamVector n}
    (hu : Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target) (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    familyReading (seamPairForm η j x₀ Φ) c (u, z) = collarLeg η j x₀ Φ c (u, z) := by
  rw [collarLeg_apply η hj hu hz]
  exact ContinuousAlternatingMap.ext fun v => rfl

/-- **A cut-off family at the seam extends smoothly.** -/
theorem exists_seamFamily_cut [T2Space S] [CompactSpace S] {η : Q₁.PairForm n}
    (hη : IsSmoothOnTwoPoints Q₁ η) {j : S → Q₁.M} (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j)
    {x₀ : Q₁.M} {Φ : PointVector n → PointVector n} {T : Set (PointVector n)} (hT : IsOpen T)
    (hΦ : ContDiffOn ℝ ∞ Φ T)
    (hmem : ∀ u ∈ T, 0 ≤ u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    {κ : PointVector n → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκT : tsupport κ ⊆ T) {χ : S → ℝ}
    (hχ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ χ)
    (hsep : ∀ u ∈ tsupport κ, 0 ≤ u 0 → ∀ s ∈ tsupport χ,
      (extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u) ≠ j s) :
    ∃ θ : PointVector n → S → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ,
      (∀ c, ContDiffOn ℝ ∞ (familyReading θ c) (univ ×ˢ (extChartAt (𝓡 n) c).target)) ∧
        ∀ w, 0 ≤ w 0 → θ w = fun s => (κ w * χ s) • seamPairForm η j x₀ Φ w s := by
  set P₀ : PointVector n →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (n + 1))
  set θ₀ := fun (w : PointVector n) (s : S) => (κ w * χ s) • seamPairForm η j x₀ Φ w s
  suffices hθ₀ : ∀ c, ContDiffOn ℝ ∞ (familyReading θ₀ c)
      ((univ ∩ {w | 0 ≤ P₀ w}) ×ˢ (extChartAt (𝓡 n) c).target) by
    obtain ⟨θ, hθ, he⟩ := exists_seamFamily_extension P₀
      (e := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) (by simp [P₀]) isOpen_univ hθ₀
    exact ⟨θ, hθ, fun w hw => he w (mem_univ _) hw⟩
  intro c p hp
  obtain ⟨⟨-, hp0⟩, hpz⟩ := hp
  set s := (extChartAt (𝓡 n) c).symm p.2
  have hsc : ContinuousAt (fun q : PointVector n × SeamVector n =>
      (extChartAt (𝓡 n) c).symm q.2) p :=
    ContinuousAt.comp' ((continuousOn_extChartAt_symm c).continuousAt
      ((isOpen_extChartAt_target c).mem_nhds hpz)) continuousAt_snd
  have hval : ∀ q : PointVector n × SeamVector n, familyReading θ₀ c q =
      (κ q.1 * χ ((extChartAt (𝓡 n) c).symm q.2)) •
        familyReading (seamPairForm η j x₀ Φ) c q := fun q =>
    ContinuousAlternatingMap.ext fun v => rfl
  by_cases hs : p.1 ∈ tsupport κ ∧ s ∈ tsupport χ
  swap
  · refine (contDiffWithinAt_const
      (c := (0 : (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ))).congr_of_eventuallyEq ?_ ?_
    · rcases not_and_or.1 hs with h | h
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport κ).isOpen_compl.mem_nhds h))] with r hr
        simp [hval, image_eq_zero_of_notMem_tsupport (show r.1 ∉ tsupport κ from hr)]
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (hsc.preimage_mem_nhds
          ((isClosed_tsupport χ).isOpen_compl.mem_nhds h))] with r hr
        rw [hval, image_eq_zero_of_notMem_tsupport
          (show (extChartAt (𝓡 n) c).symm r.2 ∉ tsupport χ from hr), mul_zero, zero_smul]
    · rcases not_and_or.1 hs with h | h
      · simp [hval, image_eq_zero_of_notMem_tsupport h]
      · rw [hval, image_eq_zero_of_notMem_tsupport (show s ∉ tsupport χ from h), mul_zero,
          zero_smul]
  set I := 𝓡∂ (n + 1)
  set D : Set (PointVector n × SeamVector n) := {q | q.1 ∈ T ∧ 0 ≤ q.1 0 ∧
    q.2 ∈ (extChartAt (𝓡 n) c).target ∧
      (extChartAt I x₀).symm (Φ q.1) ≠ j ((extChartAt (𝓡 n) c).symm q.2)}
  have hD : ContDiffOn ℝ ∞ (collarLeg η j x₀ Φ c) D := by
    have h1 := contDiffOn_formInChartB_pullback hη (contMDiff_id.prodMap hj) (x₀, c)
      (s := (fun q : PointVector n × SeamVector n => (Φ q.1, q.2)) '' D)
      (by rintro _ ⟨q, hq, rfl⟩; rw [extChartAt_prod]; exact ⟨hmem _ hq.1 hq.2.1, hq.2.2.1⟩)
      (by rintro _ ⟨q, hq, rfl⟩; rw [extChartAt_prod]; exact hq.2.2.2)
    exact Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((h1.comp ((hΦ.comp contDiffOn_fst fun q hq => hq.1).prodMk contDiffOn_snd)
        fun q hq => mem_image_of_mem _ hq).prodMk (contDiffOn_clm_apply.2 fun w =>
          ((((hΦ.fderiv_of_isOpen hT le_rfl).comp contDiffOn_fst fun q hq => hq.1).clm_apply
            contDiffOn_const).prodMk contDiffOn_const)))
  have hpD : p ∈ D := ⟨hκT hs.1, hp0, hpz, hsep _ hs.1 hp0 _ hs.2⟩
  have hcc : ContinuousWithinAt (fun q : PointVector n × SeamVector n =>
      ((extChartAt I x₀).symm (Φ q.1), j ((extChartAt (𝓡 n) c).symm q.2)))
      {q | q.1 ∈ T ∧ 0 ≤ q.1 0} p := by
    refine ContinuousWithinAt.prodMk ?_ ((hj.continuous.continuousAt.comp hsc).continuousWithinAt)
    exact ((continuousOn_extChartAt_symm x₀) _ (hmem _ hpD.1 hp0)).comp (x := p)
      (f := fun q : PointVector n × SeamVector n => Φ q.1)
      (((hΦ.contDiffAt (hT.mem_nhds hpD.1)).continuousAt.comp continuousAt_fst).continuousWithinAt)
      fun q hq => hmem _ hq.1 hq.2
  have hDn : D ∈ 𝓝[(univ ∩ {w | 0 ≤ P₀ w}) ×ˢ (extChartAt (𝓡 n) c).target] p := by
    refine mem_of_superset (inter_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt.preimage_mem_nhds (hT.mem_nhds hpD.1))))
      (nhdsWithin_le_iff.2 ?_ (hcc.preimage_mem_nhdsWithin
        ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hpD.2.2.2))))
      fun q hq => ⟨hq.1.2, hq.1.1.1.2, hq.1.1.2, hq.2⟩
    exact inter_mem (mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt.preimage_mem_nhds (hT.mem_nhds hpD.1)))
      (mem_of_superset self_mem_nhdsWithin fun q hq => hq.1.2)
  refine (((hκ.comp contDiff_fst).contDiffAt.mul
    (((hχ.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn.contDiffAt
      ((isOpen_extChartAt_target c).mem_nhds hpz)).comp p contDiffAt_snd)).contDiffWithinAt.smul
    (hD p hpD)).congr (fun q hq => ?_) ?_ |>.mono_of_mem_nhdsWithin hDn
  · rw [hval, familyReading_seamPairForm η hj (hmem _ hq.1 hq.2.1) hq.2.2.1]
    rfl
  · rw [hval, familyReading_seamPairForm η hj (hmem _ hpD.1 hp0) hpz]
    rfl

/-- **Coordinates undo the differential.**  If near `x` the chart at `x₀` is `Φ` of the map `u`,
the vectors of `Φ` undo the differential of `u`. -/
theorem collarTangent_comp_mfderiv {x₀ : Q₁.M} {Φ : PointVector n → PointVector n}
    {u : Q₁.M → PointVector n} {x : Q₁.M}
    (hu : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) u x)
    (hΦ : DifferentiableAt ℝ Φ (u x)) (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source)
    (he : extChartAt (𝓡∂ (n + 1)) x₀ =ᶠ[𝓝 x] Φ ∘ u) (v : PointVector n) :
    collarTangent x₀ Φ (u x) (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) u x v) = v := by
  have hs : (extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ (u x)) = x := by
    rw [show Φ (u x) = extChartAt (𝓡∂ (n + 1)) x₀ x from he.self_of_nhds.symm]
    exact (extChartAt (𝓡∂ (n + 1)) x₀).left_inv hx
  have hd : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) (extChartAt (𝓡∂ (n + 1)) x₀) x =
      (fderiv ℝ Φ (u x)).comp (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) u x) := by
    rw [he.mfderiv_eq, mfderiv_comp x hΦ.mdifferentiableAt hu, mfderiv_eq_fderiv]
    rfl
  rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange (by simpa [extChartAt_source] using hx)]
    at hd
  rw [collarTangent, hs]
  refine (congrArg (tangentCoordChange (𝓡∂ (n + 1)) x₀ x x)
    (DFunLike.congr_fun hd v).symm).trans ?_
  exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx⟩, mem_extChartAt_source x⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source x))

/-- **The glued form is the pull-back** of the form in coordinates. -/
theorem eq_pullback_piecePairForm {f : Q₁.M → P.M} {g : Q₂.M → P.M} {E : P.PairForm k}
    {η : (z : Q₁.M × Q₂.M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin k]→L[ℝ] ℝ}
    {x : Q₁.M} {y : Q₂.M} (hf : IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f x)
    (hg : IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ g y)
    (hE : Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map f g) E (x, y) = η (x, y))
    {x₀ : Q₁.M} {y₀ : Q₂.M} {Φ Ψ : PointVector n → PointVector n} {φ ψ : P.M → PointVector n}
    (hφ : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) φ (f x))
    (hψ : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) ψ (g y))
    (hΦ : DifferentiableAt ℝ Φ (φ (f x))) (hΨ : DifferentiableAt ℝ Ψ (ψ (g y)))
    (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source) (hy : y ∈ (extChartAt (𝓡∂ (n + 1)) y₀).source)
    (hex : extChartAt (𝓡∂ (n + 1)) x₀ =ᶠ[𝓝 x] Φ ∘ φ ∘ f)
    (hey : extChartAt (𝓡∂ (n + 1)) y₀ =ᶠ[𝓝 y] Ψ ∘ ψ ∘ g)
    {K : PointVector n × PointVector n → (PointVector n × PointVector n) [⋀^Fin k]→L[ℝ] ℝ}
    (hK : K (φ (f x), ψ (g y)) = piecePairForm η x₀ Φ y₀ Ψ (φ (f x), ψ (g y))) :
    E (f x, g y) = Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      𝓘(ℝ, PointVector n × PointVector n) (fun z => (φ z.1, ψ z.2)) K (f x, g y) := by
  have hf' := hf.mdifferentiableAt (by simp)
  have hg' := hg.mdifferentiableAt (by simp)
  have hΘ : MDifferentiableAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      𝓘(ℝ, PointVector n × PointVector n) (fun z : P.M × P.M => (φ z.1, ψ z.2)) (f x, g y) :=
    (hφ.comp (f x, g y) mdifferentiableAt_fst).prodMk_space
      (hψ.comp (f x, g y) mdifferentiableAt_snd)
  refine eq_of_pullback_prodMap hf hg (p := (x, y)) (hE.trans ?_)
  refine Eq.trans ?_ (Manifold.BoundaryKernel.pullback_comp_apply (f := Prod.map f g) (x := (x, y))
    hΘ (hf'.prodMap hg') K)
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine Eq.trans ?_ (Manifold.pullback_apply _ _ _ _).symm
  have hd : ∀ w : PointVector n × PointVector n,
      mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, PointVector n × PointVector n)
        ((fun z : P.M × P.M => (φ z.1, ψ z.2)) ∘ Prod.map f g) (x, y) w =
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) (φ ∘ f) x w.1,
        mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) (ψ ∘ g) y w.2) := fun w => by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
      show (fun z : P.M × P.M => (φ z.1, ψ z.2)) ∘ Prod.map f g = Prod.map (φ ∘ f) (ψ ∘ g) from rfl,
      mfderiv_prodMap (p := (x, y)) (hφ.comp x hf') (hψ.comp y hg')]
    rfl
  refine Eq.trans ?_ (congrArg (fun w => (K (φ (f x), ψ (g y))) w)
    (funext fun i => (hd (v i)).symm))
  rw [hK]
  show _ = η ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ (φ (f x))),
    (extChartAt (𝓡∂ (n + 1)) y₀).symm (Ψ (ψ (g y)))) _
  have hxs : (extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ (φ (f x))) = x :=
    (congrArg _ hex.self_of_nhds.symm).trans ((extChartAt (𝓡∂ (n + 1)) x₀).left_inv hx)
  have hys : (extChartAt (𝓡∂ (n + 1)) y₀).symm (Ψ (ψ (g y))) = y :=
    (congrArg _ hey.self_of_nhds.symm).trans ((extChartAt (𝓡∂ (n + 1)) y₀).left_inv hy)
  rw [hxs, hys]
  exact congrArg (η (x, y)) (funext fun i => (Prod.ext
    (collarTangent_comp_mfderiv (u := φ ∘ f) (hφ.comp x hf') hΦ hx hex (v i).1)
    (collarTangent_comp_mfderiv (u := ψ ∘ g) (hψ.comp y hg') hΨ hy hey (v i).2)).symm)

end QuantisationTheory.BVBFV

end
