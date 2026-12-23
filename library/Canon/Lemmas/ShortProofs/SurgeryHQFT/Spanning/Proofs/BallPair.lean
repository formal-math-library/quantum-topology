/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.Bordism.Unbend
import Canon.Lemmas.Bordism.GluingUpsideDown
import Canon.Lemmas.Bordism.InteriorEnd
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Inversion

/-!
# Cutting two balls out of a filling

Two disjoint positive balls cut a bordism out of the empty manifold along two spheres: the two
closed balls fill the pair of spheres, and what lies off the open balls is a bordism out of this
pair.

## Main results

* `ShortProofs.SurgeryHQFT.exists_isBall_subset`: balls in a neighbourhood of an interior point.
* `ShortProofs.SurgeryHQFT.exists_isGluing_ballPair`: the cut along two spheres.
* `ShortProofs.SurgeryHQFT.isPreconnected_diff_ball`: taking out a ball keeps connectedness.
* `ShortProofs.SurgeryHQFT.isGluing_reverse`: gluings with the opposite orientations.
-/

open Set Function Filter Topology Metric BordismB
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {N : ClosedOrientedManifold 2}

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin (2 + 1))

/-- **A ball in a neighbourhood.**  Every neighbourhood of an interior point holds a positive ball
centred at the point. -/
theorem exists_isBall_subset {M : ClosedOrientedManifold 2} {W : BordismB M N} {x : W.carrier}
    (hx : (𝓡∂ (2 + 1)).IsInteriorPoint x) {U : Set W.carrier} (hU : U ∈ 𝓝 x) :
    ∃ i : E3 → W.carrier, W.IsBall i ∧ i 0 = x ∧ range i ⊆ U := by
  let e := extChartAt (𝓡∂ (2 + 1)) x
  have hex : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  have hint : interior e.target ∈ 𝓝 (e x) :=
    isOpen_interior.mem_nhds (ModelWithCorners.isInteriorPoint_iff.1 hx)
  have hcont : ContinuousAt e.symm (e x) := continuousAt_extChartAt_symm x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem hint (hcont.preimage_mem_nhds (by rwa [hex])))
  let Φ : PartialDiffeomorph 𝓘(ℝ, E3) (𝓡∂ (2 + 1)) E3 W.carrier ∞ :=
    { toFun := e.symm
      invFun := e
      source := interior e.target
      target := e.source ∩ e ⁻¹' interior e.target
      map_source' := fun y hy => ⟨e.map_target (interior_subset hy), by
        rw [mem_preimage, e.right_inv (interior_subset hy)]; exact hy⟩
      map_target' := fun _ hy => hy.2
      left_inv' := fun _ hy => e.right_inv (interior_subset hy)
      right_inv' := fun _ hy => e.left_inv hy.1
      open_source := isOpen_interior
      open_target := by
        show IsOpen ((extChartAt (𝓡∂ (2 + 1)) x).source ∩ _)
        rw [extChartAt_source]
        exact isOpen_extChartAt_preimage x isOpen_interior
      contMDiffOn_toFun := (contMDiffOn_extChartAt_symm x).mono interior_subset
      contMDiffOn_invFun := (contMDiffOn_extChartAt (n := ∞)).mono fun y hy => by
        rw [← extChartAt_source (𝓡∂ (2 + 1))]
        exact hy.1 }
  let φ := OpenPartialHomeomorph.univBall (e x) r
  have hmem : ∀ v, φ v ∈ ball (e x) r := fun v => by
    have := φ.map_source (x := v) (by simp [φ])
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at this
  let f : E3 → W.carrier := e.symm ∘ φ
  have hf : IsLocalDiffeomorph 𝓘(ℝ, E3) (𝓡∂ (2 + 1)) ∞ f := fun v =>
    IsLocalDiffeomorphAt.comp _ _
      ((Manifold.partialDiffeomorphUnivBall (e x) hr).isLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞
        (by simp [Manifold.partialDiffeomorphUnivBall]))
      (Φ.isLocalDiffeomorphAt 𝓘(ℝ, E3) (𝓡∂ (2 + 1)) ∞ (hball (hmem v)).1)
  have hfi : Injective f := fun v w h => φ.injOn (by simp [φ]) (by simp [φ])
    (e.symm.injOn (interior_subset (hball (hmem v)).1) (interior_subset (hball (hmem w)).1) h)
  have hf0 : f 0 = x := by
    show e.symm (φ 0) = x
    rw [show φ 0 = e x from OpenPartialHomeomorph.univBall_apply_zero _ _, hex]
  have hfU : range f ⊆ U := range_subset_iff.2 fun v => (hball (hmem v)).2
  obtain ⟨c, hc⟩ := Manifold.Orientation.exists_ofModel_preserves (by simp) hf W.orientation
  rcases _root_.Orientation.eq_or_eq_neg c
    (_root_.Orientation.reindex ℝ E3
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1)).symm)
      (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis.orientation)
    (Fintype.card_fin _) with rfl | rfl
  · exact ⟨f, ⟨hf, hfi, hc⟩, hf0, hfU⟩
  · let r : E3 ≃L[ℝ] E3 :=
      (ℝ ∙ (EuclideanSpace.single 0 1 : E3))ᗮ.reflection.toContinuousLinearEquiv
    have hne : (EuclideanSpace.single (0 : Fin (2 + 1)) (1 : ℝ) : E3) ≠ 0 := by simp
    have hr' : (Manifold.Orientation.euclidean (2 + 1)).Reverses
        (Manifold.Orientation.euclidean (2 + 1)) r := by
      refine (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff r).2 ?_
      have h := Manifold.Orientation.map_smul_reflection_eq_neg hne one_ne_zero one_pos
        (Module.finBasis ℝ E3).orientation
      rw [_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp)] at h
      refine lt_of_eq_of_lt (congrArg LinearMap.det ?_) h
      ext v : 1
      simp [r]
    refine ⟨f ∘ r, ⟨fun v => IsLocalDiffeomorphAt.comp _ _
      (r.toDiffeomorph.isLocalDiffeomorph v) (hf _), hfi.comp r.injective, ?_⟩,
      by simp [r, hf0], (range_comp_subset_range _ _).trans hfU⟩
    rw [← Manifold.Orientation.neg_ofModel] at hc
    exact Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v =>
      Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hc _) (hr' v)
        ((hf _).contMDiffAt.mdifferentiableAt (by simp))
        ((r.toDiffeomorph.contMDiff v).mdifferentiableAt (by simp))

/-- A map out of `ℝ × (A ⊔ B)` is a local diffeomorphism at a point of the first part when its
restriction is. -/
theorem isLocalDiffeomorphAt_of_comp_prodMap_inl {A A' B : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A] [TopologicalSpace A']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A'] [TopologicalSpace B]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) B] {F : ℝ × (A ⊕ A') → B} {t : ℝ} {z : A}
    (h : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (F ∘ Prod.map id Sum.inl)
      (t, z)) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ F (t, Sum.inl z) := by
  let D := Diffeomorph.prodSumDistrib (𝓡 2) 𝓘(ℝ, ℝ) A A' ℝ ∞
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (F ∘ D.symm)
      (Sum.inl (t, z)) := isLocalDiffeomorphAt_comp_inl_iff.1 h
  have h2 := IsLocalDiffeomorphAt.comp _ _ (D.isLocalDiffeomorph (t, Sum.inl z)) h1
  exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h2
    (Eventually.of_forall fun p => congrArg F (D.symm_apply_apply p))

/-- A map out of `ℝ × (A ⊔ B)` is a local diffeomorphism at a point of the second part when its
restriction is. -/
theorem isLocalDiffeomorphAt_of_comp_prodMap_inr {A A' B : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A] [TopologicalSpace A']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A'] [TopologicalSpace B]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) B] {F : ℝ × (A ⊕ A') → B} {t : ℝ} {z : A'}
    (h : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (F ∘ Prod.map id Sum.inr)
      (t, z)) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ F (t, Sum.inr z) := by
  let D := Diffeomorph.prodSumDistrib (𝓡 2) 𝓘(ℝ, ℝ) A A' ℝ ∞
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (F ∘ D.symm)
      (Sum.inr (t, z)) := isLocalDiffeomorphAt_comp_inr_iff.1 h
  have h2 := IsLocalDiffeomorphAt.comp _ _ (D.isLocalDiffeomorph (t, Sum.inr z)) h1
  exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h2
    (Eventually.of_forall fun p => congrArg F (D.symm_apply_apply p))

/-- The distance from the unit sphere of a ball, cut off at one and one off the ball. -/
def ballLevel {X : Type*} (i : E3 → X) : X → ℝ :=
  Function.extend i (fun v => min (‖v‖ - 1) 1) fun _ => 1

theorem ballLevel_apply {X : Type*} {i : E3 → X} (hi : Injective i) (v : E3) :
    ballLevel i (i v) = min (‖v‖ - 1) 1 :=
  hi.extend_apply _ _ v

theorem ballLevel_of_notMem {X : Type*} (i : E3 → X) {x : X} (hx : x ∉ range i) :
    ballLevel i x = 1 :=
  Function.extend_apply' _ _ _ hx

theorem ballLevel_le_zero_iff {X : Type*} {i : E3 → X} (hi : Injective i) {x : X} :
    ballLevel i x ≤ 0 ↔ x ∈ i '' closedBall 0 1 := by
  by_cases hx : x ∈ range i
  · obtain ⟨v, rfl⟩ := hx
    rw [ballLevel_apply hi, hi.mem_set_image, mem_closedBall_zero_iff, min_le_iff]
    exact ⟨fun h => h.elim (fun h => by linarith) fun h => absurd h (by norm_num),
      fun h => Or.inl (by linarith)⟩
  · rw [ballLevel_of_notMem i hx]
    exact iff_of_false (by norm_num) fun h => hx (image_subset_range _ _ h)

theorem ballLevel_nonneg_iff {X : Type*} {i : E3 → X} (hi : Injective i) {x : X} :
    0 ≤ ballLevel i x ↔ x ∉ i '' ball 0 1 := by
  by_cases hx : x ∈ range i
  · obtain ⟨v, rfl⟩ := hx
    rw [ballLevel_apply hi, hi.mem_set_image, mem_ball_zero_iff, not_lt, le_min_iff]
    exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, zero_le_one⟩⟩
  · rw [ballLevel_of_notMem i hx]
    exact iff_of_true zero_le_one fun h => hx (image_subset_range _ _ h)

theorem continuous_ballLevel {W : BordismB (ClosedOrientedManifold.empty 2) N}
    {i : E3 → W.carrier} (hi : W.IsBall i) : Continuous (ballLevel i) :=
  hi.isOpenEmbedding.continuous_extend_const (by fun_prop) (isCompact_closedBall 0 2)
    fun v hv => by
      rw [mem_closedBall_zero_iff, not_le] at hv
      exact min_eq_right (by linarith)

/-- The pair of spheres. -/
abbrev spherePair : ClosedOrientedManifold 2 :=
  (ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)

/-- Two spreads, one on each of the two parts. -/
def pairRadial {X : Type} (i₁ i₂ : E3 → X) (p : ℝ × spherePair.carrier) : X :=
  Sum.elim (fun z => i₁ (Manifold.radial (p.1, z))) (fun z => i₂ (Manifold.radial (p.1, z))) p.2

/-- **Two balls cut.**  Two disjoint balls cut a filling along two spheres into the closed balls
and what lies off the open ones. -/
theorem exists_isGluing_ballPair (W : BordismB (ClosedOrientedManifold.empty 2) N)
    {i₁ i₂ : E3 → W.carrier} (h₁ : W.IsBall i₁) (h₂ : W.IsBall i₂)
    (hd : Disjoint (range i₁) (range i₂)) :
    ∃ (B : BordismB (ClosedOrientedManifold.empty 2) spherePair) (V : BordismB spherePair N)
      (j₁ : B.carrier → W.carrier) (j : V.carrier → W.carrier),
      IsGluing B V W j₁ j ∧ range j₁ = i₁ '' closedBall 0 1 ∪ i₂ '' closedBall 0 1 ∧
      range j = (i₁ '' ball 0 1 ∪ i₂ '' ball 0 1)ᶜ := by
  have hne₁ : ∀ v, i₁ v ∉ range i₂ := fun v h => disjoint_left.1 hd (mem_range_self v) h
  have hne₂ : ∀ v, i₂ v ∉ range i₁ := fun v h => disjoint_right.1 hd (mem_range_self v) h
  let g : W.carrier → ℝ := fun x => min (ballLevel i₁ x) (ballLevel i₂ x)
  have hg : Continuous g := (continuous_ballLevel h₁).min (continuous_ballLevel h₂)
  have hg₁ : ∀ v, g (i₁ v) = min (‖v‖ - 1) 1 := fun v => by
    show min (ballLevel i₁ _) (ballLevel i₂ _) = _
    rw [ballLevel_apply h₁.2.1, ballLevel_of_notMem i₂ (hne₁ v)]
    exact min_eq_left (min_le_right _ _)
  have hg₂ : ∀ v, g (i₂ v) = min (‖v‖ - 1) 1 := fun v => by
    show min (ballLevel i₁ _) (ballLevel i₂ _) = _
    rw [ballLevel_apply h₂.2.1, ballLevel_of_notMem i₁ (hne₂ v)]
    exact min_eq_right (min_le_right _ _)
  have hlt : ∀ {t : ℝ}, |t| < 1 / 2 → -1 < t := fun h => by linarith [(abs_lt.1 h).1]
  have hinj : ∀ {i : E3 → W.carrier}, Injective i →
      ∀ {p q : ℝ × (ClosedOrientedManifold.sphere 2).carrier}, |p.1| < 1 / 2 → |q.1| < 1 / 2 →
      i (Manifold.radial p) = i (Manifold.radial q) → p = q := fun hi p q hp hq e => by
    have e' := hi e
    have e1 : p.1 = q.1 := by
      linarith [(Manifold.norm_radial (hlt hp)).symm.trans
        ((congrArg norm e').trans (Manifold.norm_radial (hlt hq)))]
    refine Prod.ext e1 (Subtype.ext ?_)
    simp only [Manifold.radial, e1] at e'
    exact smul_right_injective _ (by linarith [hlt hq]) e'
  have hcross : ∀ p q, i₁ p ≠ i₂ q := fun p q e => hne₁ p ⟨q, e.symm⟩
  have hcov : ∀ {i : E3 → W.carrier} (v : E3), |min (‖v‖ - 1) 1| < 1 / 2 →
      ∃ p : ℝ × (ClosedOrientedManifold.sphere 2).carrier, |p.1| < 1 / 2 ∧
        i (Manifold.radial p) = i v := fun {i} v hx => by
    have h1 : |‖v‖ - 1| < 1 / 2 := by
      rcases le_total (‖v‖ - 1) 1 with h | h
      · rwa [min_eq_left h] at hx
      · rw [min_eq_right h, abs_one] at hx
        norm_num at hx
    have hv : v ≠ 0 := by
      rintro rfl
      norm_num at h1
    exact ⟨(‖v‖ - 1, Schoenflies.sphereRetraction 2 v), h1,
      congrArg i (Manifold.radial_sub_one_retraction hv)⟩
  have hgr : ∀ {i : E3 → W.carrier}, (∀ v, g (i v) = min (‖v‖ - 1) 1) →
      ∀ p : ℝ × (ClosedOrientedManifold.sphere 2).carrier, |p.1| < 1 / 2 →
        g (i (Manifold.radial p)) = p.1 := fun h p hp => by
    rw [h, Manifold.norm_radial (hlt hp), add_sub_cancel_left,
      min_eq_left (by linarith [(abs_lt.1 hp).2])]
  have hK : IsClosed (i₁ '' closedBall (0 : E3) 2 ∪ i₂ '' closedBall (0 : E3) 2) :=
    (((isCompact_closedBall (0 : E3) 2).image h₁.1.contMDiff.continuous).union
      ((isCompact_closedBall (0 : E3) 2).image h₂.1.contMDiff.continuous)).isClosed
  have hone : ∀ x ∉ i₁ '' closedBall (0 : E3) 2 ∪ i₂ '' closedBall (0 : E3) 2, g x = 1 := by
    intro x hx
    have key : ∀ {i : E3 → W.carrier}, Injective i → x ∉ i '' closedBall (0 : E3) 2 →
        ballLevel i x = 1 := fun {i} hi hx => by
      by_cases h : x ∈ range i
      · obtain ⟨v, rfl⟩ := h
        rw [ballLevel_apply hi]
        refine min_eq_right ?_
        rw [hi.mem_set_image, mem_closedBall_zero_iff, not_le] at hx
        linarith
      · exact ballLevel_of_notMem i h
    show min _ _ = _
    rw [key h₁.2.1 (fun h => hx (Or.inl h)), key h₂.2.1 (fun h => hx (Or.inr h)), min_self]
  obtain ⟨ε, hε, hav⟩ := exists_collar_avoid W W.isLocalDiffeomorph_outCollar.contMDiff.continuous
    (fun y => outEnd_mem_boundary W y) hK (by
      rintro x (⟨v, -, rfl⟩ | ⟨v, -, rfl⟩)
      exacts [h₁.notMem_boundary v, h₂.notMem_boundary v])
  obtain ⟨B, V, j₁, j, hG, -, -, hr₁, hr, -⟩ :=
    exists_cut_isGluing (L := spherePair) W (pairRadial i₁ i₂) g (δ := 1 / 2) (by norm_num) hg
      (by
        rintro ⟨t, z | z⟩ hp
        · have h : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
              (fun p : ℝ × (ClosedOrientedManifold.sphere 2).carrier => i₁ (Manifold.radial p))
              (t, z) :=
            IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorphAt_radial (hlt hp))
              (h₁.1 _)
          exact isLocalDiffeomorphAt_of_comp_prodMap_inl (F := pairRadial i₁ i₂) h
        · have h : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
              (fun p : ℝ × (ClosedOrientedManifold.sphere 2).carrier => i₂ (Manifold.radial p))
              (t, z) :=
            IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorphAt_radial (hlt hp))
              (h₂.1 _)
          exact isLocalDiffeomorphAt_of_comp_prodMap_inr (F := pairRadial i₁ i₂) h)
      (by
        rintro ⟨t, z | z⟩ hp ⟨s, w | w⟩ hq e
        · cases hinj h₁.2.1 (p := (t, z)) (q := (s, w)) hp hq e; rfl
        · exact (hcross _ _ e).elim
        · exact (hcross _ _ e.symm).elim
        · cases hinj h₂.2.1 (p := (t, z)) (q := (s, w)) hp hq e; rfl)
      (by
        rintro ⟨t, z | z⟩ hp
        · refine (Manifold.Orientation.preservesAt_prod_sum_inl_iff _ _ _ _
            (pairRadial i₁ i₂) t z).2 ?_
          have h : (Manifold.lineOrientation.prod
              (ClosedOrientedManifold.sphere 2).orientation).PreservesAt W.orientation
              (i₁ ∘ Manifold.radial) (t, z) := Manifold.Orientation.PreservesAt.comp
            (Manifold.Orientation.preserves_iff_forall_preservesAt.1 h₁.2.2 _)
            (Manifold.preservesAt_radial two_pos (p := (t, z)) (hlt hp))
            ((h₁.1 _).contMDiffAt.mdifferentiableAt (by simp))
            (Manifold.contMDiff_radial.mdifferentiableAt (by simp))
          exact h
        · refine (Manifold.Orientation.preservesAt_prod_sum_inr_iff _ _ _ _
            (pairRadial i₁ i₂) t z).2 ?_
          have h : (Manifold.lineOrientation.prod
              (ClosedOrientedManifold.sphere 2).orientation).PreservesAt W.orientation
              (i₂ ∘ Manifold.radial) (t, z) := Manifold.Orientation.PreservesAt.comp
            (Manifold.Orientation.preserves_iff_forall_preservesAt.1 h₂.2.2 _)
            (Manifold.preservesAt_radial two_pos (p := (t, z)) (hlt hp))
            ((h₂.1 _).contMDiffAt.mdifferentiableAt (by simp))
            (Manifold.contMDiff_radial.mdifferentiableAt (by simp))
          exact h)
      (by
        rintro ⟨t, z | z⟩ hp
        exacts [hgr hg₁ (t, z) hp, hgr hg₂ (t, z) hp])
      (fun x hx => by
        have hx2 : x ∈ i₁ '' closedBall (0 : E3) 2 ∪ i₂ '' closedBall (0 : E3) 2 := by
          by_contra h'
          rw [hone x h', abs_one] at hx
          norm_num at hx
        rcases hx2 with ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩
        · rw [hg₁] at hx
          obtain ⟨p, hp, e⟩ := hcov (i := i₁) v hx
          exact ⟨(p.1, Sum.inl p.2), hp, e⟩
        · rw [hg₂] at hx
          obtain ⟨p, hp, e⟩ := hcov (i := i₂) v hx
          exact ⟨(p.1, Sum.inr p.2), hp, e⟩)
      ⟨1, one_pos, fun p => isEmptyElim p.2⟩
      ⟨ε, hε, fun p hp => by rw [hone _ (hav p hp)]; norm_num⟩
  refine ⟨B, V, j₁, j, hG, ?_, ?_⟩
  · rw [hr₁]
    ext x
    simp only [mem_ofPred_eq, g]
    rw [min_le_iff, ballLevel_le_zero_iff h₁.2.1, ballLevel_le_zero_iff h₂.2.1]
    rfl
  · rw [hr]
    ext x
    simp only [mem_ofPred_eq, g]
    rw [le_min_iff, ballLevel_nonneg_iff h₁.2.1, ballLevel_nonneg_iff h₂.2.1, mem_compl_iff,
      mem_union, not_or]

/-- **Taking out a ball.**  A closed connected set which holds a closed ball stays connected
without the open ball. -/
theorem isPreconnected_diff_ball {X : Type*} [TopologicalSpace X] [T2Space X] {i : E3 → X}
    (hi : IsOpenEmbedding i) {Y : Set X} (hY : IsPreconnected Y) (hYc : IsClosed Y)
    (hsub : i '' closedBall 0 1 ⊆ Y) : IsPreconnected (Y \ i '' ball 0 1) := by
  have hD : IsClosed (i '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hi.continuous).isClosed
  have hRc : IsClosed (Y \ i '' ball 0 1) := hYc.sdiff (hi.isOpenMap _ isOpen_ball)
  have hsph : IsPreconnected (i '' sphere (0 : E3) 1) :=
    ((isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by
      rw [finrank_euclideanSpace_fin]; norm_num)) (0 : E3) zero_le_one).isPreconnected).image i
      hi.continuous.continuousOn
  have hS : i '' sphere (0 : E3) 1 ⊆ Y \ i '' ball 0 1 := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨hsub ⟨v, sphere_subset_closedBall hv, rfl⟩, fun h => ?_⟩
    rw [hi.injective.mem_set_image, mem_ball_zero_iff] at h
    exact h.ne (mem_sphere_zero_iff_norm.1 hv)
  rw [isPreconnected_closed_iff]
  intro P Q hP hQ hPQ hPne hQne
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  suffices key : ∀ {P Q : Set X}, IsClosed P → IsClosed Q → Y \ i '' ball 0 1 ⊆ P ∪ Q →
      (Y \ i '' ball 0 1) ∩ (P ∩ Q) = ∅ → i '' sphere 0 1 ⊆ P →
      ((Y \ i '' ball 0 1) ∩ Q).Nonempty → False by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hsph P Q hP hQ (hS.trans hPQ)
      (subset_empty_iff.1 (hne ▸ inter_subset_inter_left _ hS)) with hsP | hsQ
    · exact key hP hQ hPQ hne hsP hQne
    · exact key hQ hP (union_comm P Q ▸ hPQ) (inter_comm P Q ▸ hne) hsQ hPne
  intro P Q hP hQ hPQ hne hsP hQne
  have hA : IsClosed (((Y \ i '' ball 0 1) ∩ P) ∪ i '' closedBall 0 1) := (hRc.inter hP).union hD
  have hB : IsClosed ((Y \ i '' ball 0 1) ∩ Q) := hRc.inter hQ
  obtain ⟨q, hq⟩ := hQne
  obtain ⟨x, -, (hxA | hxD), hxB⟩ := isPreconnected_closed_iff.1 hY _ _ hA hB
    (fun y hy => by
      by_cases hb : y ∈ i '' ball 0 1
      · exact Or.inl (Or.inr (image_mono ball_subset_closedBall hb))
      · exact (hPQ ⟨hy, hb⟩).imp (fun h => Or.inl ⟨⟨hy, hb⟩, h⟩) fun h => ⟨⟨hy, hb⟩, h⟩)
    ⟨i 0, hsub ⟨0, mem_closedBall_self zero_le_one, rfl⟩,
      Or.inr ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩
    ⟨q, hq.1.1, hq⟩
  · exact (hne ▸ ⟨hxA.1, hxA.2, hxB.2⟩ : x ∈ (∅ : Set X))
  · obtain ⟨v, hv, rfl⟩ := hxD
    have hvb : v ∉ ball (0 : E3) 1 := fun h => hxB.1.2 ⟨v, h, rfl⟩
    have hs : i v ∈ i '' sphere (0 : E3) 1 :=
      ⟨v, by rw [← closedBall_sdiff_ball]; exact ⟨hv, hvb⟩, rfl⟩
    exact (hne ▸ ⟨hxB.1, hsP hs, hxB.2⟩ : i v ∈ (∅ : Set X))

/-- Gluings with all orientations reversed, the two pieces changing places. -/
theorem isGluing_reverse {M L P : ClosedOrientedManifold 2} {W₁ : BordismB M L}
    {W₂ : BordismB L P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    IsGluing W₂.reverse W₁.reverse X.reverse j₂ j₁ :=
  IsGluing.mk h.continuous_right h.continuous_left h.injective_right h.injective_left
    (by rw [union_comm]; exact h.range_union) h.eq_iff_swap
    (fun w hw => h.isLocalDiffeomorphAt_right w hw)
    (fun w hw => Manifold.Orientation.preservesAt_neg_neg_iff.2 (h.preservesAt_right w hw))
    (fun w hw => h.isLocalDiffeomorphAt_left w hw)
    (fun w hw => Manifold.Orientation.preservesAt_neg_neg_iff.2 (h.preservesAt_left w hw))
    h.isLocalDiffeomorphAt_bicollar_swap h.exists_outCollar h.exists_inCollar

end ShortProofs.SurgeryHQFT

end
