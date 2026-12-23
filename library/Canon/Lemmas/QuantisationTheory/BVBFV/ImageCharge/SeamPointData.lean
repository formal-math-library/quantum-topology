/-
The coordinates of both pieces at a seam point with a cut-off.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CollarPoints
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CrossCoordinates
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedExtension
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedSides

/-!
# Both pieces at a seam point

At a seam point both pieces have collar coordinates in which the propagators are polar legs, and a
cut-off which is one near the seam point and which is supported over a given neighbourhood of it.
In them a point of the glued manifold near the seam point is a point of the piece on its side, with
vectors read by the inverse differential of the folding map, and on the seam by the copy of the
seam.

## Main definitions

* `QuantisationTheory.BVBFV.SeamPointData`: the coordinates with the cut-off.

## Main results

* `QuantisationTheory.BVBFV.exists_seamPointData`: they exist.
* `QuantisationTheory.BVBFV.SeamPointData.exists_fst`, `exists_snd`, `seam_fst`, `seam_snd`: the
  points near the seam point.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV
open FieldTheoryResults.BVBFV (transposeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (gf₁ : GaugeFixing P₁) (gf₂ : GaugeFixing P₂)

/-- The coordinates of both pieces at a seam point, with a cut-off over `N`. -/
structure SeamPointData (B : G.S × ℝ → P.M) (s₀ : G.S) (N : Set P.M) where
  /-- The coordinates of the first piece. -/
  Φ₁ : PointVector n → PointVector n
  /-- The coordinates of the second piece. -/
  Φ₂ : PointVector n → PointVector n
  /-- The domain of the coordinates of the first piece. -/
  O₁ : Set (PointVector n)
  /-- The domain of the coordinates of the second piece. -/
  O₂ : Set (PointVector n)
  /-- The seam parameters of the first leg. -/
  W₁ : Set (SeamVector n)
  /-- The seam parameters of the second leg. -/
  W₂ : Set (SeamVector n)
  /-- The points of the first leg. -/
  T₁ : Set (PointVector n)
  /-- The points of the second leg. -/
  T₂ : Set (PointVector n)
  /-- The first leg in polar coordinates. -/
  A₁ : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ
  /-- The second leg in polar coordinates. -/
  A₂ : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ
  /-- The cut-off. -/
  cut : PointVector n → ℝ
  /-- The seam coordinates near the seam point. -/
  near : Set (SeamVector n)
  /-- The heights near the seam point. -/
  width : ℝ
  leg₁ : IsSideLeg (G.fold ∘ Sum.inl) B s₀ 1 (seamPointFst G) (transposeForm gf₁.propagator) Φ₁
    O₁ W₁ T₁ A₁
  leg₂ : IsSideLeg (G.fold ∘ Sum.inr) B s₀ (-1) (seamPointSnd G) gf₂.propagator Φ₂ O₂ W₂ T₂ A₂
  contDiff_cut : ContDiff ℝ ∞ cut
  compact_cut : HasCompactSupport cut
  tsupport_cut : tsupport cut ⊆ T₁ ∩ T₂
  isOpen_near : IsOpen near
  centre_mem : extChartAt (𝓡 n) s₀ s₀ ∈ near
  width_pos : 0 < width
  cut_eq_one : ∀ u : PointVector n, horizontal u ∈ near → |u 0| < width → 0 ≤ u 0 → cut u = 1
  fold_mem : ∀ u ∈ tsupport cut, 0 ≤ u 0 →
    B ((extChartAt (𝓡 n) s₀).symm (horizontal u), u 0) ∈ N ∧
      B ((extChartAt (𝓡 n) s₀).symm (horizontal u), -u 0) ∈ N

variable {G gf₁ gf₂} {V : Set P.M} {B : G.S × ℝ → P.M} {p : P.M → G.S} {t : P.M → ℝ} {δ : ℝ}
  (hC : IsSeamCollar (k := n) G.seam V B p t δ)
include hC

/-- **Such coordinates exist.** -/
theorem exists_seamPointData
    (hpos : ∀ s, 0 < mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inl)) (P₁.incl (G.seam₁ s))
      (EuclideanSpace.single 0 1))
    (hneg : ∀ s, mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inr)) (P₂.incl (G.seam₂ s))
      (EuclideanSpace.single 0 1) < 0)
    (s₀ : G.S) {N : Set P.M} (hN : IsOpen N) (hs₀ : G.seam s₀ ∈ N) :
    Nonempty (SeamPointData G gf₁ gf₂ B s₀ N) := by
  obtain ⟨-, -, -, -, -, ⟨hπ, -, -, -⟩, ⟨hjp, hjm, -, -⟩, -⟩ := G.isCutAlong
  obtain ⟨Φ₁, O₁, W₁, T₁, A₁, h₁⟩ := exists_sideLeg hC (f := G.fold ∘ Sum.inl)
    (k := G.seam₁) (hπ.comp ContMDiff.inl) (fun x => (bijective_foldTangentFst G x).1)
    G.seam₁_spec.1 G.seam₁_spec.2.1.injective
    G.seam₁_spec.2.2.2.1.2 (fun s => congrFun hjp s) (c := 1) (Or.inl rfl) (s₀ := s₀)
    (by simpa using hpos s₀)
    (FieldTheoryResults.BVBFV.isSmoothOnTwoPoints_transposeForm gf₁.isPropagator.1)
    fun s s' h => pullback_transpose_seam_eq_zero G gf₁ h
  obtain ⟨Φ₂, O₂, W₂, T₂, A₂, h₂⟩ := exists_sideLeg hC (f := G.fold ∘ Sum.inr)
    (k := G.seam₂) (hπ.comp ContMDiff.inr) (fun x => (bijective_foldTangentSnd G x).1)
    G.seam₂_spec.1 G.seam₂_spec.2.1.injective
    G.seam₂_spec.2.2.2.1.2 (fun s => congrFun hjm s) (c := -1) (Or.inr rfl) (s₀ := s₀)
    (by simpa using hneg s₀) gf₂.isPropagator.1
    fun s s' h => pullback_seam_eq_zero G gf₂ h
  set e := extChartAt (𝓡 n) s₀
  set D : Set (PointVector n) := {u | horizontal u ∈ e.target ∧ |u 0| < δ}
  have hD : IsOpen D := ((isOpen_extChartAt_target s₀).preimage horizontal.continuous).inter
    (isOpen_lt (f := fun u : PointVector n => |u 0|) (by fun_prop) continuous_const)
  have hcont : ∀ {g : PointVector n → ℝ}, Continuous g → (∀ u, |g u| = |u 0|) →
      ContinuousOn (fun u => B (e.symm (horizontal u), g u)) D := fun hg he =>
    hC.contMDiffOn_param.continuousOn.comp
      (((continuousOn_extChartAt_symm s₀).comp horizontal.continuous.continuousOn
        fun u hu => hu.1).prodMk hg.continuousOn)
      fun u hu => ⟨mem_univ _, abs_lt.1 ((he u).trans_lt hu.2)⟩
  set T₀ : Set (PointVector n) := (D ∩ (fun u => B (e.symm (horizontal u), u 0)) ⁻¹' N) ∩
    (D ∩ (fun u => B (e.symm (horizontal u), -u 0)) ⁻¹' N)
  have hT₀ : IsOpen T₀ :=
    ((hcont (g := fun u => u 0) (by fun_prop) fun _ => rfl).isOpen_inter_preimage hD hN).inter
      ((hcont (g := fun u => -u 0) (by fun_prop) fun _ => abs_neg _).isOpen_inter_preimage hD hN)
  have hmem : seamInclusion (e s₀) ∈ T₀ := by
    have h1 : horizontal (seamInclusion (e s₀)) = e s₀ := horizontal_seamInclusion _
    have h2 : B (e.symm (e s₀), 0) = G.seam s₀ := by
      rw [e.left_inv (mem_extChartAt_source s₀), hC.param_zero]
    have hd : seamInclusion (e s₀) ∈ D :=
      ⟨h1.symm ▸ e.map_source (mem_extChartAt_source s₀), by simpa using hC.pos⟩
    exact ⟨⟨hd, by simpa [h1, h2] using hs₀⟩, hd, by simpa [h1, h2] using hs₀⟩
  obtain ⟨κ, U, δ₁, hκ, hκc, hκT, hU, hU0, -, hδ₁, hκ1, hnear⟩ := exists_seamBump
    (h₁.isPolarLeg.isOpen_points.inter hT₀) (h₂.isPolarLeg.isOpen_points.inter hT₀)
    h₁.isPolarLeg.isOpen_parameters h₂.isPolarLeg.isOpen_parameters h₁.centre_mem h₂.centre_mem
    ⟨h₁.isPolarLeg.incl_mem _ h₁.centre_mem, hmem⟩
    ⟨h₂.isPolarLeg.incl_mem _ h₂.centre_mem, hmem⟩
  obtain ⟨-, hone⟩ := exists_bumpNhd hU hκ1 hκT fun a ha r hr hr' => (hnear a ha r hr hr').2.2
  exact ⟨⟨Φ₁, Φ₂, O₁, O₂, W₁, W₂, T₁, T₂, A₁, A₂, κ, U, δ₁, h₁, h₂, hκ, hκc,
    fun u hu => ⟨(hκT hu).1.1, (hκT hu).2.1⟩, hU, hU0, hδ₁,
    fun u hu hu' h0 => (hone u ⟨hu, hu'⟩ h0).2,
    fun u hu _ => ⟨(hκT hu).1.2.1.2, (hκT hu).1.2.2.2⟩⟩⟩

variable {s₀ : G.S} {N : Set P.M}

omit hC in
/-- Where the cut-off is one at height zero. -/
theorem SeamPointData.cut_seamInclusion (D : SeamPointData G gf₁ gf₂ B s₀ N) {a : SeamVector n}
    (ha : a ∈ D.near) : D.cut (seamInclusion a) = 1 :=
  D.cut_eq_one _ (by rwa [horizontal_seamInclusion]) (by simpa using D.width_pos) (by simp)

omit hC in
/-- The seam coordinates near the seam point lie over the two legs. -/
theorem SeamPointData.seamInclusion_mem (D : SeamPointData G gf₁ gf₂ B s₀ N) {a : SeamVector n}
    (ha : a ∈ D.near) : seamInclusion a ∈ D.T₁ ∩ D.T₂ :=
  D.tsupport_cut (subset_tsupport _ (by rw [mem_support, D.cut_seamInclusion ha]; norm_num))

omit hC in
/-- A point of the first piece in the support lies over `N`. -/
theorem SeamPointData.fold_mem_fst (D : SeamPointData G gf₁ gf₂ B s₀ N) {u : PointVector n}
    (hu : u ∈ tsupport D.cut) (h0 : 0 ≤ u 0) :
    G.fold (Sum.inl ((extChartAt (𝓡∂ (n + 1)) (seamPointFst G s₀)).symm (D.Φ₁ u))) ∈ N := by
  have h := (D.leg₁.mem u (D.leg₁.subset (D.tsupport_cut hu).1) h0).2.2.2.2.1
  rw [one_mul] at h
  simp only [comp_apply] at h
  exact h ▸ (D.fold_mem u hu h0).1

omit hC in
/-- A point of the second piece in the support lies over `N`. -/
theorem SeamPointData.fold_mem_snd (D : SeamPointData G gf₁ gf₂ B s₀ N) {u : PointVector n}
    (hu : u ∈ tsupport D.cut) (h0 : 0 ≤ u 0) :
    G.fold (Sum.inr ((extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).symm (D.Φ₂ u))) ∈ N := by
  have h := (D.leg₂.mem u (D.leg₂.subset (D.tsupport_cut hu).2) h0).2.2.2.2.1
  rw [neg_one_mul] at h
  simp only [comp_apply] at h
  exact h ▸ (D.fold_mem u hu h0).2

omit hC in
/-- The points of the glued manifold near the seam point. -/
def SeamPointData.domain (D : SeamPointData G gf₁ gf₂ B s₀ N) (V : Set P.M) (p : P.M → G.S)
    (t : P.M → ℝ) : Set P.M :=
  {x | (x ∈ V ∧ p x ∈ (extChartAt (𝓡 n) s₀).source ∧
    extChartAt (𝓡 n) s₀ (p x) ∈ D.near) ∧ |t x| < D.width}

/-- They form a neighbourhood of the seam point. -/
theorem SeamPointData.isOpen_domain (D : SeamPointData G gf₁ gf₂ B s₀ N) :
    IsOpen (D.domain V p t) ∧ G.seam s₀ ∈ D.domain V p t := by
  refine ⟨?_, ⟨hC.range_subset (mem_range_self s₀),
    by rw [hC.retraction_seam]; exact mem_extChartAt_source s₀,
    by rw [hC.retraction_seam]; exact D.centre_mem⟩, ?_⟩
  · have h1 := ((continuousOn_extChartAt (I := 𝓡 n) s₀).isOpen_inter_preimage
      (isOpen_extChartAt_source s₀) D.isOpen_near)
    exact (hC.contMDiffOn_retraction.continuousOn.isOpen_inter_preimage hC.isOpen h1).inter
      (isOpen_lt hC.contMDiff_height.continuous.abs continuous_const)
  · rw [((hC.height_eq_zero_iff (hC.range_subset (mem_range_self s₀))).2 (mem_range_self s₀)),
      abs_zero]
    exact D.width_pos

/-- **A point of the first side** in the coordinates of the first piece. -/
theorem SeamPointData.exists_fst (D : SeamPointData G gf₁ gf₂ B s₀ N) {x : P.M}
    (hx : x ∈ D.domain V p t) (ht : 0 < t x) :
    ∃ x' : P₁.M, x' ∉ range (seamPointFst G) ∧ G.fold (Sum.inl x') = x ∧
      D.cut (collarPointMap (sideCoordinates s₀ p t 1 x)) = 1 ∧
      (extChartAt (𝓡∂ (n + 1)) (seamPointFst G s₀)).symm
        (D.Φ₁ (collarPointMap (sideCoordinates s₀ p t 1 x))) = x' ∧
      ∀ v, collarTangent (seamPointFst G s₀) D.Φ₁ (collarPointMap (sideCoordinates s₀ p t 1 x))
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) (collarPointMap ∘ sideCoordinates s₀ p t 1) x v)
          = (foldTangentFst G x').inverse v := by
  obtain ⟨⟨hxV, hs, hU⟩, hw⟩ := hx
  set u := collarPointMap (sideCoordinates s₀ p t 1 x)
  have hh : horizontal u = extChartAt (𝓡 n) s₀ (p x) := by simp [u, sideCoordinates]
  have h0 : u 0 = t x := by simp [u, sideCoordinates]
  have hκ : D.cut u = 1 := D.cut_eq_one u (hh ▸ hU) (h0 ▸ hw) (h0 ▸ ht.le)
  have hT : u ∈ D.T₁ := (D.tsupport_cut (subset_tsupport _ (by
    rw [mem_support, hκ]; norm_num))).1
  obtain ⟨x', hx', hfx, hsymm, hD⟩ := D.leg₁.exists_piecePoint hC (Or.inl rfl)
    (range_comp_subset_range _ _) (isClosed_range_seamPointFst G)
    (fun a ha b hb h => Sum.inl_injective (injOn_fold_offSeam G
      (inl_notMem_preimage_seam G ha) (inl_notMem_preimage_seam G hb) h))
    hxV hs (by simpa using ht) hT
  refine ⟨x', hx', hfx, hκ, hsymm, fun v => ?_⟩
  obtain ⟨r, rfl⟩ := (bijective_foldTangentFst G x').2 v
  rw [inverse_apply_of_bijective (bijective_foldTangentFst G x')]
  exact hD r

/-- **A point of the second side** in the coordinates of the second piece. -/
theorem SeamPointData.exists_snd (D : SeamPointData G gf₁ gf₂ B s₀ N) {x : P.M}
    (hx : x ∈ D.domain V p t) (ht : t x < 0) :
    ∃ x' : P₂.M, x' ∉ range (seamPointSnd G) ∧ G.fold (Sum.inr x') = x ∧
      D.cut (collarPointMap (sideCoordinates s₀ p t (-1) x)) = 1 ∧
      (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).symm
        (D.Φ₂ (collarPointMap (sideCoordinates s₀ p t (-1) x))) = x' ∧
      ∀ v, collarTangent (seamPointSnd G s₀) D.Φ₂
        (collarPointMap (sideCoordinates s₀ p t (-1) x))
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n)
          (collarPointMap ∘ sideCoordinates s₀ p t (-1)) x v) =
            (foldTangentSnd G x').inverse v := by
  obtain ⟨⟨hxV, hs, hU⟩, hw⟩ := hx
  set u := collarPointMap (sideCoordinates s₀ p t (-1) x)
  have hh : horizontal u = extChartAt (𝓡 n) s₀ (p x) := by simp [u, sideCoordinates]
  have h0 : u 0 = -t x := by simp [u, sideCoordinates]
  have hκ : D.cut u = 1 := D.cut_eq_one u (hh ▸ hU) (by rwa [h0, abs_neg]) (by linarith)
  have hT : u ∈ D.T₂ := (D.tsupport_cut (subset_tsupport _ (by
    rw [mem_support, hκ]; norm_num))).2
  obtain ⟨x', hx', hfx, hsymm, hD⟩ := D.leg₂.exists_piecePoint hC (Or.inr rfl)
    (range_comp_subset_range _ _) (isClosed_range_seamPointSnd G)
    (fun a ha b hb h => Sum.inr_injective (injOn_fold_offSeam G
      (inr_notMem_preimage_seam G ha) (inr_notMem_preimage_seam G hb) h))
    hxV hs (by simpa using ht) hT
  refine ⟨x', hx', hfx, hκ, hsymm, fun v => ?_⟩
  obtain ⟨r, rfl⟩ := (bijective_foldTangentSnd G x').2 v
  rw [inverse_apply_of_bijective (bijective_foldTangentSnd G x')]
  exact hD r

/-- **A point of the seam** in the coordinates of either piece. -/
theorem SeamPointData.seam_point (D : SeamPointData G gf₁ gf₂ B s₀ N) {x : P.M}
    (hx : x ∈ D.domain V p t) :
    ((extChartAt (𝓡∂ (n + 1)) (seamPointFst G s₀)).symm
        (D.Φ₁ (seamInclusion (extChartAt (𝓡 n) s₀ (p x)))) = seamPointFst G (p x) ∧
      (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).symm
        (D.Φ₂ (seamInclusion (extChartAt (𝓡 n) s₀ (p x)))) = seamPointSnd G (p x)) ∧
    (∀ v, collarTangent (seamPointFst G s₀) D.Φ₁
      (seamInclusion (extChartAt (𝓡 n) s₀ (p x))) (seamInclusion
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun y => extChartAt (𝓡 n) s₀ (p y)) x v)) =
          seamTangentFst G (p x) (footTangent G p x v)) ∧
    ∀ v, collarTangent (seamPointSnd G s₀) D.Φ₂
      (seamInclusion (extChartAt (𝓡 n) s₀ (p x))) (seamInclusion
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun y => extChartAt (𝓡 n) s₀ (p y)) x v)) =
          seamTangentSnd G (p x) (footTangent G p x v) := by
  obtain ⟨⟨hxV, hs, hU⟩, -⟩ := hx
  obtain ⟨hT₁, hT₂⟩ := D.seamInclusion_mem hU
  have h₁ := D.leg₁.isPolarLeg.isOpen_points
  have h₂ := D.leg₂.isPolarLeg.isOpen_points
  refine ⟨⟨?_, ?_⟩, fun v => ?_, fun v => ?_⟩
  · rw [(D.leg₁.mem_seam _ hT₁).2, (extChartAt (𝓡 n) s₀).left_inv hs]
  · rw [(D.leg₂.mem_seam _ hT₂).2, (extChartAt (𝓡 n) s₀).left_inv hs]
  · refine (congrArg (fun r : SeamVector n => collarTangent (seamPointFst G s₀) D.Φ₁ _
      (seamInclusion r)) (mfderiv_extChartAt_retraction hC hxV hs v)).trans ?_
    exact collarTangent_seamInclusion (contMDiff_seamPointFst G) h₁
      (D.leg₁.contDiffOn.mono D.leg₁.subset) D.leg₁.mem_target D.leg₁.mem_seam hs hT₁ _
  · refine (congrArg (fun r : SeamVector n => collarTangent (seamPointSnd G s₀) D.Φ₂ _
      (seamInclusion r)) (mfderiv_extChartAt_retraction hC hxV hs v)).trans ?_
    exact collarTangent_seamInclusion (contMDiff_seamPointSnd G) h₂
      (D.leg₂.contDiffOn.mono D.leg₂.subset) D.leg₂.mem_target D.leg₂.mem_seam hs hT₂ _

end QuantisationTheory.BVBFV

end
