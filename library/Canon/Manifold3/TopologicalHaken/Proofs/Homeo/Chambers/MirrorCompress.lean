/-
Mirror labels of a compressed surface.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.MirrorLevel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressLabelling

/-!
# Mirror labels and compressions

The labels of a surface with mirror labels pass on to the surface compressed along an interior
disc.  A point of the new discs has the edge of the rim and the points beside it have a label
that occurs beside the rim, so the new labels are again ends of the edges.  The boundary is not
touched.

## Main results

* `LowDimensionalTopology.Chambers.MirrorLabels.exists_compressed`: the labels of the compressed surface.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff unitInterval
open Canon (Labelling manifoldBoundary IsCompressionChart compressed compressionProfile)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

variable {M : Type*} [TopologicalSpace M]

/-- A concatenation stays where the two paths stay. -/
theorem trans_mem {W : Set M} {a b c : M} {η : Path a b} {ζ : Path b c} (hη : ∀ t, η t ∈ W)
    (hζ : ∀ t, ζ t ∈ W) (t : I) : η.trans ζ t ∈ W := by
  obtain ⟨s, hs⟩ | ⟨s, hs⟩ := Path.trans_range η ζ ▸ mem_range_self (f := η.trans ζ) t
  exacts [hs ▸ hη s, hs ▸ hζ s]

/-- The profile of a compression grows with the height. -/
theorem compressionProfile_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    compressionProfile a ≤ compressionProfile b := by
  rcases le_or_gt (3 / 4) b with hb | hb
  · rw [compressionProfile.eq_one (t := b) (hb.trans (le_abs_self b))]
    exact compressionProfile.le_one a
  · exact compressionProfile.strictMonoOn.monotoneOn ⟨ha, by linarith⟩ ⟨ha.trans hab, hb.le⟩ hab

/-- Every vector is a multiple by its norm of a unit vector. -/
theorem exists_unit (v : EuclideanSpace ℝ (Fin 2)) : ∃ d : EuclideanSpace ℝ (Fin 2), ‖d‖ = 1 ∧ ‖v‖ •
    d = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨EuclideanSpace.single 0 1, by simp, by simp⟩
  · refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]

variable [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M}

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The two ends of an arc in the source of a chart are joined within its image. -/
theorem joinedIn_chart {W : Set M} {A : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hA : IsPathConnected A)
    (hAs : A ⊆ e.source) (hAW : ∀ q ∈ A, e q ∈ W) {a b : EuclideanSpace ℝ (Fin 2) × ℝ} (ha : a ∈ A)
    (hb : b ∈ A) :
    JoinedIn (W ∩ e.target) (e a) (e b) := by
  have hA' := hA.image' (e.continuousOn.mono hAs)
  refine (hA'.joinedIn _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)).mono ?_
  exact image_subset_iff.2 fun q hq => ⟨hAW q hq, e.map_source (hAs hq)⟩

/-- A point of the compressed surface in the chart is joined in it to the band off the core. -/
theorem exists_joinedIn_band (he : IsCompressionChart S e) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : p ∈ e.source)
    (hm : ‖p.1‖ ^ 2 = compressionProfile p.2) :
    ∃ q ∈ e.source, ‖q.1‖ = 1 ∧ 3 / 4 < |q.2| ∧
      JoinedIn (compressed S e ∩ e.target) (e p) (e q) := by
  obtain ⟨d, hd, hpd⟩ := exists_unit p.1
  obtain ⟨hp1, hp2⟩ := he.norm_lt_of_mem_source hp
  obtain ⟨ε₀, hε₀, hε₀t⟩ : ∃ ε₀ : ℝ, |ε₀| = 1 ∧ ε₀ * |p.2| = p.2 := by
    rcases le_or_gt 0 p.2 with h | h
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, by simp, by rw [abs_of_neg h]; ring⟩
  set b := max |p.2| (7 / 8)
  have hb1 : b < 1 := max_lt hp2 (by norm_num)
  have hb0 : (7 / 8 : ℝ) ≤ b := le_max_right _ _
  have habs : ∀ τ, |p.2| ≤ τ → |ε₀ * τ| = τ := fun τ hτ => by
    rw [abs_mul, hε₀, one_mul, abs_of_nonneg ((abs_nonneg _).trans hτ)]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun τ => (√(compressionProfile τ) • d, ε₀ * τ)
  have hγ0 : γ |p.2| = p := by
    simp only [γ]
    rw [hε₀t, compressionProfile.apply_abs, ← hm, Real.sqrt_sq (norm_nonneg _), hpd]
  have hpos : ∀ τ, |p.2| ≤ τ → 0 ≤ compressionProfile τ := fun τ hτ => by
    refine le_trans ?_ (compressionProfile_mono (abs_nonneg _) hτ)
    rw [compressionProfile.apply_abs, ← hm]
    positivity
  have hnorm : ∀ τ, |p.2| ≤ τ → ‖(γ τ).1‖ = √(compressionProfile τ) := fun τ _ => by
    simp [γ, norm_smul, hd, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsrc : ∀ τ ∈ Icc |p.2| b, γ τ ∈ e.source := fun τ hτ => by
    refine he.mem_source ?_ (by rw [habs τ hτ.1]; exact hτ.2.trans_lt hb1)
    rw [hnorm τ hτ.1]
    linarith [Real.sqrt_le_sqrt (compressionProfile.le_one τ), Real.sqrt_one]
  have hγb : ‖(γ b).1‖ = 1 := by
    rw [hnorm b (le_max_left _ _),
      compressionProfile.eq_one (by rw [abs_of_nonneg (by linarith)]; linarith), Real.sqrt_one]
  refine ⟨γ b, hsrc b ⟨le_max_left _ _, le_rfl⟩, hγb,
    by rw [habs b (le_max_left _ _)]; linarith, ?_⟩
  rw [← hγ0]
  refine joinedIn_chart (A := γ '' Icc |p.2| b) (W := compressed S e)
    ((convex_Icc _ _).isPathConnected (nonempty_Icc.2 (le_max_left _ _)) |>.image
      (((compressionProfile.contDiff.continuous.sqrt).smul continuous_const).prodMk
        (continuous_const.mul continuous_id)))
    (image_subset_iff.2 hsrc) ?_ (mem_image_of_mem _ ⟨le_rfl, le_max_left _ _⟩)
    (mem_image_of_mem _ ⟨le_max_left _ _, le_rfl⟩)
  rintro _ ⟨τ, hτ, rfl⟩
  refine (IsCompressionChart.mem_compressed_iff (hsrc τ hτ)).2 ?_
  rw [hnorm τ hτ.1, Real.sq_sqrt (hpos τ hτ.1), ← compressionProfile.apply_abs (ε₀ * τ),
    habs τ hτ.1]

/-- A point of the chart off the compressed surface is joined, off that surface, to a point off
the core inside or outside the band. -/
theorem exists_joinedIn_off (he : IsCompressionChart S e) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : p ∈ e.source)
    (hm : ‖p.1‖ ^ 2 ≠ compressionProfile p.2) :
    ∃ q ∈ e.source, ((‖q.1‖ < 1 ∧ 3 / 4 < |q.2|) ∨ 1 < ‖q.1‖) ∧
      JoinedIn ((compressed S e)ᶜ ∩ e.target) (e p) (e q) := by
  obtain ⟨d, hd, hpd⟩ := exists_unit p.1
  obtain ⟨hp1, hp2⟩ := he.norm_lt_of_mem_source hp
  rcases hm.lt_or_gt with hlt | hgt
  · -- the vertical segment away from height zero
    obtain ⟨ε₀, hε₀, hε₀t⟩ : ∃ ε₀ : ℝ, |ε₀| = 1 ∧ ε₀ * |p.2| = p.2 := by
      rcases le_or_gt 0 p.2 with h | h
      · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg h]⟩
      · exact ⟨-1, by simp, by rw [abs_of_neg h]; ring⟩
    set b := max |p.2| (7 / 8)
    have hb1 : b < 1 := max_lt hp2 (by norm_num)
    have hb0 : (7 / 8 : ℝ) ≤ b := le_max_right _ _
    have habs : ∀ τ, |p.2| ≤ τ → |ε₀ * τ| = τ := fun τ hτ => by
      rw [abs_mul, hε₀, one_mul, abs_of_nonneg ((abs_nonneg _).trans hτ)]
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun τ => (p.1, ε₀ * τ)
    have hsrc : ∀ τ ∈ Icc |p.2| b, γ τ ∈ e.source := fun τ hτ =>
      he.mem_source hp1 (by rw [habs τ hτ.1]; exact hτ.2.trans_lt hb1)
    have hin : ‖p.1‖ < 1 := by
      nlinarith [norm_nonneg p.1, compressionProfile.le_one p.2]
    refine ⟨γ b, hsrc b ⟨le_max_left _ _, le_rfl⟩,
      Or.inl ⟨hin, by rw [habs b (le_max_left _ _)]; linarith⟩, ?_⟩
    rw [show p = γ |p.2| from Prod.ext rfl hε₀t.symm]
    refine joinedIn_chart (A := γ '' Icc |p.2| b)
      ((convex_Icc _ _).isPathConnected (nonempty_Icc.2 (le_max_left _ _)) |>.image
        (continuous_const.prodMk (continuous_const.mul continuous_id)))
      (image_subset_iff.2 hsrc) ?_ (mem_image_of_mem _ ⟨le_rfl, le_max_left _ _⟩)
      (mem_image_of_mem _ ⟨le_max_left _ _, le_rfl⟩)
    rintro _ ⟨τ, hτ, rfl⟩
    rw [mem_compl_iff, IsCompressionChart.mem_compressed_iff (hsrc τ hτ)]
    refine ne_of_lt (lt_of_lt_of_le hlt ?_)
    rw [← compressionProfile.apply_abs p.2, ← compressionProfile.apply_abs (ε₀ * τ), habs τ hτ.1]
    exact compressionProfile_mono (abs_nonneg _) hτ.1
  · -- the radial segment outwards
    set b := max ‖p.1‖ (3 / 2)
    have hb2 : b < 2 := max_lt hp1 (by norm_num)
    have hb0 : (3 / 2 : ℝ) ≤ b := le_max_right _ _
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun s => (s • d, p.2)
    have hnorm : ∀ s, ‖p.1‖ ≤ s → ‖(γ s).1‖ = s := fun s hs => by
      simp [γ, norm_smul, hd, abs_of_nonneg ((norm_nonneg _).trans hs)]
    have hsrc : ∀ s ∈ Icc ‖p.1‖ b, γ s ∈ e.source := fun s hs =>
      he.mem_source (by rw [hnorm s hs.1]; exact hs.2.trans_lt hb2) hp2
    refine ⟨γ b, hsrc b ⟨le_max_left _ _, le_rfl⟩,
      Or.inr (by rw [hnorm b (le_max_left _ _)]; linarith), ?_⟩
    rw [show p = γ ‖p.1‖ from Prod.ext hpd.symm rfl]
    refine joinedIn_chart (A := γ '' Icc ‖p.1‖ b)
      ((convex_Icc _ _).isPathConnected (nonempty_Icc.2 (le_max_left _ _)) |>.image
        ((continuous_id.smul continuous_const).prodMk continuous_const))
      (image_subset_iff.2 hsrc) ?_ (mem_image_of_mem _ ⟨le_rfl, le_max_left _ _⟩)
      (mem_image_of_mem _ ⟨le_max_left _ _, le_rfl⟩)
    rintro _ ⟨s, hs, rfl⟩
    rw [mem_compl_iff, IsCompressionChart.mem_compressed_iff (hsrc s hs), hnorm s hs.1]
    refine ne_of_gt (lt_of_lt_of_le hgt ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) hs.1 2

variable {x₀ : M} {V : Type*} [MulAction (FundamentalGroup M x₀) V]
  {T : SimpleGraph V} {B : BoundarySets x₀ V}

/-- Mirror labels pass on to a compressed surface. -/
theorem MirrorLabels.exists_compressed [T2Space M] (L : MirrorLabels T B S)
    (he : IsCompressionChart S e) : Nonempty (MirrorLabels T B (compressed S e)) := by
  classical
  obtain ⟨Ls, hLs⟩ := he.exists_labelling L.edge
  obtain ⟨Lc, hLc⟩ := he.exists_labelling_compl L.label
  set core := e '' (closedBall 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4)) with hcore
  have hhom : ∀ {a b : M} (p : Path.Homotopic.Quotient x₀ a) (η η' : Path a b),
      (∀ t, η t ∈ e.target) → (∀ t, η' t ∈ e.target) →
      p.trans (qmk η) = p.trans (qmk η') := fun p η η' h h' =>
    congrArg _ (Path.Homotopic.Quotient.eq.2 (he.isSimplyConnected_target.path_homotopic
      (range_subset_iff.2 h) (range_subset_iff.2 h')))
  have hnotcore : ∀ q ∈ e.source, (1 < ‖q.1‖ ∨ 3 / 4 < |q.2|) → e q ∉ core := by
    rintro q hq h ⟨r, hr, hre⟩
    have hrs : r ∈ e.source := he.mem_source (lt_of_le_of_lt (by simpa using hr.1) one_lt_two)
      ((abs_le.mpr hr.2).trans_lt (by norm_num))
    rw [← e.injOn hrs hq hre] at h
    rcases h with h | h
    · linarith [show ‖r.1‖ ≤ 1 by simpa using hr.1]
    · linarith [abs_le.mpr hr.2]
  have hout : ∀ y ∈ manifoldBoundary 3 M, y ∉ core := fun y hy hy' => by
    rw [Canon.manifoldBoundary_eq_boundary] at hy
    exact disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary
      (he.target_subset (he.image_core_subset hy')) hy
  have hiff : ∀ {y}, y ∉ core → (y ∈ compressed S e ↔ y ∈ S) :=
    fun {_} hy => he.mem_compressed_iff_of_notMem_core hy
  -- the point of the rim at height zero
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have husrc : ((u, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ e.source := he.mem_source (by simp [hu])
      (by simp)
  have huS : e (u, 0) ∈ S := (he.mem_iff _ husrc).2 hu
  have hband : IsPathConnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioo (-1 : ℝ) 1) :=
    (isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one).prod
      ((convex_Ioo _ _).isPathConnected (nonempty_Ioo.mpr (by norm_num)))
  have hballs : IsPathConnected (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioo (-1 : ℝ) 1) :=
    ((convex_ball _ _).prod (convex_Ioo _ _)).isPathConnected ⟨(0, 0), by simp, by norm_num⟩
  have hshell := Canon.isPathConnected_shell zero_le_one one_lt_two
    ((convex_Ioo (-1 : ℝ) 1).isPathConnected (nonempty_Ioo.mpr (by norm_num)))
  have hsrcball : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ e.source := fun q hq =>
    he.mem_source (lt_trans (by simpa using hq.1) one_lt_two) (abs_lt.2 hq.2)
  -- the edge in the chart is that of the rim
  have hE : ∀ y (hy : y ∈ compressed S e), y ∈ e.target → ∀ p (η : Path y (e (u, 0))),
      (∀ t, η t ∈ e.target) →
        Ls.toFun y hy p = L.edge.toFun _ huS (p.trans (qmk η)) := fun y hy hyt p η hη => by
    obtain ⟨r, hr, rfl⟩ : ∃ r ∈ e.source, e r = y :=
      ⟨e.symm y, e.map_target hyt, e.right_inv hyt⟩
    obtain ⟨q, hq, hq1, hq2, κ, hκ⟩ := exists_joinedIn_band he hr
      ((IsCompressionChart.mem_compressed_iff hr).1 hy)
    have hqS : e q ∈ S := (he.mem_iff q hq).2 hq1
    have hqK : e q ∉ core := hnotcore q hq (Or.inr hq2)
    obtain ⟨ζ, hζ⟩ := joinedIn_chart (e := e) (W := S) hband
      (fun a ha => he.mem_source (by rw [mem_sphere_zero_iff_norm.1 ha.1]; norm_num)
        (abs_lt.2 ha.2))
      (fun a ha => (he.mem_iff a (he.mem_source (by rw [mem_sphere_zero_iff_norm.1 ha.1]; norm_num)
        (abs_lt.2 ha.2))).2 (mem_sphere_zero_iff_norm.1 ha.1))
      (a := q) (b := (u, 0)) ⟨mem_sphere_zero_iff_norm.2 hq1,
        abs_lt.1 (he.norm_lt_of_mem_source hq).2⟩ ⟨mem_sphere_zero_iff_norm.2 hu, by norm_num⟩
    rw [← Ls.map_path _ _ hy ((hiff hqK).2 hqS) p κ fun t => (hκ t).1,
      hLs _ _ hqS hqK, ← L.edge.map_path _ _ hqS huS _ ζ fun t => (hζ t).1,
      Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
      hhom p (κ.trans ζ) η (trans_mem (fun t => (hκ t).2) fun t => (hζ t).2) hη]
  -- the labels beside the rim
  have hN : ∀ r : EuclideanSpace ℝ (Fin 2) × ℝ, (r = (0, 0) ∨ r = ((3 / 2 : ℝ) • u, 0)) →
      ∀ (hr : e r ∈ Sᶜ) (pu : Path.Homotopic.Quotient x₀ (e (u, 0)))
        (ξ : Path (e (u, 0)) (e r)), (∀ t, ξ t ∈ e.target) →
        L.label.toFun _ hr (pu.trans (qmk ξ)) = (L.edge.toFun _ huS pu).1 ∨
          L.label.toFun _ hr (pu.trans (qmk ξ)) = (L.edge.toFun _ huS pu).2 := by
    intro r hr hrS pu ξ hξ
    obtain ⟨O, hO, huO, hends⟩ := L.near _ huS pu
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun s => (s • u, 0)
    have hγc : Continuous γ := (continuous_id.smul continuous_const).prodMk continuous_const
    have hγ1 : γ 1 = (u, 0) := by simp [γ]
    have hnhds : {s : ℝ | γ s ∈ e.source ∧ e (γ s) ∈ O} ∈ 𝓝 (1 : ℝ) :=
      hγc.continuousAt.preimage_mem_nhds (t := e.source ∩ e ⁻¹' O)
        (by rw [hγ1]; exact (e.isOpen_inter_preimage hO).mem_nhds ⟨husrc, huO⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    set δ := min (ε / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
    have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
    have hnormγ : ∀ s, 0 ≤ s → ‖(γ s).1‖ = s := fun s hs => by
      simp [γ, norm_smul, hu, abs_of_nonneg hs]
    -- a point beside the rim on the side of the representative
    obtain ⟨s, hs, hjoin⟩ : ∃ s : ℝ, |s - 1| ≤ δ ∧
        JoinedIn (Sᶜ ∩ e.target) (e (γ s)) (e r) := by
      rcases hr with rfl | rfl
      · refine ⟨1 - δ, by rw [abs_le]; constructor <;> linarith,
          joinedIn_chart (W := Sᶜ) hballs hsrcball (fun a ha haS =>
            (by simpa using ha.1 : ‖a.1‖ < 1).ne ((he.mem_iff a (hsrcball ha)).1 haS))
          ⟨?_, by norm_num [γ]⟩ ⟨by simp, by norm_num⟩⟩
        · rw [mem_ball_zero_iff, hnormγ _ (by linarith)]
          linarith
      · refine ⟨1 + δ, by rw [abs_le]; constructor <;> linarith, joinedIn_chart (W := Sᶜ) hshell
          (fun a ha => he.mem_source ha.1.2 (abs_lt.2 ha.2))
          (fun a ha haS => ha.1.1.ne' ((he.mem_iff a (he.mem_source ha.1.2 (abs_lt.2 ha.2))).1 haS))
          ⟨?_, by norm_num [γ]⟩ ⟨?_, by norm_num⟩⟩
        · rw [hnormγ _ (by linarith)]
          constructor <;> linarith
        · rw [norm_smul, hu]
          norm_num
    have hsub : ∀ a ∈ γ '' uIcc 1 s, a ∈ e.source ∧ e a ∈ O := by
      rintro _ ⟨b, hb, rfl⟩
      refine hball (Metric.mem_ball.2 ?_)
      rw [Real.dist_eq]
      exact ((abs_sub_left_of_mem_uIcc hb).trans hs).trans_lt hδε
    obtain ⟨α, hα⟩ := joinedIn_chart (e := e) (W := O)
      ((convex_uIcc (1 : ℝ) s).isPathConnected nonempty_uIcc |>.image hγc)
      (fun a ha => (hsub a ha).1) (fun a ha => (hsub a ha).2)
      (a := (u, 0)) (b := γ s) ⟨1, left_mem_uIcc, hγ1⟩ (mem_image_of_mem _ right_mem_uIcc)
    obtain ⟨ζ, hζ⟩ := hjoin
    have hsS : e (γ s) ∈ Sᶜ := ζ.source ▸ (hζ 0).1
    have := hends _ hsS α fun t => (hα t).1
    rwa [← L.label.map_path _ _ hsS hrS _ ζ fun t => (hζ t).1,
      Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
      hhom pu (α.trans ζ) ξ (trans_mem (fun t => (hα t).2) fun t => (hζ t).2) hξ] at this
  refine ⟨{
    label := Lc
    edge := Ls
    edge_adj := fun y hy p => ?_
    near := fun y hy p => ?_
    label_mem := fun y hy hb p => ?_
    edge_mem := fun y hy hb p => ?_ }⟩
  · by_cases hyt : y ∈ e.target
    · obtain ⟨η, hη⟩ := he.isSimplyConnected_target.isPathConnected.joinedIn y hyt _
        (e.map_source husrc)
      rw [hE y hy hyt p η hη]
      exact L.edge_adj _ _ _
    · have hyK : y ∉ core := fun h => hyt (he.image_core_subset h)
      rw [hLs y hy ((hiff hyK).1 hy) hyK]
      exact L.edge_adj _ _ _
  · by_cases hyt : y ∈ e.target
    swap
    · have hyK : y ∉ core := fun h => hyt (he.image_core_subset h)
      obtain ⟨O, hO, hyO, hends⟩ := L.near y ((hiff hyK).1 hy) p
      refine ⟨O \ core, hO.sdiff he.isClosed_image_core, ⟨hyO, hyK⟩, fun x hx η hη => ?_⟩
      have hxK : x ∉ core := η.target ▸ (hη 1).2
      rw [hLc x hx (fun h => hx ((hiff hxK).2 h)) hxK, hLs y hy _ hyK]
      exact hends x _ η fun t => (hη t).1
    refine ⟨e.target, e.open_target, hyt, fun x hx η hη => ?_⟩
    have hxt : x ∈ e.target := η.target ▸ hη 1
    obtain ⟨r, hr, rfl⟩ : ∃ r ∈ e.source, e r = x :=
      ⟨e.symm x, e.map_target hxt, e.right_inv hxt⟩
    obtain ⟨q, hq, hq12, κ, hκ⟩ := exists_joinedIn_off he hr
      fun h => hx ((IsCompressionChart.mem_compressed_iff hr).2 h)
    have hqK : e q ∉ core := hnotcore q hq (hq12.elim (fun h => Or.inr h.2) Or.inl)
    have hqS : e q ∈ Sᶜ := fun h => by
      have := (he.mem_iff q hq).1 h
      rcases hq12 with ⟨h1, -⟩ | h1 <;> linarith
    -- on to the representative
    obtain ⟨rep, hrep, hjoin⟩ : ∃ rep : EuclideanSpace ℝ (Fin 2) × ℝ,
        (rep = (0, 0) ∨ rep = ((3 / 2 : ℝ) • u, 0)) ∧
        JoinedIn (Sᶜ ∩ e.target) (e q) (e rep) := by
      obtain ⟨hq1', hq2'⟩ := he.norm_lt_of_mem_source hq
      rcases hq12 with ⟨h1, -⟩ | h1
      · exact ⟨_, Or.inl rfl, joinedIn_chart (W := Sᶜ) hballs hsrcball
          (fun a ha haS =>
            (by simpa using ha.1 : ‖a.1‖ < 1).ne ((he.mem_iff a (hsrcball ha)).1 haS))
          ⟨mem_ball_zero_iff.2 h1, abs_lt.1 hq2'⟩ ⟨by simp, by norm_num⟩⟩
      · exact ⟨_, Or.inr rfl, joinedIn_chart (W := Sᶜ) hshell
          (fun a ha => he.mem_source ha.1.2 (abs_lt.2 ha.2))
          (fun a ha haS => ha.1.1.ne' ((he.mem_iff a (he.mem_source ha.1.2 (abs_lt.2 ha.2))).1 haS))
          ⟨⟨h1, hq1'⟩, abs_lt.1 hq2'⟩ ⟨by rw [norm_smul, hu]; norm_num, by norm_num⟩⟩
    obtain ⟨ζ, hζ⟩ := hjoin
    obtain ⟨ρ, hρ⟩ := he.isSimplyConnected_target.isPathConnected.joinedIn y hyt _
      (e.map_source husrc)
    have hrepS : e rep ∈ Sᶜ := ζ.target ▸ (hζ 1).1
    have hy' := hN rep hrep hrepS (p.trans (qmk ρ)) (ρ.symm.trans (η.trans (κ.trans ζ)))
      (trans_mem (fun t => hρ _) (trans_mem hη (trans_mem (fun t => (hκ t).2) fun t => (hζ t).2)))
    rw [← hE y hy hyt p ρ hρ] at hy'
    rw [← Lc.map_path _ _ hx (κ.target ▸ (hκ 1).1) _ κ fun t => (hκ t).1, hLc _ _ hqS hqK,
      ← L.label.map_path _ _ hqS hrepS _ ζ fun t => (hζ t).1]
    simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
        (qmk ρ) (Path.Homotopic.Quotient.symm (qmk ρ)), Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans] using hy'
  · have hyK := hout y hb
    rw [hLc y hy (fun h => hy ((hiff hyK).2 h)) hyK]
    exact L.label_mem _ _ _ _
  · have hyK := hout y hb
    rw [hLs y hy ((hiff hyK).1 hy) hyK]
    exact L.edge_mem _ _ _ _

end LowDimensionalTopology.Chambers
