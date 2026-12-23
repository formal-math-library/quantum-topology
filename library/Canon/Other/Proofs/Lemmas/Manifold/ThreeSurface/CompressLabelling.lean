import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Compress
import Canon.Other.Proofs.Lemmas.Topology.EdgeLoop
import Mathlib.Analysis.Convex.Contractible

/-!
# Labels of a compressed surface

Labellings of a surface and of its complement pass on to the surface compressed along an interior
disc, the slab between the two new discs taking the label of the outer side.
-/

noncomputable section

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M}

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The image of a path connected part of the source of a chart is joined in the target. -/
private theorem joinedIn_image {W : Set M}
    {A : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hA : IsPathConnected A) (hAs : A ⊆ e.source)
    (hAW : ∀ p ∈ A, e p ∈ W) {p q : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : p ∈ A) (hq : q ∈ A) : JoinedIn (W ∩ e.target) (e p) (e q) := by
  refine ((hA.image' (e.continuousOn.mono hAs)).joinedIn _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩).mono ?_
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨hAW r hr, e.map_source (hAs hr)⟩

namespace IsCompressionChart

/-- The source of a compression chart is convex. -/
theorem isConvex_source (he : IsCompressionChart S e) : Convex ℝ e.source := by
  rw [he.source_eq]
  exact (convex_ball _ _).prod (convex_Ioo _ _)

/-- The target of a compression chart is simply connected. -/
theorem isSimplyConnected_target (he : IsCompressionChart S e) : IsSimplyConnected e.target := by
  have : ContractibleSpace e.source :=
    he.isConvex_source.contractibleSpace ⟨(0, 0), he.mem_source (by simp) (by simp)⟩
  exact e.toHomeomorphSourceTarget.toHomotopyEquiv.simplyConnectedSpace_iff.1 inferInstance

/-- The closed core of a compression chart is closed. -/
theorem isClosed_image_core [T2Space M] (he : IsCompressionChart S e) :
    IsClosed (e '' (closedBall 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4))) :=
  (((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
    (e.continuousOn.mono fun p hp => he.mem_source
      (lt_of_le_of_lt (by simpa using hp.1) one_lt_two)
      ((abs_le.mpr hp.2).trans_lt (by norm_num)))).isClosed

/-- The closed core lies in the target. -/
theorem image_core_subset (he : IsCompressionChart S e) :
    e '' (closedBall 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4)) ⊆ e.target := by
  rintro _ ⟨p, hp, rfl⟩
  exact e.map_source (he.mem_source (lt_of_le_of_lt (by simpa using hp.1) one_lt_two)
    ((abs_le.mpr hp.2).trans_lt (by norm_num)))

/-- Off the closed core compression changes nothing. -/
theorem mem_compressed_iff_of_notMem_core (he : IsCompressionChart S e) {x : M}
    (hx : x ∉ e '' (closedBall 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4))) :
    x ∈ compressed S e ↔ x ∈ S := by
  by_cases hxt : x ∈ e.target
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ e.source, e p = x :=
      ⟨e.symm x, e.map_target hxt, e.right_inv hxt⟩
    rw [mem_compressed_iff hp, he.mem_iff p hp]
    have hp' : ‖p.1‖ ≤ 1 → 3 / 4 < |p.2| := fun h1 => not_le.mp fun h2 =>
      hx ⟨p, ⟨by simpa using h1, abs_le.mp h2⟩, rfl⟩
    constructor
    · intro hm
      have hle : ‖p.1‖ ≤ 1 := by nlinarith [norm_nonneg p.1, compressionProfile.le_one p.2]
      rw [compressionProfile.eq_one (hp' hle).le] at hm
      nlinarith [norm_nonneg p.1]
    · intro h1
      rw [h1, compressionProfile.eq_one (hp' h1.le).le, one_pow]
  · exact mem_compressed_iff_of_notMem hxt

variable {x₀ : M} {V : Type*} {act : FundamentalGroup M x₀ → V → V}

/-- A labelling of the surface passes on to the compressed surface. -/
theorem exists_labelling [T2Space M] (he : IsCompressionChart S e) (L : Labelling act S) :
    ∃ L' : Labelling act (compressed S e), ∀ (x : M) (hx' : x ∈ compressed S e) (hx : x ∈ S),
      x ∉ e '' (closedBall 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4)) →
      ∀ p, L'.toFun x hx' p = L.toFun x hx p := by
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hu2 : ((u, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ e.source :=
      he.mem_source (by simp [hu]) (by simp)
  have huS : e (u, 0) ∈ S ∩ e.target :=
    ⟨(he.mem_iff _ hu2).mpr hu, e.map_source hu2⟩
  refine L.exists_modify he.isClosed_image_core he.image_core_subset e.open_target
    he.isSimplyConnected_target.isPathConnected (fun _ _ _ _ hη hη' =>
      he.isSimplyConnected_target.path_homotopic (range_subset_iff.2 hη) (range_subset_iff.2 hη'))
    ?_ (fun _ => e (u, 0))
    (fun _ _ => huS) (fun x hx => ⟨univ, univ_mem, fun _ _ => .refl huS⟩) ?_
  · ext x
    exact and_congr_left fun hx => he.mem_compressed_iff_of_notMem_core hx
  · rintro x ⟨⟨hxS, hxt⟩, -⟩
    rw [← e.right_inv hxt] at hxS ⊢
    have hpath : IsPathConnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioo (-1 : ℝ) 1) :=
      (isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one).prod
        ((convex_Ioo _ _).isPathConnected (nonempty_Ioo.mpr (by norm_num)))
    have hsub : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ e.source := fun p hp =>
      he.mem_source (by rw [mem_sphere_zero_iff_norm.mp hp.1]; norm_num) (abs_lt.mpr hp.2)
    refine joinedIn_image hpath hsub
      (fun p hp => (he.mem_iff p (hsub hp)).mpr (by simpa using hp.1)) ?_ 
        ⟨by simpa using hu, by simp⟩
    exact ⟨by simpa using (he.mem_iff _ (e.map_target hxt)).mp hxS,
      abs_lt.mp (he.norm_lt_of_mem_source (e.map_target hxt)).2⟩

/-- A labelling of the complement passes on to the complement of the compressed surface, the slab
between the new discs taking the label of the outer side. -/
theorem exists_labelling_compl [T2Space M] (he : IsCompressionChart S e)
    (L : Labelling act Sᶜ) :
    ∃ L' : Labelling act (compressed S e)ᶜ,
      ∀ (x : M) (hx' : x ∈ (compressed S e)ᶜ) (hx : x ∈ Sᶜ),
        x ∉ e '' (closedBall 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4)) →
        ∀ p, L'.toFun x hx' p = L.toFun x hx p := by
  classical
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  set g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p => ‖p.1‖ ^ 2 - compressionProfile p.2
  have hgc : Continuous g := ((continuous_fst.norm).pow 2).sub
    (compressionProfile.contDiff.continuous.comp continuous_snd)
  set ref : M → M := fun x => if g (e.symm x) < 0 then e (0, 0) else e ((3 / 2 : ℝ) • u, 0)
  have hin : ((0, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ e.source := he.mem_source (by simp) (by simp)
  have hout : (((3 / 2 : ℝ) • u, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ e.source :=
    he.mem_source (by simp [norm_smul, hu]; norm_num) (by simp)
  have hrin : e (0, 0) ∈ Sᶜ ∩ e.target :=
    ⟨fun h => by simpa using (he.mem_iff _ hin).mp h, e.map_source hin⟩
  have hrout : e ((3 / 2 : ℝ) • u, 0) ∈ Sᶜ ∩ e.target :=
    ⟨fun h => by
      have := (he.mem_iff _ hout).mp h
      simp [norm_smul, hu] at this
      norm_num at this, e.map_source hout⟩
  have href : ∀ x, ref x ∈ Sᶜ ∩ e.target := fun x => by
    simp only [ref]
    split_ifs
    · exact hrin
    · exact hrout
  refine L.exists_modify he.isClosed_image_core he.image_core_subset e.open_target
    he.isSimplyConnected_target.isPathConnected (fun _ _ _ _ hη hη' =>
      he.isSimplyConnected_target.path_homotopic (range_subset_iff.2 hη) (range_subset_iff.2 hη'))
    ?_ ref
    (fun x _ => href x) ?_ ?_
  · ext x
    exact and_congr_left fun hx => not_congr (he.mem_compressed_iff_of_notMem_core hx)
  · rintro x ⟨hx, hxt⟩
    have hne : g (e.symm x) ≠ 0 := by
      rw [← e.right_inv hxt, mem_compl_iff, mem_compressed_iff (e.map_target hxt)] at hx
      exact sub_ne_zero.mpr hx
    have hcont : ContinuousAt (fun y => g (e.symm y)) x :=
      hgc.continuousAt.comp (e.continuousAt_symm hxt)
    rcases hne.lt_or_gt with h | h
    · refine ⟨_, hcont.preimage_mem_nhds (Iio_mem_nhds h), fun y hy => ?_⟩
      simp only [ref, if_pos h, if_pos (show g (e.symm y) < 0 from hy.1)]
      exact .refl hrin
    · refine ⟨_, hcont.preimage_mem_nhds (Ioi_mem_nhds h), fun y hy => ?_⟩
      simp only [ref, if_neg h.not_gt, if_neg (show 0 < g (e.symm y) from hy.1).not_gt]
      exact .refl hrout
  · rintro x ⟨⟨hxS, hxt⟩, hxK⟩
    set p := e.symm x
    have hp : p ∈ e.source := e.map_target hxt
    obtain ⟨hp2, hpt⟩ := he.norm_lt_of_mem_source hp
    have h1 : ‖p.1‖ ≠ 1 := fun h => hxS (e.right_inv hxt ▸ (he.mem_iff p hp).mpr h)
    simp only [ref]
    rw [show e.symm x = p from rfl, ← e.right_inv hxt]
    rcases h1.lt_or_gt with h | h
    · have h34 : 3 / 4 < |p.2| := not_le.mp fun hle =>
        hxK ⟨p, ⟨by simpa using h.le, abs_le.mp hle⟩, e.right_inv hxt⟩
      have hg : g p < 0 := by
        simp only [g, compressionProfile.eq_one h34.le]
        nlinarith [norm_nonneg p.1]
      rw [if_pos hg]
      refine joinedIn_image (W := Sᶜ) (A := ball 0 1 ×ˢ Ioo (-1) 1)
        (((convex_ball _ _).prod (convex_Ioo _ _)).isPathConnected
          ⟨(0, 0), by simp, by norm_num⟩) (fun q hq => he.mem_source
          (lt_of_lt_of_le (by simpa using hq.1) one_le_two) (abs_lt.mpr hq.2))
        (fun q hq hqS => ?_) ⟨by simpa using h, abs_lt.mp hpt⟩ ⟨by simp, by norm_num⟩
      have := (he.mem_iff q (he.mem_source (lt_of_lt_of_le (by simpa using hq.1) one_le_two)
        (abs_lt.mpr hq.2))).mp hqS
      simp [this] at hq
    · have hg : ¬ g p < 0 := by
        simp only [g, not_lt]
        nlinarith [compressionProfile.le_one p.2]
      rw [if_neg hg]
      refine joinedIn_image (W := Sᶜ) (isPathConnected_shell zero_le_one one_lt_two
        ((convex_Ioo (-1 : ℝ) 1).isPathConnected (nonempty_Ioo.mpr (by norm_num))))
        (fun q hq => he.mem_source hq.1.2 (abs_lt.mpr hq.2))
        (fun q hq hqS => ?_) ⟨⟨h, hp2⟩, abs_lt.mp hpt⟩
        ⟨by simp [norm_smul, hu]; norm_num, by norm_num⟩
      have := (he.mem_iff q (he.mem_source hq.1.2 (abs_lt.mpr hq.2))).mp hqS
      exact hq.1.1.ne' this

/-- A labelling of the surface gives one of the compressed surface. -/
theorem nonempty_labelling [T2Space M] (he : IsCompressionChart S e) (L : Labelling act S) :
    Nonempty (Labelling act (compressed S e)) :=
  ⟨(he.exists_labelling L).choose⟩

/-- A labelling of the complement gives one of the complement of the compressed surface. -/
theorem nonempty_labelling_compl [T2Space M] (he : IsCompressionChart S e)
    (L : Labelling act Sᶜ) : Nonempty (Labelling act (compressed S e)ᶜ) :=
  ⟨(he.exists_labelling_compl L).choose⟩

end IsCompressionChart

end Canon

end
