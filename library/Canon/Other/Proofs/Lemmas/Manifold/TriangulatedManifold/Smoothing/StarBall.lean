import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Smoothing.VertexCap

/-!
# Star-shaped neighbourhoods of a vertex are balls

Let the link of a vertex `v` of a triangulation be a sphere, as it is in a three-manifold without
boundary, and let a set in the open star of `v` meet each segment from `v` in a first part, whose
length is continuous in the far end and less than one. Space is carried onto the open star with the
closed unit ball on that set.

## Main results

* `Canon.Triangulation.exists_starBall`
-/

noncomputable section

open Set Metric Filter Topology

namespace Canon

namespace PLSmoothing

/-- The radius that carries `[0, 1]` linearly onto `[0, s]` and `[1, ∞)` onto `[s, 1)`. -/
def stretch (s t : ℝ) : ℝ := s * min t 1 + (1 - s) * (1 - (max t 1)⁻¹)

theorem stretch_of_le {s t : ℝ} (h : t ≤ 1) : stretch s t = s * t := by
  simp [stretch, h]

theorem stretch_of_ge {s t : ℝ} (h : 1 ≤ t) : stretch s t = 1 - (1 - s) / t := by
  rw [stretch, min_eq_right h, max_eq_left h]
  ring

theorem stretch_lt_one {s : ℝ} (h0 : 0 < s) (hs : s < 1) (t : ℝ) : stretch s t < 1 := by
  rcases le_total t 1 with h | h
  · rw [stretch_of_le h]
    exact (mul_le_of_le_one_right h0.le h).trans_lt hs
  · rw [stretch_of_ge h]
    linarith [div_pos (sub_pos.2 hs) (one_pos.trans_le h)]

theorem stretch_le_iff {s t : ℝ} (h0 : 0 < s) (h1 : s < 1) : stretch s t ≤ s ↔ t ≤ 1 := by
  refine ⟨fun h ↦ le_of_not_gt fun ht ↦ ?_, fun h ↦ by rw [stretch_of_le h]; nlinarith⟩
  rw [stretch_of_ge ht.le] at h
  have : (1 - s) / t < 1 - s := div_lt_self (sub_pos.2 h1) ht
  linarith

theorem stretch_strictMonoOn {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    StrictMonoOn (stretch s) (Ici 0) := by
  intro a ha b hb hab
  rcases le_or_gt b 1 with hb' | hb'
  · rw [stretch_of_le (hab.le.trans hb'), stretch_of_le hb']
    exact mul_lt_mul_of_pos_left hab h0
  rcases le_or_gt a 1 with ha' | ha'
  · exact ((stretch_le_iff h0 h1).2 ha').trans_lt
      (not_le.1 fun h ↦ hb'.not_ge ((stretch_le_iff h0 h1).1 h))
  · rw [stretch_of_ge ha'.le, stretch_of_ge hb'.le]
    have := div_lt_div_of_pos_left (sub_pos.2 h1) (one_pos.trans ha') hab
    linarith

theorem exists_stretch_eq {s r : ℝ} (h0 : 0 < s) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ t, 0 ≤ t ∧ stretch s t = r := by
  rcases le_or_gt r s with h | h
  · refine ⟨r / s, by positivity, ?_⟩
    rw [stretch_of_le ((div_le_one h0).2 h), mul_div_cancel₀ _ h0.ne']
  · refine ⟨(1 - s) / (1 - r), div_nonneg (by linarith) (by linarith), ?_⟩
    rw [stretch_of_ge ((one_le_div (sub_pos.2 hr1)).2 (by linarith)), div_div_cancel₀ (by linarith)]
    ring

end PLSmoothing

namespace Triangulation

open PLSmoothing

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

/-- Space is carried onto the open star of a vertex whose link is carried continuously and
bijectively onto the unit sphere, with the closed unit ball on the set cut out on each segment from
the vertex by a continuous bound greater than one on the inverse of the length. -/
theorem exists_starBall {v : Fin T.numVertices}
    {θ : (Fin T.numVertices → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hθc : ContinuousOn θ (vertexLink T.complex v))
    (hθ : BijOn θ (vertexLink T.complex v) (sphere 0 1))
    {D : (Fin T.numVertices → ℝ) → ℝ} (hD : ContinuousOn D (vertexLink T.complex v))
    (hD1 : ∀ y ∈ vertexLink T.complex v, 1 < D y) :
    ∃ d : EuclideanSpace ℝ (Fin 3) → geometricRealization T.complex,
      IsOpenEmbedding d ∧ range d = vertexStar T.complex v ∧
        d '' closedBall 0 1 = {x : geometricRealization T.complex | 0 < x.1 v ∧
          (1 - x.1 v) * D (linkPoint v x.1) ≤ 1} := by
  obtain ⟨φ, hφs, hφt, hφ⟩ := T.exists_starChart hθc hθ
  -- the end on the link of the segment in a direction
  let end' : EuclideanSpace ℝ (Fin 3) → Fin T.numVertices → ℝ :=
    fun u ↦ linkPoint v (φ.symm ((2 : ℝ)⁻¹ • u) : _ → ℝ)
  have hhalf : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (2 : ℝ)⁻¹ • u ∈ φ.target := by
    intro u hu
    rw [hφt, mem_ball_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 hu]
    norm_num
  have hlink : ∀ x ∈ φ.source, (x : _ → ℝ) v < 1 →
      linkPoint v (x : _ → ℝ) ∈ vertexLink T.complex v ∧
      ‖φ x‖ = 1 - (x : _ → ℝ) v := fun x hx h ↦ by
    have hm := linkPoint_mem x.2 (hφs ▸ hx : x ∈ vertexStar T.complex v) h
    exact ⟨hm, by rw [hφ, norm_smul, mem_sphere_zero_iff_norm.1 (hθ.mapsTo hm), mul_one,
      Real.norm_of_nonneg (sub_pos.2 h).le]⟩
  have hle : ∀ x : geometricRealization T.complex, (x : _ → ℝ) v ≤ 1 := fun x ↦
    (sum_eq_one_of_mem x.2) ▸
      Finset.single_le_sum (fun u _ ↦ nonneg_of_mem x.2 u) (Finset.mem_univ v)
  have hlt : ∀ x ∈ φ.source, φ x ≠ 0 → (x : _ → ℝ) v < 1 := fun x _ h ↦
    lt_of_le_of_ne (hle x) fun e ↦ h (by rw [hφ, e, sub_self, zero_smul])
  have hend : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      end' u ∈ vertexLink T.complex v ∧ θ (end' u) = u := by
    intro u hu
    have hx := φ.map_target (hhalf u hu)
    have hne : φ (φ.symm ((2 : ℝ)⁻¹ • u)) ≠ 0 := by
      rw [φ.right_inv (hhalf u hu)]
      exact smul_ne_zero (by norm_num) (ne_zero_of_mem_unit_sphere ⟨u, hu⟩)
    obtain ⟨hm, hn⟩ := hlink _ hx (hlt _ hx hne)
    refine ⟨hm, ?_⟩
    have he := hφ (φ.symm ((2 : ℝ)⁻¹ • u))
    rw [φ.right_inv (hhalf u hu)] at he hn
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_of_nonneg (by norm_num)] at hn
    rw [← hn] at he
    have h2 : (2 : ℝ)⁻¹ • u = (2 : ℝ)⁻¹ • θ (end' u) := by simpa [end'] using he
    exact (smul_right_injective _ (by norm_num : (2 : ℝ)⁻¹ ≠ 0) h2).symm
  let σ : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦ (D (end' u))⁻¹
  have hσ : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, 0 < σ u ∧ σ u < 1 := fun u hu ↦
    ⟨inv_pos.2 (one_pos.trans (hD1 _ (hend u hu).1)), inv_lt_one_of_one_lt₀ (hD1 _ (hend u hu).1)⟩
  have hσc : ContinuousOn σ (sphere 0 1) := by
    refine ContinuousOn.inv₀ (hD.comp ?_ fun u hu ↦ (hend u hu).1)
      fun u hu ↦ (one_pos.trans (hD1 _ (hend u hu).1)).ne'
    refine continuousOn_pi.2 fun w ↦ ?_
    have hs : ContinuousOn (fun u ↦ (φ.symm ((2 : ℝ)⁻¹ • u)).1) (sphere 0 1) :=
      continuous_subtype_val.comp_continuousOn
        (φ.continuousOn_symm.comp (continuous_const_smul _).continuousOn hhalf)
    simp only [end', linkPoint]
    split_ifs
    · exact continuousOn_const
    · refine ((continuous_apply w).comp_continuousOn hs).div
        (continuousOn_const.sub ((continuous_apply v).comp_continuousOn hs)) fun u hu ↦ ?_
      exact (sub_pos.2 (hlt _ (φ.map_target (hhalf u hu)) (by
        rw [φ.right_inv (hhalf u hu)]
        exact smul_ne_zero (by norm_num) (ne_zero_of_mem_unit_sphere ⟨u, hu⟩)))).ne'
  let dir : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z ↦ ‖z‖⁻¹ • z
  have hdir : ∀ z ≠ 0, dir z ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  let Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z ↦
    stretch (σ (dir z)) ‖z‖ • dir z
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ, dir]
  have hΨnorm : ∀ z ≠ 0, ‖Ψ z‖ = stretch (σ (dir z)) ‖z‖ ∧
      0 < stretch (σ (dir z)) ‖z‖ := fun z hz ↦ by
    have hs := hσ _ (hdir z hz)
    have hpos : 0 < stretch (σ (dir z)) ‖z‖ := by
      have := stretch_strictMonoOn hs.1 hs.2 (self_mem_Ici) (norm_nonneg z) (norm_pos_iff.2 hz)
      rwa [stretch_of_le zero_le_one, mul_zero] at this
    exact ⟨by rw [norm_smul, mem_sphere_zero_iff_norm.1 (hdir z hz), mul_one,
      Real.norm_of_nonneg hpos.le], hpos⟩
  have hΨball : ∀ z, Ψ z ∈ φ.target := fun z ↦ by
    rw [hφt, mem_ball_zero_iff]
    rcases eq_or_ne z 0 with rfl | hz
    · simp [hΨ0]
    · rw [(hΨnorm z hz).1]
      exact stretch_lt_one (hσ _ (hdir z hz)).1 (hσ _ (hdir z hz)).2 _
  have hΨc : Continuous Ψ := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, hΨ0]
      refine squeeze_zero_norm' ?_ (continuous_norm.tendsto' _ _ norm_zero)
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) one_pos] with w hw
      rcases eq_or_ne w 0 with rfl | hw0
      · simp [hΨ0]
      · rw [(hΨnorm w hw0).1, stretch_of_le (mem_ball_zero_iff.1 hw).le]
        exact mul_le_of_le_one_left (norm_nonneg w) (hσ _ (hdir w hw0)).2.le
    · have hd : ContinuousOn dir {0}ᶜ :=
        (continuous_norm.continuousOn.inv₀ fun w hw ↦ norm_ne_zero_iff.2 hw).smul continuousOn_id
      have hs : ContinuousOn (fun w ↦ stretch (σ (dir w)) ‖w‖) {0}ᶜ := by
        have h1 : ContinuousOn (fun w ↦ σ (dir w)) {0}ᶜ := hσc.comp hd hdir
        unfold stretch
        refine (h1.mul (by fun_prop)).add ((continuousOn_const.sub h1).mul ?_)
        exact continuousOn_const.sub ((by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin 3) ↦
          max ‖w‖ 1).continuousOn.inv₀ fun w _ ↦ (lt_max_of_lt_right one_pos).ne')
      exact (hs.smul hd).continuousAt (isOpen_compl_singleton.mem_nhds hz)
  have hΨinj : Function.Injective Ψ := by
    intro z w h
    rcases eq_or_ne z 0 with rfl | hz
    · rcases eq_or_ne w 0 with rfl | hw
      · rfl
      · have := congrArg norm h
        rw [hΨ0, norm_zero, (hΨnorm w hw).1] at this
        exact absurd this (hΨnorm w hw).2.ne
    rcases eq_or_ne w 0 with rfl | hw
    · have := congrArg norm h
      rw [hΨ0, norm_zero, (hΨnorm z hz).1] at this
      exact absurd this (hΨnorm z hz).2.ne'
    have hn := congrArg norm h
    rw [(hΨnorm z hz).1, (hΨnorm w hw).1] at hn
    have hu : dir z = dir w := by
      have h' : stretch (σ (dir z)) ‖z‖ • dir z = stretch (σ (dir w)) ‖w‖ • dir w := h
      rw [← hn] at h'
      exact smul_right_injective _ (hΨnorm z hz).2.ne' h'
    rw [← hu] at hn
    have hzw : ‖z‖ = ‖w‖ := (stretch_strictMonoOn (hσ _ (hdir z hz)).1 (hσ _ (hdir z hz)).2).injOn
      (norm_nonneg z) (norm_nonneg w) hn
    have hu' : ‖z‖⁻¹ • z = ‖w‖⁻¹ • w := hu
    rw [← hzw] at hu'
    exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 hz)) hu'
  have hΨsurj : ∀ p ∈ φ.target, ∃ z, Ψ z = p := by
    intro p hp
    rw [hφt, mem_ball_zero_iff] at hp
    rcases eq_or_ne p 0 with rfl | hp0
    · exact ⟨0, hΨ0⟩
    obtain ⟨t, ht, hts⟩ := exists_stretch_eq (hσ _ (hdir p hp0)).1 (norm_nonneg p) hp
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [stretch_of_le zero_le_one, mul_zero] at hts
      exact hp0 (norm_eq_zero.1 hts.symm)
    refine ⟨t • dir p, ?_⟩
    have hnorm : ‖t • dir p‖ = t := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 (hdir p hp0), mul_one, Real.norm_of_nonneg ht]
    have hdir' : dir (t • dir p) = dir p := by
      show ‖t • dir p‖⁻¹ • t • dir p = dir p
      rw [hnorm, inv_smul_smul₀ ht0]
    show stretch (σ (dir (t • dir p))) ‖t • dir p‖ • dir (t • dir p) = p
    rw [hdir', hnorm, hts]
    exact smul_inv_smul₀ (norm_ne_zero_iff.2 hp0) p
  let d : EuclideanSpace ℝ (Fin 3) → geometricRealization T.complex := fun z ↦ φ.symm (Ψ z)
  have hφd : ∀ z, φ (d z) = Ψ z := fun z ↦ φ.right_inv (hΨball z)
  have hdstar : ∀ z, 0 < (d z : _ → ℝ) v := fun z ↦ by
    have := φ.map_target (hΨball z)
    rwa [hφs] at this
  have hdc : Continuous d := φ.continuousOn_symm.comp_continuous hΨc hΨball
  have hdi : Function.Injective d := fun z w h ↦ hΨinj (φ.symm.injOn (hΨball z) (hΨball w) h)
  have hrange : range d = vertexStar T.complex v := by
    refine Subset.antisymm (range_subset_iff.2 hdstar) fun x hx ↦ ?_
    have hxs : x ∈ φ.source := hφs.symm ▸ hx
    obtain ⟨z, hz⟩ := hΨsurj _ (φ.map_source hxs)
    exact ⟨z, by simp [d, hz, φ.left_inv hxs]⟩
  obtain ⟨e, he, hed⟩ := exists_openPartialHomeomorph_of_injOn (n := 3)
    (fun y : EuclideanSpace ℝ (Fin 3) ↦ by
      rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
    (fun y : EuclideanSpace ℝ (Fin 3) ↦ by
      rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
    isOpen_univ hΨc.continuousOn hΨinj.injOn
  have hd : IsOpenEmbedding d := by
    have h : d = ⇑(e.trans φ.symm) := by rw [OpenPartialHomeomorph.coe_trans, hed]; rfl
    rw [h]
    refine (e.trans φ.symm).isOpenEmbedding (eq_univ_of_forall fun z ↦ ?_)
    exact ⟨show z ∈ e.source by rw [he]; exact mem_univ z,
      show e z ∈ φ.target by rw [hed]; exact hΨball z⟩
  refine ⟨d, hd, hrange, ?_⟩
  -- whether a point is in the ball, read in the coordinates of the star
  have hiff : ∀ z, z ∈ closedBall 0 1 ↔ (1 - (d z : _ → ℝ) v) * D (linkPoint v (d z)) ≤ 1 := by
    intro z
    rw [mem_closedBall_zero_iff]
    rcases eq_or_ne z 0 with rfl | hz
    · have hv : (d 0 : _ → ℝ) v = 1 := by
        by_contra hne
        obtain ⟨-, hn⟩ := hlink _ (φ.map_target (hΨball 0)) (lt_of_le_of_ne (hle _) hne)
        rw [show φ (φ.symm (Ψ 0)) = Ψ 0 from φ.right_inv (hΨball 0), hΨ0, norm_zero] at hn
        refine hne ?_
        show (φ.symm (Ψ 0)).1 v = 1
        rw [hΨ0]
        linarith
      simp [hv]
    have hxs : d z ∈ φ.source := φ.map_target (hΨball z)
    obtain ⟨hm, hn⟩ := hlink _ hxs (hlt _ hxs (by
      rw [hφd, ← norm_ne_zero_iff, (hΨnorm z hz).1]
      exact (hΨnorm z hz).2.ne'))
    rw [hφd, (hΨnorm z hz).1] at hn
    have hy : linkPoint v (d z : _ → ℝ) = end' (dir z) := by
      refine hθ.injOn hm (hend _ (hdir z hz)).1 ?_
      have h := hφ (d z)
      rw [hφd, ← hn] at h
      rw [(hend _ (hdir z hz)).2]
      exact (smul_right_injective _ (hΨnorm z hz).2.ne' h).symm
    rw [hy, ← hn, ← le_div_iff₀ (one_pos.trans (hD1 _ (hend _ (hdir z hz)).1)), one_div]
    exact (stretch_le_iff (hσ _ (hdir z hz)).1 (hσ _ (hdir z hz)).2).symm
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hdstar z, (hiff z).1 hz⟩
  · rintro ⟨hx0, hx1⟩
    obtain ⟨z, rfl⟩ := hrange.symm.subset (show x ∈ vertexStar T.complex v from hx0)
    exact ⟨z, (hiff z).2 hx1, rfl⟩

end Triangulation

end Canon

end
