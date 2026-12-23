import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.BoxBicollar
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.LocallyCube
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.SmallSphere

/-!
# Balls around a point

A piecewise-linear function on a compact manifold that vanishes at one point only and is positive
elsewhere has small sublevels that are balls.

## Main results

* `PLTopology.exists_mul_norm_le`: such a function grows at least linearly.
* `PLTopology.exists_isBall_sublevel`: its small sublevels are balls.
-/

open Set Filter Topology Canon Canon.Ends Canon.GluingSpines Geometry.SimplicialComplex
  HandleCalculus PLBlob
open scoped Manifold

namespace PLTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A piecewise-affine function on a compact polyhedron that vanishes at one point only and is
positive elsewhere grows at least linearly. -/
theorem exists_mul_norm_le {A : Set E} (hA : IsCompactPolyhedron A) {f : E → ℝ}
    (hf : IsPiecewiseAffineOn f A) {x : E} (hfx : f x = 0) (hpos : ∀ y ∈ A, y ≠ x → 0 < f y) :
    ∃ c > 0, ∀ y ∈ A, c * ‖y - x‖ ≤ f y := by
  let p₀ : E × ℝ := (x, 0)
  have hg : IsPiecewiseAffineOn (fun y ↦ (y, f y)) A :=
    (isPiecewiseAffineOn_continuousAffineMap (.id ℝ E) A).prodMk hf
  have hG : IsCompactPolyhedron ((fun y ↦ (y, f y)) '' A) :=
    isCompactPolyhedron_image hA hg
  set G := (fun y ↦ (y, f y)) '' A with hGdef
  obtain ⟨r, hr, hconic⟩ := Metric.eventually_nhds_iff_ball.1 (exists_conic hG p₀)
  have hr2 := half_pos hr
  -- the part of the graph outside a small ball
  have hS : IsCompact (G ∩ {p | r / 2 ≤ ‖p - p₀‖}) :=
    (isCompact_of_isCompactPolyhedron hG).inter_right
      (isClosed_le continuous_const (by fun_prop))
  have hne : ∀ p ∈ G ∩ {p | r / 2 ≤ ‖p - p₀‖}, 0 < ‖p - p₀‖ := fun p hp ↦ hr2.trans_le hp.2
  obtain ⟨m, hm, hmS⟩ := hS.exists_forall_le' (f := fun p ↦ p.2 / ‖p - p₀‖)
    (continuousOn_snd.div (by fun_prop) fun p hp ↦ (hne p hp).ne') (a := 0) <| by
      rintro _ ⟨⟨y, hy, rfl⟩, h⟩
      refine div_pos (hpos y hy ?_) (hr2.trans_le h)
      rintro rfl
      exact (hr2.trans_le h).ne' (by simp [p₀, hfx])
  refine ⟨m, hm, fun y hy ↦ ?_⟩
  rcases eq_or_ne y x with rfl | hyx
  · simp [hfx]
  have hyG : (y, f y) ∈ G := mem_image_of_mem _ hy
  have hN : ‖y - x‖ ≤ ‖(y, f y) - p₀‖ := norm_fst_le ((y, f y) - p₀)
  have hN0 : 0 < ‖(y, f y) - p₀‖ := (norm_pos_iff.2 (sub_ne_zero.2 hyx)).trans_le hN
  suffices h : m * ‖(y, f y) - p₀‖ ≤ f y from (by gcongr : _ ≤ _).trans h
  rcases le_total (r / 2) ‖(y, f y) - p₀‖ with h | h
  · exact (le_div_iff₀ hN0).1 (hmS _ ⟨hyG, h⟩)
  · set N := ‖(y, f y) - p₀‖ with hNdef
    set z := p₀ + (r / 2 / N) • ((y, f y) - p₀) with hz
    have hzN : ‖z - p₀‖ = r / 2 := by
      rw [hz, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), ← hNdef,
        div_mul_cancel₀ _ hN0.ne']
    have hzG : z ∈ G := by
      refine (hconic z ?_ (N / (r / 2)) ⟨by positivity, (div_le_one hr2).2 h⟩).1 ?_
      · rw [mem_ball_iff_norm, hzN]
        exact half_lt_self hr
      · rwa [hz, add_sub_cancel_left, smul_smul, div_mul_div_cancel₀ hr2.ne', div_self hN0.ne',
          one_smul, add_sub_cancel]
    have := hmS z ⟨hzG, hzN.ge⟩
    have hz2 : z.2 = r / 2 / N * f y := by simp [hz, p₀]
    rw [hzN, hz2, le_div_iff₀ hr2, div_mul_eq_mul_div, le_div_iff₀ hN0] at this
    nlinarith

/-- **Balls around a point.** If a piecewise-linear function on a manifold vanishes at one point
only and is positive elsewhere, then its small sublevels are balls. -/
theorem exists_isBall_sublevel {k : ℕ} {M : Manifold (k + 1)} {F : M → ℝ}
    (hF : PL.IsPLMap 𝓘(ℝ, ℝ) F) {q : M} (hq : F q = 0) (hpos : ∀ v, v ≠ q → 0 < F v) :
    ∃ s₀ > 0, ∀ s ∈ Ioo 0 s₀, ∃ (L : Manifold (k + 1)) (i : L → M), L.IsBall ∧
      IsPiece i {v | F v ≤ s} := by
  obtain ⟨f, hf⟩ := exists_extension (Q := univ) fun v : M ↦ ⟨F v, trivial⟩
  have hP := isCompactPolyhedron_of_isLocallyCube M.isCompact M.isLocallyCube
  have hfP : IsPiecewiseAffineOn f M.carrier := (isPL_iff_isPiecewiseAffineOn hf).1 hF
  have hfq : f q = 0 := (hf q).trans hq
  obtain ⟨c, hc, hcf⟩ := exists_mul_norm_le hP hfP hfq fun v hv hvq ↦
    (hpos ⟨v, hv⟩ fun h ↦ hvq (congrArg Subtype.val h)).trans_eq (hf ⟨v, hv⟩).symm
  -- an embedding for which the function is the norm
  let Ψ (v : Fin M.ambientDim → ℝ) : (Fin M.ambientDim → ℝ) × ℝ := (c • (v - q), f v)
  have hΨ : IsPiecewiseAffineOn Ψ M.carrier := by
    refine ((isPiecewiseAffineOn_continuousAffineMap (c • (ContinuousAffineMap.id ℝ _ -
      ContinuousAffineMap.const ℝ _ q.1)) M.carrier).prodMk hfP).congr fun v _ ↦ ?_
    simp [Ψ]
  have hnorm (v : M) : ‖Ψ v‖ = f v := by
    have h0 : 0 ≤ f v := (mul_nonneg hc.le (norm_nonneg _)).trans (hcf v v.2)
    rw [Prod.norm_def, Real.norm_of_nonneg h0, norm_smul, Real.norm_of_nonneg hc.le]
    exact max_eq_right (hcf v v.2)
  have hΨq : Ψ q = 0 := by simp [Ψ, hfq]
  set Q := Ψ '' M.carrier with hQdef
  have hQ : IsCompactPolyhedron Q := isCompactPolyhedron_image hP hΨ
  have hbij : IsPiecewiseAffineBijOn Ψ M.carrier Q := ⟨hΨ, InjOn.bijOn_image fun v _ w _ h ↦
    sub_left_injective (smul_right_injective _ hc.ne' (congrArg Prod.fst h))⟩
  obtain ⟨R, hR, hg⟩ := (isLocallyCube_iff q.2).1 (M.isLocallyCube q q.2)
  have hg' : SameGerm Q 0 R 0 := (hΨq ▸ sameGerm_of_bijOn hP hbij q.2).symm.trans hg
  obtain ⟨r, hr, hconic⟩ := Metric.eventually_nhds_iff_ball.1 (exists_conic hQ 0)
  obtain ⟨s₀, hs₀, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((exists_bijOn_inter_sphere (isPiecewiseAffineOn_norm_prod _) hQ (.of_forall fun _ ↦ .rfl) hR
      hg').and (Ioo_mem_nhdsGT hr))
  refine ⟨s₀, hs₀, fun s hs' ↦ ?_⟩
  obtain ⟨⟨⟨T, hT, hTS⟩, φ, hφ⟩, hs0, hsr⟩ := hs hs'
  rw [← hTS] at hφ
  have hrad : IsRadialBase 0 T.space := by
    rw [hTS]
    refine ⟨fun h ↦ hs0.ne (by simpa using h.2), fun b hb b' hb' t ht he ↦ ?_⟩
    rw [sub_zero, sub_zero] at he
    have h1 := mem_sphere_zero_iff_norm.1 hb'.2
    rw [he, norm_smul, mem_sphere_zero_iff_norm.1 hb.2, Real.norm_of_nonneg ht.le,
      mul_eq_right₀ hs0.ne'] at h1
    rw [he, h1, one_smul]
  obtain ⟨Θ, hΘ, -⟩ := exists_bijOn_coneOver hT hrad
    (isRadialBase_of_subset_sphere inter_subset_right) hφ
  rw [coneOver_inter_sphere (smul_mem_model hR) (inter_sphere_nonempty hR)] at hΘ
  have hcone : coneOver 0 T.space = {y ∈ Q | ‖y‖ ≤ s} := by
    rw [hTS]
    ext y
    constructor
    · rintro ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩
      have hbs := mem_sphere_zero_iff_norm.1 hb.2
      refine ⟨?_, ?_⟩
      · rcases ht.1.eq_or_lt with rfl | ht0
        · simpa using hΨq ▸ mem_image_of_mem Ψ q.2
        · exact (hconic b (by rwa [mem_ball_zero_iff, hbs]) t ⟨ht0, ht.2⟩).2 hb.1
      · simp only [sub_zero, zero_add, norm_smul, hbs, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left hs0.le ht.2
    · rintro ⟨hyQ, hys⟩
      rcases eq_or_ne y 0 with rfl | hy0
      · obtain ⟨b, hb⟩ := inter_sphere_nonempty hR
        obtain ⟨b, hb, -⟩ := hφ.bijOn.surjOn hb
        exact ⟨(b, 0), ⟨hTS ▸ hb, le_rfl, zero_le_one⟩, by simp⟩
      · have hy := norm_pos_iff.2 hy0
        have hb : ‖(s / ‖y‖) • y‖ = s := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy.ne']
        have hby : (0 : (Fin M.ambientDim → ℝ) × ℝ) + (‖y‖ / s) • ((s / ‖y‖) • y - 0) = y := by
          rw [zero_add, sub_zero, smul_smul, div_mul_div_cancel₀ hs0.ne', div_self hy.ne', one_smul]
        have ht : ‖y‖ / s ∈ Ioc 0 1 := ⟨div_pos hy hs0, (div_le_one hs0).2 hys⟩
        exact ⟨((s / ‖y‖) • y, ‖y‖ / s), ⟨⟨(hconic _ (by rwa [mem_ball_zero_iff, hb]) _ ht).1
          (hby.symm ▸ hyQ), mem_sphere_zero_iff_norm.2 hb⟩, Ioc_subset_Icc_self ht⟩, hby⟩
  rw [hcone] at hΘ
  -- the sublevel
  have hA : IsCompactPolyhedron {v ∈ M.carrier | f v - s ≤ 0} := isCompactPolyhedron_sublevel hP
    ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ ℝ -
      ContinuousAffineMap.const ℝ ℝ s) univ).comp hfP (mapsTo_univ _ _))
  obtain ⟨K, hK, hKA⟩ := hA
  have hΨA : IsPiecewiseAffineBijOn Ψ K.space {y ∈ Q | ‖y‖ ≤ s} := by
    rw [hKA]
    refine ⟨hΨ.mono fun v hv ↦ hv.1, fun v hv ↦ ⟨mem_image_of_mem _ hv.1, ?_⟩,
      hbij.bijOn.injOn.mono fun v hv ↦ hv.1, ?_⟩
    · exact (hnorm ⟨v, hv.1⟩).trans_le (sub_nonpos.1 hv.2)
    · rintro _ ⟨⟨v, hv, rfl⟩, h⟩
      exact ⟨v, ⟨hv, sub_nonpos.2 ((hnorm ⟨v, hv⟩).symm.trans_le h)⟩, rfl⟩
  obtain ⟨g, hg, -⟩ := exists_symm_space hK (hΘ.comp hΨA)
  rw [hKA] at hg
  obtain ⟨a, ha, hRa⟩ : ∃ a : Fin (k + 1) → ℝ, (∀ i, a i < 1) ∧
      R ∩ Metric.closedBall 0 1 = Icc a fun _ ↦ 1 := by
    have h1 (y : Fin (k + 1) → ℝ) : ‖y‖ ≤ 1 ↔ ∀ i, -1 ≤ y i ∧ y i ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).trans (forall_congr' fun i ↦ abs_le)
    rcases hR with rfl | rfl
    · refine ⟨fun _ ↦ -1, fun _ ↦ by norm_num, ?_⟩
      ext y
      simp [h1, Pi.le_def, forall_and]
    · refine ⟨fun _ ↦ 0, fun _ ↦ zero_lt_one, ?_⟩
      ext y
      simp only [mem_inter_iff, mem_closedBall_zero_iff, h1, mem_Icc, Pi.le_def]
      exact ⟨fun h ↦ ⟨h.1, fun i ↦ (h.2 i).2⟩,
        fun h ↦ ⟨h.1, fun i ↦ ⟨(neg_one_lt_zero.le.trans (h.1 i)), h.2 i⟩⟩⟩
  rw [hRa] at hg
  refine ⟨box a (fun _ ↦ 1) ha, fun u ↦ ⟨g u, (hg.bijOn.mapsTo u.2).1⟩, isBall_box _,
    (isPL_iff_isPiecewiseAffineOn (F := g) fun _ ↦ rfl).2 hg.isPiecewiseAffineOn, fun u v huv ↦
      Subtype.ext (hg.bijOn.injOn u.2 v.2 (congrArg Subtype.val huv)), ?_⟩
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact (hf _).symm.trans_le (sub_nonpos.1 (hg.bijOn.mapsTo u.2).2)
  · intro hv
    obtain ⟨u, hu, huv⟩ := hg.bijOn.surjOn ⟨v.2, sub_nonpos.2 ((hf v).trans_le hv)⟩
    exact ⟨⟨u, hu⟩, Subtype.ext huv⟩

end PLTopology
