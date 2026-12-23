import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.CleanFilling
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageCut
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CirclePush

/-!
# The filling of an innermost disc

* `NormalSurfaces.TorusUniqueness.exists_filling_of_disc`: a circle of a crossing that bounds a
  singular disc in the first set gives a pinch of a disc with a disc of the second set, filled by a
  ball that meets the second set in that disc alone.
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff
open Canon (Crossing IsPi1Injective)

namespace NormalSurfaces.TorusUniqueness

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {S B : Set N}

omit [T2Space N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] in
/-- An open part of the first set of a crossing has a point off the second. -/
theorem exists_notMem_of_isOpen (C₀ : Crossing S B univ) {U : Set ↥(S ∩ univ)} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ y ∈ U, (y : N) ∉ B := by
  obtain ⟨y, hy⟩ := hne
  by_contra hcon
  push Not at hcon
  let p : ↥(S ∩ B ∩ univ) := ⟨y, ⟨y.2.1, hcon y hy⟩, trivial⟩
  have hpy : C₀.crossLeft (p, ⟨0, by simp⟩) = y := Subtype.ext (C₀.crossLeft_zero p)
  obtain ⟨ε, hε, hb'⟩ := Metric.isOpen_iff.1 (hU.preimage (C₀.continuous_crossLeft.comp
    (continuous_const (y := p) |>.prodMk continuous_id))) ⟨0, by simp⟩ (by
      show C₀.crossLeft (p, ⟨0, by simp⟩) ∈ U
      rwa [hpy])
  let b : Ioo (-1 : ℝ) 1 := ⟨min (ε / 2) (1 / 2), by
    constructor <;> linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2),
      min_le_right (ε / 2) (1 / 2 : ℝ)]⟩
  have hpos : 0 < (b : ℝ) := lt_min (half_pos hε) (by norm_num)
  have hbB := hcon _ (hb' (show b ∈ Metric.ball _ ε by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact (min_le_left _ _).trans_lt (by linarith)))
  exact hpos.ne' ((C₀.tube_mem_right _ _ _).1 hbB)

omit [T2Space N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] in
/-- The part of a pinch is the closure of its interior. -/
theorem part_subset_closure_interior {C₀ : Crossing S B univ} (Q : C₀.Pinch) :
    Q.part ⊆ closure (interior Q.part) := by
  have hoff : ∀ y ∈ Q.part, y ∉ interior Q.part →
      y ∈ C₀.crossLeft '' (Q.rim ×ˢ ({⟨0, by simp⟩} : Set (Ioo (-1 : ℝ) 1))) :=
    fun y hy hi => Q.frontier_part ⟨subset_closure hy, hi⟩
  intro y hy
  by_cases hi : y ∈ interior Q.part
  · exact subset_closure hi
  obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := hoff y hy hi
  obtain rfl : b = ⟨0, by simp⟩ := hb
  refine mem_closure_iff.2 fun U hU hpU => ?_
  obtain ⟨ε, hε, hb'⟩ := Metric.isOpen_iff.1 (hU.preimage (C₀.continuous_crossLeft.comp
    (continuous_const (y := p) |>.prodMk continuous_id))) ⟨0, by simp⟩ hpU
  let b : Ioo (-1 : ℝ) 1 := ⟨min (ε / 2) (Q.width / 2), by
    constructor <;> linarith [lt_min (half_pos hε) (half_pos Q.width_pos),
      min_le_right (ε / 2) (Q.width / 2), Q.width_le]⟩
  have hpos : 0 < (b : ℝ) := lt_min (half_pos hε) (half_pos Q.width_pos)
  have hlt : |(b : ℝ)| < Q.width := by
    rw [abs_of_pos hpos]
    exact (min_le_right _ _).trans_lt (by linarith [Q.width_pos])
  have hbU : C₀.crossLeft (p, b) ∈ U := hb' (show b ∈ Metric.ball _ ε by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact (min_le_left _ _).trans_lt (by linarith))
  refine ⟨_, hbU, by_contra fun hbi => ?_⟩
  obtain ⟨⟨p', b'⟩, ⟨-, hb'0⟩, e⟩ :=
    hoff _ ((Q.mem_part_iff p hp b hlt).2 hpos.le) hbi
  have := (Prod.ext_iff.1 (C₀.injective_crossLeft e)).2
  exact hpos.ne' (congrArg Subtype.val (this.symm.trans hb'0))

omit [IsManifold (𝓡 3) ∞ N] in
/-- If a ball on two discs holds a strip of the second set along their circle, it holds the
component of the second set at the circle. -/
theorem exists_connectedComponentIn_subset_of_strip {C₀ : Crossing S B univ} (P : C₀.DiscPair)
    (hB : Canon.HasPlaneCharts ↥(B ∩ univ)) {f : closedBall (0 : E3) 1 → N} (hf : IsEmbedding f)
    (hfS' : f '' {p | ‖(p : E3)‖ = 1} = range fun x => P.bicollar (x, 0)) {η : ℝ} (hη : 0 < η)
    (hstrip : ∀ u (a : Ioo (-1 : ℝ) 1), |(a : ℝ)| < η →
      (C₀.crossRight (P.fst.rim u, a) : N) ∈ range f) :
    ∃ x ∈ B, connectedComponentIn B x ⊆ range f := by
  have hmid : ∀ v : ℂ, ‖v‖ ≤ 1 → (P.snd.disc v : N) ∈ range f := fun v hv => by
    have h := (image_subset_range f _).trans' hfS'.ge
    rw [P.range_bicollar_zero] at h
    exact h (.inr ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩)
  let x₀ : N := P.snd.disc 1
  have hx₀ : x₀ ∈ B := (P.snd.disc 1).2.1
  refine ⟨x₀, hx₀, ?_⟩
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let A : Set ↥(B ∩ univ) := Subtype.val ⁻¹' range f
  have hA : IsClopen A := by
    refine ⟨(isCompact_range hf.continuous).isClosed.preimage continuous_subtype_val,
      isOpen_iff_forall_mem_open.2 fun y hy => ?_⟩
    by_cases hy1 : (y : N) ∈ f '' {p | ‖(p : E3)‖ = 1}
    swap
    · exact ⟨Subtype.val ⁻¹' (range f \ f '' {p | ‖(p : E3)‖ = 1}), fun z hz => hz.1,
        (Canon.isOpen_range_sdiff_of_ball hf).preimage continuous_subtype_val, hy, hy1⟩
    obtain ⟨v, hv, hvy⟩ : ∃ v : ℂ, ‖v‖ ≤ 1 ∧ P.snd.disc v = y := by
      rw [hfS', P.range_bicollar_zero] at hy1
      rcases hy1 with ⟨v, hv, e⟩ | ⟨v, hv, e⟩ <;> rw [mem_closedBall_zero_iff] at hv
      · simp only at e
        have h1 : ‖v‖ = 1 := hv.eq_or_lt.resolve_right fun hlt =>
          P.disc_notMem v (mem_ball_zero_iff.2 hlt) (e ▸ y.2.1)
        exact ⟨v, hv, Subtype.ext ((P.disc_eq_of_norm_eq_one h1).symm.trans e)⟩
      · exact ⟨v, hv, Subtype.ext e⟩
    rcases hv.lt_or_eq with hlt | heq
    · refine ⟨P.snd.disc '' ball 0 1, ?_, P.snd.isDiscMap.isOpen_image_ball hB,
        v, mem_ball_zero_iff.2 hlt, hvy⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hmid w (mem_ball_zero_iff.1 hw).le
    · refine ⟨C₀.swap.crossLeft '' (range P.snd.rim ×ˢ {a : Ioo (-1 : ℝ) 1 | |(a : ℝ)| < η}), ?_,
        C₀.swap.isOpenEmbedding_crossLeft.isOpenMap _ ((C₀.swap.isClopen_range_circle hB
          P.snd.continuous_rim P.snd.injective_rim).isOpen.prod
            (isOpen_lt (by fun_prop) continuous_const)), ?_⟩
      · rintro _ ⟨⟨q, a⟩, ⟨⟨u, rfl⟩, ha⟩, rfl⟩
        show (C₀.swap.crossLeft (P.snd.rim u, a) : N) ∈ range f
        rw [← P.crossRight_rim u a]
        exact hstrip u a ha
      · refine ⟨(P.snd.rim (Canon.circleDir v), ⟨0, by simp⟩),
          ⟨mem_range_self _, by simpa using hη⟩, ?_⟩
        rw [← hvy, P.snd.disc_eq ⟨by rw [heq]; norm_num, heq.le⟩, heq, sub_self,
          Canon.halfClamp_zero]
  intro z hz
  have hz' : z ∈ connectedComponentIn (B ∩ univ) x₀ := by rwa [inter_univ]
  rw [connectedComponentIn_eq_image (show x₀ ∈ B ∩ univ from ⟨hx₀, trivial⟩)] at hz'
  obtain ⟨w, hw, rfl⟩ := hz'
  exact hA.connectedComponent_subset
    (show (⟨x₀, hx₀, trivial⟩ : ↥(B ∩ univ)) ∈ A from hmid 1 (by simp)) hw

/-- Two discs on one circle bound a ball. -/
private theorem exists_ball_of_discPair (o : Canon.ManifoldOrientation (𝓡 3) N)
    (hb : Canon.Chartwise.SpheresBoundBalls (univ : Set N)) {C₀ : Crossing S B univ}
    (P : C₀.DiscPair) :
    ∃ f : closedBall (0 : E3) 1 → N, IsEmbedding f ∧
      f '' {p | ‖(p : E3)‖ = 1} = range fun x => P.bicollar (x, 0) := by
  have hX : Canon.HasSpaceChartsOn (univ : Set N) :=
    fun x _ => ⟨chartAt E3 x, mem_chart_source E3 x⟩
  obtain ⟨δ, hδ, -, hi, -, ho⟩ := P.exists_bicollar hX isOpen_univ
    fun v _ => ⟨mem_univ _, mem_univ _⟩
  let e : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 → N := fun q => P.bicollar (q.1, δ * q.2)
  have hs : IsOpenEmbedding fun q : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 => (q.1, δ * (q.2 : ℝ)) :=
    IsOpenEmbedding.id.prodMap ((Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding.comp
      (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal)
  have hsm : ∀ q : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1,
      (q.1, δ * (q.2 : ℝ)) ∈ (univ : Set Canon.TwoSphere) ×ˢ Ioo (-δ) δ := fun q =>
    ⟨mem_univ _, by constructor <;> nlinarith [q.2.2.1, q.2.2.2]⟩
  have he : IsOpenEmbedding e := by
    refine .of_continuous_injective_isOpenMap (P.continuous_bicollar.comp hs.continuous)
      (fun q q' h => hs.injective (hi (hsm q) (hsm q') h)) fun V hV => ?_
    rw [show e '' V = P.bicollar '' ((fun q => (q.1, δ * (q.2 : ℝ))) '' V) from
      (image_image _ _ _).symm]
    refine Canon.isOpen_image_of_spaceCharts
      (fun q _ => Canon.hasSpaceChartsOn_prod_real Canon.hasPlaneCharts_sphere q (mem_univ q)) hX
      (hs.isOpenMap _ hV) P.continuous_bicollar.continuousOn
      (hi.mono (by rintro _ ⟨q, -, rfl⟩; exact hsm q)) (mapsTo_univ _ _)
  obtain ⟨f, hf, -, hfS⟩ := hb.exists_ball_of_bicollar o he (subset_univ _)
  have hfS' : f '' {p | ‖(p : E3)‖ = 1} = range fun x => P.bicollar (x, 0) :=
    hfS.trans (congrArg range (funext fun u => by simp [e]))
  exact ⟨f, hf, hfS'⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- The part of the pinch that fills the ball of two discs is the first disc, and meets the second
set at its rim alone. -/
private theorem part_eq_disc {C₀ : Crossing S B univ} (P : C₀.DiscPair)
    (hS : Canon.HasPlaneCharts ↥(S ∩ univ)) (hX : Canon.HasSpaceChartsOn (univ : Set N))
    (Q : C₀.Pinch) {h : ↥(S ∩ univ) × ℝ → N} (hQ : Q.IsFilling h)
    {f : closedBall (0 : E3) 1 → N} (hf : IsEmbedding f) (hW : h '' Q.region = range f)
    (hfS' : f '' {p | ‖(p : E3)‖ = 1} = range fun x => P.bicollar (x, 0)) :
    Q.part = P.fst.disc '' closedBall 0 1 ∧ ∀ y ∈ Q.part, (y : N) ∈ B →
      y ∈ C₀.crossLeft '' (Q.rim ×ˢ ({⟨0, by simp⟩} : Set (Ioo (-1 : ℝ) 1))) := by
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  set D := P.fst.disc '' closedBall 0 1
  have hDc : IsClosed D := P.fst.isDiscMap.isCompact_image.isClosed
  have hDo : IsOpen (P.fst.disc '' ball 0 1) := P.fst.isDiscMap.isOpen_image_ball hS
  -- the part is the clean disc
  have hoff : ∀ y ∈ Q.part, y ∉ interior Q.part →
      y ∈ C₀.crossLeft '' (Q.rim ×ˢ ({⟨0, by simp⟩} : Set (Ioo (-1 : ℝ) 1))) :=
    fun y hy hi => Q.frontier_part ⟨subset_closure hy, hi⟩
  have hdense := part_subset_closure_interior Q
  have hsph : ∀ y ∈ interior Q.part, y ∈ D := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, hyD⟩ := hcon
    obtain ⟨z, ⟨hz, hzD⟩, hzB⟩ :=
      exists_notMem_of_isOpen C₀ (isOpen_interior.inter hDc.isOpen_compl) ⟨y, hy, hyD⟩
    have hq : (z, (0 : ℝ)) ∈ Q.region :=
      ⟨le_rfl, (Q.depth_nonneg_iff z).2 (interior_subset hz)⟩
    have hzW : (z : N) ∈ range f := by
      rw [← hW, ← hQ.apply_zero z (interior_subset hz)]
      exact mem_image_of_mem h hq
    have hzi : (z : N) ∉ interior (range f) := by
      have := hQ.notMem_interior hS hX hq (.inl rfl)
      rwa [hQ.apply_zero z (interior_subset hz), hW] at this
    have hz1 : (z : N) ∈ f '' {p | ‖(p : E3)‖ = 1} := by_contra fun hz1 =>
      hzi (interior_maximal sdiff_subset (Canon.isOpen_range_sdiff_of_ball hf) ⟨hzW, hz1⟩)
    rw [hfS', P.range_bicollar_zero] at hz1
    rcases hz1 with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
    · exact hzD ⟨v, hv, Subtype.ext e⟩
    · exact hzB (e ▸ (P.snd.disc v).2.1)
  have hQD : Q.part ⊆ D := hdense.trans (closure_minimal hsph hDc)
  have hDQ : D ⊆ Q.part := by
    obtain ⟨_, q, hq, -⟩ : (h '' Q.region).Nonempty := hW ▸ range_nonempty f
    obtain ⟨y, hy⟩ : (interior Q.part).Nonempty := closure_nonempty_iff.1
      ⟨_, hdense (Q.mem_part_of_mem_region hq)⟩
    obtain ⟨z, hz, hzB⟩ := exists_notMem_of_isOpen C₀ isOpen_interior ⟨y, hy⟩
    obtain ⟨v, hv, rfl⟩ := hsph z hz
    have hv' : v ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hv).lt_of_ne fun h1 => hzB <| by
        rw [P.fst.mem_rim_of_norm_eq_one h1]
        exact (P.fst.rim _).2.1.2)
    have hsub : P.fst.disc '' ball 0 1 ⊆ interior Q.part := by
      refine (((convex_ball (0 : ℂ) 1).isPreconnected).image _
        (P.fst.isDiscMap.continuousOn.mono ball_subset_closedBall)).subset_left_of_subset_union
        isOpen_interior Q.isCompact_part.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left interior_subset) ?_ ⟨_, ⟨v, hv', rfl⟩, hz⟩
      rintro _ ⟨w, hw, rfl⟩
      by_contra hcon
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hcon
      obtain ⟨⟨p, b⟩, ⟨-, hb⟩, e⟩ := hoff _ hcon.2 hcon.1
      obtain rfl : b = ⟨0, by simp⟩ := hb
      exact P.disc_notMem w hw
        ((congrArg Subtype.val e).symm.trans (C₀.crossLeft_zero p) ▸ p.2.1.2)
    rintro _ ⟨w, hw, rfl⟩
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hw
    exact closure_minimal (hsub.trans interior_subset) Q.isCompact_part.isClosed
      ((P.fst.isDiscMap.continuousOn.mono (closure_ball (0 : ℂ) one_ne_zero).le).image_closure
        (mem_image_of_mem _ hw))
  have hrim : ∀ y ∈ Q.part, (y : N) ∈ B →
      y ∈ C₀.crossLeft '' (Q.rim ×ˢ ({⟨0, by simp⟩} : Set (Ioo (-1 : ℝ) 1))) := by
    intro y hy hyB
    refine hoff y hy fun hi => ?_
    obtain ⟨v, hv, rfl⟩ := hQD hy
    have hv1 : ‖v‖ = 1 := (mem_closedBall_zero_iff.1 hv).eq_or_lt.resolve_right fun hlt =>
      P.disc_notMem v (mem_ball_zero_iff.2 hlt) hyB
    obtain ⟨ε, hε, hb'⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage
      (C₀.continuous_crossLeft.comp (continuous_const (y := P.fst.rim (Canon.circleDir v))
        |>.prodMk continuous_id))) ⟨0, by simp⟩ (by
        show C₀.crossLeft (_, _) ∈ interior Q.part
        rwa [P.fst.disc_eq ⟨by rw [hv1]; norm_num, hv1.le⟩, hv1, sub_self,
          Canon.halfClamp_zero] at hi)
    let b : Ioo (-1 : ℝ) 1 := ⟨-min (ε / 2) (1 / 2), by
      constructor <;> linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2),
        min_le_right (ε / 2) (1 / 2 : ℝ)]⟩
    have hpos : 0 < min (ε / 2) (1 / 2 : ℝ) := lt_min (half_pos hε) (by norm_num)
    have := (P.fst.crossLeft_mem_iff (Canon.circleDir v) b).1 (hQD (interior_subset (hb'
      (show b ∈ Metric.ball _ ε by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hpos]
        exact (min_le_left _ _).trans_lt (by linarith)))))
    simp only [b] at this
    linarith
  exact ⟨hQD.antisymm hDQ, hrim⟩

/-- In a manifold in which spheres bound balls, a crossing with a circle that bounds a singular
disc in the first set has a filled pinch whose region meets the second set in pairs of the part
only, if that set is π₁-injective without simply connected components. -/
theorem exists_filling_of_disc (o : Canon.ManifoldOrientation (𝓡 3) N)
    (hb : Canon.Chartwise.SpheresBoundBalls (univ : Set N))
    (C : Crossing S B univ) (hS : Canon.HasPlaneCharts ↥(S ∩ univ))
    (hB : Canon.HasPlaneCharts ↥(B ∩ univ)) (hinj : IsPi1Injective B)
    (hns : ∀ x ∈ B, ¬ IsSimplyConnected (connectedComponentIn B x))
    (hcirc : ∀ p ∈ S ∩ B ∩ univ,
      ∃ γ : C(Circle, N), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S ∩ B ∩ univ)
    {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1)) (hFS : MapsTo F (closedBall 0 1) S)
    (hFi : InjOn F (sphere 0 1)) (hFB : F '' sphere 0 1 ⊆ B) :
    ∃ (C' : Crossing S B univ) (P : C'.Pinch) (f : ↥(S ∩ univ) × ℝ → N), P.IsFilling f ∧
      P.rim.Nonempty ∧ IsPreconnected ((fun y => (P.pair y : N)) '' P.part) ∧
      f '' P.region ∩ B ⊆ (fun y => (P.pair y : N)) '' P.part := by
  classical
  have hX : Canon.HasSpaceChartsOn (univ : Set N) :=
    fun x _ => ⟨chartAt E3 x, mem_chart_source E3 x⟩
  have hcov : ∀ p ∈ S ∩ B ∩ univ, ∃ c ∈ Canon.circlesIn (S ∩ B ∩ univ), p ∈ c := fun p hp =>
    let ⟨γ, hγ, hpγ, hγM⟩ := hcirc p hp
    ⟨_, ⟨γ, hγ, rfl, hγM⟩, hpγ⟩
  -- an innermost disc of the first set
  have h1m : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  let F' : ℂ → ↥(S ∩ univ) := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨F z, hFS hz, trivial⟩ else ⟨F 1, hFS h1m, trivial⟩
  have hF' : ∀ z ∈ closedBall (0 : ℂ) 1, (F' z : N) = F z := fun z hz =>
    congrArg Subtype.val (dif_pos hz)
  obtain ⟨G, hG, hGs⟩ := Canon.exists_isDiscMap_of_injOn_sphere hS
    (IsInducing.subtypeVal.continuousOn_iff.2 (hF.congr hF')) fun a ha b hb e => hFi ha hb (by
      rw [← hF' a (sphere_subset_closedBall ha), ← hF' b (sphere_subset_closedBall hb), e])
  obtain ⟨g, hg, -, hgB, hclean⟩ := C.exists_disc_notMem hS hcov hG fun z hz => by
    obtain ⟨w, hw, e⟩ := hGs.subset ⟨z, hz, rfl⟩
    rw [← e, hF' w (sphere_subset_closedBall hw)]
    exact hFB ⟨w, hw, rfl⟩
  -- a disc of the second set
  have hr : Canon.Chartwise.DiscsRetreat univ (B ∩ univ) := by
    refine Canon.Chartwise.discsRetreat_of_isPi1Injective
      (G := (Homeomorph.Set.univ N).symm '' B) ?_ (hinj.image _)
    rw [← image_comp, inter_univ]
    exact (image_id _).symm
  obtain ⟨f', hf', hf'm, hf'e⟩ := hr (fun z => (g z : N))
    (continuous_subtype_val.comp_continuousOn hg.continuousOn) (mapsTo_univ _ _)
    fun z hz => ⟨hgB z hz, trivial⟩
  let Φ : ℂ → ↥(B ∩ univ) := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨f' z, hf'm hz⟩ else ⟨f' 1, hf'm h1m⟩
  have hΦs : ∀ z ∈ sphere (0 : ℂ) 1, (Φ z : N) = g z := fun z hz => by
    simp only [Φ, dif_pos (sphere_subset_closedBall hz)]
    exact hf'e hz
  have hΦc : ContinuousOn Φ (closedBall 0 1) := IsInducing.subtypeVal.continuousOn_iff.2
    (hf'.congr fun z hz => congrArg Subtype.val (dif_pos hz))
  obtain ⟨d, hd, hds⟩ := Canon.exists_isDiscMap_of_injOn_sphere hB hΦc fun a ha b hb e =>
    hg.injOn (sphere_subset_closedBall ha) (sphere_subset_closedBall hb)
      (Subtype.ext (by rw [← hΦs a ha, ← hΦs b hb, e]))
  obtain ⟨C₀, -, P, -, -⟩ := C.exists_discPair hS hg hgB hclean hB IsOpenEmbedding.id hd (by
    simp only [id_eq]
    rw [← image_image (fun y : ↥(B ∩ univ) => (y : N)) d, hds, image_image]
    exact image_congr fun z hz => hΦs z hz)
  -- the ball of the two discs
  obtain ⟨f, hf, hfS'⟩ := exists_ball_of_discPair o hb P
  have hno : ∀ x ∈ B, ¬ connectedComponentIn B x ⊆ range f := fun x hx hsub => by
    refine hns x hx ?_
    rw [inter_univ] at hr hB
    exact hr.isSimplyConnected_component hB hx hf (subset_univ _) hsub
  rcases P.exists_filling_or_strip hS hf (subset_univ _) hfS' with
    ⟨Q, h, hQ, hW⟩ | ⟨η, hη, hstrip⟩
  · have : CompactSpace (closedBall (0 : E3) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    obtain ⟨hQD, hrim⟩ := part_eq_disc P hS hX Q hQ hf hW hfS'
    refine ⟨C₀, Q, h, hQ, ?_, ?_, image_inter_subset_of_clean hQ hS hB isOpen_univ hX
      (subset_univ _) hrim (hW ▸ hno)⟩
    · obtain ⟨⟨p, b⟩, ⟨hp, -⟩, -⟩ := hrim (P.fst.disc 1) (hQD.ge ⟨1, h1m, rfl⟩) (by
        rw [P.fst.mem_rim_of_norm_eq_one (by simp)]
        exact (P.fst.rim _).2.1.2)
      exact ⟨p, hp⟩
    · refine IsPreconnected.image ?_ _ (continuous_subtype_val.comp_continuousOn
        (Q.continuousOn_pair.mono subset_union_left))
      rw [hQD]
      exact (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ P.fst.isDiscMap.continuousOn
  -- the component of the second set at the rim would lie in the ball
  obtain ⟨x, hx, hsub⟩ := exists_connectedComponentIn_subset_of_strip P hB hf hfS' hη hstrip
  exact (hno x hx hsub).elim

end NormalSurfaces.TorusUniqueness
