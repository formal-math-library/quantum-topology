/-
A handleslide of the circles of one side carried out by height and field.
-/
import Canon.Lemmas.FloerAnalysis.ISO.AmbientTransfer
import Canon.Lemmas.Sutured.DiagramOfField.LevelSurface
import Canon.Lemmas.Sutured.Slides.LowerKilled
import Canon.Lemmas.Sutured.Slides.Realise.CapChart
import Canon.Lemmas.Sutured.Slides.Realise.LevelBand
import Canon.Lemmas.Sutured.Slides.Realise.LowerLevel
import Canon.Lemmas.Sutured.Slides.Realise.PlanarReparam
import Canon.Lemmas.Sutured.Slides.Realise.SlideChart
import Canon.FloerAnalysis.Moves

/-!
# Handleslides on one side of a height flow

To slide the circle of the saddle `a j` over the one of `a i`, lower `a j` below a level above
which the other saddles stay.  In that level the hole `c i` of the pair of pants of the slide is
capped off by the orbits that pass close by `a i`, so the circle of `a j` is isotopic there to
the slid one, and the field pushed along the isotopy below the level has that circle as the set
of the points descending to `a j`.

## Main results

* `Sutured.Slides.IsSideFlow.exists_slide`: the height and the field.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric OpenPartialHomeomorph

noncomputable section

namespace Sutured.Slides.IsSideFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {ι : S → M} {c : Fin d → Circle → S} {a : Fin d → M}
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}

omit [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace M] [T2Space M] in
/-- A height with the same middle level keeps a side flow. -/
theorem congr_height (H : IsSideFlow ι c a v g Θ) {g' : M → ℝ} (h' : IsHeightFlow v g' Θ)
    (hlev : ∀ q, g' q = 0 ↔ g q = 0)
    (hle : ∀ q, -1 < g' q → g' q ≤ 0 → -1 < g q ∧ g q ≤ 0) (hneg : ∀ l, g' (a l) < 0)
    (hsad : ∀ l, ∃ k Φ, IsSaddleChart v (a l) k Φ) : IsSideFlow ι c a v g' Θ where
  flow := h'
  isEmbedding := H.isEmbedding
  range_eq := H.range_eq.trans (ext fun q => and_congr_right fun _ => (hlev q).symm)
  mem_range q h0 h1 h2 := H.mem_range q h0 (hle q h1 h2).1 (hle q h1 h2).2
  mem_interior := H.mem_interior
  height_neg := hneg
  frequently_lt l := by
    obtain ⟨k, Φ, hΦ⟩ := hsad l
    exact hΦ.frequently_lt h'.contMDiff_height fun q _ hq => h'.mfderiv_pos q hq
  isEmbedding_circle := H.isEmbedding_circle
  disjoint := H.disjoint
  image_range l := (H.image_range l).trans
    (ext fun q => and_congr_right fun _ => and_congr_left fun _ => (hlev q).symm)

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  [SigmaCompactSpace S'] {ι' : S' → M}

omit [SigmaCompactSpace S'] in
/-- The pair of pants with its hole at the origin, read in the lower level and capped off there by
the orbits that pass close by the saddle of the hole, is an immersed disc with one hole, whose
orbits cross the middle level in the pair of pants only. -/
theorem exists_cappedMap (H : IsSideFlow ι c a v g Θ) (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι)
    (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι x))
    (hsad : ∀ l, ∃ k Φ, IsSaddleChart v (a l) k Φ) {i j : Fin d} {b : ℝ}
    (hb : b ∈ Ioo (-1 : ℝ) 0) (hi : b < g (a i))
    (hnz : ∀ l, g (a l) ∈ Ico b (g (a i)) → False)
    (hι' : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι') (hιe' : Topology.IsEmbedding ι')
    (hd' : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι' x))
    (hιr' : range ι' = {q | q ∈ (𝓡∂ 3).interior M ∧ g q = b}) {h' : S → S'}
    (hh' : ∀ z, (∀ l, l ≠ j → z ∉ range (c l)) →
      ι' (h' z) = levelPoint g Θ b (ι z) ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h' z ∧
        Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h' z) ∧
        ∀ z', (∀ l, l ≠ j → z' ∉ range (c l)) → h' z' = h' z → z' = z)
    {U' : Set ℂ} {P' : ℂ → S} {o w : ℂ} {R r : ℝ} (hU' : IsOpen U') (hPi : InjOn P' U')
    (hP' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P' U')
    (hPd' : ∀ z ∈ U', Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P' z))
    (hball : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖z - o‖ < R ∧ r < ‖z - w‖)
    (hreg : {z : ℂ | ‖z - o‖ ≤ R ∧ 1 / 4 ≤ ‖z‖ ∧ r ≤ ‖z - w‖} ⊆ U')
    (hgood : ∀ x ∈ {z : ℂ | ‖z - o‖ ≤ R ∧ 1 / 4 ≤ ‖z‖ ∧ r ≤ ‖z - w‖}, 1 / 4 < ‖x‖ →
      ∀ l, l ≠ j → P' x ∉ range (c l))
    (hA : P' '' sphere 0 (1 / 4) = range (c i)) :
    ∃ (Q : ℂ → S') (V : Set ℂ), IsOpen V ∧ InjOn Q V ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q V ∧
      (∀ x ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q x)) ∧
      {x : ℂ | ‖x - o‖ ≤ R ∧ r ≤ ‖x - w‖} ⊆ V ∧ (∀ x, 1 / 2 ≤ ‖x‖ → Q x = h' (P' x)) ∧
      ∀ x ∈ {x : ℂ | ‖x - o‖ ≤ R ∧ r ≤ ‖x - w‖}, ∀ t, g (Θ t (ι' (Q x))) = 0 →
        Θ t (ι' (Q x)) ∈ ι '' (P' '' {z : ℂ | ‖z - o‖ ≤ R ∧ 1 / 4 ≤ ‖z‖ ∧ r ≤ ‖z - w‖}) := by
  classical
  have h := H.flow
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S' := HeegaardFloer.SmoothEmbedding.isManifold_real S'
  have := H.isEmbedding.t2Space
  set Reg := {z : ℂ | ‖z - o‖ ≤ R ∧ 1 / 4 ≤ ‖z‖ ∧ r ≤ ‖z - w‖}
  -- the band and the cap of the saddle
  obtain ⟨k, Φ, hΦ⟩ := hsad i
  obtain ⟨ρ, η, hB, hbox⟩ := hΦ.exists_isSaddleBand h (H.height_neg i)
    ((isCompact_range (H.isEmbedding_circle i).continuous).image H.isEmbedding.continuous)
    ((range_nonempty (c i)).image ι) (H.image_range i)
    (U := g ⁻¹' Ioi b) (h.contMDiff_height.continuous.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds hi))
  obtain ⟨e, he, hei, heval, hecore⟩ := hΦ.exists_levelBand h hB hι H.isEmbedding hd H.range_eq
  have hcore : ∀ z : Circle, ∃ z', P' (0 + ((1 / 4 : ℝ) : ℂ) * z) = e (z', 0) := fun z => by
    rw [← Complex.real_smul]
    have hz : P' (0 + (1 / 4 : ℝ) • (z : ℂ)) ∈ range (c i) :=
      hA.subset (mem_image_of_mem P' (mem_sphere_zero_iff_norm.2 (by
        rw [zero_add, norm_smul, Circle.norm_coe]; norm_num)))
    rw [← H.isEmbedding.injective.mem_set_image, H.image_range i, ← hecore,
      H.isEmbedding.injective.mem_set_image] at hz
    exact hz.imp fun _ hz' => hz'.symm
  obtain ⟨F, G, κ, s, hκ, hs, hF, hG, hFm, -, hGF, -, hFid, ε₀, hε₀, hFe⟩ :=
    exists_planarReparam (w := 0) (r₀ := 1 / 4) (R := 1 / 2) (by norm_num) hU' (by norm_num)
      (fun z h1 h2 => by
        rw [sub_zero] at h1 h2
        exact hreg ⟨(hball z h2).1.le, h1, (hball z h2).2.le⟩) hPi hP' hPd' he hei hcore
  replace hGF : ∀ z, z ≠ 0 → G (F z) = z := fun z hz => hGF hz
  simp only [← Complex.real_smul] at hFe
  obtain ⟨J, hJ⟩ : ∃ J : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ z : Circle, (κ z : ℂ) = J z := by
    rcases hκ with rfl | rfl
    · exact ⟨LinearIsometryEquiv.refl ℝ ℂ, fun z => rfl⟩
    · exact ⟨Complex.conjLIE, fun z => by rw [Circle.coe_inv_eq_conj]; rfl⟩
  have hFreg : ∀ x, ‖x - o‖ ≤ R → r ≤ ‖x - w‖ → x ≠ 0 → F x ∈ Reg ∧ 1 / 4 < ‖F x‖ := by
    intro x h1 h2 h0
    have hlt : 1 / 4 < ‖F x‖ := by simpa using hFm h0
    rcases lt_or_ge ‖x‖ (1 / 2) with hx | hx
    · have hFx : ‖F x‖ < 1 / 2 := lt_of_not_ge fun hge => by
        have h3 := hGF (F x) (norm_pos_iff.1 (by linarith))
        rw [hFid (F x) (by simpa using hge), hGF x h0] at h3
        rw [← h3] at hge
        linarith
      exact ⟨⟨(hball _ hFx.le).1.le, hlt.le, (hball _ hFx.le).2.le⟩, hlt⟩
    · rw [hFid x (by simpa using hx)]
      exact ⟨⟨h1, by linarith, h2⟩, by linarith⟩
  have hσ : |s * ρ| = ρ := by
    rcases hs with rfl | rfl <;> simp [abs_of_pos hB.radius_pos]
  set β := univBall (0 : ℂ) η
  have hβη : ∀ x, ‖β x‖ < η := fun x => by
    simpa [β, univBall_target _ hB.pos] using
      β.map_source (show x ∈ β.source by rw [univBall_source]; trivial)
  set cap : ℂ → M := fun x => levelPoint g Θ b (Φ.symm (saddlePoint k (s * ρ) x))
  have hcapX : ∀ x, ‖x‖ < η → v (Φ.symm (saddlePoint k (s * ρ) x)) ≠ 0 ∧
      ∃ t, g (Θ t (Φ.symm (saddlePoint k (s * ρ) x))) = b := fun x hx =>
    hΦ.exists_time_cap h hB (fun q hq h0 => by
      obtain ⟨l, rfl⟩ := H.mem_range q h0 (hb.1.trans_le hq.1) (hq.2.le.trans (H.height_neg i).le)
      exact hnz l hq) hσ hx.le
      (hbox _ _ (by rw [hσ]; linarith [hB.radius_pos]) (by linarith [hB.le, hB.radius_pos])).le
  have hcapmem : ∀ x, cap (β (J x)) ∈ range ι' := fun x => by
    rw [hιr']
    exact ⟨h.levelPoint_mem_interior (hΦ.subset_interior (Φ.map_target (hB.mem_target _ _
      (by rw [hσ]; linarith [hB.radius_pos]) (by linarith [hβη (J x), hB.le, hB.radius_pos])))),
      IsHeightFlow.height_levelPoint (hcapX _ (hβη _)).2⟩
  choose K hK using hcapmem
  set Q : ℂ → S' := fun x => if x = 0 then K 0 else h' (P' (F x)) with hQdef
  have hQne : ∀ x, x ≠ 0 → Q x = h' (P' (F x)) := fun x hx => if_neg hx
  -- near the centre the map is the cap
  obtain ⟨ε, hε, hεhalf, hQK⟩ : ∃ ε > 0, ε ≤ 1 / 2 ∧ ∀ x, ‖x‖ < ε → Q x = K x := by
    refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), min_le_right _ _, fun x hx => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · exact if_pos rfl
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    set z : Circle := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx0)⟩
    have hxz : (0 : ℂ) + ‖x‖ • (z : ℂ) = x := by
      show (0 : ℂ) + ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [zero_add, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    obtain ⟨-, hFz⟩ := hFe z ‖x‖ hpos (hx.trans_le (min_le_left _ _))
    rw [hxz] at hFz
    have hxh : ‖x‖ ≤ 1 / 2 := (hx.trans_le (min_le_right _ _)).le
    obtain ⟨hFR, hF4⟩ := hFreg x (hball x hxh).1.le (hball x hxh).2.le hx0
    have hz' := hgood _ hFR hF4
    rw [hQne x hx0]
    refine hιe'.injective ?_
    rw [(hh' _ hz').1, hK x, hFz, heval]
    set t := (√(1 + ‖x‖ ^ 2))⁻¹
    have ht : 0 < t := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
    have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith))
    have hxh1 : ‖x‖ ≤ 1 := by linarith
    have hβ1 : β (J x) = (η * t * ‖x‖) • (κ z : ℂ) := by
      have h1 : J x = ‖x‖ • (κ z : ℂ) := by
        conv_lhs => rw [← hxz, zero_add]
        rw [hJ, map_smul]
      have h2 : β (J x) = η • (√(1 + ‖J x‖ ^ 2))⁻¹ • J x := by
        simp [β, univBall, hB.pos, univUnitBall, unitBallBall]
      rw [h2, J.norm_map, h1, smul_smul, smul_smul]
    have hform : ∀ y : ℝ, univBall (0 : ℝ) η y = η • (√(1 + ‖y‖ ^ 2))⁻¹ • y := fun y => by
      simp [univBall, hB.pos, univUnitBall, unitBallBall]
    have hβ2 : univBall (0 : ℝ) η (s * ‖x‖) = s * ρ * (η * t * ‖x‖) / ρ := by
      have h3 : ‖s * ‖x‖‖ = ‖x‖ := by rcases hs with rfl | rfl <;> simp
      rw [hform, h3, eq_div_iff hB.radius_pos.ne', smul_eq_mul, smul_eq_mul]
      ring
    have hle : η * t * ‖x‖ ≤ ρ := by
      nlinarith [mul_le_mul ht1 hxh1 (norm_nonneg x) zero_le_one, hB.pos, hB.le]
    have habs : |s * ρ * (η * t * ‖x‖) / ρ| ≤ η := by
      rw [abs_div, abs_mul, hσ, abs_of_pos hB.radius_pos, mul_comm, mul_div_assoc,
        div_self hB.radius_pos.ne', mul_one, abs_of_pos (mul_pos (mul_pos hB.pos ht) hpos)]
      nlinarith [mul_le_mul ht1 hxh1 (norm_nonneg x) zero_le_one, hB.pos]
    have hlp := hΦ.levelPoint_saddlePoint h hB (κ z) (mul_pos (mul_pos hB.pos ht) hpos) hle
      hσ.le habs
    show levelPoint g Θ b (bandHit Φ g Θ k ρ (κ z, univBall (0 : ℝ) η (s * ‖x‖))) = cap (β (J x))
    rw [hβ2, ← hlp.2, hβ1]
    obtain ⟨hv, hex⟩ := hcapX _ (hβη (J x))
    rw [hβ1] at hv hex
    exact h.levelPoint_levelPoint hv hex 0
  -- the map on a neighbourhood of the capped pair of pants
  set V := {x : ℂ | x = 0 ∨ (F x ∈ U' ∧ ∀ l, l ≠ j → P' (F x) ∉ range (c l))}
  have hV : {x : ℂ | ‖x - o‖ ≤ R ∧ r ≤ ‖x - w‖} ⊆ V := fun x hx => by
    refine or_iff_not_imp_left.2 fun h0 => ?_
    obtain ⟨h1, h2⟩ := hFreg x hx.1 hx.2 h0
    exact ⟨hreg h1, hgood _ h1 h2⟩
  have hVo : IsOpen V := isOpen_iff_mem_nhds.2 fun x hx => by
    by_cases h0 : x = 0
    · subst h0
      refine mem_of_superset (ball_mem_nhds 0 hε) fun y hy => hV ?_
      have hy' : ‖y‖ ≤ 1 / 2 := by
        rw [mem_ball_zero_iff] at hy; linarith
      exact ⟨(hball y hy').1.le, (hball y hy').2.le⟩
    obtain ⟨hxU, hxG⟩ := hx.resolve_left h0
    have hFc : ContinuousAt F x :=
      (hF.contMDiffAt (isOpen_compl_singleton.mem_nhds h0)).continuousAt
    have hPc : ContinuousAt P' (F x) := (hP'.contMDiffAt (hU'.mem_nhds hxU)).continuousAt
    filter_upwards [hFc.preimage_mem_nhds (hU'.mem_nhds hxU), eventually_all.2 fun l =>
      eventually_imp_distrib_left.2 fun hl => (hPc.comp hFc).preimage_mem_nhds
        ((isCompact_range (H.isEmbedding_circle l).continuous).isClosed.isOpen_compl.mem_nhds
          (hxG l hl))] with y hy hy'
    exact Or.inr ⟨hy, hy'⟩
  have hX0 := hcapX (β (J 0)) (hβη _)
  have hno : ∀ t, g (Θ t (ι' (K 0))) ≠ 0 := fun t h0 => by
    set X := Φ.symm (saddlePoint k (s * ρ) (β (J 0)))
    have hX : X = Φ.symm (saddlePoint k (s * ρ) 0) := by
      simp [X, β, univBall_apply_zero]
    rw [hK 0, show cap (β (J 0)) = Θ (levelTime g Θ b X) X from rfl, ← h.map_add] at h0
    have h3 := (hΦ.tendsto_atTop_axis h hB.mem_target (σ := s * ρ)
      (by rw [hσ]; linarith [hB.radius_pos])).2 (t + levelTime g Θ b X)
    rw [← hX, h0] at h3
    linarith [H.height_neg i]
  have hQinj : InjOn Q V := by
    have hne : ∀ x, x ≠ 0 → x ∈ V → Q x ≠ K 0 := fun x hx0 hx he0 => by
      obtain ⟨hxU, hxG⟩ := hx.resolve_left hx0
      refine hno (-levelTime g Θ b (ι (P' (F x)))) ?_
      rw [← he0, hQne x hx0, (hh' _ hxG).1, levelPoint, h.flow_neg_flow]
      exact (H.range_eq.subset (mem_range_self _)).2
    intro x hx y hy hxy
    rcases eq_or_ne x 0 with rfl | hx0 <;> rcases eq_or_ne y 0 with rfl | hy0
    · rfl
    · exact absurd (hxy.symm.trans (if_pos rfl)) (hne y hy0 hy)
    · exact absurd (hxy.trans (if_pos rfl)) (hne x hx0 hx)
    · obtain ⟨hxU, hxG⟩ := hx.resolve_left hx0
      obtain ⟨hyU, hyG⟩ := hy.resolve_left hy0
      rw [hQne x hx0, hQne y hy0] at hxy
      have h1 := hPi hxU hyU ((hh' _ hyG).2.2.2 _ hxG hxy)
      rw [← hGF x hx0, ← hGF y hy0, h1]
  have hQloc : ∀ x ∈ V, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q x ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q x) := fun x hx => by
    rcases eq_or_ne x 0 with rfl | hx0
    · have heq : Q =ᶠ[𝓝 0] K :=
        eventually_of_mem (ball_mem_nhds 0 hε) fun y hy => hQK y (mem_ball_zero_iff.1 hy)
      obtain ⟨hcs, Rd, hRd, hRe⟩ := hΦ.exists_leftInverse_cap h hB hσ (hβη (J 0)) hX0.2
      have hβs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => β (J y)) 0 :=
        (contDiff_univBall.comp J.toContinuousLinearEquiv.contDiff).contMDiff.contMDiffAt
      have hιK : ι' ∘ K = fun y => cap (β (J y)) := funext hK
      have hKs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ K 0 :=
        Manifold.contMDiffAt_of_immersion_comp hι' hιe'.isInducing (hd' _)
          (hιK ▸ ContMDiffAt.comp (g := cap) (f := fun y => β (J y)) 0 hcs hβs)
      refine ⟨hKs.congr_of_eventuallyEq heq, ?_⟩
      rw [heq.mfderiv_eq]
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => J.symm (β.symm y)) (β (J 0)) :=
        (J.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt).comp _
          (contDiffOn_univBall_symm.contDiffAt
            (isOpen_ball.mem_nhds (by simpa using hβη (J 0)))).contMDiffAt
      have hinv : ((fun y => J.symm (β.symm (Rd y))) ∘ ι') ∘ K =ᶠ[𝓝 0] id := by
        filter_upwards [hβs.continuousAt.eventually hRe] with y hy
        show J.symm (β.symm (Rd (ι' (K y)))) = y
        rw [hK y, hy, β.left_inv (by simp [β, univBall_source]), J.symm_apply_apply]
      have hR0 : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y => J.symm (β.symm (Rd y))) (ι' (K 0)) := by
        rw [hK 0]
        refine ContMDiffAt.comp (g := fun y => J.symm (β.symm y)) (f := Rd) _ ?_ hRd
        rw [hRe.self_of_nhds]
        exact h1
      have h0 : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (((fun y => J.symm (β.symm (Rd y))) ∘ ι') ∘ K) 0) := by
        rw [hinv.mfderiv_eq, mfderiv_id]; exact fun _ _ h => h
      rw [mfderiv_comp (0 : ℂ) ((hR0.comp _ (hι' _)).mdifferentiableAt (by simp))
        (hKs.mdifferentiableAt (by simp))] at h0
      exact Injective.of_comp (f := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        ((fun y => J.symm (β.symm (Rd y))) ∘ ι') (K 0)) h0
    · obtain ⟨hxU, hxG⟩ := hx.resolve_left hx0
      have heq : Q =ᶠ[𝓝 x] (h' ∘ P') ∘ F :=
        eventually_of_mem (isOpen_compl_singleton.mem_nhds hx0) hQne
      have hFs := hF.contMDiffAt (isOpen_compl_singleton.mem_nhds hx0)
      have hPs := hP'.contMDiffAt (hU'.mem_nhds hxU)
      obtain ⟨-, hhs, hhd, -⟩ := hh' _ hxG
      have hFd : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x) := by
        have hinv : G ∘ F =ᶠ[𝓝 x] id :=
          eventually_of_mem (isOpen_compl_singleton.mem_nhds hx0) hGF
        have hGs := hG.contMDiffAt ((isOpen_lt continuous_const
          (continuous_norm.comp (continuous_id.sub continuous_const))).mem_nhds (hFm hx0))
        have h0 : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (G ∘ F) x) := by
          rw [hinv.mfderiv_eq, mfderiv_id]; exact fun _ _ h => h
        rw [mfderiv_comp x (hGs.mdifferentiableAt (by simp))
          (hFs.mdifferentiableAt (by simp))] at h0
        exact Injective.of_comp (f := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (F x)) h0
      refine ⟨((hhs.comp _ hPs).comp x hFs).congr_of_eventuallyEq heq, ?_⟩
      rw [heq.mfderiv_eq, mfderiv_comp x ((hhs.comp _ hPs).mdifferentiableAt (by simp))
        (hFs.mdifferentiableAt (by simp)),
        mfderiv_comp (F x) (hhs.mdifferentiableAt (by simp)) (hPs.mdifferentiableAt (by simp))]
      exact (hhd.comp (hPd' _ hxU)).comp hFd
  refine ⟨Q, V, hVo, hQinj, fun x hx => (hQloc x hx).1.contMDiffWithinAt,
    fun x hx => (hQloc x hx).2, hV, fun x hx => ?_, fun x hx t ht => ?_⟩
  · have hx0 : x ≠ 0 := fun e => by rw [e, norm_zero] at hx; linarith
    rw [hQne x hx0, hFid x (by simpa using hx)]
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [show Q 0 = K 0 from if_pos rfl] at ht
    exact absurd ht (hno t)
  obtain ⟨hFR, hF4⟩ := hFreg x hx.1 hx.2 hx0
  obtain ⟨-, hz0⟩ := H.range_eq.subset (mem_range_self (P' (F x)))
  have hv : v (ι (P' (F x))) ≠ 0 := fun h0 => by
    obtain ⟨l, hl⟩ := H.mem_range _ h0 (by rw [hz0]; norm_num) hz0.le
    exact (H.height_neg l).ne (by rw [hl, hz0])
  rw [hQne x hx0, (hh' _ (hgood _ hFR hF4)).1, levelPoint, ← h.map_add] at ht ⊢
  have h0 : t + levelTime g Θ b (ι (P' (F x))) = 0 :=
    (h.levelTime_eq hv ht).symm.trans (h.levelTime_eq hv (by rw [h.map_zero, hz0]))
  rw [h0, h.map_zero]
  exact mem_image_of_mem ι (mem_image_of_mem P' hFR)

/-- **The capped pair of pants.**  In a level above the saddle `a j` and below the others the
passed circle of `a j` is carried by an isotopy of compact support to the passed slid circle; the
orbits through the support cross the middle level only in a given open set about the circles and
the pair of pants. -/
theorem exists_passageIsotopy (H : IsSideFlow ι c a v g Θ) (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι)
    (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι x))
    (hsad : ∀ l, ∃ k Φ, IsSaddleChart v (a l) k Φ) {i j : Fin d} (hij : i ≠ j) {b : ℝ}
    (hb : b ∈ Ioo (-1 : ℝ) 0) (hi : b < g (a i))
    (hnz : ∀ l, g (a l) ∈ Ico b (g (a i)) → False)
    (hι' : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι') (hιe' : Topology.IsEmbedding ι')
    (hd' : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι' x))
    (hιr' : range ι' = {q | q ∈ (𝓡∂ 3).interior M ∧ g q = b}) {h' : S → S'}
    (hh' : ∀ z, (∀ l, l ≠ j → z ∉ range (c l)) →
      ι' (h' z) = levelPoint g Θ b (ι z) ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h' z ∧
        Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h' z) ∧
        ∀ z', (∀ l, l ≠ j → z' ∉ range (c l)) → h' z' = h' z → z' = z)
    {δ : Circle → S} {U : Set ℂ} {P : ℂ → S} (hU : IsOpen U)
    (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hPd : ∀ ζ ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ))
    (hdis : ∀ l, l ≠ i → l ≠ j → Disjoint (P '' Manifold3.discWithHoles 2) (range (c l)))
    (hbd : ({P '' sphere 0 3, P '' sphere 0 (1 / 4), P '' sphere 1 (1 / 4)} : Set (Set S)) =
      {range (c i), range (c j), range δ})
    {W : Set M} (hW : IsOpen W) (hcW : ∀ l, ι '' range (c l) ⊆ W)
    (hPW : ι '' (P '' Manifold3.discWithHoles 2) ⊆ W) :
    (∀ z ∈ range δ, ∀ l, l ≠ j → z ∉ range (c l)) ∧ ∃ L : Set S', IsCompact L ∧
      (∀ y ∈ L, ∀ t, g (Θ t (ι' y)) = 0 → Θ t (ι' y) ∈ W) ∧
      ∃ Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ,
        Φ.map 1 '' (h' '' range (c j)) = h' '' range δ := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S' := HeegaardFloer.SmoothEmbedding.isManifold_real S'
  have := H.isEmbedding.t2Space
  obtain ⟨U', P', o, w, R, r, hU', hPi, hP', hPd', hr, hwo, hball, hreg, hregZ, hA, hBC⟩ :=
    exists_slideChart (Z := (⋃ l ∈ {l | l ≠ i ∧ l ≠ j}, range (c l)) ∪ (ι ⁻¹' W)ᶜ) hU hsub hinj
      hP hPd hbd ((disjoint_iUnion₂_right.2 fun l hl => hdis l hl.1 hl.2).union_right
        (disjoint_compl_right_iff_subset.2 (image_subset_iff.1 hPW)))
  obtain ⟨hregZ, hregW⟩ := disjoint_union_right.1 hregZ
  set Reg := {z : ℂ | ‖z - o‖ ≤ R ∧ 1 / 4 ≤ ‖z‖ ∧ r ≤ ‖z - w‖}
  -- the passed points
  have hgood : ∀ x ∈ Reg, 1 / 4 < ‖x‖ → ∀ l, l ≠ j → P' x ∉ range (c l) := by
    intro x hx hx4 l hl hm
    rcases eq_or_ne l i with rfl | hli
    · obtain ⟨y, hy, hyx⟩ := hA.symm.subset hm
      have hy4 := mem_sphere_zero_iff_norm.1 hy
      have hb' := hball y (by rw [hy4]; norm_num)
      rw [hPi (hreg ⟨hb'.1.le, hy4.ge, hb'.2.le⟩) (hreg hx) hyx] at hy4
      linarith
    · exact disjoint_left.1 hregZ (mem_image_of_mem P' hx) (mem_biUnion ⟨hli, hl⟩ hm)
  obtain ⟨Q, V, hVo, hQinj, hQs, hQd, hV, hQP, hQW⟩ := H.exists_cappedMap hι hd hsad hb hi hnz hι'
    hιe' hd' hιr' hh' hU' hPi hP' hPd' hball hreg hgood hA
  have hWo : IsOpen {y : S' | ∀ t, g (Θ t (ι' y)) = 0 → Θ t (ι' y) ∈ W} :=
    isOpen_iff_mem_nhds.2 fun y hy => by
      obtain ⟨hyi, hyb⟩ := hιr'.subset (mem_range_self y)
      exact hιe'.continuous.continuousAt.eventually
        (H.eventually_crossing_mem hW hcW hyi (hyb ▸ hb.2) hy)
  obtain ⟨L, hL, hLW, A, hA'⟩ := exists_nestedIsotopy hVo hQinj hQs hQd hr hwo hV hWo
    (by
      rintro _ ⟨x, hx, rfl⟩ t ht
      obtain ⟨z, hz, hzt⟩ := hQW x hx t ht
      rw [← hzt]
      exact disjoint_compl_right_iff_subset.1 hregW hz)
  -- the two boundary circles
  have hout : ∀ x ∈ sphere o R ∪ sphere w r, 1 / 2 < ‖x‖ := fun x hx => lt_of_not_ge fun hle => by
    obtain ⟨h1, h2⟩ := hball x hle
    rcases hx with hx | hx <;> rw [mem_sphere_iff_norm] at hx <;> linarith
  have hinReg : ∀ x ∈ sphere o R ∪ sphere w r, x ∈ Reg := fun x hx => by
    have h1 := hout x hx
    refine ⟨?_, by linarith, ?_⟩ <;> rcases hx with hx | hx <;> rw [mem_sphere_iff_norm] at hx
    · exact hx.le
    · have := norm_sub_le_norm_sub_add_norm_sub x w o; linarith
    · have := norm_sub_le_norm_sub_add_norm_sub x w o; linarith
    · exact hx.ge
  have hQS : ∀ T ⊆ sphere o R ∪ sphere w r, Q '' T = h' '' (P' '' T) := fun T hT => by
    rw [← image_comp]
    refine image_congr fun x hx => ?_
    exact hQP x (hout x (hT hx)).le
  rw [hQS _ subset_union_left, hQS _ subset_union_right] at hA'
  rcases Set.pair_eq_pair_iff.1 hBC with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨fun z hz => ?_, L, hL, hLW, A, h1 ▸ h2 ▸ hA'⟩
    obtain ⟨x, hx, rfl⟩ := h2.symm.subset hz
    exact hgood x (hinReg x (Or.inr hx)) (by linarith [hout x (Or.inr hx)])
  · refine ⟨fun z hz => ?_, L, hL, hLW, A.inv, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := h1.symm.subset hz
      exact hgood x (hinReg x (Or.inl hx)) (by linarith [hout x (Or.inl hx)])
    · rw [← h2, ← h1, ← hA', image_image]
      exact image_congr (fun y _ => A.inv_map 1 y) |>.trans (image_id' _)

/-- **A handleslide of the circles of one side** is carried out inside that side, near orbits that
cross the middle level only in a given open set about the circles and the pair of pants. -/
theorem exists_slide (H : IsSideFlow ι c a v g Θ) (o : Manifold.Orientation (𝓡∂ 3) M)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι) (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι x))
    (hsad : ∀ l, ∃ k Φ, IsSaddleChart v (a l) k Φ)
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
    {s : ℝ} (hs : s < 1) (hvw : ∀ q, |g q| ≤ s → v q = w q) (has : ∀ l, -s < g (a l))
    {i j : Fin d} (hij : i ≠ j) {δ : Circle → S}
    {U : Set ℂ} {P : ℂ → S} (hU : IsOpen U) (hsub : Manifold3.discWithHoles 2 ⊆ U)
    (hinj : InjOn P U) (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hPd : ∀ ζ ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ))
    (hdis : ∀ l, l ≠ i → l ≠ j → Disjoint (P '' Manifold3.discWithHoles 2) (range (c l)))
    (hbd : ({P '' sphere 0 3, P '' sphere 0 (1 / 4), P '' sphere 1 (1 / 4)} : Set (Set S)) =
      {range (c i), range (c j), range δ})
    {O : Set S} (hO : IsOpen O) (hcO : ∀ l, range (c l) ⊆ O)
    (hPO : P '' Manifold3.discWithHoles 2 ⊆ O) :
    ∃ (g' : M → ℝ) (u : ∀ q : M, TangentSpace (𝓡∂ 3) q) (C : Set M), IsCompact C ∧
      C ⊆ {q | q ∈ (𝓡∂ 3).interior M ∧ g q ∈ Ioo (-s) 0 ∧ g' q ∈ Ioo (-s) 0} ∧
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g' ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      (∀ q ∉ C, g' q = g q ∧ u q = w q) ∧
      (∀ q ∈ C, w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g' q (u q))) ∧
      (∀ l, ∀ᶠ q in 𝓝 (a l), u q = w q) ∧
      (∀ q ∈ C, ∀ᶠ y in 𝓝 q, ∀ t, g (Θ t y) = 0 → Θ t y ∈ ι '' O) ∧
      ∀ (v' : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Ξ : ℝ → M → M), IsHeightFlow v' g' Ξ →
        (∀ q, |g' q| ≤ s → v' q = u q) → ∀ l, ι '' range (update c j δ l) =
          {q | q ∈ (𝓡∂ 3).interior M ∧ g' q = 0 ∧ Tendsto (fun t => Ξ t q) atBot (𝓝 (a l))} := by
  classical
  have hs0 : 0 < s := by linarith [has i, H.height_neg i]
  obtain ⟨lo, ⟨hlo1, hlo⟩⟩ : ∃ lo, -s < lo ∧ ∀ l, lo < g (a l) :=
    (eventually_mem_nhdsWithin.and
      (eventually_all.2 fun l => nhdsWithin_le_nhds (eventually_lt_nhds (has l)))).exists
      (f := 𝓝[>] (-s))
  obtain ⟨hi, ⟨hhi1, hhi⟩⟩ : ∃ hi, hi < 0 ∧ ∀ l, g (a l) < hi :=
    (eventually_mem_nhdsWithin.and
      (eventually_all.2 fun l => nhdsWithin_le_nhds (eventually_gt_nhds (H.height_neg l)))).exists
      (f := 𝓝[<] (0 : ℝ))
  have hlh : lo < hi := (hlo i).trans (hhi i)
  set tj := (3 * lo + hi) / 4 with htj
  set th := (lo + 3 * hi) / 4 with hth
  set b := (lo + hi) / 2 with hbdef
  obtain ⟨W, hW, hWO⟩ := H.isEmbedding.isInducing.isOpen_iff.1 hO
  have hsubW : ∀ {T : Set S}, T ⊆ O → ι '' T ⊆ W := fun hTO =>
    image_subset_iff.2 (hWO.symm ▸ hTO)
  obtain ⟨g', K, h', hT, hK, hKsub, hKoff, hcases, hKW⟩ := H.exists_height hsad (lo := lo)
    (hi := hi) (by linarith) hhi1 (fun l => ⟨hlo l, hhi l⟩) (fun l => if l = j then tj else th)
    (fun l => by split_ifs <;> constructor <;> simp only [htj, hth] <;> linarith) hW
    fun l => hsubW (hcO l)
  have hTj : g' (a j) = tj := (hT j).trans (if_pos rfl)
  have hTl : ∀ l, l ≠ j → g' (a l) = th := fun l hl => (hT l).trans (if_neg hl)
  have hlev : ∀ q, g' q = 0 ↔ g q = 0 := fun q => by
    rcases hcases q with he | ⟨h1, h2⟩
    · rw [he]
    · exact ⟨fun h0 => absurd h0 (ne_of_lt (h2.2.trans hhi1)),
        fun h0 => absurd h0 (ne_of_lt (h1.2.trans hhi1))⟩
  have hle : ∀ q, -1 < g' q → g' q ≤ 0 → -1 < g q ∧ g q ≤ 0 := fun q h1 h2 => by
    rcases hcases q with he | ⟨h3, -⟩
    · rw [← he]; exact ⟨h1, h2⟩
    · exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hneg : ∀ l, g' (a l) < 0 := fun l => by
    rw [hT l]; split_ifs <;> simp only [htj, hth] <;> linarith
  have H' := H.congr_height h' hlev hle hneg hsad
  have hvw' : ∀ q, |g' q| ≤ s → v q = w q := fun q hq => hvw q <| by
    rcases hcases q with he | ⟨h3, -⟩
    · rwa [← he]
    · exact abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hb : b ∈ Ioo (-1 : ℝ) 0 := ⟨by simp only [hbdef]; linarith, by simp only [hbdef]; linarith⟩
  have hjb : g' (a j) < b := by rw [hTj]; simp only [htj, hbdef]; linarith
  have hhigh : ∀ l, l ≠ j → b < g' (a l) := fun l hl => by
    rw [hTl l hl]; simp only [hth, hbdef]; linarith
  have hbne : ∀ q, g' q = b → v q ≠ 0 := fun q hq h0 => by
    obtain ⟨l, rfl⟩ := H'.mem_range q h0 (hq ▸ hb.1) (hq ▸ hb.2.le)
    rcases eq_or_ne l j with rfl | hl
    · exact hjb.ne hq
    · exact (hhigh l hl).ne' hq
  -- the lower level
  obtain ⟨cs, hR, hι', hd', -, hπ⟩ := exists_levelSurface (o := o) h'.contMDiff_height
    h'.contMDiff_field (c := b) fun q _ hq => h'.mfderiv_pos q (hbne q hq)
  set ι' : {q : M | q ∈ (𝓡∂ 3).interior M ∧ g' q = b} → M := Subtype.val
  have hιe' : Topology.IsEmbedding ι' := Topology.IsEmbedding.subtypeVal
  have hιr' : range ι' = {q | q ∈ (𝓡∂ 3).interior M ∧ g' q = b} := Subtype.range_coe_subtype
  have : IsManifold 𝓘(ℝ, ℂ) ∞ {q : M | q ∈ (𝓡∂ 3).interior M ∧ g' q = b} :=
    HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : LocallyCompactSpace {q : M | q ∈ (𝓡∂ 3).interior M ∧ g' q = b} :=
    ChartedSpace.locallyCompactSpace ℂ _
  obtain ⟨p', hp'⟩ := H'.exists_passage hι hd hb hjb hι' hιe' hd' hιr'
  obtain ⟨e, -, he, heT⟩ := H'.exists_passageCircle hsad hb hjb
    (by rw [hTj]; simp only [htj]; linarith) hhigh hι' hιe' hd' hιr' (fun z hz => (hp' z hz).1)
    fun z hz => (hp' z fun l hl hm =>
      disjoint_left.1 (H.disjoint hl) hm hz).2.1.continuousAt.continuousWithinAt
  obtain ⟨hδ, L, hL, hLW, A, hA⟩ := H'.exists_passageIsotopy hι hd hsad hij hb (hhigh i hij)
    (fun l hl => by
      rcases eq_or_ne l j with rfl | hlj
      · exact hjb.not_ge hl.1
      · rw [hTl l hlj, hTl i hij] at hl; exact hl.2.false)
    hι' hιe' hd' hιr' hp' hU hsub hinj hP hPd hdis hbd hW (fun l => hsubW (hcO l)) (hsubW hPO)
  obtain ⟨C₂, u, hC₂, hC₂sub, hC₂v, hC₂L, hu, huoff, hrate, hpush⟩ := h'.exists_pushBelow hw hs
    (by simp only [hbdef]; linarith : -s < b) hb.2.le hvw' hbne hι' hιe' hιr' hπ hL A
  have hC₂g : ∀ q ∈ C₂, |g' q| ≤ s := fun q hq =>
    abs_le.2 ⟨(hC₂sub hq).2.1.le, by linarith [(hC₂sub hq).2.2, hb.2]⟩
  refine ⟨g', u, K ∪ C₂, hK.union hC₂, ?_, h'.contMDiff_height, hu, fun q hq =>
    ⟨hKoff q fun h => hq (Or.inl h), huoff q fun h => hq (Or.inr h)⟩, ?_, fun l => ?_,
    fun q hq => ?_, ?_⟩
  · rintro q (hq | hq)
    · obtain ⟨h1, h2⟩ := hKsub hq
      refine ⟨h1, ⟨by linarith [h2.1], by linarith [h2.2]⟩, ?_⟩
      rcases hcases q with he | ⟨-, h4⟩
      · rw [he]; exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
    · obtain ⟨h1, h2⟩ := hC₂sub hq
      refine ⟨h1, ?_, h2.1, h2.2.trans hb.2⟩
      rcases hcases q with he | ⟨h3, -⟩
      · rw [← he]; exact ⟨h2.1, h2.2.trans hb.2⟩
      · exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  · intro q hq hwq
    by_cases h2 : q ∈ C₂
    · rw [hrate q h2, ← hvw' q (hC₂g q h2)]
      exact h'.mfderiv_pos q (hC₂v q h2)
    · obtain ⟨-, h1⟩ := hKsub (hq.resolve_right h2)
      have he := hvw q (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      rw [huoff q h2, ← he]
      exact h'.mfderiv_pos q (he.symm ▸ hwq)
  · obtain ⟨k, Φ, hΦ⟩ := hsad l
    exact eventually_of_mem (hC₂.isClosed.isOpen_compl.mem_nhds
      fun hq => hC₂v _ hq (hΦ.field_centre h')) huoff
  · have hev : ∀ᶠ y in 𝓝 q, ∀ t, g (Θ t y) = 0 → Θ t y ∈ W := by
      rcases hq with hq | hq
      · exact hKW q hq
      obtain ⟨t, y, hy, hyt⟩ := hC₂L q hq
      refine (H'.eventually_crossing_mem hW (fun l => hsubW (hcO l)) (hC₂sub hq).1
        ((hC₂sub hq).2.2.trans hb.2) fun τ hτ => ?_).mono fun p hp τ hτ =>
          hp τ ((hlev _).2 hτ)
      have heq : Θ (τ - t) (ι' y) = Θ τ q := by rw [hyt, ← H.flow.map_add, sub_add_cancel]
      exact heq ▸ hLW y hy (τ - t) (heq.symm ▸ hτ)
    filter_upwards [hev, (Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds (show
      q ∈ (𝓡∂ 3).interior M from hq.elim (fun h => (hKsub h).1) fun h => (hC₂sub h).1)]
      with y hy hyi t ht
    obtain ⟨z, hz⟩ := H.range_eq.symm.subset
      (show Θ t y ∈ {p | p ∈ (𝓡∂ 3).interior M ∧ g p = 0} from
        ⟨(H.flow.mem_interior_iff t y).2 hyi, ht⟩)
    exact ⟨z, hWO.subset (show ι z ∈ W from hz.symm ▸ hy t ht), hz⟩
  intro v' Ξ hΞ hv' l
  obtain ⟨k, Φ, hΦ⟩ := hsad l
  have hkey := fun q hqi hq0 => hpush v' Ξ hΞ hv' q hqi hq0 (a l) (hΦ.field_centre h')
    (by rw [hT l]; split_ifs <;> simp only [htj, hth] <;> linarith) (hneg l)
  rcases eq_or_ne l j with rfl | hl
  swap
  · rw [update_of_ne hl, H'.image_range l]
    ext q
    exact and_congr_right fun hqi => and_congr_right fun hq0 =>
      ((hkey q hqi hq0).1 (hhigh l hl)).symm
  rw [update_self]
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hzi, hz0⟩ := H'.range_eq.subset (mem_range_self z)
    refine ⟨hzi, hz0, ((hkey _ hzi hz0).2 hjb).2 ?_⟩
    obtain ⟨x, hx, hxz⟩ := hA.symm.subset (mem_image_of_mem p' hz)
    refine ⟨levelTime g' Θ b (ι z), x, ?_, ?_⟩
    · rw [hxz, (hp' z (hδ z hz)).1]
      rfl
    · exact heT.subset (he.symm.subset hx)
  · rintro ⟨hqi, hq0, hlim⟩
    obtain ⟨τ, x, hτ, hx⟩ := ((hkey q hqi hq0).2 hjb).1 hlim
    obtain ⟨z, hz, hzx⟩ := hA.subset (mem_image_of_mem (A.map 1) (he.subset (heT.symm.subset hx)))
    refine ⟨z, hz, ?_⟩
    rw [← hzx, (hp' z (hδ z hz)).1] at hτ
    obtain ⟨hv, -⟩ := H'.exists_time_below hb hjb (hδ z hz)
    obtain ⟨hzi, hz0⟩ := H'.range_eq.subset (mem_range_self z)
    have hvq : v q ≠ 0 := fun h0 => by
      obtain ⟨l', hl'⟩ := H'.mem_range q h0 (by rw [hq0]; norm_num) hq0.le
      exact (hneg l').ne (by rw [hl', hq0])
    have h1 : levelPoint g' Θ 0 (Θ τ q) = levelPoint g' Θ 0 (levelPoint g' Θ b (ι z)) :=
      congrArg _ hτ
    rw [h'.levelPoint_flow hvq ⟨0, by rw [h'.map_zero, hq0]⟩, h'.levelPoint_self hvq hq0,
      h'.levelPoint_levelPoint hv ⟨0, by rw [h'.map_zero, hz0]⟩, h'.levelPoint_self hv hz0] at h1
    exact h1.symm

end Sutured.Slides.IsSideFlow

end
