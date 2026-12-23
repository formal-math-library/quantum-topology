/-
The pictures of strands at the wall in the box of the cube.
-/
import Canon.Lemmas.Skein.SLnCounit.WallBoxPicture
import Canon.Lemmas.Skein.SLnCounit.WallCapNearPart
import Canon.Lemmas.Skein.SLnCounit.WallLanesPart
import Canon.Lemmas.Skein.SLnCounit.WallStraightening
import Canon.Lemmas.Skein.SLnCut.FanTangle

/-!
# Pictures of strands at the wall in a box

In the box the strands that end on the wall are strands graded by the level, also after the legs
of a vertex have been straightened: that isotopy moves no point of such a strand.  They are
pictures in a box, and so is the arc that turns back in front of the wall, which has no end.

## Main results

* `Skein.SLnCounit.image_wallStrands`, `Skein.SLnCounit.image_twoAtWall`,
  `Skein.SLnCounit.image_crossingAtWall`: the strands.
* `Skein.SLnCounit.isBoxPicture_iUnion_strandSet`, `Skein.SLnCounit.isBoxPicture_capNearWall`:
  they are pictures in a box.
-/

open Set RibbonGraphB Filter Skein.WebPicture
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

variable {r ρ : ℝ} {n m : ℕ}

/-- A framed point framed by a multiple of a direction is framed by the direction. -/
theorem SameFrame.framing_self {v ν v' ν' : ℝ × ℝ × ℝ} (h : SameFrame v ν v' ν') :
    SameFrame v' ν' v' ν := by
  obtain ⟨a, b, c, ha, hb, rfl, rfl⟩ := h
  exact ⟨1, b⁻¹, -(c / (b * a)), one_pos, inv_pos.2 hb, (one_smul _ _).symm, by
    match_scalars <;> field_simp
    ring⟩

/-- Near its end point a strand is vertical. -/
theorem strandCurve_eventuallyEq (hr : 0 < r) (a b : ℝ) {z : ℝ} (hz : 1 / 2 - r < z) :
    strandCurve r a b =ᶠ[𝓝 z] fun z => (1 / 2 + r * a, 1 / 2 + r * a, z) :=
  (eventually_gt_nhds hz).mono fun u hu => by
    have h1 : (1 / 2 - u) / r < 1 := (div_lt_one hr).2 (by linarith)
    simp only [strandCurve, Real.smoothTransition.one_of_one_le
      (show 1 ≤ 5 / 2 - (1 / 2 - u) / r by linarith), Real.smoothTransition.zero_of_nonpos
      (show (1 / 2 - u) / r - 1 ≤ 0 by linarith), mul_one, mul_zero, add_zero]

/-- **Strands with ends of increasing heights are a picture in the box.** -/
theorem isBoxPicture_iUnion_strandSet (hr : 0 < r) {a b : Fin m → ℝ} {k : Fin m → Bool}
    (ha : StrictMono a) (habs : ∀ i, |a i| < ρ) :
    IsBoxPicture r ρ (⋃ i, strandSet r (a i) (b i) (k i)) ∅ a k := by
  refine ⟨ha, habs, empty_subset _, fun z hz => ?_, fun j z hz hzp => ?_, fun p hp => ?_⟩
  · obtain ⟨i, t, -, -, h⟩ := mem_iUnion.1 hz
    exact h.framing_self
  · obtain ⟨i, t, -, hp, h⟩ := mem_iUnion.1 hz
    obtain ⟨h0, -, h2⟩ : (wallEnd r (a j)).1 = (strandCurve r (a i) (b i) t).1 ∧
        (wallEnd r (a j)).2.1 = (strandCurve r (a i) (b i) t).2.1 ∧
        (wallEnd r (a j)).2.2 = (strandCurve r (a i) (b i) t).2.2 := by
      rw [← hzp, hp]
      exact ⟨rfl, rfl, rfl⟩
    obtain rfl : (1 / 2 : ℝ) = t := h2
    have hev := strandCurve_eventuallyEq hr (a i) (b i) (show 1 / 2 - r < 1 / 2 by linarith)
    rw [hev.eq_of_nhds] at h0
    obtain rfl : j = i := ha.injective (mul_left_cancel₀ hr.ne' (add_left_cancel h0))
    obtain ⟨α, β, γ, hα, -, hv, -⟩ := h
    have hd : deriv (strandCurve r (a j) (b j)) (1 / 2) = ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
      hev.deriv_eq.trans
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv
    simp only [hv, hd]
    cases k j <;> simp [outward, hα]
  · obtain ⟨j, rfl⟩ : p ∈ range fun j => wallEnd r (a j) := by simpa using hp
    refine ⟨{(0, 0, 1)}, finite_singleton _, by simp [Prod.ext_iff], ?_⟩
    have h0 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (wallEnd r (a j)), 1 / 2 - r < q.2.2 :=
      (continuous_snd.comp continuous_snd).continuousAt.eventually
        (eventually_gt_nhds (show 1 / 2 - r < (wallEnd r (a j)).2.2 by simp [wallEnd, hr]))
    have h1 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (wallEnd r (a j)),
        ∀ i, i ≠ j → q.1 ≠ 1 / 2 + r * a i := by
      refine eventually_all.2 fun i => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun q hne => absurd hij hne
      · refine (continuous_fst.continuousAt.eventually_ne ?_).mono fun q hq _ => hq
        simp [wallEnd, hr.ne', ha.injective.ne (Ne.symm hij)]
    filter_upwards [h0, h1] with q hq0 hq z hz hzq
    obtain ⟨i, t, -, hpt, -⟩ := mem_iUnion.1 hz
    rw [hzq] at hpt
    have hq2 : q.2.2 = t := congrArg (fun p => p.2.2) hpt
    rw [(strandCurve_eventuallyEq hr (a i) (b i) (hq2 ▸ hq0)).eq_of_nhds] at hpt
    obtain rfl : i = j := by_contra fun hne => hq i hne (congrArg Prod.fst hpt)
    exact ⟨(0, 0, 1), rfl, by simp [hpt, wallEnd, cross]⟩

/-- **The arc in front of the wall is a picture in the box**, without ends. -/
theorem isBoxPicture_capNearWall (hr : 0 < r) (b : Bool) :
    IsBoxPicture r ρ (wallFrame r id '' (capNearWall b ∩ pairsOver (standardWallBox ρ))) ∅
      (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 := by
  refine ⟨fun i => i.elim0, fun i => i.elim0, empty_subset _, fun z hz => ?_, fun j => j.elim0,
    fun p hp => ?_⟩
  · obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hz
    rw [oriented_capNearWall] at hx
    obtain ⟨t, α, β, γ, hα, hβ, rfl⟩ := mem_iUnion.1 hx
    refine SameFrame.framing_self (v := wallLin r ((bif b then (1 : ℝ) else -1) •
      deriv capNearPoint t)) ⟨α, β * r, γ, hα, mul_pos hβ hr, ?_, ?_⟩
    · simp only [wallFrame, fderiv_id, ContinuousLinearMap.coe_id', id, map_smul]
    · simp only [wallFrame, fderiv_id, ContinuousLinearMap.coe_id', id, map_add, map_smul,
        show wallLin r ((0, 1) : ModelVec) = r • ((1, 0, 0) : ℝ × ℝ × ℝ) by simp [wallLin],
        smul_smul]
  · rcases hp with hp | ⟨j, -⟩
    · exact hp.elim
    · exact j.elim0

/-- The strands of an oriented union are those of its parts. -/
theorem oriented_union {b : Bool}
    {A B : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))} :
    oriented b (A ∪ B) = oriented b A ∪ oriented b B := by
  ext x
  simp only [mem_union, mem_oriented_iff]

/-- The places of two strands. -/
theorem strandPos_two : strandPos 2 = ![(-1 / 2 : ℝ), 1 / 2] := by
  funext i
  fin_cases i <;> norm_num [strandPos]

/-- **Two strands at the wall in the box.** -/
theorem image_twoAtWall (hr : 0 < r) (hρ : 3 / 4 ≤ ρ) (hρ' : ρ ≤ 1) (b b' : Bool) :
    wallFrame r id '' (twoAtWall b b' ∩ pairsOver (standardWallBox ρ)) =
      ⋃ i, strandSet r (![(-1 / 2 : ℝ), 1 / 2] i) (![(-1 / 2 : ℝ), 1 / 2] i) (![!b, !b'] i) := by
  have h : ∀ a : ℝ, |a| = 1 / 2 → |a| < ρ ∧ |a| ≤ 1 := fun a ha =>
    ⟨by linarith, by rw [ha]; norm_num⟩
  rw [twoAtWall, union_inter_distrib_right, image_union,
    wallFrame_wallStrand hr hρ' (h _ (by norm_num)).1 (h _ (by norm_num)).2,
    wallFrame_wallStrand hr hρ' (h _ (by norm_num)).1 (h _ (by norm_num)).2]
  ext z
  simp [Fin.exists_fin_two]

/-- **Two strands that cross before the wall, in the box.** -/
theorem image_crossingAtWall (hr : 0 < r) (hρ : 3 / 4 ≤ ρ) (hρ' : ρ ≤ 1) (b : Bool) :
    wallFrame r id '' (crossingAtWall b ∩ pairsOver (standardWallBox ρ)) =
      ⋃ i, strandSet r (![(-1 / 2 : ℝ), 1 / 2] i) (![(-1 / 2 : ℝ), 1 / 2] i.rev) (!b) := by
  have h : ∀ a : ℝ, |a| = 1 / 2 → |a| < ρ ∧ |a| ≤ 1 := fun a ha =>
    ⟨by linarith, by rw [ha]; norm_num⟩
  rw [crossingAtWall, oriented_union, union_inter_distrib_right, image_union,
    wallFrame_wallStrand hr hρ' (h _ (by norm_num)).1 (h _ (by norm_num)).2,
    wallFrame_wallStrand hr hρ' (h _ (by norm_num)).1 (h _ (by norm_num)).2]
  ext z
  simp [Fin.exists_fin_two, or_comm]

/-- The places of the strands stay away from the ends of `[-1, 1]`. -/
theorem abs_strandPos_lt (hρ : 1 - 1 / (2 * n) ≤ ρ) (i : Fin n) : |strandPos n i| < ρ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have h1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  refine lt_of_lt_of_le ?_ hρ
  rw [strandPos, abs_div, abs_of_pos hn, div_lt_iff₀ hn,
    show (1 - 1 / (2 * (n : ℝ))) * n = n - 1 / 2 by field_simp, abs_lt]
  constructor <;> linarith

/-- A strand is on the middle line or at a height of at least `1 / n`. -/
theorem strandPos_eq_zero_or (i : Fin n) : strandPos n i = 0 ∨ 1 / n ≤ |strandPos n i| := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  rcases eq_or_ne (2 * (i : ℤ) + 1 - n) 0 with h | h
  · refine Or.inl (div_eq_zero_iff.2 (Or.inl ?_))
    exact_mod_cast h
  · refine Or.inr ?_
    rw [strandPos, abs_div, abs_of_pos hn]
    refine div_le_div_of_nonneg_right ?_ hn.le
    exact_mod_cast Int.one_le_abs h

/-- **The strands ending on the wall in the box**, after an isotopy that moves only points with
`1/2 ≤ x₀ ≤ 2` and small height, and on the middle line scales the second coordinate by factors
depending on the first. -/
theorem image_wallStrands (hr : 0 < r) (hρ : 1 - 1 / (2 * n) ≤ ρ) (hρ' : ρ ≤ 1)
    {φ : ModelVec → ModelVec} {k : ℝ}
    (hfix : ∀ z, φ z ≠ z → (1 / 2 ≤ z.1 0 ∧ z.1 0 ≤ 2) ∧ |z.2| ≤ 1 / (4 * n))
    (hφ : ∀ z : ModelVec, |z.1 1| < 1 → z.2 = 0 →
      φ z = (!₂[z.1 0, legFactor k (z.1 0) * z.1 1], 0) ∧
        ∀ v : ModelVec, fderiv ℝ φ z v = (!₂[v.1 0, deriv (legFactor k) (z.1 0) * z.1 1 * v.1 0 +
          legFactor k (z.1 0) * v.1 1], v.2)) (b : Bool) :
    wallFrame r φ '' (WebPicture.wallStrands n b ∩ pairsOver (standardWallBox ρ)) =
      ⋃ i, strandSet r (strandPos n i) (strandPos n i) (!b) := by
  let g : Fin n → ℝ → ModelVec := fun i =>
    wallStrandPoint (strandPos n i) (strandPos n i) (strandPos n i)
  have hg : ∀ i, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (g i) (deriv (g i) t) (Ici 0) t :=
    fun i t _ => ((contDiff_wallStrandPoint _ _ _).differentiable (by simp) t).hasDerivAt
      |>.hasDerivWithinAt
  rw [show WebPicture.wallStrands n b =
    oriented b (⋃ i, framedPoints (modelCurve (g i) fun _ => (0, 1)) (Ici 0)) from rfl,
    image_wallFrame_iUnion r φ hg (fun _ _ ht => ht) (uniqueDiffOn_Ici 0)]
  refine iUnion_congr fun i => ?_
  rw [← wallFrame_wallStrand hr hρ' (abs_strandPos_lt hρ i) (abs_strandPos_lt_one i).le b]
  have h := image_wallFrame_iUnion (ι := Unit) r id (g := fun _ => g i)
    (g' := fun _ => deriv (g i)) (fun _ => hg i) (fun _ _ ht => ht) (uniqueDiffOn_Ici 0) b
    (standardWallBox ρ)
  rw [iUnion_const, iUnion_const] at h
  refine Eq.trans ?_ h.symm
  have key : ∀ t : ℝ, φ (g i t) = g i t ∧ ∀ w : ModelVec, (w = deriv (g i) t ∨ w = (0, 1)) →
      fderiv ℝ φ (g i t) w = w := by
    intro t
    rcases strandPos_eq_zero_or i with h0 | h0
    · have hgi : g i = fun t => ((!₂[t, 0], 0) : ModelVec) := by
        funext t
        simp [g, h0, wallStrandPoint]
      have hd : HasDerivAt (fun t => ((!₂[t, 0], 0) : ModelVec)) (!₂[1, 0], 0) t := by
        refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
        refine (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm
          : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp_hasDerivAt t
          (?_ : HasDerivAt (fun t : ℝ => ![t, 0]) ![1, 0] t))
        rw [hasDerivAt_pi]
        intro j
        fin_cases j <;> simp [hasDerivAt_id', hasDerivAt_const]
      obtain ⟨h1, h2⟩ := hφ (g i t) (by simp [hgi]) (by simp [hgi])
      refine ⟨h1.trans (by simp [hgi]), fun w hw => ?_⟩
      rw [h2]
      rcases hw with rfl | rfl
      · rw [hgi, hd.deriv]
        simp
      · refine Prod.ext ?_ rfl
        ext j
        fin_cases j <;> simp
    · have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
      have hev : ∀ᶠ z in 𝓝 (g i t), φ z = z := by
        by_cases ht : t ∈ Icc (1 / 2 : ℝ) 2
        · have hgt : 1 / (4 * (n : ℝ)) < |(g i t).2| := by
            have hs : 1 / 2 ≤ Real.smoothTransition (5 / 2 - t) := by
              rw [← smoothTransition_half]
              exact Real.smoothTransition.monotone (by linarith [ht.2])
            simp only [g, wallStrandPoint, abs_mul,
              abs_of_nonneg (Real.smoothTransition.nonneg (5 / 2 - t))]
            calc 1 / (4 * (n : ℝ)) < 1 / n * (1 / 2) := by
                  rw [div_mul_div_comm, one_mul]
                  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
              _ ≤ _ := mul_le_mul h0 hs (by norm_num) (abs_nonneg _)
          filter_upwards [((continuous_abs.comp continuous_snd).continuousAt).eventually
            (eventually_gt_nhds hgt)] with z hz
          by_contra hne
          exact absurd (hfix z hne).2 (not_le.2 hz)
        · have h0' : Continuous fun z : ModelVec => z.1 0 :=
            (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_fst
          have ht' : (g i t).1 0 ∈ (Icc (1 / 2 : ℝ) 2)ᶜ := ht
          filter_upwards [h0'.continuousAt.preimage_mem_nhds
            (isClosed_Icc.isOpen_compl.mem_nhds ht')] with z hz
          by_contra hne
          exact hz (hfix z hne).1
      refine ⟨hev.self_of_nhds, fun w _ => ?_⟩
      have hev' : φ =ᶠ[𝓝 (g i t)] id := hev
      rw [hev'.fderiv_eq, fderiv_id]
      rfl
  refine framedSet_congr (fun t _ => by simp only [(key t).1, id]) fun t _ => ?_
  simp only [fderiv_id, ContinuousLinearMap.id_apply, (key t).2 _ (Or.inl rfl),
    (key t).2 _ (Or.inr rfl)]
  exact SameFrame.refl _ _

end Skein.SLnCounit

end
