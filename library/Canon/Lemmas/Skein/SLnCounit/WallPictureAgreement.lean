/-
The pictures of the relations at the wall agree outside the box.
-/
import Canon.Lemmas.Skein.SLnCounit.WallBox
import Canon.Lemmas.Skein.SLnCut.NearTurn
import Canon.Lemmas.Skein.SLnCut.VertexPictures

/-!
# Agreement of the wall pictures outside the box

Outside the box of the standard half-ball every picture of a relation at the wall consists of
straight lines at the height zero.  So the two pictures of each relation agree there.

## Main definitions

* `Skein.SLnCounit.outerLine`: a straight line beyond the box.

## Main results

* `Skein.SLnCounit.vertexNearWall_inter_outside`, `Skein.SLnCounit.capNearWall_inter_outside`,
  `Skein.SLnCounit.crossingAtWall_inter_outside`, `Skein.SLnCounit.capAtWall_inter_outside`:
  the agreement.
* `Skein.SLnCounit.wallPoint_mem_standardWallBox`, `Skein.SLnCounit.frontPoint_mem_standardWallBox`:
  the ends and the vertex are in the box.
-/

open Set Real Skein.WebPicture
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

variable {ρ : ℝ}

/-- The line `x₁ = a` at the height zero, beyond the box, with the velocity `s` away from the
wall and upward framing. -/
def outerLine (a s : ℝ) : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :=
  ⋃ u ∈ Ioi (11 / 4 : ℝ), upPairs (!₂[u, a], 0) (s • ((!₂[1, 0], 0) : ModelVec))

/-- A point in the ball outside the box is far from the wall, if it is not too high and not too
far to a side. -/
theorem lt_of_mem_outside {p : ModelVec} (h0 : 0 ≤ p.1 0) (h1 : |p.1 1| ≤ 6 / 5)
    (h2 : |p.2| ≤ ρ) (h : modelPoint p ∈ standardHalfBall \ standardWallBox ρ) :
    11 / 4 < p.1 0 := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj (coe_modelPoint h0)
  have hp := h.2
  simp only [standardWallBox, mem_ofPred_eq] at hp
  rw [e1, e2] at hp
  exact not_le.1 fun h3 => hp ⟨h2, h1, h3⟩

/-- **A curve which is straight beyond the box** is, outside the box, the straight line. -/
theorem iUnion_upPairs_inter_outside {g g' : ℝ → ModelVec} {K : Set ℝ} {a s : ℝ}
    (hbox : ∀ t ∈ K, 0 ≤ (g t).1 0 ∧ |(g t).1 1| ≤ 6 / 5 ∧ |(g t).2| ≤ ρ)
    (hline : ∀ t ∈ K, 11 / 4 < (g t).1 0 →
      g t = (!₂[(g t).1 0, a], 0) ∧ g' t = s • ((!₂[1, 0], 0) : ModelVec))
    (hsurj : ∀ u > (11 / 4 : ℝ), ∃ t ∈ K, (g t).1 0 = u) :
    (⋃ t ∈ K, upPairs (g t) (g' t)) ∩ pairsOver (standardHalfBall \ standardWallBox ρ) =
      outerLine a s ∩ pairsOver (standardHalfBall \ standardWallBox ρ) := by
  refine Set.ext fun x => and_congr_left fun hx => ?_
  simp only [outerLine, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hxt⟩
    obtain ⟨h0, h1, h2⟩ := hbox t ht
    have hp : modelPoint (g t) ∈ standardHalfBall \ standardWallBox ρ := by
      rw [← fst_of_mem_upPairs hxt]
      exact hx
    have hu := lt_of_mem_outside h0 h1 h2 hp
    obtain ⟨e, e'⟩ := hline t ht hu
    rw [e, e'] at hxt
    exact ⟨_, hu, hxt⟩
  · rintro ⟨u, hu, hxu⟩
    obtain ⟨t, ht, rfl⟩ := hsurj u hu
    obtain ⟨e, e'⟩ := hline t ht hu
    rw [← e, ← e'] at hxu
    exact ⟨t, ht, hxu⟩

/-- Outside the box a strand ending on the wall is a straight line. -/
theorem oriented_wallStrand_inter_outside (d : Bool) {a b h : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hh : |h| ≤ ρ) :
    oriented d (WebPicture.wallStrand a b h) ∩ pairsOver (standardHalfBall \ standardWallBox ρ) =
      outerLine b (bif d then 1 else -1) ∩ pairsOver (standardHalfBall \ standardWallBox ρ) := by
  have hev : ∀ t : ℝ, 11 / 4 < t →
      wallStrandPoint a b h =ᶠ[𝓝 t] fun t => ((!₂[t, b], 0) : ModelVec) := fun t ht =>
    (eventually_gt_nhds ht).mono fun u hu => by
      simp [wallStrandPoint, smoothTransition.one_of_one_le (show 1 ≤ u - 1 by linarith),
        smoothTransition.zero_of_nonpos (show 5 / 2 - u ≤ 0 by linarith)]
  have hd : ∀ t : ℝ, HasDerivAt (fun t => ((!₂[t, b], 0) : ModelVec)) (!₂[1, 0], 0) t :=
    fun t => by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        t (f := fun t : ℝ => ![t, b]) (f' := ![1, 0]) (hasDerivAt_pi.2 fun i => ?_)
      fin_cases i <;> simp [hasDerivAt_id', hasDerivAt_const]
  rw [oriented_wallStrand]
  refine iUnion_upPairs_inter_outside (fun t ht => ⟨ht, ?_, ?_⟩) (fun t ht hu => ⟨?_, ?_⟩)
    fun u hu => ⟨u, ?_, rfl⟩
  · show |a + (b - a) * smoothTransition (t - 1)| ≤ 6 / 5
    rw [abs_le] at *
    constructor <;>
      nlinarith [smoothTransition.nonneg (t - 1), smoothTransition.le_one (t - 1)]
  · show |h * smoothTransition (5 / 2 - t)| ≤ ρ
    rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)).trans hh
  · exact (hev t hu).self_of_nhds
  · rw [(hev t hu).deriv_eq, (hd t).deriv]
  · exact le_trans (by norm_num) (le_of_lt hu)

/-- Outside the box the legs of a vertex near the wall are straight lines. -/
theorem vertexNearWall_inter_outside (n : ℕ) (b : Bool) (hρ : ∀ i : Fin n, |strandPos n i| ≤ ρ) :
    vertexNearWall n b ∩ pairsOver (standardHalfBall \ standardWallBox ρ) =
      WebPicture.wallStrands n b ∩ pairsOver (standardHalfBall \ standardWallBox ρ) := by
  have hd : ∀ i, Differentiable ℝ (vertexPoint n i) := fun i =>
    (contDiff_vertexPoint n i).differentiable (by simp)
  have hpic : vertexNearWall n b = ⋃ i, ⋃ t ∈ Ici (1 : ℝ),
      upPairs (vertexPoint n i t) ((bif b then (1 : ℝ) else -1) • deriv (vertexPoint n i) t) := by
    ext x
    simp only [vertexNearWall, mem_oriented_iff,
      show ∀ i, halfCurve (fun t => t) (fun t => strandPos n i * fan (t - 1)) (fun _ => 0) =
        modelCurve (vertexPoint n i) fun _ => (0, 1) from fun i => rfl,
      fun i => framedPoints_modelCurve_up (g := vertexPoint n i) (g' := deriv (vertexPoint n i))
        (fun t _ => (hd i t).hasDerivAt.hasDerivWithinAt)
        (fun t ht => zero_le_one.trans (mem_Ici.1 ht)) (uniqueDiffOn_Ici 1),
      mem_iUnion, ← oriented_upPairs]
  have hw : WebPicture.wallStrands n b =
      ⋃ i, oriented b (WebPicture.wallStrand (strandPos n i) (strandPos n i) (strandPos n i)) := by
    ext x
    simp only [WebPicture.wallStrands, mem_oriented_iff, mem_iUnion]
  rw [hpic, hw, iUnion_inter, iUnion_inter]
  refine iUnion_congr fun i => ?_
  have habs := (abs_strandPos_lt_one i).le
  rw [oriented_wallStrand_inter_outside b habs habs (hρ i)]
  refine iUnion_upPairs_inter_outside (fun t ht => ⟨zero_le_one.trans (mem_Ici.1 ht), ?_, ?_⟩)
    (fun t ht hu => ⟨?_, ?_⟩) fun u hu => ⟨u, ?_, rfl⟩
  · show |strandPos n i * fan (t - 1)| ≤ 6 / 5
    obtain ⟨f0, f1⟩ := fan_mem (u := t - 1) (by linarith [mem_Ici.1 ht])
    rw [abs_mul, abs_of_nonneg f0]
    linarith [mul_le_of_le_one_right (abs_nonneg (strandPos n i)) f1]
  · show |(0 : ℝ)| ≤ ρ
    rw [abs_zero]
    exact (abs_nonneg _).trans (hρ i)
  · have ht2 : 11 / 4 < t := hu
    simp [vertexPoint, fan_of_one_le (show 1 ≤ t - 1 by linarith)]
  · have ht2 : 11 / 4 < t := hu
    have hev : vertexPoint n i =ᶠ[𝓝 t] wallStrandPoint (strandPos n i) (strandPos n i) 0 :=
      (eventually_gt_nhds ht2).mono fun s hs => by
        simp [vertexPoint, wallStrandPoint, fan_of_one_le (show 1 ≤ s - 1 by linarith)]
    have hd' : HasDerivAt (wallStrandPoint (strandPos n i) (strandPos n i) 0)
        ((!₂[1, 0], 0) : ModelVec) t := by
      have he : wallStrandPoint (strandPos n i) (strandPos n i) 0 =
          fun t => ((!₂[t, strandPos n i], 0) : ModelVec) := by
        funext s
        simp [wallStrandPoint]
      rw [he]
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        t (f := fun t : ℝ => ![t, strandPos n i]) (f' := ![1, 0]) (hasDerivAt_pi.2 fun j => ?_)
      fin_cases j <;> simp [hasDerivAt_id', hasDerivAt_const]
    rw [hev.deriv_eq, hd'.deriv]
  · exact mem_Ici.2 (le_trans (by norm_num) (le_of_lt hu))

/-- Outside the box the arc that turns back in front of the wall is two straight lines. -/
theorem capNearWall_inter_outside (b : Bool) (hρ : 1 / 2 ≤ ρ) :
    capNearWall b ∩ pairsOver (standardHalfBall \ standardWallBox ρ) =
      twoAtWall (!b) b ∩ pairsOver (standardHalfBall \ standardWallBox ρ) := by
  set σ : ℝ := bif b then 1 else -1 with hσ
  have hd : ∀ (c e t : ℝ), HasDerivAt (fun u => ((!₂[1 + e * u, c], 0) : ModelVec))
      (e • ((!₂[1, 0], 0) : ModelVec)) t := fun c e t => by
    have h : HasDerivAt (fun u : ℝ => ![1 + e * u, c]) ![e, 0] t := hasDerivAt_pi.2 fun i => by
      fin_cases i
      · exact (((hasDerivAt_id t).const_mul e).const_add 1).congr_deriv (by simp)
      · exact hasDerivAt_const t c
    have h' := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt
      |>.comp_hasDerivAt t h
    refine (h'.prodMk (hasDerivAt_const t (0 : ℝ))).congr_deriv
      (Prod.ext (PiLp.ext fun i => ?_) (by simp))
    fin_cases i <;> simp
  have hlt : ∀ t : ℝ, |t| ≤ 1 → WallTangle.turnProfile t ≤ 2 := fun t ht =>
    (WallTangle.turnProfile_mem (abs_le.1 ht)).2
  have hbox : ∀ t : ℝ, 0 ≤ (capNearPoint t).1 0 ∧ |(capNearPoint t).1 1| ≤ 6 / 5 ∧
      |(capNearPoint t).2| ≤ ρ := fun t => by
    refine ⟨zero_le_one.trans (WallTangle.one_le_turnProfile t), ?_, ?_⟩
    · show |smoothTransition ((t + 1) / 2) - 1 / 2| ≤ 6 / 5
      rw [abs_le]
      constructor <;> linarith [smoothTransition.nonneg ((t + 1) / 2),
        smoothTransition.le_one ((t + 1) / 2)]
    · show |(0 : ℝ)| ≤ ρ
      rw [abs_zero]
      linarith
  have hup : ∀ t, 1 < t → capNearPoint =ᶠ[𝓝 t] fun u => ((!₂[1 + 1 * u, 1 / 2], 0) : ModelVec) :=
    fun t ht => (eventually_gt_nhds ht).mono fun u hu => by
      simp only [capNearPoint, WallTangle.turnProfile_of_ge hu.le,
        smoothTransition.one_of_one_le (show 1 ≤ (u + 1) / 2 by linarith), one_mul]
      norm_num
  have hdown : ∀ t, t < -1 →
      capNearPoint =ᶠ[𝓝 t] fun u => ((!₂[1 + -1 * u, -1 / 2], 0) : ModelVec) :=
    fun t ht => (eventually_lt_nhds ht).mono fun u hu => by
      simp only [capNearPoint, WallTangle.turnProfile_of_le hu.le,
        smoothTransition.zero_of_nonpos (show (u + 1) / 2 ≤ 0 by linarith), neg_one_mul]
      norm_num [sub_eq_add_neg]
  have hsplit : capNearWall b =
      (⋃ t ∈ Iic (0 : ℝ), upPairs (capNearPoint t) (σ • deriv capNearPoint t)) ∪
        ⋃ t ∈ Ici (0 : ℝ), upPairs (capNearPoint t) (σ • deriv capNearPoint t) := by
    rw [oriented_capNearWall, ← biUnion_union, Iic_union_Ici, biUnion_univ]
  have hbig : ∀ t : ℝ, 11 / 4 < (capNearPoint t).1 0 → 1 < t ∨ t < -1 := fun t ht => by
    by_contra! hn
    have := hlt t (abs_le.2 ⟨hn.2, hn.1⟩)
    have e : (capNearPoint t).1 0 = WallTangle.turnProfile t := rfl
    linarith
  have h2 : |(1 / 2 : ℝ)| ≤ 1 ∧ |(-1 / 2 : ℝ)| ≤ 1 ∧ |(1 / 2 : ℝ)| ≤ ρ ∧ |(-1 / 2 : ℝ)| ≤ ρ := by
    norm_num
    exact hρ
  rw [hsplit, twoAtWall, union_inter_distrib_right, union_inter_distrib_right,
    oriented_wallStrand_inter_outside _ h2.2.1 h2.2.1 h2.2.2.2,
    oriented_wallStrand_inter_outside _ h2.1 h2.1 h2.2.2.1]
  congr 1
  · refine iUnion_upPairs_inter_outside (fun t _ => hbox t) (fun t ht hu => ?_) fun u hu => ?_
    · have ht1 : t < -1 := (hbig t hu).resolve_left (by linarith [mem_Iic.1 ht])
      have e : capNearPoint t = (!₂[1 + -1 * t, -1 / 2], 0) := (hdown t ht1).self_of_nhds
      refine ⟨by simp [e], ?_⟩
      rw [(hdown t ht1).deriv_eq, (hd _ _ t).deriv, smul_smul, hσ]
      congr 1
      cases b <;> simp
    · exact ⟨1 - u, mem_Iic.2 (by linarith),
        by simp [(hdown (1 - u) (by linarith)).self_of_nhds]⟩
  · refine iUnion_upPairs_inter_outside (fun t _ => hbox t) (fun t ht hu => ?_) fun u hu => ?_
    · have ht1 : 1 < t := (hbig t hu).resolve_right (by linarith [mem_Ici.1 ht])
      have e : capNearPoint t = (!₂[1 + 1 * t, 1 / 2], 0) := (hup t ht1).self_of_nhds
      refine ⟨by simp [e], ?_⟩
      rw [(hup t ht1).deriv_eq, (hd _ _ t).deriv, smul_smul, hσ, mul_one]
    · exact ⟨u - 1, mem_Ici.2 (by linarith),
        by simp [(hup (u - 1) (by linarith)).self_of_nhds]⟩

/-- Outside the box two strands that cross before the wall are two straight lines. -/
theorem crossingAtWall_inter_outside (b : Bool) (hρ : 1 / 2 ≤ ρ) :
    crossingAtWall b ∩ pairsOver (standardHalfBall \ standardWallBox ρ) =
      twoAtWall b b ∩ pairsOver (standardHalfBall \ standardWallBox ρ) := by
  have h2 : |(1 / 2 : ℝ)| ≤ 1 ∧ |(-1 / 2 : ℝ)| ≤ 1 ∧ |(1 / 2 : ℝ)| ≤ ρ ∧ |(-1 / 2 : ℝ)| ≤ ρ := by
    norm_num
    exact hρ
  have hor : crossingAtWall b = oriented b (WebPicture.wallStrand (1 / 2) (-1 / 2) (1 / 2)) ∪
      oriented b (WebPicture.wallStrand (-1 / 2) (1 / 2) (-1 / 2)) := by
    ext x
    simp only [crossingAtWall, mem_oriented_iff, mem_union]
  rw [hor, twoAtWall, union_inter_distrib_right, union_inter_distrib_right,
    oriented_wallStrand_inter_outside b h2.1 h2.2.1 h2.2.2.1,
    oriented_wallStrand_inter_outside b h2.2.1 h2.1 h2.2.2.2,
    oriented_wallStrand_inter_outside b h2.2.1 h2.2.1 h2.2.2.2,
    oriented_wallStrand_inter_outside b h2.1 h2.1 h2.2.2.1]

/-- The trivial arc at the wall is inside the box. -/
theorem capAtWall_inter_outside (b : Bool) (hρ : 1 / 2 ≤ ρ) :
    capAtWall b ∩ pairsOver (standardHalfBall \ standardWallBox ρ) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x ⟨hx, hxO⟩ => hxO.2 ?_
  rw [capAtWall, mem_oriented_iff] at hx
  obtain ⟨t, ht, e⟩ : ∃ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      x.1 = (halfPoint (1 / 4 - t ^ 2) t, t) := by
    cases b <;> simp only [cond_true, cond_false, framedPoints, mem_ofPred_eq] at hx
    all_goals
      obtain ⟨t, ht, a, a', c, -, -, h⟩ := hx
      exact ⟨t, ht, by simpa [halfCurve] using congrArg (fun y => y.1) h⟩
  have h0 : 0 ≤ 1 / 4 - t ^ 2 := by nlinarith [ht.1, ht.2]
  simp only [standardWallBox, mem_ofPred_eq, e, coe_halfPoint h0]
  refine ⟨abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simp only [Matrix.cons_val_zero]
    nlinarith

/-- An end on the wall is in the box. -/
theorem wallPoint_mem_standardWallBox {a : ℝ} (ha : |a| ≤ ρ) (ha' : |a| ≤ 6 / 5) :
    wallPoint a ∈ standardWallBox ρ := by
  simp [standardWallBox, wallPoint, coe_halfPoint le_rfl, ha, ha']
  norm_num

/-- The vertex in front of the wall is in the box. -/
theorem frontPoint_mem_standardWallBox (hρ : 0 ≤ ρ) :
    (halfPoint 1 0, (0 : ℝ)) ∈ standardWallBox ρ := by
  simp [standardWallBox, coe_halfPoint zero_le_one, hρ]
  norm_num

end Skein.SLnCounit

end
