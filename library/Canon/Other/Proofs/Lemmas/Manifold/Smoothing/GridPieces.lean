import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ConeCoordinates
import Canon.Other.Proofs.Lemmas.Topology.StarShapedBody
import Mathlib.Order.Interval.Finset.Basic

/-!
# The pieces of space cut along a grid of walls

The plane is cut into the closed discs of radius `3/2` about the points `(-3/2, 0) + 5ℤ²` and the
dual squares with these discs removed. Over the interval `[-4, 4]` they give prisms which, with the
ends
`4 ≤ |x₀|`, fill space: star-shaped, locally finite, with disjoint interiors, each vertical line
through the frontier of a prism reaching the ends within it.

## Main definitions

* `Canon.Smoothing.gridCentre`, `Canon.Smoothing.gridMiddle`: the centres of discs and squares.
* `Canon.Smoothing.gridFace`, `Canon.Smoothing.gridPiece`: the plane pieces and the prisms.
-/

noncomputable section

open Set Filter Metric Topology

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The centres of the discs: the lattice `5ℤ²` moved by `(-3/2, 0)`, so that the axis of space lies
on the wall about the centre of index zero. -/
def gridCentre (k : Fin 2 → ℤ) : E2 :=
  !₂[-3 / 2, 0] + WithLp.toLp 2 fun i => 5 * (k i : ℝ)

/-- The middle of the square spanned by four neighbouring centres. -/
def gridMiddle (k : Fin 2 → ℤ) : E2 :=
  gridCentre k + !₂[5 / 2, 5 / 2]

/-- The pieces of the plane: discs about the centres and squares with the discs removed. -/
def gridFace : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ) → Set E2 :=
  Sum.elim (fun k => closedBall (gridCentre k) (3 / 2)) fun k =>
    {y | (∀ i, |y i - gridMiddle k i| ≤ 5 / 2) ∧ ∀ l, 3 / 2 ≤ ‖y - gridCentre l‖}

/-- The middle points of the pieces of the plane. -/
def gridFaceCentre : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ) → E2 :=
  Sum.elim (gridCentre) (gridMiddle)

/-- The pieces of space: the prisms over `[-4, 4]` on the pieces of the plane. -/
def gridPiece (i : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)) : Set E3 :=
  {x | |x 0| ≤ 4 ∧ Cone.planeProj x ∈ gridFace i}

/-- The middle points of the pieces of space. -/
def gridPieceCentre (i : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)) : E3 :=
  Cone.join (0, gridFaceCentre i)

theorem gridCentre_apply (k : Fin 2 → ℤ) (i : Fin 2) :
    gridCentre k i = ![-3 / 2, 0] i + 5 * (k i : ℝ) := by
  fin_cases i <;> simp [gridCentre]

theorem gridMiddle_apply (k : Fin 2 → ℤ) (i : Fin 2) :
    gridMiddle k i = gridCentre k i + 5 / 2 := by
  fin_cases i <;> simp [gridMiddle]

theorem abs_apply_le_norm (y : E2) (i : Fin 2) : |y i| ≤ ‖y‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le y i

theorem norm_sq_eq_sum_two (y : E2) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- In a square it is enough to keep off the discs about the four corners. -/
theorem le_norm_sub_gridCentre {k : Fin 2 → ℤ} {y : E2} (hy : ∀ i, |y i - gridMiddle k i| ≤ 5 / 2)
    {r : ℝ} (hr : r ≤ 5) (h : ∀ a ∈ Fintype.piFinset fun _ : Fin 2 => ({0, 1} : Finset ℤ),
      r ≤ ‖y - gridCentre (k + a)‖) (l : Fin 2 → ℤ) :
    r ≤ ‖y - gridCentre l‖ := by
  by_cases hl : ∀ i, l i = k i ∨ l i = k i + 1
  · simpa using h (l - k) (Fintype.mem_piFinset.2 fun i => by
      rcases hl i with e | e <;> simp [e])
  · push Not at hl
    obtain ⟨i, h0, h1⟩ := hl
    refine hr.trans (le_trans ?_ (abs_apply_le_norm (y - gridCentre l) i))
    have hi := abs_le.1 (hy i)
    rw [gridMiddle_apply, gridCentre_apply] at hi
    rw [PiLp.sub_apply, gridCentre_apply]
    rcases lt_or_gt_of_ne h0 with e | e
    · have : (l i : ℝ) + 1 ≤ k i := by exact_mod_cast e
      exact le_abs.2 (Or.inl (by linarith [hi.1]))
    · have : (k i : ℝ) + 2 ≤ l i := by exact_mod_cast (show k i + 2 ≤ l i by omega)
      exact le_abs.2 (Or.inr (by linarith [hi.2]))

theorem isClosed_gridFace (i : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)) : IsClosed (gridFace i) := by
  rcases i with k | k
  · exact isClosed_closedBall
  · simp only [gridFace, Sum.elim_inr, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le
      (((PiLp.continuous_apply 2 _ i).sub continuous_const).abs) continuous_const).inter
      (isClosed_iInter fun l => isClosed_le continuous_const
        (continuous_id.sub continuous_const).norm)

/-- Each piece of the plane lies in a fixed disc about its centre of index. -/
theorem gridFace_subset_closedBall (i : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)) :
    gridFace i ⊆ closedBall (gridCentre (Sum.elim id id i)) 10 := by
  rcases i with k | k
  · exact closedBall_subset_closedBall (by norm_num)
  · rintro y ⟨hy, -⟩
    rw [mem_closedBall, dist_eq_norm]
    have h := norm_sq_eq_sum_two (y - gridCentre k)
    have hb : ∀ i, (y - gridCentre k) i ∈ Icc (0 : ℝ) 5 := fun i => by
      have h := abs_le.1 (hy i)
      rw [gridMiddle_apply] at h
      simp only [PiLp.sub_apply, mem_Icc]
      constructor <;> linarith [h.1, h.2]
    change ‖y - gridCentre k‖ ≤ 10
    nlinarith [hb 0, hb 1, (hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2,
      norm_nonneg (y - gridCentre k)]

theorem locallyFinite_gridFace : LocallyFinite (gridFace) := by
  intro y
  refine ⟨ball y 1, ball_mem_nhds y one_pos, ?_⟩
  have hfin : {k : Fin 2 → ℤ | ‖y - gridCentre k‖ ≤ 11}.Finite := by
    refine (Set.Finite.pi fun i => Set.finite_Icc ⌊(y i - ![-3 / 2, 0] i - 11) / 5⌋
      ⌈(y i - ![-3 / 2, 0] i + 11) / 5⌉).subset fun k hk i _ => ?_
    have h := abs_le.1 ((abs_apply_le_norm (y - gridCentre k) i).trans hk)
    simp only [PiLp.sub_apply, gridCentre_apply] at h
    refine ⟨Int.floor_le_iff.2 ?_, Int.le_ceil_iff.2 ?_⟩ <;> linarith [h.1, h.2]
  refine ((hfin.image Sum.inl).union (hfin.image Sum.inr)).subset ?_
  rintro i ⟨z, hz, hzy⟩
  have hd : ‖y - gridCentre (Sum.elim id id i)‖ ≤ 11 := by
    have h₁ := gridFace_subset_closedBall i hz
    rw [mem_closedBall, dist_eq_norm] at h₁
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hzy
    have := norm_sub_le_norm_sub_add_norm_sub y z (gridCentre (Sum.elim id id i))
    linarith
  rcases i with k | k
  · exact Or.inl ⟨k, hd, rfl⟩
  · exact Or.inr ⟨k, hd, rfl⟩

/-- The pieces of the plane cover it. -/
theorem iUnion_gridFace : ⋃ i, gridFace i = univ := by
  refine eq_univ_of_forall fun y => mem_iUnion.2 ?_
  by_cases h : ∃ l, ‖y - gridCentre l‖ ≤ 3 / 2
  · obtain ⟨l, hl⟩ := h
    exact ⟨.inl l, by rwa [gridFace, Sum.elim_inl, mem_closedBall, dist_eq_norm]⟩
  · push Not at h
    refine ⟨.inr fun i => ⌊(y i - ![-3 / 2, 0] i) / 5⌋, fun i => ?_, fun l => (h l).le⟩
    rw [gridMiddle_apply, gridCentre_apply, abs_le]
    have h₁ := Int.floor_le ((y i - ![-3 / 2, 0] i) / 5)
    have h₂ := Int.lt_floor_add_one ((y i - ![-3 / 2, 0] i) / 5)
    constructor <;> linarith

/-- Moving a point of the square towards its middle keeps it strictly off a corner disc. -/
theorem lt_sq_dist_corner {s u v d e : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hd : d = 5 / 2 ∨ d = -(5 / 2))
    (he : e = 5 / 2 ∨ e = -(5 / 2)) (hu : |u| ≤ 5 / 2) (hv : |v| ≤ 5 / 2)
    (h : 9 / 4 ≤ (u - d) ^ 2 + (v - e) ^ 2) : 9 / 4 < (s * u - d) ^ 2 + (s * v - e) ^ 2 := by
  have key : ∀ u v : ℝ, u ≤ 5 / 2 → v ≤ 5 / 2 → 9 / 4 ≤ (u - 5 / 2) ^ 2 + (v - 5 / 2) ^ 2 →
      9 / 4 < (s * u - 5 / 2) ^ 2 + (s * v - 5 / 2) ^ 2 := by
    intro u v hu hv h
    have h1 : 0 < 1 - s := sub_pos.2 hs.2
    rcases lt_or_ge u 0 with hu0 | hu0
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.1 hu0.le, sq_nonneg (s * v - 5 / 2)]
    rcases lt_or_ge v 0 with hv0 | hv0
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.1 hv0.le, sq_nonneg (s * u - 5 / 2)]
    have hU : 0 ≤ 5 - (1 + s) * u := by nlinarith [hs.1, hs.2]
    have hV : 0 ≤ 5 - (1 + s) * v := by nlinarith [hs.1, hs.2]
    have hid : (s * u - 5 / 2) ^ 2 + (s * v - 5 / 2) ^ 2 = (u - 5 / 2) ^ 2 + (v - 5 / 2) ^ 2 +
        (1 - s) * (u * (5 - (1 + s) * u) + v * (5 - (1 + s) * v)) := by ring
    rcases hu0.eq_or_lt with rfl | hu0'
    · rcases hv0.eq_or_lt with rfl | hv0'
      · norm_num
      · nlinarith [mul_pos h1 (mul_pos hv0' (show 0 < 5 - (1 + s) * v by nlinarith [hs.2]))]
    · nlinarith [mul_pos h1 (mul_pos hu0' (show 0 < 5 - (1 + s) * u by nlinarith [hs.2])),
        mul_nonneg h1.le (mul_nonneg hv0 hV)]
  have hu' := abs_le.1 hu
  have hv' := abs_le.1 hv
  rcases hd with rfl | rfl <;> rcases he with rfl | rfl
  · exact key u v hu'.2 hv'.2 h
  · nlinarith [key u (-v) hu'.2 (by linarith) (by nlinarith)]
  · nlinarith [key (-u) v (by linarith) hv'.2 (by nlinarith)]
  · nlinarith [key (-u) (-v) (by linarith) (by linarith) (by nlinarith)]

/-- The pieces of the plane are star-shaped about their middles. -/
theorem lineMap_mem_interior_gridFace {i : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)} {y : E2} (hy : y ∈ gridFace i)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    gridFaceCentre i + s • (y - gridFaceCentre i) ∈ interior (gridFace i) := by
  rcases i with k | k
  · refine ball_subset_interior_closedBall ?_
    rw [gridFace, Sum.elim_inl, mem_closedBall, dist_eq_norm] at hy
    rw [gridFaceCentre, Sum.elim_inl, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs.1]
    nlinarith [norm_nonneg (y - gridCentre k), hs.1, hs.2]
  · obtain ⟨hy, hoff⟩ := hy
    set m := gridMiddle k with hm
    set S := Fintype.piFinset fun _ : Fin 2 => ({0, 1} : Finset ℤ)
    let W : Set E2 := {z | (∀ i, |z i - m i| < 5 / 2) ∧
      ∀ a ∈ S, 3 / 2 < ‖z - gridCentre (k + a)‖}
    have hWo : IsOpen W := by
      simp only [W, ofPred_and, ofPred_forall]
      exact (isOpen_iInter_of_finite fun i => isOpen_lt
        (((PiLp.continuous_apply 2 _ i).sub continuous_const).abs) continuous_const).inter
        (isOpen_biInter_finset fun a _ =>
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
    have hW : W ⊆ gridFace (.inr k) := fun z hz => ⟨fun i => (hz.1 i).le,
      le_norm_sub_gridCentre (fun i => (hz.1 i).le) (by norm_num) fun a ha => (hz.2 a ha).le⟩
    refine interior_maximal hW hWo ⟨fun i => ?_, fun a ha => ?_⟩
    · rw [gridFaceCentre, Sum.elim_inr, ← hm, PiLp.add_apply, add_sub_cancel_left, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs.1]
      nlinarith [hy i, abs_nonneg (y i - m i), hs.1, hs.2]
    · set p := gridCentre (k + a) with hpdef
      set z := gridFaceCentre (.inr k) + s • (y - gridFaceCentre (.inr k)) with hzdef
      -- the corner seen from the middle
      have hp : ∀ i, p i = m i + (5 * (a i : ℝ) - 5 / 2) := fun i => by
        rw [hpdef, hm, gridMiddle_apply, gridCentre_apply, gridCentre_apply, Pi.add_apply,
          Int.cast_add]
        ring
      have hz : ∀ i, (z - p) i = s * (y i - m i) - (5 * (a i : ℝ) - 5 / 2) := fun i => by
        rw [hzdef, gridFaceCentre, Sum.elim_inr, ← hm, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hp i]
        ring
      have hsq : (9 / 4 : ℝ) ≤ ‖y - p‖ ^ 2 := by
        nlinarith [hoff (k + a), norm_nonneg (y - p)]
      rw [norm_sq_eq_sum_two, PiLp.sub_apply, PiLp.sub_apply, hp 0, hp 1] at hsq
      suffices h : (9 / 4 : ℝ) < ‖z - p‖ ^ 2 by nlinarith [norm_nonneg (z - p)]
      rw [norm_sq_eq_sum_two, hz 0, hz 1]
      rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub] at hsq
      have hd : ∀ i, 5 * (a i : ℝ) - 5 / 2 = 5 / 2 ∨ 5 * (a i : ℝ) - 5 / 2 = -(5 / 2) := fun i => by
        have := Fintype.mem_piFinset.1 ha i
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with e | e <;> rw [e] <;> norm_num
      exact lt_sq_dist_corner hs (hd 0) (hd 1) (hy 0) (hy 1) hsq

theorem gridFaceCentre_mem (i : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)) : gridFaceCentre i ∈ gridFace i := by
  rcases i with k | k
  · exact mem_closedBall_self (by norm_num)
  · have h0 : ∀ i, |gridMiddle k i - gridMiddle k i| ≤ 5 / 2 := fun i => by norm_num
    refine ⟨h0, le_norm_sub_gridCentre h0 (by norm_num) fun a ha => ?_⟩
    refine le_trans ?_ (abs_apply_le_norm _ 0)
    have := Fintype.mem_piFinset.1 ha 0
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rw [PiLp.sub_apply, gridMiddle_apply,
      gridCentre_apply, gridCentre_apply, Pi.add_apply, Int.cast_add]
    rw [le_abs]
    rcases this with e | e <;> rw [e]
    · exact Or.inl (by push_cast; linarith)
    · exact Or.inr (by push_cast; linarith)

theorem gridFaceCentre_mem_interior (i : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)) :
    gridFaceCentre i ∈ interior (gridFace i) := by
  simpa using lineMap_mem_interior_gridFace (gridFaceCentre_mem i) ⟨le_rfl, zero_lt_one⟩

/-- Interior points of a square lie strictly inside it and off the closed discs. -/
theorem mem_interior_gridFace_inr {k : Fin 2 → ℤ} {y : E2}
    (hy : y ∈ interior (gridFace (.inr k))) (i : Fin 2) :
    |y i - gridMiddle k i| < 5 / 2 := by
  have hnhds := mem_interior_iff_mem_nhds.1 hy
  have hne : (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ) ≠ 0 := fun h => by
    simpa using DFunLike.congr_fun h (EuclideanSpace.single i (1 : ℝ))
  obtain ⟨z, hz, hlt⟩ := exists_apply_lt_of_mem_nhds hne hnhds
  obtain ⟨w, hw, hgt⟩ := exists_apply_lt_of_mem_nhds (neg_ne_zero.2 hne) hnhds
  have h₁ := abs_le.1 (hz.1 i)
  have h₂ := abs_le.1 (hw.1 i)
  simp only [_root_.neg_apply, neg_lt_neg_iff] at hgt
  simp only [EuclideanSpace.proj, PiLp.proj_apply] at hlt hgt
  rw [abs_lt]
  constructor <;> linarith [h₁.2, h₂.1]

theorem disjoint_interior_gridFace :
    Pairwise fun i j => Disjoint (interior (gridFace i)) (interior (gridFace j)) := by
  have hball : ∀ k, interior (gridFace (.inl k)) = ball (gridCentre k) (3 / 2) := fun k =>
    interior_closedBall _ (by norm_num)
  have hmix : ∀ k l, Disjoint (interior (gridFace (.inl k))) (interior (gridFace (.inr l))) :=
    fun k l => disjoint_left.2 fun y hy hy' => by
      rw [hball, mem_ball, dist_eq_norm] at hy
      exact hy.not_ge ((interior_subset hy' : y ∈ gridFace (.inr l)).2 k)
  have hcast : ∀ a b : ℤ, |5 * (a : ℝ) - 5 * b| < 5 → a = b := fun a b h => by
    have h' : |((a - b : ℤ) : ℝ)| < ((1 : ℤ) : ℝ) := by
      rw [← mul_sub, abs_mul] at h
      push_cast
      norm_num at h
      linarith
    rw [← Int.cast_abs, Int.cast_lt, abs_lt] at h'
    omega
  rintro (k | k) (l | l) hne
  · refine disjoint_left.2 fun y hy hy' => hne ?_
    rw [hball, mem_ball, dist_eq_norm] at hy hy'
    have h : ∀ i, k i = l i := fun i => hcast _ _ <| by
      have h₁ := (abs_apply_le_norm (y - gridCentre k) i).trans_lt hy
      have h₂ := (abs_apply_le_norm (y - gridCentre l) i).trans_lt hy'
      simp only [PiLp.sub_apply, gridCentre_apply, abs_lt] at h₁ h₂
      rw [abs_lt]
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    exact congrArg Sum.inl (funext h)
  · exact hmix k l
  · exact (hmix l k).symm
  · refine disjoint_left.2 fun y hy hy' => hne ?_
    have h : ∀ i, k i = l i := fun i => hcast _ _ <| by
      have h₁ := mem_interior_gridFace_inr hy i
      have h₂ := mem_interior_gridFace_inr hy' i
      simp only [gridMiddle_apply, gridCentre_apply, abs_lt] at h₁ h₂
      rw [abs_lt]
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    exact congrArg Sum.inr (funext h)

/-! ### The prisms -/

theorem interior_gridPiece (i : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)) :
    interior (gridPiece i) = {x | |x 0| < 4 ∧ Cone.planeProj x ∈ interior (gridFace i)} := by
  have hop : IsOpen {x : E3 | |x 0| < 4 ∧ Cone.planeProj x ∈ interior (gridFace i)} :=
    (isOpen_lt (PiLp.continuous_apply 2 _ 0).abs continuous_const).inter
      (isOpen_interior.preimage Cone.planeProj.continuous)
  refine Subset.antisymm (fun x hx => ?_) (interior_maximal
    (fun x (hx : |x 0| < 4 ∧ Cone.planeProj x ∈ interior (gridFace i)) =>
      ⟨hx.1.le, interior_subset hx.2⟩) hop)
  have hnhds := mem_interior_iff_mem_nhds.1 hx
  have hne : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ) ≠ 0 := fun h => by
    simpa using DFunLike.congr_fun h (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  obtain ⟨z, hz, hlt⟩ := exists_apply_lt_of_mem_nhds hne hnhds
  obtain ⟨w, hw, hgt⟩ := exists_apply_lt_of_mem_nhds (neg_ne_zero.2 hne) hnhds
  simp only [_root_.neg_apply, neg_lt_neg_iff] at hgt
  simp only [EuclideanSpace.proj, PiLp.proj_apply] at hlt hgt
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, ?_⟩
  · linarith [(abs_le.1 hw.1).1]
  · linarith [(abs_le.1 hz.1).2]
  · have hc : Continuous fun y : E2 => Cone.join (x 0, y) := by fun_prop
    rw [mem_interior_iff_mem_nhds]
    refine mem_of_superset (hc.continuousAt.preimage_mem_nhds
      (Cone.join_planeProj x ▸ hnhds)) fun y hy => ?_
    have h := (mem_preimage.1 hy).2
    rwa [Cone.planeProj_join] at h

theorem isClosed_gridPiece (i : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)) : IsClosed (gridPiece i) :=
  (isClosed_le (PiLp.continuous_apply 2 _ 0).abs continuous_const).inter
    ((isClosed_gridFace i).preimage Cone.planeProj.continuous)

theorem isCompact_gridPiece (i : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)) : IsCompact (gridPiece i) := by
  refine (((isCompact_Icc (a := (-4 : ℝ)) (b := 4)).prod (isCompact_closedBall
    (gridCentre (Sum.elim id id i)) 10)).image Cone.join.continuous).of_isClosed_subset
    (isClosed_gridPiece i) fun x hx => ?_
  exact ⟨(x 0, Cone.planeProj x), ⟨abs_le.1 hx.1, gridFace_subset_closedBall i hx.2⟩,
    Cone.join_planeProj x⟩

theorem gridPieceCentre_mem_interior (i : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)) :
    gridPieceCentre i ∈ interior (gridPiece i) := by
  rw [interior_gridPiece]
  refine ⟨by simp [gridPieceCentre, Cone.join_apply], ?_⟩
  rw [gridPieceCentre, Cone.planeProj_join]
  exact gridFaceCentre_mem_interior i

theorem lineMap_mem_interior_gridPiece (i : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)) :
    ∀ x ∈ gridPiece i, ∀ s ∈ Ico (0 : ℝ) 1,
      gridPieceCentre i + s • (x - gridPieceCentre i) ∈ interior (gridPiece i) := by
  intro x hx s hs
  rw [interior_gridPiece]
  refine ⟨?_, ?_⟩
  · simp [gridPieceCentre, Cone.join_apply, abs_mul, abs_of_nonneg hs.1]
    nlinarith [hx.1, abs_nonneg (x 0), hs.1, hs.2]
  · rw [map_add, map_smul, map_sub, gridPieceCentre, Cone.planeProj_join]
    exact lineMap_mem_interior_gridFace hx.2 hs

theorem locallyFinite_gridPiece : LocallyFinite (gridPiece) :=
  ((locallyFinite_gridFace).preimage_continuous Cone.planeProj.continuous).subset
    fun _ _ hx => hx.2

theorem disjoint_interior_gridPiece :
    Pairwise fun i j => Disjoint (interior (gridPiece i)) (interior (gridPiece j)) :=
  fun i j hij => disjoint_left.2 fun x hx hx' => by
    rw [interior_gridPiece] at hx hx'
    exact (disjoint_interior_gridFace hij).le_bot ⟨hx.2, hx'.2⟩

theorem iUnion_gridPiece_union : (⋃ i, gridPiece i) ∪ {x | 4 ≤ |x 0|} = univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases le_total 4 |x 0| with h | h
  · exact Or.inr h
  · obtain ⟨i, hi⟩ := mem_iUnion.1 ((iUnion_gridFace).ge (mem_univ (Cone.planeProj x)))
    exact Or.inl (mem_iUnion.2 ⟨i, h, hi⟩)

/-- The frontier of a prism is made of its two ends and the prism over the frontier of its base. -/
theorem mem_frontier_gridPiece {i : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)} {x : E3} :
    x ∈ frontier (gridPiece i) ↔ x ∈ gridPiece i ∧
      (|x 0| = 4 ∨ Cone.planeProj x ∈ frontier (gridFace i)) := by
  rw [(isClosed_gridPiece i).frontier_eq, interior_gridPiece,
    (isClosed_gridFace i).frontier_eq]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, or_iff_not_imp_left.2 fun h4 => ⟨hx.2, fun hi => h ⟨hx.1.lt_of_ne h4, hi⟩⟩⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun h' => h.elim (fun h4 => h'.1.ne h4) fun hf => hf.2 h'.2⟩

/-- Side frontier points lie on a disc or on a side of their square. -/
theorem frontier_gridFace_subset (i : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)) :
    frontier (gridFace i) ⊆ {y | (∃ k, ‖y - gridCentre k‖ = 3 / 2) ∨
      (∃ (j : Fin 2) (n : ℤ), y j = ![-3 / 2, 0] j + 5 * n) ∧ ∀ k, 3 / 2 ≤ ‖y - gridCentre k‖} := by
  rcases i with k | k
  · rw [gridFace, Sum.elim_inl, frontier_closedBall _ (by norm_num)]
    exact fun y hy => Or.inl ⟨k, by rwa [mem_sphere, dist_eq_norm] at hy⟩
  · rintro y ⟨hy, hyi⟩
    rw [(isClosed_gridFace _).closure_eq] at hy
    by_cases hd : ∃ l, ‖y - gridCentre l‖ = 3 / 2
    · exact Or.inl hd
    push Not at hd
    refine Or.inr ⟨?_, hy.2⟩
    by_contra hside
    push Not at hside
    refine hyi ?_
    have hin : ∀ j, |y j - gridMiddle k j| < 5 / 2 := fun j => by
      refine (hy.1 j).lt_of_ne fun h => ?_
      rw [gridMiddle_apply, gridCentre_apply] at h
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 5 / 2) |>.1 h with h | h
      · exact hside j (k j + 1) (by push_cast; linarith)
      · exact hside j (k j) (by linarith)
    rw [mem_interior_iff_mem_nhds]
    have hev : ∀ᶠ z in 𝓝 y, (∀ j, |z j - gridMiddle k j| < 5 / 2) ∧
        ∀ a ∈ Fintype.piFinset fun _ : Fin 2 => ({0, 1} : Finset ℤ),
          3 / 2 < ‖z - gridCentre (k + a)‖ := by
      refine (eventually_all.2 fun j => ?_).and ((Finset.eventually_all _).2 fun a _ => ?_)
      · exact ((PiLp.continuous_apply 2 _ j).sub continuous_const).abs.continuousAt.eventually_lt
          continuousAt_const (hin j)
      · exact continuousAt_const.eventually_lt
          (continuous_id.sub continuous_const).norm.continuousAt ((hy.2 _).lt_of_ne (hd _).symm)
    exact hev.mono fun z hz => ⟨fun j => (hz.1 j).le, le_norm_sub_gridCentre
      (fun j => (hz.1 j).le) (by norm_num) fun a ha => (hz.2 a ha).le⟩

/-- The frontiers of the prisms lie on the ends, the walls and the rectangles over the lines of the
grid outside the discs. -/
theorem frontier_gridPiece_subset (i : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)) :
    frontier (gridPiece i) ⊆ {x | |x 0| = 4} ∪
      {x | |x 0| ≤ 4 ∧ ∃ k, ‖Cone.planeProj x - gridCentre k‖ = 3 / 2} ∪
      {x | |x 0| ≤ 4 ∧ (∃ (j : Fin 2) (n : ℤ), Cone.planeProj x j = ![-3 / 2, 0] j + 5 * n) ∧
        ∀ k, 3 / 2 ≤ ‖Cone.planeProj x - gridCentre k‖} := by
  intro x hx
  obtain ⟨hxi, h4 | hside⟩ := mem_frontier_gridPiece.1 hx
  · exact Or.inl (Or.inl h4)
  · rcases frontier_gridFace_subset i hside with h | h
    · exact Or.inl (Or.inr ⟨hxi.1, h⟩)
    · exact Or.inr ⟨hxi.1, h⟩

/-- The walls lie on the frontiers of the prisms over the discs. -/
theorem mem_frontier_gridPiece_of_norm_eq {k : Fin 2 → ℤ} {x : E3} (hx : |x 0| ≤ 4)
    (h : ‖Cone.planeProj x - gridCentre k‖ = 3 / 2) : x ∈ frontier (gridPiece (.inl k)) :=
  mem_frontier_gridPiece.2 ⟨⟨hx, by
    rw [gridFace, Sum.elim_inl, mem_closedBall, dist_eq_norm, h]⟩, Or.inr (by
    rw [gridFace, Sum.elim_inl, frontier_closedBall _ (by norm_num), mem_sphere, dist_eq_norm, h])⟩

/-- The axis lies on the wall about the centre of index zero. -/
theorem norm_gridCentre_zero : ‖gridCentre 0‖ = 3 / 2 := by
  have h := norm_sq_eq_sum_two (gridCentre 0)
  rw [gridCentre_apply, gridCentre_apply] at h
  norm_num at h
  nlinarith [norm_nonneg (gridCentre 0)]

/-- From a frontier point of a prism off another prism a vertical segment leads to the ends within
that frontier and off the other one. -/
theorem exists_reach_gridPiece (i j : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)) :
    ∀ x ∈ frontier (gridPiece j), x ∉ gridPiece i → ∃ T,
      T ⊆ ((⋃ k, frontier (gridPiece k)) ∪ {x | 4 ≤ |x 0|}) \ frontier (gridPiece i) ∧
        IsPreconnected T ∧ x ∈ T ∧ (T ∩ {x | 4 ≤ |x 0|}).Nonempty := by
  intro x hx hxi
  obtain ⟨hxj, hcase⟩ := (mem_frontier_gridPiece).1 hx
  rcases hcase with h4 | hside
  · exact ⟨{x}, singleton_subset_iff.2 ⟨Or.inr h4.ge,
      fun h => hxi ((isClosed_gridPiece i).frontier_subset h)⟩, isPreconnected_singleton, rfl,
      x, rfl, h4.ge⟩
  refine ⟨(fun t : ℝ => Cone.join (t, Cone.planeProj x)) '' Icc (-4) 4, ?_,
    isPreconnected_Icc.image _ (by fun_prop), ⟨x 0, abs_le.1 hxj.1, Cone.join_planeProj x⟩,
    _, ⟨4, ⟨by norm_num, le_rfl⟩, rfl⟩, by simp [Cone.join_apply]⟩
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨Or.inl (mem_iUnion.2 ⟨j, (mem_frontier_gridPiece).2 ⟨⟨?_, ?_⟩, Or.inr ?_⟩⟩), ?_⟩
  · simpa [Cone.join_apply] using abs_le.2 ht
  · rw [Cone.planeProj_join]; exact hxj.2
  · rw [Cone.planeProj_join]; exact hside
  · intro h
    have := ((isClosed_gridPiece i).frontier_subset h).2
    rw [Cone.planeProj_join] at this
    exact hxi ⟨hxj.1, this⟩

/-- The top of the middle line lies on the frontier of a prism. -/
theorem join_four_mem_frontier_gridPiece (i : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)) :
    Cone.join (4, gridFaceCentre i) ∈ frontier (gridPiece i) :=
  (mem_frontier_gridPiece).2 ⟨⟨by simp [Cone.join_apply], by
    rw [Cone.planeProj_join]; exact gridFaceCentre_mem i⟩, Or.inl (by simp [Cone.join_apply])⟩

end Canon.Smoothing

end
