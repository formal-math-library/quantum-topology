/-
A short edge with its new leaf, in the coordinates of the leaf.
-/
import Canon.Bridge.Proofs.Clasper.Model.BackModel
import Canon.Lemmas.Links5.Proofs.CutEdge.Embedding
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SplitPieces

/-!
# A short edge with its new leaf

When the edge of a graph clasper is cut, the box of a short edge and the box of its new leaf lie in
one space.  The maps back to the two boxes make up one embedding `Links5.CutEdge.shortMap` of space,
in the coordinates `(u, v, h)` of the star chart of the leaf.

## Main results

* `Links5.CutEdge.isPosEmbedding_edgeFlat`, `Links5.CutEdge.isPosEmbedding_shortMap`
* `Links5.CutEdge.exists_shortMap_eq`: the points of the boxes that it reaches.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Links5.CutEdge

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (Constituent leafPlace)
open Canon.ClaspModel (clamp)
open Clasper.ModelBridge

/-! ### The band of an edge -/

/-- The map back to the box of an edge, over the points `(u, v, h)` of the band at its first
end. -/
def edgeFlat (d : Bool → Constituent × Bool) (q : V) : V := dataBack d false (planeChart q)

variable {d : Bool → Constituent × Bool} {q : V}

theorem edgeFlat_eq (d : Bool → Constituent × Bool) :
    edgeFlat d = sideTurn (d false).2 ∘
      edgeBack (d false).1 (d true).1 ((d false).2 == (d true).2) := by
  funext q
  simp only [edgeFlat, dataBack, endRead, Bool.false_eq_true, if_false, comp_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The same map, read from the second end. -/
theorem edgeFlat_planeFlip (d : Bool → Constituent × Bool) (q : V) :
    edgeFlat d (planeFlip ((d false).2 == (d true).2) q) = dataBack d true (planeChart q) := by
  simp only [edgeFlat, dataBack, endRead, Bool.false_eq_true, if_false, if_true,
    planeChart_planeFlip]

theorem posDerivAt_sideTurn (s : Bool) (p : V) : PosDerivAt (sideTurn s) p := by
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := sideTurn s
      map_add' := fun a b => by ext i; fin_cases i <;> simp [sideTurn] <;> ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [sideTurn] <;> ring }
  refine ⟨L, L.hasFDerivAt, ?_⟩
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  cases s <;> simp [L, sideTurn, twistSign, LinearMap.toMatrix_apply]

theorem isPosEmbedding_edgeFlat (d : Bool → Constituent × Bool) :
    IsPosEmbedding univ (edgeFlat d) :=
  ⟨fun _ _ => ((contDiff_endRead _ _ _ _ _).comp planeChart.contDiff).contDiffAt, fun p _ => by
    rw [edgeFlat_eq]
    exact (posDerivAt_sideTurn _ _).comp (posDerivAt_edgeBack _ _ _ p),
    injOn_univ.2 ((injective_endRead _ _ _ _ _).comp planeChart.injective)⟩

/-- The position along the box of an edge over the position along its band. -/
def alongEdge (u : ℝ) : ℝ := if u ≤ 13 / 5 then armRun u - 10 else 10 - armRun (26 / 5 - u)

theorem edgeFlat_zero (d : Bool → Constituent × Bool) (q : V) :
    edgeFlat d q 0 = alongEdge (q 0) := by
  rw [edgeFlat_eq]
  by_cases h : q 0 ≤ 13 / 5 <;>
    simp [sideTurn, edgeBack, alongEdge, h, halfBack_zero, boxFlip, planeFlip]

theorem strictMono_alongEdge : StrictMono alongEdge := by
  intro u u' h
  unfold alongEdge
  split_ifs with h1 h2 h2
  · linarith [strictMono_armRun h]
  · have := armRun_le_ten_iff.2 h1
    have h3 : armRun (26 / 5 - u') < 10 := by
      have h4 : armRun (13 / 5) = 10 := by
        rw [armRun_eq_edgeX (by norm_num), edgeX_center, add_zero]
      exact h4 ▸ strictMono_armRun (by linarith)
    linarith
  · linarith
  · linarith [strictMono_armRun (by linarith : 26 / 5 - u' < 26 / 5 - u)]

theorem continuous_alongEdge : Continuous alongEdge := by
  let d : Bool → Constituent × Bool := fun _ => (.leaf, false)
  have h : Continuous fun u : ℝ => edgeFlat d !₂[u, 0, 0] 0 :=
    (contDiff_coord 0).continuous.comp (((contDiff_endRead _ _ _ _ _).continuous.comp
      planeChart.continuous).comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        exacts [continuous_id, continuous_const, continuous_const])))
  exact h.congr fun u => by rw [edgeFlat_zero]; simp

/-- On the first half the second end does not matter. -/
theorem edgeFlat_congr {d' : Bool → Constituent × Bool} (h : d false = d' false)
    (hq : q 0 ≤ 13 / 5) : edgeFlat d q = edgeFlat d' q := by
  simp [edgeFlat_eq, edgeBack, hq, h]

/-! ### The short edge -/

/-- The constituents at the ends of a short edge, with the senses of the joints: the old one and a
leaf. -/
def shortData (a : Constituent × Bool) (β : Bool) : Constituent × Bool :=
  if β then (.leaf, false) else a

/-- The map back to the boxes of a short edge and of its new leaf, over the points `(u, v, h)` of
the star chart of the leaf. -/
def shortMap (a : Constituent × Bool) (q : V) : V :=
  if q 0 ≤ 2 then leafPlace false (endBack q) else edgeFlat (shortData a) (planeFlip (!a.2) q)

theorem shortTwist (a : Constituent × Bool) :
    ((shortData a false).2 == (shortData a true).2) = !a.2 := by
  cases h : a.2 <;> simp [shortData, h]

theorem leafPlace_false (p : V) : leafPlace false p = !₂[10 - p 0, -p 2, -p 1] := by
  ext i
  fin_cases i <;> simp [leafPlace, Canon.Clasper.edgeTurn, Canon.Clasper.joinMap]

theorem isPosEmbedding_leafPlace : IsPosEmbedding univ (leafPlace false) := by
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[-p 0, -p 2, -p 1]
      map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }
  have e : leafPlace false = fun p => L p + !₂[10, 0, 0] := by
    funext p
    rw [leafPlace_false]
    ext i
    fin_cases i <;> simp [L]
    ring
  refine ⟨fun p _ => ?_, fun p _ => ⟨L, e ▸ L.hasFDerivAt.add_const _, ?_⟩, fun p _ q _ h => ?_⟩
  · rw [e]
    exact (L.contDiff.add contDiff_const).contDiffAt
  · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [L, LinearMap.toMatrix_apply]
  · rw [leafPlace_false, leafPlace_false] at h
    have h0 := congrArg (fun r : V => r 0) h
    have h1 := congrArg (fun r : V => r 1) h
    have h2 := congrArg (fun r : V => r 2) h
    simp at h0 h1 h2
    ext i
    fin_cases i
    exacts [h0, h2, h1]

theorem isPosEmbedding_planeFlip (b : Bool) : IsPosEmbedding univ (planeFlip b) :=
  ⟨fun _ _ => (contDiff_planeFlip b).contDiffAt, fun p _ => posDerivAt_planeFlip b p,
    injOn_univ.2 (LeftInverse.injective (planeFlip_planeFlip b))⟩

/-- On the start of the box around the band both formulas hold. -/
theorem leafPlace_endBack (a : Constituent × Bool) (h : 17 / 10 < q 0) (h' : q 0 < 103 / 50) :
    leafPlace false (endBack q) = edgeFlat (shortData a) (planeFlip (!a.2) q) := by
  rw [← shortTwist, edgeFlat_planeFlip, dataBack_arm _ _ (by simpa using h'),
    ContinuousLinearEquiv.symm_apply_apply, endBack_arm (k := .leaf) (by decide) h.le]
  rfl

theorem endBack_zero (q : V) : endBack q 0 = axisRun (q 0) (q 0) := by
  simp [endBack, endSettle, endSolve]

theorem strictMono_endRun : StrictMono fun s => axisRun s s :=
  strictMono_of_exists_hasDerivAt exists_hasDerivAt_endRun

/-- The position along the boxes of the short edge and the leaf. -/
theorem shortMap_zero (a : Constituent × Bool) (q : V) :
    shortMap a q 0 = if q 0 ≤ 2 then 10 - axisRun (q 0) (q 0) else alongEdge (26 / 5 - q 0) := by
  unfold shortMap
  split_ifs
  · simp [leafPlace_false, endBack_zero]
  · rw [edgeFlat_zero]
    simp [planeFlip]

theorem isPosEmbedding_shortMap (a : Constituent × Bool) : IsPosEmbedding univ (shortMap a) := by
  refine IsPosEmbedding.glue (a := 17 / 10) (b := 103 / 50) (by norm_num) (by norm_num)
    ((isPosEmbedding_leafPlace.comp ⟨fun _ _ => contDiff_endBack.contDiffAt,
      fun p _ => posDerivAt_endBack p, injective_endBack.injOn⟩ (mapsTo_univ _ univ)).mono
        (subset_univ _))
    (((isPosEmbedding_edgeFlat _).comp (isPosEmbedding_planeFlip _) (mapsTo_univ _ univ)).mono
      (subset_univ _))
    (fun p h h' => leafPlace_endBack a h h') fun p q hp hq h => ?_
  have h0 := congrArg (fun r : V => r 0) h
  have e : alongEdge (26 / 5 - 2) = 10 - armRun 2 := by
    rw [alongEdge, if_neg (by norm_num)]
    norm_num
  have e' : axisRun 2 2 = armRun 2 := by
    rw [axisRun, slotStep_eq_one (by norm_num)]
    ring
  simp only [leafPlace_false, edgeFlat_zero, planeFlip] at h0
  simp [endBack_zero] at h0
  linarith [strictMono_endRun.monotone hp,
    strictMono_alongEdge (by linarith : 26 / 5 - q 0 < 26 / 5 - 2)]

/-! ### The points that are reached -/

theorem neg_mem_range_settle {y : ℝ} (h : y ∈ range settle) : -y ∈ range settle := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨-x, settle_neg x⟩

theorem twistSign_mul_mem {y : ℝ} (b : Bool) : twistSign b * y ∈ range settle ↔
    y ∈ range settle := by
  cases b <;> simp only [twistSign, Bool.false_eq_true, if_false, if_true, one_mul, neg_one_mul]
  exact ⟨fun h => neg_neg y ▸ neg_mem_range_settle h, neg_mem_range_settle⟩

/-- The first half of the box of an edge is reached across. -/
theorem exists_halfBack_eq (k : Constituent) (u : ℝ) {y z : ℝ} (hy : y ∈ range settle)
    (hz : z ∈ range settle) : ∃ q : V, q 0 = u ∧ halfBack k q = !₂[armRun u - 10, y, z] := by
  obtain ⟨w₁, rfl⟩ := hy
  obtain ⟨w₂, rfl⟩ := hz
  set x := edgeX u with hx
  have hc := (circScale_pos (-x)).ne'
  have ho := (ownScale_pos x).ne'
  have ht : 1 + tilt x ≠ 0 := by linarith [tilt_nonneg x]
  set p₂ := w₂ * circScale (-x) with hp₂
  set p₁ := (w₁ * ownScale x + tilt x * p₂ - (1 - tilt x) * breadth * w₂) / (1 + tilt x) with hp₁
  set c := clamp (17 / 10) (9 / 5) p₁ with hc'
  have hg := (gain_pos x c).ne'
  refine ⟨!₂[u, p₁, (p₂ - tilt x * p₁) * gain x c + tilt x * (gain x c - bend u c) * c +
    (1 - tilt x) * armRise k u (p₁ / breadth) / 100], by simp, ?_⟩
  have h2 : solveHeight k u p₁ ((p₂ - tilt x * p₁) * gain x c +
      tilt x * (gain x c - bend u c) * c + (1 - tilt x) * armRise k u (p₁ / breadth) / 100) =
      p₂ := by
    rw [solveHeight, ← hx, ← hc']
    field_simp
    ring
  ext i
  fin_cases i
  · simp [halfBack_zero]
  · simp only [halfBack, halfSettle, halfUnscale, halfSolve]
    simp [h2, ← hx]
    refine congrArg settle ?_
    rw [hp₂, mul_div_cancel_right₀ _ hc, ← hp₂, hp₁]
    field_simp
    ring
  · simp only [halfBack, halfSettle, halfUnscale, halfSolve]
    simp [h2, ← hx]
    rw [hp₂, mul_div_cancel_right₀ _ hc]

/-- The box of an edge is reached across. -/
theorem exists_edgeFlat_eq (d : Bool → Constituent × Bool) (u : ℝ) {y z : ℝ}
    (hy : y ∈ range settle) (hz : z ∈ range settle) :
    ∃ q : V, q 0 = u ∧ edgeFlat d q = !₂[alongEdge u, y, z] := by
  set s := (d false).2
  set b := s == (d true).2
  have hs := twistSign_mul s
  have hb := twistSign_mul b
  by_cases hu : u ≤ 13 / 5
  · obtain ⟨q, hq, h⟩ := exists_halfBack_eq (d false).1 u ((twistSign_mul_mem s).2 hy)
      ((twistSign_mul_mem s).2 hz)
    refine ⟨q, hq, ?_⟩
    rw [edgeFlat_eq, comp_apply, edgeBack, if_pos (hq.trans_le hu), h, alongEdge, if_pos hu]
    ext i
    fin_cases i <;> simp [sideTurn, ← mul_assoc, hs, s]
  · obtain ⟨q, hq, h⟩ := exists_halfBack_eq (d true).1 (26 / 5 - u)
      ((twistSign_mul_mem b).2 ((twistSign_mul_mem s).2 hz))
      ((twistSign_mul_mem b).2 ((twistSign_mul_mem s).2 hy))
    have hq' : planeFlip b q 0 = u := by simp [planeFlip, hq]
    refine ⟨planeFlip b q, hq', ?_⟩
    rw [edgeFlat_eq, comp_apply, edgeBack, if_neg (fun h => hu (hq' ▸ h)), planeFlip_planeFlip, h,
      alongEdge, if_neg hu]
    ext i
    fin_cases i <;> simp [sideTurn, boxFlip]
    · rw [← mul_assoc (twistSign b), hb, one_mul, ← mul_assoc, hs, one_mul]
    · rw [← mul_assoc (twistSign b), hb, one_mul, ← mul_assoc, hs, one_mul]

theorem edgeFlat_mem (d : Bool → Constituent × Bool) (q : V) :
    edgeFlat d q 1 ∈ range settle ∧ edgeFlat d q 2 ∈ range settle := by
  rw [edgeFlat_eq]
  by_cases h : q 0 ≤ 13 / 5 <;>
    simp only [comp_apply, sideTurn, edgeBack, h, if_true, if_false, halfBack, halfSettle, boxFlip]
  · exact ⟨(twistSign_mul_mem _).2 ⟨_, rfl⟩, (twistSign_mul_mem _).2 ⟨_, rfl⟩⟩
  · exact ⟨(twistSign_mul_mem _).2 ((twistSign_mul_mem _).2 ⟨_, rfl⟩),
      (twistSign_mul_mem _).2 ((twistSign_mul_mem _).2 ⟨_, rfl⟩)⟩

theorem exists_shortMap_eq (a : Constituent × Bool) {p : V} (h : -6 ≤ p 0)
    (h' : p 0 ≤ 10 + settle 3) (h1 : p 1 ∈ range settle) (h2 : p 2 ∈ range settle) :
    ∃ q, shortMap a q = p := by
  have e : alongEdge (16 / 5) = 10 - armRun 2 := by
    rw [alongEdge, if_neg (by norm_num)]
    norm_num
  rcases lt_or_ge (p 0) (10 - armRun 2) with h0 | h0
  · have e' : alongEdge (17 / 10) = -6 := by
      rw [alongEdge, if_pos (by norm_num), armRun_eq_line (by norm_num)]
      norm_num
    obtain ⟨u, hu, hup⟩ := intermediate_value_Icc (by norm_num : (17 / 10 : ℝ) ≤ 16 / 5)
      continuous_alongEdge.continuousOn (show p 0 ∈ Icc _ _ from ⟨e'.trans_le h, by
        rw [e]; exact h0.le⟩)
    have hu' : u < 16 / 5 := lt_of_le_of_ne hu.2 fun hn => by
      rw [hn, e] at hup
      exact h0.ne hup.symm
    obtain ⟨q, hq, hqp⟩ := exists_edgeFlat_eq (shortData a) u h1 h2
    have hn : ¬ planeFlip (!a.2) q 0 ≤ 2 := by simp [planeFlip, hq]; linarith
    refine ⟨planeFlip (!a.2) q, ?_⟩
    rw [shortMap, if_neg hn, planeFlip_planeFlip, hqp, hup]
    ext i
    fin_cases i <;> rfl
  · have e' : axisRun 2 2 = armRun 2 := by
      rw [axisRun, slotStep_eq_one (by norm_num)]
      ring
    have hc : Continuous fun s => axisRun s s :=
      ((continuous_const.sub contDiff_step.continuous).mul contDiff_settle.continuous).add
        (contDiff_step.continuous.mul contDiff_armRun.continuous)
    obtain ⟨t, ht, htp⟩ := intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ 2)
      hc.continuousOn (show 10 - p 0 ∈ Icc _ _ from ⟨by
        show axisRun (-3) (-3) ≤ _
        rw [axisRun_bounds.1 (by norm_num), settle_neg]; linarith, by
        show _ ≤ axisRun 2 2
        rw [e']; linarith⟩)
    obtain ⟨w₂, hw₂⟩ := neg_mem_range_settle h1
    obtain ⟨w₁, hw₁⟩ := neg_mem_range_settle h2
    have hb : breadth ≠ 0 := by norm_num [breadth]
    refine ⟨!₂[t, breadth * (w₁ - slotStep t * w₂),
      (3 * w₂ + armRise .diskLeaf t (w₁ - slotStep t * w₂)) / 100], ?_⟩
    rw [shortMap, if_pos (by simpa using ht.2), leafPlace_false]
    ext i
    fin_cases i
    · simp [endBack_zero]
      linarith
    · simp [endBack, endSettle, endSolve, mul_div_cancel_left₀ _ hb]
      rw [show (100 * ((3 * w₂ + armRise .diskLeaf t (w₁ - slotStep t * w₂)) / 100) -
        armRise .diskLeaf t (w₁ - slotStep t * w₂)) / 3 = w₂ by ring, hw₂, neg_neg]
    · simp [endBack, endSettle, endSolve, mul_div_cancel_left₀ _ hb]
      rw [show (100 * ((3 * w₂ + armRise .diskLeaf t (w₁ - slotStep t * w₂)) / 100) -
        armRise .diskLeaf t (w₁ - slotStep t * w₂)) / 3 = w₂ by ring, sub_add_cancel, hw₁, neg_neg]

theorem shortMap_mem (a : Constituent × Bool) (q : V) :
    shortMap a q 1 ∈ range settle ∧ shortMap a q 2 ∈ range settle := by
  unfold shortMap
  split_ifs
  · rw [leafPlace_false]
    exact ⟨neg_mem_range_settle ⟨_, rfl⟩, neg_mem_range_settle ⟨_, rfl⟩⟩
  · exact edgeFlat_mem _ _

/-- The middle of the plane goes to the hole of the box of the leaf. -/
theorem shortMap_hole (a : Constituent × Bool) (h : holeDist q < 1 / 4) :
    (10 - shortMap a q 0) ^ 2 + shortMap a q 2 ^ 2 < 1 / 4 := by
  have h0 : |q 0| ≤ 1 := by
    rw [holeDist] at h
    exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (q 1 / breadth)]) (by norm_num)
  have h1 : |q 1 / breadth| ≤ 1 := by
    rw [holeDist] at h
    exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (q 0)]) (by norm_num)
  have hu := (abs_le.1 h0).2
  rw [shortMap, if_pos (by linarith), leafPlace_false]
  simp [endBack, endSettle, endSolve, slotStep_eq_zero (by linarith : q 0 ≤ 79 / 50),
    axisRun_bounds.1 (by linarith : q 0 ≤ 79 / 50), settle_eq_self h0, settle_eq_self h1]
  simpa [holeDist] using h

end Links5.CutEdge
