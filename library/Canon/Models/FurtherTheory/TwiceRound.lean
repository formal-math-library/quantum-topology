/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MarkedSurface.SnakeGraph.Witnesses.WindingArc

/-!
# Paths round the annulus

The annulus is cut by its two arcs into two triangles. The lower boundary circle is a path from the
lower mark to itself. Run through twice it is homotopic to a path inside that goes twice round and
crosses itself once. The lift of that one to the strip runs from `(0, 0)` to `(2, 0)` and crosses
one lift of each arc, and no homotopic path has fewer crossings. Another homotopic path has three.
-/

open Set Manifold Surface Surface.CutExamples Skein.AnnulusTriangles
open scoped Manifold Real unitInterval

noncomputable section

namespace FurtherTheory.TwiceRound

open MarkedSurface MarkedSurface.AnnulusModel MarkedSurface.WindingArc

/-- The lower mark, at which the paths start and end. -/
def mark : marked :=
  ⟨lowMark, by simp [marked]⟩

/-- The lower boundary circle. -/
def once : Path lowMark lowMark where
  toFun s := point !₂[(s : ℝ), 0]
  continuous_toFun := by
    refine continuous_point.comp ((PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp
      (continuous_pi fun i => ?_))
    fin_cases i <;> simp <;> fun_prop
  source' := by simp [lowMark]
  target' := by simpa [lowMark] using point_add_intCast 0 0 1

/-- The point of the boundary circle. -/
theorem once_apply (s : I) : once s = point !₂[(s : ℝ), 0] :=
  rfl

/-- The path runs once along the lower boundary circle. -/
theorem bijOn_once : BijOn once (Ioo 0 1)
    (Subtype.val '' realisation.triangulation.edgeSet (Sum.inr (0 : Fin 2))) := by
  refine ⟨fun s hs => ?_, fun s hs t ht h => ?_, ?_⟩
  · obtain ⟨h0, h1⟩ : (0 : ℝ) < s ∧ (s : ℝ) < 1 := hs
    have hx : ![1 - (s : ℝ), s, 0] ∈ idealTriangle := mem_idealTriangle_iff.2
      ⟨fun i => by fin_cases i <;> simp <;> linarith, by simp, fun i h => by
        fin_cases i <;> simp at h <;> simp [h] at h0 h1⟩
    refine ⟨_, ⟨(0 : Fin 2), 0, ⟨_, hx⟩, rfl, by simp, rfl⟩, ?_⟩
    refine (triangulation_faceMap 0 ⟨_, hx⟩).trans ?_
    simp [squarePoint, once_apply]
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, 2 * π * s = 2 * π * t + m * (2 * π) :=
      Circle.exp_eq_exp.1 (by simpa [once_apply, angle_point] using congrArg angle h)
    have e : (s : ℝ) = t + m := mul_left_cancel₀ Real.two_pi_pos.ne' (hm.trans (by ring))
    have hs' : (0 : ℝ) < s ∧ (s : ℝ) < 1 := hs
    have ht' : (0 : ℝ) < t ∧ (t : ℝ) < 1 := ht
    have h1 : (m : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < m := by linarith
    obtain rfl : m = 0 := by
      have : m < 1 := by exact_mod_cast h1
      have : -1 < m := by exact_mod_cast h2
      omega
    exact Subtype.ext (by simpa using e)
  · rintro _ ⟨_, ⟨f, k, ⟨x, hx⟩, hs, h2, rfl⟩, rfl⟩
    have key : ∀ f k, AnnulusModel.side f k = Sum.inr 0 → f = 0 ∧ k = 0 := by decide
    obtain ⟨rfl, rfl⟩ := key f k hs
    obtain ⟨hpos, hsum, hne⟩ := mem_idealTriangle_iff.1 hx
    replace h2 : x 2 = 0 := h2
    have h0 := lt_of_le_of_ne (hpos 0) fun e => hne 1 (by linarith)
    have h1 := lt_of_le_of_ne (hpos 1) fun e => hne 0 (by linarith)
    refine ⟨⟨x 1, by constructor <;> linarith⟩, ⟨h1, show x 1 < 1 by linarith⟩, ?_⟩
    refine Eq.trans ?_ (triangulation_faceMap 0 ⟨x, hx⟩).symm
    simp [squarePoint, once_apply, h2]

/-- The path twice round the annulus, up to half its height and down again. -/
def curve : Path lowMark lowMark where
  toFun s := point !₂[2 * (s : ℝ), min (s : ℝ) (1 - s)]
  continuous_toFun := by
    refine continuous_point.comp ((PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp
      (continuous_pi fun i => ?_))
    fin_cases i <;> simp <;> fun_prop
  source' := by simp [lowMark]
  target' := by simpa [lowMark] using point_add_intCast 0 0 2

/-- The boundary circle run through twice is homotopic to the path inside. -/
theorem once_trans_once_homotopic : (once.trans once).Homotopic curve := by
  have h2 : ∀ s : I, point !₂[2 * (s : ℝ), 0] = (once.trans once) s := fun s => by
    rw [Path.trans_apply]
    split_ifs
    · rfl
    · simpa using! point_add_intCast (2 * (s : ℝ) - 1) 0 1
  refine ⟨⟨⟨⟨fun r => point !₂[2 * (r.2 : ℝ), r.1 * min (r.2 : ℝ) (1 - r.2)], ?_⟩, fun s => ?_,
    fun s => ?_⟩, ?_⟩⟩
  · refine continuous_point.comp ((PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp
      (continuous_pi fun i => ?_))
    fin_cases i <;> simp <;> fun_prop
  · simpa using h2 s
  · simp [curve]
  · rintro r s (rfl | rfl)
    · simpa using h2 0
    · simpa using h2 1

/-- The three triangles and the two crossings, of the arcs `0` and `1`. -/
def path : CrossingPath realisation.triangulation.side 2 where
  exists_triangulation := realisation.triangulation.exists_side_eq
  face := (![0, 1, 0] : Fin 3 → Fin 2)
  exit := ![1, 0]
  entry := ![2, 2]
  label := ![0, 1]
  side_exit j := by fin_cases j <;> rfl
  side_entry j := by fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases j <;> decide
  entry_ne_exit j j' _ := by fin_cases j <;> fin_cases j' <;> decide

/-- The times of the crossings. -/
def times : Fin 4 → ℝ :=
  ![0, 1 / 3, 1 / 2, 1]

/-- The three pieces in barycentric coordinates. -/
def lift : Fin 3 → ℝ → Fin 3 → ℝ :=
  ![fun s => ![1 - 3 * s, 2 * s, s], fun s => ![1 - s, 3 * s - 1, 1 - 2 * s],
    fun s => ![1 - s, 2 * s - 1, 1 - s]]

/-- The path runs through the three triangles. -/
theorem passesThrough : path.PassesThrough curve.extend times lift := by
  refine ⟨curve.continuous_extend.continuousOn, ?_, rfl, rfl, fun j => ?_, fun j s hs => ?_,
    fun j => ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> norm_num [times, Matrix.cons_val_two]
  · refine Continuous.continuousOn (continuous_pi fun i => ?_)
    fin_cases j <;> fin_cases i <;> simp [lift] <;> fun_prop
  · obtain ⟨hs0, hs1⟩ : times j.castSucc < s ∧ s < times j.succ := hs
    have hpos : ∀ i, 0 < lift j s i := fun i => by
      fin_cases j <;> fin_cases i <;> norm_num [times, Matrix.cons_val_two] at hs0 hs1 <;>
        simp [lift] <;> linarith
    have hsum : lift j s 0 + lift j s 1 + lift j s 2 = 1 := by
      fin_cases j <;> simp [lift] <;> ring
    have hx : lift j s ∈ idealTriangle := mem_idealTriangle_iff.2
      ⟨fun i => (hpos i).le, hsum, fun i h => by
        have h0 := hpos 0
        have h1 := hpos 1
        have h2 := hpos 2
        fin_cases i <;> simp at h <;> linarith⟩
    refine ⟨hx, hpos, ?_⟩
    have hsI : s ∈ I := by
      constructor <;> fin_cases j <;> norm_num [times, Matrix.cons_val_two] at hs0 hs1 <;> linarith
    rw [curve.extend_apply hsI]
    show point (squarePoint ((![0, 1, 0] : Fin 3 → Fin 2) j) (lift j s)) =
      point !₂[2 * s, min s (1 - s)]
    have hm : 2 * s = squarePoint ((![0, 1, 0] : Fin 3 → Fin 2) j) (lift j s) 0 +
        ((![0, 0, 1] : Fin 3 → ℤ) j : ℤ) := by
      fin_cases j <;> simp [squarePoint, lift]
    rw [hm, point_add_intCast]
    congr 1
    ext i
    fin_cases j <;> fin_cases i <;> norm_num [times, Matrix.cons_val_two] at hs0 hs1 <;>
      simp [squarePoint, lift]
    · linarith
    · rw [min_eq_left (by linarith)]
      ring
    · linarith
  · fin_cases j <;> simp [CrossingPath.OnSide, path, lift, times,
      show (2 + 2 : Fin 3) = 1 from rfl, show (2 + 1 : Fin 3) = 0 from rfl,
      show (1 + 2 : Fin 3) = 0 from rfl, show (1 + 1 : Fin 3) = 2 from rfl] <;> norm_num

/-- A lift of the lower mark in the triangle `2 m + f` is at most half that number and one turn to
the right. -/
theorem mark_le {f : Fin 2} {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) (m : ℤ)
    (h : annulusHeight (point (squarePoint f x)) = 0) :
    m + squarePoint f x 0 ≤ ((2 * m + (f : ℕ) : ℤ) : ℝ) / 2 + 1 := by
  obtain ⟨x0, x1, x2, xs⟩ : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1 :=
    stdSimplex_coords ⟨x, hx⟩
  rw [annulusHeight_point (squarePoint_mem hx).2] at h
  fin_cases f <;> simp [squarePoint] at h ⊢ <;> linarith

/-- **No homotopic path has fewer than two crossings**: through at most two triangles a lift from
one mark of the lower circle to another one moves by less than two turns. -/
theorem two_le {d : ℕ} {q : CrossingPath realisation.triangulation.side d} {η : Path lowMark lowMark}
    (hη : curve.Homotopic η) {t : Fin (d + 2) → ℝ} {h : Fin (d + 1) → ℝ → Fin 3 → ℝ}
    (hP : q.PassesThrough η.extend t h) : 2 ≤ d := by
  by_contra! hlt
  obtain ⟨θ, hθ, hd⟩ := exists_lift_of_homotopicRel hη ⟨fun s => 2 * π * (2 * s), by fun_prop⟩
    fun s => by simp [curve, angle_point]
  -- the lifted angle, counted in turns
  let X : ℝ → ℝ := fun s => θ (projIcc 0 1 zero_le_one s) / (2 * π)
  have hX : Continuous X := (θ.continuous.comp continuous_projIcc).div_const _
  have hang : ∀ s ∈ Icc (0 : ℝ) 1, Circle.exp (2 * π * X s) = angle (η.extend s) := fun s hs => by
    rw [show 2 * π * X s = θ (projIcc 0 1 zero_le_one s) by simp only [X]; field_simp, hθ]
    rfl
  choose m hm using exists_turns hP hX hang
  obtain ⟨-, ht, ht0, ht1, -, -, hon⟩ := hP
  let n : Fin (d + 1) → ℤ := fun j => 2 * m j + ((q.face j : Fin 2) : ℕ)
  have hn : (n (Fin.last d) - n 0).natAbs ≤ 1 := by
    obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    · simp
    · obtain ⟨h1, -, h3⟩ := hm 0 (t 1) ⟨(ht Fin.castSucc_lt_succ).le, le_rfl⟩
      obtain ⟨h1', -, h3'⟩ := hm 1 (t 1) ⟨le_rfl, (ht (Fin.castSucc_lt_succ (i := 1))).le⟩
      exact natAbs_sub_le_one (q.side_exit 0) (q.side_entry 0) (q.exit_ne_entry 0) h1 h1'
        (hon 0).1 (hon 0).2 (h3.symm.trans h3')
  have h00 : (0 : ℝ) ∈ Icc (t (0 : Fin (d + 1)).castSucc) (t (0 : Fin (d + 1)).succ) := by
    rw [Fin.castSucc_zero, ht0]
    exact left_mem_Icc.2 (ht0 ▸ ht.monotone (Fin.zero_le _))
  have h11 : (1 : ℝ) ∈ Icc (t (Fin.last d).castSucc) (t (Fin.last d).succ) := by
    rw [Fin.succ_last, ht1]
    exact right_mem_Icc.2 (ht1 ▸ ht.monotone (Fin.le_last _))
  obtain ⟨p1, p2, p3⟩ := hm 0 0 h00
  obtain ⟨q1, q2, q3⟩ := hm (Fin.last d) 1 h11
  have a := (mark_bounds (f := (q.face 0 : Fin 2)) p1 (m 0)).1
    (by rw [← p2, η.extend_zero, annulusHeight_marks.1])
  have b := mark_le (f := (q.face (Fin.last d) : Fin 2)) q1 (m (Fin.last d))
    (by rw [← q2, η.extend_one, annulusHeight_marks.1])
  have hN : ((n (Fin.last d) : ℤ) : ℝ) ≤ n 0 + 1 := by exact_mod_cast (by omega)
  simp only [n] at hN
  have hπ : X 1 - X 0 = 2 := by
    simp only [X, projIcc_right, projIcc_left, ← sub_div]
    rw [show θ ⟨1, _⟩ - θ ⟨0, _⟩ = _ from hd]
    simp
  linarith

/-! ### A longer way -/

/-- The path that first moves back across the arc at the mark. -/
def detour : Path lowMark lowMark where
  toFun s := point !₂[2 * (s : ℝ) * (4 * s - 1) / 3, min (s : ℝ) (1 - s)]
  continuous_toFun := by
    refine continuous_point.comp ((PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp
      (continuous_pi fun i => ?_))
    fin_cases i <;> simp <;> fun_prop
  source' := by simp [lowMark]
  target' := by
    have h : (2 : ℝ) * (4 - 1) / 3 = 0 + (2 : ℤ) := by norm_num
    simpa [lowMark, h] using point_add_intCast 0 0 2

/-- The detour changes nothing up to homotopy. -/
theorem curve_homotopic_detour : curve.Homotopic detour := by
  refine ⟨⟨⟨⟨fun r => point !₂[(1 - (r.1 : ℝ)) * (2 * r.2) + r.1 * (2 * (r.2 : ℝ) * (4 * r.2 - 1) / 3),
    min (r.2 : ℝ) (1 - r.2)], ?_⟩, fun s => ?_, fun s => ?_⟩, ?_⟩⟩
  · refine continuous_point.comp ((PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp
      (continuous_pi fun i => ?_))
    fin_cases i <;> simp <;> fun_prop
  · simp [curve]
  · simp [detour]
  · rintro r s (rfl | rfl)
    · simp [curve]
    · have h : (1 - (r : ℝ)) * 2 + r * (2 * (4 - 1) / 3) = 2 := by ring
      simp [curve, h]

/-- The four triangles and the three crossings of the detour. -/
def detourPath : CrossingPath realisation.triangulation.side 3 where
  exists_triangulation := realisation.triangulation.exists_side_eq
  face := (![1, 0, 1, 0] : Fin 4 → Fin 2)
  exit := ![0, 1, 0]
  entry := ![2, 2, 2]
  label := ![1, 0, 1]
  side_exit j := by fin_cases j <;> rfl
  side_entry j := by fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases j <;> decide
  entry_ne_exit j j' _ := by fin_cases j <;> fin_cases j' <;> decide

/-- The times of the crossings of the detour. -/
def detourTimes : Fin 5 → ℝ :=
  ![0, 1 / 4, 5 / 8, 3 / 4, 1]

/-- The four pieces of the detour in barycentric coordinates. -/
def detourLift : Fin 4 → ℝ → Fin 3 → ℝ :=
  ![fun s => ![1 - s, s * (1 + 8 * s) / 3, 2 * s * (1 - 4 * s) / 3],
    fun s => ![1 - 2 * s * (4 * s - 1) / 3 - min s (1 - s), 2 * s * (4 * s - 1) / 3, min s (1 - s)],
    fun s => ![s, 2 * s * (4 * s - 1) / 3 - s, 1 - 2 * s * (4 * s - 1) / 3],
    fun s => ![1 + s - 2 * s * (4 * s - 1) / 3, 2 * s * (4 * s - 1) / 3 - 1, 1 - s]]

/-- The detour runs through the four triangles. -/
theorem detour_passesThrough : detourPath.PassesThrough detour.extend detourTimes detourLift := by
  refine ⟨detour.continuous_extend.continuousOn, ?_, rfl, rfl, fun j => ?_, fun j s hs => ?_,
    fun j => ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> norm_num [detourTimes, Matrix.cons_val_two]
  · refine Continuous.continuousOn (continuous_pi fun i => ?_)
    fin_cases j <;> fin_cases i <;> simp [detourLift] <;> fun_prop
  · obtain ⟨hs0, hs1⟩ : detourTimes j.castSucc < s ∧ s < detourTimes j.succ := hs
    have hpos : ∀ i, 0 < detourLift j s i := fun i => by
      fin_cases j <;> norm_num [detourTimes, Matrix.cons_val_two] at hs0 hs1 <;>
        fin_cases i <;> simp [detourLift]
      all_goals first | linarith | nlinarith | exact Or.inr (by nlinarith) | (constructor <;> linarith)
    have hsum : detourLift j s 0 + detourLift j s 1 + detourLift j s 2 = 1 := by
      fin_cases j <;> simp [detourLift] <;> ring
    have hx : detourLift j s ∈ idealTriangle := mem_idealTriangle_iff.2
      ⟨fun i => (hpos i).le, hsum, fun i h => by
        have h0 := hpos 0
        have h1 := hpos 1
        have h2 := hpos 2
        fin_cases i <;> simp at h <;> linarith⟩
    refine ⟨hx, hpos, ?_⟩
    have hsI : s ∈ I := by
      constructor <;> fin_cases j <;> norm_num [detourTimes, Matrix.cons_val_two] at hs0 hs1 <;>
        linarith
    rw [detour.extend_apply hsI]
    show point (squarePoint ((![1, 0, 1, 0] : Fin 4 → Fin 2) j) (detourLift j s)) =
      point !₂[2 * s * (4 * s - 1) / 3, min s (1 - s)]
    have hm : 2 * s * (4 * s - 1) / 3 =
        squarePoint ((![1, 0, 1, 0] : Fin 4 → Fin 2) j) (detourLift j s) 0 +
        ((![-1, 0, 0, 1] : Fin 4 → ℤ) j : ℤ) := by
      fin_cases j <;> simp [squarePoint, detourLift]
      ring
    rw [hm, point_add_intCast]
    congr 1
    ext i
    fin_cases j <;> fin_cases i <;> norm_num [detourTimes, Matrix.cons_val_two] at hs0 hs1 <;>
      simp [squarePoint, detourLift]
    · rw [min_eq_left (by linarith)]
      ring
    · linarith
    · linarith
  · fin_cases j <;> simp [CrossingPath.OnSide, detourPath, detourLift, detourTimes,
      show (2 + 2 : Fin 3) = 1 from rfl, show (2 + 1 : Fin 3) = 0 from rfl,
      show (1 + 2 : Fin 3) = 0 from rfl, show (1 + 1 : Fin 3) = 2 from rfl] <;> norm_num

end FurtherTheory.TwiceRound

end
