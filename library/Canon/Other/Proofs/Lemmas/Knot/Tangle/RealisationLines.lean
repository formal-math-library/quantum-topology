import Canon.Other.Proofs.Lemmas.Knot.Tangle.RealisationSlices

/-!
# The lines and the directions of the realisation

All pieces of a drawn slice are upright where they meet the two lines that bound it, and their
velocities vanish nowhere. So a diagram draws on each of its lines the ends there, each in its
column with its colour, pointing up or down with it, and every drawn direction is a unit vector.

## Main results

* `Canon.SlicedTangle.drawnStrands_line`, `Canon.SlicedTangle.drawnStrands_lastLine`
* `Canon.SlicedTangle.norm_direction_drawnStrands`, `Canon.SlicedTangle.depth_drawnStrands`,
  `Canon.SlicedTangle.linearIndependent_planeFraming_drawnStrands`
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon.SlicedTangle

open RibbonGraphExamples

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- What upright strands show at the height `z` through the ends in a list, the first of which
stands one column right of `o`. -/
def uprightEnds (o z : ℝ) (l : List (TangleEnd κ)) :
    Set (κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {q | ∃ (j : ℕ) (a : TangleEnd κ), l[j]? = some a ∧
    q = (a.1, !₂[o + (j + 1), 0, z], !₂[0, 0, if a.2 then 1 else -1])}

lemma uprightEnds_nil (o z : ℝ) : uprightEnds o z ([] : List (TangleEnd κ)) = ∅ := by
  simp [uprightEnds]

lemma uprightEnds_append (o z : ℝ) (l m : List (TangleEnd κ)) :
    uprightEnds o z (l ++ m) = uprightEnds o z l ∪ uprightEnds (o + l.length) z m := by
  ext q
  simp only [uprightEnds, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨j, a, h, rfl⟩
    rcases lt_or_ge j l.length with hj | hj
    · exact .inl ⟨j, a, by rwa [List.getElem?_append_left hj] at h, rfl⟩
    · refine .inr ⟨j - l.length, a, by rwa [List.getElem?_append_right hj] at h, ?_⟩
      rw [Nat.cast_sub hj]
      ring_nf
  · rintro (⟨j, a, h, rfl⟩ | ⟨j, a, h, rfl⟩)
    · obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 h
      exact ⟨j, a, by rwa [List.getElem?_append_left hj], rfl⟩
    · refine ⟨l.length + j, a, ?_, ?_⟩
      · rwa [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      · push_cast
        ring_nf

lemma uprightEnds_singleton (o z : ℝ) (a : TangleEnd κ) :
    uprightEnds o z [a] = {(a.1, !₂[o + 1, 0, z], !₂[0, 0, if a.2 then 1 else -1])} := by
  ext q
  simp only [uprightEnds, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨j, b, h, rfl⟩
    rcases j with _ | j
    · simp only [List.length_cons, List.length_nil, zero_add, Nat.lt_add_one,
        List.getElem?_eq_getElem, List.getElem_cons_zero, Option.some.injEq] at h
      simp [h]
    · simp at h
  · rintro rfl
    exact ⟨0, a, rfl, by simp⟩

/-- The part of what some pieces draw that lies at the height `z`. -/
def drawnAt (z : ℝ) (l : List (κ × (ℝ → EuclideanSpace ℝ (Fin 3)))) :
    Set (κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {q ∈ drawnBy l | q.2.1 2 = z}

lemma drawnAt_append (z : ℝ) (l m : List (κ × (ℝ → EuclideanSpace ℝ (Fin 3)))) :
    drawnAt z (l ++ m) = drawnAt z l ∪ drawnAt z m := by
  ext q
  simp only [drawnAt, drawnBy_append, mem_union, mem_ofPred_eq, or_and_right]

lemma drawnAt_mapIdx {o z : ℝ} {l : List (TangleEnd κ)}
    {f : ℕ → TangleEnd κ → κ × (ℝ → EuclideanSpace ℝ (Fin 3))}
    (h : ∀ (j : ℕ) a, drawnAt z [f j a] =
      {(a.1, !₂[o + (j + 1), 0, z], !₂[0, 0, if a.2 then 1 else -1])}) :
    drawnAt z (l.mapIdx f) = uprightEnds o z l := by
  ext q
  simp only [drawnAt, uprightEnds, mem_ofPred_eq, mem_drawnBy_mapIdx]
  constructor
  · rintro ⟨⟨j, hj⟩, hz⟩
    have : q ∈ drawnAt z [f j l[j]] := ⟨hj, hz⟩
    rw [h] at this
    exact ⟨j, l[j], List.getElem?_eq_getElem j.isLt, this⟩
  · rintro ⟨j, a, ha, rfl⟩
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    have : _ ∈ drawnAt z [f j l[j]] := (h j l[j]).ge rfl
    exact ⟨⟨⟨j, hj⟩, this.1⟩, this.2⟩

lemma drawnAt_mapIdx_eq_empty {z : ℝ} {l : List (TangleEnd κ)}
    {f : ℕ → TangleEnd κ → κ × (ℝ → EuclideanSpace ℝ (Fin 3))}
    (h : ∀ (j : ℕ) a, drawnAt z [f j a] = ∅) : drawnAt z (l.mapIdx f) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun q ⟨hq, hz⟩ => ?_
  obtain ⟨j, hj⟩ := mem_drawnBy_mapIdx.1 hq
  exact (h j l[j]).le ⟨hj, hz⟩

/-- The direction of an oriented piece whose curve runs straight up or straight down. -/
lemma direction_upright (a : TangleEnd κ) {c : ℝ} (hc : 0 < c) :
    (bif a.2 then directionOf (!₂[0, 0, c] : EuclideanSpace ℝ (Fin 3))
        else directionOf (-!₂[0, 0, c])) = !₂[0, 0, if a.2 then 1 else -1] ∧
      (bif a.2 then directionOf (!₂[0, 0, -c] : EuclideanSpace ℝ (Fin 3))
        else directionOf (-!₂[0, 0, -c])) = !₂[0, 0, if a.flip.2 then 1 else -1] := by
  have hn : ∀ e : ℝ, ‖(!₂[0, 0, e] : EuclideanSpace ℝ (Fin 3))‖ = |e| := fun e => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Real.sqrt_sq_eq_abs]
  rcases a with ⟨_, _ | _⟩ <;>
    simp only [TangleEnd.flip, Bool.not_true, Bool.not_false, cond_true, cond_false, directionOf,
      norm_neg, hn, abs_neg, abs_of_pos hc] <;>
    constructor <;> ext i <;> fin_cases i <;> simp [hc.ne']

/-- An oriented piece at a height that its curve takes at one parameter, running straight up or
down there. -/
lemma drawnAt_orientPiece {a : TangleEnd κ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {z x u₀ c : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (h : ∀ u ∈ Icc (0 : ℝ) 1, γ u 2 = z → u = u₀)
    (hp : γ u₀ = !₂[x, 0, z]) (hd : deriv γ u₀ = !₂[0, 0, c]) (hc : 0 < c) :
    drawnAt z [orientPiece a γ] = {(a.1, !₂[x, 0, z], !₂[0, 0, if a.2 then 1 else -1])} := by
  have hv : (bif a.2 then directionOf (deriv γ u₀) else directionOf (-deriv γ u₀)) =
      !₂[0, 0, if a.2 then 1 else -1] := by
    rw [hd]
    exact (direction_upright a hc).1
  ext q
  simp only [drawnAt, mem_drawnBy_orientPiece, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hz⟩
    rw [h u hu hz, hp, hv]
  · rintro rfl
    exact ⟨⟨u₀, hu₀, by rw [hp, hv]⟩, by simp⟩

lemma deriv_swell_eq_zero {t : ℝ} (h : t = 0 ∨ t = 1) : deriv swell t = 0 := by
  rcases h with rfl | rfl
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun s => ?_)
    simpa [swell] using swell_nonneg s
  · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun s => ?_)
    simpa [swell] using swell_le_one s

lemma deriv_overDepth_eq_zero {t : ℝ} (h : t = 0 ∨ t = 1) : deriv overDepth t = 0 := by
  refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun s => ?_)
  have := swell_nonneg (2 * s)
  rcases h with rfl | rfl <;> simp [overDepth, swell, mul_comm π] at this ⊢ <;> linarith

/-- The depths that occur in rising pieces: the plane and the bulge of an upper strand. -/
lemma depth_props {y : ℝ → ℝ} (hy : y = 0 ∨ y = overDepth) :
    Differentiable ℝ y ∧ ∀ t : ℝ, t = 0 ∨ t = 1 → y t = 0 ∧ deriv y t = 0 := by
  rcases hy with rfl | rfl
  · exact ⟨differentiable_const _, fun t _ => ⟨rfl, deriv_const _ _⟩⟩
  · refine ⟨differentiable_overDepth, fun t ht => ⟨?_, deriv_overDepth_eq_zero ht⟩⟩
    rcases ht with rfl | rfl <;> simp [overDepth, swell, mul_comm π]

lemma deriv_risingCurve_end (k x y : ℝ) {d : ℝ → ℝ} (hd : d = 0 ∨ d = overDepth) {t : ℝ}
    (ht : t = 0 ∨ t = 1) : deriv (risingCurve k x y d) t = !₂[0, 0, 1] := by
  obtain ⟨hdiff, hval⟩ := depth_props hd
  unfold risingCurve
  rw [deriv_vec ((hasDerivAt_swell t).const_mul (y - x) |>.const_add x) (hdiff t).hasDerivAt
    ((hasDerivAt_id' t).const_add k), deriv_swell_eq_zero ht, (hval t ht).2, mul_zero]

/-- A rising piece shows its end upright on each of its two lines. -/
lemma drawnAt_risingCurve (a : TangleEnd κ) (k x y : ℝ) {d : ℝ → ℝ}
    (hd : d = 0 ∨ d = overDepth) :
    drawnAt k [orientPiece a (risingCurve k x y d)] =
        {(a.1, !₂[x, 0, k], !₂[0, 0, if a.2 then 1 else -1])} ∧
      drawnAt (k + 1) [orientPiece a (risingCurve k x y d)] =
        {(a.1, !₂[y, 0, k + 1], !₂[0, 0, if a.2 then 1 else -1])} := by
  obtain ⟨-, hval⟩ := depth_props hd
  constructor
  · exact drawnAt_orientPiece (u₀ := 0) (by simp) (fun u _ hz => by simpa [risingCurve] using hz)
      (by simp [risingCurve, swell, (hval 0 (.inl rfl)).1])
      (deriv_risingCurve_end k x y hd (.inl rfl)) one_pos
  · exact drawnAt_orientPiece (u₀ := 1) (by simp) (fun u _ hz => by simpa [risingCurve] using hz)
      (by simp [risingCurve, swell, (hval 1 (.inr rfl)).1])
      (deriv_risingCurve_end k x y hd (.inr rfl)) one_pos

/-- A leg shows its end upright at its own two ends and is nowhere else at their heights. -/
lemma drawnAt_leg (a : TangleEnd κ) (x w z : ℝ) :
    drawnAt z [orientPiece a fun u => !₂[x + w * swell u, 0, z + u / 3]] =
        {(a.1, !₂[x, 0, z], !₂[0, 0, if a.2 then 1 else -1])} ∧
      drawnAt (z + 1 / 3) [orientPiece a fun u => !₂[x + w * swell u, 0, z + u / 3]] =
        {(a.1, !₂[x + w, 0, z + 1 / 3], !₂[0, 0, if a.2 then 1 else -1])} ∧
      ∀ h, h < z ∨ z + 1 / 3 < h →
        drawnAt h [orientPiece a fun u => !₂[x + w * swell u, 0, z + u / 3]] = ∅ := by
  have hder : ∀ t : ℝ, t = 0 ∨ t = 1 →
      deriv (fun u => (!₂[x + w * swell u, 0, z + u / 3] : EuclideanSpace ℝ (Fin 3))) t =
        !₂[0, 0, 1 / 3] := fun t ht => by
    rw [deriv_vec ((hasDerivAt_swell t).const_mul w |>.const_add x) (hasDerivAt_const t (0 : ℝ))
      (((hasDerivAt_id' t).div_const 3).const_add z), deriv_swell_eq_zero ht, mul_zero]
  refine ⟨drawnAt_orientPiece (u₀ := 0) (by simp) (fun u _ hz => ?_) ?_ (hder 0 (.inl rfl))
      (by norm_num),
    drawnAt_orientPiece (u₀ := 1) (by simp) (fun u _ hz => ?_) ?_ (hder 1 (.inr rfl))
      (by norm_num),
    fun h hh => eq_empty_iff_forall_notMem.2 fun q hq => ?_⟩
  · simpa using hz
  · simp [swell]
  · simp at hz
    linarith
  · simp [swell]
  · obtain ⟨hq, hz⟩ := hq
    obtain ⟨u, hu, rfl⟩ := mem_drawnBy_orientPiece.1 hq
    simp at hz
    rcases hh with hh | hh <;> linarith [hu.1, hu.2]

namespace Generator

/-- An elementary tangle shows exactly its ends on its two lines, upright. -/
theorem drawnAt_lines (k l : ℝ) (g : Generator κ Coupon) :
    drawnAt k (g.pieces k l) = uprightEnds l k g.src ∧
      drawnAt (k + 1) (g.pieces k l) = uprightEnds l (k + 1) g.tgt := by
  have pair : ∀ (z : ℝ) (a b : TangleEnd κ), uprightEnds l z [a, b] =
      {(a.1, !₂[l + 1, 0, z], !₂[0, 0, if a.2 then 1 else -1])} ∪
        {(b.1, !₂[l + 2, 0, z], !₂[0, 0, if b.2 then 1 else -1])} := fun z a b => by
    rw [show [a, b] = [a] ++ [b] from rfl, uprightEnds_append, uprightEnds_singleton,
      uprightEnds_singleton, List.length_singleton, Nat.cast_one, add_assoc]
    norm_num
  cases g with
  | crossing a b o =>
    have hd : ∀ f : Bool, ((if f then overDepth else 0) = 0 ∨
        (if f then overDepth else 0) = overDepth) ∧ ((if f then 0 else overDepth) = 0 ∨
        (if f then 0 else overDepth) = overDepth) := fun f => by cases f <;> simp
    simp only [Generator.pieces, Generator.src, Generator.tgt, pair]
    rw [← List.singleton_append, drawnAt_append, drawnAt_append]
    obtain ⟨ha, ha'⟩ := drawnAt_risingCurve a k (l + 1) (l + 2) (hd o).1
    obtain ⟨hb, hb'⟩ := drawnAt_risingCurve b k (l + 2) (l + 1) (hd o).2
    exact ⟨by rw [ha, hb], by rw [ha', hb', union_comm]⟩
  | cup a =>
    simp only [Generator.pieces, Generator.src, Generator.tgt, pair, uprightEnds_nil]
    refine ⟨eq_empty_iff_forall_notMem.2 fun q hq => ?_, ?_⟩
    · obtain ⟨hq, hz⟩ := hq
      obtain ⟨u, -, rfl⟩ := mem_drawnBy_orientPiece.1 hq
      simp [cupCurve] at hz
      linarith [sin_le_one (π * u)]
    · ext q
      simp only [drawnAt, mem_drawnBy_orientPiece, mem_ofPred_eq, mem_union, mem_singleton_iff]
      have hder : ∀ t : ℝ, deriv (cupCurve k (l + 1)) t =
          !₂[deriv swell t, 0, -(π * cos (π * t) / 4)] := fun t => by
        unfold cupCurve
        rw [deriv_vec ((hasDerivAt_swell t).const_add (l + 1)) (hasDerivAt_const t (0 : ℝ))
          (((((hasDerivAt_id' t).const_mul π).sin).div_const 4).const_sub (k + 1))]
        simp [mul_comm]
      have hdir : ∀ t : ℝ, t = 0 ∨ t = 1 →
          (bif a.flip.2 then directionOf (deriv (cupCurve k (l + 1)) t)
            else directionOf (-deriv (cupCurve k (l + 1)) t)) =
          !₂[0, 0, if (if t = 0 then a else a.flip).2 then 1 else -1] := fun t ht => by
        rcases ht with rfl | rfl
        · rw [hder, deriv_swell_eq_zero (.inl rfl)]
          simpa [TangleEnd.flip] using (direction_upright a.flip (show 0 < π / 4 by positivity)).2
        · rw [hder, deriv_swell_eq_zero (.inr rfl)]
          simpa [TangleEnd.flip, neg_div] using
            (direction_upright a.flip (show 0 < π / 4 by positivity)).1
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hz⟩
        simp [cupCurve] at hz
        have hs : sin (π * u) = 0 := by linarith
        have hu' : u = 0 ∨ u = 1 := by
          by_contra hn
          push Not at hn
          have := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (hu.1.lt_of_ne' hn.1))
            ((mul_lt_iff_lt_one_right pi_pos).2 (hu.2.lt_of_ne hn.2))
          linarith
        rcases hu' with rfl | rfl <;> rw [hdir _ (by norm_num)]
        · exact .inl (by simp [cupCurve, swell, TangleEnd.flip])
        · exact .inr (by simp [cupCurve, swell, TangleEnd.flip]; ring)
      · rintro (rfl | rfl)
        · exact ⟨⟨0, by simp, by rw [hdir 0 (.inl rfl)]; simp [cupCurve, swell, TangleEnd.flip]⟩,
            by simp⟩
        · exact ⟨⟨1, by simp, by
            rw [hdir 1 (.inr rfl)]; simp [cupCurve, swell, TangleEnd.flip]; ring⟩, by simp⟩
  | cap a =>
    simp only [Generator.pieces, Generator.src, Generator.tgt, pair, uprightEnds_nil]
    refine ⟨?_, eq_empty_iff_forall_notMem.2 fun q hq => ?_⟩
    swap
    · obtain ⟨hq, hz⟩ := hq
      obtain ⟨u, -, rfl⟩ := mem_drawnBy_orientPiece.1 hq
      simp [capCurve] at hz
      linarith [sin_le_one (π * u)]
    · ext q
      simp only [drawnAt, mem_drawnBy_orientPiece, mem_ofPred_eq, mem_union, mem_singleton_iff]
      have hder : ∀ t : ℝ, deriv (capCurve k (l + 1)) t =
          !₂[deriv swell t, 0, π * cos (π * t) / 4] := fun t => by
        unfold capCurve
        rw [deriv_vec ((hasDerivAt_swell t).const_add (l + 1)) (hasDerivAt_const t (0 : ℝ))
          (((((hasDerivAt_id' t).const_mul π).sin).div_const 4).const_add k)]
        simp [mul_comm]
      have hdir : ∀ t : ℝ, t = 0 ∨ t = 1 →
          (bif a.2 then directionOf (deriv (capCurve k (l + 1)) t)
            else directionOf (-deriv (capCurve k (l + 1)) t)) =
          !₂[0, 0, if (if t = 0 then a else a.flip).2 then 1 else -1] := fun t ht => by
        rcases ht with rfl | rfl
        · rw [hder, deriv_swell_eq_zero (.inl rfl)]
          simpa using (direction_upright a (show 0 < π / 4 by positivity)).1
        · rw [hder, deriv_swell_eq_zero (.inr rfl)]
          simpa [TangleEnd.flip, neg_div] using
            (direction_upright a (show 0 < π / 4 by positivity)).2
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hz⟩
        simp [capCurve] at hz
        have hu' : u = 0 ∨ u = 1 := by
          by_contra hn
          push Not at hn
          have := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (hu.1.lt_of_ne' hn.1))
            ((mul_lt_iff_lt_one_right pi_pos).2 (hu.2.lt_of_ne hn.2))
          linarith
        rcases hu' with rfl | rfl <;> rw [hdir _ (by norm_num)]
        · exact .inl (by simp [capCurve, swell])
        · exact .inr (by simp [capCurve, swell, TangleEnd.flip]; ring)
      · rintro (rfl | rfl)
        · exact ⟨⟨0, by simp, by rw [hdir 0 (.inl rfl)]; simp [capCurve, swell]⟩, by simp⟩
        · exact ⟨⟨1, by simp, by
            rw [hdir 1 (.inr rfl)]; simp [capCurve, swell, TangleEnd.flip]; ring⟩, by simp⟩
  | @coupon s t box =>
    simp only [Generator.pieces, Generator.src, Generator.tgt, drawnAt_append]
    constructor
    · rw [drawnAt_mapIdx (o := l) fun j a => (drawnAt_leg a _ _ k).1,
        drawnAt_mapIdx_eq_empty fun j a => (drawnAt_leg a _ _ (k + 2 / 3)).2.2 k (.inl (by linarith)),
        union_empty]
    · rw [drawnAt_mapIdx_eq_empty fun j a => (drawnAt_leg a _ _ k).2.2 (k + 1) (.inr (by linarith)),
        empty_union]
      refine drawnAt_mapIdx (o := l) fun j a => ?_
      have := (drawnAt_leg a (l + 1 / 4 + ((j + 1 : ℝ) / (t.length + 1)) / 2)
        (l + (j + 1) - (l + 1 / 4 + ((j + 1 : ℝ) / (t.length + 1)) / 2)) (k + 2 / 3)).2.1
      rw [show k + 2 / 3 + 1 / 3 = k + 1 by ring, add_sub_cancel] at this
      exact this

end Generator

namespace Slice

/-- A slice shows exactly its ends on its two lines, upright. -/
theorem drawnAt_lines (k : ℕ) (x : Slice κ Coupon) :
    drawnAt k (x.pieces k) = uprightEnds 0 k x.src ∧
      drawnAt ((k : ℝ) + 1) (x.pieces k) = uprightEnds 0 ((k : ℝ) + 1) x.tgt := by
  obtain ⟨hg, hg'⟩ := x.gen.drawnAt_lines k x.left.length
  simp only [Slice.pieces, Slice.src, Slice.tgt, drawnAt_append, uprightEnds_append, zero_add,
    union_assoc]
  constructor
  · refine congrArg₂ (· ∪ ·) (drawnAt_mapIdx fun j a => ?_) (congrArg₂ (· ∪ ·) hg
      (drawnAt_mapIdx fun j a => (drawnAt_risingCurve a k _ _ (.inl rfl)).1))
    rw [zero_add]
    exact (drawnAt_risingCurve a k _ _ (.inl rfl)).1
  · refine congrArg₂ (· ∪ ·) (drawnAt_mapIdx fun j a => ?_) (congrArg₂ (· ∪ ·) hg'
      (drawnAt_mapIdx fun j a => (drawnAt_risingCurve a k _ _ (.inl rfl)).2))
    rw [zero_add]
    exact (drawnAt_risingCurve a k _ _ (.inl rfl)).2

end Slice

variable {s t : List (TangleEnd κ)} {d : SlicedTangle κ Coupon s t}

/-- A diagram with slices draws what its slices draw. -/
theorem mem_drawnStrands_iff_of_slices_ne_nil (hd : d.slices ≠ [])
    {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    q ∈ d.drawnStrands ↔
      ∃ (k : ℕ) (x : Slice κ Coupon), d.slices[k]? = some x ∧ q ∈ drawnBy (x.pieces k) := by
  simp only [drawnStrands, drawnBy, pieces, List.isEmpty_iff, hd, if_false, List.mem_flatten,
    List.mem_mapIdx, mem_ofPred_eq]
  constructor
  · rintro ⟨γ, ⟨_, ⟨k, hk, rfl⟩, hγ⟩, h⟩
    exact ⟨k, d.slices[k], List.getElem?_eq_getElem hk, γ, hγ, h⟩
  · rintro ⟨k, x, hx, γ, hγ, h⟩
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    exact ⟨γ, ⟨_, ⟨k, hk, rfl⟩, hγ⟩, h⟩

/-- On the line below a slice a diagram draws exactly the ends of the slice there, upright. -/
theorem drawnStrands_line {k : ℕ} {x : Slice κ Coupon} (hx : d.slices[k]? = some x) :
    {q ∈ d.drawnStrands | q.2.1 2 = (k : ℝ)} = uprightEnds 0 k x.src := by
  have hd : d.slices ≠ [] := by rintro e; simp [e] at hx
  ext q
  simp only [mem_ofPred_eq, mem_drawnStrands_iff_of_slices_ne_nil hd]
  constructor
  · rintro ⟨⟨m, y, hy, hq⟩, hz⟩
    obtain ⟨h0, h1⟩ := y.drawn_height m hq
    rw [hz] at h0 h1
    have hm : m ≤ k := by exact_mod_cast h0
    have hm' : k ≤ m + 1 := by exact_mod_cast h1
    rcases hm.eq_or_lt with rfl | hlt
    · obtain rfl : x = y := Option.some_injective _ (hx.symm.trans hy)
      exact (Slice.drawnAt_lines m x).1.le ⟨hq, hz⟩
    · obtain rfl : k = m + 1 := by omega
      have hsrc := d.isPath.src_eq.2 m y hy
      rw [hx, Option.map_some, Option.getD_some] at hsrc
      rw [hsrc]
      push_cast at hz ⊢
      exact (y.drawnAt_lines m).2.le ⟨hq, hz⟩
  · intro hq
    obtain ⟨hq, hz⟩ := (x.drawnAt_lines k).1.ge hq
    exact ⟨⟨k, x, hx, hq⟩, hz⟩

/-- On its last line a diagram with slices draws exactly its upper ends, upright. -/
theorem drawnStrands_lastLine (hd : d.slices ≠ []) :
    {q ∈ d.drawnStrands | q.2.1 2 = (d.slices.length : ℝ)} =
      uprightEnds 0 d.slices.length t := by
  obtain ⟨n, hn⟩ : ∃ n, d.slices.length = n + 1 :=
    ⟨d.slices.length - 1, by have := List.length_pos_iff.2 hd; omega⟩
  obtain ⟨x, hx⟩ : ∃ x, d.slices[n]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have htgt : x.tgt = t := by
    have h := d.isPath.src_eq.2 n x hx
    rw [List.getElem?_eq_none (by omega), Option.map_none, Option.getD_none] at h
    exact h.symm
  ext q
  simp only [mem_ofPred_eq, mem_drawnStrands_iff_of_slices_ne_nil hd, hn]
  push_cast
  constructor
  · rintro ⟨⟨m, y, hy, hq⟩, hz⟩
    obtain ⟨-, h1⟩ := y.drawn_height m hq
    obtain ⟨hm, -⟩ := List.getElem?_eq_some_iff.1 hy
    rw [hz] at h1
    obtain rfl : m = n := le_antisymm (by omega) (by exact_mod_cast (by linarith : (n : ℝ) ≤ m))
    obtain rfl : x = y := Option.some_injective _ (hx.symm.trans hy)
    exact htgt ▸ (x.drawnAt_lines m).2.le ⟨hq, hz⟩
  · intro hq
    obtain ⟨hq, hz⟩ := (x.drawnAt_lines n).2.ge (htgt ▸ hq)
    exact ⟨⟨n, x, hx, hq⟩, hz⟩

/-- Where a piece of a diagram has a velocity, and where it has depth. -/
lemma velocity_of_mem_pieces {γ : κ × (ℝ → EuclideanSpace ℝ (Fin 3))} (hγ : γ ∈ d.pieces) :
    ∀ u ∈ Icc (0 : ℝ) 1, planeFraming (deriv γ.2 u) ≠ 0 ∧ γ.2 u 1 ∈ Icc (-1 : ℝ) 0 ∧
      (γ.2 u 1 ≠ 0 → ∃ x ∈ d.slices, ∃ a b o, x.gen = .crossing a b o) := by
  let Good (v w : EuclideanSpace ℝ (Fin 3)) : Prop :=
    planeFraming v ≠ 0 ∧ w 1 ∈ Icc (-1 : ℝ) 0 ∧ (w 1 ≠ 0 → ∃ x ∈ d.slices, ∃ a b o, x.gen = .crossing a b o)
  have orient : ∀ (a : TangleEnd κ) (f : ℝ → EuclideanSpace ℝ (Fin 3)),
      (∀ u ∈ Icc (0 : ℝ) 1, Good (deriv f u) (f u)) →
      ∀ u ∈ Icc (0 : ℝ) 1, Good (deriv (orientPiece a f).2 u) ((orientPiece a f).2 u) := by
    rintro ⟨c, _ | _⟩ f hf u hu
    · obtain ⟨h1, h2⟩ := hf (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simp only [orientPiece, Bool.false_eq_true, if_false, deriv_comp_const_sub, Good]
      refine ⟨?_, h2⟩
      rw [show ∀ v, planeFraming (-v) = -planeFraming v from fun v => by
        ext i; fin_cases i <;> simp [planeFraming]]
      exact neg_ne_zero.2 h1
    · simpa [orientPiece] using hf u hu
  have ne_of_two : ∀ {v : EuclideanSpace ℝ (Fin 3)}, v 2 ≠ 0 → planeFraming v ≠ 0 :=
    fun h e => h (by simpa [planeFraming] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e)
  have rising : ∀ (k a b : ℝ) (u : ℝ), Good (deriv (risingCurve k a b 0) u)
      (risingCurve k a b 0 u) := fun k a b u =>
    ⟨ne_of_two (by
        rw [deriv_risingCurve_two k a b (y := 0) (differentiable_const (0 : ℝ))]; norm_num),
      by simp [risingCurve], by simp [risingCurve]⟩
  suffices ∀ u ∈ Icc (0 : ℝ) 1, Good (deriv γ.2 u) (γ.2 u) from this
  simp only [pieces] at hγ
  split_ifs at hγ
  · obtain ⟨j, -, rfl⟩ := List.mem_mapIdx.1 hγ
    exact orient _ _ fun u _ => rising _ _ _ u
  obtain ⟨_, hl, hγ⟩ := List.mem_flatten.1 hγ
  obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 hl
  have hmem : d.slices[k] ∈ d.slices := List.getElem_mem hk
  revert hγ hmem
  generalize d.slices[k] = x
  intro hγ hmem
  simp only [Slice.pieces, List.mem_append] at hγ
  rcases hγ with (hγ | hγ) | hγ
  · obtain ⟨j, -, rfl⟩ := List.mem_mapIdx.1 hγ
    exact orient _ _ fun u _ => rising _ _ _ u
  swap
  · obtain ⟨j, -, rfl⟩ := List.mem_mapIdx.1 hγ
    exact orient _ _ fun u _ => rising _ _ _ u
  obtain ⟨l, g, r⟩ := x
  have half : ∀ u ∈ Icc (0 : ℝ) 1, cos (π * u) = 0 → deriv swell u ≠ 0 := fun u hu hc => by
    have h := (contDiff_swell.differentiable (by simp) u).hasDerivAt
    have hu' : u = 1 / 2 := by
      rcases lt_trichotomy u (1 / 2) with h | h | h
      · exact absurd hc (cos_pi_mul_pos ⟨hu.1, h⟩).ne'
      · exact h
      · exact absurd hc (cos_pi_mul_neg ⟨h, hu.2⟩).ne
    subst hu'
    have hin : HasDerivAt (fun u : ℝ => (1 - cos (π * u)) / 2) (π / 2) (1 / 2) := by
      refine ((((hasDerivAt_id' (1 / 2 : ℝ)).const_mul π).cos).const_sub 1).div_const 2
        |>.congr_deriv ?_
      rw [show π * (1 / 2) = π / 2 by ring, sin_pi_div_two]
      ring
    have hout : HasDerivAt smoothTransition 2 ((1 - cos (π * (1 / 2))) / 2) := by
      rw [show π * (1 / 2) = π / 2 by ring, cos_pi_div_two, sub_zero]
      exact smoothTransition_hasDerivAt_half
    rw [show swell = fun u => smoothTransition ((1 - cos (π * u)) / 2) from rfl,
      show deriv (fun u => smoothTransition ((1 - cos (π * u)) / 2)) (1 / 2) = 2 * (π / 2) from
        ((hout.comp (1 / 2 : ℝ) hin :) : HasDerivAt (smoothTransition ∘ _) _ _).deriv]
    exact mul_ne_zero two_ne_zero (by positivity)
  cases g with
  | crossing a b o =>
    have key : ∀ (a' : TangleEnd κ) (x y : ℝ) (f : Bool) (u : ℝ),
        Good (deriv (risingCurve k x y (if f then overDepth else 0)) u)
          (risingCurve k x y (if f then overDepth else 0) u) := fun a' x y f u => by
      cases f
      · exact rising _ _ _ u
      · exact ⟨ne_of_two (by rw [if_pos rfl, deriv_risingCurve_two _ _ _ differentiable_overDepth]
                             norm_num),
          by simp [risingCurve, overDepth, swell_nonneg, swell_le_one],
          fun _ => ⟨_, hmem, a, b, o, rfl⟩⟩
    simp only [Generator.pieces, List.mem_cons, List.not_mem_nil, or_false] at hγ
    rcases hγ with rfl | rfl
    · exact orient _ _ fun u _ => key a _ _ o u
    · refine orient _ _ fun u _ => ?_
      have := key b (l.length + 2) (l.length + 1) (!o) u
      cases o <;> simpa using this
  | cup a =>
    simp only [Generator.pieces, List.mem_singleton] at hγ
    subst hγ
    refine orient _ _ fun u hu => ⟨fun e => ?_, by simp [cupCurve], by simp [cupCurve]⟩
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
    simp [planeFraming, deriv_cupCurve_two, pi_ne_zero] at h2
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    unfold cupCurve at h0
    rw [deriv_vec ((hasDerivAt_swell u).const_add _) (hasDerivAt_const u (0 : ℝ))
      (((((hasDerivAt_id' u).const_mul π).sin).div_const 4).const_sub _)] at h0
    exact half u hu h2 (by simpa [planeFraming] using h0)
  | cap a =>
    simp only [Generator.pieces, List.mem_singleton] at hγ
    subst hγ
    refine orient _ _ fun u hu => ⟨fun e => ?_, by simp [capCurve], by simp [capCurve]⟩
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
    simp [planeFraming, deriv_capCurve_two, pi_ne_zero] at h2
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    unfold capCurve at h0
    rw [deriv_vec ((hasDerivAt_swell u).const_add _) (hasDerivAt_const u (0 : ℝ))
      (((((hasDerivAt_id' u).const_mul π).sin).div_const 4).const_add _)] at h0
    exact half u hu h2 (by simpa [planeFraming] using h0)
  | coupon box =>
    simp only [Generator.pieces, List.mem_append] at hγ
    rcases hγ with hγ | hγ <;> obtain ⟨j, -, rfl⟩ := List.mem_mapIdx.1 hγ <;>
      exact orient _ _ fun u _ => ⟨ne_of_two (by rw [deriv_leg_two]; norm_num), by simp, by simp⟩

/-- Every drawn direction is a unit vector. -/
theorem norm_direction_drawnStrands
    {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hq : q ∈ d.drawnStrands) :
    ‖q.2.2‖ = 1 := by
  obtain ⟨γ, hγ, u, hu, rfl⟩ := hq
  have h : deriv γ.2 u ≠ 0 := fun e => (velocity_of_mem_pieces hγ u hu).1 (by
    ext i; fin_cases i <;> simp [e, planeFraming])
  simp [directionOf, norm_smul, h]

/-- The plane framing is nowhere tangent to a drawn strand. -/
theorem linearIndependent_planeFraming_drawnStrands
    {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hq : q ∈ d.drawnStrands) :
    LinearIndependent ℝ ![q.2.2, planeFraming q.2.2] := by
  obtain ⟨γ, hγ, u, hu, rfl⟩ := hq
  have h := (velocity_of_mem_pieces hγ u hu).1
  generalize hw : directionOf (deriv γ.2 u) = w
  have hv : planeFraming w ≠ 0 := by
    rw [← hw, directionOf, show ∀ (c : ℝ) v, planeFraming (c • v) = c • planeFraming v from
      fun c v => by ext i; fin_cases i <;> simp [planeFraming]]
    refine smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 fun e => h ?_)) h
    ext i; fin_cases i <;> simp [e, planeFraming]
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hab
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hab
  simp [planeFraming] at h0 h2
  have hpos : 0 < w 0 ^ 2 + w 2 ^ 2 := by
    by_contra hn
    have e0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 2)]
    have e2 : w 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 2)]
    exact hv (by ext i; fin_cases i <;> simp [planeFraming, e0, e2])
  have ha : a * (w 0 ^ 2 + w 2 ^ 2) = 0 := by linear_combination w 0 * h0 + w 2 * h2
  have hb : b * (w 0 ^ 2 + w 2 ^ 2) = 0 := by linear_combination w 0 * h2 - w 2 * h0
  exact ⟨(mul_eq_zero.1 ha).resolve_right hpos.ne', (mul_eq_zero.1 hb).resolve_right hpos.ne'⟩

/-- Strands are drawn at depths between `-1` and `0`, and off the plane only beside a crossing. -/
theorem depth_drawnStrands
    {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hq : q ∈ d.drawnStrands) :
    q.2.1 1 ∈ Icc (-1 : ℝ) 0 ∧
      (q.2.1 1 ≠ 0 → ∃ x ∈ d.slices, ∃ a b o, x.gen = .crossing a b o) := by
  obtain ⟨γ, hγ, u, hu, rfl⟩ := hq
  exact (velocity_of_mem_pieces hγ u hu).2

end Canon.SlicedTangle

end
