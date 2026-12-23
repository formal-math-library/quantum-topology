import Canon.Lemmas.Supplements.CobordismAction.StraightenedStrip
import Canon.Lemmas.Supplements.CobordismAction.SubBoxes

/-!
# A strip with a strand is the box of a gap

When the times of a strip with a strand are the coordinates, its intervals and the strand can be
widened to those of a standard cell.  So the strip of a round plane is joined by two paths to the
face of the box of the cell over the gap of the strand.

## Main definitions

* `Supplements.widenTuple`: the second path.
* `Supplements.boxFace e`: a face of the box of a standard cell.

## Main results

* `Supplements.π₀_roundStrip`: **the strip lies in the component of the box of the gap.**
-/

open scoped ContDiff Simplicial
open CategoryTheory HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l n a b : ℕ} {k len : Fin 3 → ℕ}

/-- When the times are the coordinates, they are independent. -/
theorem isTimeMap_fst {I : ∀ i : Fin 3, IntSimplex (k i) l} {R : ℝ}
    (hR : ∀ i s, -R ≤ (I i).a 0 s ∧ (I i).b (Fin.last _) s ≤ R) :
    IsTimeMap I (Prod.fst : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin 3 → ℝ) Set.univ where
  smooth := contDiff_fst
  isOpen := isOpen_univ
  isClosed _ _ _ := trivial
  bounded := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := |R|)).subset ?_
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg R)]
    exact fun i => (abs_le.2 ⟨(hR i q.2).1.trans (hq i).1.le, (hq i).2.le.trans (hR i q.2).2⟩).trans
      (le_abs_self R)
  cut i j q _ _ _ w := ⟨w, fun j' _ => by
    rw [fderiv_fst]
    rfl⟩

/-- The intervals of a standard cell around the gap `(a, b)`. -/
def gapIntervals (a b n l : ℕ) : ∀ i : Fin 3, IntSimplex (roundLength n i) l
  | 0 => (.constant (fun j : Fin 4 => 4 * (a + (j : ℕ)) - 7) (fun j => 4 * (a + (j : ℕ)) - 5)
      (fun j => by linarith) (fun i j h => by
        have : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
        dsimp only
        linarith) (fun i j h => by
        have : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
        dsimp only
        linarith) : IntSimplex 3 l)
  | 1 => (.constant (fun j : Fin 3 => 4 * (b + (j : ℕ)) - 7) (fun j => 4 * (b + (j : ℕ)) - 5)
      (fun j => by linarith) (fun i j h => by
        have : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
        dsimp only
        linarith) (fun i j h => by
        have : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
        dsimp only
        linarith) : IntSimplex 2 l)
  | 2 => HigherTangle.standardIntervals n l

/-- The intervals on the way from those of the flat strip to those of the cell. -/
def widenIntervals (a b n : ℕ) (i : Fin 3) : IntSimplex (roundLength n i) 1 :=
  IntSimplex.conv pathWeights (flatIntervals n 1 i) (gapIntervals a b n 1 i)

/-- The intervals on the way are bounded. -/
theorem widenIntervals_bounded (a b n : ℕ) (i : Fin 3) (s : ExtSimplex 1) :
    -(4 * ((a : ℝ) + b + n) + 7) ≤ (widenIntervals a b n i).a 0 s ∧
      (widenIntervals a b n i).b (Fin.last _) s ≤ 4 * ((a : ℝ) + b + n) + 7 := by
  obtain ⟨ht₀, ht₁⟩ : ramp s.1 ∈ Set.Icc (0 : ℝ) 1 := ramp_mem_Icc _
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  have hb : (0 : ℝ) ≤ b := b.cast_nonneg
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have key : ∀ {x y r : ℝ}, -r ≤ x → -r ≤ y →
      -r ≤ (1 - ramp s.1) * x + ramp s.1 * y :=
    fun hx hy => by nlinarith
  have key' : ∀ {x y r : ℝ}, x ≤ r → y ≤ r →
      (1 - ramp s.1) * x + ramp s.1 * y ≤ r :=
    fun hx hy => by nlinarith
  match i with
  | 0 =>
    refine ⟨key (x := -4) (y := 4 * (a + ((0 : Fin 4) : ℕ)) - 7) ?_ ?_,
      key' (x := 4) (y := 4 * (a + ((Fin.last 3 : Fin 4) : ℕ)) - 5) ?_ ?_⟩ <;> norm_num <;> linarith
  | 1 =>
    refine ⟨key (x := 0) (y := 4 * (b + ((0 : Fin 3) : ℕ)) - 7) ?_ ?_,
      key' (x := 3) (y := 4 * (b + ((Fin.last 2 : Fin 3) : ℕ)) - 5) ?_ ?_⟩ <;> norm_num <;> linarith
  | 2 =>
    refine ⟨key (x := 4 * ((0 : Fin (n + 1)) : ℕ) - 3) (y := 4 * ((0 : Fin (n + 1)) : ℕ) - 3) ?_ ?_,
      key' (x := 4 * ((Fin.last n : Fin (n + 1)) : ℕ) - 1)
        (y := 4 * ((Fin.last n : Fin (n + 1)) : ℕ) - 1) ?_ ?_⟩ <;> norm_num <;> linarith

/-- The width of the strand on the way. -/
def widenWidth (s : Fin (1 + 1) → ℝ) : ℝ :=
  (1 - ramp s) * (1 / 8) + ramp s

/-- The functions of the coordinates on the way. -/
def widenCoord (a b : ℕ) : Fin 3 → ℝ × (Fin (1 + 1) → ℝ) → ℝ :=
  ![fun p => 4 * a + (p.1 - ((1 - ramp p.2) * (-7 / 16) + ramp p.2 * (4 * a))) /
      widenWidth p.2,
    fun p => 4 * b + (p.1 - ((1 - ramp p.2) * (3 / 2) + ramp p.2 * (4 * b))) /
      widenWidth p.2, Prod.fst]

/-- The width is positive. -/
theorem widenWidth_pos (s : Fin (1 + 1) → ℝ) : 0 < widenWidth s := by
  obtain ⟨ht₀, ht₁⟩ : ramp s ∈ Set.Icc (0 : ℝ) 1 := ramp_mem_Icc _
  rw [widenWidth]
  linarith

/-- The functions are smooth. -/
theorem contDiff_widenCoord (i : Fin 3) : ContDiff ℝ ∞ (widenCoord a b i) := by
  have ht : ContDiff ℝ ∞ fun p : ℝ × (Fin (1 + 1) → ℝ) => ramp p.2 :=
    contDiff_ramp.comp contDiff_snd
  have hw : ContDiff ℝ ∞ fun p : ℝ × (Fin (1 + 1) → ℝ) => widenWidth p.2 :=
    ((contDiff_const.sub ht).mul contDiff_const).add ht
  have h : ∀ x y : ℝ, ContDiff ℝ ∞ fun p : ℝ × (Fin (1 + 1) → ℝ) =>
      y + (p.1 - ((1 - ramp p.2) * x + ramp p.2 * y)) / widenWidth p.2 := fun x y =>
    contDiff_const.add ((contDiff_fst.sub (((contDiff_const.sub ht).mul contDiff_const).add
      (ht.mul contDiff_const))).div hw fun p => (widenWidth_pos p.2).ne')
  match i with
  | 0 => exact h _ _
  | 1 => exact h _ _
  | 2 => exact contDiff_fst

/-- The slopes of the functions. -/
theorem coordinateSlope_widenCoord (q : (Fin 3 → ℝ) × (Fin (1 + 1) → ℝ)) {i : Fin 3} (hi : i ≠ 2) :
    coordinateSlope (widenCoord a b) q i = (widenWidth q.2)⁻¹ := by
  have h := ((contDiff_widenCoord (a := a) (b := b) i).differentiable (by simp)
    (q.1 i, q.2)).hasFDerivAt.comp (q.1 i) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q.1 i) q.2)
  have h' : ∀ x y : ℝ, HasFDerivAt (fun t : ℝ => y + (t - x) / widenWidth q.2)
      ((widenWidth q.2)⁻¹ • ContinuousLinearMap.id ℝ ℝ) (q.1 i) := fun x y => by
    simp only [div_eq_inv_mul]
    exact (((hasFDerivAt_id (𝕜 := ℝ) (q.1 i)).sub_const x).const_mul _).const_add y
  match i with
  | 0 => exact (DFunLike.congr_fun (h.unique (h' ((1 - ramp q.2) * (-7 / 16) +
      ramp q.2 * (4 * a)) (4 * a))) 1).trans (by simp)
  | 1 => exact (DFunLike.congr_fun (h.unique (h' ((1 - ramp q.2) * (3 / 2) +
      ramp q.2 * (4 * b)) (4 * b))) 1).trans (by simp)
  | 2 => exact absurd rfl hi

/-- The strand avoids the cuts on the way. -/
theorem widen_avoids {q : SpacePoint 1} (hq : q ∈ gapTube a b (widenCoord a b)) {i : Fin 3}
    (hi : i ≠ 2) (x : Fin (roundLength n i + 1)) :
    ¬ ((widenIntervals a b n i).a x q.2 ≤ q.1 i ∧ q.1 i ≤ (widenIntervals a b n i).b x q.2) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨ht₀, ht₁⟩ : ramp q.2.1 ∈ Set.Icc (0 : ℝ) 1 := ramp_mem_Icc _
  have hw := widenWidth_pos q.2.1
  have key : ∀ {x y z : ℝ}, |y + (z - x) / widenWidth q.2.1 - y| < 1 →
      x - widenWidth q.2.1 < z ∧ z < x + widenWidth q.2.1 := fun {x y z} h => by
    rw [add_sub_cancel_left, abs_div, abs_of_pos hw, div_lt_one hw, abs_lt] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  match i with
  | 0 =>
    obtain ⟨h₃, h₄⟩ := key hq.1
    rw [widenWidth] at h₃ h₄
    rcases le_or_gt x (1 : Fin 4) with hx | hx
    · have h : q.1 0 ≤ (1 - ramp q.2.1) * (-5 / 8) +
          ramp q.2.1 * (4 * (a + ((1 : Fin 4) : ℕ)) - 5) :=
        h₂.trans ((widenIntervals a b n 0).b_mono x 1 hx q.2)
      norm_num at h
      nlinarith
    · have h : (1 - ramp q.2.1) * (-1 / 4) +
          ramp q.2.1 * (4 * (a + ((2 : Fin 4) : ℕ)) - 7) ≤ q.1 0 :=
        ((widenIntervals a b n 0).a_mono 2 x (Fin.add_one_le_of_lt hx) q.2).trans h₁
      norm_num at h
      nlinarith
  | 1 =>
    obtain ⟨h₃, h₄⟩ := key hq.2
    rw [widenWidth] at h₃ h₄
    rcases le_or_gt x (1 : Fin 3) with hx | hx
    · have h : q.1 1 ≤ (1 - ramp q.2.1) * 1 +
          ramp q.2.1 * (4 * (b + ((1 : Fin 3) : ℕ)) - 5) :=
        h₂.trans ((widenIntervals a b n 1).b_mono x 1 hx q.2)
      norm_num at h
      nlinarith
    · have h : (1 - ramp q.2.1) * 2 +
          ramp q.2.1 * (4 * (b + ((2 : Fin 3) : ℕ)) - 7) ≤ q.1 1 :=
        ((widenIntervals a b n 1).a_mono 2 x (Fin.add_one_le_of_lt hx) q.2).trans h₁
      norm_num at h
      nlinarith
  | 2 => exact hi rfl

/-- The position on the way shrinks to zero. -/
def shrunkPlace (q : (Fin 3 → ℝ) × (Fin (1 + 1) → ℝ)) : Fin 3 → ℝ :=
  (1 - ramp q.2) • q.1

/-- The shrinking positions are positions. -/
theorem isPositionMap_shrunkPlace {I : ∀ i : Fin 3, IntSimplex (k i) 1}
    (h : IsTimeMap I (Prod.fst : (Fin 3 → ℝ) × (Fin (1 + 1) → ℝ) → Fin 3 → ℝ) Set.univ) :
    IsPositionMap I Prod.fst Set.univ shrunkPlace fun e => e.2.1 where
  le := le_rfl
  smooth := (contDiff_const.sub (contDiff_ramp.comp contDiff_snd)).smul contDiff_fst
  bounded := by
    obtain ⟨R, hR⟩ := h.bounded.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := R)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    have h₁ : ‖q.1‖ ≤ R := mem_closedBall_zero_iff.1 (hR ⟨q, hq, rfl⟩)
    obtain ⟨ht₀, ht₁⟩ : ramp q.2.1 ∈ Set.Icc (0 : ℝ) 1 := ramp_mem_Icc _
    rw [mem_closedBall_zero_iff]
    change ‖(1 - ramp q.2.1) • q.1‖ ≤ R
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht₁)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans h₁
  smooth_read := contDiff_fst.comp contDiff_snd
  read _ _ := rfl

/-- The data on the way from the flat strip to the box. -/
def widenTuple (ha : a < len 0) (hb : b < len 1)
    (g : ∀ i, Fin (k i + 1) →o Fin (roundLength (len 2) i + 1)) :
    FlatTuple (Cell.standard len) 1 k 1 3 :=
  have hU : (⋃ _ : Fin 1, (Set.univ : Set (SpacePoint 1))) = Set.univ := Set.iUnion_const _
  have h : IsTimeMap (fun i => (widenIntervals a b (len 2) i).reindex (g i)) Prod.fst Set.univ :=
    isTimeMap_fst fun i s => ⟨(widenIntervals_bounded a b (len 2) i s).1.trans
      ((widenIntervals a b (len 2) i).a_mono _ _ (Fin.zero_le _) s),
      ((widenIntervals a b (len 2) i).b_mono _ _ (Fin.le_last _) s).trans
        (widenIntervals_bounded a b (len 2) i s).2⟩
  { op := toVertex len 1
    I := fun i => (widenIntervals a b (len 2) i).reindex (g i)
    time := Prod.fst
    place := shrunkPlace
    read := fun e => e.2.1
    coord := widenCoord a b
    tube := gapTube a b (widenCoord a b)
    part := fun _ => Set.univ
    isOpen_part := fun _ => isOpen_univ
    disjoint := Subsingleton.pairwise
    isTimeMap := by rwa [hU]
    isPositionMap := by
      rw [hU]
      exact isPositionMap_shrunkPlace h
    isStraightPicture := isStraightPicture_gap_of_time _ ha hb contDiff_widenCoord rfl
        (fun q _ i hi => (coordinateSlope_widenCoord _ hi).symm ▸ inv_pos.2 (widenWidth_pos _))
        contDiff_fst (fun _ => rfl) (g 2)
        (congrArg (IntSimplex.reindex (g 2)) (IntSimplex.conv_self _ _)) fun q hq i hi j =>
          widen_avoids hq.2 hi (g i j) }

/-- The intervals of the flat strip do not depend on parameters. -/
theorem flatIntervals_spatial {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) (i : Fin 3) :
    (flatIntervals n l i).spatial f = flatIntervals n l' i :=
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- The intervals around a gap do not depend on parameters. -/
theorem gapIntervals_spatial {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) (i : Fin 3) :
    (gapIntervals a b n l i).spatial f = gapIntervals a b n l' i :=
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

section Ends

variable (ha : a < len 0) (hb : b < len 1)
  {g : ∀ i, Fin (k i + 1) →o Fin (roundLength (len 2) i + 1)} (hg : IsInnerSelection g)
  {f f' : Fin (0 + 1) →o Fin (1 + 1)}

/-- The first path ends where the second begins. -/
theorem straightenTuple_one (hf : f 0 = 1) (hf' : f' 0 = 0) :
    ((straightenTuple ha hb hg).spatial f).toTuple = ((widenTuple ha hb g).spatial f').toTuple := by
  have ht : ∀ s : ExtSimplex 0, ramp (ExtSimplex.pushforward f s.1) = 1 := fun s => by
    rw [ramp_vertex, hf]
    exact Nat.cast_one
  have ht' : ∀ s : ExtSimplex 0, ramp (ExtSimplex.pushforward f' s.1) = 0 := fun s => by
    rw [ramp_vertex, hf']
    exact Nat.cast_zero
  have hI : ∀ i, (straightenIntervals (len 2) i).spatial f = flatIntervals (len 2) 0 i := fun i =>
    (IntSimplex.conv_spatial f _ _ _).trans ((IntSimplex.conv_eq_right (fun j => by
      rw [Function.comp_apply, Subsingleton.elim (α := Fin 1) j 0, hf]
      exact Nat.cast_one) _ _).trans (flatIntervals_spatial f i))
  have hI' : ∀ i, (widenIntervals a b (len 2) i).spatial f' = flatIntervals (len 2) 0 i := fun i =>
    (IntSimplex.conv_spatial f' _ _ _).trans ((IntSimplex.conv_eq_left (fun j => by
      rw [Function.comp_apply, Subsingleton.elim (α := Fin 1) j 0, hf']
      exact Nat.cast_zero) _ _).trans (flatIntervals_spatial f' i))
  have hc : ∀ i t, ∀ s : ExtSimplex 0, ((straightenTuple ha hb hg).spatial f).coord i (t, s.1) =
      ((widenTuple ha hb g).spatial f').coord i (t, s.1) := fun i t s => by
    match i with
    | 0 =>
      change 4 * (a : ℝ) + (1 / 8)⁻¹ * (t - -7 / 16) = 4 * a + (t - ((1 - ramp
        (ExtSimplex.pushforward f' s.1)) * (-7 / 16) + ramp (ExtSimplex.pushforward f' s.1)
          * (4 * a))) / widenWidth (ExtSimplex.pushforward f' s.1)
      rw [widenWidth, ht']
      ring
    | 1 =>
      change 4 * (b : ℝ) + (1 / 8)⁻¹ * (t - 3 / 2) = 4 * b + (t - ((1 - ramp
        (ExtSimplex.pushforward f' s.1)) * (3 / 2) + ramp (ExtSimplex.pushforward f' s.1) *
          (4 * b))) / widenWidth (ExtSimplex.pushforward f' s.1)
      rw [widenWidth, ht']
      ring
    | 2 => rfl
  refine FlatTuple.toTuple_congr rfl (funext fun i => congrArg (IntSimplex.reindex (g i))
    ((hI i).trans (hI' i).symm)) (fun u s => ?_) (fun u s => ?_) hc (fun β => ?_) fun _ q _ => ?_
  · change ![(1 + ramp (ExtSimplex.pushforward f s.1)) / 2 * u 0,
      (1 - ramp (ExtSimplex.pushforward f s.1)) * (u 0 ^ 2 + u 1 ^ 2 - 1) +
        ramp (ExtSimplex.pushforward f s.1) * u 1, u 2] = u
    rw [ht]
    funext i
    match i with
    | 0 => exact (by ring : (1 + 1) / 2 * u 0 = u 0)
    | 1 => exact (by ring : (1 - 1) * (u 0 ^ 2 + u 1 ^ 2 - 1) + 1 * u 1 = u 1)
    | 2 => rfl
  · change u = (1 - ramp (ExtSimplex.pushforward f' s.1)) • u
    rw [ht', sub_zero, one_smul]
  · refine Set.ext fun q => ⟨fun hq => ⟨trivial, hq.2⟩, fun hq => ⟨?_, hq.2⟩⟩
    have h₁ : ((straightenIntervals (len 2) 1).spatial f).a (g 1 0) q.2 <
        (1 - ramp (ExtSimplex.pushforward f q.2.1)) * (q.1 0 ^ 2 + q.1 1 ^ 2 - 1) +
          ramp (ExtSimplex.pushforward f q.2.1) * q.1 1 := (hq.2 1).1
    rw [hI, ht, sub_self, zero_mul, zero_add, one_mul] at h₁
    have h₂ : (1 / 2 : ℝ) ≤ (flatIntervals (len 2) 0 1).a (g 1 0) q.2 :=
      (flatIntervals (len 2) 0 1).a_mono (1 : Fin 3) _ (Fin.one_le_of_ne_zero hg.2.2) q.2
    exact (one_half_pos.trans_le h₂).trans h₁
  · have hε : (0 : ℝ) < 1 / 8 := by norm_num
    change moveParam f q ∈ strandTube (1 / 8) (fun i _ => sidePlace i) ↔ _
    rw [← gapTube_strandCoord (a := a) (b := b) (χ := Prod.fst) hε]
    exact and_congr (iff_of_eq (congrArg (fun x => |x - 4 * (a : ℝ)| < 1) (hc 0 _ q.2)))
      (iff_of_eq (congrArg (fun x => |x - 4 * (b : ℝ)| < 1) (hc 1 _ q.2)))

/-- The operators that select intervals around the gap `(a, b)` of the standard cell. -/
def SelectsGap (a b : ℕ) (g : ∀ i, Fin (k i + 1) →o Fin (roundLength (len 2) i + 1))
    (e : ∀ i, Fin (k i + 1) →o Fin (len i + 1)) : Prop :=
  (∀ j, (e 0 j : ℕ) + 1 = a + (g 0 j : ℕ)) ∧ (∀ j, (e 1 j : ℕ) + 1 = b + (g 1 j : ℕ)) ∧ e 2 = g 2

/-- The intervals around the gap are those of the cell. -/
theorem SelectsGap.reindex_eq {e : ∀ i, Fin (k i + 1) →o Fin (len i + 1)} (he : SelectsGap a b g e)
    (i : Fin 3) : (gapIntervals a b (len 2) 0 i).reindex (g i) =
      ((Cell.standard len).I i).reindex (e i) := by
  match i with
  | 0 =>
    have h : ∀ j, ((e 0 j : ℕ) : ℝ) + 1 = a + ((g 0 j : ℕ) : ℝ) := fun j => by exact_mod_cast he.1 j
    refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
    · change 4 * ((a : ℝ) + ((g 0 j : ℕ) : ℝ)) - 7 = 4 * ((e 0 j : ℕ) : ℝ) - 3
      linarith [h j]
    · change 4 * ((a : ℝ) + ((g 0 j : ℕ) : ℝ)) - 5 = 4 * ((e 0 j : ℕ) : ℝ) - 1
      linarith [h j]
  | 1 =>
    have h : ∀ j, ((e 1 j : ℕ) : ℝ) + 1 = b + ((g 1 j : ℕ) : ℝ) := fun j => by
      exact_mod_cast he.2.1 j
    refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
    · change 4 * ((b : ℝ) + ((g 1 j : ℕ) : ℝ)) - 7 = 4 * ((e 1 j : ℕ) : ℝ) - 3
      linarith [h j]
    · change 4 * ((b : ℝ) + ((g 1 j : ℕ) : ℝ)) - 5 = 4 * ((e 1 j : ℕ) : ℝ) - 1
      linarith [h j]
  | 2 => exact congrArg (fun e => (HigherTangle.standardIntervals (len 2) 0).reindex e) he.2.2.symm

/-- The face of the box of a standard cell over selected intervals. -/
def boxFace (e : ∀ i, Fin (k i + 1) →o Fin (len i + 1)) : PictureTuple (Cell.standard len) 1 k 0 :=
  (boxPicture (IsBoxInside.refl (Cell.standard len))).reindex e

/-- The second path ends at the face of the box of the cell over the gap. -/
theorem widenTuple_one (hg : IsInnerSelection g) (hf : f 0 = 1)
    {e : ∀ i, Fin (k i + 1) →o Fin (len i + 1)} (he : SelectsGap a b g e) :
    ((widenTuple ha hb g).spatial f).toTuple = boxFace e := by
  have ht : ∀ s : ExtSimplex 0, ramp (ExtSimplex.pushforward f s.1) = 1 := fun s => by
    rw [ramp_vertex, hf]
    exact Nat.cast_one
  let X := (widenTuple ha hb g).spatial f
  have hI : X.I = fun i => ((Cell.standard len).I i).reindex (e i) := funext fun i =>
    (congrArg (IntSimplex.reindex (g i)) ((IntSimplex.conv_spatial f _ _ _).trans
      ((IntSimplex.conv_eq_right (fun j => by
        rw [Function.comp_apply, Subsingleton.elim (α := Fin 1) j 0, hf]
        exact Nat.cast_one) _ _).trans (gapIntervals_spatial f i)))).trans (he.reindex_eq i)
  have hplace : ∀ u, ∀ s : ExtSimplex 0, X.place (u, s.1) = 0 := fun u s => by
    change (1 - ramp (ExtSimplex.pushforward f s.1)) • u = 0
    rw [ht, sub_self, zero_smul]
  have hcoord : ∀ i t, ∀ s : ExtSimplex 0, X.coord i (t, s.1) = t := fun i t s => by
    match i with
    | 0 =>
      change 4 * (a : ℝ) + (t - ((1 - ramp (ExtSimplex.pushforward f s.1)) * (-7 / 16) +
        ramp (ExtSimplex.pushforward f s.1) * (4 * a))) /
          widenWidth (ExtSimplex.pushforward f s.1) = t
      rw [widenWidth, ht]
      ring
    | 1 =>
      change 4 * (b : ℝ) + (t - ((1 - ramp (ExtSimplex.pushforward f s.1)) * (3 / 2) +
        ramp (ExtSimplex.pushforward f s.1) * (4 * b))) /
          widenWidth (ExtSimplex.pushforward f s.1) = t
      rw [widenWidth, ht]
      ring
    | 2 => rfl
  have hzero : extendZero 3 (0 : Fin 3 → ℝ) = 0 := funext fun i => by simp [extendZero]
  refine Eq.trans ?_ (boxPicture_reindex _ e).symm
  refine PictureTuple.ext (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
    (Subtype.ext (Prod.ext hI (funext fun β => Set.ext fun z => ?_)))
    (funext fun β => Set.ext fun z => ?_)
  · have hpt : ∀ q v, flatPoint X.time X.place q v =
        ((((0 : ℕ → ℝ), q), ((0 : ℕ → ℝ), v)), ⟨PUnit.unit, WithLp.toLp 2 v⟩) := fun q v => by
      have h₁ : fderiv ℝ X.time (q.1, q.2.1) (v, 0) = v := by
        rw [fderiv_congr_fst (g := Prod.fst) (X.isTimeMap.smooth.differentiable (by simp) _)
          differentiableAt_fst fun _ => rfl, fderiv_fst]
        rfl
      have h₂ : fderiv ℝ X.place (q.1, q.2.1) (v, 0) = 0 := by
        rw [fderiv_congr_fst (g := fun _ => 0) (X.isPositionMap.smooth.differentiable (by simp) _)
          (differentiableAt_const _) fun u => hplace u q.2, fderiv_fun_const]
        rfl
      rw [flatPoint, h₁, h₂, hplace, hzero]
      rfl
    refine Iff.trans ?_ (mem_framedBox _ β z).symm
    change z ∈ (X.bordism β).graphInf ↔ _
    rw [FlatTuple.bordism, StrSimplex.graphInf_flat]
    constructor
    · rintro ⟨q, hq, v, rfl⟩
      rw [hpt]
      exact ⟨rfl, hI ▸ hq.2, rfl, rfl⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      refine ⟨z.1.1.2, ⟨trivial, hI ▸ h₂⟩, z.1.2.2, ?_⟩
      rw [hpt]
      exact Prod.ext (Prod.ext (Prod.ext h₁ rfl) (Prod.ext h₃ rfl)) h₄
  · have hsp : ∀ q, straightPoint X.time X.place X.coord q =
        (((0 : ℕ → ℝ), q), q.1, ContinuousMap.const _ 1) := fun q => by
      have h₁ : coordinateSlope X.coord (q.1, q.2.1) = 1 := funext fun i =>
        (fderiv_congr_fst (g := Prod.fst)
          ((X.isStraightPicture.smooth i).differentiable (by simp) _) differentiableAt_fst
            fun t => hcoord i t q.2).trans (by
            rw [fderiv_fst]
            rfl)
      have h₂ : coordinateMap X.coord (q.1, q.2.1) = q.1 := funext fun i => hcoord i _ q.2
      have h₃ : matrixLine (Matrix.diagonal 1) = ContinuousMap.const _ 1 :=
        ContinuousMap.ext fun t => by
          change (1 - (t : ℝ)) • Matrix.diagonal (1 : Fin 3 → ℝ) + (t : ℝ) • 1 = 1
          rw [show Matrix.diagonal (1 : Fin 3 → ℝ) = 1 from Matrix.diagonal_one, ← add_smul,
            sub_add_cancel, one_smul]
      rw [straightPoint, h₁, h₂, h₃, flatPlace, hplace, hzero]
      rfl
    have hop : X.op = OrderHom.id :=
      OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
    change z ∈ straightPoint X.time X.place X.coord '' (timeDomain X.I X.time (X.part β) ∩ X.tube) ↔
      _
    constructor
    · rintro ⟨q, hq, rfl⟩
      have h := X.isStraightPicture.mapsTo q ⟨⟨Set.mem_iUnion_of_mem β trivial, hq.1.2⟩, hq.2⟩
      rw [hsp]
      refine ⟨rfl, hI ▸ hq.1.2, ?_, rfl⟩
      have h' : coordinateTarget X.op X.coord q = (q.1, ExtSimplex.map OrderHom.id q.2) := by
        rw [coordinateTarget, hop]
        exact Prod.ext (funext fun i => hcoord i _ q.2) rfl
      exact (congrArg (· ∈ (Cell.standard len).tubeSpace) h').mp h
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      refine ⟨z.1.2, ⟨⟨trivial, hI ▸ h₂⟩, ?_⟩, (hsp _).trans ?_⟩
      · replace h₃ : (z.2.1, ExtSimplex.map OrderHom.id z.1.2.2) ∈
          (Cell.standard len).tubeSpace := h₃
        rw [h₄] at h₃
        obtain ⟨-, h₅, h₆⟩ := h₃
        have hbox : z.1.2 ∈ boxFamily fun i => (gapIntervals a b (len 2) 0 i).reindex (g i) := by
          rw [funext he.reindex_eq]
          exact h₂
        change |X.coord 0 (z.1.2.1 0, z.1.2.2.1) - 4 * a| < 1 ∧
          |X.coord 1 (z.1.2.1 1, z.1.2.2.1) - 4 * b| < 1
        rw [hcoord, hcoord]
        have hslab : ∀ {m n : ℕ} {x : ℝ}, m < n → (¬ ∃ j : Fin (n + 1), 4 * ((j : ℕ) : ℝ) - 3 ≤ x ∧
            x ≤ 4 * ((j : ℕ) : ℝ) - 1) → 4 * (m : ℝ) - 3 < x → x < 4 * (m : ℝ) + 3 →
              |x - 4 * m| < 1 := fun {m n x} hm hx h₁ h₂ => by
          have h₃ : ¬ x ≤ 4 * (m : ℝ) - 1 := fun h => hx ⟨⟨m, by omega⟩, h₁.le, h⟩
          have h₄ : ¬ 4 * (m : ℝ) + 1 ≤ x := fun h => hx ⟨⟨m + 1, by omega⟩, by
            push_cast
            linarith, by
            push_cast
            linarith⟩
          rw [abs_lt]
          constructor <;> by_contra h
          · exact h₃ (by linarith)
          · exact h₄ (by linarith)
        have h₇ : (1 : ℝ) ≤ ((g 0 0 : ℕ) : ℝ) := by exact_mod_cast (hg.1 : (1 : ℕ) ≤ (g 0 0 : ℕ))
        have h₈ : ((g 0 (Fin.last _) : ℕ) : ℝ) ≤ 2 := by
          exact_mod_cast (hg.2.1 : (g 0 (Fin.last _) : ℕ) ≤ 2)
        have h₉ : (1 : ℝ) ≤ ((g 1 0 : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => hg.2.2 (Fin.ext h)
        have h₁₀ : ((g 1 (Fin.last _) : ℕ) : ℝ) ≤ 2 := by
          exact_mod_cast Nat.lt_succ_iff.1 (g 1 (Fin.last _)).2
        have h₁₁ : 4 * ((a : ℝ) + ((g 0 0 : ℕ) : ℝ)) - 7 < z.1.2.1 0 ∧
            z.1.2.1 0 < 4 * ((a : ℝ) + ((g 0 (Fin.last _) : ℕ) : ℝ)) - 5 := hbox 0
        have h₁₂ : 4 * ((b : ℝ) + ((g 1 0 : ℕ) : ℝ)) - 7 < z.1.2.1 1 ∧
            z.1.2.1 1 < 4 * ((b : ℝ) + ((g 1 (Fin.last _) : ℕ) : ℝ)) - 5 := hbox 1
        exact ⟨hslab ha h₅ (by linarith) (by linarith), hslab hb h₆ (by linarith) (by linarith)⟩
      · exact Prod.ext (Prod.ext h₁.symm rfl) h₄.symm

end Ends

/-- **A strip with a strand lies in the component of the box of its gap.** -/
theorem π₀_roundStrip (ha : a < len 0) (hb : b < len 1) {K : (Fin 3 → SimplexCategory)ᵒᵖ}
    {g : ∀ i, Fin ((K.unop i).len + 1) →o Fin (roundLength (len 2) i + 1)}
    (hg : IsInnerSelection g) {e : ∀ i, Fin ((K.unop i).len + 1) →o Fin (len i + 1)}
    (he : SelectsGap a b g e) :
    SSet.π₀.mk (X := (pictureTuples (Cell.standard len) 1).obj K) (roundStrip ha hb hg) =
      SSet.π₀.mk (X := (pictureTuples (Cell.standard len) 1).obj K) (boxFace e) :=
  (congrArg _ (straightenTuple_zero ha hb hg rfl).symm).trans
    ((straightenTuple ha hb hg).π₀_mk_eq.trans ((congrArg _ (straightenTuple_one ha hb hg rfl
      rfl)).trans ((widenTuple ha hb g).π₀_mk_eq.trans (congrArg _
        (widenTuple_one ha hb hg rfl he)))))

end Supplements
