import Canon.Lemmas.Bordism.Higher.ConstantIntervals
import Canon.Lemmas.Supplements.CobordismAction.FlatFaces
import Canon.Lemmas.Supplements.CobordismAction.StraightStrand

/-!
# A strand in a disc, an annulus and a strip

The space `ℝ³` has the times half the first coordinate, the square of the distance from the last
axis less one, and the last coordinate; it carries a strand parallel to the last axis.  Cut at three
intervals in the second direction, it is a bowl without strand and an annulus with the strand, which
together are a disc with the strand.  Cut at four intervals in the first direction, the annulus
consists of arcs on the left, a middle part and arcs on the right; the middle part has two sides, of
which one has the strand, and all the rest has none.

## Main definitions

* `Supplements.roundTime`, `Supplements.roundIntervals`: the times and the intervals.
* `Supplements.roundPlane hg`: the framed bordism with the cuts selected by `g`.
* `Supplements.roundStrand ha hb hg`: the same with a strand through the gap `(a, b)` of a
  standard cell.
* `Supplements.roundSides ha hb hg`: the two sides of the middle part.

## Main results

* `Supplements.roundStrand_reindex`, `Supplements.roundSides_reindex`: the faces.
* `Supplements.roundStrand_eq_empty`: the faces without strand.
* `Supplements.roundSides_gamma`: the two sides together are the middle part.
* `Supplements.roundSides_gamma_eq_empty`: the second side has no strand.
-/

open scoped ContDiff Topology
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l m n : ℕ} {k len : Fin 3 → ℕ}

/-- The times on `ℝ³`: half the first coordinate, the square of the distance from the last axis less
one, and the last coordinate. -/
def roundTime (q : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)) : Fin 3 → ℝ :=
  ![q.1 0 / 2, q.1 0 ^ 2 + q.1 1 ^ 2 - 1, q.1 2]

/-- The times are smooth. -/
theorem contDiff_roundTime : ContDiff ℝ ∞ (roundTime (l := l)) := by
  refine contDiff_pi.2 fun i => ?_
  have h : ∀ i, ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) => q.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  fin_cases i
  exacts [(h 0).div_const 2, (((h 0).pow 2).add ((h 1).pow 2)).sub contDiff_const, h 2]

/-- The derivative of the times in a direction of `ℝ³`. -/
theorem fderiv_roundTime (q : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)) (v : Fin 3 → ℝ) :
    fderiv ℝ roundTime q (v, 0) =
      ![v 0 / 2, 2 * q.1 0 * v 0 + 2 * q.1 1 * v 1, v 2] := by
  have h := hasFDerivAt_pi'.1 ((contDiff_roundTime.differentiable (by simp)) q).hasFDerivAt
  have p : ∀ i, HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) => q.1 i)
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)) q := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin (l + 1) → ℝ))).hasFDerivAt
  funext i
  fin_cases i
  · exact (DFunLike.congr_fun ((h 0).unique ((p 0).mul_const 2⁻¹)) (v, 0)).trans (by
      simp [div_eq_inv_mul])
  · exact (DFunLike.congr_fun ((h 1).unique ((((p 0).pow 2).add ((p 1).pow 2)).sub_const 1))
      (v, 0)).trans (by simp)
  · exact DFunLike.congr_fun ((h 2).unique (p 2)) (v, 0)

/-- The times are independent where the second coordinate is not zero. -/
theorem exists_fderiv_roundTime_eq {q : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)} (hq : q.1 1 ≠ 0)
    (w : Fin 3 → ℝ) : ∃ v : Fin 3 → ℝ, ∀ j, fderiv ℝ roundTime q (v, 0) j = w j := by
  refine ⟨![2 * w 0, (w 1 - 4 * q.1 0 * w 0) / (2 * q.1 1), w 2], fun j => ?_⟩
  rw [fderiv_roundTime]
  match j with
  | 0 => exact mul_div_cancel_left₀ (w 0) two_ne_zero
  | 1 =>
    change 2 * q.1 0 * (2 * w 0) + 2 * q.1 1 * ((w 1 - 4 * q.1 0 * w 0) / (2 * q.1 1)) = w 1
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hq)]
    ring
  | 2 => rfl

/-- The numbers of the intervals. -/
abbrev roundLength (n : ℕ) : Fin 3 → ℕ := ![3, 2, n]

/-- The intervals of the first direction: two beyond the disc, and between them two that cut the
annulus. -/
def crossIntervals (l : ℕ) : IntSimplex 3 l :=
  .constant ![-2, -11 / 32, -1 / 8, 1] ![-1, -5 / 16, 1 / 8, 2]
    (by norm_num [Fin.forall_fin_succ])
    (Fin.monotone_iff_le_succ.2 (by norm_num [Fin.forall_fin_succ]))
    (Fin.monotone_iff_le_succ.2 (by norm_num [Fin.forall_fin_succ]))

/-- The intervals of the second direction: below the disc, between the inner disc and the annulus,
and the outer one. -/
def levelIntervals (l : ℕ) : IntSimplex 2 l :=
  .constant ![-3, -1 / 2, 2] ![-2, 1 / 2, 3]
    (by norm_num [Fin.forall_fin_succ])
    (Fin.monotone_iff_le_succ.2 (by norm_num [Fin.forall_fin_succ]))
    (Fin.monotone_iff_le_succ.2 (by norm_num [Fin.forall_fin_succ]))

/-- The intervals of all directions; the last has the standard ones. -/
def roundIntervals (n l : ℕ) : ∀ i : Fin 3, IntSimplex (roundLength n i) l
  | 0 => crossIntervals l
  | 1 => levelIntervals l
  | 2 => HigherTangle.standardIntervals n l

/-- The intervals do not depend on parameters. -/
theorem roundIntervals_spatial {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) (i : Fin 3) :
    (roundIntervals n l i).spatial f = roundIntervals n l' i :=
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

section Selection

variable {g : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1)} {q : SpacePoint l}

/-- The points with times in a box of selected intervals are close to the last axis. -/
theorem add_sq_lt_four
    (hq : flatTime roundTime q ∈ boxFamily fun i => (roundIntervals n l i).reindex (g i)) :
    q.1 0 ^ 2 + q.1 1 ^ 2 < 4 := by
  have h : q.1 0 ^ 2 + q.1 1 ^ 2 - 1 < 3 :=
    (hq 1).2.trans_le ((roundIntervals n l 1).b_mono _ _ (Fin.le_last _) q.2)
  linarith

/-- The heights of the points with times in a box of selected intervals. -/
theorem height_mem_Ioo
    (hq : flatTime roundTime q ∈ boxFamily fun i => (roundIntervals n l i).reindex (g i)) :
    q.1 2 ∈ Set.Ioo (-3 : ℝ) (4 * n - 1) := by
  have h₁ : 4 * (((0 : Fin (n + 1)) : ℕ) : ℝ) - 3 < q.1 2 :=
    ((roundIntervals n l 2).a_mono _ _ (Fin.zero_le _) q.2).trans_lt (hq 2).1
  have h₂ : q.1 2 < 4 * (((Fin.last n : Fin (n + 1)) : ℕ) : ℝ) - 1 :=
    (hq 2).2.trans_le ((roundIntervals n l 2).b_mono _ _ (Fin.le_last _) q.2)
  rw [Fin.val_zero, Nat.cast_zero] at h₁
  rw [Fin.val_last] at h₂
  exact ⟨by linarith, h₂⟩

/-- The inner intervals of the first direction are selected only over the annulus, or where there
are no points. -/
def IsRoundSelection (g : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1)) : Prop :=
  (∀ j, g 0 j = (0 : Fin 4) ∨ g 0 j = (3 : Fin 4)) ∨ g 1 0 ≠ (0 : Fin 3) ∨
    g 1 (Fin.last _) = (0 : Fin 3)

/-- Over the annulus the points are away from the last axis. -/
theorem half_lt_of_ne_zero (hg : g 1 0 ≠ (0 : Fin 3))
    (hq : flatTime roundTime q ∈ boxFamily fun i => (roundIntervals n l i).reindex (g i)) :
    1 / 2 < q.1 0 ^ 2 + q.1 1 ^ 2 := by
  have h : (-1 / 2 : ℝ) < q.1 0 ^ 2 + q.1 1 ^ 2 - 1 :=
    ((levelIntervals l).a_mono 1 _ (Fin.one_le_of_ne_zero hg) q.2).trans_lt (hq 1).1
  linarith

/-- The times over selected intervals are independent at the cuts. -/
theorem isTimeMap_round (hg : IsRoundSelection g) {D : Set (SpacePoint l)} (hD : IsOpen D)
    (hall : ∀ q : SpacePoint l, flatTime roundTime q ∈
      boxFamily (fun i => (roundIntervals n l i).reindex (g i)) → q ∈ D) :
    IsTimeMap (fun i => (roundIntervals n l i).reindex (g i)) roundTime D where
  smooth := contDiff_roundTime
  isOpen := hD
  isClosed q _ hq := hall q hq
  bounded := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 4 * n + 3)).subset ?_
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    have h₁ := add_sq_lt_four hq
    obtain ⟨h₂, h₃⟩ := height_mem_Ioo hq
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h : ∀ a b : ℝ, a ^ 2 + b ^ 2 < 4 → |a| ≤ 4 * n + 3 := fun a b h =>
      abs_le.2 ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun i => match i with
      | 0 => h _ _ h₁
      | 1 => h _ _ ((add_comm _ _).trans_lt h₁)
      | 2 => abs_le.2 ⟨by linarith, by linarith⟩
  cut i j q hq h₁ h₂ w := by
    have hlt := add_sq_lt_four hq.2
    simp only [fderiv_roundTime]
    match i with
    | 0 =>
      change (crossIntervals l).a (g 0 j) q.2 ≤ q.1 0 / 2 at h₁
      change q.1 0 / 2 ≤ (crossIntervals l).b (g 0 j) q.2 at h₂
      have hinner : g 0 j ≠ (0 : Fin 4) ∧ g 0 j ≠ (3 : Fin 4) ∧ |q.1 0| ≤ 11 / 16 := by
        generalize g 0 j = x at h₁ h₂
        change Fin 4 at x
        fin_cases x
        · change q.1 0 / 2 ≤ -1 at h₂
          nlinarith [sq_nonneg (q.1 1)]
        · change -11 / 32 ≤ q.1 0 / 2 at h₁
          change q.1 0 / 2 ≤ -5 / 16 at h₂
          exact ⟨(by decide : (1 : Fin 4) ≠ 0), (by decide : (1 : Fin 4) ≠ 3),
            abs_le.2 ⟨by linarith, by linarith⟩⟩
        · change -1 / 8 ≤ q.1 0 / 2 at h₁
          change q.1 0 / 2 ≤ 1 / 8 at h₂
          exact ⟨(by decide : (2 : Fin 4) ≠ 0), (by decide : (2 : Fin 4) ≠ 3),
            abs_le.2 ⟨by linarith, by linarith⟩⟩
        · change 1 ≤ q.1 0 / 2 at h₁
          nlinarith [sq_nonneg (q.1 1)]
      obtain ⟨h₀, h₃, habs⟩ := hinner
      have hne : q.1 1 ≠ 0 := by
        intro h
        have hsq : q.1 0 ^ 2 ≤ (11 / 16) ^ 2 := sq_le_sq' (abs_le.1 habs).1 (abs_le.1 habs).2
        rcases hg with hg | hg | hg
        · exact (hg j).elim h₀ h₃
        · have := half_lt_of_ne_zero hg hq.2
          rw [h] at this
          linarith
        · have : q.1 0 ^ 2 + q.1 1 ^ 2 - 1 < (levelIntervals l).b (g 1 (Fin.last _)) q.2 :=
            (hq.2 1).2
          rw [hg] at this
          change _ < (-2 : ℝ) at this
          nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
      obtain ⟨v, hv⟩ := exists_fderiv_roundTime_eq (q := (q.1, q.2.1)) hne w
      exact ⟨v, fun j _ => (congrFun (fderiv_roundTime _ v) j).symm.trans (hv j)⟩
    | 1 =>
      have hpos : 0 < q.1 0 ^ 2 + q.1 1 ^ 2 := by
        change (levelIntervals l).a (g 1 j) q.2 ≤ q.1 0 ^ 2 + q.1 1 ^ 2 - 1 at h₁
        change q.1 0 ^ 2 + q.1 1 ^ 2 - 1 ≤ (levelIntervals l).b (g 1 j) q.2 at h₂
        generalize g 1 j = x at h₁ h₂
        change Fin 3 at x
        fin_cases x
        · change _ ≤ (-2 : ℝ) at h₂
          nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
        · change (-1 / 2 : ℝ) ≤ _ at h₁
          linarith
        · change (2 : ℝ) ≤ _ at h₁
          linarith
      let r := w 1 / (2 * (q.1 0 ^ 2 + q.1 1 ^ 2))
      refine ⟨![r * q.1 0, r * q.1 1, w 2], fun j' hj => ?_⟩
      match j' with
      | 0 => exact absurd hj (by decide)
      | 1 =>
        change 2 * q.1 0 * (r * q.1 0) + 2 * q.1 1 * (r * q.1 1) = w 1
        rw [← div_mul_cancel₀ (w 1) (mul_pos two_pos hpos).ne']
        ring
      | 2 => rfl
    | 2 =>
      refine ⟨![0, 0, w 2], fun j' hj => ?_⟩
      match j' with
      | 0 => exact absurd hj (by decide)
      | 1 => exact absurd hj (by decide)
      | 2 => rfl

/-- The tube of a strand at the place `c` avoids the cuts of the first two directions. -/
def TubeAvoids (g : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1))
    (c : Fin 2 → (Fin (l + 1) → ℝ) → ℝ) : Prop :=
  ∀ q : SpacePoint l, q ∈ strandTube (1 / 8) c → ∀ i ≠ 2, ∀ j,
    ¬ (((roundIntervals n l i).reindex (g i)).a j q.2 ≤ roundTime (q.1, q.2.1) i ∧
      roundTime (q.1, q.2.1) i ≤ ((roundIntervals n l i).reindex (g i)).b j q.2)

/-- Parts of `ℝ³` with the round times over selected intervals, and a strand through the gap
`(a, b)` of a standard cell at the place `c`. -/
def roundTuple {a b : ℕ} (ha : a < len 0) (hb : b < len 1)
    {g : ∀ i, Fin (k i + 1) →o Fin (roundLength (len 2) i + 1)} (hg : IsRoundSelection g)
    {part : Fin m → Set (SpacePoint l)} (hpart : ∀ β, IsOpen (part β))
    (hdisj : Pairwise (Function.onFun Disjoint part))
    (hall : ∀ q : SpacePoint l, flatTime roundTime q ∈
      boxFamily (fun i => (roundIntervals (len 2) l i).reindex (g i)) → q ∈ ⋃ β, part β)
    {c : Fin 2 → (Fin (l + 1) → ℝ) → ℝ} (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hcut : TubeAvoids g c) :
    FlatTuple (Cell.standard len) m k l 3 :=
  have h := isTimeMap_round hg (isOpen_iUnion hpart) hall
  { op := ⟨fun _ => 0, monotone_const⟩
    I := fun i => (roundIntervals (len 2) l i).reindex (g i)
    time := roundTime
    place := Prod.fst
    read := Prod.fst
    coord := strandCoord a b (1 / 8) c Prod.fst
    tube := strandTube (1 / 8) c
    part := part
    isOpen_part := hpart
    disjoint := hdisj
    isTimeMap := h
    isPositionMap := h.isPositionMap
    isStraightPicture := by
      have hε : (0 : ℝ) < 1 / 8 := by norm_num
      rw [← gapTube_strandCoord (a := a) (b := b) (χ := Prod.fst) hε]
      exact isStraightPicture_gap_of_time _ ha hb (contDiff_strandCoord hc contDiff_fst) rfl
        (fun q _ i hi => (coordinateSlope_strandCoord hc _ hi).symm ▸ inv_pos.2 hε)
        contDiff_roundTime (fun _ => rfl) (g 2) rfl fun q hq =>
          hcut q (gapTube_strandCoord (a := a) (b := b) (χ := Prod.fst) hε ▸ hq.2) }

end Selection

/-- A place over the second gap of the first direction and the second gap of the second. -/
def sidePlace : Fin 2 → ℝ :=
  ![-7 / 16, 3 / 2]

/-- The tube of a strand at this place avoids all cuts. -/
theorem tubeAvoids_sidePlace (g : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1)) :
    TubeAvoids (l := l) g fun i _ => sidePlace i := by
  rintro q ⟨h₀, h₁⟩ i hi j ⟨h₂, h₃⟩
  change |q.1 0 - -7 / 16| < 1 / 8 at h₀
  change |q.1 1 - 3 / 2| < 1 / 8 at h₁
  rw [abs_lt] at h₀ h₁
  match i with
  | 0 =>
    change (crossIntervals l).a (g 0 j) q.2 ≤ q.1 0 / 2 at h₂
    change q.1 0 / 2 ≤ (crossIntervals l).b (g 0 j) q.2 at h₃
    generalize g 0 j = x at h₂ h₃
    change Fin 4 at x
    fin_cases x
    · change _ ≤ (-1 : ℝ) at h₃
      linarith
    · change _ ≤ (-5 / 16 : ℝ) at h₃
      linarith
    · change (-1 / 8 : ℝ) ≤ _ at h₂
      linarith
    · change (1 : ℝ) ≤ _ at h₂
      linarith
  | 1 =>
    change (levelIntervals l).a (g 1 j) q.2 ≤ q.1 0 ^ 2 + q.1 1 ^ 2 - 1 at h₂
    change q.1 0 ^ 2 + q.1 1 ^ 2 - 1 ≤ (levelIntervals l).b (g 1 j) q.2 at h₃
    have h₄ : q.1 0 ^ 2 + q.1 1 ^ 2 - 1 < 2 := by nlinarith
    have h₅ : 1 / 2 < q.1 0 ^ 2 + q.1 1 ^ 2 - 1 := by nlinarith
    generalize g 1 j = x at h₂ h₃
    change Fin 3 at x
    fin_cases x
    · change _ ≤ (-2 : ℝ) at h₃
      linarith
    · change _ ≤ (1 / 2 : ℝ) at h₃
      linarith
    · change (2 : ℝ) ≤ _ at h₂
      linarith
  | 2 => exact hi rfl

/-- The operator on the parameters of a standard cell. -/
abbrev toVertex (len : Fin 3 → ℕ) (l : ℕ) : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1) :=
  ⟨fun _ => 0, monotone_const⟩

section Vertices

variable {a b : ℕ} (ha : a < len 0) (hb : b < len 1) {k' : Fin 3 → ℕ}
  {g : ∀ i, Fin (k i + 1) →o Fin (roundLength (len 2) i + 1)}
  (e : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))

/-- Selections of selected intervals. -/
theorem IsRoundSelection.comp (hg : IsRoundSelection g) :
    IsRoundSelection fun i => (g i).comp (e i) := by
  rcases hg with hg | hg | hg
  · exact .inl fun j => hg (e 0 j)
  · refine .inr (.inl fun h => hg ?_)
    exact le_antisymm (((g 1).monotone (Fin.zero_le _)).trans_eq h) (Fin.zero_le _)
  · refine .inr (.inr ?_)
    exact le_antisymm (((g 1).monotone (Fin.le_last _)).trans_eq hg) (Fin.zero_le _)

/-- The strand in the plane with the round times, cut at selected intervals. -/
def roundStrand (hg : IsRoundSelection g) : PictureTuple (Cell.standard len) 1 k 0 :=
  (roundTuple ha hb hg (part := fun _ => Set.univ) (fun _ => isOpen_univ) Subsingleton.pairwise
    (fun _ _ => Set.mem_iUnion_of_mem 0 trivial) (fun _ => contDiff_const)
    (tubeAvoids_sidePlace g)).toTuple

/-- The strand at fewer cuts. -/
theorem roundStrand_reindex (hg : IsRoundSelection g) :
    (roundStrand ha hb hg).reindex e = roundStrand ha hb (hg.comp e) :=
  (FlatTuple.toTuple_reindex _ e).symm.trans rfl

/-- The points of the strand lie between the inner intervals of the first direction and between the
last two of the second. -/
theorem mem_strandTube_sidePlace {q : SpacePoint l}
    (hq : q ∈ strandTube (1 / 8) fun i _ => sidePlace i) :
    q.1 0 / 2 ∈ Set.Ioo (-5 / 16 : ℝ) (-1 / 8) ∧
      q.1 0 ^ 2 + q.1 1 ^ 2 - 1 ∈ Set.Ioo (1 / 2 : ℝ) 2 := by
  obtain ⟨h₀, h₁⟩ := hq
  change |q.1 0 - -7 / 16| < 1 / 8 at h₀
  change |q.1 1 - 3 / 2| < 1 / 8 at h₁
  rw [abs_lt] at h₀ h₁
  exact ⟨⟨by linarith, by linarith⟩, by nlinarith, by nlinarith⟩

/-- The selected intervals span a box without points of the strand. -/
def MissesStrand (g : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1)) : Prop :=
  g 0 (Fin.last _) ≤ (1 : Fin 4) ∨ (2 : Fin 4) ≤ g 0 0 ∨ g 1 (Fin.last _) ≤ (1 : Fin 3) ∨
    (2 : Fin 3) ≤ g 1 0

/-- Such a box has no points of the strand. -/
theorem MissesStrand.notMem {g : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1)}
    (h : MissesStrand g) {q : SpacePoint l}
    (hq : flatTime roundTime q ∈ boxFamily fun i => (roundIntervals n l i).reindex (g i)) :
    q ∉ strandTube (1 / 8) fun i _ => sidePlace i := by
  intro hU
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := mem_strandTube_sidePlace hU
  rcases h with h | h | h | h
  · have : q.1 0 / 2 < -5 / 16 := (hq 0).2.trans_le ((crossIntervals l).b_mono _ _ h q.2)
    linarith
  · have : -1 / 8 < q.1 0 / 2 := ((crossIntervals l).a_mono _ _ h q.2).trans_lt (hq 0).1
    linarith
  · have : q.1 0 ^ 2 + q.1 1 ^ 2 - 1 < 1 / 2 :=
      (hq 1).2.trans_le ((levelIntervals l).b_mono _ _ h q.2)
    linarith
  · have : 2 < q.1 0 ^ 2 + q.1 1 ^ 2 - 1 :=
      ((levelIntervals l).a_mono _ _ h q.2).trans_lt (hq 1).1
    linarith

/-- The framed plane with the round times, cut at selected intervals. -/
def roundPlane (l : ℕ) {g : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1)}
    (hg : IsRoundSelection g) : FramedTuple 1 k l :=
  have h := isTimeMap_round (l := l) hg isOpen_univ fun _ _ => trivial
  ⟨(fun i => (roundIntervals n l i).reindex (g i), fun _ => (StrSimplex.flat h
    h.isPositionMap).graphInf), ⟨3, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- Where the strand is missed, there is only the framed plane. -/
theorem roundStrand_eq_empty (hg : IsRoundSelection g) (h : MissesStrand g) :
    roundStrand ha hb hg = PictureTuple.empty (Cell.standard len) (toVertex len 0)
      (roundPlane 0 hg) := by
  refine (FlatTuple.toTuple_eq_empty _ fun q hq => h.notMem hq.2).trans
    (congrArg (PictureTuple.empty _ _) ?_)
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  refine (StrSimplex.graphInf_flat _ _).trans (Eq.trans ?_ (StrSimplex.graphInf_flat _ _).symm)
  rfl

/-- Only the inner intervals of the first direction are selected, and only over the annulus. -/
def IsInnerSelection (g : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1)) : Prop :=
  (1 : Fin 4) ≤ g 0 0 ∧ g 0 (Fin.last _) ≤ (2 : Fin 4) ∧ g 1 0 ≠ (0 : Fin 3)

/-- The two sides of the plane. -/
def planeSides (l : ℕ) : Fin 2 → Set (SpacePoint l) :=
  ![{q | 0 < q.1 1}, {q | q.1 1 < 0}]

/-- The sides are open. -/
theorem isOpen_planeSides (β : Fin 2) : IsOpen (planeSides l β) := by
  have h : Continuous fun q : SpacePoint l => q.1 1 := (continuous_apply 1).comp continuous_fst
  match β with
  | 0 => exact isOpen_lt continuous_const h
  | 1 => exact isOpen_lt h continuous_const

/-- The sides are disjoint. -/
theorem disjoint_planeSides : Pairwise (Function.onFun Disjoint (planeSides l)) := by
  have h : Disjoint (planeSides l 0) (planeSides l 1) :=
    Set.disjoint_left.2 fun q (h₀ : 0 < q.1 1) (h₁ : q.1 1 < 0) => lt_asymm h₀ h₁
  intro β γ hβγ
  match β, γ with
  | 0, 0 => exact absurd rfl hβγ
  | 0, 1 => exact h
  | 1, 0 => exact h.symm
  | 1, 1 => exact absurd rfl hβγ

/-- Between the inner intervals the annulus has two sides. -/
theorem IsInnerSelection.mem_planeSides
    {g : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1)} (hg : IsInnerSelection g)
    {q : SpacePoint l}
    (hq : flatTime roundTime q ∈ boxFamily fun i => (roundIntervals n l i).reindex (g i)) :
    q ∈ ⋃ β, planeSides l β := by
  have h₀ : -11 / 32 < q.1 0 / 2 := ((crossIntervals l).a_mono _ _ hg.1 q.2).trans_lt (hq 0).1
  have h₁ : q.1 0 / 2 < 1 / 8 := (hq 0).2.trans_le ((crossIntervals l).b_mono _ _ hg.2.1 q.2)
  have h₂ := half_lt_of_ne_zero hg.2.2 hq
  have h₃ : q.1 1 ≠ 0 := fun h => by
    rw [h] at h₂
    nlinarith
  exact Set.mem_iUnion.2 (h₃.lt_or_gt.elim (fun h => ⟨1, h⟩) fun h => ⟨0, h⟩)

/-- Inner selections are allowed. -/
theorem IsInnerSelection.isRoundSelection
    {g : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1)} (hg : IsInnerSelection g) :
    IsRoundSelection g :=
  .inr (.inl hg.2.2)

/-- Selections of inner selected intervals. -/
theorem IsInnerSelection.comp (hg : IsInnerSelection g) :
    IsInnerSelection fun i => (g i).comp (e i) :=
  ⟨hg.1.trans ((g 0).monotone (Fin.zero_le _)), ((g 0).monotone (Fin.le_last _)).trans hg.2.1,
    fun h => hg.2.2 (le_antisymm (((g 1).monotone (Fin.zero_le _)).trans_eq h) (Fin.zero_le _))⟩

/-- The two sides of the annulus between the inner intervals, the first with the strand. -/
def roundSides (hg : IsInnerSelection g) : PictureTuple (Cell.standard len) 2 k 0 :=
  (roundTuple ha hb hg.isRoundSelection isOpen_planeSides disjoint_planeSides
    (fun _ hq => hg.mem_planeSides hq) (fun _ => contDiff_const) (tubeAvoids_sidePlace g)).toTuple

/-- Together the two sides are the part of the plane with the strand. -/
theorem roundSides_gamma (hg : IsInnerSelection g) {f : Fin (2 + 1) → Fin (1 + 1)}
    (h₁ : f 1 = 1) (h₂ : f 2 = 1) :
    (roundSides ha hb hg).gamma f = roundStrand ha hb hg.isRoundSelection := by
  refine (FlatTuple.toTuple_gamma _ f).symm.trans
    (FlatTuple.toTuple_congr rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun β => ?_) fun _ _ _ => Iff.rfl)
  refine Set.ext fun q => ⟨fun hq => ⟨trivial, hq.2⟩, fun hq => ⟨?_, hq.2⟩⟩
  obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 (hg.mem_planeSides hq.2)
  obtain rfl := Subsingleton.elim β 0
  refine Set.mem_iUnion₂.2 ⟨γ, ?_, hγ⟩
  match γ with
  | 0 => exact h₁
  | 1 => exact h₂

/-- The two sides at fewer cuts. -/
theorem roundSides_reindex (hg : IsInnerSelection g) :
    (roundSides ha hb hg).reindex e = roundSides ha hb (hg.comp e) :=
  (FlatTuple.toTuple_reindex _ e).symm.trans rfl

/-- The second side alone is without strand. -/
theorem roundSides_gamma_eq_empty (hg : IsInnerSelection g) {m : ℕ} {f : Fin (2 + 1) → Fin (m + 1)}
    (h₁ : f 1 = 0) : ∃ p, (roundSides ha hb hg).gamma f =
      PictureTuple.empty (Cell.standard len) (toVertex len 0) p := by
  refine ⟨_, (FlatTuple.toTuple_gamma _ f).symm.trans (FlatTuple.toTuple_eq_empty _ ?_)⟩
  rintro q ⟨hq, -⟩ ⟨-, hU⟩
  obtain ⟨j, hq⟩ := Set.mem_iUnion.1 hq
  obtain ⟨β, hβ, hq⟩ := Set.mem_iUnion₂.1 hq
  match β with
  | 0 => exact Fin.succ_ne_zero j (hβ.symm.trans h₁)
  | 1 =>
    change |q.1 1 - 3 / 2| < 1 / 8 at hU
    change q.1 1 < 0 at hq
    linarith [(abs_lt.1 hU).1]

end Vertices

end Supplements
