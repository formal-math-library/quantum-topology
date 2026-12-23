/-
Windows of strands across the cut and the pieces at them.
-/
import Canon.Lemmas.Skein.SLnCut.CutWindow
import Canon.Lemmas.Skein.SLnCut.Reframe
import Canon.Lemmas.Skein.SLnCut.StrandSplice
import Canon.Lemmas.Skein.SLnCut.LiftsCrossings

/-!
# Windows of strands across the cut

In the image of a box under a wall disc times a change of heights a drawing with crossings
consists of strands crossing the wall, each of which follows, after an affine change of the time
and up to a constant factor of the framing, one leg on each side.  Every crossing of the drawing
is then an end of a piece on each side, and the pieces, reframed near these ends, follow the legs
exactly: they form a cut drawing with a window.

## Main definitions

* `Skein.WallTangle.IsWindowStrands`: windows of strands across the cut.
* `Skein.WallTangle.IsWindowEnd`: the ends of pieces at the crossings of the window.
* `Skein.WallTangle.windowCut`: the pieces reframed near these ends.

## Main results

* `Skein.WallTangle.IsWindowStrands.isCutWindow`: the cut drawing with a window.
* `Skein.WallTangle.IsWindowStrands.webFrames_windowCut`: its oriented framed points.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture CutCurve SLnCut

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE N k : ℕ}

/-- The end of a piece at a crossing run through with the speed `d` which is on the first side. -/
def sideEnd (d : ℝ) : Bool :=
  decide (d < 0)

/-- The sign of the first-side end times the absolute speed is the speed. -/
theorem abs_mul_endSign (d : ℝ) : (bif sideEnd d then (-1 : ℝ) else 1) * |d| = d := by
  rcases lt_or_ge d 0 with h | h
  · simp [sideEnd, h, abs_of_neg h]
  · simp [sideEnd, h.not_gt, abs_of_nonneg h]

/-- The sign of the other end times the absolute speed is the negated speed. -/
theorem abs_mul_endSign_not (d : ℝ) : (bif !sideEnd d then (-1 : ℝ) else 1) * |d| = -d := by
  rcases lt_or_ge d 0 with h | h
  · simp [sideEnd, h, abs_of_neg h]
  · simp [sideEnd, h.not_gt, abs_of_nonneg h]

/-- In the box of the wall disc `φ` and the change of heights `f` the drawing `c`, `e` consists
of strands: the strand `i` crosses the wall at the time `τ i` of the curve `κ i`; run through
with the speed `d i`, it follows a leg of `T` on the side `x₀ ≥ 0` and, after the half turn, one
of `T'` on the other side, with `ρ i` times their framings; it crosses the wall only there for
`9 |d i|` before and after, and no other crossing over the wall component of the box has a height
of the box. -/
structure IsWindowStrands (A : Set S) (φ : EuclideanSpace ℝ (Fin 2) → S) (f : ℝ → ℝ)
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (κ : Fin k → Fin nC ⊕ Fin nE) (τ d ρ line line' : Fin k → ℝ) (T T' : Data n k 0) :
    Prop where
  /-- The change of heights is increasing. -/
  height : IsHeightChange f
  /-- The legs on the first side. -/
  tangle : IsTangle (fun i => sideEnd (d i)) line T
  /-- The legs on the second side. -/
  tangle' : IsTangle (fun i => !sideEnd (d i)) line' T'
  /-- The strands are not at rest. -/
  ne_zero : ∀ i, d i ≠ 0
  /-- The factors of the framings are positive. -/
  pos : ∀ i, 0 < ρ i
  /-- The windows are among the times of the curves. -/
  mem_domain : ∀ i, Icc (τ i - 9 * |d i|) (τ i + 9 * |d i|) ⊆ drawnDomain (κ i)
  /-- The strands cross the wall at the given times. -/
  mem_wall : ∀ i, (drawnCurve c e (κ i) (τ i)).1 ∈ A
  /-- They cross it only there for some time. -/
  eq_of_mem : ∀ i t, |t - τ i| < 9 * |d i| → (drawnCurve c e (κ i) t).1 ∈ A → t = τ i
  /-- The points on the first side. -/
  strand : ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1,
    drawnCurve c e (κ i) (τ i + d i * (4 * depth (sideEnd (d i)) θ)) =
      (pieceCurve (I := 𝓡∂ 2) (fun x : EuclideanHalfSpace 2 => φ x.1) f T (.inl i) θ).proj
  /-- The framings on the first side. -/
  framing : ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1,
    @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
      (strandCurve c e (κ i) (τ i + d i * (4 * depth (sideEnd (d i)) θ))).2
      (ρ i • (show EuclideanSpace ℝ (Fin 2) × ℝ from
        (pieceCurve (I := 𝓡∂ 2) (fun x : EuclideanHalfSpace 2 => φ x.1) f T (.inl i) θ).2))
  /-- The points on the second side. -/
  strand' : ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1,
    drawnCurve c e (κ i) (τ i - d i * (4 * depth (!sideEnd (d i)) θ)) =
      (pieceCurve (I := 𝓡∂ 2) (fun x : EuclideanHalfSpace 2 => φ (-x.1)) f T' (.inl i) θ).proj
  /-- The framings on the second side. -/
  framing' : ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1,
    @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
      (strandCurve c e (κ i) (τ i - d i * (4 * depth (!sideEnd (d i)) θ))).2
      (ρ i • (show EuclideanSpace ℝ (Fin 2) × ℝ from
        (pieceCurve (I := 𝓡∂ 2) (fun x : EuclideanHalfSpace 2 => φ (-x.1)) f T' (.inl i) θ).2))
  /-- The drawing meets the box in the strands only. -/
  mem_box : ∀ κ', ∀ t ∈ drawnDomain κ', ∀ q ∈ wallBall, drawnCurve c e κ' t = Prod.map φ f q →
    ∃ i x, |x| ≤ 3 ∧ drawnCurve c e κ' t = drawnCurve c e (κ i) (τ i + d i * x)
  /-- The other crossings over the wall of the box are outside its heights. -/
  mem_heights : ∀ κ', ∀ t ∈ drawnDomain κ', (drawnCurve c e κ' t).1 ∈ A →
    connectedComponentIn A (drawnCurve c e κ' t).1 = connectedComponentIn A (φ 0) →
    (drawnCurve c e κ' t).2 ∈ f '' Icc (-3) 3 →
    ∃ i, drawnCurve c e κ' t = drawnCurve c e (κ i) (τ i)

/-- The curve of the drawing of a divided curve. -/
def curveIndex {rC : Fin nC → ℕ} : CutCurve rC nE → Fin nC ⊕ Fin nE
  | Sum.inl j => Sum.inr j
  | Sum.inr i => Sum.inl i.1

variable {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {rC : Fin nC → ℕ}
  {rE : Fin nE → ℕ} {s₀ : Fin nC → ℝ} {τC αC : ∀ i, Fin (rC i) → ℝ}
  {τE αE : ∀ j, Fin (rE j) → ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The curves of the cut are the curves of the drawing, reindexed. -/
theorem curve_eq_strandCurve (β : CutCurve rC nE) :
    CutCurve.curve c e β = strandCurve c e (curveIndex β) := by
  rcases β with j | i <;> rfl

/-- The domains of the cut are those of the drawing. -/
theorem domain_eq_drawnDomain (β : CutCurve rC nE) :
    CutCurve.domain β = drawnDomain (curveIndex β) := by
  rcases β with j | i <;> rfl

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A strand projects to its drawn curve. -/
theorem proj_strandCurve (κ : Fin nC ⊕ Fin nE) (t : ℝ) :
    (strandCurve c e κ t).proj = drawnCurve c e κ t := by
  rcases κ with i | j <;> rfl

/-- A translation by a whole period keeps a curve. -/
theorem strandCurve_add_int (hp : IsWebParam n c e) {κ : Fin nC ⊕ Fin nE} {m : ℤ}
    (hm : ∀ j, κ = Sum.inr j → m = 0) (t : ℝ) :
    strandCurve c e κ (t + m) = strandCurve c e κ t := by
  rcases κ with i | j
  · have h : Function.Periodic (c i) 1 := (hp.1 i).2.1
    show c i (t + m) = c i t
    simpa using h.int_mul m t
  · simp [hm j rfl]

/-- The end `x` of a piece is at the crossing at the time `t` of the curve `κ`, in the direction
`b`. -/
structure IsWindowEnd (s₀ : Fin nC → ℝ) (τC : ∀ i, Fin (rC i) → ℝ) (τE : ∀ j, Fin (rE j) → ℝ)
    (κ : Fin nC ⊕ Fin nE) (t : ℝ) (b : Bool) (x : Fin (pieceNumber rC rE) × Bool) : Prop where
  /-- The direction. -/
  dir : x.2 = b
  /-- The curve. -/
  index : curveIndex (pieceIndex rC rE x.1).1 = κ
  /-- The time. -/
  time : ∃ m : ℤ, (∀ j, κ = Sum.inr j → m = 0) ∧
    times s₀ τC τE _ (endIndex (pieceIndex rC rE x.1).2 b) = t + m

/-- The length of the piece `p`. -/
def pieceLength (s₀ : Fin nC → ℝ) (τC : ∀ i, Fin (rC i) → ℝ) (τE : ∀ j, Fin (rE j) → ℝ)
    (p : Fin (pieceNumber rC rE)) : ℝ :=
  times s₀ τC τE _ (pieceIndex rC rE p).2.succ - times s₀ τC τE _ (pieceIndex rC rE p).2.castSucc

variable {A : Set S} (h : IsCrossingData A c e rC rE s₀ τC αC τE αE)
include h

/-- A crossing is an end of a piece in either direction. -/
theorem exists_isWindowEnd (hp : IsWebParam n c e) {κ : Fin nC ⊕ Fin nE} {t : ℝ}
    (ht : t ∈ drawnDomain κ) (hA : (drawnCurve c e κ t).1 ∈ A) (b : Bool) :
    ∃ x, IsWindowEnd s₀ τC τE κ t b x := by
  suffices H : ∃ q : Σ β : CutCurve rC nE, Fin (count rE β), curveIndex q.1 = κ ∧
      ∃ m : ℤ, (∀ j, κ = Sum.inr j → m = 0) ∧ times s₀ τC τE q.1 (endIndex q.2 b) = t + m by
    obtain ⟨q, hq, hm⟩ := H
    obtain ⟨p, rfl⟩ := (pieceIndex rC rE).surjective q
    exact ⟨(p, b), ⟨rfl, hq, hm⟩⟩
  rcases κ with i | j
  · set u := Int.fract (t - s₀ i)
    have hu : c i t = c i (s₀ i + u) := by
      have h' : Function.Periodic (c i) 1 := (hp.1 i).2.1
      conv_lhs => rw [show t = s₀ i + u + ((⌊t - s₀ i⌋ : ℤ) : ℝ) * 1 by
        simp only [u, Int.fract]; ring]
      exact h'.int_mul _ _
    obtain ⟨l, hl⟩ := (h.circle_iff i u ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).1 (by
      rw [← hu]; exact hA)
    have hne : rC i ≠ 0 := fun h0 => (h0 ▸ l).elim0
    have htime : s₀ i + τC i l = t + ((-⌊t - s₀ i⌋ : ℤ) : ℝ) := by
      rw [← hl]
      push_cast
      simp only [u, Int.fract]
      ring
    cases b
    · exact ⟨⟨Sum.inr ⟨i, hne⟩, l⟩, rfl, -⌊t - s₀ i⌋, fun j hj => absurd hj Sum.inl_ne_inr,
        (IsCrossingData.times_inr_castSucc (τE := τE) ⟨i, hne⟩ l).trans htime⟩
    · by_cases h0 : (l : ℕ) = 0
      · refine ⟨⟨Sum.inr ⟨i, hne⟩, ⟨rC i - 1, Nat.sub_lt (Nat.pos_of_ne_zero hne) one_pos⟩⟩, rfl,
          -⌊t - s₀ i⌋ + 1, fun j hj => absurd hj Sum.inl_ne_inr, ?_⟩
        have hlast : endIndex (N := count rE (Sum.inr ⟨i, hne⟩ : CutCurve rC nE))
            ⟨rC i - 1, Nat.sub_lt (Nat.pos_of_ne_zero hne) one_pos⟩ true = Fin.last _ :=
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hne))
        rw [hlast, IsCrossingData.times_inr_last, show (⟨0, _⟩ : Fin (rC i)) = l from
          Fin.ext h0.symm]
        push_cast at htime ⊢
        linarith
      · refine ⟨⟨Sum.inr ⟨i, hne⟩, ⟨l - 1, lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩⟩, rfl,
          _, fun j hj => absurd hj Sum.inl_ne_inr, Eq.trans ?_ htime⟩
        rw [show endIndex (N := count rE (Sum.inr ⟨i, hne⟩ : CutCurve rC nE))
            ⟨l - 1, lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩ true = Fin.castSucc l from
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))]
        exact IsCrossingData.times_inr_castSucc (τE := τE) ⟨i, hne⟩ l
  · obtain ⟨l, rfl⟩ := (h.edge_iff j t ht).1 hA
    refine ⟨⟨Sum.inl j, bif b then l.castSucc else l.succ⟩, rfl, 0, fun _ _ => rfl, ?_⟩
    rw [Int.cast_zero, add_zero]
    have hd : endIndex (N := count rE (Sum.inl j : CutCurve rC nE))
        (bif b then l.castSucc else l.succ) b = l.castSucc.succ := by
      cases b
      · exact (Fin.succ_castSucc l).symm
      · rfl
    rw [hd]
    show (Fin.cons 0 (Fin.snoc (τE j) 1) : Fin (rE j + 1 + 1) → ℝ) l.castSucc.succ = τE j l
    rw [Fin.cons_succ, Fin.snoc_castSucc]

omit h in
/-- The time of a piece at the depth `r` from an end at the crossing `t`. -/
theorem strandCurve_piece (hp : IsWebParam n c e) {κ : Fin nC ⊕ Fin nE} {t : ℝ} {b : Bool}
    {x : Fin (pieceNumber rC rE) × Bool} (hx : IsWindowEnd s₀ τC τE κ t b x) (r : ℝ) :
    CutCurve.curve c e (pieceIndex rC rE x.1).1
        (affineTime (times s₀ τC τE _ (pieceIndex rC rE x.1).2.castSucc)
          (times s₀ τC τE _ (pieceIndex rC rE x.1).2.succ) r) =
      strandCurve c e κ
        (t + (bif b then (-1 : ℝ) else 1) * (pieceLength s₀ τC τE x.1 * depth b r)) := by
  obtain ⟨-, hi, m, hm, ht⟩ := hx
  rw [curve_eq_strandCurve, hi]
  conv_rhs => rw [← strandCurve_add_int hp hm]
  congr 1
  simp only [affineTime, pieceLength]
  cases b <;> simp only [endIndex, depth, cond_true, cond_false] at ht ⊢ <;> linarith

/-- A piece at a crossing of a window is long compared with the window. -/
theorem le_pieceLength (hp : IsWebParam n c e) {κ : Fin nC ⊕ Fin nE} {t : ℝ} {b : Bool}
    {x : Fin (pieceNumber rC rE) × Bool} (hx : IsWindowEnd s₀ τC τE κ t b x) {r : ℝ}
    (hdom : Icc (t - r) (t + r) ⊆ drawnDomain κ)
    (heq : ∀ s, |s - t| < r → (drawnCurve c e κ s).1 ∈ A → s = t) :
    r ≤ pieceLength s₀ τC τE x.1 := by
  have hL : 0 < pieceLength s₀ τC τE x.1 := sub_pos.2 (h.times_lt _ _)
  obtain ⟨hb, hi, m, hm, ht⟩ := hx
  set σ : ℝ := bif b then (-1 : ℝ) else 1 with hσ
  set o := t + σ * pieceLength s₀ τC τE x.1
  have hother : (endFrame (pieces c e s₀ τC αC τE αE) (x.1, !b)).proj = drawnCurve c e κ o := by
    show (CutCurve.curve c e _ _).proj = _
    rw [strandCurve_piece hp ⟨hb, hi, m, hm, ht⟩]
    rw [proj_strandCurve]
    congr 1
    cases b <;> simp [o, σ, endTime, depth]
  by_contra hlt
  rw [not_le] at hlt
  rcases h.outer_or_mem hp (x.1, !b) with ⟨j, hj, hcase⟩ | hA
  · have hκ : κ = Sum.inr j := by
      rw [← hi, hj]
      rfl
    have hT : times s₀ τC τE _ (endIndex (pieceIndex rC rE x.1).2 (!b)) =
        bif !b then 1 else (0 : ℝ) := by
      revert hj hcase
      generalize pieceIndex rC rE x.1 = q
      obtain ⟨β, l⟩ := q
      rintro (rfl : β = Sum.inl j) hcase
      rcases hcase with ⟨hb', hl⟩ | ⟨hb', hl⟩ <;> simp only at hb' hl <;> rw [hb']
      · rw [show endIndex l false = 0 from Fin.ext hl]
        exact arcDivision_zero _
      · rw [show endIndex l true = Fin.last _ from Fin.ext (by simpa [endIndex] using hl)]
        exact arcDivision_last _
    subst hκ
    obtain rfl := hm j rfl
    rw [Int.cast_zero, add_zero] at ht
    have h1 := (hdom (show t - r ∈ Icc (t - r) (t + r) from ⟨le_rfl, by linarith⟩)).1
    have h2 := (hdom (show t + r ∈ Icc (t - r) (t + r) from ⟨by linarith, le_rfl⟩)).2
    cases b <;> simp only [endIndex, cond_true, cond_false, Bool.not_true, Bool.not_false,
      pieceLength] at ht hT hlt hL <;> linarith
  · rw [hother] at hA
    have hσ1 : |σ * pieceLength s₀ τC τE x.1| = pieceLength s₀ τC τE x.1 := by
      cases b <;> simp [σ, abs_of_pos hL]
    have := heq o (by simp only [o, add_sub_cancel_left, hσ1]; exact hlt) hA
    have h0 : σ * pieceLength s₀ τC τE x.1 = 0 := by simpa [o] using this
    rw [h0, abs_zero] at hσ1
    linarith

omit h

/-- A cutoff which is `1` up to `4/9` and `0` from `1/2` on. -/
def cutoff (r : ℝ) : ℝ :=
  max 0 (min 1 (18 * (1 / 2 - r)))

/-- Up to `4 / 9` the cutoff is `1`. -/
theorem cutoff_of_le {r : ℝ} (hr : r ≤ 4 / 9) : cutoff r = 1 := by
  rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- From `1 / 2` on the cutoff is `0`. -/
theorem cutoff_of_ge {r : ℝ} (hr : 1 / 2 ≤ r) : cutoff r = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

open scoped Classical in
/-- The factor of the framing at the end `x`. -/
def windowScale (loc loc' : Fin k → Fin N × Bool) (ρ : Fin k → ℝ) (x : Fin N × Bool) : ℝ :=
  if hx : ∃ i, loc i = x ∨ loc' i = x then (ρ hx.choose)⁻¹ else 1

open scoped Classical in
/-- Whether the end `x` is at a window. -/
def windowMark (loc loc' : Fin k → Fin N × Bool) (x : Fin N × Bool) : ℝ :=
  if ∃ i, loc i = x ∨ loc' i = x then 1 else 0

/-- The factor of the framing along the piece `p`. -/
def windowWeight (loc loc' : Fin k → Fin N × Bool) (ρ : Fin k → ℝ) (p : Fin N) (t : ℝ) : ℝ :=
  1 + cutoff (depth false t) * (windowScale loc loc' ρ (p, false) - 1) +
    cutoff (depth true t) * (windowScale loc loc' ρ (p, true) - 1)

/-- The multiple of the velocity added along the piece `p`. -/
def windowTilt (s₀ : Fin nC → ℝ) (τC αC : ∀ i, Fin (rC i) → ℝ) (τE αE : ∀ j, Fin (rE j) → ℝ)
    (loc loc' : Fin k → Fin (pieceNumber rC rE) × Bool) (p : Fin (pieceNumber rC rE)) (t : ℝ) :
    ℝ :=
  (cutoff (depth false t) * windowMark loc loc' (p, false) +
      cutoff (depth true t) * windowMark loc loc' (p, true)) *
    (((1 - t) * coeff αC αE _ (pieceIndex rC rE p).2.castSucc +
      t * coeff αC αE _ (pieceIndex rC rE p).2.succ) / pieceLength s₀ τC τE p)

/-- The pieces reframed near the windows. -/
def windowCut (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s₀ : Fin nC → ℝ)
    (τC αC : ∀ i, Fin (rC i) → ℝ) (τE αE : ∀ j, Fin (rE j) → ℝ)
    (loc loc' : Fin k → Fin (pieceNumber rC rE) × Bool) (ρ : Fin k → ℝ)
    (p : Fin (pieceNumber rC rE)) : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  reframe (pieces c e s₀ τC αC τE αE p) (windowWeight loc loc' ρ p)
    (windowTilt s₀ τC αC τE αE loc loc' p)

/-- For positive scales the factor of the framing is positive. -/
theorem windowWeight_pos {loc loc' : Fin k → Fin N × Bool} {ρ : Fin k → ℝ} (hρ : ∀ i, 0 < ρ i)
    (p : Fin N) (t : ℝ) : 0 < windowWeight loc loc' ρ p t := by
  have h0 : ∀ r, 0 ≤ cutoff r ∧ cutoff r ≤ 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hs : ∀ x, 0 < windowScale loc loc' ρ x := fun x => by
    unfold windowScale
    split_ifs
    exacts [inv_pos.2 (hρ _), one_pos]
  have key : ∀ r x, 0 < 1 + cutoff r * (windowScale loc loc' ρ x - 1) := fun r x => by
    rcases (h0 r).1.lt_or_eq with hr | hr
    · nlinarith [mul_pos hr (hs x), (h0 r).2]
    · rw [← hr]
      norm_num
  unfold windowWeight depth
  simp only [cond_true, cond_false]
  rcases le_total t (1 / 2) with ht | ht
  · rw [cutoff_of_ge (r := 1 - t) (by linarith), zero_mul, add_zero]
    exact key t (p, false)
  · rw [cutoff_of_ge ht, zero_mul, add_zero]
    exact key (1 - t) (p, true)

/-- Near an end only the cutoff of this end is not zero. -/
theorem cutoff_sum {b : Bool} {t : ℝ} (ht : depth b t ≤ 4 / 9) (g : Bool → ℝ) :
    cutoff (depth false t) * g false + cutoff (depth true t) * g true = g b := by
  cases b <;> simp only [depth, cond_true, cond_false] at ht ⊢
  · rw [cutoff_of_le ht, cutoff_of_ge (r := 1 - t) (by linarith)]
    ring
  · rw [cutoff_of_le ht, cutoff_of_ge (r := t) (by linarith)]
    ring

/-- The time of a piece at the depth `r` from its end in the direction `b`. -/
theorem depth_edgeTime (b : Bool) (δ r : ℝ) : depth b (edgeTime b δ r) = δ * depth b r := by
  cases b <;> simp [depth, edgeTime]
  ring

/-- Every depth is that of a time. -/
theorem exists_depth_eq (b : Bool) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ θ ∈ Icc (0 : ℝ) 1, depth b θ = r := by
  cases b
  · exact ⟨r, hr, rfl⟩
  · exact ⟨1 - r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, by simp [depth]⟩

/-- The lengths of the windows at the ends `x`. -/
def windowLength (s₀ : Fin nC → ℝ) (τC : ∀ i, Fin (rC i) → ℝ) (τE : ∀ j, Fin (rE j) → ℝ)
    (d : Fin k → ℝ) (loc : Fin k → Fin (pieceNumber rC rE) × Bool) (i : Fin k) : ℝ :=
  4 * |d i| / pieceLength s₀ τC τE (loc i).1

namespace IsWindowStrands

variable {φ : EuclideanSpace ℝ (Fin 2) → S} {f : ℝ → ℝ} {κ : Fin k → Fin nC ⊕ Fin nE}
  {τ d ρ line line' : Fin k → ℝ} {T T' : Data n k 0}
  {loc loc' : Fin k → Fin (pieceNumber rC rE) × Bool}
  (hW : IsWindowStrands A φ f c e κ τ d ρ line line' T T') (hp : IsWebParam n c e)
  (hloc : ∀ i, IsWindowEnd s₀ τC τE (κ i) (τ i) (sideEnd (d i)) (loc i))
  (hloc' : ∀ i, IsWindowEnd s₀ τC τE (κ i) (τ i) (!sideEnd (d i)) (loc' i))

omit [IsManifold (𝓡∂ 2) ∞ S] in
include hW in
/-- The time of a crossing of the window is in the domain of its curve. -/
theorem mem_drawnDomain (i : Fin k) : τ i ∈ drawnDomain (κ i) :=
  hW.mem_domain i ⟨by linarith [abs_nonneg (d i)], by linarith [abs_nonneg (d i)]⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
include hW in
/-- The point of a strand at the wall is that of the end of its leg. -/
theorem drawnCurve_eq (i : Fin k) : drawnCurve c e (κ i) (τ i) =
    Prod.map φ f ((T.endPos (.inl i, sideEnd (d i))).1, (T.endPos (.inl i, sideEnd (d i))).2) := by
  have h1 := hW.strand i _ (endTime_mem (sideEnd (d i)))
  rw [depth_endTime, mul_zero, mul_zero, add_zero] at h1
  rw [h1]
  exact Prod.ext (congrArg φ (congrArg Prod.fst
    (coe_modelPoint (hW.tangle.zero_le _ (endTime_mem _))))) rfl

omit [IsManifold (𝓡∂ 2) ∞ S] in
include hW in
/-- The leg of a strand ends on the wall. -/
theorem endPos_eq_zero (hφA : ∀ x, φ x ∈ A → x 0 = 0) (i : Fin k) :
    (T.endPos (.inl i, sideEnd (d i))).1 0 = 0 := by
  have h1 := hW.mem_wall i
  rw [hW.drawnCurve_eq i] at h1
  exact hφA _ h1

omit [IsManifold (𝓡∂ 2) ∞ S] in
include hW in
/-- Different strands cross at different points. -/
theorem eq_of_drawnCurve_eq (hφA : ∀ x, φ x ∈ A → x 0 = 0) {i j : Fin k}
    (hij : drawnCurve c e (κ i) (τ i) = drawnCurve c e (κ j) (τ j)) : i = j := by
  have hbox : ∀ i, T.endPos (.inl i, sideEnd (d i)) ∈ box := fun i =>
    hW.tangle.mem_box_inl i _ (endTime_mem _) (by rw [depth_endTime]; norm_num)
  have hwall := hW.endPos_eq_zero hφA
  rw [hW.drawnCurve_eq i, hW.drawnCurve_eq j] at hij
  have h2 := (strictMono_of_deriv_pos hW.height.2).injective (Prod.ext_iff.1 hij).2
  have h3 := hW.tangle.wall_height (.inl i, sideEnd (d i)) (.inl j, sideEnd (d j)) rfl rfl
    (hwall i) (hwall j) h2
  exact Sum.inl_injective (Prod.ext_iff.1 h3).1

include hp in
/-- The end of a piece at a crossing is the crossing. -/
theorem proj_endFrame_windowCut {x : Fin (pieceNumber rC rE) × Bool} {κ' : Fin nC ⊕ Fin nE}
    {t : ℝ} {b : Bool} (hx : IsWindowEnd s₀ τC τE κ' t b x) :
    (endFrame (windowCut c e s₀ τC αC τE αE loc loc' ρ) x).proj = drawnCurve c e κ' t := by
  show (CutCurve.curve c e _ _).proj = _
  rw [strandCurve_piece hp hx, proj_strandCurve, hx.dir, depth_endTime, mul_zero, mul_zero,
    add_zero]

omit [IsManifold (𝓡∂ 2) ∞ S] in
include hW in
/-- The framing of a strand at the wall is upward and vertical. -/
theorem exists_vertical (hφA : ∀ x, φ x ∈ A → x 0 = 0)
    (hfi : ∀ y, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (fun z : EuclideanHalfSpace 2 => φ z.1) y)
    (i : Fin k) : ∃ r : ℝ, 0 < r ∧ @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
      (strandCurve c e (κ i) (τ i)).2 (0, r) := by
  have h0 := hW.framing i _ (endTime_mem (sideEnd (d i)))
  rw [depth_endTime, mul_zero, mul_zero, add_zero] at h0
  obtain ⟨y, hy⟩ : ∃ y, y = modelPoint (T.endPos (.inl i, sideEnd (d i))) := ⟨_, rfl⟩
  have hw0 := hW.endPos_eq_zero hφA i
  obtain ⟨a, ha, haT⟩ := hW.tangle.wall_framing (.inl i, sideEnd (d i)) rfl hw0
  refine ⟨ρ i * (deriv f y.2 * a), mul_pos (hW.pos i) (mul_pos (hW.height.2 _) ha), ?_⟩
  refine h0.trans ?_
  show ρ i • (show EuclideanSpace ℝ (Fin 2) × ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
    ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map (fun z : EuclideanHalfSpace 2 => φ z.1) f)
      (modelPoint (T.endPos (.inl i, sideEnd (d i))))
        (T.endFraming (.inl i, sideEnd (d i)))) = _
  rw [← hy, haT, mfderiv_prodMap (hfi y.1) (hW.height.1.contMDiff.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  refine Prod.ext ?_ ?_
  · show ρ i • (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun z : EuclideanHalfSpace 2 => φ z.1) y.1
      (0 : EuclideanSpace ℝ (Fin 2))) = 0
    exact (congrArg (ρ i • ·) ((mfderiv (𝓡∂ 2) (𝓡∂ 2)
      (fun z : EuclideanHalfSpace 2 => φ z.1) y.1).map_zero)).trans (smul_zero _)
  · show ρ i • (fderiv ℝ f y.2 a) = ρ i * (deriv f y.2 * a)
    rw [fderiv_eq_smul_deriv, smul_eq_mul, smul_eq_mul, mul_comm a]

include hW hp h in
/-- An end at a crossing of a window has coefficient `0`. -/
theorem coeff_eq_zero {x : Fin (pieceNumber rC rE) × Bool} {i : Fin k} {b : Bool}
    (hT : IsCrossingDrawing A c e) (hAi : A ⊆ (𝓡∂ 2).interior S) (hφA : ∀ x, φ x ∈ A → x 0 = 0)
    (hfi : ∀ y, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (fun z : EuclideanHalfSpace 2 => φ z.1) y)
    (hx : IsWindowEnd s₀ τC τE (κ i) (τ i) b x) :
    coeff αC αE _ (endIndex (pieceIndex rC rE x.1).2 x.2) = 0 := by
  have hcut := h.isCutDrawing hp hT hAi (h.isFramedCurve_pieces hp)
  set β := (pieceIndex rC rE x.1).1
  set d' := endIndex (pieceIndex rC rE x.1).2 x.2
  obtain ⟨h1, h2, -⟩ := h.endFrame_pieces hp x
  obtain ⟨m, hm, htm⟩ := hx.time
  have hd' : times s₀ τC τE β d' = τ i + m := by
    simp only [d', hx.dir]
    exact htm
  have hc : CutCurve.curve c e β (times s₀ τC τE β d') = strandCurve c e (κ i) (τ i) := by
    rw [curve_eq_strandCurve, hx.index, hd', strandCurve_add_int hp hm]
  have hxA : (endFrame (pieces c e s₀ τC αC τE αE) x).proj.1 ∈ A := by
    rw [h1, hc, proj_strandCurve]
    exact hW.mem_wall i
  obtain ⟨r, hr, hvert⟩ := hcut.vertical x (.inr hxA)
  -- the framing of the strand there is vertical
  obtain ⟨r', hr', hF⟩ : ∃ r' : ℝ, 0 < r' ∧ @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
      (CutCurve.curve c e β (times s₀ τC τE β d')).2 (0, r') := by
    obtain ⟨r', hr', hF⟩ := hW.exists_vertical hφA hfi i
    exact ⟨r', hr', by rw [hc]; exact hF⟩
  set v : EuclideanSpace ℝ (Fin 2) × ℝ :=
    curveVelocity (CutCurve.curve c e β) (CutCurve.domain β) (times s₀ τC τE β d')
  have hmem : times s₀ τC τE β d' ∈ CutCurve.domain β :=
    IsCrossingData.times_subset β ⟨(h.times_mono β).monotone (Fin.zero_le _),
      (h.times_mono β).monotone (Fin.le_last _)⟩
  have hli : LinearIndependent ℝ ![v, ((0 : EuclideanSpace ℝ (Fin 2)), r')] := by
    have hreg : ∀ β' : CutCurve rC nE,
        IsFramedCurve (CutCurve.curve c e β') (CutCurve.domain β') := by
      rintro (j | i)
      · exact (hp.2.1 j).1
      · exact (hp.1 i.1).1
    have key : ∀ w w' : EuclideanSpace ℝ (Fin 2) × ℝ, w' = w →
        LinearIndependent ℝ ![v, w'] → LinearIndependent ℝ ![v, w] := by
      rintro w w' rfl h
      exact h
    exact key _ _ hF ((hreg β).2.2 _ hmem)
  have hv1 : v.1 ≠ 0 := fst_ne_zero_of_linearIndependent hli (a := 0) (r := r') (by simp)
  have heq : ((0 : EuclideanSpace ℝ (Fin 2)), r) =
      ((0 : EuclideanSpace ℝ (Fin 2)), r') - coeff αC αE β d' • v :=
    hvert.symm.trans (h2.trans (congrArg (fun w : EuclideanSpace ℝ (Fin 2) × ℝ =>
      w - coeff αC αE β d' • v) hF))
  have h3 := congrArg Prod.fst heq
  simp only [Prod.fst_sub, Prod.smul_fst, zero_sub, eq_comm (a := (0 : EuclideanSpace ℝ (Fin 2))),
    neg_eq_zero, smul_eq_zero] at h3
  exact h3.resolve_right hv1

section Cut

variable (hφA : ∀ x, φ x ∈ A → x 0 = 0) (hAi : A ⊆ (𝓡∂ 2).interior S)
  (hfi : ∀ y, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (fun z : EuclideanHalfSpace 2 => φ z.1) y)
  (hT : IsCrossingDrawing A c e)

include hW hp h in
/-- The windows of a strand are short. -/
theorem windowLength_spec {x : Fin k → Fin (pieceNumber rC rE) × Bool} {side : ℝ → Bool}
    (hx : ∀ i, IsWindowEnd s₀ τC τE (κ i) (τ i) (side (d i)) (x i)) (i : Fin k) :
    0 < windowLength s₀ τC τE d x i ∧ windowLength s₀ τC τE d x i ≤ 4 / 9 ∧
      windowLength s₀ τC τE d x i * pieceLength s₀ τC τE (x i).1 = 4 * |d i| := by
  have hL : 0 < pieceLength s₀ τC τE (x i).1 := sub_pos.2 (h.times_lt _ _)
  have h9 := le_pieceLength h hp (hx i) (hW.mem_domain i) (hW.eq_of_mem i)
  have hd : 0 < |d i| := abs_pos.2 (hW.ne_zero i)
  unfold windowLength
  refine ⟨by positivity, ?_, div_mul_cancel₀ _ hL.ne'⟩
  rw [div_le_div_iff₀ hL (by norm_num)]
  linarith

include hW hp hloc hloc' hφA in
/-- Different strands have different ends of pieces, and so have the two sides of one strand. -/
theorem windowEnds_ne :
    Function.Injective loc ∧ Function.Injective loc' ∧ ∀ i i', loc i ≠ loc' i' := by
  have hpt : ∀ {i : Fin k} {b : Bool} {x : Fin (pieceNumber rC rE) × Bool},
      IsWindowEnd s₀ τC τE (κ i) (τ i) b x →
      (endFrame (pieces c e s₀ τC (fun _ _ => 0) τE fun _ _ => 0) x).proj =
        drawnCurve c e (κ i) (τ i) := fun hx =>
    proj_endFrame_windowCut (αC := fun _ _ => 0) (αE := fun _ _ => 0) (loc := loc) (loc' := loc')
      (ρ := ρ) hp hx
  refine ⟨fun i j hij => hW.eq_of_drawnCurve_eq hφA ?_,
    fun i j hij => hW.eq_of_drawnCurve_eq hφA ?_,
    fun i j hij => ?_⟩
  · rw [← hpt (hloc i), ← hpt (hloc j), hij]
  · rw [← hpt (hloc' i), ← hpt (hloc' j), hij]
  · obtain rfl : i = j := hW.eq_of_drawnCurve_eq hφA (by rw [← hpt (hloc i), ← hpt (hloc' j), hij])
    have := (hloc i).dir.symm.trans ((congrArg Prod.snd hij).trans (hloc' i).dir)
    cases hb : sideEnd (d i) <;> simp [hb] at this

include hW hp hloc hloc' hφA in
/-- At a window the framing is divided by the factor of the strand. -/
theorem windowScale_eq (i : Fin k) :
    windowScale loc loc' ρ (loc i) = (ρ i)⁻¹ ∧ windowScale loc loc' ρ (loc' i) = (ρ i)⁻¹ := by
  obtain ⟨hi, hi', hne⟩ := windowEnds_ne hW hp hloc hloc' hφA
  have key : ∀ x, (x = loc i ∨ x = loc' i) → windowScale loc loc' ρ x = (ρ i)⁻¹ := by
    intro x hx
    have hex : ∃ j, loc j = x ∨ loc' j = x := ⟨i, hx.imp Eq.symm Eq.symm⟩
    rw [windowScale, dif_pos hex]
    suffices hj : hex.choose = i by rw [hj]
    rcases hex.choose_spec with h1 | h1 <;> rcases hx with rfl | rfl
    · exact hi h1
    · exact absurd h1 (hne _ _)
    · exact absurd h1.symm (hne _ _)
    · exact hi' h1
  exact ⟨key _ (.inl rfl), key _ (.inr rfl)⟩

include hp h in
/-- The framing of the reframed pieces near an end at a window. -/
theorem windowCut_apply {x : Fin (pieceNumber rC rE) × Bool} {κ' : Fin nC ⊕ Fin nE} {t' : ℝ}
    {b : Bool} (hx : IsWindowEnd s₀ τC τE κ' t' b x) (hmark : windowMark loc loc' x = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hd : depth b t ≤ 4 / 9) :
    (windowCut c e s₀ τC αC τE αE loc loc' ρ x.1 t).proj = drawnCurve c e κ'
        (t' + (bif b then (-1 : ℝ) else 1) * (pieceLength s₀ τC τE x.1 * depth b t)) ∧
      @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (windowCut c e s₀ τC αC τE αE loc loc' ρ x.1 t).2
        (windowScale loc loc' ρ x • (show EuclideanSpace ℝ (Fin 2) × ℝ from (strandCurve c e κ'
          (t' + (bif b then (-1 : ℝ) else 1) * (pieceLength s₀ τC τE x.1 * depth b t))).2)) := by
  have hcur := strandCurve_piece (c := c) (e := e) hp hx t
  set β := (pieceIndex rC rE x.1).1
  set j := (pieceIndex rC rE x.1).2
  set T := affineTime (times s₀ τC τE β j.castSucc) (times s₀ τC τE β j.succ) t
  refine ⟨(congrArg Bundle.TotalSpace.proj hcur).trans (proj_strandCurve _ _), ?_⟩
  rw [← hcur]
  have hx2 : x = (x.1, b) := Prod.ext rfl hx.dir
  have hw : windowWeight loc loc' ρ x.1 t = windowScale loc loc' ρ x := by
    rw [windowWeight, add_assoc, cutoff_sum hd fun b => windowScale loc loc' ρ (x.1, b) - 1, ← hx2]
    ring
  have hm : windowTilt s₀ τC αC τE αE loc loc' x.1 t = ((1 - t) * coeff αC αE β j.castSucc +
      t * coeff αC αE β j.succ) / pieceLength s₀ τC τE x.1 := by
    rw [windowTilt, cutoff_sum hd fun b => windowMark loc loc' (x.1, b), ← hx2, hmark, one_mul]
  have hF : ∀ β' : CutCurve rC nE, ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun t => (CutCurve.curve c e β' t).proj) (CutCurve.domain β') := by
    rintro (j' | i)
    · exact (hp.2.1 j').1.1
    · exact (hp.1 i.1).1.1
  have hsub := (h.piece_subset β j).trans (IsCrossingData.times_subset β)
  have hTm : T ∈ CutCurve.domain β :=
    hsub (image_affineTime (h.times_lt β j) ▸ mem_image_of_mem _ ht)
  have hv := curveVelocity_cutPiece (F := CutCurve.curve c e β)
    (α := coeff αC αE β j.castSucc) (β := coeff αC αE β j.succ) (h.times_lt β j) ht hsub
    ((hF β _ hTm).mdifferentiableWithinAt (by simp))
  show windowWeight loc loc' ρ x.1 t • ((show EuclideanSpace ℝ (Fin 2) × ℝ from
      (pieces c e s₀ τC αC τE αE x.1 t).2) + windowTilt s₀ τC αC τE αE loc loc' x.1 t •
      (show EuclideanSpace ℝ (Fin 2) × ℝ from
        curveVelocity (pieces c e s₀ τC αC τE αE x.1) (Icc 0 1) t)) = _
  have hv' : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
      (curveVelocity (pieces c e s₀ τC αC τE αE x.1) (Icc 0 1) t)
      (pieceLength s₀ τC τE x.1 • (show EuclideanSpace ℝ (Fin 2) × ℝ from
        curveVelocity (CutCurve.curve c e β) (CutCurve.domain β) T)) := hv
  have hL : pieceLength s₀ τC τE x.1 ≠ 0 := (sub_pos.2 (h.times_lt _ _)).ne'
  rw [hw, hm, hv', smul_smul, div_mul_cancel₀ _ hL]
  have hpc : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (pieces c e s₀ τC αC τE αE x.1 t).2
      ((show EuclideanSpace ℝ (Fin 2) × ℝ from (CutCurve.curve c e β T).2) -
        ((1 - t) * coeff αC αE β j.castSucc + t * coeff αC αE β j.succ) •
          (show EuclideanSpace ℝ (Fin 2) × ℝ from
            curveVelocity (CutCurve.curve c e β) (CutCurve.domain β) T)) := rfl
  rw [hpc, sub_add_cancel]

include hW hp h hloc hloc' hφA hAi hfi hT in
/-- The reframed pieces form a cut drawing. -/
theorem isCutDrawing_windowCut :
    IsCutDrawing A n (freeCircles rC c) (windowCut c e s₀ τC αC τE αE loc loc' ρ) := by
  classical
  have hcut := h.isCutDrawing hp hT hAi (h.isFramedCurve_pieces hp)
  have hdep : ∀ b, Continuous fun t => cutoff (depth b t) := fun b =>
    (continuous_const.max (continuous_const.min (continuous_const.mul
      (continuous_const.sub continuous_id)))).comp (IsBase.continuous_depth b)
  refine hcut.reframe (fun p => ?_) (fun p t _ => windowWeight_pos hW.pos p t) (fun p => ?_)
    fun x => ?_
  · exact ((continuous_const.add ((hdep false).mul continuous_const)).add
      ((hdep true).mul continuous_const)).continuousOn
  · exact ((((hdep false).mul continuous_const).add ((hdep true).mul continuous_const)).mul
      ((((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).div_const _)).continuousOn
  have hd : depth x.2 (endTime x.2) ≤ 4 / 9 := by rw [depth_endTime]; norm_num
  have hl : (1 - endTime x.2) * coeff αC αE _ (pieceIndex rC rE x.1).2.castSucc +
      endTime x.2 * coeff αC αE _ (pieceIndex rC rE x.1).2.succ =
        coeff αC αE _ (endIndex (pieceIndex rC rE x.1).2 x.2) := by
    cases x.2 <;> simp [endTime, endIndex]
  refine ⟨?_, fun hxA => ?_⟩
  · rw [windowTilt, cutoff_sum hd fun b => windowMark loc loc' (x.1, b), hl]
    by_cases hex : ∃ i, loc i = x ∨ loc' i = x
    · obtain ⟨i, hi | hi⟩ := hex <;> subst hi
      · rw [coeff_eq_zero h hW hp hT hAi hφA hfi (hloc i), zero_div, mul_zero]
      · rw [coeff_eq_zero h hW hp hT hAi hφA hfi (hloc' i), zero_div, mul_zero]
    · rw [show windowMark loc loc' (x.1, x.2) = 0 from if_neg hex, zero_mul]
  · rw [windowWeight, add_assoc, cutoff_sum hd fun b => windowScale loc loc' ρ (x.1, b) - 1]
    rw [show windowScale loc loc' ρ (x.1, x.2) = 1 from dif_neg fun ⟨i, hi⟩ => hxA ?_]
    · ring
    · rcases hi with hi | hi <;> rw [Prod.mk.eta] at hi <;> subst hi
      · rw [show (endFrame (pieces c e s₀ τC αC τE αE) (loc i)).proj = _ from
          proj_endFrame_windowCut (αC := αC) (αE := αE) (loc := loc) (loc' := loc') (ρ := ρ) hp
            (hloc i)]
        exact hW.mem_wall i
      · rw [show (endFrame (pieces c e s₀ τC αC τE αE) (loc' i)).proj = _ from
          proj_endFrame_windowCut (αC := αC) (αE := αE) (loc := loc) (loc' := loc') (ρ := ρ) hp
            (hloc' i)]
        exact hW.mem_wall i

include hW hp h hloc hloc' hφA hAi hfi hT in
/-- **The reframed pieces are a cut drawing with a window.** -/
theorem isCutWindow :
    IsCutWindow (nE := pieceNumber rC rE) (m := 0) (m' := 0) A φ f n (freeCircles rC c)
      (windowCut c e s₀ τC αC τE αE loc loc' ρ) loc loc' (windowLength s₀ τC τE d loc)
      (windowLength s₀ τC τE d loc') line line' T T' := by
  obtain ⟨hinj, hinj', hne⟩ := windowEnds_ne hW hp hloc hloc' hφA
  have hcut := isCutDrawing_windowCut h hW hp hloc hloc' hφA hAi hfi hT
  have hside : (fun i => (loc i).2) = fun i => sideEnd (d i) := funext fun i => (hloc i).dir
  have hside' : (fun i => (loc' i).2) = fun i => !sideEnd (d i) := funext fun i => (hloc' i).dir
  have hlen := windowLength_spec h hW hp (side := sideEnd) hloc
  have hlen' := windowLength_spec h hW hp (side := fun r => !sideEnd r) hloc'
  have hmark : ∀ i, windowMark loc loc' (loc i) = 1 ∧ windowMark loc loc' (loc' i) = 1 := fun i =>
    ⟨if_pos ⟨i, .inl rfl⟩, if_pos ⟨i, .inr rfl⟩⟩
  have hscale := windowScale_eq hW hp hloc hloc' hφA
  -- the windows are the legs
  have hleg : ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1,
      windowCut c e s₀ τC αC τE αE loc loc' ρ (loc i).1
          (edgeTime (loc i).2 (windowLength s₀ τC τE d loc i) θ) =
        pieceCurve (fun x : EuclideanHalfSpace 2 => φ x.1) f T (.inl i) θ := by
    intro i θ hθ
    obtain ⟨h0, h1, h2⟩ := hlen i
    rw [(hloc i).dir]
    have ht := ((mem_windowSet (by linarith)).1 (edgeTime_mem (b := sideEnd (d i)) h0 hθ))
    obtain ⟨ha, hb⟩ := windowCut_apply (αC := αC) (αE := αE) h hp (hloc i) (hmark i).1 ht.1
      (ht.2.trans h1)
    have htime : τ i + (bif sideEnd (d i) then (-1 : ℝ) else 1) * (pieceLength s₀ τC τE (loc i).1 *
        depth (sideEnd (d i)) (edgeTime (sideEnd (d i)) (windowLength s₀ τC τE d loc i) θ)) =
        τ i + d i * (4 * depth (sideEnd (d i)) θ) := by
      rw [depth_edgeTime, ← mul_assoc _ (windowLength s₀ τC τE d loc i),
        mul_comm _ (windowLength s₀ τC τE d loc i), h2]
      linear_combination (4 * depth (sideEnd (d i)) θ) * abs_mul_endSign (d i)
    rw [htime] at ha hb
    refine tangentBundle_ext (ha.trans (hW.strand i θ hθ)) ?_
    refine hb.trans ?_
    rw [(hscale i).1, hW.framing i θ hθ, smul_smul, inv_mul_cancel₀ (hW.pos i).ne', one_smul]
  have hleg' : ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1,
      windowCut c e s₀ τC αC τE αE loc loc' ρ (loc' i).1
          (edgeTime (loc' i).2 (windowLength s₀ τC τE d loc' i) θ) =
        pieceCurve (fun x : EuclideanHalfSpace 2 => φ (-x.1)) f T' (.inl i) θ := by
    intro i θ hθ
    obtain ⟨h0, h1, h2⟩ := hlen' i
    rw [(hloc' i).dir]
    have ht := ((mem_windowSet (by linarith)).1 (edgeTime_mem (b := !sideEnd (d i)) h0 hθ))
    obtain ⟨ha, hb⟩ := windowCut_apply (αC := αC) (αE := αE) h hp (hloc' i) (hmark i).2 ht.1
      (ht.2.trans h1)
    have htime : τ i + (bif !sideEnd (d i) then (-1 : ℝ) else 1) *
        (pieceLength s₀ τC τE (loc' i).1 *
          depth (!sideEnd (d i)) (edgeTime (!sideEnd (d i)) (windowLength s₀ τC τE d loc' i) θ)) =
        τ i - d i * (4 * depth (!sideEnd (d i)) θ) := by
      rw [depth_edgeTime, ← mul_assoc _ (windowLength s₀ τC τE d loc' i),
        mul_comm _ (windowLength s₀ τC τE d loc' i), h2]
      linear_combination (4 * depth (!sideEnd (d i)) θ) * abs_mul_endSign_not (d i)
    rw [htime] at ha hb
    refine tangentBundle_ext (ha.trans (hW.strand' i θ hθ)) ?_
    refine hb.trans ?_
    rw [(hscale i).2, hW.framing' i θ hθ, smul_smul, inv_mul_cancel₀ (hW.pos i).ne', one_smul]
  have hP : ∀ i, (endFrame (windowCut c e s₀ τC αC τE αE loc loc' ρ) (loc i)).proj =
      drawnCurve c e (κ i) (τ i) := fun i => proj_endFrame_windowCut hp (hloc i)
  have hP' : ∀ i, (endFrame (windowCut c e s₀ τC αC τE αE loc loc' ρ) (loc' i)).proj =
      drawnCurve c e (κ i) (τ i) := fun i => proj_endFrame_windowCut hp (hloc' i)
  -- every point of a strand in the box is on one of its two pieces
  have hpoint : ∀ i x, |x| ≤ 3 → ∃ z t', (z = loc i ∧ t' ∈ Icc (0 : ℝ) 1 ∧
      depth z.2 t' ≤ 3 * windowLength s₀ τC τE d loc i / 4 ∨ z = loc' i ∧ t' ∈ Icc (0 : ℝ) 1 ∧
        depth z.2 t' ≤ 3 * windowLength s₀ τC τE d loc' i / 4) ∧
      (windowCut c e s₀ τC αC τE αE loc loc' ρ z.1 t').proj =
        drawnCurve c e (κ i) (τ i + d i * x) := by
    intro i x hx
    rw [abs_le] at hx
    rcases le_total 0 x with hx0 | hx0
    · obtain ⟨θ, hθ, hθd⟩ := exists_depth_eq (sideEnd (d i)) (r := x / 4)
        ⟨by linarith, by linarith⟩
      refine ⟨loc i, edgeTime (loc i).2 (windowLength s₀ τC τE d loc i) θ, .inl ⟨rfl, ?_, ?_⟩, ?_⟩
      · exact ((mem_windowSet (by linarith [(hlen i).2.1])).1 (edgeTime_mem (hlen i).1 hθ)).1
      · rw [depth_edgeTime, (hloc i).dir, hθd]
        nlinarith [(hlen i).1]
      · rw [hleg i θ hθ, ← hW.strand i θ hθ, hθd]
        congr 2
        ring
    · obtain ⟨θ, hθ, hθd⟩ := exists_depth_eq (!sideEnd (d i)) (r := -x / 4)
        ⟨by linarith, by linarith⟩
      refine ⟨loc' i, edgeTime (loc' i).2 (windowLength s₀ τC τE d loc' i) θ, .inr ⟨rfl, ?_, ?_⟩,
        ?_⟩
      · exact ((mem_windowSet (by linarith [(hlen' i).2.1])).1 (edgeTime_mem (hlen' i).1 hθ)).1
      · rw [depth_edgeTime, (hloc' i).dir, hθd]
        nlinarith [(hlen' i).1]
      · rw [hleg' i θ hθ, ← hW.strand' i θ hθ, hθd]
        congr 1
        ring
  have hA0 : ∀ i, (endFrame (windowCut c e s₀ τC αC τE αE loc loc' ρ) (loc i)).proj.1 ∈ A :=
    fun i => by rw [hP]; exact hW.mem_wall i
  have hnear : ∀ {b : Bool} {t' : ℝ}, depth b t' < 1 → t' ≠ endTime (!b) := by
    rintro b t' hd rfl
    cases b <;> simp [depth, endTime] at hd
  have hmem : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, ∃ κ', ∃ r ∈ drawnDomain κ',
      (windowCut c e s₀ τC αC τE αE loc loc' ρ p t).proj = drawnCurve c e κ' r := fun p t ht =>
    ⟨curveIndex (pieceIndex rC rE p).1, _, domain_eq_drawnDomain (pieceIndex rC rE p).1 ▸
      (h.piece_subset _ _).trans (IsCrossingData.times_subset _)
        (image_affineTime (h.times_lt _ _) ▸ mem_image_of_mem _ ht), by
      show (CutCurve.curve c e _ _).proj = _
      rw [curve_eq_strandCurve, proj_strandCurve]⟩
  refine ⟨hcut, hW.height, hside ▸ hW.tangle, hside' ▸ hW.tangle', hinj, hinj', hne,
    fun i => (hlen i).1, fun i => (hlen' i).1, fun i => by linarith [(hlen i).2.1],
    fun i => by linarith [(hlen' i).2.1], hleg, fun a => a.elim0, hleg', fun a => a.elim0,
    fun p t ht q hq he => ?_, fun i t q hq he => ?_, fun y hy hy' hA hcomp hh => ?_,
    fun x y _ _ _ => ⟨x.1, rfl⟩⟩
  · obtain ⟨κ', r, hr, hpr⟩ := hmem p t ht
    obtain ⟨i, x, hx, hix⟩ := hW.mem_box κ' r hr q hq (hpr.symm.trans he)
    obtain ⟨z, t', hz, hzt⟩ := hpoint i x hx
    have heq : (windowCut c e s₀ τC αC τE αE loc loc' ρ p t).proj =
        (windowCut c e s₀ τC αC τE αE loc loc' ρ z.1 t').proj :=
      hpr.trans (hix.trans hzt.symm)
    rcases hz with ⟨rfl, ht', hd'⟩ | ⟨rfl, ht', hd'⟩
    · rcases hcut.eq_or_eq_endTime (hne i i) ((hP i).trans (hP' i).symm) (hA0 i) ht ht'
        (hnear (lt_of_le_of_lt hd' (by linarith [(hlen i).2.1]))) heq with
        ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact .inl ⟨i, _, rfl, hd'⟩
      · exact .inr ⟨i, _, rfl, by rw [depth_endTime]; linarith [(hlen' i).1]⟩
    · rcases hcut.eq_or_eq_endTime (hne i i).symm ((hP' i).trans (hP i).symm)
        (by rw [hP']; exact hW.mem_wall i) ht ht'
        (hnear (lt_of_le_of_lt hd' (by linarith [(hlen' i).2.1]))) heq with
        ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact .inr ⟨i, _, rfl, hd'⟩
      · exact .inl ⟨i, _, rfl, by rw [depth_endTime]; linarith [(hlen i).1]⟩
  · obtain ⟨i', x, hx, hix⟩ := hW.mem_box (Sum.inl _) t (mem_univ t) q hq he
    obtain ⟨z, t', hz, hzt⟩ := hpoint i' x hx
    refine hcut.circle_edge i z.1 t t' (hz.elim (fun h => h.2.1) fun h => h.2.1) ?_
    exact hix.trans hzt.symm
  · obtain ⟨κ', r, hr, hpr⟩ := hmem y.1 (endTime y.2) (endTime_mem y.2)
    have hpr' : (endFrame (windowCut c e s₀ τC αC τE αE loc loc' ρ)
        (outerEdge 0 0 y.1, y.2)).proj = drawnCurve c e κ' r := hpr
    obtain ⟨i, hi⟩ := hW.mem_heights κ' r hr (Eq.mp (congrArg (fun z : S × ℝ => z.1 ∈ A) hpr') hA)
      ((congrArg (fun z : S × ℝ => connectedComponentIn A z.1) hpr').symm.trans hcomp)
      (Eq.mp (congrArg (fun z : S × ℝ => z.2 ∈ f '' Icc (-3 : ℝ) 3) hpr') hh)
    obtain ⟨z, -, hz, -⟩ := hcut.partner (loc i) (hA0 i)
    obtain rfl : loc' i = z :=
      ((hz (loc' i)).1 ((hP' i).trans (hP i).symm)).resolve_left (hne i i).symm
    rcases (hz y).1 ((hpr.trans hi).trans (hP i).symm) with h1 | h1
    · exact hy i h1.symm
    · exact hy' i h1.symm

include hW h in
/-- The reframed pieces and the free circles have the oriented framed points of the drawing. -/
theorem webFrames_windowCut (hp : IsWebParam n c e) :
    webFrames (freeCircles rC c) (windowCut c e s₀ τC αC τE αE loc loc' ρ) = webFrames c e := by
  rw [← h.webFrames_pieces hp]
  exact webFrames_reframe fun p t _ => windowWeight_pos hW.pos p t

end Cut

include h in
omit hW in
/-- The vertices of the reframed pieces off the wall are those of the drawing. -/
theorem webVertices_windowCut (hp : IsWebParam n c e) (hT : IsCrossingDrawing A c e) :
    {p ∈ webVertices (windowCut c e s₀ τC αC τE αE loc loc' ρ) | p.1 ∉ A} = webVertices e :=
  h.webVertices_pieces hp hT

end IsWindowStrands

end WallTangle

end Skein
