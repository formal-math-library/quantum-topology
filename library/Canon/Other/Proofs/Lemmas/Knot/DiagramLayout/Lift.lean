import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Meets
import Canon.Other.Proofs.Lemmas.Knot.Polygon.Subdivision

/-!
# The polygons in space over the plane curve of a layout

For `u` between `0` and `1` a polygon lies over the plane curve and goes above or below it at the
crossings. At `u = 0` it does so by vertical steps, and its vertices are the corners of the lattice
polygon; at `u = 1` the steps are slanted and the shadow is the plane curve run through forwards.
All of these are embedded and have one type.

## Main definitions

* `Canon.UnorientedDiagram.Layout.liftVertex`: the polygons.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.isEmbedded_liftVertex`.
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {D : UnorientedDiagram} (P : D.Layout) (x₀ x : Fin D.numCrossings × Fin 4) (u : ℝ)

/-- The straight piece of the plane over which edge `r` of a passage lies. -/
def bridgePiece (r : ℕ) : ℕ :=
  if r < P.crossingSide x then r else if r ≤ P.crossingSide x + 4 then P.crossingSide x else r - 4

/-- The five stretches of the piece through the crossing end at these parts of it. -/
def bridgeMark : ℕ → ℝ
  | 0 => 0
  | 1 => ((P.crossOffset x : ℝ) - 1) / P.crossRun x
  | 2 => ((P.crossOffset x : ℝ) - 1 + u / 2) / P.crossRun x
  | 3 => ((P.crossOffset x : ℝ) + 1 - u / 2) / P.crossRun x
  | 4 => ((P.crossOffset x : ℝ) + 1) / P.crossRun x
  | _ => 1

/-- Where on its piece edge `r` of a passage starts. -/
def bridgeStart (r : ℕ) : ℝ :=
  if P.crossingSide x ≤ r ∧ r ≤ P.crossingSide x + 4 then
    P.bridgeMark x u (r - P.crossingSide x) else 0

/-- Where on its piece edge `r` of a passage ends. -/
def bridgeEnd (r : ℕ) : ℝ :=
  if P.crossingSide x ≤ r ∧ r ≤ P.crossingSide x + 4 then
    P.bridgeMark x u (r - P.crossingSide x + 1) else 1

/-- The height of vertex `r` of a passage. -/
def bridgeLevel (r : ℕ) : ℝ :=
  if r = P.crossingSide x + 2 ∨ r = P.crossingSide x + 3 then (height x : ℝ) else 0

/-- The point in space over a point of the plane. -/
def spacePoint (p : ℝ × ℝ) (z : ℝ) : E := !₂[p.1, p.2, z]

/-- The vertices of the polygon at `u`, eight for each passage. -/
def liftVertex (k : ℕ) : E :=
  spacePoint
    (P.piecePoint x₀ (4 * (k / 8) + P.bridgePiece (visit x₀ (k / 8)) (k % 8))
      (P.bridgeStart (visit x₀ (k / 8)) u (k % 8)))
    (P.bridgeLevel (visit x₀ (k / 8)) (k % 8))

/-- The place of a vertex along the plane curve. -/
def liftParam (k : ℕ) : ℝ :=
  (4 * (k / 8) + P.bridgePiece (visit x₀ (k / 8)) (k % 8) : ℕ) +
    P.bridgeStart (visit x₀ (k / 8)) u (k % 8)

variable {P x₀ x u}

/-- Points in space are equal when their coordinates are. -/
theorem spacePoint_inj {p q : ℝ × ℝ} {z w : ℝ} :
    spacePoint p z = spacePoint q w ↔ p = q ∧ z = w := by
  constructor
  · intro h
    have h0 := congrArg (fun v : E => v 0) h
    have h1 := congrArg (fun v : E => v 1) h
    have h2 := congrArg (fun v : E => v 2) h
    simp [spacePoint] at h0 h1 h2
    exact ⟨Prod.ext h0 h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Points in space combine coordinatewise. -/
theorem spacePoint_combine (p q : ℝ × ℝ) (z w a : ℝ) :
    spacePoint p z + a • (spacePoint q w - spacePoint p z) =
      spacePoint (p.1 + a * (q.1 - p.1), p.2 + a * (q.2 - p.2)) (z + a * (w - z)) := by
  ext i
  fin_cases i <;> simp [spacePoint]

/-- The plane curve is affine on each piece. -/
theorem piecePoint_combine (K : ℕ) (s t a : ℝ) :
    ((P.piecePoint x₀ K s).1 + a * ((P.piecePoint x₀ K t).1 - (P.piecePoint x₀ K s).1),
      (P.piecePoint x₀ K s).2 + a * ((P.piecePoint x₀ K t).2 - (P.piecePoint x₀ K s).2)) =
      P.piecePoint x₀ K (s + a * (t - s)) := by
  simp only [piecePoint, Prod.mk.injEq]
  constructor <;> ring

/-- The edge of a passage over a piece. -/
theorem bridgePiece_le {r : ℕ} (hr : r < 8) : P.bridgePiece x r < 4 := by
  have := P.crossingSide_le x
  rw [bridgePiece]
  split_ifs <;> omega

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- The marks increase from `0` to `1`, strictly but for the two steps at `u = 0`. -/
theorem bridgeMark_spec (hu : u ∈ Set.Icc (0 : ℝ) 1) (x : Fin D.numCrossings × Fin 4) :
    0 < P.bridgeMark x u 1 ∧ P.bridgeMark x u 1 ≤ P.bridgeMark x u 2 ∧
      P.bridgeMark x u 2 < P.crossFraction x ∧ P.crossFraction x < P.bridgeMark x u 3 ∧
      P.bridgeMark x u 3 ≤ P.bridgeMark x u 4 ∧ P.bridgeMark x u 4 < 1 ∧
      (0 < u → P.bridgeMark x u 1 < P.bridgeMark x u 2 ∧
        P.bridgeMark x u 3 < P.bridgeMark x u 4) := by
  obtain ⟨-, h1, h2, -, -⟩ := hP.crossing_spec x
  have h1' : (2 : ℝ) ≤ P.crossOffset x := by exact_mod_cast h1
  have h2' : (P.crossOffset x : ℝ) + 2 ≤ P.crossRun x := by exact_mod_cast h2
  have hR : (0 : ℝ) < P.crossRun x := by linarith
  obtain ⟨hu0, hu1⟩ := hu
  simp only [bridgeMark, crossFraction, div_lt_div_iff_of_pos_right hR,
    div_le_div_iff_of_pos_right hR, lt_div_iff₀ hR, div_lt_one hR]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    fun hpos => ⟨by linarith, by linarith⟩⟩

/-- Each edge runs forwards on its piece; only the steps at `u = 0` are level, and they change
the height. -/
theorem bridge_spec (hu : u ∈ Set.Icc (0 : ℝ) 1) (x : Fin D.numCrossings × Fin 4) {r : ℕ} :
    0 ≤ P.bridgeStart x u r ∧ P.bridgeStart x u r < 1 ∧ P.bridgeEnd x u r ≤ 1 ∧
      P.bridgeStart x u r ≤ P.bridgeEnd x u r ∧
      (P.bridgeStart x u r = P.bridgeEnd x u r →
        u = 0 ∧ (r = P.crossingSide x + 1 ∨ r = P.crossingSide x + 3)) ∧
      (P.bridgePiece x r = P.crossingSide x → P.bridgeStart x u r ≤ P.crossFraction x →
        P.crossFraction x ≤ P.bridgeEnd x u r → r = P.crossingSide x + 2) := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hP.bridgeMark_spec hu x
  have h0 : P.bridgeMark x u 0 = 0 := rfl
  have h5 : P.bridgeMark x u 5 = 1 := rfl
  have hu' : ∀ {a b : ℝ}, (0 < u → a < b) → a = b → u = 0 := fun h e =>
    le_antisymm (not_lt.1 fun hp => (h hp).ne e) hu.1
  by_cases hr : P.crossingSide x ≤ r ∧ r ≤ P.crossingSide x + 4
  · rw [bridgeStart, bridgeEnd, if_pos hr, if_pos hr]
    obtain ⟨j, rfl⟩ : ∃ j, r = P.crossingSide x + j := ⟨r - P.crossingSide x, by omega⟩
    rw [Nat.add_sub_cancel_left]
    obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    all_goals
      refine ⟨by linarith, by linarith, by linarith, by linarith, fun e => ?_, fun _ e1 e2 => ?_⟩
    · linarith
    · linarith
    · exact ⟨hu' (fun hp => (m7 hp).1) e, .inl rfl⟩
    · linarith
    · linarith
    · rfl
    · exact ⟨hu' (fun hp => (m7 hp).2) e, .inr rfl⟩
    · linarith
    · linarith
    · linarith
  · rw [bridgeStart, bridgeEnd, if_neg hr, if_neg hr]
    refine ⟨le_rfl, one_pos, le_rfl, zero_le_one, fun e => absurd e zero_ne_one, fun h _ _ => ?_⟩
    rw [bridgePiece] at h
    split_ifs at h <;> omega

/-- The pieces follow one another. -/
theorem piecePoint_succ (K : ℕ) : P.piecePoint x₀ K 1 = P.piecePoint x₀ (K + 1) 0 := by
  simp only [piecePoint, sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero]
  by_cases h : K % 4 = 3
  · rw [show (K + 1) / 4 = K / 4 + 1 by omega, show (K + 1) % 4 = 0 by omega, h, visit_succ]
    simp [passageCorner, hP.top_edge]
  · rw [show (K + 1) / 4 = K / 4 by omega, show (K + 1) % 4 = K % 4 + 1 by omega]

/-- The vertex that ends an edge, seen from that edge. -/
theorem lift_succ (k : ℕ) :
    P.liftVertex x₀ u (k + 1) =
        spacePoint (P.piecePoint x₀ (4 * (k / 8) + P.bridgePiece (visit x₀ (k / 8)) (k % 8))
            (P.bridgeEnd (visit x₀ (k / 8)) u (k % 8)))
          (P.bridgeLevel (visit x₀ (k / 8)) (k % 8 + 1)) ∧
      P.liftParam x₀ u (k + 1) =
        (4 * (k / 8) + P.bridgePiece (visit x₀ (k / 8)) (k % 8) : ℕ) +
          P.bridgeEnd (visit x₀ (k / 8)) u (k % 8) := by
  set i := k / 8
  set r := k % 8 with hrdef
  set x := visit x₀ i
  have hg := P.crossingSide_le x
  have hr8 : r < 8 := Nat.mod_lt _ (by norm_num)
  rcases Nat.lt_or_ge r 7 with hr | hr
  · rw [liftVertex, liftParam, show (k + 1) / 8 = i by omega, show (k + 1) % 8 = r + 1 by omega]
    change spacePoint (P.piecePoint x₀ _ _) _ = _ ∧ _
    by_cases hin : P.crossingSide x ≤ r ∧ r < P.crossingSide x + 4
    · -- both edges on the piece through the crossing
      have e1 : P.bridgePiece x (r + 1) = P.bridgePiece x r := by
        rw [bridgePiece, bridgePiece]; split_ifs <;> omega
      have e2 : P.bridgeStart x u (r + 1) = P.bridgeEnd x u r := by
        rw [bridgeStart, bridgeEnd, if_pos (by omega), if_pos (by omega),
          show r + 1 - P.crossingSide x = r - P.crossingSide x + 1 by omega]
      rw [e1, e2]
      exact ⟨rfl, rfl⟩
    · -- the next edge begins the next piece
      have e1 : P.bridgePiece x (r + 1) = P.bridgePiece x r + 1 := by
        rw [bridgePiece, bridgePiece]; split_ifs <;> omega
      have e2 : P.bridgeStart x u (r + 1) = 0 := by
        rw [bridgeStart]
        split_ifs with h
        · rw [show r + 1 - P.crossingSide x = 0 by omega]; rfl
        · rfl
      have e3 : P.bridgeEnd x u r = 1 := by
        rw [bridgeEnd]
        split_ifs with h
        · rw [show r - P.crossingSide x + 1 = 5 by omega]; rfl
        · rfl
      rw [e1, e2, e3, hP.piecePoint_succ, ← Nat.add_assoc]
      refine ⟨rfl, ?_⟩
      push_cast
      ring
  · have hr7 : r = 7 := by omega
    rw [liftVertex, liftParam, show (k + 1) / 8 = i + 1 by omega, show (k + 1) % 8 = 0 by omega]
    have e1 : P.bridgePiece (visit x₀ (i + 1)) 0 = 0 := by
      rw [bridgePiece]; split_ifs <;> omega
    have e2 : P.bridgeStart (visit x₀ (i + 1)) u 0 = 0 := by
      rw [bridgeStart]
      split_ifs with h
      · rw [Nat.zero_sub]; rfl
      · rfl
    have e3 : P.bridgePiece x r = 3 := by rw [bridgePiece]; split_ifs <;> omega
    have e4 : P.bridgeEnd x u r = 1 := by rw [bridgeEnd, if_neg (by omega)]
    have e5 : P.bridgeLevel x (r + 1) = 0 := by rw [bridgeLevel, if_neg (by omega)]
    have e6 : P.bridgeLevel (visit x₀ (i + 1)) 0 = 0 := by rw [bridgeLevel, if_neg (by omega)]
    rw [e1, e2, e3, e4, e5, e6, hP.piecePoint_succ, show 4 * (i + 1) + 0 = 4 * i + 3 + 1 by omega]
    refine ⟨rfl, ?_⟩
    push_cast
    ring

/-- A point on an edge of the polygon. -/
theorem lift_point (k : ℕ) (a : ℝ) :
    P.liftVertex x₀ u k + a • (P.liftVertex x₀ u (k + 1) - P.liftVertex x₀ u k) =
      spacePoint (P.piecePoint x₀ (4 * (k / 8) + P.bridgePiece (visit x₀ (k / 8)) (k % 8))
          (P.bridgeStart (visit x₀ (k / 8)) u (k % 8) + a *
            (P.bridgeEnd (visit x₀ (k / 8)) u (k % 8) -
              P.bridgeStart (visit x₀ (k / 8)) u (k % 8))))
        (P.bridgeLevel (visit x₀ (k / 8)) (k % 8) + a *
          (P.bridgeLevel (visit x₀ (k / 8)) (k % 8 + 1) -
            P.bridgeLevel (visit x₀ (k / 8)) (k % 8))) := by
  rw [(hP.lift_succ k).1, liftVertex, spacePoint_combine, piecePoint_combine]

omit hP in
/-- The two passages through one crossing are on its two levels. -/
theorem height_ne (hk : D.IsKnotDiagram) {i j : ℕ} (hi : i < 2 * D.numCrossings)
    (hj : j < 2 * D.numCrossings) (hij : i ≠ j) (hc : (visit x₀ i).1 = (visit x₀ j).1) :
    height (visit x₀ i) ≠ height (visit x₀ j) := by
  intro h
  have h2 : ((visit x₀ i).2 : ℕ) % 2 = ((visit x₀ j).2 : ℕ) % 2 := by
    simp only [height] at h
    split_ifs at h <;> omega
  rcases (show (visit x₀ j).2 = (visit x₀ i).2 ∨ (visit x₀ j).2 = (visit x₀ i).2 + 2 by omega) with
    e | e
  · exact hij (hk.visit_inj hi hj (Prod.ext hc e.symm))
  · exact opposite_visit_ne x₀ i j (Prod.ext hc e.symm)

/-- **The polygons over the plane curve are embedded.** -/
theorem isEmbedded_liftVertex (hk : D.IsKnotDiagram) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Polygon.IsEmbedded (16 * D.numCrossings) (P.liftVertex x₀ u) := by
  have hn : 0 < D.numCrossings := (Nat.zero_le _).trans_lt x₀.1.isLt
  have hclosed : P.liftVertex x₀ u (16 * D.numCrossings) = P.liftVertex x₀ u 0 := by
    rw [liftVertex, liftVertex, show 16 * D.numCrossings / 8 = 2 * D.numCrossings by omega,
      show 16 * D.numCrossings % 8 = 0 by omega, hk.visit_two_mul, Nat.zero_div, Nat.zero_mod,
      show visit x₀ 0 = x₀ from rfl]
    have e1 : P.bridgePiece x₀ 0 = 0 := by rw [bridgePiece]; split_ifs <;> omega
    simp only [e1, piecePoint, add_zero, Nat.mul_div_cancel_left _ (show 0 < 4 by norm_num),
      Nat.mul_mod_right, hk.visit_two_mul]
    rfl
  have hlevel : ∀ k, P.bridgeStart (visit x₀ (k / 8)) u (k % 8) =
      P.bridgeEnd (visit x₀ (k / 8)) u (k % 8) →
      P.bridgeLevel (visit x₀ (k / 8)) (k % 8) ≠ P.bridgeLevel (visit x₀ (k / 8)) (k % 8 + 1) := by
    intro k e
    obtain ⟨-, h⟩ := (hP.bridge_spec hu (visit x₀ (k / 8))).2.2.2.2.1 e
    have hh : (height (visit x₀ (k / 8)) : ℝ) ≠ 0 := by
      simp only [height]; split_ifs <;> norm_num
    rcases h with h | h <;> rw [h, bridgeLevel, bridgeLevel]
    · rw [if_neg (by omega), if_pos (by omega)]; exact hh.symm
    · rw [if_pos (by omega), if_neg (by omega)]; exact hh
  refine Polygon.isEmbedded_of_parameter (S := P.liftParam x₀ u) (by omega) hclosed
    (fun k _ => ?_) (fun k _ e => ?_) (fun k _ e => ?_) fun k hk' l hl a ha b hb e => ?_
  · rw [(hP.lift_succ k).2, liftParam]
    gcongr
    exact (hP.bridge_spec hu (visit x₀ (k / 8))).2.2.2.1
  · -- no two level edges in succession
    rw [(hP.lift_succ k).2, liftParam, add_right_inj] at e
    have h1 := ((hP.bridge_spec hu (visit x₀ (k / 8))).2.2.2.2.1 e).2
    have hg := P.crossingSide_le (visit x₀ (k / 8))
    refine lt_of_le_of_ne ?_ fun e' => ?_
    · rw [(hP.lift_succ (k + 1)).2, liftParam]
      gcongr
      exact (hP.bridge_spec hu (visit x₀ ((k + 1) / 8))).2.2.2.1
    · rw [(hP.lift_succ (k + 1)).2, liftParam, add_right_inj,
        show (k + 1) / 8 = k / 8 by omega, show (k + 1) % 8 = k % 8 + 1 by omega] at e'
      have h2 := ((hP.bridge_spec hu (visit x₀ (k / 8))).2.2.2.2.1 e').2
      omega
  · rw [(hP.lift_succ k).1, liftVertex, spacePoint_inj] at e
    exact hlevel k (hP.piecePoint_inj e.1) e.2
  · -- equal points are at one place along the curve
    rw [(hP.lift_succ k).2, (hP.lift_succ l).2, liftParam, liftParam]
    rw [hP.lift_point, hP.lift_point, spacePoint_inj] at e
    obtain ⟨e1, e2⟩ := e
    set i := k / 8 with hi
    set j := l / 8 with hj
    obtain ⟨s1, s2, s3, s4, -, -⟩ := hP.bridge_spec hu (visit x₀ i) (r := k % 8)
    obtain ⟨t1, t2, t3, t4, -, -⟩ := hP.bridge_spec hu (visit x₀ j) (r := l % 8)
    set s := P.bridgeStart (visit x₀ i) u (k % 8)
    set s' := P.bridgeEnd (visit x₀ i) u (k % 8)
    set t := P.bridgeStart (visit x₀ j) u (l % 8)
    set t' := P.bridgeEnd (visit x₀ j) u (l % 8)
    have mix : ∀ {c v w : ℝ}, c ∈ Set.Ico (0 : ℝ) 1 → 0 ≤ v → v < 1 → v ≤ w → w ≤ 1 →
        v + c * (w - v) ∈ Set.Ico (0 : ℝ) 1 := fun {c v w} hc h1 h2 h3 h4 =>
      ⟨add_nonneg h1 (mul_nonneg hc.1 (sub_nonneg.2 h3)), by
        linarith [mul_lt_mul_of_pos_left h2 (sub_pos.2 hc.2), mul_le_mul_of_nonneg_left h4 hc.1]⟩
    have hfa : s + a * (s' - s) ∈ Set.Ico (0 : ℝ) 1 := mix ha s1 s2 s4 s3
    have hfb : t + b * (t' - t) ∈ Set.Ico (0 : ℝ) 1 := mix hb t1 t2 t4 t3
    have hKi : P.bridgePiece (visit x₀ i) (k % 8) < 4 :=
      bridgePiece_le (Nat.mod_lt _ (by norm_num))
    have hKj : P.bridgePiece (visit x₀ j) (l % 8) < 4 :=
      bridgePiece_le (Nat.mod_lt _ (by norm_num))
    rcases hP.piecePoint_eq hk (by omega) (by omega) hfa hfb e1 with
      ⟨hK, hf⟩ | ⟨i', hi', j', hj', hij, hc, hKi', hfi, hKj', hfj⟩
    · simp only [add_sub_add_left_eq_sub, hK]
      linarith [hf]
    · exfalso
      have g1 := P.crossingSide_le (visit x₀ i')
      have g2 := P.crossingSide_le (visit x₀ j')
      have hii : i' = i := by omega
      have hjj : j' = j := by omega
      rw [hii] at hKi' hfi hij hc hi'
      rw [hjj] at hKj' hfj hij hc hj'
      have ra : k % 8 = P.crossingSide (visit x₀ i) + 2 :=
        (hP.bridge_spec hu (visit x₀ i)).2.2.2.2.2 (by omega)
          (by rw [← hfi]; nlinarith [ha.1]) (by rw [← hfi]; nlinarith [ha.2])
      have rb : l % 8 = P.crossingSide (visit x₀ j) + 2 :=
        (hP.bridge_spec hu (visit x₀ j)).2.2.2.2.2 (by omega)
          (by rw [← hfj]; nlinarith [hb.1]) (by rw [← hfj]; nlinarith [hb.2])
      refine height_ne hk hi' hj' hij hc ?_
      rw [ra, rb] at e2
      simp only [bridgeLevel, true_or, or_true, if_true, Nat.add_right_inj,
        show ∀ g : ℕ, g + 2 + 1 = g + 3 from fun g => by omega, sub_self, mul_zero, add_zero]
        at e2
      exact_mod_cast e2

omit hP in
/-- The polygon at `u` moves straight from the one at `0` to the one at `1`. -/
theorem liftVertex_eq (k : ℕ) :
    P.liftVertex x₀ u k = (1 - u) • P.liftVertex x₀ 0 k + u • P.liftVertex x₀ 1 k := by
  set i := k / 8
  set r := k % 8
  have hm : ∀ j, P.bridgeMark (visit x₀ i) u j =
      (1 - u) * P.bridgeMark (visit x₀ i) 0 j + u * P.bridgeMark (visit x₀ i) 1 j := fun j => by
    match j with
    | 0 => simp [bridgeMark]
    | 1 => simp only [bridgeMark]; ring
    | 2 => simp only [bridgeMark]; ring
    | 3 => simp only [bridgeMark]; ring
    | 4 => simp only [bridgeMark]; ring
    | (n + 5) => simp [bridgeMark]
  have hs : P.bridgeStart (visit x₀ i) u r =
      (1 - u) * P.bridgeStart (visit x₀ i) 0 r + u * P.bridgeStart (visit x₀ i) 1 r := by
    simp only [bridgeStart]
    split_ifs
    · exact hm _
    · ring
  simp only [liftVertex]
  rw [show k / 8 = i from rfl, show k % 8 = r from rfl, hs]
  ext j
  fin_cases j <;> simp [spacePoint, piecePoint] <;> ring

/-- At `u = 0` the vertices are the corners of the lattice polygon. -/
theorem liftVertex_zero (k : ℕ) :
    P.liftVertex x₀ 0 k = spacePoint (toPlane ((P.corner x₀ k).1, (P.corner x₀ k).2.1))
      ((P.corner x₀ k).2.2 : ℝ) := by
  set i := k / 8
  set r := k % 8
  set x := visit x₀ i
  have hg := P.crossingSide_le x
  obtain ⟨-, h1, h2, h3, h4⟩ := hP.crossing_spec x
  have hR : (P.crossRun x : ℝ) ≠ 0 := by
    exact_mod_cast (show P.crossRun x ≠ 0 by omega)
  have hr8 : r < 8 := Nat.mod_lt _ (by norm_num)
  rw [liftVertex, corner, spacePoint_inj]
  change P.piecePoint x₀ (4 * i + P.bridgePiece x r) (P.bridgeStart x 0 r) =
      toPlane ((P.passageVertex x r).1, (P.passageVertex x r).2.1) ∧
    P.bridgeLevel x r = ((P.passageVertex x r).2.2 : ℝ)
  rw [piecePoint, show (4 * i + P.bridgePiece x r) / 4 = i by
      have := bridgePiece_le (P := P) (x := x) hr8; omega,
    show (4 * i + P.bridgePiece x r) % 4 = P.bridgePiece x r by
      have := bridgePiece_le (P := P) (x := x) hr8; omega]
  simp only [passageVertex, bridgeLevel, bridgePiece, bridgeStart, toPlane, h3]
  rcases (show r < P.crossingSide x ∨ r = P.crossingSide x ∨ r = P.crossingSide x + 1 ∨
      r = P.crossingSide x + 2 ∨ r = P.crossingSide x + 3 ∨ r = P.crossingSide x + 4 ∨
      P.crossingSide x + 4 < r by omega) with e | e | e | e | e | e | e
  · rw [if_pos e, if_pos e.le, if_neg (by omega : ¬(_ ∧ _)), if_neg (by omega : ¬(_ ∨ _))]
    simp [x]
  · rw [e]
    simp [bridgeMark, x]
  all_goals
    first
    | (rw [e]
       simp [bridgeMark, show P.passageCorner (visit x₀ i) (P.crossingSide x + 1) = _ from h4]
       constructor <;> field_simp <;> ring)
    | simp [x, show ¬r < P.crossingSide x by omega, show ¬r ≤ P.crossingSide x + 4 by omega,
        show ¬r ≤ P.crossingSide x by omega, show r ≠ P.crossingSide x + 1 by omega,
        show r ≠ P.crossingSide x + 2 by omega, show r ≠ P.crossingSide x + 3 by omega,
        show r ≠ P.crossingSide x + 4 by omega]

end IsValid

end Canon.UnorientedDiagram.Layout
