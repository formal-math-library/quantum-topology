import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Greedy
import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Orientation
import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Polygon
import Canon.Other.Proofs.Lemmas.Manifold.RunTube.Basic

/-!
# The straight runs of the greedy layout

The corners of the polygon of a layout bound `16 * n` straight runs with the same points as the
lattice polygon. Their shadows meet only at their ends and at the crossings, so the pairs of runs
with meeting shadows are linearly many in the crossings. A code without crossings gets the four
sides of a unit square.

## Main definitions

* `Canon.UnorientedDiagram.Layout.runs`, `Canon.UnorientedDiagram.layoutRuns`.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.body_runs`: the runs have the points of the polygon.
* `Canon.UnorientedDiagram.Layout.IsValid.isAxisParallel_of_mem_runs`.
* `Canon.UnorientedDiagram.exists_layout_runs`, `Canon.UnorientedDiagram.length_meetingPairs_le`.
-/

noncomputable section

open Canon.RunTube in
/-- Pairs of runs with meeting shadows, counted run by run. -/
theorem Canon.RunTube.length_meetingPairs_le_mul (R : List Run) (C : ℕ)
    (h : ∀ r ∈ R, R.countP (fun s => decide (ShadowsMeet r s)) ≤ C) :
    (meetingPairs R).length ≤ R.length * C := by
  have key : ∀ A : List Run, (∀ r ∈ A, R.countP (fun s => decide (ShadowsMeet r s)) ≤ C) →
      ((A.product R).filter fun q => decide (ShadowsMeet q.1 q.2)).length ≤ A.length * C := by
    intro A
    induction A with
    | nil => simp
    | cons r A ih =>
      intro hA
      rw [show (r :: A).product R = R.map (fun b => (r, b)) ++ A.product R from rfl,
        List.filter_append, List.length_append, List.length_cons,
        Nat.add_mul, one_mul, List.filter_map, List.length_map, Nat.add_comm]
      refine Nat.add_le_add (ih fun s hs => hA s (List.mem_cons_of_mem _ hs)) ?_
      rw [← List.countP_eq_length_filter]
      exact hA r List.mem_cons_self
  exact key R h

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram}

namespace Layout

variable (P : D.Layout)

/-- The straight runs of the polygon of a layout, from corner to corner. -/
def runs (x₀ : Fin D.numCrossings × Fin 4) : List RunTube.Run :=
  (List.range (16 * D.numCrossings)).map fun k => (P.corner x₀ k, P.corner x₀ (k + 1))

variable {P} {x₀ : Fin D.numCrossings × Fin 4}

/-- The plane curve repeats after a round. -/
theorem piecePoint_mod (hk : D.IsKnotDiagram) (K : ℕ) :
    P.piecePoint x₀ (K % (8 * D.numCrossings)) = P.piecePoint x₀ K := by
  have h4 : K % (8 * D.numCrossings) % 4 = K % 4 :=
    Nat.mod_mod_of_dvd K ⟨2 * D.numCrossings, by ring⟩
  have hdiv : K % (8 * D.numCrossings) / 4 = K / 4 % (2 * D.numCrossings) := by
    rw [show 8 * D.numCrossings = 4 * (2 * D.numCrossings) by ring, Nat.mod_mul]
    omega
  have hvis : ∀ i, visit x₀ (i % (2 * D.numCrossings)) = visit x₀ i := fun i => by
    conv_rhs => rw [← Nat.mod_add_div i (2 * D.numCrossings)]
    induction i / (2 * D.numCrossings) with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, visit_add, hk.visit_two_mul]
      exact ih
  funext a
  rw [piecePoint, piecePoint, h4, hdiv, hvis]

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- The runs are parallel to the axes and run between the heights `-1` and `1`. -/
theorem isAxisParallel_of_mem_runs {r : RunTube.Run} (hr : r ∈ P.runs x₀) :
    RunTube.IsAxisParallel r ∧ |r.1.2.2| ≤ 1 ∧ |r.2.2.2| ≤ 1 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr
  have hz : ∀ k, |(P.corner x₀ k).2.2| ≤ 1 := fun k => by
    simp only [corner, passageVertex, height]
    split_ifs <;> simp
  exact ⟨hP.isAxial_corner x₀ k, hz k, hz (k + 1)⟩

/-- A point of the shadow of a run lies on the plane curve, on the piece under the run or at the
start of the next one. -/
theorem exists_piecePoint_of_mem_shadow (hk : D.IsKnotDiagram) {k : ℕ}
    (hk' : k < 16 * D.numCrossings) {a b : ℤ}
    (ha : min (P.corner x₀ k).1 (P.corner x₀ (k + 1)).1 ≤ a ∧
      a ≤ max (P.corner x₀ k).1 (P.corner x₀ (k + 1)).1)
    (hb : min (P.corner x₀ k).2.1 (P.corner x₀ (k + 1)).2.1 ≤ b ∧
      b ≤ max (P.corner x₀ k).2.1 (P.corner x₀ (k + 1)).2.1) :
    ∃ K < 8 * D.numCrossings, ∃ f ∈ Set.Ico (0 : ℝ) 1,
      P.piecePoint x₀ K f = toPlane (a, b) ∧
      (K = 4 * (k / 8) + P.bridgePiece (visit x₀ (k / 8)) (k % 8) ∨
        K = (4 * (k / 8) + P.bridgePiece (visit x₀ (k / 8)) (k % 8) + 1) %
          (8 * D.numCrossings)) := by
  set K := 4 * (k / 8) + P.bridgePiece (visit x₀ (k / 8)) (k % 8) with hK
  obtain ⟨s0, s1, e1, se, -, -⟩ :=
    hP.bridge_spec (u := 0) (by simp) (visit x₀ (k / 8)) (r := k % 8)
  set s := P.bridgeStart (visit x₀ (k / 8)) 0 (k % 8)
  set e := P.bridgeEnd (visit x₀ (k / 8)) 0 (k % 8)
  have hA : P.piecePoint x₀ K s = toPlane ((P.corner x₀ k).1, (P.corner x₀ k).2.1) :=
    (spacePoint_inj.1 (hP.liftVertex_zero k)).1
  have hB : P.piecePoint x₀ K e = toPlane ((P.corner x₀ (k + 1)).1, (P.corner x₀ (k + 1)).2.1) :=
    (spacePoint_inj.1 ((hP.lift_succ k).1.symm.trans (hP.liftVertex_zero (k + 1)))).1
  -- the place of the point along the run
  have between : ∀ u v w : ℤ, min u v ≤ w → w ≤ max u v →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, (w : ℝ) = u + t * ((v : ℝ) - u) := fun u v w h1 h2 => by
    have h1' : min (u : ℝ) v ≤ w := by exact_mod_cast h1
    have h2' : (w : ℝ) ≤ max (u : ℝ) v := by exact_mod_cast h2
    have h := Set.mem_uIcc.2 (by
      rcases le_total (u : ℝ) v with h | h <;> simp only [h, min_eq_left, min_eq_right,
        max_eq_left, max_eq_right] at h1' h2'
      exacts [Or.inl ⟨h1', h2'⟩, Or.inr ⟨h1', h2'⟩] : (u : ℝ) ≤ w ∧ (w : ℝ) ≤ v ∨
        (v : ℝ) ≤ w ∧ (w : ℝ) ≤ u)
    rw [← segment_eq_uIcc, segment_eq_image'] at h
    obtain ⟨t, ht, e⟩ := h
    exact ⟨t, ht, by simpa [eq_comm] using e⟩
  obtain ⟨t, ht, hta, htb⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (a : ℝ) = (P.corner x₀ k).1 +
        t * (((P.corner x₀ (k + 1)).1 : ℝ) - (P.corner x₀ k).1) ∧
      (b : ℝ) = (P.corner x₀ k).2.1 +
        t * (((P.corner x₀ (k + 1)).2.1 : ℝ) - (P.corner x₀ k).2.1) := by
    obtain ⟨t₁, ht₁, e₁⟩ := between _ _ a ha.1 ha.2
    obtain ⟨t₂, ht₂, e₂⟩ := between _ _ b hb.1 hb.2
    rcases hP.isAxial_corner x₀ k with ⟨h₁, h₂⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact ⟨t₁, ht₁, e₁, by simpa [h₂] using e₂⟩
    · exact ⟨t₂, ht₂, by simpa [h₁] using e₁, e₂⟩
    · exact ⟨t₁, ht₁, e₁, by simpa [h₁] using e₂⟩
  have hp : P.piecePoint x₀ K (s + t * (e - s)) = toPlane (a, b) := by
    rw [← piecePoint_combine, hA, hB]
    simp only [toPlane, ← hta, ← htb]
  have hKlt : K < 8 * D.numCrossings := by
    have := bridgePiece_le (P := P) (x := visit x₀ (k / 8)) (Nat.mod_lt k (show 0 < 8 by norm_num))
    omega
  have hle : s + t * (e - s) ≤ 1 := by nlinarith [ht.2]
  rcases hle.lt_or_eq with hlt | heq
  · exact ⟨K, hKlt, _, ⟨add_nonneg s0 (mul_nonneg ht.1 (sub_nonneg.2 se)), hlt⟩, hp, .inl rfl⟩
  · refine ⟨_, Nat.mod_lt _ (by omega), 0, by simp, ?_, .inr rfl⟩
    rw [piecePoint_mod hk, ← hP.piecePoint_succ, ← hp, heq]

/-- Few runs have shadows that meet the shadow of a given one. -/
theorem countP_shadowsMeet_le (hk : D.IsKnotDiagram) {r : RunTube.Run} (hr : r ∈ P.runs x₀) :
    (P.runs x₀).countP (fun s => decide (RunTube.ShadowsMeet r s)) ≤ 64 := by
  classical
  obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hr
  rw [List.mem_range] at hk'
  set m := 8 * D.numCrossings
  -- the piece of the other visit at a crossing
  have hpart : ∀ i < 2 * D.numCrossings, ∃ j, ∀ j' < 2 * D.numCrossings, i ≠ j' →
      (visit x₀ i).1 = (visit x₀ j').1 → j' = j := fun i hi => by
    obtain ⟨j, -, hu⟩ := (existsUnique_visit (x₀ := x₀) hk hi).1
    exact ⟨j, fun j' hj' hne hc => hu j' ⟨hj', hne.symm, hc.symm⟩⟩
  choose! other hother using hpart
  let near : ℕ → Finset ℕ := fun K =>
    {K, 4 * other (K / 4) + P.crossingSide (visit x₀ (other (K / 4)))}
  set K₀ := 4 * (k / 8) + P.bridgePiece (visit x₀ (k / 8)) (k % 8)
  let pieces : Finset ℕ := (near K₀ ∪ near ((K₀ + 1) % m)).biUnion fun L => {L, (L + (m - 1)) % m}
  let allowed : Finset ℕ := pieces.biUnion fun L => (Finset.range 8).image (8 * (L / 4) + ·)
  have hcard : allowed.card ≤ 64 := by
    have hnear : ∀ K, (near K).card ≤ 2 := fun K => Finset.card_le_two
    have hpieces : pieces.card ≤ 4 * 2 := by
      refine (Finset.card_biUnion_le_card_mul _ _ 2 fun L _ => Finset.card_le_two).trans
        (Nat.mul_le_mul_right 2 ((Finset.card_union_le _ _).trans ?_))
      have := hnear K₀
      have := hnear ((K₀ + 1) % m)
      omega
    refine (Finset.card_biUnion_le_card_mul _ _ 8 fun L _ => Finset.card_image_le.trans
      (by simp)).trans ?_
    omega
  rw [runs, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine (Finset.card_le_card fun l hl => ?_).trans hcard
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Function.comp_apply,
    decide_eq_true_eq] at hl
  obtain ⟨hl', hmeet⟩ := hl
  simp only [RunTube.ShadowsMeet] at hmeet
  obtain ⟨K, hKm, f, hf, ef, hKk⟩ := hP.exists_piecePoint_of_mem_shadow (x₀ := x₀) hk hk'
    (a := max (min (P.corner x₀ k).1 (P.corner x₀ (k + 1)).1)
      (min (P.corner x₀ l).1 (P.corner x₀ (l + 1)).1))
    (b := max (min (P.corner x₀ k).2.1 (P.corner x₀ (k + 1)).2.1)
      (min (P.corner x₀ l).2.1 (P.corner x₀ (l + 1)).2.1)) (by omega) (by omega)
  obtain ⟨L, hLm, g, hg, eg, hLl⟩ := hP.exists_piecePoint_of_mem_shadow (x₀ := x₀) hk hl'
    (a := max (min (P.corner x₀ k).1 (P.corner x₀ (k + 1)).1)
      (min (P.corner x₀ l).1 (P.corner x₀ (l + 1)).1))
    (b := max (min (P.corner x₀ k).2.1 (P.corner x₀ (k + 1)).2.1)
      (min (P.corner x₀ l).2.1 (P.corner x₀ (l + 1)).2.1)) (by omega) (by omega)
  have hL : L ∈ near K := by
    simp only [near, Finset.mem_insert, Finset.mem_singleton]
    rcases hP.piecePoint_eq hk hKm hLm hf hg (ef.trans eg.symm) with
      ⟨e, -⟩ | ⟨i, hi, j, hj, hij, hc, eK, -, eL, -⟩
    · exact .inl e.symm
    · have := P.crossingSide_le (visit x₀ i)
      rw [show K / 4 = i by omega, ← hother i hi j hj hij hc]
      exact .inr eL
  have hb := bridgePiece_le (P := P) (x := visit x₀ (l / 8)) (Nat.mod_lt l (show 0 < 8 by norm_num))
  set L₀ := 4 * (l / 8) + P.bridgePiece (visit x₀ (l / 8)) (l % 8) with hL₀
  have hback : L₀ ∈ pieces := by
    simp only [pieces, Finset.mem_biUnion, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨L, by rcases hKk with e | e <;> rw [e] at hL <;> [exact .inl hL; exact .inr hL], ?_⟩
    rcases hLl with e | e
    · exact .inl e.symm
    · refine .inr ?_
      rw [e, Nat.mod_add_mod, show L₀ + 1 + (m - 1) = L₀ + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  simp only [allowed, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  exact ⟨L₀, hback, l % 8, Nat.mod_lt _ (by norm_num), by omega⟩

/-- The runs have the points of the steps of the lattice polygon. -/
theorem body_runs (hk : D.IsKnotDiagram) (hn : 0 < D.numCrossings) :
    RunTube.body (P.runs (⟨0, hn⟩, 0)) = ⋃ k ∈ Finset.range P.latticePolygon.length,
      segment ℝ
        (GridExterior.latticePoint (GridPoint.coord (LatticePolygon.point P.latticePolygon k)))
        (GridExterior.latticePoint
          (GridPoint.coord (LatticePolygon.point P.latticePolygon (k + 1)))) := by
  obtain ⟨σ, h0, hN, hσ, hp, -⟩ := hP.latticePolygon_spec hk hn
  dsimp only at hp
  set m := 16 * D.numCrossings
  have hq : ∀ k, RunTube.spacePoint (P.corner (⟨0, hn⟩, 0) k) =
      P.liftVertex (⟨0, hn⟩, 0) 0 k := fun k => by
    rw [hP.liftVertex_zero]
    rfl
  have hblock : ∀ j ≤ m, ∀ k < σ j, ∃ i < j, σ i ≤ k ∧ k < σ (i + 1) := fun j hj => by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      intro k hk
      by_cases h : k < σ j
      · obtain ⟨i, hi, h'⟩ := ih (by omega) k h
        exact ⟨i, by omega, h'⟩
      · exact ⟨j, by omega, by omega, hk⟩
  ext y
  simp only [RunTube.body, runs, Set.mem_iUnion, List.mem_map, List.mem_range, Finset.mem_range,
    exists_prop]
  constructor
  · rintro ⟨-, ⟨j, hj, rfl⟩, hy⟩
    rw [hq, hq, segment_eq_image'] at hy
    obtain ⟨θ, hθ, rfl⟩ := hy
    have hlen : 0 < σ (j + 1) - σ j := Nat.sub_pos_of_lt (hσ j hj)
    set len := σ (j + 1) - σ j with hlen'
    have hr : (0 : ℝ) < len := Nat.cast_pos.2 hlen
    obtain ⟨l, hl, h1, h2⟩ : ∃ l < len, (l : ℝ) ≤ θ * len ∧ θ * len ≤ l + 1 := by
      rcases lt_or_ge (θ * len) len with h | h
      · exact ⟨⌊θ * len⌋₊, (Nat.floor_lt (mul_nonneg hθ.1 hr.le)).2 h,
          Nat.floor_le (mul_nonneg hθ.1 hr.le), (Nat.lt_floor_add_one _).le⟩
      · refine ⟨len - 1, by omega, ?_, ?_⟩ <;>
          rw [show ((len - 1 : ℕ) : ℝ) = len - 1 by rw [Nat.cast_sub hlen]; norm_num] <;>
          nlinarith [hθ.2]
    have hle : σ (j + 1) ≤ σ m := by
      have : ∀ d, j + 1 + d ≤ m → σ (j + 1) ≤ σ (j + 1 + d) := fun d hd => by
        induction d with
        | zero => rfl
        | succ d ih => exact (ih (by omega)).trans (hσ _ (by omega)).le
      simpa [show j + 1 + (m - (j + 1)) = m by omega] using this (m - (j + 1)) (by omega)
    refine ⟨σ j + l, by omega, ?_⟩
    rw [show σ j + l + 1 = σ j + (l + 1) by omega, hp j hj l (by omega), hp j hj (l + 1) (by omega),
      segment_eq_image']
    refine ⟨θ * len - l, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [Nat.cast_add, Nat.cast_one, add_sub_add_left_eq_sub, ← sub_smul, smul_smul]
    rw [add_assoc, ← add_smul]
    congr 2
    rw [show σ (j + 1) - σ j = len from rfl]
    field_simp
    ring
  · rintro ⟨k, hk', hy⟩
    obtain ⟨j, hj, h1, h2⟩ := hblock m le_rfl k (hN ▸ hk')
    refine ⟨_, ⟨j, hj, rfl⟩, ?_⟩
    have e1 := hp j hj (k - σ j) (by omega)
    have e2 := hp j hj (k + 1 - σ j) (by omega)
    rw [show σ j + (k - σ j) = k by omega] at e1
    rw [show σ j + (k + 1 - σ j) = k + 1 by omega] at e2
    rw [e1, e2] at hy
    rw [hq, hq]
    refine (convex_segment _ _).segment_subset ?_ ?_ hy <;> rw [segment_eq_image'] <;>
      refine ⟨_, ⟨by positivity, div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩, rfl⟩ <;>
      exact Nat.cast_le.2 (by omega)

end IsValid

end Layout

/-- The corners of the unit square, a lattice polygon. -/
def unitSquare : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0)]

/-- The runs from which the exterior of the knot of a code is built: those of the greedy layout,
and the sides of the unit square when there is no crossing. -/
def layoutRuns (D : UnorientedDiagram) : List RunTube.Run :=
  if h : 0 < D.numCrossings then D.greedyLayout.runs (⟨0, h⟩, 0)
  else (List.range 4).map fun k => (unitSquare.getD k 0, unitSquare.getD ((k + 1) % 4) 0)

/-- The unit square is a lattice polygon. -/
theorem isLatticePolygon_unitSquare : IsLatticePolygon unitSquare :=
  ⟨by decide, le_rfl, by decide⟩

/-- The runs of a code without crossings have the points of the sides of the square. -/
theorem body_layoutRuns_of_numCrossings_eq_zero (h : D.numCrossings = 0) :
    RunTube.body (layoutRuns D) = ⋃ k ∈ Finset.range unitSquare.length,
      segment ℝ (GridExterior.latticePoint (GridPoint.coord (LatticePolygon.point unitSquare k)))
        (GridExterior.latticePoint
          (GridPoint.coord (LatticePolygon.point unitSquare (k + 1)))) := by
  have e : ∀ k, GridExterior.latticePoint (GridPoint.coord (LatticePolygon.point unitSquare k)) =
      RunTube.spacePoint (unitSquare.getD (k % 4) 0) := fun k => by
    ext i
    fin_cases i <;> rfl
  ext y
  simp only [layoutRuns, h, lt_irrefl, dite_false, RunTube.body, e]
  simp [unitSquare, List.range_succ, Finset.range_add_one]
  tauto

/-- The runs are parallel to the axes, not none, and run between the heights `-1` and `1`. -/
theorem layoutRuns_spec (hD : D.IsPlanar) :
    layoutRuns D ≠ [] ∧
      ∀ r ∈ layoutRuns D, RunTube.IsAxisParallel r ∧ |r.1.2.2| ≤ 1 ∧ |r.2.2.2| ≤ 1 := by
  rw [layoutRuns]
  split_ifs with h
  · exact ⟨by simp [Layout.runs, List.range_eq_nil]; omega,
      fun r hr => hD.isValid_greedyLayout.isAxisParallel_of_mem_runs hr⟩
  · refine ⟨by simp, fun r hr => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
    rw [List.mem_range] at hk
    interval_cases k <;> simp [RunTube.IsAxisParallel, unitSquare]

/-- **The runs of a planar knot code have linearly many pairs with meeting shadows.** -/
theorem length_meetingPairs_le (hD : D.IsPlanar) (hk : D.IsKnotDiagram) :
    (RunTube.meetingPairs (layoutRuns D)).length ≤ 1024 * (D.numCrossings + 1) := by
  rw [layoutRuns]
  split_ifs with h
  · refine (RunTube.length_meetingPairs_le_mul _ 64 fun r hr =>
      hD.isValid_greedyLayout.countP_shadowsMeet_le hk hr).trans ?_
    simp [Layout.runs]
    omega
  · refine (RunTube.length_meetingPairs_le_mul _ 4 fun r _ =>
      List.countP_le_length.trans (by simp)).trans ?_
    simp
    omega

/-- **A planar knot code with crossings has a valid layout whose polygon has the points of the
runs.** -/
theorem exists_layout_runs (hD : D.IsPlanar) (hk : D.IsKnotDiagram) (hn : 0 < D.numCrossings) :
    ∃ P : D.Layout, P.IsValid ∧ RunTube.body (layoutRuns D) =
      ⋃ k ∈ Finset.range P.latticePolygon.length,
        segment ℝ
          (GridExterior.latticePoint (GridPoint.coord (LatticePolygon.point P.latticePolygon k)))
          (GridExterior.latticePoint
            (GridPoint.coord (LatticePolygon.point P.latticePolygon (k + 1)))) := by
  refine ⟨_, hD.isValid_greedyLayout, ?_⟩
  rw [layoutRuns, dif_pos hn]
  exact hD.isValid_greedyLayout.body_runs hk hn

end Canon.UnorientedDiagram

end
