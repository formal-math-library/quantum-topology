import Canon.Other.Proofs.Lemmas.Knot.Cable.Faces
import Canon.Other.Proofs.Lemmas.Knot.Crossing.Differences

/-!
# Potentials of a shaded cable as functions of the points

In the cable of a planar diagram a point of a grid lies in one region, so a shading and a
potential of the cable are functions of the points that agree where grids meet. The shading
alternates along the grid, and a difference across a crossing is the alternating sum round the
four points at its corners.
-/

noncomputable section

open Finset Module

namespace Canon

/-- The alternating sum of a function round the corners of the square with the given first
point. -/
def cellDiff {α F : Type*} [Add F] [Sub F] (G : α × ℕ × ℕ → F) (P : α × ℕ × ℕ) : F :=
  G P + G (P.1, P.2.1 + 1, P.2.2) - (G (P.1, P.2.1 + 1, P.2.2 + 1) + G (P.1, P.2.1, P.2.2 + 1))

namespace LinkDiagram

variable {D : LinkDiagram} {j : D.Component → ℕ}

/-- A slot of the cable in the corner of which a point lies. -/
def cornerSlot (hj : ∀ i, 0 < j i) (P : Fin D.numCrossings × ℕ × ℕ) :
    Fin (D.cable j).numCrossings × Fin 4 :=
  (D.cableNumbering j ⟨P.1, ⟨min P.2.1 (D.strandCopies j (P.1, false) - 1),
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (hj _) one_pos)⟩,
    (D.crossingOrder P.1 false).symm ⟨min P.2.2 (D.strandCopies j (P.1, true) - 1),
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (hj _) one_pos)⟩⟩,
    if P.2.1 < D.strandCopies j (P.1, false) then
      (if P.2.2 < D.strandCopies j (P.1, true) then 0 else 3)
    else if P.2.2 < D.strandCopies j (P.1, true) then 1 else 2)

theorem cornerPoint_cornerSlot (hj : ∀ i, 0 < j i) (c : Fin D.numCrossings) {X Y : ℕ}
    (hX : X ≤ D.strandCopies j (c, false)) (hY : Y ≤ D.strandCopies j (c, true)) :
    D.cornerPoint j (cornerSlot hj (c, X, Y)) = (c, X, Y) := by
  unfold cornerSlot
  erw [cornerPoint_numbering]
  have hA : 0 < D.strandCopies j (c, false) := hj _
  have hB : 0 < D.strandCopies j (c, true) := hj _
  rw [Equiv.apply_symm_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> split_ifs <;> simp <;> omega

/-- A sum over the crossings of a cable of a function of their first corners, grid by grid. -/
theorem sum_cornerPoint {M : Type*} [AddCommMonoid M] (f : Fin D.numCrossings × ℕ × ℕ → M) :
    ∑ x, f (D.cornerPoint j (x, 0)) = ∑ c, ∑ X ∈ range (D.strandCopies j (c, false)),
      ∑ Y ∈ range (D.strandCopies j (c, true)), f (c, X, Y) := by
  refine ((D.cableNumbering j).sum_comp _).symm.trans ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp (D.crossingOrder c false)
    fun b : Fin (D.strandCopies j (c, true)) => f (c, k, b)]
  refine sum_congr rfl fun b _ => ?_
  erw [cornerPoint_numbering]
  simp

variable (hj : ∀ i, 0 < j i) (s : (D.cable j).Shading)

/-- Whether a point lies in a shaded region. -/
def pointShaded (P : Fin D.numCrossings × ℕ × ℕ) : Bool := s.shaded (cornerSlot hj P)

variable {hj s}

theorem pointShaded_swap (P : Fin D.numCrossings × ℕ × ℕ) :
    pointShaded hj s.swap P = !pointShaded hj s P := rfl

/-- A point of a slot lies in a grid. -/
theorem cornerPoint_le (x : Fin (D.cable j).numCrossings × Fin 4) :
    (D.cornerPoint j x).2.1 ≤ D.strandCopies j ((D.cornerPoint j x).1, false) ∧
      (D.cornerPoint j x).2.2 ≤ D.strandCopies j ((D.cornerPoint j x).1, true) := by
  obtain ⟨y, t⟩ := x
  obtain ⟨⟨c, k, b⟩, rfl⟩ := (D.cableNumbering j).surjective y
  erw [cornerPoint_numbering]
  have := k.isLt
  have := (D.crossingOrder c false b).isLt
  constructor <;> fin_cases t <;> simp

theorem regionLabel_cornerSlot (x : Fin (D.cable j).numCrossings × Fin 4) :
    D.cornerPoint j (cornerSlot hj (D.cornerPoint j x)) = D.cornerPoint j x :=
  cornerPoint_cornerSlot hj _ (cornerPoint_le x).1 (cornerPoint_le x).2

/-- The shading of a slot is that of the region of its corner. -/
theorem shaded_eq_of_regionLabel_eq (hD : D.IsPlanar) (hj : ∀ i, 0 < j i)
    {x y : Fin (D.cable j).numCrossings × Fin 4}
    (h : D.regionLabel j (D.cornerPoint j x) = D.regionLabel j (D.cornerPoint j y)) :
    s.shaded x = s.shaded y := by
  have hle : (D.cable j).faceSetoid ≤ Setoid.ker s.shaded := by
    refine Setoid.eqvGen_le ?_
    rintro z w (rfl | rfl)
    · show s.shaded z = s.shaded ((D.cable j).turn ((D.cable j).edge z))
      rw [s.shaded_turn, s.shaded_edge, Bool.not_not]
    · rfl
  exact hle (faceSetoid_of_regionLabel_eq hD hj h)

theorem shaded_eq_pointShaded (hD : D.IsPlanar) (x : Fin (D.cable j).numCrossings × Fin 4) :
    s.shaded x = pointShaded hj s (D.cornerPoint j x) :=
  shaded_eq_of_regionLabel_eq hD hj (by rw [regionLabel_cornerSlot x])

/-- A point at the end of a visit lies in a grid. -/
theorem framePoint_le (v : Fin D.numCrossings × Bool) {g q : ℕ} (hg : g ≤ D.strandCopies j v)
    (hq : q ≤ D.crossedCopies j v) :
    (D.framePoint j v g q).2.1 ≤ D.strandCopies j ((D.framePoint j v g q).1, false) ∧
      (D.framePoint j v g q).2.2 ≤ D.strandCopies j ((D.framePoint j v g q).1, true) := by
  obtain ⟨c, b⟩ := v
  cases b <;> cases h : D.isPositive c <;> simp [framePoint, h, crossedCopies] at hg hq ⊢ <;> omega

theorem cornerPoint_cornerSlot_framePoint (hj : ∀ i, 0 < j i) (v : Fin D.numCrossings × Bool)
    {g q : ℕ} (hg : g ≤ D.strandCopies j v) (hq : q ≤ D.crossedCopies j v) :
    D.cornerPoint j (cornerSlot hj (D.framePoint j v g q)) = D.framePoint j v g q :=
  cornerPoint_cornerSlot hj _ (framePoint_le v hg hq).1 (framePoint_le v hg hq).2

theorem isGlued_pointShaded (hD : D.IsPlanar) : D.IsGlued j (pointShaded hj s) := by
  intro v g hg
  refine shaded_eq_of_regionLabel_eq hD hj ?_
  rw [cornerPoint_cornerSlot_framePoint hj v hg le_rfl, cornerPoint_cornerSlot_framePoint hj _
    (hg.trans_eq (strandCopies_nextVisit v).symm) (Nat.zero_le _)]
  exact isGlued_regionLabel hj v g hg

/-- The shading alternates in each grid. -/
theorem pointShaded_eq_xor (hD : D.IsPlanar) (c : Fin D.numCrossings) {X Y : ℕ}
    (hX : X ≤ D.strandCopies j (c, false)) (hY : Y ≤ D.strandCopies j (c, true)) :
    pointShaded hj s (c, X, Y) = xor (pointShaded hj s (c, 0, 0)) (decide (Odd (X + Y))) := by
  set χ := fun X Y => pointShaded hj s (c, X, Y) with hχ
  have hsq : ∀ X Y, X < D.strandCopies j (c, false) → Y < D.strandCopies j (c, true) →
      χ (X + 1) Y = !χ X Y ∧ χ X (Y + 1) = !χ X Y ∧ χ (X + 1) (Y + 1) = χ X Y := by
    intro X Y hX hY
    set b := (D.crossingOrder c false).symm ⟨Y, hY⟩ with hb
    set x : Fin (D.cable j).numCrossings := D.cableNumbering j ⟨c, ⟨X, hX⟩, b⟩ with hx
    have hv : ∀ t, s.shaded (x, t) = χ (X + ![0, 1, 1, 0] t) (Y + ![0, 0, 1, 1] t) := fun t => by
      rw [shaded_eq_pointShaded (hj := hj) hD, hx]
      erw [cornerPoint_numbering]
      simp [hb, χ]
    have h := fun t : Fin 4 => s.shaded_turn (x, t)
    simp only [UnorientedDiagram.turn, hv] at h
    have h0 := h 0
    have h1 := h 1
    have h3 := h 3
    simp at h0 h1 h3
    exact ⟨h0, by rw [h3, Bool.not_not], by rw [h1, h0, Bool.not_not]⟩
  have hA : 0 < D.strandCopies j (c, false) := hj _
  have hB : 0 < D.strandCopies j (c, true) := hj _
  have hsucc : ∀ n : ℕ, decide (Odd (n + 1)) = !decide (Odd n) := fun n => by
    rw [← decide_not, decide_eq_decide, Nat.odd_add_one]
  have hcol : ∀ Y ≤ D.strandCopies j (c, true), χ 0 Y = xor (χ 0 0) (decide (Odd Y)) := by
    intro Y
    induction Y with
    | zero => simp
    | succ Y ih =>
      intro hY
      rw [(hsq 0 Y hA (by omega)).2.1, ih (by omega), hsucc]
      cases χ 0 0 <;> simp
  change χ X Y = xor (χ 0 0) _
  induction X with
  | zero => simpa using hcol Y hY
  | succ X ih =>
    have hstep : χ (X + 1) Y = !χ X Y := by
      rcases hY.lt_or_eq with h | h
      · exact (hsq X Y (by omega) h).1
      · obtain ⟨-, h2, h3⟩ := hsq X (Y - 1) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at h2 h3
        rw [h2, h3, Bool.not_not]
    rw [hstep, ih (by omega), show X + 1 + Y = X + Y + 1 by ring, hsucc]
    cases χ 0 0 <;> simp

section Potentials

variable {F : Type*} [Field F]

variable (hj s) in
/-- The value of a potential in the region of a point, zero outside the shaded regions. -/
def pointValue : (Fin (D.cable j).numCrossings × Fin 4 → F) →ₗ[F]
    (Fin D.numCrossings × ℕ × ℕ → F) where
  toFun u P := if pointShaded hj s P then u (cornerSlot hj P) else 0
  map_add' u v := funext fun P => by simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r u := funext fun P => by simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem pointValue_apply (u : Fin (D.cable j).numCrossings × Fin 4 → F)
    (P : Fin D.numCrossings × ℕ × ℕ) :
    pointValue hj s u P = if pointShaded hj s P then u (cornerSlot hj P) else 0 := rfl

theorem pointValue_eq_zero (u : Fin (D.cable j).numCrossings × Fin 4 → F)
    {P : Fin D.numCrossings × ℕ × ℕ} (hP : pointShaded hj s P = false) :
    pointValue hj s u P = 0 := by
  rw [pointValue_apply, hP]; rfl

theorem pointValue_cornerPoint (hD : D.IsPlanar) {u : Fin (D.cable j).numCrossings × Fin 4 → F}
    (hu : u ∈ s.potentials F) (x : Fin (D.cable j).numCrossings × Fin 4) :
    pointValue hj s u (D.cornerPoint j x) = if s.shaded x then u x else 0 := by
  rw [pointValue_apply, ← shaded_eq_pointShaded hD]
  cases hx : s.shaded x
  · rfl
  · exact (UnorientedDiagram.Shading.potentials.eq_of_faceSetoid hu
      (faceSetoid_of_regionLabel_eq hD hj (by rw [regionLabel_cornerSlot x])) hx).symm

theorem pointValue_eq_of_regionLabel_eq (hD : D.IsPlanar)
    {u : Fin (D.cable j).numCrossings × Fin 4 → F} (hu : u ∈ s.potentials F)
    {x y : Fin (D.cable j).numCrossings × Fin 4}
    (h : D.regionLabel j (D.cornerPoint j x) = D.regionLabel j (D.cornerPoint j y)) :
    pointValue hj s u (D.cornerPoint j x) = pointValue hj s u (D.cornerPoint j y) := by
  rw [pointValue_cornerPoint hD hu, pointValue_cornerPoint hD hu,
    shaded_eq_of_regionLabel_eq (s := s) hD hj h]
  cases hy : s.shaded y
  · rfl
  · exact UnorientedDiagram.Shading.potentials.eq_of_faceSetoid hu
      (faceSetoid_of_regionLabel_eq hD hj h) ((shaded_eq_of_regionLabel_eq hD hj h).trans hy)

theorem isGlued_pointValue (hD : D.IsPlanar) {u : Fin (D.cable j).numCrossings × Fin 4 → F}
    (hu : u ∈ s.potentials F) : D.IsGlued j (pointValue hj s u) := by
  intro v g hg
  have hg' := hg.trans_eq (strandCopies_nextVisit v).symm
  have h1 := cornerPoint_cornerSlot_framePoint hj v hg le_rfl
  have h2 := cornerPoint_cornerSlot_framePoint hj (D.nextVisit v) hg' (Nat.zero_le _)
  rw [← h1, ← h2]
  exact pointValue_eq_of_regionLabel_eq hD hu (by rw [h1, h2]; exact isGlued_regionLabel hj v g hg)

/-- A potential is the sum of its values at the two corners beside a slot. -/
theorem eq_pointValue_add (hD : D.IsPlanar) {u : Fin (D.cable j).numCrossings × Fin 4 → F}
    (hu : u ∈ s.potentials F) (x : Fin (D.cable j).numCrossings × Fin 4) :
    u x = pointValue hj s u (D.cornerPoint j x) +
      pointValue hj s u (D.cornerPoint j ((D.cable j).turn x)) := by
  rw [pointValue_cornerPoint hD hu, pointValue_cornerPoint hD hu, s.shaded_turn]
  cases hx : s.shaded x
  · simp [UnorientedDiagram.Shading.potentials.apply_turn hu
      (show s.shaded ((D.cable j).turn x) = true by rw [s.shaded_turn, hx]; rfl)]
  · simp

/-- A glued function of the points that vanishes in the unshaded corners gives a potential. -/
theorem add_turn_mem_potentials (hj : ∀ i, 0 < j i) {G : Fin D.numCrossings × ℕ × ℕ → F}
    (hG : D.IsGlued j G) (h0 : ∀ x, s.shaded x = false → G (D.cornerPoint j x) = 0) :
    (fun x => G (D.cornerPoint j x) + G (D.cornerPoint j ((D.cable j).turn x))) ∈
      s.potentials F := by
  refine UnorientedDiagram.Shading.mem_potentials_of_corners (fun x => ?_) fun c => ?_
  · have h1 := hG.cornerPoint_turn_edge hj x
    have h2 := hG.cornerPoint_turn_edge hj ((D.cable j).edge x)
    rw [UnorientedDiagram.edge_edge] at h2
    rw [h1, ← h2, add_comm]
  · have hs := fun i => s.shaded_eq_xor c i
    cases hc : s.shaded (c, 0) <;> simp only [UnorientedDiagram.turn] <;>
      simp [h0 (c, 0), h0 (c, 1), h0 (c, 2), h0 (c, 3), hs 1, hs 2, hs 3, hc, add_comm]

/-- The values at the points of the potential of such a function. -/
theorem pointValue_add_turn (hD : D.IsPlanar) {G : Fin D.numCrossings × ℕ × ℕ → F}
    (h0 : ∀ x, s.shaded x = false → G (D.cornerPoint j x) = 0) (c : Fin D.numCrossings) {X Y : ℕ}
    (hX : X ≤ D.strandCopies j (c, false)) (hY : Y ≤ D.strandCopies j (c, true)) :
    pointValue hj s (fun x => G (D.cornerPoint j x) + G (D.cornerPoint j ((D.cable j).turn x)))
      (c, X, Y) = G (c, X, Y) := by
  have hP := cornerPoint_cornerSlot hj c hX hY
  rw [pointValue_apply]
  have hs := shaded_eq_pointShaded (hj := hj) (s := s) hD (cornerSlot hj (c, X, Y))
  rw [hP] at hs
  cases hx : pointShaded hj s (c, X, Y)
  · rw [hx] at hs
    rw [← hP, h0 _ hs]; rfl
  · rw [hx] at hs
    simp [hP, h0 _ (show s.shaded ((D.cable j).turn (cornerSlot hj (c, X, Y))) = false by
      rw [s.shaded_turn, hs]; rfl)]

/-- The difference of a potential across a crossing is the alternating sum round it. -/
theorem sub_eq_cellDiff (hD : D.IsPlanar) {u : Fin (D.cable j).numCrossings × Fin 4 → F}
    (hu : u ∈ s.potentials F) (x : Fin (D.cable j).numCrossings) :
    u (x, 0) - u (x, 2) = cellDiff (pointValue hj s u) (D.cornerPoint j (x, 0)) := by
  rw [eq_pointValue_add (hj := hj) hD hu (x, 0), eq_pointValue_add (hj := hj) hD hu (x, 2)]
  obtain ⟨⟨c, k, b⟩, rfl⟩ := (D.cableNumbering j).surjective x
  simp only [cellDiff, UnorientedDiagram.turn, show ((0 : Fin 4) + 1) = 1 from rfl,
    show ((2 : Fin 4) + 1) = 3 from rfl]
  erw [cornerPoint_numbering, cornerPoint_numbering, cornerPoint_numbering, cornerPoint_numbering]
  simp

/-- The potentials of the two shadings have together one dimension for each crossing and two for
each piece of the diagram. -/
theorem finrank_potentials_add_swap (hD : D.IsPlanar) (hj : ∀ i, 0 < j i)
    (s : (D.cable j).Shading) :
    finrank F (s.potentials F) + finrank F (s.swap.potentials F) =
      (D.cable j).numCrossings + 2 * numClassesUnder D.edge D.turn := by
  have h1 := s.finrank_faceDiffs_add (F := F)
  have h2 := s.swap.finrank_faceDiffs_add (F := F)
  have h3 := s.finrank_faceDiffs_add_swap (F := F) (isPlanar_cable hD hj)
  have h4 : ∀ t : (D.cable j).Shading, finrank F (t.potentials F) =
      Nat.card (Quotient ((D.cable j).stateSetoid (t.joiningState ∅))) :=
    fun t => finrank_invariantFunctions
  rw [← numClassesUnder_turn_cable hD hj,
    numClassesUnder_eq_card_quotient (D.cable j).edge_injective (D.cable j).turn_injective, h4, h4,
    ← h1, ← h2]
  omega

end Potentials

end LinkDiagram

end Canon

end
