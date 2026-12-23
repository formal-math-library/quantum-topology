import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CircleRetraction
import Canon.Other.Proofs.Lemmas.Knot.Erasure
import Canon.Other.Proofs.Lemmas.Knot.SmoothingPlanar

/-!
# A bigon put in beside an edge

Next to an edge from `(a, s)` to `(b, t)` the edges at `(a, s + 1)` and `(b, t + 3)` border one
face. They can be pushed over one another there, which puts in a bigon of two new crossings: the
edge at `(a, s + 1)` enters the first at slot `w + 1` and leaves the second at slot `u + 1`, the
edge at `(b, t + 3)` enters the first at `w + 2` and leaves the second at `u`. The edge of the two
slots may be one edge, which then passes through both new crossings twice.

## Main results

* `Canon.UnorientedDiagram.IsPlanar.insertBigon`: the code stays planar.
* `Canon.UnorientedDiagram.insertBigon_isErasure`: erasing the bigon gives the code back.
-/

noncomputable section

namespace Canon.UnorientedDiagram

variable (D : UnorientedDiagram)

/-- An old slot in the code with two crossings more. -/
def bigonSlot (y : Fin D.numCrossings × Fin 4) : Fin (D.numCrossings + 2) × Fin 4 :=
  (y.1.castAdd 2, y.2)

/-- The first new crossing. -/
def nearCorner : Fin (D.numCrossings + 2) := Fin.natAdd D.numCrossings 0

/-- The second new crossing. -/
def farCorner : Fin (D.numCrossings + 2) := Fin.natAdd D.numCrossings 1

theorem nearCorner_ne_farCorner : D.nearCorner ≠ D.farCorner := by
  simp [nearCorner, farCorner]

theorem bigonSlot_fst_ne_nearCorner (y : Fin D.numCrossings × Fin 4) :
    (D.bigonSlot y).1 ≠ D.nearCorner := fun h => by
  have := congrArg Fin.val h
  simp [bigonSlot, nearCorner] at this
  omega

theorem bigonSlot_fst_ne_farCorner (y : Fin D.numCrossings × Fin 4) :
    (D.bigonSlot y).1 ≠ D.farCorner := fun h => by
  have := congrArg Fin.val h
  simp [bigonSlot, farCorner] at this
  omega

theorem bigonSlot_injective : Function.Injective D.bigonSlot := fun _ _ h =>
  Prod.ext (Fin.castAdd_injective _ _ (congrArg Prod.fst h)) (congrArg Prod.snd h :)

variable {D} in
/-- A slot of the enlarged code is an old one or at one of the new crossings. -/
theorem bigon_cases (x : Fin (D.numCrossings + 2) × Fin 4) :
    (∃ y, x = D.bigonSlot y) ∨ (∃ v, x = (D.nearCorner, v)) ∨ ∃ v, x = (D.farCorner, v) := by
  obtain ⟨c, v⟩ := x
  induction c using Fin.addCases with
  | left c => exact Or.inl ⟨(c, v), rfl⟩
  | right k =>
    fin_cases k
    · exact Or.inr (Or.inl ⟨v, rfl⟩)
    · exact Or.inr (Or.inr ⟨v, rfl⟩)

variable (P₁ P₂ : Fin D.numCrossings × Fin 4) (w u : Fin 4)

/-- The edges after the bigon is put in. -/
def bigonEdge (x : Fin (D.numCrossings + 2) × Fin 4) : Fin (D.numCrossings + 2) × Fin 4 :=
  Fin.addCases
    (fun c => if (c, x.2) = P₁ then (D.nearCorner, w + 1)
      else if (c, x.2) = P₂ then (D.nearCorner, w + 2)
      else if (c, x.2) = D.edge P₁ then (D.farCorner, u + 1)
      else if (c, x.2) = D.edge P₂ then (D.farCorner, u)
      else D.bigonSlot (D.edge (c, x.2)))
    (fun k => if k = 0 then
        ![(D.farCorner, u + 2), D.bigonSlot P₁, D.bigonSlot P₂, (D.farCorner, u + 3)] (x.2 - w)
      else
        ![if D.edge P₂ = P₁ then (D.farCorner, u + 1) else D.bigonSlot (D.edge P₂),
          if D.edge P₁ = P₂ then (D.farCorner, u) else D.bigonSlot (D.edge P₁),
          (D.nearCorner, w), (D.nearCorner, w + 3)] (x.2 - u))
    x.1

theorem bigonEdge_old (y : Fin D.numCrossings × Fin 4) :
    D.bigonEdge P₁ P₂ w u (D.bigonSlot y) = if y = P₁ then (D.nearCorner, w + 1)
      else if y = P₂ then (D.nearCorner, w + 2)
      else if y = D.edge P₁ then (D.farCorner, u + 1)
      else if y = D.edge P₂ then (D.farCorner, u)
      else D.bigonSlot (D.edge y) := by
  simp [bigonEdge, bigonSlot]

theorem bigonEdge_near (v : Fin 4) :
    D.bigonEdge P₁ P₂ w u (D.nearCorner, v) =
      ![(D.farCorner, u + 2), D.bigonSlot P₁, D.bigonSlot P₂, (D.farCorner, u + 3)] (v - w) := by
  simp [bigonEdge, nearCorner]

theorem bigonEdge_far (v : Fin 4) :
    D.bigonEdge P₁ P₂ w u (D.farCorner, v) =
      ![if D.edge P₂ = P₁ then (D.farCorner, u + 1) else D.bigonSlot (D.edge P₂),
        if D.edge P₁ = P₂ then (D.farCorner, u) else D.bigonSlot (D.edge P₁),
        (D.nearCorner, w), (D.nearCorner, w + 3)] (v - u) := by
  simp [bigonEdge, farCorner]

private theorem four_cases : ∀ w v : Fin 4, w = v ∨ w + 1 = v ∨ w + 2 = v ∨ w + 3 = v := by decide

theorem bigonEdge_near₀ : D.bigonEdge P₁ P₂ w u (D.nearCorner, w) = (D.farCorner, u + 2) := by
  rw [bigonEdge_near, sub_self]; rfl

theorem bigonEdge_near₁ : D.bigonEdge P₁ P₂ w u (D.nearCorner, w + 1) = D.bigonSlot P₁ := by
  rw [bigonEdge_near, add_sub_cancel_left]; rfl

theorem bigonEdge_near₂ : D.bigonEdge P₁ P₂ w u (D.nearCorner, w + 2) = D.bigonSlot P₂ := by
  rw [bigonEdge_near, add_sub_cancel_left]; rfl

theorem bigonEdge_near₃ :
    D.bigonEdge P₁ P₂ w u (D.nearCorner, w + 3) = (D.farCorner, u + 3) := by
  rw [bigonEdge_near, add_sub_cancel_left]; rfl

theorem bigonEdge_far₀ : D.bigonEdge P₁ P₂ w u (D.farCorner, u) =
    if D.edge P₂ = P₁ then (D.farCorner, u + 1) else D.bigonSlot (D.edge P₂) := by
  rw [bigonEdge_far, sub_self]; rfl

theorem bigonEdge_far₁ : D.bigonEdge P₁ P₂ w u (D.farCorner, u + 1) =
    if D.edge P₁ = P₂ then (D.farCorner, u) else D.bigonSlot (D.edge P₁) := by
  rw [bigonEdge_far, add_sub_cancel_left]; rfl

theorem bigonEdge_far₂ : D.bigonEdge P₁ P₂ w u (D.farCorner, u + 2) = (D.nearCorner, w) := by
  rw [bigonEdge_far, add_sub_cancel_left]; rfl

theorem bigonEdge_far₃ :
    D.bigonEdge P₁ P₂ w u (D.farCorner, u + 3) = (D.nearCorner, w + 3) := by
  rw [bigonEdge_far, add_sub_cancel_left]; rfl

variable {D P₁ P₂}

theorem edge_swap_iff : D.edge P₂ = P₁ ↔ D.edge P₁ = P₂ :=
  ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [← h, D.edge_edge]⟩

theorem bigonEdge_bigonEdge (hP : P₁ ≠ P₂) (x : Fin (D.numCrossings + 2) × Fin 4) :
    D.bigonEdge P₁ P₂ w u (D.bigonEdge P₁ P₂ w u x) = x := by
  have hQ : D.edge P₂ ≠ D.edge P₁ := fun h => hP (D.edge.injective h).symm
  rcases bigon_cases x with ⟨y, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [bigonEdge_old]
    split_ifs with h₁ h₂ h₃ h₄
    · rw [bigonEdge_near₁, h₁]
    · rw [bigonEdge_near₂, h₂]
    · rw [bigonEdge_far₁, if_neg (fun h => h₂ (h₃.trans h)), h₃]
    · rw [bigonEdge_far₀, if_neg (fun h => h₁ (h₄.trans h)), h₄]
    · rw [bigonEdge_old, if_neg, if_neg, if_neg, if_neg, D.edge_edge]
      · exact fun h => h₂ (D.edge.injective h)
      · exact fun h => h₁ (D.edge.injective h)
      · exact fun h => h₄ (by rw [← h, D.edge_edge])
      · exact fun h => h₃ (by rw [← h, D.edge_edge])
  · rcases four_cases w v with rfl | rfl | rfl | rfl
    · rw [bigonEdge_near₀, bigonEdge_far₂]
    · rw [bigonEdge_near₁, bigonEdge_old, if_pos rfl]
    · rw [bigonEdge_near₂, bigonEdge_old, if_neg hP.symm, if_pos rfl]
    · rw [bigonEdge_near₃, bigonEdge_far₃]
  · rcases four_cases u v with rfl | rfl | rfl | rfl
    · rw [bigonEdge_far₀]
      split_ifs with h
      · rw [bigonEdge_far₁, if_pos (edge_swap_iff.1 h)]
      · rw [bigonEdge_old, if_neg h, if_neg (D.edge_ne P₂), if_neg hQ, if_pos rfl]
    · rw [bigonEdge_far₁]
      split_ifs with h
      · rw [bigonEdge_far₀, if_pos (edge_swap_iff.2 h)]
      · rw [bigonEdge_old, if_neg (D.edge_ne P₁), if_neg h, if_pos rfl]
    · rw [bigonEdge_far₂, bigonEdge_near₀]
    · rw [bigonEdge_far₃, bigonEdge_near₃]

theorem bigonEdge_ne (x : Fin (D.numCrossings + 2) × Fin 4) :
    D.bigonEdge P₁ P₂ w u x ≠ x := by
  have hnf := D.nearCorner_ne_farCorner
  rcases bigon_cases x with ⟨y, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [bigonEdge_old]
    have hn := D.bigonSlot_fst_ne_nearCorner y
    have hf := D.bigonSlot_fst_ne_farCorner y
    split_ifs <;> intro h
    exacts [hn (congrArg Prod.fst h).symm, hn (congrArg Prod.fst h).symm,
      hf (congrArg Prod.fst h).symm, hf (congrArg Prod.fst h).symm,
      D.edge_ne y (D.bigonSlot_injective h)]
  · intro h
    rcases four_cases w v with rfl | rfl | rfl | rfl <;>
      simp only [bigonEdge_near₀, bigonEdge_near₁, bigonEdge_near₂, bigonEdge_near₃] at h
    exacts [hnf (congrArg Prod.fst h).symm, D.bigonSlot_fst_ne_nearCorner _ (congrArg Prod.fst h),
      D.bigonSlot_fst_ne_nearCorner _ (congrArg Prod.fst h), hnf (congrArg Prod.fst h).symm]
  · intro h
    have hu : ∀ v : Fin 4, v + 1 ≠ v := by decide
    rcases four_cases u v with rfl | rfl | rfl | rfl <;>
      simp only [bigonEdge_far₀, bigonEdge_far₁, bigonEdge_far₂, bigonEdge_far₃] at h
    · split_ifs at h
      exacts [hu _ (congrArg Prod.snd h), D.bigonSlot_fst_ne_farCorner _ (congrArg Prod.fst h)]
    · split_ifs at h
      exacts [hu _ (congrArg Prod.snd h).symm,
        D.bigonSlot_fst_ne_farCorner _ (congrArg Prod.fst h)]
    exacts [hnf (congrArg Prod.fst h), hnf (congrArg Prod.fst h)]

variable (D P₁ P₂)

/-- The code with a bigon put in on the edges at `P₁` and `P₂`. -/
def insertBigon (hP : P₁ ≠ P₂) : UnorientedDiagram where
  numCrossings := D.numCrossings + 2
  numFreeCircles := D.numFreeCircles
  edge := Function.Involutive.toPerm _ (bigonEdge_bigonEdge w u hP)
  edge_edge := bigonEdge_bigonEdge w u hP
  edge_ne := bigonEdge_ne w u

/-- The two new crossings are the corners of a bigon. -/
theorem insertBigon_isBigon (hP : P₁ ≠ P₂) (hwu : (w : ℕ) % 2 = (u : ℕ) % 2) :
    (D.insertBigon P₁ P₂ w u hP).IsBigon D.nearCorner D.farCorner w (u + 2) := by
  refine ⟨D.nearCorner_ne_farCorner, D.bigonEdge_near₀ P₁ P₂ w u,
    (D.bigonEdge_near₃ P₁ P₂ w u).trans (congrArg (Prod.mk D.farCorner) (by grind)), ?_⟩
  revert hwu
  revert w u
  decide

/-- The slots of the enlarged code pulled back to the ends of the two cut edges. -/
def bigonBack (x : Fin (D.numCrossings + 2) × Fin 4) : Fin D.numCrossings × Fin 4 :=
  Fin.addCases (fun c => (c, x.2))
    (fun k => if k = 0 then ![P₂, P₁, P₂, P₁] (x.2 - w) else ![P₂, P₁, P₂, P₁] (x.2 - u)) x.1

theorem bigonBack_old (y : Fin D.numCrossings × Fin 4) :
    D.bigonBack P₁ P₂ w u (D.bigonSlot y) = y := by
  simp [bigonBack, bigonSlot]

theorem bigonBack_near (v : Fin 4) :
    D.bigonBack P₁ P₂ w u (D.nearCorner, v) = ![P₂, P₁, P₂, P₁] (v - w) := by
  simp [bigonBack, nearCorner]

theorem bigonBack_far (v : Fin 4) :
    D.bigonBack P₁ P₂ w u (D.farCorner, v) = ![P₂, P₁, P₂, P₁] (v - u) := by
  simp [bigonBack, farCorner]

/-- The enlarged code is joined through the new crossings as the old one is by its edges. -/
theorem bigon_rel (hP : P₁ ≠ P₂) :
    let X := D.insertBigon P₁ P₂ w u hP
    let S : Finset (Fin (D.numCrossings + 2)) := {D.nearCorner, D.farCorner}
    (∀ y, X.throughSetoid S (D.bigonSlot y) (D.bigonSlot (D.edge y))) ∧
      ∀ x, X.throughSetoid S (D.bigonSlot (D.bigonBack P₁ P₂ w u x)) x := by
  intro X S
  let R : Setoid (Fin (D.numCrossings + 2) × Fin 4) := X.throughSetoid S
  have e : ∀ x : Fin (D.numCrossings + 2) × Fin 4, R x (D.bigonEdge P₁ P₂ w u x) :=
    fun x => .rel _ _ (Or.inl rfl)
  have g : ∀ c ∈ S, ∀ v : Fin 4, R (c, v) (c, v + 2) := fun c hc v =>
    .rel _ _ (Or.inr (if_pos (α := Fin (D.numCrossings + 2) × Fin 4) hc))
  have hd : D.nearCorner ∈ S := Finset.mem_insert_self _ _
  have hg : D.farCorner ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h2 : ∀ v : Fin 4, v + 2 + 2 = v ∧ v + 1 + 2 = v + 3 ∧ v + 3 + 2 = v + 1 := by decide
  have d1 : R (D.bigonSlot P₁) (D.nearCorner, w + 1) := by
    have := e (D.nearCorner, w + 1)
    rw [bigonEdge_near₁] at this
    exact R.symm' this
  have d2 : R (D.bigonSlot P₂) (D.nearCorner, w + 2) := by
    have := e (D.nearCorner, w + 2)
    rw [bigonEdge_near₂] at this
    exact R.symm' this
  have d3 : R (D.bigonSlot P₁) (D.nearCorner, w + 3) := by
    have := g _ hd (w + 1)
    rw [(h2 w).2.1] at this
    exact R.trans' d1 this
  have d0 : R (D.bigonSlot P₂) (D.nearCorner, w) := R.trans' d2 (R.symm' (g _ hd w))
  have g2 : R (D.bigonSlot P₂) (D.farCorner, u + 2) := by
    have := e (D.nearCorner, w)
    rw [bigonEdge_near₀] at this
    exact R.trans' d0 this
  have g3 : R (D.bigonSlot P₁) (D.farCorner, u + 3) := by
    have := e (D.nearCorner, w + 3)
    rw [bigonEdge_near₃] at this
    exact R.trans' d3 this
  have g0 : R (D.bigonSlot P₂) (D.farCorner, u) := R.trans' g2 (R.symm' (g _ hg u))
  have g1 : R (D.bigonSlot P₁) (D.farCorner, u + 1) := by
    have := g _ hg (u + 3)
    rw [(h2 u).2.2] at this
    exact R.trans' g3 this
  have q1 : R (D.bigonSlot P₁) (D.bigonSlot (D.edge P₁)) := by
    have := e (D.farCorner, u + 1)
    rw [bigonEdge_far₁] at this
    split_ifs at this with h
    · rw [h]; exact R.trans' g1 (R.trans' this (R.symm' g0))
    · exact R.trans' g1 this
  have q2 : R (D.bigonSlot P₂) (D.bigonSlot (D.edge P₂)) := by
    have := e (D.farCorner, u)
    rw [bigonEdge_far₀] at this
    split_ifs at this with h
    · rw [h]; exact R.trans' g0 (R.trans' this (R.symm' g1))
    · exact R.trans' g0 this
  refine ⟨fun y => ?_, fun x => ?_⟩
  · have := e (D.bigonSlot y)
    rw [bigonEdge_old] at this
    split_ifs at this with h₁ h₂ h₃ h₄
    · rw [h₁]; exact q1
    · rw [h₂]; exact q2
    · rw [h₃, D.edge_edge]; exact R.symm' q1
    · rw [h₄, D.edge_edge]; exact R.symm' q2
    · exact this
  · rcases bigon_cases x with ⟨y, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [bigonBack_old]
      exact R.refl' _
    · rw [bigonBack_near]
      rcases four_cases w v with rfl | rfl | rfl | rfl <;>
        first
          | (rw [sub_self]; exact d0)
          | (rw [add_sub_cancel_left]; assumption)
    · rw [bigonBack_far]
      rcases four_cases u v with rfl | rfl | rfl | rfl <;>
        first
          | (rw [sub_self]; exact g0)
          | (rw [add_sub_cancel_left]; assumption)

/-- Erasing the new bigon gives the code back. -/
theorem insertBigon_isErasure (hP : P₁ ≠ P₂) :
    (D.insertBigon P₁ P₂ w u hP).IsErasure {D.nearCorner, D.farCorner} D (Fin.castAdd 2) := by
  set X := D.insertBigon P₁ P₂ w u hP
  obtain ⟨hedge, hback⟩ := D.bigon_rel P₁ P₂ w u hP
  set S : Finset (Fin (D.numCrossings + 2)) := {D.nearCorner, D.farCorner}
  refine ⟨Fin.castAdd_injective _ _, fun (c : Fin (D.numCrossings + 2)) => ?_,
    fun y => (mem_closureUnder_passThrough_iff (D := X) _ _).2 (hedge y), ?_⟩
  · induction c using Fin.addCases with
    | left c =>
      refine iff_of_true ⟨c, rfl⟩ (show c.castAdd 2 ∉ S from fun h => ?_)
      rcases Finset.mem_insert.1 h with h | h
      · exact D.bigonSlot_fst_ne_nearCorner (c, 0) h
      · exact D.bigonSlot_fst_ne_farCorner (c, 0) (Finset.mem_singleton.1 h)
    | right k =>
      refine iff_of_false (fun ⟨c, hc⟩ => ?_) (fun h => h ?_)
      · have := congrArg Fin.val hc
        simp at this
        omega
      · show Fin.natAdd D.numCrossings k ∈ S
        fin_cases k
        exacts [Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)]
  have h24 : ∀ v w : Fin 4, (![P₂, P₁, P₂, P₁] : Fin 4 → _) (v + 2 - w) =
      ![P₂, P₁, P₂, P₁] (v - w) := fun v w => by
    rw [add_sub_right_comm]
    generalize v - w = r
    fin_cases r <;> rfl
  show D.numComponents = X.numComponents
  unfold numComponents
  rw [show X.numFreeCircles = D.numFreeCircles from rfl]
  congr 1
  have hold : ∀ y, generatedSetoid X.edge X.opposite (D.bigonSlot y)
      (D.bigonSlot (D.edge y)) ∧ ∀ x, generatedSetoid X.edge X.opposite
      (D.bigonSlot (D.bigonBack P₁ P₂ w u x)) x := by
    have hle : X.throughSetoid S ≤ generatedSetoid X.edge X.opposite := by
      refine Setoid.eqvGen_le ?_
      rintro a b (rfl | rfl)
      · exact .rel _ _ (Or.inl rfl)
      · unfold passThrough
        split_ifs
        exacts [.rel _ _ (Or.inr rfl), .refl _]
    exact fun y => ⟨hle (hedge y), fun x => hle (hback x)⟩
  refine (numClassesUnder_eq_of_retraction X.edge.injective X.opposite_involutive.injective
    D.edge.injective D.opposite_involutive.injective D.bigonSlot (D.bigonBack P₁ P₂ w u)
    ?_ (fun x => ?_) (fun y => (hold y).1) (fun y => ?_) (fun y => ?_)
    (fun x => ?_)).symm
  · intro (x : Fin (D.numCrossings + 2) × Fin 4)
    show generatedSetoid D.edge D.opposite _ (D.bigonBack P₁ P₂ w u (D.bigonEdge P₁ P₂ w u x))
    rcases bigon_cases x with ⟨y, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [bigonEdge_old, bigonBack_old]
      split_ifs with h₁ h₂ h₃ h₄ <;>
        simp only [bigonBack_near, bigonBack_far, bigonBack_old, add_sub_cancel_left, sub_self]
      · rw [h₁]; exact Setoid.refl' _ _
      · rw [h₂]; exact Setoid.refl' _ _
      · rw [h₃]; exact .symm _ _ (.rel _ _ (Or.inl rfl))
      · rw [h₄]; exact .symm _ _ (.rel _ _ (Or.inl rfl))
      · exact .rel _ _ (Or.inl rfl)
    · rcases four_cases w v with rfl | rfl | rfl | rfl <;>
        simp only [bigonEdge_near₀, bigonEdge_near₁, bigonEdge_near₂, bigonEdge_near₃,
          bigonBack_near, bigonBack_far, bigonBack_old, add_sub_cancel_left, sub_self] <;>
        exact Setoid.refl' _ _
    · rcases four_cases u v with rfl | rfl | rfl | rfl <;>
        simp only [bigonEdge_far₀, bigonEdge_far₁, bigonEdge_far₂, bigonEdge_far₃,
          bigonBack_far, bigonBack_near, add_sub_cancel_left, sub_self]
      · split_ifs with h
        · rw [bigonBack_far, add_sub_cancel_left]
          exact .rel _ _ (Or.inl h)
        · rw [bigonBack_old]; exact .rel _ _ (Or.inl rfl)
      · split_ifs with h
        · rw [bigonBack_far, sub_self]
          exact .rel _ _ (Or.inl h)
        · rw [bigonBack_old]; exact .rel _ _ (Or.inl rfl)
      all_goals exact Setoid.refl' _ _
  · rcases bigon_cases (x : Fin (D.numCrossings + 2) × Fin 4) with ⟨y, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
    · show generatedSetoid D.edge D.opposite _
        (D.bigonBack P₁ P₂ w u (D.bigonSlot (D.opposite y)))
      rw [bigonBack_old, bigonBack_old]
      exact .rel _ _ (Or.inr rfl)
    · show generatedSetoid D.edge D.opposite _
        (D.bigonBack P₁ P₂ w u (D.nearCorner, v + 2))
      rw [bigonBack_near, bigonBack_near, h24]
    · show generatedSetoid D.edge D.opposite _
        (D.bigonBack P₁ P₂ w u (D.farCorner, v + 2))
      rw [bigonBack_far, bigonBack_far, h24]
  · exact .rel _ _ (Or.inr rfl)
  · rw [bigonBack_old]
  · exact (hold P₁).2 x

variable {D}

/-- Two new crossings beside an edge keep a code planar. -/
theorem IsPlanar.insertBigon (hD : D.IsPlanar) {a b : Fin D.numCrossings} {s t : Fin 4}
    (hab : a ≠ b) (hside : D.edge (a, s) = (b, t)) (hP : (a, s + 1) ≠ (b, t + 3)) :
    (D.insertBigon (a, s + 1) (b, t + 3) w u hP).IsPlanar := by
  classical
  set P₁ : Fin D.numCrossings × Fin 4 := (a, s + 1) with hP₁
  set P₂ : Fin D.numCrossings × Fin 4 := (b, t + 3) with hP₂
  set X := D.insertBigon P₁ P₂ w u hP
  refine isPlanar_of_exists_potential fun (z : Fin (D.numCrossings + 2) × Fin 4 → ℝ)
    (hz : ∀ x, z (D.bigonEdge P₁ P₂ w u x) = -z x)
    (hz' : ∀ c : Fin (D.numCrossings + 2), ∑ v, z (c, v) = 0) => ?_
  have hsum : ∀ (c : Fin (D.numCrossings + 2)) (r : Fin 4),
      z (c, r) + z (c, r + 1) + z (c, r + 2) + z (c, r + 3) = 0 := by
    intro c r
    have := hz' c
    rw [Fin.sum_univ_four] at this
    fin_cases r <;> simp at * <;> linarith
  have hd0 := hz (D.nearCorner, w)
  have hd1 := hz (D.nearCorner, w + 1)
  have hd2 := hz (D.nearCorner, w + 2)
  have hd3 := hz (D.nearCorner, w + 3)
  rw [bigonEdge_near₀] at hd0
  rw [bigonEdge_near₁] at hd1
  rw [bigonEdge_near₂] at hd2
  rw [bigonEdge_near₃] at hd3
  have hg0 := hz (D.farCorner, u)
  have hg1 := hz (D.farCorner, u + 1)
  rw [bigonEdge_far₀] at hg0
  rw [bigonEdge_far₁] at hg1
  have sd := hsum D.nearCorner w
  have sg := hsum D.farCorner u
  -- the flow that passes from one cut edge to the other is sent back along the edge at `(a, s)`
  set δ := z (D.bigonSlot P₁) - z (D.farCorner, u + 1) with hδ
  let z₀ : Fin D.numCrossings × Fin 4 → ℝ := fun y =>
    if y = P₁ then z (D.farCorner, u + 1) else if y = P₂ then z (D.farCorner, u)
    else if y = (a, s) then z (D.bigonSlot y) + δ
    else if y = (b, t) then z (D.bigonSlot y) - δ else z (D.bigonSlot y)
  have hs1 : ∀ v : Fin 4, v + 1 ≠ v ∧ v + 3 ≠ v ∧ v + 2 ≠ v + 1 ∧ v + 2 ≠ v := by decide
  have hba : b ≠ a := hab.symm
  have side' : D.edge (b, t) = (a, s) := by rw [← hside, D.edge_edge]
  have as₁ : ((a, s) : Fin D.numCrossings × Fin 4) ≠ P₁ := fun h =>
    (hs1 s).1 (congrArg Prod.snd h).symm
  have as₂ : ((a, s) : Fin D.numCrossings × Fin 4) ≠ P₂ := fun h => hab (congrArg Prod.fst h)
  have bt₁ : ((b, t) : Fin D.numCrossings × Fin 4) ≠ P₁ := fun h => hba (congrArg Prod.fst h)
  have bt₂ : ((b, t) : Fin D.numCrossings × Fin 4) ≠ P₂ := fun h =>
    (hs1 t).2.1 (congrArg Prod.snd h).symm
  have asbt : ((a, s) : Fin D.numCrossings × Fin 4) ≠ (b, t) := fun h =>
    hab (congrArg Prod.fst h)
  have za : z₀ (a, s) = z (D.bigonSlot (a, s)) + δ := by simp [z₀, as₁, as₂]
  have zb : z₀ (b, t) = z (D.bigonSlot (b, t)) - δ := by simp [z₀, bt₁, bt₂, asbt.symm]
  have zP₁ : z₀ P₁ = z (D.farCorner, u + 1) := if_pos rfl
  have zP₂ : z₀ P₂ = z (D.farCorner, u) := (if_neg hP.symm).trans (if_pos rfl)
  have zo : ∀ y, y ≠ P₁ → y ≠ P₂ → y ≠ (a, s) → y ≠ (b, t) → z₀ y = z (D.bigonSlot y) :=
    fun y h₁ h₂ h₃ h₄ => by simp [z₀, h₁, h₂, h₃, h₄]
  -- where the edges at the ends of the cut edges and of the side lead
  have eQ₁ : ∀ y, y = D.edge P₁ → y ≠ (a, s) ∧ y ≠ (b, t) := fun y h =>
    ⟨fun h' => bt₁ (by rw [← hside, ← h', h, D.edge_edge]),
      fun h' => as₁ (by rw [← side', ← h', h, D.edge_edge])⟩
  have eQ₂ : ∀ y, y = D.edge P₂ → y ≠ (a, s) ∧ y ≠ (b, t) := fun y h =>
    ⟨fun h' => bt₂ (by rw [← hside, ← h', h, D.edge_edge]),
      fun h' => as₂ (by rw [← side', ← h', h, D.edge_edge])⟩
  have hflow : z (D.farCorner, u) + z (D.farCorner, u + 1) =
      z (D.bigonSlot P₁) + z (D.bigonSlot P₂) := by linarith
  have hz₀ : ∀ y, z₀ (D.edge y) = -z₀ y := by
    have key₁ : z₀ (D.edge P₁) = -z (D.farCorner, u + 1) := by
      by_cases h : D.edge P₁ = P₂
      · rw [h, zP₂]; rw [if_pos h] at hg1; linarith
      · obtain ⟨n₁, n₂⟩ := eQ₁ _ rfl
        rw [zo _ (D.edge_ne P₁) h n₁ n₂]
        rw [if_neg h] at hg1
        exact hg1
    have key₂ : z₀ (D.edge P₂) = -z (D.farCorner, u) := by
      by_cases h : D.edge P₂ = P₁
      · rw [h, zP₁]; rw [if_pos h] at hg0; linarith
      · obtain ⟨n₁, n₂⟩ := eQ₂ _ rfl
        rw [zo _ h (D.edge_ne P₂) n₁ n₂]
        rw [if_neg h] at hg0
        exact hg0
    have keyAB : z₀ (b, t) = -z₀ (a, s) := by
      have := hz (D.bigonSlot (a, s))
      rw [bigonEdge_old, if_neg as₁, if_neg as₂, if_neg (fun h => (eQ₁ _ h).1 rfl),
        if_neg (fun h => (eQ₂ _ h).1 rfl), hside] at this
      rw [za, zb]; linarith
    intro y
    by_cases h₁ : y = P₁
    · rw [h₁, zP₁]; exact key₁
    by_cases h₂ : y = P₂
    · rw [h₂, zP₂]; exact key₂
    by_cases h₃ : y = D.edge P₁
    · rw [h₃, D.edge_edge, key₁, zP₁, neg_neg]
    by_cases h₄ : y = D.edge P₂
    · rw [h₄, D.edge_edge, key₂, zP₂, neg_neg]
    by_cases h₅ : y = (a, s)
    · rw [h₅, hside]; exact keyAB
    by_cases h₆ : y = (b, t)
    · rw [h₆, side']; linarith
    have := hz (D.bigonSlot y)
    rw [bigonEdge_old, if_neg h₁, if_neg h₂, if_neg h₃, if_neg h₄] at this
    rw [zo _ (fun h => h₃ (by rw [← h, D.edge_edge])) (fun h => h₄ (by rw [← h, D.edge_edge]))
      (fun h => h₆ (by rw [← hside, ← h, D.edge_edge]))
      (fun h => h₅ (by rw [← side', ← h, D.edge_edge])), zo y h₁ h₂ h₅ h₆]
    exact this
  have hz₀' : ∀ c, ∑ v, z₀ (c, v) = 0 := by
    intro c
    have hadd : ∀ y, z₀ y = z (D.bigonSlot y) + ((if y = (a, s) then δ else 0) -
        (if y = P₁ then δ else 0)) + ((if y = P₂ then δ else 0) -
        if y = (b, t) then δ else 0) := by
      intro y
      by_cases h₁ : y = P₁
      · subst h₁; rw [zP₁, hδ]; simp [hP, as₁.symm, bt₁.symm]
      by_cases h₂ : y = P₂
      · subst h₂; rw [zP₂]; simp [hP.symm, as₂.symm, bt₂.symm]; linarith
      by_cases h₅ : y = (a, s)
      · subst h₅; rw [za]; simp [as₁, as₂, asbt]
      by_cases h₆ : y = (b, t)
      · subst h₆; rw [zb]; simp [bt₁, bt₂, asbt.symm]; ring
      rw [zo y h₁ h₂ h₅ h₆]; simp [h₁, h₂, h₅, h₆]
    have one : ∀ (d : Fin D.numCrossings) (k : Fin 4),
        ∑ v, (if ((c, v) : Fin D.numCrossings × Fin 4) = (d, k) then δ else 0) =
          if c = d then δ else 0 := fun d k => by
      by_cases hc : c = d <;> simp [hc]
    simp only [hadd, Finset.sum_add_distrib, Finset.sum_sub_distrib, hP₁, hP₂, one]
    have := hz' (c.castAdd 2)
    simp only [bigonSlot]
    linarith
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hD.exists_potential hz₀ hz₀'
  have turn_a : D.turn (a, s) = P₁ := rfl
  have turn_P₂ : D.turn P₂ = (b, t) :=
    Prod.ext rfl ((by decide : ∀ v : Fin 4, v + 3 + 1 = v) t)
  have F_side : ψ (b, t) = ψ P₁ + 0 := by
    have := hψ₁ (b, t)
    rw [side', turn_a] at this
    linarith
  have F₂ : ψ (D.edge P₂) = ψ P₁ := by
    have := hψ₁ (D.edge P₂)
    rw [D.edge_edge, turn_P₂] at this
    linarith
  have R₁ : ψ (D.edge P₁) = ψ P₁ + z (D.farCorner, u + 1) := by
    have := hψ₂ P₁; rw [zP₁] at this; linarith
  have R₂ : ψ P₂ = ψ P₁ - z (D.farCorner, u) := by
    have := hψ₂ P₂; rw [F₂, zP₂] at this; linarith
  -- the inner half of the cut face is raised by the flow
  let φ : Fin (D.numCrossings + 2) × Fin 4 → ℝ := fun x =>
    Fin.addCases (fun c => ψ (c, x.2) - if (c, x.2) = P₁ ∨ (c, x.2) = (b, t) then δ else 0)
      (fun k => if k = 0 then
          ![ψ (D.edge P₁) - z (D.nearCorner, w), ψ (D.edge P₁), ψ P₁ - δ, ψ P₂] (x.2 - w)
        else ![ψ P₂, ψ P₁, ψ (D.edge P₁), ψ (D.edge P₁) - z (D.nearCorner, w)] (x.2 - u)) x.1
  have φo : ∀ y, φ (D.bigonSlot y) = ψ y - if y = P₁ ∨ y = (b, t) then δ else 0 := fun y => by
    simp [φ, bigonSlot, Prod.ext_iff]
  have φn : ∀ v, φ (D.nearCorner, v) =
      ![ψ (D.edge P₁) - z (D.nearCorner, w), ψ (D.edge P₁), ψ P₁ - δ, ψ P₂] (v - w) := fun v => by
    simp [φ, nearCorner]
  have φf : ∀ v, φ (D.farCorner, v) =
      ![ψ P₂, ψ P₁, ψ (D.edge P₁), ψ (D.edge P₁) - z (D.nearCorner, w)] (v - u) := fun v => by
    simp [φ, farCorner]
  have ne_in : ∀ y, y ≠ P₁ → y ≠ (b, t) → φ (D.bigonSlot y) = ψ y := fun y h₁ h₂ => by
    simp [φo, h₁, h₂]
  have f4 : ∀ v : Fin 4, v + 1 + 1 = v + 2 ∧ v + 2 + 1 = v + 3 ∧ v + 3 + 1 = v := by decide
  have φP₁ : φ (D.bigonSlot P₁) = ψ P₁ - δ := by simp [φo]
  have φbt : φ (D.bigonSlot (b, t)) = ψ P₁ - δ := by simp [φo]; linarith
  have φP₂ : φ (D.bigonSlot P₂) = ψ P₂ := ne_in _ hP.symm (fun h => bt₂ h.symm)
  refine ⟨φ, fun (x : Fin (D.numCrossings + 2) × Fin 4) => ?_,
    fun (x : Fin (D.numCrossings + 2) × Fin 4) => ?_⟩
  · show φ (X.turn (D.bigonEdge P₁ P₂ w u x)) = φ x
    have tn : ∀ c v, X.turn ((c, v) : Fin (D.numCrossings + 2) × Fin 4) = (c, v + 1) :=
      fun _ _ => rfl
    have to' : ∀ y, X.turn (D.bigonSlot y) = D.bigonSlot (D.turn y) := fun _ => rfl
    rcases bigon_cases x with ⟨y, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [bigonEdge_old]
      split_ifs with h₁ h₂ h₃ h₄
      · rw [h₁, tn, (f4 w).1, φn, add_sub_cancel_left, φP₁]; rfl
      · rw [h₂, tn, (f4 w).2.1, φn, add_sub_cancel_left, φP₂]; rfl
      · rw [h₃, tn, (f4 u).1, φf, add_sub_cancel_left,
          ne_in _ (D.edge_ne P₁) (eQ₁ _ rfl).2]; rfl
      · rw [h₄, tn, φf, add_sub_cancel_left,
          ne_in _ (fun h => h₁ (h₄.trans h)) (eQ₂ _ rfl).2, F₂]; rfl
      · rw [to']
        by_cases hb : y = (b, t)
        · rw [hb, side', turn_a, φP₁, φbt]
        · rw [ne_in y h₁ hb, ne_in, hψ₁]
          · intro h
            have : D.edge y = (a, s) := Prod.ext (congrArg Prod.fst h :)
              (add_right_cancel (congrArg Prod.snd h :))
            exact hb (by rw [← hside, ← this, D.edge_edge])
          · intro h
            rw [← turn_P₂] at h
            have : D.edge y = P₂ := Prod.ext (congrArg Prod.fst h :)
              (add_right_cancel (congrArg Prod.snd h :))
            exact h₄ (by rw [← this, D.edge_edge])
    · rcases four_cases w v with rfl | rfl | rfl | rfl
      · rw [bigonEdge_near₀, tn, (f4 u).2.1, φf, φn, add_sub_cancel_left, sub_self]; rfl
      · rw [bigonEdge_near₁, to', φn, add_sub_cancel_left, ne_in]
        · have := hψ₁ (D.edge P₁)
          rw [D.edge_edge] at this
          exact this
        · exact fun h => (hs1 (s + 1)).1 (congrArg Prod.snd h)
        · exact fun h => hab (congrArg Prod.fst h)
      · rw [bigonEdge_near₂, to', turn_P₂, φbt, φn, add_sub_cancel_left]; rfl
      · rw [bigonEdge_near₃, tn, (f4 u).2.2, φf, φn, sub_self, add_sub_cancel_left]; rfl
    · rcases four_cases u v with rfl | rfl | rfl | rfl
      · rw [bigonEdge_far₀, φf, sub_self]
        split_ifs with h
        · rw [tn, (f4 u).1, φf, add_sub_cancel_left, edge_swap_iff.1 h]; rfl
        · rw [to', ne_in]
          · have := hψ₁ P₂
            exact this
          · intro h'
            exact (eQ₂ _ rfl).1 (Prod.ext (congrArg Prod.fst h' :)
              (add_right_cancel (congrArg Prod.snd h' :)))
          · intro h'
            rw [← turn_P₂] at h'
            exact D.edge_ne P₂ (Prod.ext (congrArg Prod.fst h' :)
              (add_right_cancel (congrArg Prod.snd h' :)))
      · rw [bigonEdge_far₁, φf, add_sub_cancel_left]
        split_ifs with h
        · rw [tn, φf, add_sub_cancel_left]
        · rw [to', ne_in]
          · have := hψ₁ P₁
            exact this
          · intro h'
            exact (eQ₁ _ rfl).1 (Prod.ext (congrArg Prod.fst h' :)
              (add_right_cancel (congrArg Prod.snd h' :)))
          · intro h'
            rw [← turn_P₂] at h'
            exact h (Prod.ext (congrArg Prod.fst h' :)
              (add_right_cancel (congrArg Prod.snd h' :)))
      · rw [bigonEdge_far₂, tn, φn, φf, add_sub_cancel_left, add_sub_cancel_left]; rfl
      · rw [bigonEdge_far₃, tn, (f4 w).2.2, φn, φf, sub_self, add_sub_cancel_left]; rfl
  · show φ (D.bigonEdge P₁ P₂ w u x) - φ x = z x
    rcases bigon_cases x with ⟨y, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [bigonEdge_old]
      split_ifs with h₁ h₂ h₃ h₄
      · rw [h₁, φn, add_sub_cancel_left, φP₁]
        simp only [Matrix.cons_val]
        linarith
      · rw [h₂, φn, add_sub_cancel_left, φP₂]
        simp only [Matrix.cons_val]
        linarith
      · rw [h₃, φf, add_sub_cancel_left, ne_in _ (D.edge_ne P₁) (eQ₁ _ rfl).2]
        rw [if_neg (fun h => h₂ (h₃.trans h))] at hg1
        simp only [Matrix.cons_val]
        linarith
      · rw [h₄, φf, sub_self, ne_in _ (fun h => h₁ (h₄.trans h)) (eQ₂ _ rfl).2, F₂]
        rw [if_neg (fun h => h₁ (h₄.trans h))] at hg0
        simp only [Matrix.cons_val]
        linarith
      · by_cases ha : y = (a, s)
        · rw [ha, hside, φbt, ne_in _ as₁ asbt]
          have := hψ₂ (a, s)
          rw [hside, za] at this
          linarith
        by_cases hb : y = (b, t)
        · rw [hb, side', φbt, ne_in _ as₁ asbt]
          have := hψ₂ (b, t)
          rw [side', zb] at this
          linarith
        rw [ne_in y h₁ hb, ne_in _ (fun h => h₃ (by rw [← h, D.edge_edge]))
          (fun h => ha (by rw [← side', ← h, D.edge_edge]))]
        have := hψ₂ y
        rw [zo y h₁ h₂ ha hb] at this
        exact this
    · rcases four_cases w v with rfl | rfl | rfl | rfl
      · rw [bigonEdge_near₀, φf, φn, add_sub_cancel_left, sub_self]
        simp only [Matrix.cons_val]
        ring
      · rw [bigonEdge_near₁, φn, add_sub_cancel_left, φP₁]
        simp only [Matrix.cons_val]
        linarith
      · rw [bigonEdge_near₂, φn, add_sub_cancel_left, φP₂]
        simp only [Matrix.cons_val]
        linarith
      · rw [bigonEdge_near₃, φf, φn, add_sub_cancel_left, add_sub_cancel_left]
        simp only [Matrix.cons_val]
        linarith
    · rcases four_cases u v with rfl | rfl | rfl | rfl
      · rw [bigonEdge_far₀] at *
        split_ifs at hg0 ⊢ with h
        · rw [φf, φf, add_sub_cancel_left, sub_self]
          simp only [Matrix.cons_val]
          linarith
        · rw [φf, sub_self, ne_in _ h (eQ₂ _ rfl).2, F₂]
          simp only [Matrix.cons_val]
          linarith
      · rw [bigonEdge_far₁] at *
        split_ifs at hg1 ⊢ with h
        · rw [φf, φf, add_sub_cancel_left, sub_self]
          simp only [Matrix.cons_val]
          rw [h] at R₁
          linarith
        · rw [φf, add_sub_cancel_left, ne_in _ (D.edge_ne P₁) (eQ₁ _ rfl).2]
          simp only [Matrix.cons_val]
          linarith
      · rw [bigonEdge_far₂, φn, φf, sub_self, add_sub_cancel_left]
        simp only [Matrix.cons_val]
        linarith
      · rw [bigonEdge_far₃, φn, φf, add_sub_cancel_left, add_sub_cancel_left]
        simp only [Matrix.cons_val]
        linarith

end Canon.UnorientedDiagram

end
