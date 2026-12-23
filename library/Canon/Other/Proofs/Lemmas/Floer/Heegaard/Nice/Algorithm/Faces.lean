import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.SquareMap
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Set.Card

/-!
# Faces of a square map

A face with `2n` darts is the orbit of `n` darts under the rotation, together with their images
under `sA`. The distance of a face to the marked ones behaves as the number of beta edges to be
crossed.
-/

open Function

noncomputable section

namespace Canon.Floer.Heegaard.SquareMap

variable {M : SquareMap}

/-! ### The rotation -/

theorem rot_injective : Injective M.rot := M.sB_injective.comp M.sA_injective

theorem half_pos (x : M.Dart) : 0 < M.half x :=
  minimalPeriod_pos_of_mem_periodicPts (rot_injective.mem_periodicPts x)

@[simp] theorem rot_iterate_half (x : M.Dart) : M.rot^[M.half x] x = x := iterate_minimalPeriod

theorem rot_sA (x : M.Dart) : M.rot (M.sA x) = M.sB x := by simp [rot]

@[simp] theorem parity_rot_iterate (i : ℕ) (x : M.Dart) :
    M.parity (M.rot^[i] x) = M.parity x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', rot, M.parity_sB, M.parity_sA, ih, Bool.not_not]

theorem rot_iterate_sA (i : ℕ) (x : M.Dart) :
    M.rot^[i] (M.sA (M.rot^[i] x)) = M.sA x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply, iterate_succ_apply', rot_sA, rot, M.sB_sB, ih]

theorem rot_iterate_sA_eq {n : ℕ} {x : M.Dart} (h : M.rot^[n] x = x) :
    M.rot^[n] (M.sA x) = M.sA x := by
  simpa [h] using rot_iterate_sA n x

@[simp] theorem half_sA (x : M.Dart) : M.half (M.sA x) = M.half x :=
  minimalPeriod_eq_minimalPeriod_iff.2 fun _ =>
    ⟨fun h => by simpa [IsPeriodicPt, IsFixedPt] using rot_iterate_sA_eq h,
      fun h => rot_iterate_sA_eq h⟩

@[simp] theorem half_sB (x : M.Dart) : M.half (M.sB x) = M.half x := by
  rw [← rot_sA, half, minimalPeriod_apply (rot_injective.mem_periodicPts _)]
  exact half_sA x

theorem sA_ne_sB_of_half {x : M.Dart} (h : 2 ≤ M.half x) : M.sA x ≠ M.sB x := fun e => by
  have : M.half x = 1 := minimalPeriod_eq_one_iff_isFixedPt.2 (by simp [IsFixedPt, rot, e])
  omega

theorem sA_sB_comm {x : M.Dart} (h : M.half x = 2) : M.sA (M.sB x) = M.sB (M.sA x) := by
  have := rot_iterate_half x
  rw [h] at this
  simp only [iterate_succ, iterate_zero, comp_apply, id_eq, rot] at this
  have := congrArg M.sA (congrArg M.sB this)
  simpa using this.symm

/-! ### Faces -/

theorem sameFace_sA (x : M.Dart) : M.SameFace x (M.sA x) :=
  Relation.ReflTransGen.single (Or.inl rfl)

theorem sameFace_sB (x : M.Dart) : M.SameFace x (M.sB x) :=
  Relation.ReflTransGen.single (Or.inr rfl)

theorem SameFace.refl (x : M.Dart) : M.SameFace x x := Relation.ReflTransGen.refl

theorem SameFace.trans {x y z : M.Dart} (h : M.SameFace x y) (h' : M.SameFace y z) :
    M.SameFace x z := Relation.ReflTransGen.trans h h'

theorem SameFace.symm {x y : M.Dart} (h : M.SameFace x y) : M.SameFace y x := by
  induction h with
  | refl => exact .refl _
  | @tail y z _ h ih =>
    rcases h with rfl | rfl
    · exact (by simpa using sameFace_sA (M.sA y) : M.SameFace (M.sA y) y).trans ih
    · exact (by simpa using sameFace_sB (M.sB y) : M.SameFace (M.sB y) y).trans ih

theorem sameFace_sA_left {x y : M.Dart} : M.SameFace (M.sA x) y ↔ M.SameFace x y :=
  ⟨(sameFace_sA x).trans, (sameFace_sA x).symm.trans⟩

theorem sameFace_sB_left {x y : M.Dart} : M.SameFace (M.sB x) y ↔ M.SameFace x y :=
  ⟨(sameFace_sB x).trans, (sameFace_sB x).symm.trans⟩

theorem sameFace_sA_right {x y : M.Dart} : M.SameFace x (M.sA y) ↔ M.SameFace x y :=
  ⟨(·.trans (sameFace_sA y).symm), (·.trans (sameFace_sA y))⟩

theorem sameFace_sB_right {x y : M.Dart} : M.SameFace x (M.sB y) ↔ M.SameFace x y :=
  ⟨(·.trans (sameFace_sB y).symm), (·.trans (sameFace_sB y))⟩

theorem sameFace_rot_iterate (i : ℕ) (x : M.Dart) : M.SameFace x (M.rot^[i] x) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    rw [iterate_succ_apply']
    exact ih.trans (sameFace_sB_right.2 (sameFace_sA _))

theorem SameFace.half_eq {x y : M.Dart} (h : M.SameFace x y) : M.half y = M.half x := by
  induction h with
  | refl => rfl
  | tail _ h ih => rcases h with rfl | rfl <;> simpa using ih

theorem SameFace.isBad_iff {x y : M.Dart} (h : M.SameFace x y) : M.IsBad x ↔ M.IsBad y := by
  simp [IsBad, h.marked_iff, h.half_eq]

theorem SameFace.badness_eq {x y : M.Dart} (h : M.SameFace x y) :
    M.badness y = M.badness x := by simp [badness, h.half_eq]

theorem sameFace_iff_exists {x y : M.Dart} : M.SameFace x y ↔
    ∃ i < M.half x, y = M.rot^[i] x ∨ y = M.sA (M.rot^[i] x) := by
  have reduce : ∀ i, M.rot^[i % M.half x] x = M.rot^[i] x :=
    (isPeriodicPt_minimalPeriod M.rot x).iterate_mod_apply
  have below : ∀ i, i % M.half x < M.half x := fun i => Nat.mod_lt i (half_pos x)
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | refl => exact ⟨0, half_pos x, Or.inl rfl⟩
    | tail _ h ih =>
      obtain ⟨i, hi, rfl | rfl⟩ := ih <;> rcases h with rfl | rfl
      · exact ⟨i, hi, Or.inr rfl⟩
      · refine ⟨_, below (i + (M.half x - 1)), Or.inr ?_⟩
        apply M.sB_injective
        rw [reduce, M.sB_sB, ← rot, ← iterate_succ_apply' M.rot, Nat.succ_eq_add_one,
          show i + (M.half x - 1) + 1 = i + M.half x by have := half_pos x; omega,
          iterate_add_apply, rot_iterate_half]
      · exact ⟨i, hi, Or.inl (M.sA_sA _)⟩
      · refine ⟨_, below (i + 1), Or.inl ?_⟩
        rw [reduce, iterate_succ_apply', rot]
  · rintro ⟨i, -, rfl | rfl⟩
    exacts [sameFace_rot_iterate i x, sameFace_sA_right.2 (sameFace_rot_iterate i x)]

theorem ncard_face (x : M.Dart) : {y | M.SameFace x y}.ncard = 2 * M.half x := by
  let f : Fin (M.half x) × Bool → M.Dart := fun p =>
    if p.2 then M.sA (M.rot^[(p.1 : ℕ)] x) else M.rot^[(p.1 : ℕ)] x
  have hf : Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hp := congrArg M.parity h
    have key : M.rot^[(i : ℕ)] x = M.rot^[(j : ℕ)] x → i = j := fun e =>
      Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.2 j.2).1 e)
    cases a <;> cases b <;> simp [f] at h hp
    · simp [key h]
    · simp [key (M.sA_injective h)]
  have : {y | M.SameFace x y} = Set.range f := by
    ext y
    simp only [Set.mem_ofPred_eq, sameFace_iff_exists, Set.mem_range, Prod.exists, f]
    constructor
    · rintro ⟨i, hi, rfl | rfl⟩
      exacts [⟨⟨i, hi⟩, false, rfl⟩, ⟨⟨i, hi⟩, true, rfl⟩]
    · rintro ⟨i, a, rfl⟩
      exact ⟨i, i.2, by cases a <;> simp⟩
  rw [this, Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card]
  simp [mul_comm]

theorem SameFace.mem_of_closed {T : Set M.Dart}
    (hT : ∀ x ∈ T, M.sA x ∈ T ∧ M.sB x ∈ T) {x y : M.Dart} (h : M.SameFace x y) (hx : x ∈ T) :
    y ∈ T := by
  induction h with
  | refl => exact hx
  | tail _ h ih => rcases h with rfl | rfl; exacts [(hT _ ih).1, (hT _ ih).2]

theorem half_le_of_closed {T : Set M.Dart} (hT : ∀ x ∈ T, M.sA x ∈ T ∧ M.sB x ∈ T) {x : M.Dart}
    (hx : x ∈ T) {k : ℕ} (hk : T.ncard ≤ 2 * k) : M.half x ≤ k := by
  have := Set.ncard_le_ncard (s := {y | M.SameFace x y})
    (fun y (hy : M.SameFace x y) => hy.mem_of_closed hT hx) (Set.toFinite T)
  rw [ncard_face] at this
  omega

theorem half_le_of_range {ι : Type*} [Fintype ι] (f : ι → M.Dart)
    (hf : ∀ i, M.sA (f i) ∈ Set.range f ∧ M.sB (f i) ∈ Set.range f) (i : ι) {k : ℕ}
    (hk : Fintype.card ι ≤ 2 * k) : M.half (f i) ≤ k := by
  refine half_le_of_closed (T := Set.range f) ?_ ⟨i, rfl⟩ (le_trans ?_ hk)
  · rintro - ⟨j, rfl⟩
    exact hf j
  · rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp)

theorem SameFace.lift {N : SquareMap} (f : M.Dart → N.Dart) {x y : M.Dart}
    (h : M.SameFace x y)
    (hf : ∀ z, M.SameFace x z → N.SameFace (f z) (f (M.sA z)) ∧ N.SameFace (f z) (f (M.sB z))) :
    N.SameFace (f x) (f y) := by
  induction h with
  | refl => exact .refl _
  | tail h' h ih => rcases h with rfl | rfl; exacts [ih.trans (hf _ h').1, ih.trans (hf _ h').2]

/-! ### Distance -/

theorem Reach.dist_le {k : ℕ} {x : M.Dart} (h : M.Reach k x) : M.dist x ≤ k := Nat.sInf_le h

theorem IsCovered.reach_dist (h : M.IsCovered) (x : M.Dart) : M.Reach (M.dist x) x :=
  Nat.sInf_mem (h x)

theorem Reach.of_sameFace {k : ℕ} {x y : M.Dart} (h : M.Reach k x) (hxy : M.SameFace x y) :
    M.Reach k y := by
  induction hxy with
  | refl => exact h
  | tail _ s ih => exact ih.face s

theorem SameFace.dist_eq {x y : M.Dart} (h : M.SameFace x y) : M.dist y = M.dist x :=
  congrArg sInf (Set.ext fun _ => ⟨(·.of_sameFace h.symm), (·.of_sameFace h)⟩)

theorem Reach.marked_or_cross {k : ℕ} {x : M.Dart} (h : M.Reach k x) :
    (k = 0 ∧ M.marked x) ∨
      ∃ j y, k = j + 1 ∧ M.SameFace x y ∧ M.Reach j (M.fB y) := by
  induction h with
  | marked h => exact Or.inl ⟨rfl, h⟩
  | @face k x y _ s ih =>
    have hxy : M.SameFace x y := Relation.ReflTransGen.single s
    rcases ih with ⟨hk, hm⟩ | ⟨j, z, hk, hz, hr⟩
    · exact Or.inl ⟨hk, hxy.marked_iff.1 hm⟩
    · exact Or.inr ⟨j, z, hk, hxy.symm.trans hz, hr⟩
  | @cross k x h _ => exact Or.inr ⟨k, M.fB x, rfl, .refl _, by simpa using h⟩

/-- An unmarked face has an edge beyond which the distance is smaller by one. -/
theorem IsCovered.exists_dist_fB (h : M.IsCovered) {x : M.Dart} (hx : ¬ M.marked x) :
    ∃ y, M.SameFace x y ∧ M.dist (M.fB y) + 1 = M.dist x := by
  rcases (h.reach_dist x).marked_or_cross with ⟨-, hm⟩ | ⟨j, y, hk, hy, hr⟩
  · exact absurd hm hx
  · refine ⟨y, hy, ?_⟩
    have h₁ := hr.dist_le
    have h₂ := (h.reach_dist (M.fB y)).cross.dist_le
    rw [M.fB_fB, hy.dist_eq] at h₂
    omega

end Canon.Floer.Heegaard.SquareMap

end
