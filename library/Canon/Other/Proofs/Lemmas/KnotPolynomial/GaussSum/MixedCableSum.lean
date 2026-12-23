import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.IsingDoubleCable
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.MixedCablePoints

/-!
# The state sum of a cable with doubled components

Where `a ^ 8 = -1`, summing over the middles of the doubled bands leaves one jump for each doubled
component, with a sign for each crossing of two doubled strands.

## Main results

* `Canon.LinkDiagram.exists_sum_weights_eq_sum_jumps`
-/

noncomputable section

open Finset

namespace Canon

/-- The sign of a sum modulo two. -/
theorem stdAddChar_two_sum {ι : Type*} (t : Finset ι) (f : ι → ZMod 2) :
    ZMod.stdAddChar (∑ i ∈ t, f i) = ∏ i ∈ t, (ZMod.stdAddChar (f i) : ℂ) :=
  map_prod (ZMod.stdAddChar : AddChar (ZMod 2) ℂ).toMonoidHom
    (fun i => Multiplicative.ofAdd (f i)) t

/-- The values of the character modulo two. -/
theorem stdAddChar_two_values :
    ZMod.stdAddChar (0 : ZMod 2) = (1 : ℂ) ∧ ZMod.stdAddChar (1 : ZMod 2) = (-1 : ℂ) := by
  refine ⟨AddChar.map_zero_eq_one _, ?_⟩
  have h := AddChar.sum_mulShift (1 : ZMod 2) (ZMod.isPrimitive_stdAddChar 2)
  simp only [show (univ : Finset (ZMod 2)) = {0, 1} from rfl] at h
  simp at h
  linear_combination h

namespace LinkDiagram

variable {a : ℂˣ}

theorem isingWeight_pair (ha : (a : ℂ) ^ 8 = -1) (σ : Bool) (t t' Z : ZMod 2) :
    isingWeight a σ (t + Z) * isingWeight a (!σ) (t' + Z) =
      isingWeight a σ t * isingWeight a (!σ) t' * ZMod.stdAddChar (Z * (t + t')) := by
  have ha0 : (a : ℂ) ≠ 0 := a.ne_zero
  obtain ⟨h1, h2, h3, h4⟩ := isingWeight_values (a := a)
  obtain ⟨e0, e1⟩ := stdAddChar_two_values
  obtain rfl | rfl : t = 0 ∨ t = 1 := by revert t; decide
  all_goals obtain rfl | rfl : t' = 0 ∨ t' = 1 := by revert t'; decide
  all_goals obtain rfl | rfl : Z = 0 ∨ Z = 1 := by revert Z; decide
  all_goals cases σ
  all_goals
    simp [h1, h2, h3, h4, e0, e1, show (1 : ZMod 2) + 1 = 0 from rfl]
  all_goals field_simp
  all_goals grind

/-- The weights of a pair, read from one of its two steps. -/
theorem exists_pairFactor (ha : (a : ℂ) ^ 8 = -1) (σ r : Bool) :
    ∃ C : ZMod 2 → ℂ, C 0 = 1 ∧
      (∀ x y, C (x + y) = C x * C y * ZMod.stdAddChar (x * y)) ∧
      ∀ t t', isingWeight a σ t * isingWeight a (!σ) t' =
        C (t + t') * ZMod.stdAddChar ((t + t') * if r then t' else t) := by
  have ha0 : (a : ℂ) ≠ 0 := a.ne_zero
  obtain ⟨h1, h2, h3, h4⟩ := isingWeight_values (a := a)
  obtain ⟨e0, e1⟩ := stdAddChar_two_values
  have h01 : (1 : ZMod 2) + 1 = 0 := rfl
  refine ⟨fun x => if r then isingWeight a σ x * isingWeight a (!σ) 0
    else isingWeight a σ 0 * isingWeight a (!σ) x, ?_, ?_, ?_⟩
  · cases σ <;> cases r <;> simp [h1, h3]
  · intro x y
    obtain rfl | rfl : x = 0 ∨ x = 1 := by revert x; decide
    all_goals obtain rfl | rfl : y = 0 ∨ y = 1 := by revert y; decide
    all_goals cases σ
    all_goals cases r
    all_goals simp [h1, h2, h3, h4, e0, e1, h01]
    all_goals field_simp
    all_goals grind
  · intro t t'
    obtain rfl | rfl : t = 0 ∨ t = 1 := by revert t; decide
    all_goals obtain rfl | rfl : t' = 0 ∨ t' = 1 := by revert t'; decide
    all_goals cases σ
    all_goals cases r
    all_goals simp [h1, h2, h3, h4, e0, e1, h01]
    all_goals field_simp
    all_goals grind

variable {D : LinkDiagram} {S : Finset D.Component}

/-- The product of the weights in the grid of a crossing. -/
def gridWeight (σ : D.SublinkShading S) (a : ℂˣ) (G : Fin D.numCrossings × ℕ × ℕ → ZMod 2)
    (c : Fin D.numCrossings) : ℂ :=
  ∏ X ∈ range (D.strandCopies (D.mixedCopies S) (c, false)),
    ∏ Y ∈ range (D.strandCopies (D.mixedCopies S) (c, true)),
      isingWeight a (xor (σ.shaded (c, 0)) (decide (Odd (X + Y)))) (cellDiff G (c, X, Y))

/-- The jumps at a crossing that fit a function on the shaded faces. -/
def ValidJumps (σ : D.SublinkShading S) (F : Fin D.numCrossings × Fin 4 → ZMod 2)
    (c : Fin D.numCrossings) (t : Bool → ZMod 2) : Prop :=
  ∀ b, if D.componentAt (c, b) ∈ S then t b = 0 else
    (σ.shaded (c, D.inSlot c b) = true → t b = D.cornerJump F (c, D.inSlot c b)) ∧
      (σ.shaded (c, D.outSlot c b) = true → t b = D.cornerJump F (c, D.outSlot c b))

open Classical in
/-- The weight of a crossing once the middles of the bands are summed out. -/
def crossingPhase (σ : D.SublinkShading S) (a : ℂˣ) (F : Fin D.numCrossings × Fin 4 → ZMod 2)
    (c : Fin D.numCrossings) (t : Bool → ZMod 2) : ℂ :=
  if D.componentAt (c, false) ∈ S ∨ D.componentAt (c, true) ∈ S then
    gridWeight σ a (mixedPoint S F 0 0) c
  else ZMod.stdAddChar (t false * t true)

open Classical in
/-- The positive number lost at a crossing. -/
def crossingScale (σ : D.SublinkShading S) (c : Fin D.numCrossings) : ℝ :=
  if D.componentAt (c, false) ∈ S ∨ D.componentAt (c, true) ∈ S then 1
  else if σ.shaded (c, 0) then 2 else 2⁻¹

theorem crossingScale_pos (σ : D.SublinkShading S) (c : Fin D.numCrossings) :
    0 < crossingScale σ c := by
  unfold crossingScale; split_ifs <;> norm_num

open Classical in
/-- The allowed values in the square of a crossing. -/
def squareValues (σ : D.SublinkShading S) (c : Fin D.numCrossings) : Finset (ZMod 2) :=
  if (D.componentAt (c, false) ∈ S ∨ D.componentAt (c, true) ∈ S) ∨ σ.shaded (c, 0) = false
  then {0} else univ

theorem sum_bool_fun {M : Type*} [AddCommMonoid M] (f : (Bool → ZMod 2) → M) :
    ∑ t, f t = ∑ x : ZMod 2, ∑ y : ZMod 2, f fun b => if b then y else x := by
  rw [← Fintype.sum_prod_type' (f := fun x y => f fun b => if b then y else x)]
  exact Fintype.sum_equiv
    { toFun := fun t => (t false, t true)
      invFun := fun p b => if b then p.2 else p.1
      left_inv := fun t => funext fun b => by cases b <;> rfl
      right_inv := fun p => rfl }
    _ _ fun t => congrArg f (funext fun b => by cases b <;> rfl)

variable {σ : D.SublinkShading S}

theorem shaded_corners (σ : D.SublinkShading S) (c : Fin D.numCrossings) :
    σ.shaded (c, 1) = xor (σ.shaded (c, 0)) (decide (D.componentAt (c, false) ∈ S)) ∧
    σ.shaded (c, 2) = xor (σ.shaded (c, 1)) (decide (D.componentAt (c, true) ∈ S)) ∧
    σ.shaded (c, 3) = xor (σ.shaded (c, 2)) (decide (D.componentAt (c, false) ∈ S)) := by
  have h := fun i => σ.shaded_turn (c, i)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [← D.componentAt_visitOfSlot, UnorientedDiagram.turn, visitOfSlot,
    show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
    show (2 : Fin 4) + 1 = 3 from rfl] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- The product in a grid by the values at the corners, on the segments and in the square. -/
theorem gridWeight_mixedPoint (F : Fin D.numCrossings × Fin 4 → ZMod 2)
    (Z : Fin D.numCrossings × Bool → ZMod 2) (o : ZMod 2) (c : Fin D.numCrossings) :
    gridWeight σ a (mixedPoint S F Z fun _ => o) c =
      if D.componentAt (c, false) ∈ S then
        if D.componentAt (c, true) ∈ S then
          isingWeight a (σ.shaded (c, 0)) (F (c, 0) + F (c, 1) + F (c, 2) + F (c, 3))
        else isingWeight a (σ.shaded (c, 0))
            (F (c, 0) + F (c, 1) + (midValue Z (c, 1) + midValue Z (c, 3))) *
          isingWeight a (!σ.shaded (c, 0))
            (F (c, 3) + F (c, 2) + (midValue Z (c, 1) + midValue Z (c, 3)))
      else
        if D.componentAt (c, true) ∈ S then
          isingWeight a (σ.shaded (c, 0))
              (F (c, 0) + F (c, 3) + (midValue Z (c, 0) + midValue Z (c, 2))) *
            isingWeight a (!σ.shaded (c, 0))
              (F (c, 1) + F (c, 2) + (midValue Z (c, 0) + midValue Z (c, 2)))
        else isingWeight a (σ.shaded (c, 0))
              (F (c, 0) + midValue Z (c, 0) + midValue Z (c, 3) + o) *
            isingWeight a (!σ.shaded (c, 0))
              (F (c, 3) + midValue Z (c, 3) + midValue Z (c, 2) + o) *
          (isingWeight a (!σ.shaded (c, 0))
              (F (c, 1) + midValue Z (c, 0) + midValue Z (c, 1) + o) *
            isingWeight a (σ.shaded (c, 0))
              (F (c, 2) + midValue Z (c, 1) + midValue Z (c, 2) + o)) := by
  unfold gridWeight
  by_cases hl : D.componentAt (c, false) ∈ S <;> by_cases hu : D.componentAt (c, true) ∈ S <;>
    simp [hl, hu, strandCopies_mixedCopies, prod_range_succ, cellDiff, mixedPoint, extremeSlot,
      Nat.odd_iff, CharTwo.sub_eq_add] <;>
    ring_nf <;> simp

open Classical in
/-- The sum over the square of a crossing is the sum over the jumps there, with the signs of the
jumps on the segments. -/
theorem sum_gridWeight_eq (ha : (a : ℂ) ^ 8 = -1)
    {F : Fin D.numCrossings × Fin 4 → ZMod 2} (hF : ∀ x, σ.shaded x = false → F x = 0)
    {Z : Fin D.numCrossings × Bool → ZMod 2}
    (hZ : ∀ x, σ.shaded x = true → D.componentOf x ∉ S → midValue Z x = 0)
    (c : Fin D.numCrossings) :
    ∑ o ∈ squareValues σ c, gridWeight σ a (mixedPoint S F Z fun _ => o) c =
      (crossingScale σ c : ℂ) * ∑ t : Bool → ZMod 2,
        (if ValidJumps σ F c t then crossingPhase σ a F c t else 0) *
          ∏ b, ZMod.stdAddChar
            (t b * (midValue Z (c, D.inSlot c b) + midValue Z (c, D.outSlot c b))) := by
  obtain ⟨s1, s2, s3⟩ := shaded_corners σ c
  have hF0 := fun i => hF (c, i)
  obtain ⟨e0, e1⟩ := stdAddChar_two_values
  obtain ⟨zl, zu⟩ : midValue Z (c, D.inSlot c false) + midValue Z (c, D.outSlot c false) =
      midValue Z (c, 0) + midValue Z (c, 2) ∧
      midValue Z (c, D.inSlot c true) + midValue Z (c, D.outSlot c true) =
        midValue Z (c, 1) + midValue Z (c, 3) := by
    cases hp : D.isPositive c <;> simp [inSlot, outSlot, hp, add_comm]
  have hv : ∀ t, ValidJumps σ F c t ↔
      (if D.componentAt (c, false) ∈ S then t false = 0 else
        (σ.shaded (c, 0) = true → t false = F (c, 0) + F (c, 1)) ∧
          (σ.shaded (c, 2) = true → t false = F (c, 2) + F (c, 3))) ∧
      (if D.componentAt (c, true) ∈ S then t true = 0 else
        (σ.shaded (c, 1) = true → t true = F (c, 1) + F (c, 2)) ∧
          (σ.shaded (c, 3) = true → t true = F (c, 3) + F (c, 0))) := fun t => by
    rw [ValidJumps, Bool.forall_bool]
    cases hp : D.isPositive c <;>
      simp [inSlot, outSlot, hp, cornerJump, UnorientedDiagram.turn] <;>
      intros <;> split_ifs <;> tauto
  have hz : midValue (0 : Fin D.numCrossings × Bool → ZMod 2) = 0 := funext fun _ => rfl
  rw [sum_bool_fun]
  simp only [Fintype.prod_bool, ← AddChar.map_add_eq_mul, zl, zu, hv, crossingPhase,
    gridWeight_mixedPoint, show mixedPoint S F (0 : Fin D.numCrossings × Bool → ZMod 2) 0 =
      mixedPoint S F 0 (fun _ => 0) from rfl, hz, Pi.zero_apply, add_zero, crossingScale,
    squareValues, Bool.false_eq_true, if_false, if_true]
  by_cases hl : D.componentAt (c, false) ∈ S <;> by_cases hu : D.componentAt (c, true) ∈ S <;>
    simp only [hl, hu, if_true, if_false, or_true, true_or, or_self, false_or, sum_singleton,
      Complex.ofReal_one, one_mul] <;>
    simp [hl, hu] at s1 s2 s3
  · -- a crossing of two single strands
    rw [Fintype.sum_eq_single (0 : ZMod 2) (fun x hx => by simp [hx]),
      Fintype.sum_eq_single (0 : ZMod 2) (fun x hx => by simp [hx])]
    simp
  · -- a single strand under a pair
    rw [Fintype.sum_eq_single (0 : ZMod 2) (fun x hx => by simp [hx]),
      Fintype.sum_eq_single (F (c, 0) + F (c, 1) + F (c, 3) + F (c, 2)) (fun x hx => ?_),
      isingWeight_pair ha, if_pos ⟨rfl, by
        cases hb : σ.shaded (c, 0) <;> simp [hb] at s1 <;> simp [s1] at s2 <;>
          simp [s2] at s3 <;> simp [hF0, hb, s1, s2, s3] <;> ring⟩]
    · congr 2
      ring
    · cases hb : σ.shaded (c, 0) <;> simp [hb] at s1 <;> simp [s1] at s2 <;> simp [s2] at s3 <;>
        simp [hF0, hb, s1, s2, s3] at hx ⊢ <;> grind
  · -- a pair under a single strand
    rw [Fintype.sum_eq_single (F (c, 0) + F (c, 3) + F (c, 1) + F (c, 2)) (fun x hx => ?_),
      Fintype.sum_eq_single (0 : ZMod 2) (fun x hx => by simp [hx]),
      isingWeight_pair ha, if_pos ⟨by
        cases hb : σ.shaded (c, 0) <;> simp [hb] at s1 <;> simp [s1] at s2 <;>
          simp [s2] at s3 <;> simp [hF0, hb, s1, s2, s3] <;> ring, rfl⟩]
    · congr 2
      ring
    · refine sum_eq_zero fun y _ => ?_
      cases hb : σ.shaded (c, 0) <;> simp [hb] at s1 <;> simp [s1] at s2 <;> simp [s2] at s3 <;>
        simp [hF0, hb, s1, s2, s3] at hx ⊢ <;> grind
  · -- two pairs
    have hZ0 : ∀ i, σ.shaded (c, i) = true → midValue Z (c, i) = 0 := fun i hi =>
      hZ (c, i) hi (by
        rw [← D.componentAt_visitOfSlot]
        fin_cases i <;> simpa [visitOfSlot])
    obtain ⟨w1, w2, w3, w4⟩ := isingWeight_values (a := a)
    cases hb : σ.shaded (c, 0) <;> simp [hb] at s1 <;> simp [s1] at s2 <;> simp [s2] at s3
    · simp [hF0, hb, s1, s2, s3]
      generalize midValue Z (c, 0) = z₀
      generalize midValue Z (c, 1) = z₁
      generalize midValue Z (c, 2) = z₂
      generalize midValue Z (c, 3) = z₃
      have hblock := prod_isingWeight_block ha z₀ z₃ z₁ z₂
      rw [hblock]
      obtain rfl | rfl : z₀ = 0 ∨ z₀ = 1 := (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) z₀
      all_goals obtain rfl | rfl : z₁ = 0 ∨ z₁ = 1 := (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) z₁
      all_goals obtain rfl | rfl : z₂ = 0 ∨ z₂ = 1 := (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) z₂
      all_goals obtain rfl | rfl : z₃ = 0 ∨ z₃ = 1 := (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) z₃
      all_goals
        simp [show (univ : Finset (ZMod 2)) = {0, 1} from rfl, e0, e1,
          show (1 : ZMod 2) + 1 = 0 from rfl, show (0 : ZMod 2) ≠ 1 by decide]
      all_goals norm_num
    · simp [hb, s1, s2, s3, hZ0]
      generalize F (c, 0) = f₀
      generalize F (c, 1) = f₁
      generalize F (c, 2) = f₂
      generalize F (c, 3) = f₃
      have ha0 : (a : ℂ) ≠ 0 := a.ne_zero
      obtain rfl | rfl : f₀ = 0 ∨ f₀ = 1 := (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) f₀
      all_goals obtain rfl | rfl : f₁ = 0 ∨ f₁ = 1 := (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) f₁
      all_goals obtain rfl | rfl : f₂ = 0 ∨ f₂ = 1 := (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) f₂
      all_goals obtain rfl | rfl : f₃ = 0 ∨ f₃ = 1 := (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) f₃
      all_goals
        simp [show (univ : Finset (ZMod 2)) = {0, 1} from rfl, e0, e1, w1, w2, w3, w4,
          show (1 : ZMod 2) + 1 = 0 from rfl, show (0 : ZMod 2) ≠ 1 by decide,
          show (1 : ZMod 2) ≠ 0 by decide]
      all_goals field_simp
      all_goals grind

variable (S) in
/-- The components outside a set that are no free circles can carry a jump. -/
def jumpSpace : Submodule (ZMod 2) (D.Component → ZMod 2) where
  carrier := {t | (∀ i ∈ S, t i = 0) ∧ ∀ i, (∀ v, D.componentAt v ≠ i) → t i = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' h h' := ⟨fun i hi => by simp [h.1 i hi, h'.1 i hi],
    fun i hi => by simp [h.2 i hi, h'.2 i hi]⟩
  smul_mem' r t h := ⟨fun i hi => by simp [h.1 i hi], fun i hi => by simp [h.2 i hi]⟩

theorem componentOf_outSlot (v : Fin D.numCrossings × Bool) :
    D.componentOf (v.1, D.outSlot v.1 v.2) = D.componentAt v := by
  rw [← D.componentAt_visitOfSlot, D.visitOfSlot_outSlot]

/-- The jumps at the visits fit a function on the shaded faces and are kept along the strands with
two unshaded sides exactly when they come from jumps at the components. -/
theorem valid_and_linked_iff {F : Fin D.numCrossings × Fin 4 → ZMod 2}
    (hF : ∀ x, F (D.turn (D.edge x)) = F x) (hF0 : ∀ x, σ.shaded x = false → F x = 0)
    (J : Fin D.numCrossings × Bool → ZMod 2) :
    ((∀ c, ValidJumps σ F c fun b => J (c, b)) ∧
        ∀ v, D.componentAt v ∉ S → σ.shaded (v.1, D.outSlot v.1 v.2) = false →
          J (D.nextVisit v) = J v) ↔
      ∃ t ∈ jumpSpace S, σ.HasJumps t F ∧ ∀ v, J v = t (D.componentAt v) := by
  classical
  constructor
  · rintro ⟨hv, hl⟩
    have hJ : ∀ v, J (D.nextVisit v) = J v := fun v => by
      have h1 := hv v.1 v.2
      have h2 := hv (D.nextVisit v).1 (D.nextVisit v).2
      by_cases hm : D.componentAt v ∈ S
      · rw [if_pos (by exact hm)] at h1
        rw [if_pos (by exact D.componentAt_nextVisit v ▸ hm)] at h2
        exact h2.trans h1.symm
      · rw [if_neg (by exact hm)] at h1
        rw [if_neg (by exact fun h => hm (D.componentAt_nextVisit v ▸ h))] at h2
        cases hs : σ.shaded (v.1, D.outSlot v.1 v.2)
        · exact hl v hm hs
        · have he : ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) =
              D.edge (v.1, D.outSlot v.1 v.2) := (D.edge_outSlot v.1 v.2).symm
          have hsn : σ.shaded ((D.nextVisit v).1,
              D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) = true := by
            have h3 := σ.shaded_face (v.1, D.outSlot v.1 v.2)
            rw [σ.shaded_turn, D.componentOf_edge, componentOf_outSlot, decide_eq_false hm,
              Bool.xor_false, hs] at h3
            rw [he, h3]
          refine ((h2.1 hsn).trans ?_).trans (h1.2 hs).symm
          rw [he, cornerJump_edge hF]
    let t : D.Component → ZMod 2 := fun i =>
      if h : ∃ v, D.componentAt v = i then J h.choose else 0
    have ht : ∀ v, J v = t (D.componentAt v) := fun v => by
      have h : ∃ w, D.componentAt w = D.componentAt v := ⟨v, rfl⟩
      simp only [t, dif_pos h]
      obtain ⟨n, hn⟩ := D.exists_iterate_nextVisit h.choose_spec
      conv_lhs => rw [← hn]
      clear hn
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', hJ, ih]
    refine ⟨t, ⟨fun i hi => ?_, fun i hi => dif_neg fun ⟨v, hv⟩ => hi v hv⟩,
      ⟨hF, hF0, fun x hx hS => ?_⟩, ht⟩
    · by_cases h : ∃ v, D.componentAt v = i
      · obtain ⟨v, rfl⟩ := h
        have h1 := hv v.1 v.2
        rw [if_pos (by exact hi)] at h1
        exact (ht v).symm.trans h1
      · exact dif_neg h
    · have hm : D.componentAt (D.visitOfSlot x) ∉ S := by rwa [D.componentAt_visitOfSlot]
      have h1 := hv (D.visitOfSlot x).1 (D.visitOfSlot x).2
      rw [if_neg (by exact hm)] at h1
      rw [← D.componentAt_visitOfSlot x, ← ht]
      cases hout : D.isOutgoing x
      · have he := D.inSlot_visitOfSlot hout
        have h2 := h1.1 (by rw [he]; exact hx)
        rw [he] at h2
        exact h2.symm
      · have he := D.outSlot_visitOfSlot hout
        have h2 := h1.2 (by rw [he]; exact hx)
        rw [he] at h2
        exact h2.symm
  · rintro ⟨t, ht, hf, hJ⟩
    refine ⟨fun c b => ?_, fun v _ _ => by rw [hJ, hJ, D.componentAt_nextVisit]⟩
    show if _ then J (c, b) = 0 else _
    split_ifs with hm
    · rw [hJ]
      exact ht.1 _ hm
    · refine ⟨fun hs => ?_, fun hs => ?_⟩
      · show J (c, b) = _
        rw [hJ, hf.2.2 _ hs hm]
        rfl
      · have hc : D.componentOf (c, D.outSlot c b) = D.componentAt (c, b) :=
          componentOf_outSlot (c, b)
        show J (c, b) = _
        rw [hJ, hf.2.2 _ hs (by rwa [hc]), hc]

open Classical in
/-- The weight of a labelling of the crossings by the values on the shaded faces and jumps. -/
def jumpWeight (σ : D.SublinkShading S) (a : ℂˣ) (t : D.Component → ZMod 2)
    (F : Fin D.numCrossings × Fin 4 → ZMod 2) : ℂ :=
  ∏ c, crossingPhase σ a F c fun b => t (D.componentAt (c, b))

open Classical in
/-- The segments on which a value is free. -/
def segmentValues (σ : D.SublinkShading S) (v : Fin D.numCrossings × Bool) : Finset (ZMod 2) :=
  if D.componentAt v ∈ S ∨ σ.shaded (v.1, D.outSlot v.1 v.2) = true then {0} else univ

/-- Where both sides of a strand are shaded no segment carries a value. -/
theorem midValue_eq_zero {Z : Fin D.numCrossings × Bool → ZMod 2}
    (hZ : ∀ v, D.componentAt v ∈ S ∨ σ.shaded (v.1, D.outSlot v.1 v.2) = true → Z v = 0)
    {x : Fin D.numCrossings × Fin 4} (hx : σ.shaded x = true) (hS : D.componentOf x ∉ S) :
    midValue Z x = 0 := by
  unfold midValue
  cases hout : D.isOutgoing x
  · have hy : D.isOutgoing (D.edge x) = true := by rw [isOutgoing_edge, hout]; rfl
    have hn : D.nextVisit (D.visitOfSlot (D.edge x)) = D.visitOfSlot x := by
      conv_rhs => rw [← D.edge_edge x, ← D.outSlot_visitOfSlot hy]
      rfl
    simp only [Bool.false_eq_true, if_false]
    rw [← hn, Equiv.symm_apply_apply]
    refine hZ _ (Or.inr ?_)
    rw [D.outSlot_visitOfSlot hy]
    have h3 := σ.shaded_turn (D.edge x)
    rw [σ.shaded_face, hx, D.componentOf_edge, decide_eq_false hS, Bool.xor_false] at h3
    exact h3.symm
  · simp only [if_true]
    exact hZ _ (Or.inr (by rw [D.outSlot_visitOfSlot hout]; exact hx))

open Classical in
/-- The sum of the segment signs keeps the jumps that are kept along the segments. -/
theorem sum_segment_signs (J : Fin D.numCrossings × Bool → ZMod 2) :
    ∑ Z ∈ Fintype.piFinset (segmentValues σ), ∏ c, ∏ b, (ZMod.stdAddChar
        (J (c, b) * (midValue Z (c, D.inSlot c b) + midValue Z (c, D.outSlot c b))) : ℂ) =
      if ∀ v, D.componentAt v ∉ S → σ.shaded (v.1, D.outSlot v.1 v.2) = false →
        J (D.nextVisit v) = J v then ∏ v, ((segmentValues σ v).card : ℂ) else 0 := by
  have h : ∀ Z : Fin D.numCrossings × Bool → ZMod 2, ∏ c, ∏ b, (ZMod.stdAddChar
      (J (c, b) * (midValue Z (c, D.inSlot c b) + midValue Z (c, D.outSlot c b))) : ℂ) =
        ∏ v, ZMod.stdAddChar (Z v * (J (D.nextVisit v) + J v)) := fun Z => by
    rw [← stdAddChar_two_sum, ← Fintype.prod_prod_type' (f := fun c b => (ZMod.stdAddChar
      (J (c, b) * (midValue Z (c, D.inSlot c b) + midValue Z (c, D.outSlot c b))) : ℂ)),
      ← stdAddChar_two_sum]
    congr 1
    simp only [mul_add, sum_add_distrib]
    congr 1
    · rw [← Equiv.sum_comp D.nextVisit]
      refine sum_congr rfl fun v _ => ?_
      rw [(midValue_slots Z (D.nextVisit v)).1, Equiv.symm_apply_apply, mul_comm]
    · refine sum_congr rfl fun v _ => ?_
      rw [(midValue_slots Z v).2, mul_comm]
  rw [sum_congr rfl fun Z _ => h Z, (Finset.prod_univ_sum (segmentValues σ) fun v z =>
    (ZMod.stdAddChar (z * (J (D.nextVisit v) + J v)) : ℂ)).symm]
  obtain ⟨e0, e1⟩ := stdAddChar_two_values
  split_ifs with hl
  · refine prod_congr rfl fun v _ => ?_
    unfold segmentValues
    split_ifs with hv
    · simp [e0]
    · rw [not_or, Bool.not_eq_true] at hv
      simp [hl v hv.1 hv.2, CharTwo.add_self_eq_zero, e0]
  · push Not at hl
    obtain ⟨v, hv1, hv2, hv3⟩ := hl
    refine prod_eq_zero (mem_univ v) ?_
    have hne : J (D.nextVisit v) + J v = 1 :=
      (by decide : ∀ x y : ZMod 2, x ≠ y → x + y = 1) _ _ hv3
    rw [hne, segmentValues, if_neg (by simp [hv1, hv2])]
    simp [show (univ : Finset (ZMod 2)) = {0, 1} from rfl, e0, e1]

open Classical in
/-- The state sum over faces, segments and squares is a positive multiple of the sum over the
jumps of the components and the functions on the shaded faces with these jumps. -/
theorem exists_sum_weights_eq_sum_jumps (ha : (a : ℂ) ^ 8 = -1) (σ : D.SublinkShading S) :
    ∃ r : ℝ, 0 < r ∧
      ∑ p ∈ univ.filter (fun p : (Fin D.numCrossings × Fin 4 → ZMod 2) ×
          (Fin D.numCrossings × Bool → ZMod 2) × (Fin D.numCrossings → ZMod 2) =>
        IsMixedValues σ p.1 p.2.1 p.2.2),
        ∏ c, gridWeight σ a (mixedPoint S p.1 p.2.1 p.2.2) c =
      r * ∑ t ∈ univ.filter (· ∈ jumpSpace S), ∑ F ∈ univ.filter (σ.HasJumps t),
        jumpWeight σ a t F := by
  let 𝓕 : Finset (Fin D.numCrossings × Fin 4 → ZMod 2) := univ.filter fun F =>
    (∀ x, F (D.turn (D.edge x)) = F x) ∧ ∀ x, σ.shaded x = false → F x = 0
  let 𝓩 := Fintype.piFinset (segmentValues σ)
  let 𝓞 := Fintype.piFinset (squareValues σ)
  have hset : (univ.filter fun p : (Fin D.numCrossings × Fin 4 → ZMod 2) ×
      (Fin D.numCrossings × Bool → ZMod 2) × (Fin D.numCrossings → ZMod 2) =>
        IsMixedValues σ p.1 p.2.1 p.2.2) = 𝓕 ×ˢ (𝓩 ×ˢ 𝓞) := by
    ext ⟨F, Z, O⟩
    have hm : ∀ (P : Prop) [Decidable P] (z : ZMod 2),
        z ∈ (if P then {0} else univ) ↔ (P → z = 0) := fun P _ z => by
      split_ifs with h <;> simp [h]
    simp only [mem_filter, mem_univ, true_and, mem_product, 𝓕, 𝓩, 𝓞, Fintype.mem_piFinset,
      segmentValues, squareValues, hm]
    exact ⟨fun h => ⟨⟨h.face, h.face_supp⟩, h.segment_supp, h.square_supp⟩,
      fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩
  refine ⟨(∏ c, crossingScale σ c) * ∏ v, ((segmentValues σ v).card : ℝ),
    mul_pos (prod_pos fun c _ => crossingScale_pos σ c) (prod_pos fun v _ => Nat.cast_pos.2
      (card_pos.2 ⟨0, by unfold segmentValues; split_ifs <;> simp⟩)), ?_⟩
  let E : (Fin D.numCrossings × Fin 4 → ZMod 2) → Fin D.numCrossings → (Bool → ZMod 2) → ℂ :=
    fun F c t => if ValidJumps σ F c t then crossingPhase σ a F c t else 0
  have hinner : ∀ F ∈ 𝓕, ∀ Z ∈ 𝓩,
      ∑ O ∈ 𝓞, ∏ c, gridWeight σ a (mixedPoint S F Z O) c =
        (∏ c, (crossingScale σ c : ℂ)) * ∑ K : Fin D.numCrossings → Bool → ZMod 2,
          ∏ c, E F c (K c) * ∏ b, ZMod.stdAddChar
            (K c b * (midValue Z (c, D.inSlot c b) + midValue Z (c, D.outSlot c b))) := by
    intro F hF Z hZ
    have hF' := (mem_filter.1 hF).2
    have hZ' : ∀ v, D.componentAt v ∈ S ∨ σ.shaded (v.1, D.outSlot v.1 v.2) = true → Z v = 0 :=
      fun v hv => by
        have := Fintype.mem_piFinset.1 hZ v
        rwa [segmentValues, if_pos hv, mem_singleton] at this
    rw [(Fintype.prod_sum fun c t => E F c t * ∏ b, (ZMod.stdAddChar
        (t b * (midValue Z (c, D.inSlot c b) + midValue Z (c, D.outSlot c b))) : ℂ)).symm,
      ← prod_mul_distrib,
      sum_congr rfl fun O _ => prod_congr rfl fun c _ => show
        gridWeight σ a (mixedPoint S F Z O) c =
          gridWeight σ a (mixedPoint S F Z fun _ => O c) c from rfl,
      (Finset.prod_univ_sum (squareValues σ) fun c o =>
        gridWeight σ a (mixedPoint S F Z fun _ => o) c).symm]
    exact prod_congr rfl fun c _ =>
      sum_gridWeight_eq ha hF'.2 (fun x => midValue_eq_zero hZ') c
  rw [hset, sum_product]
  simp only [sum_product]
  rw [sum_congr rfl fun F hF => sum_congr rfl fun Z hZ => hinner F hF Z hZ]
  simp only [← mul_sum, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_natCast, mul_assoc]
  congr 1
  rw [sum_congr rfl fun F _ => sum_comm, mul_sum]
  simp only [prod_mul_distrib, ← mul_sum]
  rw [sum_congr rfl fun F _ => sum_congr rfl fun K _ => by
    rw [sum_segment_signs (σ := σ) fun v => K v.1 v.2]]
  simp only [mul_ite, mul_zero]
  refine (sum_congr rfl fun F hF => (?_ : _ = ∑ t ∈ univ.filter
    (fun t => t ∈ jumpSpace S ∧ σ.HasJumps t F),
      (∏ v, ((segmentValues σ v).card : ℂ)) * jumpWeight σ a t F)).trans ?_
  · obtain ⟨hFe, hF0⟩ := (mem_filter.1 hF).2
    symm
    refine sum_of_injOn (fun t c b => t (D.componentAt (c, b))) (fun t ht t' ht' h => ?_)
      (fun t _ => mem_univ _) (fun K _ hK => ?_) (fun t ht => ?_)
    · have ht := (mem_filter.1 ht).2.1
      have ht' := (mem_filter.1 ht').2.1
      funext i
      by_cases hi : ∃ v, D.componentAt v = i
      · obtain ⟨v, rfl⟩ := hi
        exact congrFun (congrFun h v.1) v.2
      · push Not at hi
        rw [ht.2 i hi, ht'.2 i hi]
    · split_ifs with hl
      · refine mul_eq_zero_of_left ?_ _
        by_contra hne
        have hv : ∀ c, ValidJumps σ F c (K c) := fun c => by
          by_contra hc
          exact hne (prod_eq_zero (mem_univ c) (if_neg hc))
        obtain ⟨t, ht, hf, hJ⟩ :=
          (valid_and_linked_iff hFe hF0 fun v => K v.1 v.2).1 ⟨hv, hl⟩
        exact hK ⟨t, mem_filter.2 ⟨mem_univ _, ht, hf⟩, funext₂ fun c b => (hJ (c, b)).symm⟩
      · rfl
    · obtain ⟨ht, hf⟩ := (mem_filter.1 ht).2
      obtain ⟨hv, hl⟩ := (valid_and_linked_iff hFe hF0 fun v => t (D.componentAt v)).2
        ⟨t, ht, hf, fun _ => rfl⟩
      rw [if_pos hl, mul_comm, jumpWeight]
      congr 1
      exact prod_congr rfl fun c _ => (if_pos (hv c)).symm
  · simp only [mul_sum]
    refine sum_comm' fun F t => ?_
    simp only [mem_filter, mem_univ, true_and, 𝓕]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2, h.1⟩⟩

end LinkDiagram

end Canon

end
