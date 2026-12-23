import Canon.Lemmas.SurfaceSubgroups.GluedPants.Basic
import Canon.Lemmas.SurfaceSubgroups.Model.Crossing
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The model group of glued pants

The feet of glued pants are the slots with a side: `(s, false)` is the foot of the seam to the next
cuff, `(s, true)` the other foot of the same cuff. Crossing the seam, half a cuff or the cuff
permutes the feet and moves their frames by known matrices. Together with the three moves of the
plane they generate the model group; it satisfies the relations of the orbifold group, so each of
its elements is a power of the half cuff, perhaps a crossing of the cuff, and a reduced word.

## Main results

* `SurfaceSubgroups.GluedPants.exists_reduced`: the normal form.
* `SurfaceSubgroups.GluedPants.frame_mul_inv_mem`: the frames follow the model group modulo `Γ`.
-/

open scoped MatrixGroups
open Matrix Hyperbolic.GoodPants

noncomputable section

namespace SurfaceSubgroups

/-- Permutations of `X` act on the functions on `X`. -/
def shiftValues (X P : Type*) [Group P] : Equiv.Perm X →* MulAut (X → P) where
  toFun π :=
    { toFun := fun f x => f (π⁻¹ x)
      invFun := fun f x => f (π x)
      left_inv := fun f => funext fun x => by simp
      right_inv := fun f => funext fun x => by simp
      map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' π τ := by ext f x; simp [_root_.mul_inv_rev]

/-- The class of a matrix of determinant one modulo the sign. -/
abbrev toPSL {K : Type*} [CommRing K] (g : SL(2, K)) :
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) K :=
  QuotientGroup.mk g

/-- Two matrices have the same class when they differ by the sign. -/
theorem toPSL_eq_iff {K : Type*} [Field K] {g h : SL(2, K)} :
    toPSL g = toPSL h ↔ g = h ∨ g = -h := by
  have hcenter : ∀ c : SL(2, K), c ∈ Subgroup.center SL(2, K) ↔ c = 1 ∨ c = -1 := fun c => by
    rw [SpecialLinearGroup.mem_center_iff]
    constructor
    · rintro ⟨r, hr, hc⟩
      rw [Fintype.card_fin, sq_eq_one_iff] at hr
      rcases hr with rfl | rfl
      · exact Or.inl (Subtype.ext (by rw [← hc]; simp))
      · exact Or.inr (Subtype.ext (by rw [← hc]; simp [scalar_apply, ← diagonal_neg]))
    · rintro (rfl | rfl)
      · exact ⟨1, by simp, by simp⟩
      · exact ⟨-1, by simp, by simp [scalar_apply, ← diagonal_neg]⟩
  rw [QuotientGroup.eq, hcenter]
  constructor
  · rintro (h' | h')
    · exact Or.inl (inv_mul_eq_one.1 h')
    · exact Or.inr (by rw [inv_mul_eq_iff_eq_mul.1 h', mul_neg, mul_one, neg_neg])
  · rintro (rfl | rfl)
    · exact Or.inl (inv_mul_cancel g)
    · exact Or.inr (by rw [← neg_inj, neg_neg, ← mul_neg]; exact inv_mul_cancel (-h))

/-- The sign disappears in the class. -/
theorem toPSL_neg {K : Type*} [Field K] (g : SL(2, K)) : toPSL (-g) = toPSL g :=
  toPSL_eq_iff.2 (Or.inr rfl)

/-- The moves of the plane, each with the permutation and the frame changes of the feet. -/
abbrev Moves (X : Type*) :=
  Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ ×
    ((X → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ⋊[shiftValues X
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)] Equiv.Perm X)

namespace Moves

variable {X : Type*}

/-- The frame change of a foot. -/
def change (δ : Moves X) (x : X) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  δ.2.left x

/-- The foot to which a foot is moved. -/
def next (δ : Moves X) (x : X) : X :=
  δ.2.right⁻¹ x

/-- The frame changes multiply along the way. -/
theorem change_mul (δ ε : Moves X) (x : X) :
    (δ * ε).change x = δ.change x * ε.change (δ.next x) := rfl

/-- The feet are moved one after the other. -/
theorem next_mul (δ ε : Moves X) (x : X) : (δ * ε).next x = ε.next (δ.next x) := by
  simp [next, _root_.mul_inv_rev]

@[simp] theorem change_one (x : X) : (1 : Moves X).change x = 1 := rfl

@[simp] theorem next_one (x : X) : (1 : Moves X).next x = x := rfl

/-- Moves with equal parts are equal. -/
theorem ext {δ ε : Moves X} (h₁ : δ.1 = ε.1) (h₂ : ∀ x, δ.change x = ε.change x)
    (h₃ : ∀ x, δ.next x = ε.next x) : δ = ε :=
  Prod.ext h₁ (SemidirectProduct.ext (funext h₂) (inv_injective (Equiv.ext h₃)))

end Moves

namespace GluedPants

variable {Γ : Subgroup SL(2, ℂ)} (S : GluedPants Γ) (R : ℝ)

/-- The feet: each slot with a side. -/
abbrev Foot : Type := S.Slot × Bool

/-- The other foot of a cuff. -/
def halfPerm : Equiv.Perm S.Foot :=
  Function.Involutive.toPerm (fun x => (x.1, !x.2)) fun x => by simp

/-- The foot across the seam. -/
def seamPerm : Equiv.Perm S.Foot :=
  Function.Involutive.toPerm
    (fun x => if x.2 then (S.rot.symm x.1, false) else (S.rot x.1, true))
    fun x => by rcases x with ⟨s, _ | _⟩ <;> simp

/-- The foot across the cuff. -/
def pairPerm : Equiv.Perm S.Foot :=
  Function.Involutive.toPerm (fun x => (S.pair x.1, x.2)) fun x => by simp [S.pair_pair]

/-- The seam from a slot to the next. -/
def seamMatrix (s : S.Slot) : SL(2, ℂ) :=
  seamShift (seam (S.halfLength s) (S.halfLength (S.rot s)) (S.halfLength (S.rot (S.rot s)))) *
    Hyperbolic.GoodPants.flip

/-- The frame change across the seam of a foot. -/
def seamChange (x : S.Foot) : SL(2, ℂ) :=
  S.seamMatrix (if x.2 then S.rot.symm x.1 else x.1)

/-- The frame change across the cuff. -/
def pairChange (x : S.Foot) : SL(2, ℂ) :=
  axisShift (S.shear x.1) * Hyperbolic.GoodPants.flip

/-- Half a cuff forward. -/
def half : Moves S.Foot :=
  (toPSL (NearlyFuchsian.realTranslation R),
    ⟨fun x => toPSL (axisShift (S.halfLength x.1)), S.halfPerm⟩)

/-- Across the seam. -/
def across : Moves S.Foot :=
  (toPSL (seamMove R), ⟨fun x => toPSL (S.seamChange x), S.seamPerm⟩)

/-- Across the cuff. -/
def glue : Moves S.Foot :=
  (toPSL gluingMove, ⟨fun x => toPSL (S.pairChange x), S.pairPerm⟩)

/-- The model group. -/
def modelGroup : Subgroup (Moves S.Foot) :=
  Subgroup.closure {S.half R, S.across R, S.glue}

theorem half_next (x : S.Foot) : (S.half R).next x = (x.1, !x.2) := rfl

theorem across_next (x : S.Foot) :
    (S.across R).next x = if x.2 then (S.rot.symm x.1, false) else (S.rot x.1, true) := rfl

theorem glue_next (x : S.Foot) : S.glue.next x = (S.pair x.1, x.2) := rfl

theorem half_change (x : S.Foot) :
    (S.half R).change x = toPSL (axisShift (S.halfLength x.1)) := rfl

theorem across_change (x : S.Foot) : (S.across R).change x = toPSL (S.seamChange x) := rfl

theorem glue_change (x : S.Foot) : S.glue.change x = toPSL (S.pairChange x) := rfl

/-- The translations along the axis add. -/
theorem axisShift_add (z w : ℂ) : axisShift (z + w) = axisShift z * axisShift w :=
  Subtype.ext (by simp [coe_axisShift, add_div, Complex.exp_add, mul_comm])

/-- No translation is the identity. -/
theorem axisShift_zero : axisShift 0 = 1 :=
  Subtype.ext (by simp [axisShift, one_fin_two])

/-- The flip reverses the axis. -/
theorem flip_mul_axisShift (z : ℂ) :
    Hyperbolic.GoodPants.flip * axisShift z = axisShift (-z) * Hyperbolic.GoodPants.flip :=
  Subtype.ext (by simp [coe_axisShift, coe_flip, neg_div])

/-- The flip squares to the central element. -/
theorem flip_mul_flip : Hyperbolic.GoodPants.flip * Hyperbolic.GoodPants.flip = -1 :=
  Subtype.ext (by simp [coe_flip, one_fin_two])

/-- A seam followed by the flip squares to the central element. -/
theorem seamShift_flip_sq (w : ℂ) :
    seamShift w * Hyperbolic.GoodPants.flip * (seamShift w * Hyperbolic.GoodPants.flip) = -1 := by
  have h := Complex.cosh_sq_sub_sinh_sq (w / 2)
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_seamShift, coe_flip] <;> grobner

/-- Crossing the seam twice is nothing. -/
theorem across_mul_across : S.across R * S.across R = 1 := by
  refine Moves.ext ?_ (fun x => ?_) fun x => ?_
  · show toPSL (seamMove R) * toPSL (seamMove R) = 1
    rw [← QuotientGroup.mk_mul, seamMove_mul_seamMove]
    exact toPSL_neg 1
  · have e : S.seamChange (if x.2 then (S.rot.symm x.1, false) else (S.rot x.1, true)) =
        S.seamChange x := by
      rcases x with ⟨s, _ | _⟩ <;> simp [seamChange]
    rw [Moves.change_mul, across_change, across_next, across_change, e, Moves.change_one,
      ← QuotientGroup.mk_mul, seamChange, seamMatrix, seamShift_flip_sq]
    exact toPSL_neg 1
  · rw [Moves.next_mul, across_next, across_next]
    rcases x with ⟨s, _ | _⟩ <;> simp

/-- Crossing the cuff twice is nothing. -/
theorem glue_mul_glue : S.glue * S.glue = 1 := by
  refine Moves.ext ?_ (fun x => ?_) fun x => ?_
  · show toPSL gluingMove * toPSL gluingMove = 1
    rw [← QuotientGroup.mk_mul, gluingMove_mul_gluingMove]
    exact toPSL_neg 1
  · rw [Moves.change_mul, glue_change, glue_next, glue_change, Moves.change_one,
      ← QuotientGroup.mk_mul, pairChange, pairChange, S.shear_pair, mul_assoc,
      ← mul_assoc Hyperbolic.GoodPants.flip, flip_mul_axisShift, mul_assoc (axisShift _),
      flip_mul_flip, ← mul_assoc, ← axisShift_add, add_neg_cancel, axisShift_zero, one_mul]
    exact toPSL_neg 1
  · simp [Moves.next_mul, glue_next, S.pair_pair]

/-- Crossing the cuff reverses the half cuffs. -/
theorem glue_mul_half : S.glue * S.half R = (S.half R)⁻¹ * S.glue := by
  rw [eq_inv_mul_iff_mul_eq]
  refine Moves.ext ?_ (fun x => ?_) fun x => ?_
  · show toPSL _ * (toPSL gluingMove * toPSL _) = toPSL gluingMove
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, gluingMove_mul_realTranslation,
      ← mul_assoc, ← NearlyFuchsian.realTranslation_add, add_neg_cancel,
      NearlyFuchsian.realTranslation_zero, one_mul]
  · simp only [Moves.change_mul, half_next, glue_next, half_change, glue_change,
      pairChange, S.halfLength_pair, ← QuotientGroup.mk_mul]
    rw [mul_assoc (axisShift (S.shear _)), flip_mul_axisShift, ← mul_assoc (axisShift (S.shear _)),
      ← axisShift_add, ← mul_assoc, ← axisShift_add]
    congr 3
    ring
  · simp [Moves.next_mul, glue_next, half_next]

/-- The conjugate of a triple product read backwards. -/
theorem triple_reverse {a b c p q r : ℂ}
    (h : toPSL (seamShift p * Hyperbolic.GoodPants.flip * axisShift b *
      (seamShift q * Hyperbolic.GoodPants.flip * axisShift c) *
      (seamShift r * Hyperbolic.GoodPants.flip * axisShift a)) = 1) :
    toPSL (seamShift r * Hyperbolic.GoodPants.flip * axisShift c *
      (seamShift q * Hyperbolic.GoodPants.flip * axisShift b) *
      (seamShift p * Hyperbolic.GoodPants.flip * axisShift a)) = 1 := by
  set U : SL(2, ℂ) := Hyperbolic.GoodPants.flip * axisShift (Real.pi * Complex.I) with hU
  have hUA : ∀ z, toPSL (U * (axisShift z)⁻¹ * U⁻¹) = toPSL (axisShift z) := fun z => by
    rw [show (axisShift z)⁻¹ = axisShift (-z) from (eq_inv_of_mul_eq_one_left
      (by rw [← axisShift_add, neg_add_cancel, axisShift_zero])).symm, hU,
      mul_assoc Hyperbolic.GoodPants.flip, ← axisShift_add, add_comm, axisShift_add,
      ← mul_assoc Hyperbolic.GoodPants.flip, flip_mul_axisShift, neg_neg]
    group
  have hUS : ∀ w, toPSL (U * (seamShift w * Hyperbolic.GoodPants.flip)⁻¹ * U⁻¹) =
      toPSL (seamShift w * Hyperbolic.GoodPants.flip) := fun w => by
    have hc := Complex.cosh_sq_sub_sinh_sq (w / 2)
    have e : U * (seamShift w * Hyperbolic.GoodPants.flip)⁻¹ =
        seamShift w * Hyperbolic.GoodPants.flip * U := by
      rw [hU]
      apply Subtype.ext
      have e1 : Complex.exp (Real.pi * Complex.I / 2) = Complex.I := by
        rw [show (Real.pi : ℂ) * Complex.I / 2 = Real.pi / 2 * Complex.I by ring,
          Complex.exp_pi_div_two_mul_I]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [coe_seamShift, coe_axisShift, coe_flip, SpecialLinearGroup.coe_inv,
          adjugate_fin_two, Complex.exp_neg, e1] <;> ring
    rw [e]; group
  have key : toPSL (U * (seamShift p * Hyperbolic.GoodPants.flip * axisShift b *
      (seamShift q * Hyperbolic.GoodPants.flip * axisShift c) *
      (seamShift r * Hyperbolic.GoodPants.flip * axisShift a))⁻¹ * U⁻¹) = 1 := by
    show toPSL U * (toPSL _)⁻¹ * (toPSL U)⁻¹ = 1
    rw [h]; group
  rw [show U * (seamShift p * Hyperbolic.GoodPants.flip * axisShift b *
      (seamShift q * Hyperbolic.GoodPants.flip * axisShift c) *
      (seamShift r * Hyperbolic.GoodPants.flip * axisShift a))⁻¹ * U⁻¹ =
      U * (axisShift a)⁻¹ * U⁻¹ * (U * (seamShift r * Hyperbolic.GoodPants.flip)⁻¹ * U⁻¹) *
      (U * (axisShift c)⁻¹ * U⁻¹) * (U * (seamShift q * Hyperbolic.GoodPants.flip)⁻¹ * U⁻¹) *
      (U * (axisShift b)⁻¹ * U⁻¹) * (U * (seamShift p * Hyperbolic.GoodPants.flip)⁻¹ * U⁻¹) by
    group] at key
  simp only [toPSL, QuotientGroup.mk_mul] at key hUA hUS
  rw [hUA, hUS, hUA, hUS, hUA, hUS] at key
  simp only [toPSL, QuotientGroup.mk_mul]
  have k2 := congrArg (fun k => (toPSL (axisShift a))⁻¹ * k * toPSL (axisShift a)) key
  simp only [toPSL, mul_one, inv_mul_cancel] at k2
  rw [← k2]
  group

/-- The hexagons of the pants close up: the condition that the model group needs. -/
def ClosesUp : Prop :=
  ∀ s, toPSL (S.seamMatrix s * axisShift (S.halfLength (S.rot s)) *
    (S.seamMatrix (S.rot s) * axisShift (S.halfLength (S.rot (S.rot s)))) *
    (S.seamMatrix (S.rot (S.rot s)) * axisShift (S.halfLength s))) = 1

variable {R}

/-- Three seams and three half cuffs close up. -/
theorem across_mul_half_cube (hR : R ≠ 0) (hhex : S.ClosesUp) :
    (S.across R * S.half R) ^ 3 = 1 := by
  have hsymm : ∀ s, S.rot.symm s = S.rot (S.rot s) := fun s => by
    rw [Equiv.symm_apply_eq, S.rot_rot_rot]
  have hf : ∀ s, (S.across R * S.half R).change (s, false) =
      toPSL (S.seamMatrix s * axisShift (S.halfLength (S.rot s))) := fun s => rfl
  have ht : ∀ s, (S.across R * S.half R).change (s, true) =
      toPSL (S.seamMatrix (S.rot.symm s) * axisShift (S.halfLength (S.rot.symm s))) := fun s => rfl
  have nf : ∀ s, (S.across R * S.half R).next (s, false) = (S.rot s, false) := fun s => rfl
  have nt : ∀ s, (S.across R * S.half R).next (s, true) = (S.rot.symm s, true) := fun s => rfl
  refine Moves.ext ?_ (fun x => ?_) fun x => ?_
  · show (toPSL (seamMove R) * toPSL (NearlyFuchsian.realTranslation R)) ^ 3 = 1
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, hexagon_cube hR]; rfl
  · obtain ⟨t, hdef⟩ : ∃ t, S.across R * S.half R = t := ⟨_, rfl⟩
    rw [hdef] at hf ht nf nt ⊢
    rw [pow_three', Moves.change_mul, Moves.change_mul, Moves.next_mul, Moves.change_one]
    rcases x with ⟨s, _ | _⟩
    · simp only [hf, nf]
      simp only [← QuotientGroup.mk_mul, S.rot_rot_rot]
      exact hhex s
    · simp only [ht, nt]
      simp only [hsymm, S.rot_rot_rot, ← QuotientGroup.mk_mul, seamMatrix]
      have h := hhex s
      simp only [seamMatrix, S.rot_rot_rot] at h
      exact triple_reverse h
  · obtain ⟨t, hdef⟩ : ∃ t, S.across R * S.half R = t := ⟨_, rfl⟩
    rw [hdef] at nf nt ⊢
    rw [pow_three', Moves.next_mul, Moves.next_mul]
    rcases x with ⟨s, _ | _⟩
    · simp only [nf, S.rot_rot_rot, Moves.next_one]
    · simp only [nt]
      simp only [hsymm, S.rot_rot_rot, Moves.next_one]

variable (R)

/-- The side part of a normal form. -/
def sidePart : Bool → Moves S.Foot
  | true => S.glue
  | false => 1

/-- The element of a word. -/
def wordElement : List (ℤ × Bool) → Moves S.Foot
  | [] => 1
  | p :: l => S.across R * (S.half R ^ p.1 * S.sidePart p.2) * wordElement l

/-- The element of a power of the half cuff, a side and a word. -/
def normalForm (m : ℤ) (a : Bool) (l : List (ℤ × Bool)) : Moves S.Foot :=
  S.half R ^ m * S.sidePart a * S.wordElement R l

/-- Words concatenate. -/
theorem wordElement_append (l l' : List (ℤ × Bool)) :
    S.wordElement R (l ++ l') = S.wordElement R l * S.wordElement R l' := by
  induction l with
  | nil => simp [wordElement]
  | cons p l ih => simp [wordElement, ih, mul_assoc]

/-- Sides compose. -/
theorem sidePart_mul (a b : Bool) : S.sidePart a * S.sidePart b = S.sidePart (xor a b) := by
  cases a <;> cases b <;> simp [sidePart, glue_mul_glue]

/-- A side passes a power of the half cuff, reversing it after a crossing. -/
theorem sidePart_mul_zpow (a : Bool) (k : ℤ) :
    S.sidePart a * S.half R ^ k = S.half R ^ (cond a (-k) k) * S.sidePart a := by
  cases a with
  | false => simp [sidePart]
  | true =>
    have h : SemiconjBy S.glue (S.half R) (S.half R)⁻¹ := S.glue_mul_half R
    simpa [sidePart, inv_zpow', SemiconjBy] using h.zpow_right k

/-- A power of the half cuff and a side are absorbed by the last step. -/
theorem exists_normalForm_mul (m : ℤ) (a : Bool) (l : List (ℤ × Bool)) (k : ℤ) (e : Bool) :
    ∃ m' a' l', l'.length = l.length ∧
      S.normalForm R m a l * (S.half R ^ k * S.sidePart e) = S.normalForm R m' a' l' := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l₀, ⟨n, b⟩, rfl⟩
  · refine ⟨m + cond a (-k) k, xor a e, [], rfl, ?_⟩
    simp only [normalForm, wordElement, mul_one]
    rw [mul_assoc (S.half R ^ m), ← mul_assoc (S.sidePart a), sidePart_mul_zpow,
      mul_assoc (S.half R ^ _), sidePart_mul, ← mul_assoc, ← _root_.zpow_add]
  · refine ⟨m, a, l₀.concat (n + cond b (-k) k, xor b e), by simp, ?_⟩
    have key : S.half R ^ n * S.sidePart b * (S.half R ^ k * S.sidePart e) =
        S.half R ^ (n + cond b (-k) k) * S.sidePart (xor b e) := by
      rw [mul_assoc, ← mul_assoc (S.sidePart b), sidePart_mul_zpow, mul_assoc (S.half R ^ _),
        sidePart_mul, ← mul_assoc, ← _root_.zpow_add]
    simp only [normalForm, List.concat_eq_append, wordElement_append, wordElement, mul_one,
      mul_assoc] at key ⊢
    rw [key]

/-- Every element of the model group has a normal form, perhaps not reduced. -/
theorem exists_normalForm {δ : Moves S.Foot} (hδ : δ ∈ S.modelGroup R) :
    ∃ m a l, δ = S.normalForm R m a l := by
  have hs : ∀ {γ : Moves S.Foot}, (∃ m a l, γ = S.normalForm R m a l) →
      ∃ m a l, γ * S.across R = S.normalForm R m a l := by
    rintro _ ⟨m, a, l, rfl⟩
    exact ⟨m, a, l ++ [(0, false)], by
      simp [normalForm, wordElement_append, wordElement, sidePart, mul_assoc]⟩
  have hk : ∀ {γ : Moves S.Foot}, (∃ m a l, γ = S.normalForm R m a l) → ∀ (k : ℤ) (e : Bool),
      ∃ m a l, γ * (S.half R ^ k * S.sidePart e) = S.normalForm R m a l := by
    rintro _ ⟨m, a, l, rfl⟩ k e
    obtain ⟨m', a', l', -, h⟩ := S.exists_normalForm_mul R m a l k e
    exact ⟨m', a', l', h⟩
  induction hδ using Subgroup.closure_induction_right with
  | one => exact ⟨0, false, [], by simp [normalForm, wordElement, sidePart]⟩
  | mul_right x _ y hy ih =>
    rcases hy with rfl | rfl | rfl
    · simpa [sidePart] using hk ih 1 false
    · exact hs ih
    · simpa [sidePart] using hk ih 0 true
  | mul_inv_cancel x _ y hy ih =>
    rcases hy with rfl | rfl | rfl
    · simpa [sidePart] using hk ih (-1) false
    · rw [inv_eq_of_mul_eq_one_right (S.across_mul_across R)]; exact hs ih
    · rw [inv_eq_of_mul_eq_one_right S.glue_mul_glue]; simpa [sidePart] using hk ih 0 true

/-- A word that is not reduced has a step that stays on its side and goes at most one half cuff. -/
theorem exists_split_of_not_isReducedWord : ∀ {l : List (ℤ × Bool)}, ¬ IsReducedWord l →
    ∃ l₁ n q l₂, l = l₁ ++ (n, false) :: q :: l₂ ∧ |n| ≤ 1
  | [], h => absurd trivial h
  | [_], h => absurd trivial h
  | (n, a) :: q :: l, h => by
    by_cases hp : a = true ∨ 2 ≤ |n|
    · obtain ⟨l₁, n', q', l₂, he, hn⟩ :=
        exists_split_of_not_isReducedWord (l := q :: l) fun h' => h ⟨hp, h'⟩
      exact ⟨(n, a) :: l₁, n', q', l₂, by rw [he, List.cons_append], hn⟩
    · simp only [not_or, Bool.not_eq_true, not_le] at hp
      obtain ⟨rfl, hn⟩ := hp
      exact ⟨[], n, q, l, rfl, by omega⟩

variable {R}

/-- Two seams one half cuff apart are one seam. -/
theorem across_half_across (hR : R ≠ 0) (hhex : S.ClosesUp) {n : ℤ} (hn : |n| = 1) :
    S.across R * S.half R ^ n * S.across R = S.half R ^ (-n) * S.across R * S.half R ^ (-n) := by
  have hc := S.across_mul_half_cube hR hhex
  rw [pow_three] at hc
  set s := S.across R
  set h := S.half R
  have hs : s⁻¹ = s := inv_eq_of_mul_eq_one_right (S.across_mul_across R)
  have e1 : s * h * s = h⁻¹ * s * h⁻¹ := by
    have : s * h * s * (h * s * h) = 1 := by rw [← hc]; group
    rw [eq_inv_of_mul_eq_one_left this, _root_.mul_inv_rev, _root_.mul_inv_rev, hs, mul_assoc]
  rcases abs_eq (zero_le_one' ℤ) |>.1 hn with rfl | rfl
  · simpa using e1
  · have := congrArg Inv.inv e1
    simpa [_root_.mul_inv_rev, hs, mul_assoc] using this

/-- Every element of the model group is a power of the half cuff, a side and a reduced word. -/
theorem exists_reduced (hR : R ≠ 0) (hhex : S.ClosesUp) {δ : Moves S.Foot}
    (hδ : δ ∈ S.modelGroup R) : ∃ m a l, IsReducedWord l ∧ δ = S.normalForm R m a l := by
  classical
  obtain ⟨m, a, l, rfl⟩ := S.exists_normalForm R hδ
  induction hk : l.length using Nat.strong_induction_on generalizing m a l with
  | _ k ih =>
    by_cases hl : IsReducedWord l
    · exact ⟨m, a, l, hl, rfl⟩
    obtain ⟨l₁, n, ⟨n', b⟩, l₂, rfl, hn⟩ := exists_split_of_not_isReducedWord hl
    have e : S.normalForm R m a (l₁ ++ (n, false) :: (n', b) :: l₂) =
        S.normalForm R m a l₁ * (S.across R * S.half R ^ n * S.across R *
          (S.half R ^ n' * S.sidePart b)) * S.wordElement R l₂ := by
      simp [normalForm, wordElement_append, wordElement, sidePart, mul_assoc]
    simp only [List.length_append, List.length_cons] at hk
    rcases eq_or_ne n 0 with rfl | hn0
    · obtain ⟨m₁, a₁, l₁', hlen, h₁⟩ := S.exists_normalForm_mul R m a l₁ n' b
      have hrep : S.normalForm R m a (l₁ ++ (0, false) :: (n', b) :: l₂) =
          S.normalForm R m₁ a₁ (l₁' ++ l₂) := by
        rw [e, zpow_zero, mul_one, across_mul_across, one_mul, h₁]
        simp [normalForm, wordElement_append, mul_assoc]
      obtain ⟨m', a', l', hl', h'⟩ := ih (l₁' ++ l₂).length
        (by simp [hlen]; omega) m₁ a₁ (l₁' ++ l₂) (hrep ▸ hδ) rfl
      exact ⟨m', a', l', hl', hrep.trans h'⟩
    · have hn1 : |n| = 1 := le_antisymm hn (Int.one_le_abs hn0)
      obtain ⟨m₁, a₁, l₁', hlen, h₁⟩ := S.exists_normalForm_mul R m a l₁ (-n) false
      rw [show S.sidePart false = 1 from rfl, mul_one] at h₁
      have hrep : S.normalForm R m a (l₁ ++ (n, false) :: (n', b) :: l₂) =
          S.normalForm R m₁ a₁ (l₁' ++ (-n + n', b) :: l₂) := by
        rw [e, S.across_half_across hR hhex hn1]
        calc _ = S.normalForm R m a l₁ * S.half R ^ (-n) *
              (S.across R * (S.half R ^ (-n + n') * S.sidePart b)) * S.wordElement R l₂ := by
              rw [_root_.zpow_add]; simp only [mul_assoc]
          _ = _ := by rw [h₁]; simp [normalForm, wordElement_append, wordElement, mul_assoc]
      obtain ⟨m', a', l', hl', h'⟩ := ih (l₁' ++ (-n + n', b) :: l₂).length
        (by simp [hlen]; omega) m₁ a₁ (l₁' ++ (-n + n', b) :: l₂) (hrep ▸ hδ) rfl
      exact ⟨m', a', l', hl', hrep.trans h'⟩

/-- The frame at a foot. -/
def footFrame (x : S.Foot) : SL(2, ℂ) :=
  if x.2 then S.frame x.1 * axisShift (-S.halfLength x.1) else S.frame x.1

/-- The frame of the other foot, moved, returns modulo `Γ`. -/
theorem footFrame_half (x : S.Foot) :
    S.footFrame (x.1, !x.2) * (S.footFrame x * axisShift (S.halfLength x.1))⁻¹ ∈ Γ := by
  rcases x with ⟨s, _ | _⟩
  · have h := Γ.inv_mem (S.cuff_mem s)
    simp only [footFrame, Bool.not_false, if_true, Bool.false_eq_true, if_false]
    convert h using 1
    rw [two_mul, axisShift_add, show axisShift (-S.halfLength s) = (axisShift (S.halfLength s))⁻¹
      from eq_inv_of_mul_eq_one_left (by rw [← axisShift_add, neg_add_cancel, axisShift_zero])]
    group
  · simp [footFrame, mul_assoc, ← axisShift_add, axisShift_zero]

/-- The frame across a seam. -/
theorem footFrame_across (x : S.Foot) :
    S.footFrame (S.seamPerm x) * (S.footFrame x * S.seamChange x)⁻¹ ∈ Γ := by
  have hinv : ∀ z, axisShift (-z) = (axisShift z)⁻¹ := fun z =>
    eq_inv_of_mul_eq_one_left (by rw [← axisShift_add, neg_add_cancel, axisShift_zero])
  have key : ∀ s, S.frame (S.rot s) * axisShift (-S.halfLength (S.rot s)) *
      (S.frame s * S.seamMatrix s)⁻¹ ∈ Γ := fun s => by
    convert S.rot_mem s using 1
    rw [hinv, seamMatrix]
    group
  rcases x with ⟨s, _ | _⟩
  · exact key s
  · obtain ⟨t, rfl⟩ : ∃ t, S.rot t = s := ⟨_, Equiv.apply_symm_apply _ _⟩
    show S.frame (S.rot.symm (S.rot t)) * (S.frame (S.rot t) *
      axisShift (-S.halfLength (S.rot t)) * S.seamMatrix (S.rot.symm (S.rot t)))⁻¹ ∈ Γ
    rw [Equiv.symm_apply_apply]
    have e : (S.seamMatrix t)⁻¹ = -S.seamMatrix t :=
      inv_eq_of_mul_eq_one_right (by rw [mul_neg, seamMatrix, seamShift_flip_sq, neg_neg])
    convert Γ.mul_mem (S.neg_one_mem t) (Γ.inv_mem (key t)) using 1
    rw [neg_one_mul]
    generalize S.frame t = f, S.frame (S.rot t) = g, axisShift (-S.halfLength (S.rot t)) = A,
      S.seamMatrix t = Sm at e ⊢
    rw [show f * (g * A * Sm)⁻¹ = f * Sm⁻¹ * (A⁻¹ * g⁻¹) by group,
      show (g * A * (f * Sm)⁻¹)⁻¹ = f * Sm * (A⁻¹ * g⁻¹) by group, e, mul_neg, neg_mul]

/-- The frame across a cuff. -/
theorem footFrame_glue (x : S.Foot) :
    S.footFrame (S.pair x.1, x.2) * (S.footFrame x * S.pairChange x)⁻¹ ∈ Γ := by
  rcases x with ⟨s, _ | _⟩
  · simp only [footFrame, pairChange, Bool.false_eq_true, if_false]
    rw [← mul_assoc (S.frame s)]
    exact S.pair_mem s
  · have hinv : ∀ z, axisShift (-z) = (axisShift z)⁻¹ := fun z =>
      eq_inv_of_mul_eq_one_left (by rw [← axisShift_add, neg_add_cancel, axisShift_zero])
    have h := Γ.mul_mem (Γ.inv_mem (S.cuff_mem (S.pair s))) (S.pair_mem s)
    rw [S.halfLength_pair] at h
    simp only [footFrame, pairChange, if_true]
    have e : axisShift (-S.halfLength s) * (axisShift (S.shear s) * Hyperbolic.GoodPants.flip) =
        axisShift (S.shear s) * Hyperbolic.GoodPants.flip * axisShift (S.halfLength s) := by
      rw [mul_assoc (axisShift (S.shear s)), flip_mul_axisShift, ← mul_assoc, ← mul_assoc,
        ← axisShift_add, ← axisShift_add, add_comm]
    rw [S.halfLength_pair, mul_assoc (S.frame s), e]
    rw [two_mul, axisShift_add, mul_assoc (S.frame s) (axisShift (S.shear s))] at h
    rw [hinv]
    generalize S.frame (S.pair s) = f, S.frame s = g, axisShift (S.halfLength s) = A,
      axisShift (S.shear s) * Hyperbolic.GoodPants.flip = B at h ⊢
    convert h using 1
    group

variable (R) in
/-- The frames follow the model group modulo `Γ`. -/
theorem frame_mul_inv_mem {δ : Moves S.Foot} (hδ : δ ∈ S.modelGroup R) (x : S.Foot)
    {M : SL(2, ℂ)} (hM : toPSL M = δ.change x) :
    S.footFrame (δ.next x) * (S.footFrame x * M)⁻¹ ∈ Γ := by
  have sign : ∀ {F G N N' : SL(2, ℂ)}, toPSL N = toPSL N' → F * (G * N')⁻¹ ∈ Γ →
      F * (G * N)⁻¹ ∈ Γ := fun {F G N N'} h hm => by
    rcases toPSL_eq_iff.1 h with rfl | rfl
    · exact hm
    · convert Γ.mul_mem (S.neg_one_mem x.1) hm using 1
      rw [mul_neg, inv_neg, mul_neg, neg_one_mul]
  induction hδ using Subgroup.closure_induction generalizing x M with
  | mem y hy =>
    rcases hy with rfl | rfl | rfl
    · exact sign hM (S.footFrame_half x)
    · exact sign hM (S.footFrame_across x)
    · exact sign hM (S.footFrame_glue x)
  | one => exact sign (N' := 1) (by simpa using hM) (by simp)
  | mul y z _ _ ihy ihz =>
    obtain ⟨N, hN⟩ := QuotientGroup.mk_surjective (y.change x)
    obtain ⟨N', hN'⟩ := QuotientGroup.mk_surjective (z.change (y.next x))
    refine sign (N' := N * N') (by rw [hM, Moves.change_mul, ← hN, ← hN']; rfl) ?_
    rw [Moves.next_mul]
    convert Γ.mul_mem (ihz (y.next x) hN') (ihy x hN) using 1
    group
  | inv y _ ihy =>
    obtain ⟨N, hN⟩ := QuotientGroup.mk_surjective (y.change (y⁻¹.next x))
    have hx : y.next (y⁻¹.next x) = x := by rw [← Moves.next_mul, inv_mul_cancel, Moves.next_one]
    have hc : toPSL M * toPSL N = 1 := by
      rw [hM, toPSL, hN, ← Moves.change_mul, inv_mul_cancel, Moves.change_one]
    refine sign (N' := N⁻¹) (eq_inv_of_mul_eq_one_left hc) ?_
    convert Γ.inv_mem (ihy (y⁻¹.next x) hN) using 1
    rw [hx]
    group

end GluedPants

end SurfaceSubgroups
