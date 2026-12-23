import Canon.Lemmas.Supergeometry.Fock.Pieces

/-!
# The Fock space of a disjoint union

## Main definitions

* `Fock.Iso.union U`: the product of Fock spaces that belongs to a disjoint union.
-/

open Module Function

noncomputable section

universe u

namespace Fock

open Pieces

attribute [local instance] sumNeg

section Commute

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {z : ExteriorAlgebra ℝ V}

theorem mul_comm_of_even (hz : CliffordAlgebra.involute z = z) (w : ExteriorAlgebra ℝ V) :
    z * w = w * z := by
  induction w using induction with
  | one => rw [mul_one, one_mul]
  | smul r x hx => rw [mul_smul_comm, smul_mul_assoc, hx]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | ι_mul v x hx =>
    have h := ι_mul_comm v z
    rw [hz] at h
    rw [← mul_assoc, ← h, mul_assoc, hx, mul_assoc]

theorem mul_comm_of_odd (hz : CliffordAlgebra.involute z = -z) (w : ExteriorAlgebra ℝ V) :
    z * w = CliffordAlgebra.involute w * z := by
  induction w using induction with
  | one => rw [mul_one, map_one, one_mul]
  | smul r x hx => rw [mul_smul_comm, map_smul, smul_mul_assoc, hx]
  | add x y hx hy => rw [mul_add, map_add, add_mul, hx, hy]
  | ι_mul v x hx =>
    have h := ι_mul_comm v z
    rw [hz, neg_mul, eq_comm, neg_eq_iff_eq_neg] at h
    rw [← mul_assoc, h, neg_mul, mul_assoc, hx, map_mul, involute_ι, neg_mul, neg_mul, mul_assoc]

theorem mul_comm_of_involute {w : ExteriorAlgebra ℝ V} {p q : ℕ}
    (hz : CliffordAlgebra.involute z = (-1 : ℝ) ^ p • z)
    (hw : CliffordAlgebra.involute w = (-1 : ℝ) ^ q • w) :
    z * w = (-1 : ℝ) ^ (p * q) • (w * z) := by
  rcases Nat.even_or_odd p with hp | hp
  · rw [pow_mul, hp.neg_one_pow, one_pow, one_smul]
    exact mul_comm_of_even (by rw [hz, hp.neg_one_pow, one_smul]) w
  · rw [pow_mul, hp.neg_one_pow, ← smul_mul_assoc, ← hw]
    exact mul_comm_of_odd (by rw [hz, hp.neg_one_pow, neg_one_smul]) w

end Commute

theorem involute_push {X Y : Type*} [InvolutiveNeg X] [InvolutiveNeg Y] {f : X → Y}
    (hf : ∀ x, f (-x) = -f x) {z : ExteriorAlgebra ℝ (Chain X)} {p : ℕ}
    (hz : CliffordAlgebra.involute z = (-1 : ℝ) ^ p • z) :
    CliffordAlgebra.involute (push f hf z) = (-1 : ℝ) ^ p • push f hf z := by
  rw [involute_map, hz, map_smul]

variable {A A' B B' C C' D E F : Pieces.{u}}

namespace Iso

/-- The map of the pieces of the first summand. -/
def left (U : Iso (A.sum B) C) (x : A.Piece) : C.Piece := U.onPiece (inl x)

/-- The map of the pieces of the second summand. -/
def right (U : Iso (A.sum B) C) (x : B.Piece) : C.Piece := U.onPiece (inr x)

theorem left_neg (U : Iso (A.sum B) C) (x : A.Piece) : U.left (-x) = -U.left x :=
  U.piece_neg (inl x)

theorem right_neg (U : Iso (A.sum B) C) (x : B.Piece) : U.right (-x) = -U.right x :=
  U.piece_neg (inr x)

/-- The product of Fock spaces that belongs to a disjoint union. -/
def union (U : Iso (A.sum B) C) : A.Space →ₗ[ℝ] B.Space →ₗ[ℝ] C.Space :=
  mul.compr₂ U.map

theorem union_toSpace (U : Iso (A.sum B) C) (z : ExteriorAlgebra ℝ (Chain A.Piece))
    (w : ExteriorAlgebra ℝ (Chain B.Piece)) : U.union (A.toSpace z) (B.toSpace w) =
      C.toSpace (push U.left U.left_neg z * push U.right U.right_neg w) :=
  congrArg C.toSpace ((map_mul (ExteriorAlgebra.map U.onChain) _ _).trans
    (congrArg₂ (· * ·) (push_push _ _ _ (fun _ => rfl) z) (push_push _ _ _ (fun _ => rfl) w)))

theorem one_union {U : Iso (A.sum B) C} {f : Iso B C} (h : ∀ x, U.right x = f.onPiece x)
    (w : B.Space) : U.union (A.toSpace 1) w = f.map w := by
  obtain ⟨w, rfl⟩ := B.toSpace_surjective w
  rw [union_toSpace, _root_.map_one, one_mul, map_mk, push_congr h]

theorem bijective_union (U : Iso (A.sum B) C) : Bijective (TensorProduct.lift U.union) := by
  have : TensorProduct.lift U.union = U.map ∘ₗ TensorProduct.lift mul :=
    TensorProduct.ext' fun _ _ => rfl
  rw [this, LinearMap.coe_comp]
  exact U.bijective_map.comp (isSum A B).bijective_lift_mul

theorem parity_union (U : Iso (A.sum B) C) (z : A.Space) (w : B.Space) :
    C.parity (U.union z w) = U.union (A.parity z) (B.parity w) := by
  obtain ⟨z, rfl⟩ := A.toSpace_surjective z
  obtain ⟨w, rfl⟩ := B.toSpace_surjective w
  rw [union_toSpace, Space.parity_mk, Space.parity_mk, Space.parity_mk, union_toSpace, map_mul,
    involute_map, involute_map]

/-- Isomorphisms commute with the product. -/
theorem map_union {U : Iso (A.sum B) C} {U' : Iso (A'.sum B') C'} {e : Iso A A'} {f : Iso B B'}
    {g : Iso C C'} (h : ∀ x, g.onPiece (U.left x) = U'.left (e.onPiece x))
    (h' : ∀ x, g.onPiece (U.right x) = U'.right (f.onPiece x)) (z : A.Space)
    (w : B.Space) : g.map (U.union z w) = U'.union (e.map z) (f.map w) := by
  obtain ⟨z, rfl⟩ := A.toSpace_surjective z
  obtain ⟨w, rfl⟩ := B.toSpace_surjective w
  have hl (x) : U'.left (e.onPiece (-x)) = -U'.left (e.onPiece x) := by rw [e.piece_neg, left_neg]
  have hr (x) : U'.right (f.onPiece (-x)) = -U'.right (f.onPiece x) := by
    rw [f.piece_neg, right_neg]
  rw [union_toSpace, map_mk, map_mk, map_mk, union_toSpace, map_mul, push_push _ _ hl h,
    push_push _ _ hr h', push_push _ _ hl fun _ => rfl, push_push _ _ hr fun _ => rfl]

theorem union_comm {U : Iso (A.sum B) C} {V : Iso (B.sum A) C} (h : ∀ x, U.left x = V.right x)
    (h' : ∀ x, U.right x = V.left x) {z : A.Space} {w : B.Space} {p q : ℕ}
    (hz : A.parity z = (-1 : ℤ) ^ p • z) (hw : B.parity w = (-1 : ℤ) ^ q • w) :
    U.union z w = (-1 : ℤ) ^ (p * q) • V.union w z := by
  obtain ⟨z, rfl, hz'⟩ := exists_homogeneous hz
  obtain ⟨w, rfl, hw'⟩ := exists_homogeneous hw
  rw [union_toSpace, union_toSpace, neg_one_pow_zsmul, ← map_smul, mul_comm_of_involute
    (involute_push _ hz') (involute_push _ hw'), push_congr h, push_congr h']

theorem union_assoc {AB BC : Pieces.{u}} {U : Iso (A.sum B) AB} {V : Iso (AB.sum C) D}
    {U' : Iso (B.sum C) BC} {V' : Iso (A.sum BC) D} (h₁ : ∀ x, V.left (U.left x) = V'.left x)
    (h₂ : ∀ x, V.left (U.right x) = V'.right (U'.left x))
    (h₃ : ∀ x, V.right x = V'.right (U'.right x)) (z : A.Space) (w : B.Space) (t : C.Space) :
    V.union (U.union z w) t = V'.union z (U'.union w t) := by
  obtain ⟨z, rfl⟩ := A.toSpace_surjective z
  obtain ⟨w, rfl⟩ := B.toSpace_surjective w
  obtain ⟨t, rfl⟩ := C.toSpace_surjective t
  have h (x) : V'.right (U'.left (-x)) = -V'.right (U'.left x) := by rw [left_neg, right_neg]
  rw [union_toSpace, union_toSpace, union_toSpace, union_toSpace, map_mul (push V.left _),
    map_mul (push V'.right _), push_push _ _ V'.left_neg h₁, push_push _ _ h h₂,
    push_push _ _ h fun _ => rfl, push_push _ _ V.right_neg fun x => (h₃ x).symm, mul_assoc]

/-- The middle factors of a product of four are exchanged. -/
theorem union_union {AB CD AC BD : Pieces.{u}} {U₁ : Iso (A.sum B) AB} {U₂ : Iso (C.sum D) CD}
    {U : Iso (AB.sum CD) E} {V₁ : Iso (A.sum C) AC} {V₂ : Iso (B.sum D) BD} {V : Iso (AC.sum BD) E}
    (ha : ∀ x, U.left (U₁.left x) = V.left (V₁.left x))
    (hb : ∀ x, U.left (U₁.right x) = V.right (V₂.left x))
    (hc : ∀ x, U.right (U₂.left x) = V.left (V₁.right x))
    (hd : ∀ x, U.right (U₂.right x) = V.right (V₂.right x)) (a : A.Space) {b : B.Space}
    {c : C.Space} (d : D.Space) {p q : ℕ} (hb₀ : B.parity b = (-1 : ℤ) ^ p • b)
    (hc₀ : C.parity c = (-1 : ℤ) ^ q • c) : U.union (U₁.union a b) (U₂.union c d) =
      (-1 : ℤ) ^ (p * q) • V.union (V₁.union a c) (V₂.union b d) := by
  obtain ⟨a, rfl⟩ := A.toSpace_surjective a
  obtain ⟨d, rfl⟩ := D.toSpace_surjective d
  obtain ⟨b, rfl, hb'⟩ := exists_homogeneous hb₀
  obtain ⟨c, rfl, hc'⟩ := exists_homogeneous hc₀
  have na (x) : V.left (V₁.left (-x)) = -V.left (V₁.left x) := by rw [left_neg, left_neg]
  have nb (x) : V.right (V₂.left (-x)) = -V.right (V₂.left x) := by rw [left_neg, right_neg]
  have nc (x) : V.left (V₁.right (-x)) = -V.left (V₁.right x) := by rw [right_neg, left_neg]
  have nd (x) : V.right (V₂.right (-x)) = -V.right (V₂.right x) := by rw [right_neg, right_neg]
  have h := mul_comm_of_involute (involute_push (f := fun x => V.right (V₂.left x)) nb hb')
    (involute_push (f := fun x => V.left (V₁.right x)) nc hc')
  rw [union_toSpace, union_toSpace, union_toSpace, union_toSpace, union_toSpace, union_toSpace,
    map_mul (push U.left _), map_mul (push U.right _), map_mul (push V.left _),
    map_mul (push V.right _), push_push _ _ na ha, push_push _ _ nb hb,
    push_push _ _ nc hc, push_push _ _ nd hd, push_push _ _ na fun _ => rfl,
    push_push _ _ nb fun _ => rfl, push_push _ _ nc fun _ => rfl, push_push _ _ nd fun _ => rfl,
    neg_one_pow_zsmul, ← map_smul, mul_assoc, mul_assoc, ← mul_assoc (push _ nb b), h,
    smul_mul_assoc, mul_smul_comm, mul_assoc]

theorem refl_union (z : A.Space) (w : B.Space) : (refl (A.sum B)).union z w = mul z w :=
  map_eq_self (fun _ => rfl) _

/-- The middle terms of a disjoint union of four are exchanged. -/
def sumSumSumComm (A B C D : Pieces.{u}) :
    Iso ((A.sum B).sum (C.sum D)) ((A.sum C).sum (B.sum D)) where
  onPiece := Equiv.sumSumSumComm _ _ _ _
  onEnd := Equiv.sumSumSumComm _ _ _ _
  piece_neg := by rintro ((x | x) | x | x) <;> rfl
  end_neg := by rintro ((x | x) | x | x) <;> rfl
  bijective_piece := Equiv.bijective _
  bijective_end := Equiv.bijective _
  piece_end := by rintro ((x | x) | x | x) <;> rfl
  sign_end := by rintro ((x | x) | x | x) <;> rfl

/-- The disjoint union is associative. -/
def sumAssoc (A B C : Pieces.{u}) : Iso ((A.sum B).sum C) (A.sum (B.sum C)) where
  onPiece := Equiv.sumAssoc _ _ _
  onEnd := Equiv.sumAssoc _ _ _
  piece_neg := by rintro ((x | x) | x) <;> rfl
  end_neg := by rintro ((x | x) | x) <;> rfl
  bijective_piece := Equiv.bijective _
  bijective_end := Equiv.bijective _
  piece_end := by rintro ((x | x) | x) <;> rfl
  sign_end := by rintro ((x | x) | x) <;> rfl

theorem sumAssoc_map (z : A.Space) (w : B.Space) (t : C.Space) :
    (sumAssoc A B C).map (mul (mul z w) t) = mul z (mul w t) := by
  obtain ⟨z, rfl⟩ := A.toSpace_surjective z
  obtain ⟨w, rfl⟩ := B.toSpace_surjective w
  obtain ⟨t, rfl⟩ := C.toSpace_surjective t
  have h (x : B.Piece) : (inr (inl (-x)) : (A.sum (B.sum C)).Piece) = -inr (inl x) := rfl
  have h' (x : C.Piece) : (inr (inr (-x)) : (A.sum (B.sum C)).Piece) = -inr (inr x) := rfl
  have k (x : A.Piece) : (inl (inl (-x)) : ((A.sum B).sum C).Piece) = -inl (inl x) := rfl
  have k' (x : B.Piece) : (inl (inr (-x)) : ((A.sum B).sum C).Piece) = -inl (inr x) := rfl
  have e (x) : (sumAssoc A B C).onPiece (inl (inl x)) = inl x := rfl
  have e' (x) : (sumAssoc A B C).onPiece (inl (inr x)) = inr (inl x) := rfl
  have e'' (x) : (sumAssoc A B C).onPiece (inr x) = inr (inr x) := rfl
  rw [mul_mk, mul_mk, mul_mk, mul_mk, map_mk, map_mul, map_mul (push inl _),
    map_mul (push (sumAssoc A B C).onPiece _), map_mul (push inr _), push_push _ _ k fun _ => rfl,
    push_push _ _ k' fun _ => rfl, push_push _ _ inl_neg e, push_push _ _ h e',
    push_push _ _ h' e'', push_push _ _ h fun _ => rfl, push_push _ _ h' fun _ => rfl, mul_assoc]

end Iso

end Fock

end
