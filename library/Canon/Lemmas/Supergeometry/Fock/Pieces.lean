import Canon.Lemmas.Supergeometry.Fock.Product
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# The Fock spaces of finite sets of pieces with ends

## Main definitions

* `Fock.Pieces`: finite sets of pieces with ends, with their Fock spaces `Fock.Pieces.Space`.
* `Fock.Iso A B`: the isomorphisms, with their maps `Fock.Iso.map` of Fock spaces.
* `Fock.Pieces.sum A B`: the disjoint union, with the product `Fock.Pieces.mul`.
-/

open Module Function

noncomputable section

universe u

namespace Fock

/-- The involution of a disjoint union. -/
abbrev sumNeg {X Y : Type*} [InvolutiveNeg X] [InvolutiveNeg Y] : InvolutiveNeg (X ⊕ Y) where
  neg := Sum.map Neg.neg Neg.neg
  neg_neg := by rintro (x | x) <;> exact congrArg _ (neg_neg x)

attribute [local instance] sumNeg

/-- A finite set of pieces with ends. -/
structure Pieces where
  /-- The pieces. -/
  Piece : Type u
  /-- The ends. -/
  End : Type u
  [negPiece : InvolutiveNeg Piece]
  [negEnd : InvolutiveNeg End]
  [finitePiece : Finite Piece]
  [finiteEnd : Finite End]
  /-- The piece at an end. -/
  piece : End → Piece
  /-- The signs of the ends. -/
  sign : End → ℝ
  isEnds : IsEnds piece sign

section Push

variable {X Y Z : Type*} [InvolutiveNeg X] [InvolutiveNeg Y] [InvolutiveNeg Z]

/-- The map of exterior algebras that belongs to a map of sets with involutions. -/
abbrev push (f : X → Y) (hf : ∀ x, f (-x) = -f x) :
    ExteriorAlgebra ℝ (Chain X) →ₐ[ℝ] ExteriorAlgebra ℝ (Chain Y) :=
  ExteriorAlgebra.map (Chain.map f hf)

theorem push_push {f : X → Y} (hf : ∀ x, f (-x) = -f x) {g : Y → Z} (hg : ∀ x, g (-x) = -g x)
    {h : X → Z} (hh : ∀ x, h (-x) = -h x) (e : ∀ x, g (f x) = h x)
    (z : ExteriorAlgebra ℝ (Chain X)) : push g hg (push f hf z) = push h hh z := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  refine congrArg (fun k : Chain X →ₗ[ℝ] Chain Z => ExteriorAlgebra.map k z)
    (Chain.hom_ext fun x => ?_)
  rw [LinearMap.comp_apply, Chain.map_of, Chain.map_of, Chain.map_of, e]

theorem push_congr {f g : X → Y} {hf : ∀ x, f (-x) = -f x} {hg : ∀ x, g (-x) = -g x}
    (e : ∀ x, f x = g x) (z : ExteriorAlgebra ℝ (Chain X)) : push f hf z = push g hg z := by
  obtain rfl := funext e
  rfl

theorem push_id {f : X → X} (hf : ∀ x, f (-x) = -f x) (h : ∀ x, f x = x)
    (z : ExteriorAlgebra ℝ (Chain X)) : push f hf z = z := by
  have : Chain.map f hf = .id := Chain.hom_ext fun x => by rw [Chain.map_of, h]; rfl
  rw [push, this, ExteriorAlgebra.map_id, AlgHom.id_apply]

theorem push_neg {f : X → X} (hf : ∀ x, f (-x) = -f x) (h : ∀ x, f x = -x)
    (z : ExteriorAlgebra ℝ (Chain X)) : push f hf z = CliffordAlgebra.involute z := by
  have h : Chain.map f hf = -.id := Chain.hom_ext fun x => by
    rw [Chain.map_of, h, Chain.of_neg]
    rfl
  induction z using induction with
  | one => rw [map_one, map_one]
  | smul r x hx => rw [map_smul, map_smul, hx]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | ι_mul v x hx =>
    rw [map_mul, map_mul, hx, involute_ι, ExteriorAlgebra.map_apply_ι, h, LinearMap.neg_apply,
      LinearMap.id_apply, map_neg]

end Push

namespace Pieces

variable {A B : Pieces.{u}}

instance (A : Pieces.{u}) : InvolutiveNeg A.Piece := A.negPiece
instance (A : Pieces.{u}) : InvolutiveNeg A.End := A.negEnd
instance (A : Pieces.{u}) : Finite A.Piece := A.finitePiece
instance (A : Pieces.{u}) : Finite A.End := A.finiteEnd

/-- The Fock space. -/
abbrev Space (A : Pieces.{u}) : Type u := Fock.Space A.piece

/-- The class of an element of the exterior algebra. -/
abbrev toSpace (A : Pieces.{u}) : ExteriorAlgebra ℝ (Chain A.Piece) →ₗ[ℝ] A.Space :=
  Fock.Space.mk A.piece

theorem toSpace_surjective (A : Pieces.{u}) : Surjective A.toSpace := Submodule.mkQ_surjective _

instance (A : Pieces.{u}) : Module.Finite ℝ A.Space :=
  have : Module.Finite ℝ (ExteriorAlgebra ℝ (Chain A.Piece)) :=
    .of_basis (finBasis ℝ (Chain A.Piece)).ExteriorAlgebra
  inferInstance

/-- The Fock space of the empty set is the line of numbers. -/
theorem existsUnique_smul_one (A : Pieces.{u}) [IsEmpty A.Piece] (z : A.Space) :
    ∃! c : ℝ, c • A.toSpace 1 = z := by
  obtain ⟨z, rfl⟩ := A.toSpace_surjective z
  have hC (v : Chain A.Piece) : v = 0 :=
    LinearMap.congr_fun (Chain.hom_ext (f := .id) (g := 0) fun x => isEmptyElim x) v
  have hz : ∃ c : ℝ, c • (1 : ExteriorAlgebra ℝ (Chain A.Piece)) = z := by
    induction z using induction with
    | one => exact ⟨1, one_smul _ _⟩
    | smul r x hx =>
      obtain ⟨c, rfl⟩ := hx
      exact ⟨r * c, mul_smul _ _ _⟩
    | add x y hx hy =>
      obtain ⟨c, rfl⟩ := hx
      obtain ⟨d, rfl⟩ := hy
      exact ⟨c + d, add_smul _ _ _⟩
    | ι_mul v x hx => exact ⟨0, by rw [hC v, map_zero, zero_mul, zero_smul]⟩
  obtain ⟨c, rfl⟩ := hz
  refine ⟨c, (map_smul _ _ _).symm, fun d hd => ?_⟩
  have hr : relations (functionals (vanishing A.piece)) ≤ ⊥ := relations_le (by
    rintro _ ⟨u, -, rfl⟩ x
    have hu : u = 0 := LinearMap.ext fun v => by rw [hC v, map_zero, map_zero]
    rw [hu, map_zero, map_zero, LinearMap.zero_apply]
    exact zero_mem _)
  have hd' : A.toSpace ((d - c) • 1) = 0 := by
    rw [sub_smul, map_sub, sub_eq_zero, ← hd, map_smul]
  have h : (d - c) • (1 : ExteriorAlgebra ℝ (Chain A.Piece)) = 0 :=
    (Submodule.mem_bot ℝ).1 (hr ((Submodule.Quotient.mk_eq_zero _).1 hd'))
  exact sub_eq_zero.1 ((smul_eq_zero_iff_left one_ne_zero).1 h)

/-- The grading involution of the Fock space. -/
abbrev parity (A : Pieces.{u}) : A.Space →ₗ[ℝ] A.Space := Fock.Space.parity A.piece

theorem neg_one_pow_zsmul {V : Type*} [AddCommGroup V] [Module ℝ V] (p : ℕ) (v : V) :
    (-1 : ℤ) ^ p • v = (-1 : ℝ) ^ p • v :=
  (Int.cast_smul_eq_zsmul ℝ _ _).symm.trans (by push_cast; rfl)

theorem exists_homogeneous {z : A.Space} {p : ℕ} (h : A.parity z = (-1 : ℤ) ^ p • z) :
    ∃ w, A.toSpace w = z ∧ CliffordAlgebra.involute w = (-1 : ℝ) ^ p • w := by
  obtain ⟨w, rfl⟩ := A.toSpace_surjective z
  have hp : (-1 : ℝ) ^ p * (-1) ^ p = 1 := by rw [← pow_add, Even.neg_one_pow ⟨p, rfl⟩]
  have h : A.toSpace (CliffordAlgebra.involute w) = (-1 : ℝ) ^ p • A.toSpace w :=
    h.trans (neg_one_pow_zsmul p _)
  refine ⟨(2⁻¹ : ℝ) • (w + (-1 : ℝ) ^ p • CliffordAlgebra.involute w), ?_, ?_⟩
  · rw [map_smul, map_add, map_smul, h, smul_smul, hp, one_smul, ← two_smul ℝ,
      inv_smul_smul₀ two_ne_zero]
  · rw [map_smul, map_add, map_smul, CliffordAlgebra.involute_involute, smul_comm _ (2⁻¹ : ℝ),
      smul_add ((-1 : ℝ) ^ p), smul_smul ((-1 : ℝ) ^ p), hp, one_smul, add_comm]

/-- The disjoint union. -/
def sum (A B : Pieces.{u}) : Pieces.{u} where
  Piece := A.Piece ⊕ B.Piece
  End := A.End ⊕ B.End
  piece := Sum.map A.piece B.piece
  sign := Sum.elim A.sign B.sign
  isEnds := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro (e | e)
      exacts [congrArg Sum.inl (A.isEnds.map_neg e), congrArg Sum.inr (B.isEnds.map_neg e)]
    · rintro (e | e)
      exacts [A.isEnds.sign_neg e, B.isEnds.sign_neg e]
    · rintro (e | e)
      exacts [A.isEnds.sign_mul_self e, B.isEnds.sign_mul_self e]
    · rintro (e | e) (e' | e') h
      · exact (A.isEnds.eq_or e e' (Sum.inl_injective h)).imp_left (congrArg _)
      · exact (Sum.inl_ne_inr h).elim
      · exact (Sum.inr_ne_inl h).elim
      · exact (B.isEnds.eq_or e e' (Sum.inr_injective h)).imp_left (congrArg _)
    · rintro (e | e)
      · obtain ⟨e', h, h'⟩ := A.isEnds.exists_other e
        exact ⟨.inl e', congrArg Sum.inl h, h'⟩
      · obtain ⟨e', h, h'⟩ := B.isEnds.exists_other e
        exact ⟨.inr e', congrArg Sum.inr h, h'⟩

/-- The inclusion of the first summand. -/
def inl (x : A.Piece) : (A.sum B).Piece := Sum.inl x

/-- The inclusion of the second summand. -/
def inr (x : B.Piece) : (A.sum B).Piece := Sum.inr x

theorem inl_neg (x : A.Piece) : (inl (-x) : (A.sum B).Piece) = -inl x := rfl

theorem inr_neg (x : B.Piece) : (inr (-x) : (A.sum B).Piece) = -inr x := rfl

theorem isSum (A B : Pieces.{u}) : IsSum (X := (A.sum B).Piece) inl inr Sum.inl Sum.inr A.piece
    B.piece (A.sum B).piece where
  left_neg := inl_neg
  right_neg := inr_neg
  bijective := (congrArg Bijective Sum.elim_inl_inr).mpr bijective_id
  left_end _ := rfl
  right_end _ := rfl
  bijective_end := (congrArg Bijective Sum.elim_inl_inr).mpr bijective_id

/-- The product of Fock spaces. -/
def mul : A.Space →ₗ[ℝ] B.Space →ₗ[ℝ] (A.sum B).Space := (isSum A B).mul

theorem mul_mk (z : ExteriorAlgebra ℝ (Chain A.Piece)) (w : ExteriorAlgebra ℝ (Chain B.Piece)) :
    mul (A.toSpace z) (B.toSpace w) =
      (A.sum B).toSpace (push inl inl_neg z * push inr inr_neg w) :=
  rfl

theorem act_inl_mul (e : A.End) (z : A.Space) (w : B.Space) :
    (A.sum B).isEnds.act (.of (.inl e)) (mul z w) = mul (A.isEnds.act (.of e) z) w :=
  (isSum A B).act_left_mul _ _ rfl z w

theorem act_inr_mul (e : B.End) (z : A.Space) (w : B.Space) :
    (A.sum B).isEnds.act (.of (.inr e)) (mul z w) = mul (A.parity z) (B.isEnds.act (.of e) w) :=
  (isSum A B).act_right_mul _ _ rfl z w

end Pieces

open Pieces

variable {A B C D : Pieces.{u}}

/-- An isomorphism of sets of pieces with ends. -/
structure Iso (A B : Pieces.{u}) where
  /-- The map of the pieces. -/
  onPiece : A.Piece → B.Piece
  /-- The map of the ends. -/
  onEnd : A.End → B.End
  piece_neg : ∀ x, onPiece (-x) = -onPiece x
  end_neg : ∀ e, onEnd (-e) = -onEnd e
  bijective_piece : Bijective onPiece
  bijective_end : Bijective onEnd
  piece_end : ∀ e, B.piece (onEnd e) = onPiece (A.piece e)
  sign_end : ∀ e, B.sign (onEnd e) = A.sign e

namespace Iso

/-- The inverse. -/
def symm (f : Iso A B) : Iso B A :=
  let e := Equiv.ofBijective _ f.bijective_piece
  let e' := Equiv.ofBijective _ f.bijective_end
  { onPiece := e.symm
    onEnd := e'.symm
    piece_neg x := e.injective ((e.apply_symm_apply _).trans
      ((congrArg _ (e.apply_symm_apply x)).symm.trans (f.piece_neg _).symm))
    end_neg x := e'.injective ((e'.apply_symm_apply _).trans
      ((congrArg _ (e'.apply_symm_apply x)).symm.trans (f.end_neg _).symm))
    bijective_piece := e.symm.bijective
    bijective_end := e'.symm.bijective
    piece_end x := e.injective ((f.piece_end _).symm.trans
      ((congrArg _ (e'.apply_symm_apply x)).trans (e.apply_symm_apply _).symm))
    sign_end x := (f.sign_end _).symm.trans (congrArg _ (e'.apply_symm_apply x)) }

theorem symm_apply (f : Iso A B) (x : A.Piece) : f.symm.onPiece (f.onPiece x) = x :=
  (Equiv.ofBijective _ f.bijective_piece).symm_apply_apply x

theorem apply_symm (f : Iso A B) (x : B.Piece) : f.onPiece (f.symm.onPiece x) = x :=
  (Equiv.ofBijective _ f.bijective_piece).apply_symm_apply x

variable (f : Iso A B)

/-- The map of chains. -/
abbrev onChain : Chain A.Piece →ₗ[ℝ] Chain B.Piece := Chain.map f.onPiece f.piece_neg

/-- The map of Fock spaces. -/
def map : A.Space →ₗ[ℝ] B.Space :=
  Submodule.mapQ _ _ (ExteriorAlgebra.map f.onChain).toLinearMap (relations_le (by
    rintro _ ⟨u, hu, rfl⟩ z
    have hg (x) : f.symm.onChain (.of (f.onPiece x)) = .of x := by
      rw [Chain.map_of, f.symm_apply]
    have hu' : u ∘ₗ f.symm.onChain ∈ vanishing B.piece := fun e => by
      obtain ⟨e, rfl⟩ := f.bijective_end.2 e
      rw [f.piece_end, LinearMap.comp_apply, hg]
      exact hu e
    have h := map_op f.onChain 0 (u ∘ₗ f.symm.onChain) z
    have h' : f.symm.onChain ∘ₗ f.onChain = .id := Chain.hom_ext fun x => by
      rw [LinearMap.comp_apply, Chain.map_of, hg]
      rfl
    rw [LinearMap.comp_assoc, h', LinearMap.comp_id, map_zero] at h
    exact (congrArg (· ∈ relations _) h).mpr (op_mem (mem_functionals hu') _)))

theorem map_mk (z : ExteriorAlgebra ℝ (Chain A.Piece)) :
    f.map (A.toSpace z) = B.toSpace (push f.onPiece f.piece_neg z) :=
  rfl

theorem map_one : f.map (A.toSpace 1) = B.toSpace 1 :=
  congrArg B.toSpace (_root_.map_one (push f.onPiece f.piece_neg))

theorem map_map {f : Iso A B} {g : Iso B C} {h : Iso A C}
    (e : ∀ x, g.onPiece (f.onPiece x) = h.onPiece x) (z : A.Space) : g.map (f.map z) = h.map z := by
  obtain ⟨z, rfl⟩ := A.toSpace_surjective z
  exact congrArg C.toSpace (push_push _ _ _ e z)

theorem map_eq_self {f : Iso A A} (h : ∀ x, f.onPiece x = x) (z : A.Space) : f.map z = z := by
  obtain ⟨z, rfl⟩ := A.toSpace_surjective z
  exact congrArg A.toSpace (push_id _ h z)

theorem map_eq_parity {f : Iso A A} (h : ∀ x, f.onPiece x = -x) (z : A.Space) :
    f.map z = A.parity z := by
  obtain ⟨z, rfl⟩ := A.toSpace_surjective z
  exact congrArg A.toSpace (push_neg _ h z)

theorem map_congr {f g : Iso A B} (h : f.onPiece = g.onPiece) : f.map = g.map :=
  Submodule.linearMap_qext _ (LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, map_mk, map_mk]
    simp only [h])

/-- The identity. -/
def refl (A : Pieces.{u}) : Iso A A where
  onPiece := id
  onEnd := id
  piece_neg _ := rfl
  end_neg _ := rfl
  bijective_piece := bijective_id
  bijective_end := bijective_id
  piece_end _ := rfl
  sign_end _ := rfl

/-- The change of all signs. -/
def neg (A : Pieces.{u}) : Iso A A where
  onPiece := Neg.neg
  onEnd := Neg.neg
  piece_neg _ := rfl
  end_neg _ := rfl
  bijective_piece := neg_involutive.bijective
  bijective_end := neg_involutive.bijective
  piece_end := A.isEnds.map_neg
  sign_end := A.isEnds.sign_neg

/-- The composite. -/
def trans (f : Iso A B) (g : Iso B C) : Iso A C where
  onPiece := g.onPiece ∘ f.onPiece
  onEnd := g.onEnd ∘ f.onEnd
  piece_neg x := (congrArg _ (f.piece_neg x)).trans (g.piece_neg _)
  end_neg x := (congrArg _ (f.end_neg x)).trans (g.end_neg _)
  bijective_piece := g.bijective_piece.comp f.bijective_piece
  bijective_end := g.bijective_end.comp f.bijective_end
  piece_end x := (g.piece_end _).trans (congrArg _ (f.piece_end x))
  sign_end x := (g.sign_end _).trans (f.sign_end x)

theorem symm_map_map (z : A.Space) : f.symm.map (f.map z) = z :=
  (map_map (h := .refl A) f.symm_apply z).trans (map_eq_self (fun _ => rfl) z)

theorem map_symm_map (z : B.Space) : f.map (f.symm.map z) = z :=
  (map_map (h := .refl B) f.apply_symm z).trans (map_eq_self (fun _ => rfl) z)

/-- The maps of the sides of a commutative square commute. -/
theorem symm_map_comm {A' B' : Pieces.{u}} {I : Iso A' A} {J : Iso B' B} {f : Iso A B}
    {f' : Iso A' B'} (h : ∀ x, f.onPiece (I.onPiece x) = J.onPiece (f'.onPiece x)) (z : A.Space) :
    J.symm.map (f.map z) = f'.map (I.symm.map z) := by
  have e : f.map z = J.map (f'.map (I.symm.map z)) := by
    rw [map_map (h := f'.trans J) fun _ => rfl, ← map_map (g := f) (f := I) h, I.map_symm_map]
  rw [e, J.symm_map_map]

theorem symm_map_eq {f : Iso A B} {z : A.Space} {w : B.Space} (h : f.map z = w) :
    f.symm.map w = z := by
  rw [← h, f.symm_map_map]

theorem bijective_map : Bijective f.map :=
  ⟨LeftInverse.injective f.symm_map_map, RightInverse.surjective f.map_symm_map⟩

theorem parity_map (z : A.Space) : B.parity (f.map z) = f.map (A.parity z) := by
  obtain ⟨z, rfl⟩ := A.toSpace_surjective z
  exact congrArg B.toSpace (involute_map _ z)

theorem map_act (e : A.End) (z : A.Space) :
    f.map (A.isEnds.act (.of e) z) = B.isEnds.act (.of (f.onEnd e)) (f.map z) := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  have h := map_op f.onChain (.of (A.piece e)) (A.sign e • Chain.coeff (f.onPiece (A.piece e))) z
  have h₁ : (A.sign e • Chain.coeff (f.onPiece (A.piece e))) ∘ₗ f.onChain =
      A.sign e • Chain.coeff (A.piece e) := LinearMap.ext fun v =>
    congrArg (A.sign e * ·) (Chain.coeff_map f.piece_neg f.bijective_piece.1 _ v)
  rw [h₁, Chain.map_of, ← f.piece_end, ← f.sign_end, ← B.isEnds.pair_of, f.sign_end,
    ← A.isEnds.pair_of] at h
  exact congrArg B.toSpace h

/-- The disjoint union of two isomorphisms. -/
def sum (f : Iso A B) (g : Iso C D) : Iso (A.sum C) (B.sum D) where
  onPiece := Sum.map f.onPiece g.onPiece
  onEnd := Sum.map f.onEnd g.onEnd
  piece_neg := by
    rintro (x | x)
    exacts [congrArg Sum.inl (f.piece_neg x), congrArg Sum.inr (g.piece_neg x)]
  end_neg := by
    rintro (x | x)
    exacts [congrArg Sum.inl (f.end_neg x), congrArg Sum.inr (g.end_neg x)]
  bijective_piece := f.bijective_piece.sumMap g.bijective_piece
  bijective_end := f.bijective_end.sumMap g.bijective_end
  piece_end := by
    rintro (x | x)
    exacts [congrArg Sum.inl (f.piece_end x), congrArg Sum.inr (g.piece_end x)]
  sign_end := by
    rintro (x | x)
    exacts [f.sign_end x, g.sign_end x]

theorem sum_map_mul (f : Iso A B) (g : Iso C D) (z : A.Space) (w : C.Space) :
    (f.sum g).map (mul z w) = mul (f.map z) (g.map w) := by
  obtain ⟨z, rfl⟩ := A.toSpace_surjective z
  obtain ⟨w, rfl⟩ := C.toSpace_surjective w
  have hf (x) : inl (B := D) (f.onPiece (-x)) = -inl (f.onPiece x) := congrArg inl (f.piece_neg x)
  have hg (x) : inr (A := B) (g.onPiece (-x)) = -inr (g.onPiece x) := congrArg inr (g.piece_neg x)
  have ef (x) : (f.sum g).onPiece (inl x) = inl (f.onPiece x) := rfl
  have eg (x) : (f.sum g).onPiece (inr x) = inr (g.onPiece x) := rfl
  rw [map_mk, map_mk, mul_mk, mul_mk, map_mk, map_mul, push_push _ _ hf ef, push_push _ _ hg eg,
    push_push _ _ hf fun _ => rfl, push_push _ _ hg fun _ => rfl]

end Iso

theorem Pieces.parity_mul (z : A.Space) (w : B.Space) :
    (A.sum B).parity (mul z w) = mul (A.parity z) (B.parity w) := by
  obtain ⟨z, rfl⟩ := A.toSpace_surjective z
  obtain ⟨w, rfl⟩ := B.toSpace_surjective w
  rw [mul_mk, Space.parity_mk, Space.parity_mk, Space.parity_mk, mul_mk, map_mul, involute_map,
    involute_map]

end Fock

end
