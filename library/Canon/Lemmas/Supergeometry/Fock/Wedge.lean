import Canon.Lemmas.Supergeometry.Fock.Copies

/-!
# Products of pieces

## Main definitions

* `Fock.wedge x L`: the exterior product of the pieces `x i`, where `i` runs through the list `L`.

## Main results

* `Fock.Bordism.IsGluing.glue_wedge`: gluing two such products.
-/

open Module Function

noncomputable section

universe u

namespace Fock

variable {X Y ι κ V : Type*} [InvolutiveNeg X] [InvolutiveNeg Y] [AddCommGroup V] [Module ℝ V]

/-- The exterior product of the pieces `x i`, where `i` runs through the list `L`. -/
def wedge (x : ι → X) (L : List ι) : ExteriorAlgebra ℝ (Chain X) :=
  (L.map fun i => ExteriorAlgebra.ι ℝ (Chain.of (x i))).prod

theorem wedge_cons (x : ι → X) (i : ι) (L : List ι) :
    wedge x (i :: L) = ExteriorAlgebra.ι ℝ (Chain.of (x i)) * wedge x L :=
  List.prod_cons

theorem wedge_append (x : ι → X) (L L' : List ι) : wedge x (L ++ L') = wedge x L * wedge x L' :=
  (congrArg List.prod List.map_append).trans List.prod_append

theorem wedge_map (x : ι → X) (f : κ → ι) (L : List κ) : wedge x (L.map f) = wedge (x ∘ f) L :=
  congrArg List.prod List.map_map

theorem wedge_congr {x : ι → X} {y : κ → X} {L : List ι} {M : List κ}
    (h : List.Forall₂ (fun i j => x i = y j) L M) : wedge x L = wedge y M := by
  refine congrArg List.prod (List.forall₂_eq_eq_eq ▸ ?_)
  exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (h.imp fun i j e => by rw [e]))

theorem push_wedge {f : X → Y} (hf : ∀ x, f (-x) = -f x) (x : ι → X) (L : List ι) :
    push f hf (wedge x L) = wedge (f ∘ x) L := by
  refine (map_list_prod _ _).trans (congrArg List.prod (List.map_map.trans
    (List.map_congr_left fun i _ => ?_)))
  exact (ExteriorAlgebra.map_apply_ι _ _).trans (congrArg _ (Chain.map_of _ _ _))

theorem contract_wedge {x : ι → X} {f : Dual ℝ (Chain X)} {L : List ι}
    (h : ∀ i ∈ L, f (.of (x i)) = 0) : contract f (wedge x L) = 0 := by
  induction L with
  | nil => exact CliffordAlgebra.contractLeft_one ..
  | cons i L ih =>
    rw [List.forall_mem_cons] at h
    rw [wedge_cons, contract_ι_mul, h.1, zero_smul, ih h.2, mul_zero, sub_zero]

theorem twist_wedge {B : LinearMap.BilinForm ℝ (Chain X)} (hB : ∀ v, B v v = 0) {x : ι → X}
    {L : List ι} (h : L.Pairwise fun i j => B (.of (x i)) (.of (x j)) = 0) :
    twist B hB (wedge x L) = wedge x L := by
  induction h with
  | nil => exact twist_one B hB
  | cons h _ ih => rw [wedge_cons, twist_ι_mul, ih, contract_wedge h, sub_zero]

/-- Gluing maps the product of pieces to that of their images if these are different. -/
theorem IsCut.glue_wedge {X' E E' P : Type*} [InvolutiveNeg X'] [InvolutiveNeg E] [InvolutiveNeg E']
    [InvolutiveNeg P] {x : E' → X'} {τ : E' → ℝ} {a b : P → E'} {o : E → E'} {π : X' → X}
    {y : E → X} (h : IsCut x τ a b o π y) {z : ι → X'} {L : List ι}
    (hL : L.Pairwise fun i j => π (z i) ≠ π (z j) ∧ π (z i) ≠ -π (z j)) :
    h.glue (.mk x (wedge z L)) = .mk y (wedge (π ∘ z) L) := by
  refine (h.glue_mk _).trans (congrArg _ ((congrArg (ExteriorAlgebra.map h.proj)
    (twist_wedge _ (hL.imp fun hij => ?_))).trans (push_wedge h.proj_neg _ _)))
  exact h.exists_form.choose_spec.2.1 _ _ hij.1 hij.2

namespace Bordism.IsGluing

variable {P Q R : Points.{u}} {B₂ : Bordism Q R} {B₁ : Bordism P Q} {B : Bordism P R}
  {l : B₂.Piece → B.Piece} {r : B₁.Piece → B.Piece}

/-- Gluing multiplies products of pieces if the pieces that contain them are different. -/
theorem glue_wedge (h : IsGluing B₂ B₁ B l r) {z₂ : ι → B₂.pieces.Piece}
    {z₁ : κ → B₁.pieces.Piece} {L₂ : List ι}
    {L₁ : List κ} {L : List B.pieces.Piece} (e : L₂.map (l ∘ z₂) ++ L₁.map (r ∘ z₁) = L)
    (hL : L.Pairwise fun x y => x ≠ y ∧ x ≠ -y) :
    h.glue (B₂.pieces.toSpace (wedge z₂ L₂)) (B₁.pieces.toSpace (wedge z₁ L₁)) =
      B.pieces.toSpace (wedge id L) := by
  let z : ι ⊕ κ → (B₂.pieces.sum B₁.pieces).Piece := Sum.elim (Pieces.inl ∘ z₂) (Pieces.inr ∘ z₁)
  have e' : (L₂.map .inl ++ L₁.map .inr : List (ι ⊕ κ)).map (h.cut.proj ∘ z) = L := by
    rw [List.map_append, List.map_map, List.map_map]
    exact e
  have h₁ : push Pieces.inl Pieces.inl_neg (wedge z₂ L₂) * push Pieces.inr Pieces.inr_neg
      (wedge z₁ L₁) = wedge z (L₂.map .inl ++ L₁.map .inr) := by
    rw [push_wedge, push_wedge, wedge_append, wedge_map, wedge_map]
    rfl
  rw [← e'] at hL ⊢
  rw [glue_apply, Pieces.mul_mk, h₁, wedge_map]
  exact h.cut.isCut.glue_wedge (List.pairwise_map.1 hL)

end Bordism.IsGluing

attribute [local instance] sumNeg

namespace Bordism

variable {P Q : Points.{u}}

/-- The action of a point of the target on the vacuum. -/
theorem actTarget_one (B : Bordism P Q) (q : Q.Point) : B.actTarget q (B.pieces.toSpace 1) =
    B.pieces.toSpace (ExteriorAlgebra.ι ℝ (.of (B.target q))) := by
  refine congrArg (Space.mk B.pieces.piece) ((congrArg (op · 1) (B.pieces.isEnds.pair_of _)).trans
    ((op_apply _ _).trans ?_))
  rw [mul_one]
  exact (congrArg (_ - ·) (CliffordAlgebra.contractLeft_one ..)).trans (sub_zero _)

/-- Gluing squares a piece at a point to the sign of the point. -/
theorem IsGluing.glue_self {I : Bordism Q Q} {l r : I.Piece → I.Piece} (h : IsGluing I I I l r)
    (hr : ∀ x, r x = x) {q : Q.Point} (hq : q ≠ -q) :
    h.glue (I.pieces.toSpace (ExteriorAlgebra.ι ℝ (.of (I.target q))))
      (I.pieces.toSpace (ExteriorAlgebra.ι ℝ (.of (I.target q)))) =
        -Q.sign q • I.pieces.toSpace 1 := by
  have h₁ : I.actTarget q (I.actTarget q (I.pieces.toSpace 1)) =
      -(2 * Q.sign q * Chain.coeff (Sum.inr q : Q.Point ⊕ Q.Point) (.of (Sum.inr q))) •
        I.pieces.toSpace 1 - I.actTarget q (I.actTarget q (I.pieces.toSpace 1)) :=
    I.pieces.isEnds.act_act (.of (Sum.inr q : Q.Point ⊕ Q.Point)) (Sum.inr q) (I.pieces.toSpace 1)
  rw [Chain.coeff_of_self fun e => hq (Sum.inr_injective e), mul_one, eq_sub_iff_add_eq,
    ← two_smul ℝ, ← mul_neg, mul_smul] at h₁
  rw [← actTarget_one, h.glue_actTarget, h.one_glue hr]
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) h₁

end Bordism

end Fock

end
