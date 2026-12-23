import Canon.Lemmas.Supergeometry.Fock.Pairing
import Canon.Lemmas.Supergeometry.Fock.TopPower
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The duality of Fock spaces

## Main definitions

* `Fock.Pieces.dual A`: the pairing of the Fock space of `A` with that for the opposite signs.
* `Fock.Bordism.dual B n`: the pairing of the Fock spaces of `n` and `-n` copies of `B`.

## Main results

* `Fock.Pieces.exists_dual_basis`: the pairing is perfect.
* `Fock.Pieces.dual_act`: the ends act on both sides in the same way, up to signs.
* `Fock.Bordism.bijective_dual`: without ends the pairing is that of a line with its dual.
-/

open Module Function
open scoped TensorProduct

noncomputable section

universe u

namespace Fock

section Occupied

variable {X Y : Type*} [InvolutiveNeg X] [InvolutiveNeg Y]

/-- The projection of the exterior algebra to the products that contain the piece `x`. -/
def occupied (x : X) : Module.End ℝ (ExteriorAlgebra ℝ (Chain X)) :=
  LinearMap.mulLeft ℝ (ExteriorAlgebra.ι ℝ (.of x)) * contract (Chain.coeff x)

theorem occupied_apply (x : X) (z : ExteriorAlgebra ℝ (Chain X)) :
    occupied x z = ExteriorAlgebra.ι ℝ (.of x) * contract (Chain.coeff x) z :=
  rfl

theorem occupied_neg (x : X) : occupied (-x) = occupied x := LinearMap.ext fun z => by
  rw [occupied_apply, occupied_apply, Chain.of_neg, Chain.coeff_neg, map_neg, map_neg,
    LinearMap.neg_apply, neg_mul_neg]

theorem commute_occupied_op (x : X) {q : Chain X × Dual ℝ (Chain X)}
    (h : Chain.coeff x q.1 = 0) (h' : q.2 (.of x) = 0) : Commute (occupied x) (op q) :=
  LinearMap.ext fun z => by
    have h₁ := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℝ) (.of x) q.1)
    rw [Module.End.mul_apply, Module.End.mul_apply, occupied_apply, occupied_apply, op_apply,
      op_apply, map_sub, contract_ι_mul, h, contract_ι_mul, h', CliffordAlgebra.contractLeft_comm,
      zero_smul, zero_smul, zero_sub, zero_sub, sub_neg_eq_add, sub_neg_eq_add, mul_add, mul_neg,
      ← mul_assoc, h₁, neg_mul, neg_neg, mul_assoc]

theorem occupied_eq (x : X) : occupied x = -(op (.of x, 0) * op (0, Chain.coeff x)) :=
  LinearMap.ext fun z => by
    rw [LinearMap.neg_apply, Module.End.mul_apply, op_zero_left, map_neg, neg_neg, op_apply,
      map_zero, LinearMap.zero_apply, sub_zero, occupied_apply]

theorem commute_occupied (x y : X) : Commute (occupied x) (occupied y) := by
  by_cases h : x = y
  · rw [h]
  by_cases h' : x = -y
  · rw [h', occupied_neg]
  have h₁ := Chain.coeff_of_ne h h'
  rw [occupied_eq y]
  exact ((commute_occupied_op x h₁ rfl).mul_right
    (commute_occupied_op x (map_zero _) ((Chain.coeff_comm y x).trans h₁))).neg_right

theorem commute_occupied_prod (x : X) (L : List X) :
    Commute (occupied x) (L.map occupied).prod :=
  .list_prod_right _ _ fun _ h =>
    let ⟨y, _, e⟩ := List.mem_map.1 h
    e ▸ commute_occupied x y

theorem ι_mul_occupied (x : X) {L : List X} (h : x ∈ L) (z : ExteriorAlgebra ℝ (Chain X)) :
    ExteriorAlgebra.ι ℝ (.of x) * (L.map occupied).prod z = 0 := by
  induction L generalizing z with
  | nil => simp at h
  | cons y L ih =>
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.1 h with rfl | h
    · rw [Module.End.mul_apply, occupied_apply, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    · rw [(commute_occupied_prod y L).eq, Module.End.mul_apply, ih h]

theorem occupied_contract {x : X} {L : List X} (h : x ∈ L) (z : ExteriorAlgebra ℝ (Chain X)) :
    (L.map occupied).prod (contract (Chain.coeff x) z) = 0 := by
  induction L with
  | nil => simp at h
  | cons y L ih =>
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.1 h with rfl | h
    · rw [(commute_occupied_prod x L).eq, Module.End.mul_apply, occupied_apply,
        CliffordAlgebra.contractLeft_contractLeft, mul_zero, map_zero]
    · rw [Module.End.mul_apply, ih h, map_zero]

theorem sub_occupied {x : X} (h : x ≠ -x) (z : ExteriorAlgebra ℝ (Chain X)) :
    z - occupied x z = contract (Chain.coeff x) (ExteriorAlgebra.ι ℝ (.of x) * z) := by
  rw [contract_ι_mul, Chain.coeff_of_self h, one_smul, occupied_apply]

theorem pairing_occupied (x : X) (w z : ExteriorAlgebra ℝ (Chain X)) :
    pairing Chain.form (occupied x w) z = pairing Chain.form w (occupied x z) := by
  rw [occupied_apply, pairing_ι_mul, Chain.form_of, ← Chain.form_of, pairing_contract
    Chain.form_comm, Chain.form_of, involute_contract, CliffordAlgebra.involute_involute, mul_neg,
    map_neg, neg_neg, occupied_apply]

theorem pairing_occupied_prod (L : List X) (w z : ExteriorAlgebra ℝ (Chain X)) :
    pairing Chain.form ((L.map occupied).prod w) z =
      pairing Chain.form w ((L.map occupied).prod z) := by
  induction L generalizing z with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, pairing_occupied, ih,
      ← Module.End.mul_apply, (commute_occupied_prod x L).eq]

theorem occupied_prod_eq_self {L : List X} (h : ∀ x ∈ L, x ≠ -x) {z : ExteriorAlgebra ℝ (Chain X)}
    (hz : ∀ x ∈ L, ExteriorAlgebra.ι ℝ (.of x) * z = 0) : (L.map occupied).prod z = z := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.forall_mem_cons] at h hz
    have e := sub_occupied h.1 z
    rw [hz.1, map_zero, sub_eq_zero] at e
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih h.2 hz.2, ← e]

/-- The list `L` consists of all pieces without ends. -/
def IsClosedPieces {E : Type*} (x : E → X) (L : List X) : Prop :=
  ∀ ξ, ξ ∈ L ↔ ξ ≠ -ξ ∧ ∀ e, x e ≠ ξ

namespace IsClosedPieces

variable {E : Type*} [InvolutiveNeg E] {x : E → X} {L L' : List X} (h : IsClosedPieces x L)

include h

theorem coeff_mem_vanishing (hx : ∀ e, x (-e) = -x e) {ξ : X} (hξ : ξ ∈ L) :
    Chain.coeff ξ ∈ vanishing x := fun e =>
  Chain.coeff_of_ne (fun e' => ((h ξ).1 hξ).2 e e'.symm) fun e' =>
    ((h ξ).1 hξ).2 (-e) ((hx e).trans e'.symm)

theorem sub_mem (hx : ∀ e, x (-e) = -x e) (z : ExteriorAlgebra ℝ (Chain X)) :
    z - (L.map occupied).prod z ∈ relations (functionals (vanishing x)) := by
  suffices ∀ L' ⊆ L, z - (L'.map occupied).prod z ∈ relations (functionals (vanishing x)) from
    this L (List.Subset.refl L)
  intro L' hL
  induction L' with
  | nil => exact (congrArg (· ∈ relations _) (sub_self z)).mpr (zero_mem _)
  | cons ξ L' ih =>
    rw [List.cons_subset] at hL
    have h₁ := op_mem (mem_functionals (h.coeff_mem_vanishing hx hL.1))
      (ExteriorAlgebra.ι ℝ (.of ξ) * (L'.map occupied).prod z)
    rw [op_zero_left, ← sub_occupied ((h ξ).1 hL.1).1] at h₁
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    exact (congrArg (· ∈ relations _) (by abel)).mp (_root_.sub_mem (ih hL.2) h₁)

omit [InvolutiveNeg E] in
theorem prod_contract [Finite X] {f : Dual ℝ (Chain X)} (hf : f ∈ vanishing x)
    (z : ExteriorAlgebra ℝ (Chain X)) : (L.map occupied).prod (contract f z) = 0 := by
  have := Fintype.ofFinite X
  have e : (2 : ℝ) • f = ∑ ξ, f (.of ξ) • Chain.coeff ξ := LinearMap.ext fun c => by
    rw [LinearMap.smul_apply, ← map_smul, ← Chain.sum_coeff_smul, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun ξ _ => by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  refine (smul_eq_zero_iff_right (two_ne_zero (α := ℝ))).1 ?_
  rw [← map_smul, ← LinearMap.smul_apply, ← map_smul, e, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun ξ _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_smul]
  by_cases hξ : ξ = -ξ
  · rw [Chain.of_eq_zero hξ, map_zero, zero_smul]
  by_cases he : ∃ e, x e = ξ
  · obtain ⟨e, rfl⟩ := he
    rw [hf, zero_smul]
  · rw [occupied_contract ((h ξ).2 ⟨hξ, not_exists.1 he⟩), smul_zero]

theorem prod_eq [Finite X] (hx : ∀ e, x (-e) = -x e) (h' : IsClosedPieces x L') :
    (L.map occupied).prod = (L'.map occupied).prod := LinearMap.ext fun z => by
  have h₁ : (L'.map occupied).prod ((L.map occupied).prod z) = (L.map occupied).prod z :=
    occupied_prod_eq_self (fun ξ hξ => ((h' ξ).1 hξ).1) fun ξ hξ =>
      ι_mul_occupied ξ ((h ξ).2 ((h' ξ).1 hξ)) z
  have h₂ : relations (functionals (vanishing x)) ≤ LinearMap.ker (L'.map occupied).prod :=
    relations_le (by
      rintro _ ⟨f, hf, rfl⟩ w
      rw [LinearMap.inr_apply, op_zero_left]
      exact neg_mem (h'.prod_contract hf w))
  have h₃ := h₂ (h.sub_mem hx z)
  rw [LinearMap.mem_ker, map_sub, h₁, sub_eq_zero] at h₃
  exact h₃.symm

end IsClosedPieces

end Occupied

namespace Pieces

variable (A : Pieces.{u})

theorem exists_isClosedPieces : ∃ L, IsClosedPieces A.piece L :=
  ⟨(Set.toFinite {ξ | ξ ≠ -ξ ∧ ∀ e, A.piece e ≠ ξ}).toFinset.toList, fun ξ => by simp⟩

/-- The projection to the products that contain all pieces without ends. -/
def fill : Module.End ℝ (ExteriorAlgebra ℝ (Chain A.Piece)) :=
  (A.exists_isClosedPieces.choose.map occupied).prod

variable {A} in
theorem fill_eq {L : List A.Piece} (h : IsClosedPieces A.piece L) :
    A.fill = (L.map occupied).prod :=
  A.exists_isClosedPieces.choose_spec.prod_eq A.isEnds.map_neg h

theorem pairing_fill (w z : ExteriorAlgebra ℝ (Chain A.Piece)) :
    pairing Chain.form (A.fill w) z = pairing Chain.form w (A.fill z) :=
  pairing_occupied_prod _ _ _

theorem relations_le_ker_fill :
    relations (functionals (vanishing A.piece)) ≤ LinearMap.ker A.fill := relations_le (by
  rintro _ ⟨f, hf, rfl⟩ w
  rw [LinearMap.inr_apply, op_zero_left]
  exact neg_mem (A.exists_isClosedPieces.choose_spec.prod_contract hf w))

/-- The pieces with the opposite signs of the ends. -/
def opposite : Pieces.{u} where
  Piece := A.Piece
  End := A.End
  piece := A.piece
  sign e := -A.sign e
  isEnds :=
    { map_neg := A.isEnds.map_neg
      sign_neg e := congrArg _ (A.isEnds.sign_neg e)
      sign_mul_self e := (neg_mul_neg _ _).trans (A.isEnds.sign_mul_self e)
      eq_or e e' h := (A.isEnds.eq_or e e' h).imp_right (congrArg _)
      exists_other e := (A.isEnds.exists_other e).imp fun _ h => ⟨h.1, congrArg _ h.2⟩ }

/-- The pairing of the Fock space with that for the opposite signs. -/
def dual : A.Space →ₗ[ℝ] A.opposite.Space →ₗ[ℝ] ℝ :=
  Submodule.liftQ _ (LinearMap.flip (Submodule.liftQ _ ((pairing Chain.form).compl₂ A.fill).flip
    fun _ hz => LinearMap.ext fun w => (congrArg (pairing Chain.form w)
      (A.relations_le_ker_fill hz)).trans (map_zero _))) fun w hw =>
        Submodule.linearMap_qext _ (LinearMap.ext fun z => (A.pairing_fill w z).symm.trans
          (LinearMap.congr_fun ((congrArg (pairing Chain.form)
            (A.relations_le_ker_fill hw)).trans (map_zero _)) z))

theorem dual_mk (w z : ExteriorAlgebra ℝ (Chain A.Piece)) :
    A.dual (A.toSpace w) (A.opposite.toSpace z) = pairing Chain.form w (A.fill z) :=
  rfl

theorem eq_zero_of_dual {w : A.Space} (h : ∀ z, A.dual w z = 0) : w = 0 := by
  obtain ⟨w, rfl⟩ := A.toSpace_surjective w
  have h₁ : A.fill w = 0 := eq_zero_of_pairing fun z => (A.pairing_fill w z).trans (h (.mk _ z))
  have h₂ := A.exists_isClosedPieces.choose_spec.sub_mem A.isEnds.map_neg w
  refine (Submodule.Quotient.mk_eq_zero _).2 ((congrArg (· ∈ relations _) ?_).mp h₂)
  exact (congrArg (w - ·) h₁).trans (sub_zero w)

theorem fill_op (e : A.End) (c : ℝ) (z : ExteriorAlgebra ℝ (Chain A.Piece)) :
    A.fill (op (.of (A.piece e), c • Chain.coeff (A.piece e)) z) =
      op (.of (A.piece e), c • Chain.coeff (A.piece e)) (A.fill z) := by
  have h := A.exists_isClosedPieces.choose_spec
  have hc : Commute A.fill (op (.of (A.piece e), c • Chain.coeff (A.piece e))) :=
    .list_prod_left _ _ fun k hk => by
      obtain ⟨ξ, hξ, rfl⟩ := List.mem_map.1 hk
      have h₁ := h.coeff_mem_vanishing A.isEnds.map_neg hξ e
      exact commute_occupied_op ξ h₁ (by
        rw [LinearMap.smul_apply, Chain.coeff_comm, h₁, smul_zero])
  exact LinearMap.congr_fun hc.eq z

theorem pairing_op_fill (e : A.End) (w z : ExteriorAlgebra ℝ (Chain A.Piece)) :
    pairing Chain.form (op (.of (A.piece e), A.sign e • Chain.coeff (A.piece e)) w) (A.fill z) =
      A.sign e * pairing Chain.form (CliffordAlgebra.involute w)
        (A.fill (op (.of (A.piece e), -A.sign e • Chain.coeff (A.piece e)) z)) := by
  have h := pairing_op Chain.form_comm (.of (A.piece e)) (A.isEnds.sign_mul_self e) w (A.fill z)
  rwa [Chain.form_of, ← A.fill_op] at h

/-- The ends act on the two sides of the pairing in the same way, up to signs. -/
theorem dual_act (e : A.End) (w : A.Space) (z : A.opposite.Space) :
    A.dual (A.isEnds.act (.of e) w) z =
      A.sign e * A.dual (A.parity w) (A.opposite.isEnds.act (.of e) z) := by
  obtain ⟨w, rfl⟩ := A.toSpace_surjective w
  obtain ⟨z, rfl⟩ := A.opposite.toSpace_surjective z
  exact (congrArg (fun q => pairing Chain.form (op q w) (A.fill z)) (A.isEnds.pair_of e)).trans
    ((A.pairing_op_fill e w z).trans (congrArg (fun q => A.sign e * pairing Chain.form
      (CliffordAlgebra.involute w) (A.fill (op q z))) (A.opposite.isEnds.pair_of e).symm))

theorem act_self {e : A.End} (he : e ≠ -e) (z : A.Space) :
    A.isEnds.act (.of e) (A.isEnds.act (.of e) z) = -A.sign e • z := by
  have h := A.isEnds.act_act (.of e) e z
  rw [Chain.coeff_of_self he, mul_one, eq_sub_iff_add_eq, ← two_smul ℝ, ← mul_neg, mul_smul] at h
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) h

/-- The actions of an end on both sides of the pairing cancel. -/
theorem dual_act_act {e : A.End} (he : e ≠ -e) (w : A.Space) (z : A.opposite.Space) :
    A.dual (A.isEnds.act (.of e) w) (A.opposite.isEnds.act (.of e) z) =
      A.dual (A.parity w) z := by
  have h : A.opposite.isEnds.act (.of e) (A.opposite.isEnds.act (.of e) z) = A.sign e • z :=
    (A.opposite.act_self he z).trans (congrArg (· • z) (neg_neg (A.sign e)))
  rw [dual_act, h, map_smul, smul_eq_mul, ← mul_assoc, A.isEnds.sign_mul_self, one_mul]

/-- A basis of the Fock space has a dual one. -/
theorem exists_dual_basis {ι : Type*} [Finite ι] (b : Basis ι ℝ A.Space) :
    ∃ b' : Basis ι ℝ A.opposite.Space, ∀ i, A.dual (b i) (b' i) = 1 ∧
      ∀ j ≠ i, A.dual (b i) (b' j) = 0 := by
  classical
  have h : Injective A.dual := (injective_iff_map_eq_zero _).2 fun w hw =>
    A.eq_zero_of_dual fun z => LinearMap.congr_fun hw z
  let e : A.Space ≃ₗ[ℝ] Dual ℝ A.opposite.Space :=
    .ofInjectiveOfFinrankEq A.dual h (Subspace.dual_finrank_eq (V := A.Space)).symm
  have key (i j) : A.dual (b i) ((evalEquiv ℝ A.opposite.Space).symm ((b.map e).dualBasis j)) =
      if i = j then 1 else 0 := by
    have h₁ := apply_evalEquiv_symm_apply ℝ A.opposite.Space (e (b i)) ((b.map e).dualBasis j)
    rw [← b.map_apply, Basis.dualBasis_apply_self] at h₁
    exact h₁
  refine ⟨(b.map e).dualBasis.map (evalEquiv ℝ A.opposite.Space).symm,
    fun i => ⟨?_, fun j hj => ?_⟩⟩
  · exact (key i i).trans (if_pos rfl)
  · exact (key i j).trans (if_neg hj.symm)

/-- The Fock space of pieces without ends is a line. -/
theorem finrank_space [IsEmpty A.End] : finrank ℝ A.Space = 1 := by
  have h : relations (functionals (vanishing A.piece)) = contractions (Chain A.Piece) := by
    refine le_antisymm (relations_le ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨f, -, rfl⟩ z
      exact (congrArg (· ∈ contractions _) (op_zero_left f z)).mpr
        (neg_mem (Submodule.subset_span ⟨f, z, rfl⟩))
    · rintro _ ⟨f, z, rfl⟩
      have h₁ : f ∈ vanishing A.piece := fun e => isEmptyElim e
      exact neg_mem_iff.1 (op_zero_left f z ▸ op_mem (mem_functionals h₁) z)
  obtain ⟨c, -⟩ := exists_basis_quotient (finBasis ℝ (Chain A.Piece))
  rw [← h] at c
  exact finrank_eq_card_basis c

end Pieces

namespace Iso

variable {A B : Pieces.{u}} (f : Iso A B)

/-- The isomorphism for the opposite signs. -/
def opposite : Iso A.opposite B.opposite where
  onPiece := f.onPiece
  onEnd := f.onEnd
  piece_neg := f.piece_neg
  end_neg := f.end_neg
  bijective_piece := f.bijective_piece
  bijective_end := f.bijective_end
  piece_end := f.piece_end
  sign_end e := congrArg _ (f.sign_end e)

theorem push_fill (z : ExteriorAlgebra ℝ (Chain A.Piece)) :
    push f.onPiece f.piece_neg (A.fill z) = B.fill (push f.onPiece f.piece_neg z) := by
  obtain ⟨L, hL⟩ := A.exists_isClosedPieces
  have hL' : IsClosedPieces B.piece (L.map f.onPiece) := fun ξ => by
    obtain ⟨ξ, rfl⟩ := f.bijective_piece.2 ξ
    rw [List.mem_map_of_injective f.bijective_piece.1, hL, ← f.piece_neg,
      f.bijective_piece.1.ne_iff, f.bijective_end.2.forall]
    simp only [f.piece_end, f.bijective_piece.1.ne_iff]
  rw [Pieces.fill_eq hL, Pieces.fill_eq hL']
  clear hL hL'
  induction L with
  | nil => rfl
  | cons ξ L ih =>
    have h₁ : Chain.coeff (f.onPiece ξ) ∘ₗ f.onChain = Chain.coeff ξ :=
      LinearMap.ext (Chain.coeff_map f.piece_neg f.bijective_piece.1 ξ)
    rw [List.map_cons, List.prod_cons, List.map_cons, List.map_cons, List.prod_cons,
      Module.End.mul_apply, Module.End.mul_apply, ← ih, occupied_apply, occupied_apply, map_mul,
      ExteriorAlgebra.map_apply_ι, Chain.map_of, ← h₁, map_contract]

theorem dual_map (w : A.Space) (z : A.opposite.Space) :
    B.dual (f.map w) (f.opposite.map z) = A.dual w z := by
  obtain ⟨w, rfl⟩ := A.toSpace_surjective w
  obtain ⟨z, rfl⟩ := A.opposite.toSpace_surjective z
  refine (congrArg (pairing Chain.form _) (f.push_fill z).symm).trans (pairing_map ?_ w _)
  refine fun v w => LinearMap.congr_fun (LinearMap.congr_fun (Chain.hom_ext fun x =>
    LinearMap.ext fun y => ?_ : Chain.form.compl₁₂ f.onChain f.onChain = Chain.form) v) w
  rw [LinearMap.compl₁₂_apply, Chain.map_of, Chain.form_of, Chain.form_of,
    Chain.coeff_map f.piece_neg f.bijective_piece.1]

theorem dual_parity (w : A.Space) (z : A.opposite.Space) :
    A.dual (A.parity w) (A.opposite.parity z) = A.dual w z := by
  rw [← map_eq_parity (f := neg A) fun _ => rfl,
    ← map_eq_parity (f := (neg A).opposite) fun _ => rfl]
  exact (neg A).dual_map w z

end Iso

theorem bijective_cast {m m' : ℕ} (h : m = m') (X : Type*) :
    Bijective (Sigma.map (Fin.cast h) fun _ => id : (Σ _ : Fin m, X) → Σ _ : Fin m', X) :=
  bijective_iff_has_inverse.2 ⟨Sigma.map (Fin.cast h.symm) fun _ => id, fun _ => rfl, fun _ => rfl⟩

namespace Bordism

variable {P Q : Points.{u}} (B : Bordism P Q) (n : ℤ)

/-- Copies for the opposite degree are copies with the opposite signs. -/
def copiesNeg : Iso (B.copies (-n)).pieces (B.copies n).pieces.opposite where
  onPiece := Sigma.map (Fin.cast (Int.natAbs_neg n)) fun _ => id
  onEnd := Sum.map (Sigma.map (Fin.cast (Int.natAbs_neg n)) fun _ => id)
    (Sigma.map (Fin.cast (Int.natAbs_neg n)) fun _ => id)
  piece_neg _ := rfl
  end_neg := by rintro (p | p) <;> rfl
  bijective_piece := bijective_cast _ _
  bijective_end := (bijective_cast _ _).sumMap (bijective_cast _ _)
  piece_end := by rintro (p | p) <;> rfl
  sign_end := by
    have h (x : ℝ) : -(n.sign * x) = (-n).sign * x := by
      rw [Int.sign_neg, Int.cast_neg, neg_mul]
    rintro (p | p)
    exacts [congrArg Neg.neg (h _), h _]

/-- The pairing of the Fock spaces for opposite degrees, with values in that for degree zero. -/
def dual : (B.copies n).Space →ₗ[ℝ] (B.copies (-n)).Space →ₗ[ℝ] (B.copies 0).Space :=
  ((B.copies n).pieces.dual.compl₂ (B.copiesNeg n).map).compr₂
    (LinearMap.toSpanSingleton ℝ _ ((B.copies 0).pieces.toSpace 1))

theorem dual_apply (x : (B.copies n).Space) (y : (B.copies (-n)).Space) : B.dual n x y =
    (B.copies n).pieces.dual x ((B.copiesNeg n).map y) • (B.copies 0).pieces.toSpace 1 :=
  rfl

theorem parity_dual (x : (B.copies n).Space) (y : (B.copies (-n)).Space) :
    (B.copies 0).pieces.parity (B.dual n x y) =
      B.dual n ((B.copies n).pieces.parity x) ((B.copies (-n)).pieces.parity y) := by
  rw [dual_apply, dual_apply, map_smul, ← Iso.parity_map, Iso.dual_parity]
  exact congrArg _ (congrArg (B.copies 0).pieces.toSpace (map_one CliffordAlgebra.involute))

theorem Map.IsIso.dual_map {P' Q' : Points.{u}} {B' : Bordism P' Q'} {B : Bordism P Q}
    {φ : Map B' B} (h : φ.IsIso) (x : (B'.copies n).Space) (y : (B'.copies (-n)).Space) :
    (h.copies 0).iso.map (B'.dual n x y) =
      B.dual n ((h.copies n).iso.map x) ((h.copies (-n)).iso.map y) := by
  rw [dual_apply, dual_apply, map_smul, Iso.map_one, Iso.map_map
    (h := (B'.copiesNeg n).trans (h.copies n).iso.opposite) fun _ => rfl,
    ← Iso.map_map (f := B'.copiesNeg n) (g := (h.copies n).iso.opposite) fun _ => rfl, Iso.dual_map]

theorem exists_dual_basis {ι : Type*} [Finite ι] (b : Basis ι ℝ (B.copies n).Space) :
    ∃ b' : Basis ι ℝ (B.copies (-n)).Space, ∀ i, B.dual n (b i) (b' i) =
      (B.copies 0).pieces.toSpace 1 ∧ ∀ j ≠ i, B.dual n (b i) (b' j) = 0 := by
  obtain ⟨b', hb⟩ := (B.copies n).pieces.exists_dual_basis b
  refine ⟨b'.map (.ofBijective _ (B.copiesNeg n).symm.bijective_map), fun i => ⟨?_, fun j hj => ?_⟩⟩
  · rw [dual_apply, b'.map_apply, LinearEquiv.ofBijective_apply, Iso.map_symm_map, (hb i).1,
      one_smul]
  · rw [dual_apply, b'.map_apply, LinearEquiv.ofBijective_apply, Iso.map_symm_map, (hb i).2 j hj,
      zero_smul]

/-- Without ends the Fock spaces for opposite degrees are lines that are dual to each other. -/
theorem bijective_dual [IsEmpty P.Point] [IsEmpty Q.Point] :
    Bijective (TensorProduct.lift (B.dual n)) := by
  have h (m : ℤ) : finrank ℝ (B.copies m).Space = 1 :=
    have : IsEmpty (B.copies m).pieces.End :=
      ⟨Sum.rec (fun p => isEmptyElim p.2) fun p => isEmptyElim p.2⟩
    (B.copies m).pieces.finrank_space
  refine OrzechProperty.bijective_of_surjective_of_finrank_le _ (fun z => ?_) (by
    rw [finrank_tensorProduct, h, h, h])
  have : IsEmpty (B.copies 0).pieces.Piece := ⟨fun x => isEmptyElim (α := Fin 0) x.1⟩
  obtain ⟨b', hb⟩ := B.exists_dual_basis n (finBasisOfFinrankEq ℝ _ (h n))
  obtain ⟨c, rfl, -⟩ := (B.copies 0).pieces.existsUnique_smul_one z
  exact ⟨c • (_ ⊗ₜ _), (map_smul _ _ _).trans (congrArg _ (hb 0).1)⟩

theorem dual_act_act {e : (B.copies (-n)).pieces.End} (he : e ≠ -e) (x : (B.copies n).Space)
    (y : (B.copies (-n)).Space) :
    B.dual n ((B.copies n).pieces.isEnds.act (.of ((B.copiesNeg n).onEnd e)) x)
      ((B.copies (-n)).pieces.isEnds.act (.of e) y) =
        B.dual n ((B.copies n).pieces.parity x) y := by
  rw [dual_apply, dual_apply, Iso.map_act]
  refine congrArg (· • _) ((B.copies n).pieces.dual_act_act (fun h => he ?_) _ _)
  exact (B.copiesNeg n).bijective_end.1 (h.trans ((B.copiesNeg n).end_neg e).symm)

namespace IsGluing

variable {B}

theorem glue_target_left {I : Bordism Q Q} {l : I.Piece → B.Piece} {r : B.Piece → B.Piece}
    (h : IsGluing I B B l r) (hr : ∀ x, r x = x) (q : Q.Point) (x : B.Space) :
    h.glue (I.pieces.toSpace (ExteriorAlgebra.ι ℝ (.of (I.target q)))) x = B.actTarget q x := by
  rw [← actTarget_one, h.glue_actTarget, h.one_glue hr]

theorem glue_target_right {I : Bordism P P} {l : B.Piece → B.Piece} {r : I.Piece → B.Piece}
    (h : IsGluing B I B l r) (hl : ∀ x, l x = x) (p : P.Point) (x : B.Space) :
    h.glue x (I.pieces.toSpace (ExteriorAlgebra.ι ℝ (.of (I.target p)))) =
      B.actSource p (B.pieces.parity x) := by
  have e := h.glue_act p (B.pieces.parity x) (I.pieces.toSpace 1)
  rw [h.glue_one hl, Space.parity_parity, actTarget_one] at e
  exact e.symm

end IsGluing

end Bordism

end Fock

end
