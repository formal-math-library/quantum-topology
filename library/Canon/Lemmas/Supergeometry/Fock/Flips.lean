import Canon.Lemmas.Supergeometry.Fock.Duality
import Canon.Lemmas.Supergeometry.Fock.Universal

/-!
# Changes of signs of pieces

The pairing of Fock spaces is compatible with gluing, up to the number of changes of signs.

## Main definitions

* `Fock.signs X`: the choices of a sign for every element of a set with an involution.
* `Fock.Pieces.flip A f`: the change of the signs of the pieces.

## Main results

* `Fock.Cut.dual_glue`: gluing both arguments of the pairing.
-/

open Module Function

noncomputable section

universe u

namespace Fock

section Signs

variable {X Y : Type*} [InvolutiveNeg X] [InvolutiveNeg Y]

/-- The element `x` with the sign `u`. -/
def signed (u : ℤˣ) (x : X) : X := if u = 1 then x else -x

theorem signed_one (x : X) : signed 1 x = x := if_pos rfl

theorem signed_neg_one (x : X) : signed (-1) x = -x := if_neg (by decide)

theorem map_signed {f : X → Y} (hf : ∀ x, f (-x) = -f x) (u : ℤˣ) (x : X) :
    f (signed u x) = signed u (f x) := by
  obtain rfl | rfl := Int.units_eq_one_or u
  · rw [signed_one, signed_one]
  · rw [signed_neg_one, signed_neg_one, hf]

theorem signed_signed (u v : ℤˣ) (x : X) : signed u (signed v x) = signed (u * v) x := by
  obtain rfl | rfl := Int.units_eq_one_or u
  · rw [signed_one, one_mul]
  · obtain rfl | rfl := Int.units_eq_one_or v
    · rw [signed_one, mul_one]
    · rw [signed_neg_one, signed_neg_one, neg_neg, neg_mul_neg, one_mul, signed_one]

theorem apply_signed {Z : Type*} {f : X → Z} (hf : ∀ x, f (-x) = f x) (u : ℤˣ) (x : X) :
    f (signed u x) = f x := by
  obtain rfl | rfl := Int.units_eq_one_or u
  · rw [signed_one]
  · rw [signed_neg_one, hf]

theorem Chain.of_signed (u : ℤˣ) (x : X) : of (signed u x) = ((u : ℤ) : ℝ) • of x := by
  obtain rfl | rfl := Int.units_eq_one_or u
  · rw [signed_one, Units.val_one, Int.cast_one, one_smul]
  · rw [signed_neg_one, of_neg, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_smul]

theorem ι_mul_map {V : Type*} [AddCommGroup V] [Module ℝ V] {φ : V →ₗ[ℝ] V} {u : V}
    (h : ∀ v, ∃ c : ℝ, φ v = v + c • u) (z : ExteriorAlgebra ℝ V) :
    ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.map φ z = ExteriorAlgebra.ι ℝ u * z := by
  induction z using induction with
  | one => rw [map_one]
  | smul r x hx => rw [map_smul, mul_smul_comm, mul_smul_comm, hx]
  | add x y hx hy => rw [map_add, mul_add, mul_add, hx, hy]
  | ι_mul v x hx =>
    obtain ⟨c, hc⟩ := h v
    have h₁ := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℝ) u v)
    rw [map_mul, ExteriorAlgebra.map_apply_ι, hc, map_add, map_smul, ← mul_assoc, mul_add,
      mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero, add_zero, ← mul_assoc, h₁, neg_mul,
      neg_mul, mul_assoc, mul_assoc, hx]

variable (X) in
/-- The choices of a sign for every element, the same for opposite ones. -/
def signs : Subgroup (X → ℤˣ) where
  carrier := {f | ∀ x, f (-x) = f x}
  mul_mem' hf hg x := congrArg₂ (· * ·) (hf x) (hg x)
  one_mem' _ := rfl
  inv_mem' hf x := congrArg Inv.inv (hf x)

instance [Finite X] : Fintype (signs X) := .ofFinite _

end Signs

namespace Pieces

variable (A : Pieces.{u})

theorem sub_fill_mem (z : ExteriorAlgebra ℝ (Chain A.Piece)) :
    z - A.fill z ∈ relations (functionals (vanishing A.piece)) :=
  A.exists_isClosedPieces.choose_spec.sub_mem A.isEnds.map_neg z

theorem fill_fill (z : ExteriorAlgebra ℝ (Chain A.Piece)) : A.fill (A.fill z) = A.fill z := by
  have := A.relations_le_ker_fill (A.sub_fill_mem z)
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
  exact this.symm

theorem toSpace_fill (z : ExteriorAlgebra ℝ (Chain A.Piece)) :
    A.toSpace (A.fill z) = A.toSpace z :=
  (sub_eq_zero.1 ((map_sub A.toSpace _ _).symm.trans
    ((Submodule.Quotient.mk_eq_zero _).2 (A.sub_fill_mem z)))).symm

/-- The change of the signs of the pieces. -/
def flip (f : signs A.Piece) : Iso A A where
  onPiece x := signed (f.1 x) x
  onEnd e := signed (f.1 (A.piece e)) e
  piece_neg x := by rw [f.2, map_signed (f := Neg.neg) fun _ => rfl]
  end_neg e := by rw [A.isEnds.map_neg, f.2, map_signed (f := Neg.neg) fun _ => rfl]
  bijective_piece := Involutive.bijective fun x => by
    rw [apply_signed f.2, signed_signed, Int.units_mul_self, signed_one]
  bijective_end := Involutive.bijective fun e => by
    rw [map_signed A.isEnds.map_neg, apply_signed f.2, signed_signed, Int.units_mul_self,
      signed_one]
  piece_end _ := map_signed A.isEnds.map_neg _ _
  sign_end _ := apply_signed A.isEnds.sign_neg _ _

theorem flip_flip (f g : signs A.Piece) (x : A.Piece) :
    (A.flip f).onPiece ((A.flip g).onPiece x) = (A.flip (f * g)).onPiece x :=
  (congrArg (signed · _) (apply_signed f.2 _ x)).trans (signed_signed _ _ x)

end Pieces

namespace Cut

variable {A B : Pieces.{u}}

/-- The same way to glue the pieces with the opposite signs. -/
def opposite (c : Cut A B) : Cut A.opposite B.opposite where
  Joint := c.Joint
  fst := c.fst
  snd := c.snd
  outer := c.outer
  proj := c.proj
  isCut :=
    { c.isCut with
      isEnds := A.opposite.isEnds
      sign_snd p := congrArg _ (c.isCut.sign_snd p) }
  sign_outer e := congrArg _ (c.sign_outer e)

variable (c : Cut A B)

/-- The choice of signs for the pieces given by one for the glued pieces. -/
def pull (u : signs B.Piece) : signs A.Piece :=
  ⟨u.1 ∘ c.proj, fun x => (congrArg u.1 (c.isCut.proj_neg x)).trans (u.2 _)⟩

theorem injective_pull : Injective c.pull := fun _ _ h =>
  Subtype.ext (c.isCut.surjective.injective_comp_right (congrArg Subtype.val h))

/-- Changes of signs of the glued pieces commute with gluing. -/
theorem glue_flip (u : signs B.Piece) (z : A.Space) :
    c.glue ((A.flip (c.pull u)).map z) = (B.flip u).map (c.glue z) := by
  refine glue_map (fun x => map_signed c.isCut.proj_neg _ _) (fun p =>
    ⟨signed (c.pull u |>.1 (A.piece (c.fst p))) p, (map_signed c.isCut.fst_neg _ _).symm,
      Eq.trans ?_ (map_signed c.isCut.snd_neg _ _).symm⟩) z
  exact congrArg (fun x => signed (u.1 x) (c.snd p)) (c.isCut.proj_eq p).symm

/-- A choice of signs is one for the glued pieces if it agrees on the pieces that are glued. -/
theorem mem_range_pull {f : signs A.Piece}
    (h : ∀ p, f.1 (A.piece (c.fst p)) = f.1 (A.piece (c.snd p))) : f ∈ Set.range c.pull := by
  obtain ⟨u, hu⟩ := c.isCut.exists_eq (fun x => ((f.1 x : ℤ) : ℝ)) fun p => by rw [h]
  obtain ⟨r, hr⟩ := c.isCut.surjective.hasRightInverse
  have key {x y} (h : c.proj x = c.proj y) : f.1 x = f.1 y :=
    Units.ext (Int.cast_injective ((hu x).trans ((congrArg u h).trans (hu y).symm)))
  refine ⟨⟨f.1 ∘ r, fun ξ => ?_⟩, Subtype.ext (funext fun x => key (hr _))⟩
  exact (key (by rw [hr, c.isCut.proj_neg, hr])).trans (f.2 (r ξ))

variable {c} {z : A.Space}

theorem act_flip (f : signs A.Piece) (e : A.End) (z : A.Space) :
    A.isEnds.act (.of e) ((A.flip f).map z) =
      ((f.1 (A.piece e) : ℤ) : ℝ) • (A.flip f).map (A.isEnds.act (.of e) z) := by
  have h := (A.flip f).map_act e z
  have h₁ : A.isEnds.act (.of ((A.flip f).onEnd e)) =
      ((f.1 (A.piece e) : ℤ) : ℝ) • A.isEnds.act (.of e) :=
    (congrArg A.isEnds.action (Chain.of_signed _ e)).trans (map_smul _ _ _)
  rw [h, h₁, LinearMap.smul_apply, smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, Int.cast_one, one_smul]

theorem glue_flip_eq_zero (hc : ∀ p, c.fst p ≠ -c.fst p)
    (hz : ∀ p, A.isEnds.act (.of (c.fst p)) z = -A.isEnds.act (.of (c.snd p)) z)
    {f : signs A.Piece} (hf : f ∉ Set.range c.pull) : c.glue ((A.flip f).map z) = 0 := by
  obtain ⟨p, hp⟩ := not_forall.1 fun h => hf (c.mem_range_pull h)
  have hp' : f.1 (A.piece (c.snd p)) = -f.1 (A.piece (c.fst p)) :=
    Int.units_ne_iff_eq_neg.1 (Ne.symm hp)
  have h : A.isEnds.act (.of (c.fst p)) ((A.flip f).map z) =
      A.isEnds.act (.of (c.snd p)) ((A.flip f).map z) := by
    rw [act_flip, act_flip, hz, hp', map_neg, Units.val_neg, Int.cast_neg, neg_smul, smul_neg]
  have hs : c.snd p ≠ -c.snd p := fun e => hc p (by
    rw [← c.isCut.fst_neg, ← c.isCut.injective_snd (e.trans (c.isCut.snd_neg p).symm)])
  have h₁ := c.isCut.glue_act_fst p (A.isEnds.act (.of (c.fst p)) ((A.flip f).map z))
  rw [A.act_self (hc p), h, A.act_self hs, c.isCut.sign_snd, map_smul, map_smul, neg_neg, neg_smul,
    neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_smul] at h₁
  exact (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero (A.isEnds.ne_zero _))).1 h₁

/-- The pairing of the glued arguments, summed over the changes of signs. -/
def pairSum (c : Cut A B) : A.Space →ₗ[ℝ] A.opposite.Space →ₗ[ℝ] ℝ :=
  ∑ f : signs A.Piece, B.dual.compl₁₂ (c.glue ∘ₗ (A.flip f).map)
    (c.opposite.glue ∘ₗ (A.flip f).opposite.map)

theorem pairSum_apply (z : A.Space) (z' : A.opposite.Space) : c.pairSum z z' =
    ∑ f : signs A.Piece, B.dual (c.glue ((A.flip f).map z))
      (c.opposite.glue ((A.flip f).opposite.map z')) := by
  simp only [pairSum, LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply]

theorem pairSum_eq (hc : ∀ p, c.fst p ≠ -c.fst p)
    (hz : ∀ p, A.isEnds.act (.of (c.fst p)) z = -A.isEnds.act (.of (c.snd p)) z)
    (z' : A.opposite.Space) : c.pairSum z z' =
      Nat.card (signs B.Piece) * B.dual (c.glue z) (c.opposite.glue z') := by
  rw [pairSum_apply, ← Fintype.sum_of_injective c.pull c.injective_pull
    (fun _ => B.dual (c.glue z) (c.opposite.glue z')) _ (fun f hf => ?_) fun u => ?_]
  · simp
  · rw [glue_flip_eq_zero hc hz hf, map_zero, LinearMap.zero_apply]
  · refine (((B.flip u).dual_map _ _).symm.trans ?_)
    rw [← c.glue_flip]
    exact congrArg (B.dual _) (c.opposite.glue_flip u z').symm

variable (c)

/-- The section `σ` chooses the piece `r ξ` for each of the glued pieces `ξ`. -/
structure IsChoice (r : B.Piece → A.Piece) (σ : Chain B.Piece →ₗ[ℝ] Chain A.Piece) : Prop where
  isSection : c.isCut.IsSection σ
  proj_apply : ∀ ξ, c.proj (r ξ) = ξ
  apply_neg : ∀ ξ, ξ ≠ -ξ → r (-ξ) = -r ξ
  apply_of : ∀ ξ, ξ ≠ -ξ → σ (.of ξ) = .of (r ξ)

theorem exists_isChoice : ∃ r σ, c.IsChoice r σ := by
  classical
  obtain ⟨r, hr⟩ := c.isCut.surjective.hasRightInverse
  let r' : B.Piece → A.Piece := fun ξ => if WellOrderingRel ξ (-ξ) then r ξ else -r (-ξ)
  have hr' (ξ) (h : ξ ≠ -ξ) : r' (-ξ) = -r' ξ := by
    dsimp only [r']
    rw [neg_neg]
    rcases trichotomous_of WellOrderingRel ξ (-ξ) with h' | h' | h'
    · rw [if_pos h', if_neg (asymm h')]
    · exact (h h').elim
    · rw [if_pos h', if_neg (asymm h'), neg_neg]
  obtain ⟨σ, hσ, hσ'⟩ := c.isCut.exists_isSection r' fun ξ => by
    dsimp only [r']
    split_ifs
    exacts [hr ξ, by rw [c.isCut.proj_neg, hr, neg_neg]]
  refine ⟨r', σ, hσ, fun ξ => ?_, hr', fun ξ h => hσ' ξ (hr' ξ h)⟩
  dsimp only [r']
  split_ifs
  exacts [hr ξ, by rw [c.isCut.proj_neg, hr, neg_neg]]

namespace IsChoice

variable {c} {r : B.Piece → A.Piece} {σ : Chain B.Piece →ₗ[ℝ] Chain A.Piece} (h : c.IsChoice r σ)

include h

/-- The choice of signs for the glued pieces given by one for the chosen pieces. -/
def signs (f : signs A.Piece) : signs B.Piece :=
  ⟨f.1 ∘ r, fun ξ => by
    by_cases hξ : ξ = -ξ
    · rw [← hξ]
    · exact (congrArg f.1 (h.apply_neg ξ hξ)).trans (f.2 _)⟩

theorem flip_comp (f : Fock.signs A.Piece) :
    (A.flip f).onChain ∘ₗ σ = σ ∘ₗ (B.flip (h.signs f)).onChain := Chain.hom_ext fun ξ => by
  by_cases hξ : ξ = -ξ
  · simp only [Chain.of_eq_zero hξ, map_zero]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, h.apply_of ξ hξ, Chain.map_of, Chain.map_of]
    exact (Chain.of_signed _ _).trans ((congrArg _ (h.apply_of ξ hξ).symm).trans
      ((map_smul σ _ _).symm.trans (congrArg σ (Chain.of_signed _ _).symm)))

theorem form_apply (v w : Chain B.Piece) : Chain.form (σ v) (σ w) = Chain.form v w := by
  refine LinearMap.congr_fun (LinearMap.congr_fun (Chain.hom_ext fun ξ => ?_ :
    Chain.form.compl₁₂ σ σ = Chain.form) v) w
  by_cases hξ : ξ = -ξ
  · rw [Chain.of_eq_zero hξ, map_zero, map_zero]
  · have h₁ := h.isSection.coeff_comp (η := r ξ) (by rw [h.proj_apply, h.apply_of ξ hξ])
      (by rwa [h.proj_apply])
    rw [h.proj_apply] at h₁
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.compl₁₂_apply, h.apply_of ξ hξ, Chain.form_of, Chain.form_of, ← h₁]
    rfl

/-- Pieces without ends are not glued. -/
theorem fill_map {w : ExteriorAlgebra ℝ (Chain B.Piece)} (hw : B.fill w = w) :
    A.fill (ExteriorAlgebra.map σ w) = ExteriorAlgebra.map σ w := by
  obtain ⟨L, hL⟩ := A.exists_isClosedPieces
  obtain ⟨M, hM⟩ := B.exists_isClosedPieces
  rw [Pieces.fill_eq hL]
  refine occupied_prod_eq_self (fun x hx => ((hL x).1 hx).1) fun x hx => ?_
  obtain ⟨hx, hx'⟩ := (hL x).1 hx
  have key {y} (hy : c.proj y = c.proj x) : y = x := by
    classical
    obtain ⟨u, hu⟩ := c.isCut.exists_eq (fun y => if y = x then 1 else 0) fun p => by
      rw [if_neg (hx' _), if_neg (hx' _)]
    by_contra hyx
    have h₁ := (hu y).trans ((congrArg u hy).trans (hu x).symm)
    rw [if_neg hyx, if_pos rfl] at h₁
    exact zero_ne_one h₁
  have h₁ : c.proj x ≠ -c.proj x := fun e =>
    hx (key ((c.isCut.proj_neg x).trans e.symm)).symm
  have h₂ : c.proj x ∈ M := (hM _).2 ⟨h₁, fun e he =>
    hx' _ (key ((c.isCut.proj_outer e).trans he))⟩
  rw [← key (h.proj_apply (c.proj x)), ← h.apply_of _ h₁, ← ExteriorAlgebra.map_apply_ι, ← map_mul,
    ← hw, Pieces.fill_eq hM, ι_mul_occupied _ h₂, map_zero]

theorem flip_map (f : Fock.signs A.Piece) (w : ExteriorAlgebra ℝ (Chain B.Piece)) :
    c.glue ((A.flip f).map (A.toSpace (ExteriorAlgebra.map σ w))) =
      (B.flip (h.signs f)).map (B.toSpace w) := by
  have e : push (A.flip f).onPiece (A.flip f).piece_neg (ExteriorAlgebra.map σ w) =
      ExteriorAlgebra.map σ (ExteriorAlgebra.map (B.flip (h.signs f)).onChain w) := by
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      ExteriorAlgebra.map_comp_map, h.flip_comp]
  exact (congrArg (fun z => c.glue (A.toSpace z)) e).trans (h.isSection.glue_map _)

theorem opposite : c.opposite.IsChoice r σ :=
  ⟨⟨h.isSection.proj_comp, h.isSection.mem_span⟩, h.proj_apply, h.apply_neg, h.apply_of⟩

theorem pairSum_map (w w' : ExteriorAlgebra ℝ (Chain B.Piece)) :
    c.pairSum (A.toSpace (ExteriorAlgebra.map σ w))
      (A.opposite.toSpace (ExteriorAlgebra.map σ w')) =
        Nat.card (Fock.signs A.Piece) * B.dual (B.toSpace w) (B.opposite.toSpace w') := by
  have key (f) : B.dual (c.glue ((A.flip f).map (A.toSpace (ExteriorAlgebra.map σ w))))
      (c.opposite.glue ((A.flip f).opposite.map (A.opposite.toSpace (ExteriorAlgebra.map σ w')))) =
        B.dual (B.toSpace w) (B.opposite.toSpace w') :=
    (congrArg₂ (fun z z' => B.dual z z') (h.flip_map f w) (h.opposite.flip_map f w')).trans
      ((B.flip (h.signs f)).dual_map _ _)
  rw [pairSum_apply, Finset.sum_congr rfl fun f _ => key f]
  simp

variable {x : A.Piece} (hx : ∀ ξ, ξ ≠ -ξ → r ξ ≠ x)

include hx

theorem ne_neg {ξ : B.Piece} (hξ : ξ ≠ -ξ) : r ξ ≠ -x := fun e =>
  hx (-ξ) (fun e' => hξ (by rwa [neg_neg, eq_comm] at e')) (by rw [h.apply_neg ξ hξ, e, neg_neg])

theorem coeff_comp : Chain.coeff x ∘ₗ σ = 0 := Chain.hom_ext fun ξ => by
  by_cases hξ : ξ = -ξ
  · rw [Chain.of_eq_zero hξ, map_zero, map_zero]
  · rw [LinearMap.comp_apply, h.apply_of ξ hξ, LinearMap.zero_apply]
    exact Chain.coeff_of_ne (hx ξ hξ).symm fun e => h.ne_neg hx hξ (by rw [e, neg_neg])

/-- Products that contain a piece which is not chosen do not count. -/
theorem pairSum_ι_mul (y : ExteriorAlgebra ℝ (Chain A.Piece))
    (w : ExteriorAlgebra ℝ (Chain B.Piece)) :
    c.pairSum (A.toSpace (ExteriorAlgebra.ι ℝ (.of x) * y))
      (A.opposite.toSpace (ExteriorAlgebra.map σ w)) = 0 := by
  classical
  let δ : Fock.signs A.Piece := ⟨fun y => if y = x ∨ y = -x then -1 else 1, fun y => by
    refine if_congr ?_ rfl rfl
    rw [neg_inj, neg_eq_iff_eq_neg, or_comm]⟩
  have hx' : (A.flip δ).onPiece x = -x := by
    exact (congrArg (signed · x) (if_pos (.inl rfl))).trans (signed_neg_one x)
  have hδ (v : Chain A.Piece) : ∃ c : ℝ, (A.flip δ).onChain v = v + c • .of x := by
    suffices (A.flip δ).onChain v - v ∈ Submodule.span ℝ {Chain.of x} by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
      exact ⟨c, (eq_add_of_sub_eq' hc.symm)⟩
    refine Chain.apply_mem ((A.flip δ).onChain - .id) (fun y => ?_) v
    rw [LinearMap.sub_apply, LinearMap.id_apply, Chain.map_of]
    by_cases hy : y = x ∨ y = -x
    · have h₁ : Chain.of y ∈ Submodule.span ℝ {Chain.of x} := by
        rcases hy with rfl | rfl
        · exact Submodule.mem_span_singleton_self _
        · rw [Chain.of_neg]
          exact neg_mem (Submodule.mem_span_singleton_self _)
      refine sub_mem ?_ h₁
      exact (Chain.of_signed _ y).symm ▸ Submodule.smul_mem _ _ h₁
    · have : (A.flip δ).onPiece y = y := (congrArg (signed · y) (if_neg hy)).trans (signed_one y)
      rw [this, sub_self]
      exact zero_mem _
  have h₁ : (A.flip δ).map (A.toSpace (ExteriorAlgebra.ι ℝ (.of x) * y)) =
      -A.toSpace (ExteriorAlgebra.ι ℝ (.of x) * y) := by
    rw [Iso.map_mk, map_mul, ExteriorAlgebra.map_apply_ι, Chain.map_of, hx', Chain.of_neg, map_neg,
      neg_mul, ι_mul_map hδ, map_neg]
  have h₂ : (A.flip δ).opposite.map (A.opposite.toSpace (ExteriorAlgebra.map σ w)) =
      A.opposite.toSpace (ExteriorAlgebra.map σ w) := by
    have e : (A.flip δ).onChain ∘ₗ σ = σ := Chain.hom_ext fun ξ => by
      by_cases hξ : ξ = -ξ
      · rw [Chain.of_eq_zero hξ, map_zero, map_zero]
      · have hδ : ¬ (r ξ = x ∨ r ξ = -x) := not_or.2 ⟨hx ξ hξ, h.ne_neg hx hξ⟩
        rw [LinearMap.comp_apply, h.apply_of ξ hξ, Chain.map_of]
        exact congrArg Chain.of ((congrArg (signed · (r ξ)) (if_neg hδ)).trans (signed_one _))
    have e' : ExteriorAlgebra.map (A.flip δ).onChain (ExteriorAlgebra.map σ w) =
        ExteriorAlgebra.map σ w := by
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, e]
    exact congrArg A.opposite.toSpace e'
  have h₃ (f : Fock.signs A.Piece) (z : A.Space) :
      (A.flip (f * δ)).map z = (A.flip f).map ((A.flip δ).map z) :=
    (Iso.map_map (A.flip_flip f δ) z).symm
  have h₄ (f : Fock.signs A.Piece) (z : A.opposite.Space) :
      (A.flip (f * δ)).opposite.map z = (A.flip f).opposite.map ((A.flip δ).opposite.map z) :=
    (Iso.map_map (A.flip_flip f δ) z).symm
  have key := c.pairSum_apply (A.toSpace (ExteriorAlgebra.ι ℝ (.of x) * y))
    (A.opposite.toSpace (ExteriorAlgebra.map σ w))
  rw [← Equiv.sum_comp (Equiv.mulRight δ)] at key
  simp only [Equiv.coe_mulRight, h₃, h₄, h₁, h₂, map_neg, LinearMap.neg_apply,
    Finset.sum_neg_distrib, ← pairSum_apply] at key
  exact self_eq_neg.1 key

theorem dual_ι_mul (y : ExteriorAlgebra ℝ (Chain A.Piece)) {w : ExteriorAlgebra ℝ (Chain B.Piece)}
    (hw : B.fill w = w) : A.dual (A.toSpace (ExteriorAlgebra.ι ℝ (.of x) * y))
      (A.opposite.toSpace (ExteriorAlgebra.map σ w)) = 0 := by
  rw [Pieces.dual_mk, h.fill_map hw, pairing_ι_mul, Chain.form_of, involute_map, ← map_contract,
    h.coeff_comp hx, map_zero, LinearMap.zero_apply, map_zero, map_zero, neg_zero]

omit hx

/-- The exterior algebra consists of products of chosen pieces and of products that contain a piece
which is not chosen. -/
theorem mem_of_map_mem {N : Submodule ℝ (ExteriorAlgebra ℝ (Chain A.Piece))}
    (h₁ : ∀ w, ExteriorAlgebra.map σ w ∈ N)
    (h₂ : ∀ x, (∀ ξ, ξ ≠ -ξ → r ξ ≠ x) → ∀ y, ExteriorAlgebra.ι ℝ (.of x) * y ∈ N)
    (z : ExteriorAlgebra ℝ (Chain A.Piece)) : z ∈ N := by
  classical
  let f : A.Piece → Chain B.Piece := fun x => if r (c.proj x) = x then .of (c.proj x) else 0
  have hf (x) : f (-x) = -f x := by
    dsimp only [f]
    by_cases hx : c.proj x = -c.proj x
    · rw [c.isCut.proj_neg, ← hx, Chain.of_eq_zero hx, ite_self, ite_self, neg_zero]
    · rw [c.isCut.proj_neg, h.apply_neg _ hx, neg_inj, Chain.of_neg]
      split_ifs
      exacts [rfl, neg_zero.symm]
  have hp : Chain.lift f hf ∘ₗ σ = .id := Chain.hom_ext fun ξ => by
    by_cases hξ : ξ = -ξ
    · rw [Chain.of_eq_zero hξ, map_zero, map_zero]
    · rw [LinearMap.comp_apply, h.apply_of ξ hξ, Chain.lift_of]
      refine (if_pos ?_).trans (congrArg Chain.of (h.proj_apply ξ))
      rw [h.proj_apply]
  have key := sub_map_map_mem hp (N := N) (fun v hv y => ?_) z
  · exact (congrArg (· ∈ N) (sub_add_cancel _ _)).mp (add_mem key (h₁ _))
  · have h₃ := Chain.apply_mem (N := N) ((LinearMap.mul ℝ _).flip y ∘ₗ ExteriorAlgebra.ι ℝ ∘ₗ
      (.id - σ ∘ₗ Chain.lift f hf)) (fun x => ?_) v
    · change ExteriorAlgebra.ι ℝ (v - σ (Chain.lift f hf v)) * y ∈ N at h₃
      rwa [hv, map_zero, sub_zero] at h₃
    · change ExteriorAlgebra.ι ℝ (.of x - σ (Chain.lift f hf (.of x))) * y ∈ N
      rw [Chain.lift_of]
      by_cases hx : ∃ ξ, ξ ≠ -ξ ∧ r ξ = x
      · obtain ⟨ξ, hξ, rfl⟩ := hx
        have : f (r ξ) = .of ξ := (if_pos (by rw [h.proj_apply])).trans (by rw [h.proj_apply])
        rw [this, h.apply_of ξ hξ, sub_self, map_zero, zero_mul]
        exact zero_mem N
      · have : f x = 0 := ite_eq_right_iff.2 fun e =>
          Chain.of_eq_zero (not_not.1 fun hx' => hx ⟨_, hx', e⟩)
        rw [this, map_zero, sub_zero]
        exact h₂ x (fun ξ hξ e => hx ⟨ξ, hξ, e⟩) y

theorem pairSum_eq_dual {w : ExteriorAlgebra ℝ (Chain B.Piece)} (hw : B.fill w = w) (z : A.Space) :
    c.pairSum z (A.opposite.toSpace (ExteriorAlgebra.map σ w)) = Nat.card (Fock.signs A.Piece) *
      A.dual z (A.opposite.toSpace (ExteriorAlgebra.map σ w)) := by
  obtain ⟨z, rfl⟩ := A.toSpace_surjective z
  let w' := A.opposite.toSpace (ExteriorAlgebra.map σ w)
  refine sub_eq_zero.1 (h.mem_of_map_mem (N := LinearMap.ker ((c.pairSum.flip w' -
    (Nat.card (Fock.signs A.Piece) : ℝ) • A.dual.flip w') ∘ₗ A.toSpace)) (fun y => ?_)
      (fun x hx y => ?_) z)
  · refine sub_eq_zero.2 ((h.pairSum_map y w).trans (congrArg _ ?_))
    rw [Pieces.dual_mk, hw]
    refine (pairing_map h.form_apply y w).symm.trans ?_
    exact congrArg _ (h.fill_map hw).symm
  · refine sub_eq_zero.2 ((h.pairSum_ι_mul hx y w).trans ?_)
    exact (mul_eq_zero_of_right _ (h.dual_ι_mul hx y hw)).symm

end IsChoice

variable {c}

theorem dual_act_fst (hz : ∀ p, A.isEnds.act (.of (c.fst p)) z = -A.isEnds.act (.of (c.snd p)) z)
    (p : c.Joint) (z' : A.opposite.Space) :
    A.dual z (A.opposite.isEnds.act (.of (c.fst p)) z') =
      A.dual z (A.opposite.isEnds.act (.of (c.snd p)) z') := by
  have key (e : A.End) : A.dual z (A.opposite.isEnds.act (.of e) z') =
      -(A.sign e * A.dual (A.parity (A.isEnds.act (.of e) z)) z') := by
    have h := A.dual_act e (A.parity z) z'
    rw [Space.parity_parity] at h
    rw [A.isEnds.parity_act, map_neg, LinearMap.neg_apply, h, mul_neg, neg_neg, ← mul_assoc,
      A.isEnds.sign_mul_self, one_mul]
  rw [key, key, hz, c.isCut.sign_snd, map_neg, map_neg, LinearMap.neg_apply, mul_neg, neg_mul]

/-- The pairing of glued arguments, one of which is invariant at the points where the pieces are
glued. -/
theorem dual_glue (hc : ∀ p, c.fst p ≠ -c.fst p)
    (hz : ∀ p, A.isEnds.act (.of (c.fst p)) z = -A.isEnds.act (.of (c.snd p)) z)
    (z' : A.opposite.Space) :
    Nat.card (signs B.Piece) * B.dual (c.glue z) (c.opposite.glue z') =
      Nat.card (signs A.Piece) * A.dual z z' := by
  obtain ⟨r, σ, h⟩ := c.exists_isChoice
  obtain ⟨y, rfl⟩ := A.opposite.toSpace_surjective z'
  let w₀ : ExteriorAlgebra ℝ (Chain B.Piece) := c.opposite.isCut.reduce y
  have h₁ : A.dual z (A.opposite.toSpace y) =
      A.dual z (A.opposite.toSpace (ExteriorAlgebra.map σ (B.fill w₀))) := by
    refine (h.opposite.isSection.apply_eq (F := A.dual z) (dual_act_fst hz) y).trans ?_
    have h₂ := c.opposite.isCut.relations_cut_le_ker (F := A.dual z) (dual_act_fst hz)
      (map_mem h.isSection.proj_comp (fun _ => c.opposite.isCut.mem_cut_of_mem_vanishing)
        (B.sub_fill_mem w₀))
    rw [map_sub] at h₂
    exact sub_eq_zero.1 ((map_sub (A.dual z ∘ₗ A.opposite.toSpace) _ _).symm.trans h₂)
  have h₂ : c.opposite.glue (A.opposite.toSpace y) =
      c.opposite.glue (A.opposite.toSpace (ExteriorAlgebra.map σ (B.fill w₀))) :=
    (B.toSpace_fill w₀).symm.trans (h.opposite.isSection.glue_map _).symm
  rw [h₁, h₂, ← h.pairSum_eq_dual (B.fill_fill w₀), pairSum_eq hc hz]

end Cut

end Fock

end
