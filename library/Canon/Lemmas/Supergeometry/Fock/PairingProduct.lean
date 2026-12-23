import Canon.Lemmas.Supergeometry.Fock.Flips

/-!
# Pairings of products

The pairing of the Fock spaces of a disjoint union is the product of those of its parts.

## Main definitions

* `Fock.Iso.pair i`: the pairing of the Fock spaces of `A` and of pieces with the opposite signs,
  multiplied by the number of changes of signs of `A`.
-/

open Module Function

noncomputable section

universe u

namespace Fock

section Exterior

variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V₁] [Module ℝ V₁]
  [AddCommGroup V₂] [Module ℝ V₂] {g : V →ₗ[ℝ] Dual ℝ V} {g₁ : V₁ →ₗ[ℝ] Dual ℝ V₁}
  {g₂ : V₂ →ₗ[ℝ] Dual ℝ V₂} {i : V₁ →ₗ[ℝ] V} {j : V₂ →ₗ[ℝ] V}

theorem contract_map_eq_zero {f : Dual ℝ V} (hf : f ∘ₗ i = 0) (z : ExteriorAlgebra ℝ V₁) :
    contract f (ExteriorAlgebra.map i z) = 0 := by
  rw [← map_contract, hf, map_zero, LinearMap.zero_apply, map_zero]

theorem mul_ι (z : ExteriorAlgebra ℝ V) (v : V) :
    z * ExteriorAlgebra.ι ℝ v = ExteriorAlgebra.ι ℝ v * CliffordAlgebra.involute z := by
  rw [ι_mul_comm, CliffordAlgebra.involute_involute]

/-- The pairing of products for two orthogonal summands. -/
theorem pairing_mul (hg : ∀ v w, g v w = g w v) (h₁ : ∀ v w, g (i v) (i w) = g₁ v w)
    (h₂ : ∀ v w, g (j v) (j w) = g₂ v w) (h₀ : ∀ v w, g (j v) (i w) = 0)
    (z : ExteriorAlgebra ℝ V₁) (w : ExteriorAlgebra ℝ V₂) {z' : ExteriorAlgebra ℝ V₁} {c : ℝ}
    (hc : c * c = 1) (hz : CliffordAlgebra.involute z' = c • z') (w' : ExteriorAlgebra ℝ V₂) :
    pairing g (ExteriorAlgebra.map i z * ExteriorAlgebra.map j w)
      (ExteriorAlgebra.map i z' * ExteriorAlgebra.map j w') =
        pairing g₁ z z' * pairing g₂ (ExteriorAlgebra.map (c • .id) w) w' := by
  have hi (u) : g (j u) ∘ₗ i = 0 := LinearMap.ext (h₀ u)
  have hj (u) : g (j u) ∘ₗ j = g₂ u := LinearMap.ext (h₂ u)
  induction w using induction generalizing z w' with
  | one =>
    rw [map_one, map_one, mul_one, pairing_one]
    induction w' using induction with
    | one => rw [map_one, map_one, mul_one, mul_one, pairing_map h₁]
    | smul r x hx => rw [map_smul, map_smul, mul_smul_comm, map_smul, hx, smul_eq_mul, smul_eq_mul,
        mul_left_comm]
    | add x y hx hy => rw [map_add, map_add, mul_add, map_add, hx, hy, mul_add]
    | ι_mul v x hx =>
      have h := pairing_contract hg (j v) (ExteriorAlgebra.map i z) (CliffordAlgebra.involute
        (CliffordAlgebra.involute (ExteriorAlgebra.map i z') * ExteriorAlgebra.map j x))
      rw [contract_map_eq_zero (hi v), map_zero, LinearMap.zero_apply,
        CliffordAlgebra.involute_involute] at h
      rw [algebraMapInv_ι_mul, mul_zero, map_mul (ExteriorAlgebra.map j),
        ExteriorAlgebra.map_apply_ι, ← mul_assoc, mul_ι, mul_assoc, ← h]
  | smul r x hx => simp only [map_smul, mul_smul_comm, LinearMap.smul_apply, hx, smul_eq_mul,
      mul_left_comm]
  | add x y hx hy => simp only [map_add, mul_add, LinearMap.add_apply, hx, hy]
  | ι_mul u x hx =>
    have hz' := pairing_involute (g := g₁) z z'
    rw [hz, map_smul, smul_eq_mul] at hz'
    rw [map_mul (ExteriorAlgebra.map j), ExteriorAlgebra.map_apply_ι, ← mul_assoc, mul_ι, mul_assoc,
      pairing_ι_mul, map_mul CliffordAlgebra.involute, involute_map i z', involute_map j w',
      involute_map i z, hz, map_smul, smul_mul_assoc, map_smul, contract_mul,
      contract_map_eq_zero (hi u), zero_mul, zero_add, involute_map i z', hz,
      map_smul (ExteriorAlgebra.map i), smul_mul_assoc, map_smul, map_smul, smul_smul, hc, one_smul,
      ← map_contract, hj, hx, hz',
      map_mul (ExteriorAlgebra.map (c • LinearMap.id)), ExteriorAlgebra.map_apply_ι,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_mul_assoc, map_smul,
      LinearMap.smul_apply, pairing_ι_mul, smul_eq_mul]
    ring

theorem map_neg_one_pow {p q : ℕ} {z : ExteriorAlgebra ℝ V}
    (hz : CliffordAlgebra.involute z = (-1 : ℝ) ^ p • z) :
    ExteriorAlgebra.map ((-1 : ℝ) ^ q • .id) z = (-1 : ℝ) ^ (p * q) • z := by
  rcases Nat.even_or_odd q with hq | hq
  · rw [mul_comm, pow_mul, hq.neg_one_pow, one_pow, one_smul, one_smul, ExteriorAlgebra.map_id,
      AlgHom.id_apply]
  · rw [mul_comm, pow_mul, hq.neg_one_pow, ← hz, neg_one_smul]
    clear hz
    induction z using induction with
    | one => rw [map_one, map_one]
    | smul r x hx => rw [map_smul, map_smul, hx]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | ι_mul v x hx => rw [map_mul, map_mul, hx, involute_ι, ExteriorAlgebra.map_apply_ι,
        LinearMap.neg_apply, LinearMap.id_apply, map_neg]

end Exterior

section Chain

variable {X Y : Type*} [InvolutiveNeg X] [InvolutiveNeg Y]

theorem Chain.form_map {f : X → Y} (hf : ∀ x, f (-x) = -f x) (hi : Injective f) (v w : Chain X) :
    form (map f hf v) (map f hf w) = form v w :=
  LinearMap.congr_fun (LinearMap.congr_fun (hom_ext fun x => LinearMap.ext fun w => by
    rw [LinearMap.compl₁₂_apply, map_of, form_of, form_of, coeff_map hf hi] :
      form.compl₁₂ (map f hf) (map f hf) = form) v) w

theorem card_signs {f : X → Y} (hf : ∀ x, f (-x) = -f x) (hb : Bijective f) :
    Nat.card (signs X) = Nat.card (signs Y) := by
  obtain ⟨g, hg, hg'⟩ := bijective_iff_has_inverse.1 hb
  have hn (y) : g (-y) = -g y := hb.1 (by rw [hg', hf, hg'])
  exact Nat.card_congr
    { toFun u := ⟨u.1 ∘ g, fun y => (congrArg u.1 (hn y)).trans (u.2 _)⟩
      invFun u := ⟨u.1 ∘ f, fun x => (congrArg u.1 (hf x)).trans (u.2 _)⟩
      left_inv u := Subtype.ext (funext fun x => congrArg u.1 (hg x))
      right_inv u := Subtype.ext (funext fun y => congrArg u.1 (hg' y)) }

end Chain

attribute [local instance] sumNeg

theorem card_signs_sum (X Y : Type*) [InvolutiveNeg X] [InvolutiveNeg Y] :
    Nat.card (signs (X ⊕ Y)) = Nat.card (signs X) * Nat.card (signs Y) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun u := (⟨u.1 ∘ .inl, fun x => u.2 (.inl x)⟩, ⟨u.1 ∘ .inr, fun x => u.2 (.inr x)⟩)
      invFun u := ⟨Sum.elim u.1.1 u.2.1, by
        rintro (x | x)
        exacts [u.1.2 x, u.2.2 x]⟩
      left_inv u := Subtype.ext (Sum.elim_comp_inl_inr u.1)
      right_inv _ := rfl }

namespace Pieces

variable {A B : Pieces.{u}}

theorem involute_fill (A : Pieces.{u}) (z : ExteriorAlgebra ℝ (Chain A.Piece)) :
    CliffordAlgebra.involute (A.fill z) = A.fill (CliffordAlgebra.involute z) := by
  obtain ⟨L, hL⟩ := A.exists_isClosedPieces
  rw [fill_eq hL]
  clear hL
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, Module.End.mul_apply, ← ih,
      occupied_apply, occupied_apply, map_mul, involute_ι, involute_contract, neg_mul_neg]

theorem ι_mul_fill {x : A.Piece} (hx : x ≠ -x) (hx' : ∀ e, A.piece e ≠ x)
    {z : ExteriorAlgebra ℝ (Chain A.Piece)} (hz : A.fill z = z) :
    ExteriorAlgebra.ι ℝ (.of x) * z = 0 := by
  obtain ⟨L, hL⟩ := A.exists_isClosedPieces
  rw [← hz, fill_eq hL, ι_mul_occupied _ ((hL x).2 ⟨hx, hx'⟩)]

theorem fill_mul {z : ExteriorAlgebra ℝ (Chain A.Piece)} {w : ExteriorAlgebra ℝ (Chain B.Piece)}
    (hz : A.fill z = z) (hw : B.fill w = w) :
    (A.sum B).fill (push inl inl_neg z * push inr inr_neg w) =
      push inl inl_neg z * push inr inr_neg w := by
  obtain ⟨L, hL⟩ := (A.sum B).exists_isClosedPieces
  rw [fill_eq hL]
  refine occupied_prod_eq_self (fun x hx => ((hL x).1 hx).1) fun x hx => ?_
  obtain ⟨hx, hx'⟩ := (hL x).1 hx
  obtain x | x := x
  · have h := ι_mul_fill (x := x) (fun e => hx (congrArg Sum.inl e))
      (fun e he => hx' (.inl e) (congrArg Sum.inl he)) hz
    have h' := congrArg (push (inl (B := B)) inl_neg) h
    rw [map_mul, ExteriorAlgebra.map_apply_ι, Chain.map_of, map_zero] at h'
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) h').trans (zero_mul _))
  · have h := ι_mul_fill (x := x) (fun e => hx (congrArg Sum.inr e))
      (fun e he => hx' (.inr e) (congrArg Sum.inr he)) hw
    have h' := congrArg (push (inr (A := A)) inr_neg) h
    rw [map_mul, ExteriorAlgebra.map_apply_ι, Chain.map_of, map_zero] at h'
    refine (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (ι_mul_comm _ _)).trans
      ((mul_assoc _ _ _).trans ((congrArg (_ * ·) h').trans (mul_zero _))))

/-- The pairing of products. -/
theorem dual_mul (x : A.Space) {x' : B.Space} {y : A.opposite.Space} (y' : B.opposite.Space)
    {p q : ℕ} (hx : B.parity x' = (-1 : ℤ) ^ p • x')
    (hy : A.opposite.parity y = (-1 : ℤ) ^ q • y) :
    (A.sum B).dual (mul x x') (mul (A := A.opposite) (B := B.opposite) y y') =
      (-1) ^ (p * q) * (A.dual x y * B.dual x' y') := by
  obtain ⟨x, rfl⟩ := A.toSpace_surjective x
  obtain ⟨y', rfl⟩ := B.opposite.toSpace_surjective y'
  obtain ⟨x', rfl, hx'⟩ := exists_homogeneous hx
  obtain ⟨y, rfl, hy'⟩ := exists_homogeneous hy
  have h₀ (v : Chain B.Piece) (w : Chain A.Piece) :
      Chain.form (Chain.map (inr (A := A)) inr_neg v) (Chain.map (inl (B := B)) inl_neg w) = 0 :=
    LinearMap.congr_fun (LinearMap.congr_fun (Chain.hom_ext fun x => LinearMap.ext fun w => by
      rw [LinearMap.compl₁₂_apply, Chain.map_of, Chain.form_of]
      exact Chain.coeff_map_of_notMem _ (fun _ => Sum.inl_ne_inr) w :
        Chain.form.compl₁₂ (Chain.map (inr (A := A)) inr_neg) (Chain.map (inl (B := B)) inl_neg) =
          0) v) w
  have key := pairing_mul Chain.form_comm
    (Chain.form_map (inl_neg (A := A) (B := B)) Sum.inl_injective)
    (Chain.form_map inr_neg Sum.inr_injective) h₀ x x' (z' := A.fill y) (c := (-1) ^ q)
    (by rw [← pow_add, Even.neg_one_pow ⟨q, rfl⟩])
    ((A.involute_fill y).trans ((congrArg A.fill hy').trans (map_smul _ _ _))) (B.fill y')
  rw [map_neg_one_pow hx', map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm] at key
  have e : mul (A := A.opposite) (B := B.opposite) (A.opposite.toSpace y) (B.opposite.toSpace y') =
      (A.sum B).opposite.toSpace (push inl inl_neg (A.fill y) * push inr inr_neg (B.fill y')) :=
    congrArg₂ (fun z w => mul (A := A.opposite) (B := B.opposite) z w) (A.toSpace_fill y).symm
      (B.toSpace_fill y').symm
  refine (congrArg ((A.sum B).dual _) e).trans (Eq.trans ?_ key)
  exact congrArg (pairing Chain.form _) (fill_mul (A.fill_fill y) (B.fill_fill y'))

end Pieces

open Pieces

namespace Iso

variable {A A' B B' : Pieces.{u}} (i : Iso A' A.opposite) (j : Iso B' B.opposite)

/-- The pairing of the Fock spaces of `A` and of pieces with the opposite signs, multiplied by the
number of changes of signs of `A`. -/
def pair : A.Space →ₗ[ℝ] A'.Space →ₗ[ℝ] ℝ :=
  (Nat.card (signs A.Piece) : ℝ) • A.dual.compl₂ i.map

theorem pair_apply (x : A.Space) (y : A'.Space) :
    i.pair x y = Nat.card (signs A.Piece) * A.dual x (i.map y) :=
  rfl

theorem pair_parity (x : A.Space) (y : A'.Space) :
    i.pair (A.parity x) (A'.parity y) = i.pair x y := by
  rw [pair_apply, pair_apply, ← i.parity_map, dual_parity]

variable {i j} in
/-- The pairing is compatible with isomorphisms. -/
theorem pair_map {f : Iso A B} {f' : Iso A' B'}
    (h : ∀ x, j.onPiece (f'.onPiece x) = f.onPiece (i.onPiece x)) (x : A.Space) (y : A'.Space) :
    j.pair (f.map x) (f'.map y) = i.pair x y := by
  rw [pair_apply, pair_apply, card_signs f.piece_neg f.bijective_piece, map_map
    (h := i.trans f.opposite) h, ← map_map (f := i) (g := f.opposite) fun _ => rfl, dual_map]

theorem card_signs_ne_zero : (Nat.card (signs A.Piece) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Nat.card_pos.ne'

theorem eq_of_pair {x x' : A.Space} (h : ∀ y, i.pair x y = i.pair x' y) : x = x' :=
  sub_eq_zero.1 (A.eq_zero_of_dual fun z => by
    obtain ⟨y, rfl⟩ := i.bijective_map.2 z
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact mul_left_cancel₀ card_signs_ne_zero (h y))

theorem bijective_pair : Bijective i.pair := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 ?_ |> fun h => ⟨?_, h⟩
  · rw [Subspace.dual_finrank_eq]
    exact (LinearEquiv.ofBijective i.map i.bijective_map).finrank_eq.symm
  all_goals exact fun x x' h => i.eq_of_pair (LinearMap.congr_fun h)

/-- The linear maps to the numbers are pairings. -/
theorem existsUnique_pair (l : A.Space →ₗ[ℝ] ℝ) : ∃! y, ∀ x, i.pair x y = l x := by
  let e := LinearEquiv.ofBijective i.pair i.bijective_pair
  refine ⟨(evalEquiv ℝ A'.Space).symm (l ∘ₗ e.symm.toLinearMap), fun x => ?_, fun y hy => ?_⟩
  · refine (apply_evalEquiv_symm_apply ℝ A'.Space (e x) _).trans (congrArg l (e.symm_apply_apply x))
  · refine (LinearEquiv.eq_symm_apply _).2 (LinearMap.ext fun f => ?_)
    obtain ⟨x, rfl⟩ := e.surjective f
    exact (hy x).trans (congrArg l (e.symm_apply_apply x)).symm

/-- The ends act on both sides of the pairing in the same way, up to signs. -/
theorem pair_act (e : A'.End) (x : A.Space) (y : A'.Space) :
    i.pair (A.isEnds.act (.of (i.onEnd e)) x) y =
      -(A.sign (i.onEnd e) * i.pair x (A'.isEnds.act (.of e) (A'.parity y))) := by
  have h := A.dual_act (i.onEnd e) x (i.map y)
  have h' := i.map_act e y
  rw [← h'] at h
  have h₁ := i.pair_parity (A.parity x) (A'.isEnds.act (.of e) y)
  rw [Space.parity_parity, A'.isEnds.parity_act, map_neg] at h₁
  rw [pair_apply, h, mul_left_comm, ← pair_apply, ← h₁, mul_neg]

/-- The disjoint union of pieces with opposite signs. -/
def sumOpposite : Iso (A'.sum B') (A.sum B).opposite where
  onPiece := (i.sum j).onPiece
  onEnd := (i.sum j).onEnd
  piece_neg := (i.sum j).piece_neg
  end_neg := (i.sum j).end_neg
  bijective_piece := (i.sum j).bijective_piece
  bijective_end := (i.sum j).bijective_end
  piece_end := (i.sum j).piece_end
  sign_end := by
    rintro (e | e)
    exacts [i.sign_end e, j.sign_end e]

/-- The pairing of products. -/
theorem pair_mul (x : A.Space) {x' : B.Space} {y : A'.Space} (y' : B'.Space) {p q : ℕ}
    (hx : B.parity x' = (-1 : ℤ) ^ p • x') (hy : A'.parity y = (-1 : ℤ) ^ q • y) :
    (i.sumOpposite j).pair (mul x x') (mul y y') =
      (-1) ^ (p * q) * (i.pair x y * j.pair x' y') := by
  have h : (A.sum B).dual (mul x x') ((i.sumOpposite j).map (mul y y')) =
      (-1) ^ (p * q) * (A.dual x (i.map y) * B.dual x' (j.map y')) :=
    (congrArg ((A.sum B).dual _) (sum_map_mul i j y y')).trans
      (dual_mul x (j.map y') hx (by rw [parity_map, hy, map_zsmul]))
  have hc : Nat.card (signs (A.sum B).Piece) = _ := card_signs_sum A.Piece B.Piece
  rw [pair_apply, pair_apply, pair_apply, h, hc, Nat.cast_mul]
  ring

end Iso

end Fock

end
