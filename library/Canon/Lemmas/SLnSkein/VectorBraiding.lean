/-
The braidings, turns and twists of strands coloured by the vector representation.
-/
import Canon.Lemmas.SLnSkein.GeneratedCategory
import Canon.Lemmas.SLnSkein.GeneratedMates
import Canon.Lemmas.SLnSkein.MatrixCategory
import Canon.Lemmas.SLnSkein.RTensorSymmetry

/-!
# The braiding of strands coloured by the vector representation

A strand has one of two directions, the two colours, and in both cases the `n` letters as states.
Crossings of strands of equal directions weigh `rPos`, those of opposite directions `mixNeg`, the
turns have the wall constants and the twist is the constant of a curl. These data satisfy the
braid relations, and the turns are natural.

A matrix is read from the left side of a picture to the right side, a tensor product from the top
to the bottom.

## Main definitions

* `SLnSkein.vectorBraiding n v`: the generators with their braidings and twists.
* `SLnSkein.cupMat`, `SLnSkein.capMat`: the two turns.

## Main results

* `SLnSkein.isBalanced_vectorBraiding`: the braid relations and the naturality of the twists.
* `SLnSkein.isNatural_cupMat`, `SLnSkein.isNatural_capMat`: the turns are natural.
-/

open CategoryTheory MonoidalCategory
open HeckeAlgebraB.TensorRep (bas)

noncomputable section

universe u

namespace SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ}

variable (R) in
/-- The states of a strand. -/
abbrev strandObj (n : ℕ) : RMat R := ⟨Fin n⟩

/-- The weight of the crossing of two strands with the directions `x` and `y`. -/
def crossWeight (v : Rˣ) (x y : Bool) : Fin n → Fin n → Fin n → Fin n → R :=
  if x = y then rPos v else mixNeg v

/-- The weight of the opposite crossing of two strands with the directions `x` and `y`. -/
def crossInvWeight (v : Rˣ) (x y : Bool) : Fin n → Fin n → Fin n → Fin n → R :=
  if x = y then rNeg v else mixPos v

/-- The weight of a crossing is symmetric in the directions. -/
theorem crossWeight_symm (v : Rˣ) (x y : Bool) :
    crossWeight v x y = (crossWeight v y x : Fin n → _) := by
  simp only [crossWeight, eq_comm]

/-- The weight of a crossing is symmetric in the two sides. -/
theorem crossWeight_comm (v : Rˣ) (x y : Bool) (a b c d : Fin n) :
    crossWeight v x y a b c d = crossWeight v x y c d a b := by
  unfold crossWeight
  split_ifs
  · exact rPos_comm v a b c d
  · exact mixNeg_comm v a b c d

/-- Exchanging top and bottom with conjugate letters keeps a crossing. -/
theorem crossWeight_rev (v : Rˣ) (x y : Bool) (a b c d : Fin n) :
    crossWeight v x y b.rev a.rev d.rev c.rev = crossWeight v x y a b c d := by
  unfold crossWeight
  split_ifs
  · exact rPos_rev v a b c d
  · exact mixNeg_rev v a b c d

/-- Bending the crossing with a reversed strand gives the inverse of the crossing. -/
theorem bend_crossWeight (v : Rˣ) (x z : Bool) (a b e f : Fin n) :
    ∑ c, ∑ d, bend v (crossWeight v (!x) z) a b c d * crossWeight v x z c d e f =
      if e = a ∧ f = b then 1 else 0 := by
  cases x <;> cases z <;>
    simp only [crossWeight, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Bool.true_eq_false, if_true, if_false, bend_rPos, bend_mixNeg] <;>
    first | exact mixPos_mul_mixNeg v a b e f | exact rNeg_mul_rPos v a b e f

/-- The matrix on two strands with the entries `B`. -/
def pairMat (B : Fin n → Fin n → Fin n → Fin n → R) :
    strandObj R n ⊗ strandObj R n ⟶ strandObj R n ⊗ strandObj R n :=
  fun p q => B p.1 p.2 q.1 q.2

/-- Two matrices on two strands are inverse when their entries are. -/
theorem pairMat_comp_eq_id {B B' : Fin n → Fin n → Fin n → Fin n → R}
    (h : ∀ a b e f, ∑ c, ∑ d, B a b c d * B' c d e f = if e = a ∧ f = b then 1 else 0) :
    pairMat B ≫ pairMat B' = 𝟙 (strandObj R n ⊗ strandObj R n) := by
  refine RMat.hom_ext fun p q => ?_
  rw [RMat.comp_apply, RMat.id_apply]
  refine ((RMat.sum_tensorObj _).trans (h p.1 p.2 q.1 q.2)).trans (if_congr
    ⟨fun e => Prod.ext e.1.symm e.2.symm, fun e => e ▸ ⟨rfl, rfl⟩⟩ rfl rfl)

/-- The crossing of two strands with the directions `x` and `y`. -/
def crossing (v : Rˣ) (x y : Bool) :
    strandObj R n ⊗ strandObj R n ≅ strandObj R n ⊗ strandObj R n where
  hom := pairMat (crossWeight v x y)
  inv := pairMat (crossInvWeight v x y)
  hom_inv_id := pairMat_comp_eq_id fun a b e f => by
    unfold crossWeight crossInvWeight
    by_cases h : x = y
    · simp only [h, if_true]; exact rPos_mul_rNeg v a b e f
    · simp only [h, if_false]; exact mixNeg_mul_mixPos v a b e f
  inv_hom_id := pairMat_comp_eq_id fun a b e f => by
    unfold crossWeight crossInvWeight
    by_cases h : x = y
    · simp only [h, if_true]; exact rNeg_mul_rPos v a b e f
    · simp only [h, if_false]; exact mixPos_mul_mixNeg v a b e f

/-- Multiplication by a unit as an automorphism. -/
def scalarIso (c : Rˣ) (X : RMat R) : X ≅ X where
  hom := (c : R) • 𝟙 X
  inv := (↑c⁻¹ : R) • 𝟙 X
  hom_inv_id := by rw [Linear.smul_comp, Category.id_comp, smul_smul, c.mul_inv, one_smul]
  inv_hom_id := by rw [Linear.smul_comp, Category.id_comp, smul_smul, c.inv_mul, one_smul]

/-- **The generators**: strands of the two directions with the crossings and the curl. -/
@[reducible] def vectorBraiding (n : ℕ) (v : Rˣ) : GenBraiding (RMat R) Bool where
  obj _ := strandObj R n
  b x y := crossing v x y
  t _ := scalarIso (curlConst n v) (strandObj R n)

/-- The turn with two ends on the right: the weight is the wall constant of the upper end. -/
def cupMat (v : Rˣ) : 𝟙_ (RMat R) ⟶ strandObj R n ⊗ strandObj R n :=
  fun _ q => if q.2 = q.1.rev then (wallConst v q.1 : R) else 0

/-- The turn with two ends on the left: the weight is the inverse wall constant of the lower
end. -/
def capMat (v : Rˣ) : strandObj R n ⊗ strandObj R n ⟶ 𝟙_ (RMat R) :=
  fun p _ => if p.1 = p.2.rev then (↑(wallConst v p.2)⁻¹ : R) else 0

/-- The zigzag with the cup below. -/
theorem cupMat_capMat (v : Rˣ) :
    strandObj R n ◁ cupMat v ≫ (α_ _ _ _).inv ≫ capMat v ▷ strandObj R n =
      (ρ_ _).hom ≫ (λ_ _).inv := by
  ext ⟨a, ⟨⟩⟩ ⟨⟨⟩, g⟩
  rw [RMat.rightUnitor_comp_apply, RMat.whiskerLeft_comp_apply, RMat.sum_tensorObj]
  simp only [RMat.associator_inv_comp_apply, RMat.whiskerRight_apply]
  have h : ∀ b c : Fin n, cupMat v PUnit.unit (b, c) *
      (if c = g then capMat v (a, b) PUnit.unit else (0 : R)) =
      if c = g ∧ c = b.rev ∧ a = c then (1 : R) else 0 := by
    intro b c
    simp only [cupMat, capMat]
    split_ifs <;> simp_all
    all_goals grind
  refine (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => h b c).trans ?_
  simp [ite_and, RMat.leftUnitor_inv_apply, fun x => eq_comm.trans (Fin.rev_eq_iff (i := x) (j := g))]

/-- The zigzag with the cup above. -/
theorem capMat_cupMat (v : Rˣ) :
    cupMat v ▷ strandObj R n ≫ (α_ _ _ _).hom ≫ strandObj R n ◁ capMat v =
      (λ_ _).hom ≫ (ρ_ _).inv := by
  ext ⟨⟨⟩, a⟩ ⟨g, ⟨⟩⟩
  rw [RMat.leftUnitor_comp_apply, RMat.whiskerRight_comp_apply, RMat.sum_tensorObj]
  simp only [RMat.associator_comp_apply, RMat.whiskerLeft_apply]
  have h : ∀ b c : Fin n, cupMat v PUnit.unit (b, c) *
      (if b = g then capMat v (c, a) PUnit.unit else (0 : R)) =
      if b = g ∧ c = b.rev ∧ c = a.rev then (1 : R) else 0 := by
    intro b c
    simp only [cupMat, capMat]
    split_ifs <;> simp_all
    all_goals grind
  refine (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => h b c).trans ?_
  simp [ite_and, Fin.rev_inj, eq_comm (a := a), RMat.rightUnitor_inv_apply]

section Slides

variable (v : Rˣ) (x z : Bool)

/-- A strand below a turn slides across it, in coordinates. -/
theorem sum_cross_slide_right (a e f g : Fin n) :
    ∑ c, ∑ d, (wallConst v c : R) * crossWeight v (!x) z c.rev a d e *
        crossWeight v x z c d f g =
      if f = a ∧ e = g.rev then (wallConst v g : R) else 0 :=
  sum_bend_slide (crossWeight_comm v (!x) z) (bend_crossWeight v x z) a e f g

/-- A strand above a turn slides across it, in coordinates. -/
theorem sum_cross_slide_left (a d f g : Fin n) :
    ∑ c, ∑ e, (wallConst v c : R) * crossWeight v z x a c d e *
        crossWeight v z (!x) e c.rev f g =
      if g = a ∧ f = d.rev then (wallConst v d : R) else 0 := by
  have h : ∀ c e, (wallConst v c : R) * crossWeight v z x a c d e *
      crossWeight v z (!x) e c.rev f g =
      (wallConst v c : R) * crossWeight v (!!x) z c.rev a.rev e.rev d.rev *
        crossWeight v (!x) z c e.rev g.rev f.rev := by
    intro c e
    rw [← crossWeight_rev v z x a c d e, ← crossWeight_rev v z (!x) e c.rev f g, Fin.rev_rev,
      Bool.not_not, crossWeight_symm v z x, crossWeight_symm v z (!x)]
  simp only [h]
  refine (Finset.sum_congr rfl fun c _ => Equiv.sum_comp Fin.revPerm (fun e => (wallConst v c : R) *
      crossWeight v (!!x) z c.rev a.rev e d.rev * crossWeight v (!x) z c e g.rev f.rev)).trans ?_
  rw [sum_cross_slide_right]
  simp only [Fin.rev_inj, Fin.rev_rev]
  refine if_ctx_congr (and_congr_right' eq_comm) (fun h => by rw [h.2, Fin.rev_rev]) fun _ => rfl

/-- The crossing of a strand with two strands above it, in coordinates. -/
theorem pairMat_braidR_apply (A B : Fin n → Fin n → Fin n → Fin n → R)
    (p : ((strandObj R n ⊗ strandObj R n) ⊗ strandObj R n).ι)
    (q : (strandObj R n ⊗ (strandObj R n ⊗ strandObj R n)).ι) :
    ((α_ (strandObj R n) (strandObj R n) (strandObj R n)).hom ≫ strandObj R n ◁ pairMat A ≫
      (α_ _ _ _).inv ≫ pairMat B ▷ strandObj R n ≫ (α_ _ _ _).hom) p q =
      ∑ d, A p.1.2 p.2 d q.2.2 * B p.1.1 d q.1 q.2.1 := by
  rw [RMat.associator_comp_apply, RMat.whiskerLeft_comp_apply, RMat.sum_tensorObj]
  simp only [RMat.associator_inv_comp_apply, RMat.comp_associator_apply, RMat.whiskerRight_apply]
  simp [pairMat]

/-- The crossing of a strand with two strands below it, in coordinates. -/
theorem pairMat_braidL_apply (A B : Fin n → Fin n → Fin n → Fin n → R)
    (p : (strandObj R n ⊗ (strandObj R n ⊗ strandObj R n)).ι)
    (q : ((strandObj R n ⊗ strandObj R n) ⊗ strandObj R n).ι) :
    ((α_ (strandObj R n) (strandObj R n) (strandObj R n)).inv ≫ pairMat A ▷ strandObj R n ≫
      (α_ _ _ _).hom ≫ strandObj R n ◁ pairMat B ≫ (α_ _ _ _).inv) p q =
      ∑ e, A p.1 p.2.1 q.1.1 e * B e p.2.2 q.1.2 q.2 := by
  rw [RMat.associator_inv_comp_apply, RMat.whiskerRight_comp_apply, RMat.sum_tensorObj]
  simp only [RMat.associator_comp_apply, RMat.comp_associator_inv_apply, RMat.whiskerLeft_apply]
  simp [pairMat]

/-- The inverse wall constants are proportional to those of the conjugate letters. -/
theorem inv_wallConst_eq (c j : Fin n) :
    (↑(wallConst v c)⁻¹ : R) =
      ↑(wallConst v j * wallConst v j.rev)⁻¹ * (wallConst v c.rev : R) := by
  rw [← wallConst_mul_rev v c j, ← Units.val_mul, mul_inv, inv_mul_cancel_right]

/-- A strand below a turn with two ends on the left slides across it, in coordinates. -/
theorem sum_cross_cap_right (c₁ c₂ a f : Fin n) :
    ∑ e, ∑ d, (↑(wallConst v e)⁻¹ : R) * crossWeight v (!x) z c₂ a d e *
        crossWeight v x z c₁ d f e.rev =
      if a = f ∧ c₁ = c₂.rev then (↑(wallConst v c₂)⁻¹ : R) else 0 := by
  have h : ∀ e d, (↑(wallConst v e)⁻¹ : R) * crossWeight v (!x) z c₂ a d e *
      crossWeight v x z c₁ d f e.rev = ↑(wallConst v a * wallConst v a.rev)⁻¹ *
        ((wallConst v e.rev : R) * crossWeight v z x f e.rev c₁ d *
          crossWeight v z (!x) d e.rev.rev c₂ a) := by
    intro e d
    rw [crossWeight_comm v (!x) z, crossWeight_comm v x z, crossWeight_symm v (!x) z,
      crossWeight_symm v x z, inv_wallConst_eq v e a, Fin.rev_rev]
    ring
  simp only [h, ← Finset.mul_sum]
  refine (congrArg _ (Equiv.sum_comp Fin.revPerm (fun e => ∑ d, (wallConst v e : R) *
      crossWeight v z x f e c₁ d * crossWeight v z (!x) d e.rev c₂ a))).trans ?_
  rw [sum_cross_slide_left, mul_ite, mul_zero]
  refine if_ctx_congr (and_congr_right' ⟨fun h => ?_, fun h => ?_⟩) (fun h => ?_) fun _ => rfl
  · rw [h, Fin.rev_rev]
  · rw [h, Fin.rev_rev]
  · rw [h.2, inv_wallConst_eq v c₂ a]

/-- A strand above a turn with two ends on the left slides across it, in coordinates. -/
theorem sum_cross_cap_left (a c₁ c₂ g : Fin n) :
    ∑ f, ∑ e, (↑(wallConst v f)⁻¹ : R) * crossWeight v z x a c₁ f.rev e *
        crossWeight v z (!x) e c₂ f g =
      if a = g ∧ c₁ = c₂.rev then (↑(wallConst v c₂)⁻¹ : R) else 0 := by
  have h : ∀ f e, (↑(wallConst v f)⁻¹ : R) * crossWeight v z x a c₁ f.rev e *
      crossWeight v z (!x) e c₂ f g = ↑(wallConst v a * wallConst v a.rev)⁻¹ *
        ((wallConst v f.rev : R) * crossWeight v (!x) z f.rev.rev g e c₂ *
          crossWeight v x z f.rev e a c₁) := by
    intro f e
    rw [crossWeight_comm v z (!x), crossWeight_comm v z x, crossWeight_symm v z (!x),
      crossWeight_symm v z x, inv_wallConst_eq v f a, Fin.rev_rev]
    ring
  simp only [h, ← Finset.mul_sum]
  refine (congrArg _ (Equiv.sum_comp Fin.revPerm (fun f => ∑ e, (wallConst v f : R) *
      crossWeight v (!x) z f.rev g e c₂ * crossWeight v x z f e a c₁))).trans ?_
  rw [sum_cross_slide_right, mul_ite, mul_zero]
  refine if_ctx_congr (and_congr_right' ⟨fun h => ?_, fun h => ?_⟩) (fun h => ?_) fun _ => rfl
  · rw [h, Fin.rev_rev]
  · rw [h, Fin.rev_rev]
  · rw [inv_wallConst_eq v c₂ a, h.2]

/-- A turn with two ends on the right is natural. -/
theorem isNatural_cupMat :
    (vectorBraiding n v).IsNatural (u := .unit) (w := .tensor (.gen x) (.gen !x))
      (cupMat v) := by
  refine ⟨fun z => RMat.hom_ext fun p q => ?_, fun z => RMat.hom_ext fun p q => ?_⟩
  · obtain ⟨⟨⟩, a⟩ := p
    obtain ⟨f, g, e⟩ := q
    simp only [GenBraiding.braidR, GenBraiding.val, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
    rw [RMat.leftUnitor_comp_apply, RMat.whiskerRight_comp_apply, RMat.sum_tensorObj]
    have hrhs : ((ρ_ (strandObj R n)).inv ≫ strandObj R n ◁ cupMat v) a (f, (g, e)) =
        if f = a ∧ e = g.rev then (wallConst v g : R) else 0 := by
      rw [RMat.rightUnitor_inv, RMat.perm_comp_apply, RMat.whiskerLeft_apply, ite_and]
      simp [cupMat, eq_comm]
    refine Eq.trans ?_ hrhs.symm
    simp only [crossing, pairMat_braidR_apply, cupMat]
    rw [← sum_cross_slide_right v x z a e f g]
    simp [mul_assoc, Finset.mul_sum]
  · obtain ⟨a, ⟨⟩⟩ := p
    obtain ⟨⟨d, f⟩, g⟩ := q
    simp only [GenBraiding.braidL, GenBraiding.val, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
    rw [RMat.rightUnitor_comp_apply, RMat.whiskerLeft_comp_apply, RMat.sum_tensorObj]
    have hrhs : ((λ_ (strandObj R n)).inv ≫ cupMat v ▷ strandObj R n) a ((d, f), g) =
        if g = a ∧ f = d.rev then (wallConst v d : R) else 0 := by
      rw [RMat.leftUnitor_inv, RMat.perm_comp_apply, RMat.whiskerRight_apply, ite_and]
      simp [cupMat, eq_comm]
    refine Eq.trans ?_ hrhs.symm
    simp only [crossing, pairMat_braidL_apply, cupMat]
    rw [← sum_cross_slide_left v x z a d f g]
    simp [mul_assoc, Finset.mul_sum]

/-- A turn with two ends on the left is natural. -/
theorem isNatural_capMat :
    (vectorBraiding n v).IsNatural (u := .tensor (.gen x) (.gen !x)) (w := .unit)
      (capMat v) := by
  refine ⟨fun z => RMat.hom_ext fun p q => ?_, fun z => RMat.hom_ext fun p q => ?_⟩
  · obtain ⟨⟨c₁, c₂⟩, a⟩ := p
    obtain ⟨f, ⟨⟩⟩ := q
    simp only [GenBraiding.braidR, GenBraiding.val, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    have hlhs : (capMat v ▷ strandObj R n ≫ (λ_ (strandObj R n)).hom ≫ (ρ_ (strandObj R n)).inv)
        ((c₁, c₂), a) (f, PUnit.unit) =
        if a = f ∧ c₁ = c₂.rev then (↑(wallConst v c₂)⁻¹ : R) else 0 := by
      rw [RMat.whiskerRight_comp_apply, RMat.sum_unitObj, RMat.leftUnitor_comp_apply,
        RMat.rightUnitor_inv_apply]
      simp [capMat, ite_and]
    refine hlhs.trans ?_
    rw [RMat.comp_whiskerLeft_apply, RMat.sum_tensorObj, ← sum_cross_cap_right v x z c₁ c₂ a f,
      Finset.sum_comm]
    simp only [crossing, pairMat_braidR_apply, capMat]
    simp [Finset.mul_sum, mul_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp [mul_assoc]
  · obtain ⟨a, c₁, c₂⟩ := p
    obtain ⟨⟨⟩, g⟩ := q
    simp only [GenBraiding.braidL, GenBraiding.val, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    have hlhs : (strandObj R n ◁ capMat v ≫ (ρ_ (strandObj R n)).hom ≫ (λ_ (strandObj R n)).inv)
        (a, (c₁, c₂)) (PUnit.unit, g) =
        if a = g ∧ c₁ = c₂.rev then (↑(wallConst v c₂)⁻¹ : R) else 0 := by
      rw [RMat.whiskerLeft_comp_apply, RMat.sum_unitObj, RMat.rightUnitor_comp_apply,
        RMat.leftUnitor_inv_apply]
      simp [capMat, ite_and]
    refine hlhs.trans ?_
    rw [RMat.comp_whiskerRight_apply, RMat.sum_tensorObj, ← sum_cross_cap_left v x z a c₁ c₂ g,
      Finset.sum_comm]
    simp only [crossing, pairMat_braidL_apply, capMat]
    simp [Finset.mul_sum, mul_comm, mul_left_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp [mul_assoc]

end Slides

section BraidRelation

/-- The matrix of an operator on the words of three letters. -/
def tripleMat (P : Module.End R ((Fin 3 → Fin n) →₀ R)) :
    (strandObj R n ⊗ strandObj R n) ⊗ strandObj R n ⟶
      (strandObj R n ⊗ strandObj R n) ⊗ strandObj R n :=
  fun p q => P (bas ![q.1.1, q.1.2, q.2]) ![p.1.1, p.1.2, p.2]

/-- The words of three letters are the states of three strands. -/
theorem sum_triple {M : Type*} [AddCommMonoid M] (F : (Fin 3 → Fin n) → M) :
    ∑ j : ((strandObj R n ⊗ strandObj R n) ⊗ strandObj R n).ι, F ![j.1.1, j.1.2, j.2] =
      ∑ h, F h :=
  Fintype.sum_equiv
    { toFun := fun j : (Fin n × Fin n) × Fin n => (![j.1.1, j.1.2, j.2] : Fin 3 → Fin n)
      invFun := fun h => ((h 0, h 1), h 2)
      left_inv := fun _ => rfl
      right_inv := fun h => by funext i; fin_cases i <;> rfl } _ _ fun _ => rfl

/-- The matrix of a product is the composite of the matrices. -/
theorem tripleMat_mul (P Q : Module.End R ((Fin 3 → Fin n) →₀ R)) :
    tripleMat (P * Q) = tripleMat P ≫ tripleMat Q := by
  refine RMat.hom_ext fun p q => ?_
  rw [RMat.comp_apply]
  have h : Q (bas ![q.1.1, q.1.2, q.2]) = ∑ h, Q (bas ![q.1.1, q.1.2, q.2]) h • bas h := by
    refine Finsupp.ext fun k => ?_
    simp [bas]
  simp only [tripleMat, Module.End.mul_apply]
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [← sum_triple (R := R)]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Words of three letters are equal when their letters are. -/
theorem triple_eq_iff {a b c d e f : Fin n} :
    (![a, b, c] : Fin 3 → Fin n) = ![d, e, f] ↔ a = d ∧ b = e ∧ c = f :=
  ⟨fun h => ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, fun h => by rw [h.1, h.2.1, h.2.2]⟩

/-- Exchanging the first two letters. -/
theorem triple_swap_upper (a b c : Fin n) :
    (![a, b, c] : Fin 3 → Fin n) ∘ Equiv.swap 0 1 = ![b, a, c] := by
  funext i; fin_cases i <;> rfl

/-- Exchanging the last two letters. -/
theorem triple_swap_lower (a b c : Fin n) :
    (![a, b, c] : Fin 3 → Fin n) ∘ Equiv.swap 1 2 = ![a, c, b] := by
  funext i; fin_cases i <;> rfl

/-- The crossing of the upper two of three strands. -/
theorem tripleMat_posOp_upper (v : Rˣ) :
    tripleMat (posOp v (0 : Fin 3) 1) = pairMat (rPos v) ▷ strandObj R n := by
  refine RMat.hom_ext fun p q => ?_
  obtain ⟨⟨a, b⟩, c⟩ := p
  obtain ⟨⟨d, e⟩, f⟩ := q
  rw [RMat.whiskerRight_apply, tripleMat, posOp_apply, triple_swap_upper]
  simp only [bas, Finsupp.single_apply, triple_eq_iff, pairMat, rPos, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  split_ifs <;> grind

/-- The crossing of the lower two of three strands. -/
theorem tripleMat_posOp_lower (v : Rˣ) :
    tripleMat (posOp v (1 : Fin 3) 2) = (α_ _ _ _).hom ≫
      strandObj R n ◁ pairMat (rPos v) ≫ (α_ _ _ _).inv := by
  refine RMat.hom_ext fun p q => ?_
  obtain ⟨⟨a, b⟩, c⟩ := p
  obtain ⟨⟨d, e⟩, f⟩ := q
  rw [RMat.associator_comp_apply, RMat.comp_associator_inv_apply, RMat.whiskerLeft_apply,
    tripleMat, posOp_apply, triple_swap_lower]
  simp only [bas, Finsupp.single_apply, triple_eq_iff, pairMat, rPos, Matrix.cons_val_one,
    Matrix.cons_val]
  split_ifs <;> grind

/-- **The braid relation** for crossings of parallel strands. -/
theorem pairMat_braid (v : Rˣ) :
    pairMat (rPos v) ▷ strandObj R n ≫ (α_ _ _ _).hom ≫ strandObj R n ◁ pairMat (rPos v) ≫
        (α_ _ _ _).inv ≫ pairMat (rPos v) ▷ strandObj R n =
      (α_ _ _ _).hom ≫ strandObj R n ◁ pairMat (rPos v) ≫ (α_ _ _ _).inv ≫
        pairMat (rPos v) ▷ strandObj R n ≫ (α_ _ _ _).hom ≫
          strandObj R n ◁ pairMat (rPos v) ≫ (α_ _ _ _).inv := by
  have h := congrArg tripleMat (posOp_braid (n := n) v (x := (0 : Fin 3)) (y := 1) (z := 2)
    (by decide) (by decide) (by decide))
  simp only [tripleMat_mul, tripleMat_posOp_upper, tripleMat_posOp_lower, Category.assoc] at h
  exact h

end BraidRelation

/-- The crossing of parallel strands is natural for strands of the same direction. -/
theorem slide_crossing_same (v : Rˣ) (x : Bool) :
    let G := vectorBraiding n v
    (G.b x x).hom ▷ G.obj x ≫ (G.braidR (.tensor (.gen x) (.gen x)) x).hom =
        (G.braidR (.tensor (.gen x) (.gen x)) x).hom ≫ G.obj x ◁ (G.b x x).hom ∧
      G.obj x ◁ (G.b x x).hom ≫ (G.braidL x (.tensor (.gen x) (.gen x))).hom =
        (G.braidL x (.tensor (.gen x) (.gen x))).hom ≫ (G.b x x).hom ▷ G.obj x := by
  have e : (crossing v x x).hom = pairMat (n := n) (rPos v) := by simp [crossing, crossWeight]
  simp only [GenBraiding.braidR, GenBraiding.braidL, GenBraiding.val, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  simp only [e]
  constructor
  · rw [← cancel_mono (α_ (strandObj R n) (strandObj R n) (strandObj R n)).inv]
    simpa using pairMat_braid v
  · rw [← cancel_epi (α_ (strandObj R n) (strandObj R n) (strandObj R n)).hom]
    simpa using (pairMat_braid v).symm

/-- The crossing of parallel strands is natural. -/
theorem isNatural_crossing_same (v : Rˣ) (x : Bool) :
    (vectorBraiding n v).IsNatural (u := .tensor (.gen x) (.gen x))
      (w := .tensor (.gen x) (.gen x)) (crossing v x x).hom := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rcases Bool.eq_or_eq_not z x with rfl | rfl
    · exact (slide_crossing_same v z).1
    · exact GenBraiding.slide_right_of_cup (G := vectorBraiding n v) (x := x) (y := !x)
        (η := cupMat v) (ε := capMat v) (isNatural_cupMat v x) (cupMat_capMat v)
        (slide_crossing_same v x).1
  · rcases Bool.eq_or_eq_not z x with rfl | rfl
    · exact (slide_crossing_same v z).2
    · have hη := isNatural_cupMat v (!x) (n := n)
      rw [Bool.not_not] at hη
      exact GenBraiding.slide_left_of_cup (G := vectorBraiding n v) (x := x) (y := !x)
        (η := cupMat v) (ε := capMat v) hη (capMat_cupMat v) (slide_crossing_same v x).2

/-- **The generators satisfy the braid relations.** -/
theorem isBraided_vectorBraiding (v : Rˣ) :
    (vectorBraiding (R := R) n v).IsBraided := by
  intro a c
  rcases Bool.eq_or_eq_not c a with rfl | rfl
  · exact isNatural_crossing_same v c
  · have hε := isNatural_capMat v (!a) (n := n)
    rw [Bool.not_not] at hε
    exact GenBraiding.isNatural_of_cup (G := vectorBraiding n v) (x := a) (y := !a)
      (η := cupMat v) (ε := capMat v) (isNatural_cupMat v a) hε (cupMat_capMat v)
      (isNatural_crossing_same v a)

/-- **The generators are balanced**: the braid relations hold and the twists are natural. -/
theorem isBalanced_vectorBraiding (v : Rˣ) :
    (vectorBraiding (R := R) n v).IsBalanced :=
  ⟨isBraided_vectorBraiding v, fun a => (GenBraiding.IsNatural.id (.gen a)).smul _⟩

instance (v : Rˣ) : Fact (vectorBraiding (R := R) n v).IsBalanced :=
  ⟨isBalanced_vectorBraiding v⟩

end SLnSkein
