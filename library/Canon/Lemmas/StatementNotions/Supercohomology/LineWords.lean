import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.LineParity
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Words
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Transport
import Canon.Lemmas.ShortProofs.WittVertices.PositiveGray

/-!
# Products of lines as words

The lines of a fermion in the words of a braided fusion category are 1-morphisms of a strict
2-category with one object.  A product of lines is isomorphic to the line of the sum, and all
isomorphisms between two products of lines are multiples of the one that comes from the sum.  The
scalars are multiplicative and do not change under whiskering by lines.  The interchange of two
lines has the sign of their product.

## Main definitions

* `StatementNotions.LineWords.HasScalar`: multiples of the comparisons of products of lines.

## Main results

* `StatementNotions.LineWords.exists_hasScalar`: isomorphisms are such multiples.
* `StatementNotions.LineWords.hasScalar_cross`: the interchange of two lines.
-/

universe u

open CategoryTheory Bicategory HigherFusion TensorCat

noncomputable section

namespace StatementNotions.LineWords

open FurtherProofs Cells
open FurtherProofs.EmergentFermions (FermionLines sign sign_mul_self)
open ShortProofs.HigherFusion.WittVertices

variable {C : Type u} [Category.{u} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [IsMultifusion ℂ C]

variable (C) in
/-- The only object of the 2-category of words. -/
def pt : positiveTwoCat C ℂ := ⟨⟩

theorem left_one (x : Cells (positiveTwoCat C ℂ)) : left (𝟙 (pt C)) x = x :=
  DFunLike.congr_fun (hom_ext (ψ := MonoidHom.id _) fun η => left_id_cell η) x

theorem right_one (x : Cells (positiveTwoCat C ℂ)) : right (𝟙 (pt C)) x = x :=
  DFunLike.congr_fun (hom_ext (ψ := MonoidHom.id _) fun η => right_id_cell η) x

variable [BraidedCategory C] (G : FermionLines (PositiveWord C))

/-- The 1-morphism of a line. -/
def line (s : ZMod 2) : pt C ⟶ pt C := G.line s

/-- The comparison of the unit with the line of zero. -/
def one : Cells (positiveTwoCat C ℂ) := cell (show 𝟙 (pt C) ⟶ line G 0 from G.unit.hom)

/-- The product of two lines. -/
def mul {a b c : ZMod 2} (h : a + b = c) : Cells (positiveTwoCat C ℂ) :=
  cell (show line G a ≫ line G b ⟶ line G c from (G.mul h).hom)

/-- A multiple of the identity of a line. -/
def scalar (s : ZMod 2) (c : ℂ) : Cells (positiveTwoCat C ℂ) := cell (c • 𝟙 (line G s))

variable {a b c : ZMod 2} (r r' : ℂ)

theorem mul_congr {a' b' c' : ZMod 2} (ha : a = a') (hb : b = b') (h : a + b = c)
    (h' : a' + b' = c') : mul G h = mul G h' := by
  subst ha hb h h'
  rfl

theorem mul_mul {ab bc abc : ZMod 2} (h₁ : a + b = ab) (h₂ : ab + c = abc) (h₃ : b + c = bc)
    (h₄ : a + bc = abc) :
    right (line G c) (mul G h₁) * mul G h₂ = left (line G a) (mul G h₃) * mul G h₄ := by
  rw [mul, mul, mul, mul, right_cell, left_cell, ← cell_comp, ← cell_comp]
  exact (congrArg cell (G.mul_assoc h₁ h₂ h₃ h₄)).trans ((cell_comp _ _).trans
    ((congrArg (· * _) (cell_associator_hom (line G a) (line G b) (line G c))).trans (one_mul _)))

theorem right_one_mul (h : 0 + a = b) : right (line G a) (one G) * mul G h = 1 := by
  obtain rfl : a = b := (zero_add a).symm.trans h
  rw [one, mul, right_cell, ← cell_comp]
  exact (congrArg cell (G.unit_mul a)).trans (cell_leftUnitor_hom (line G a))

theorem left_one_mul (h : a + 0 = b) : left (line G a) (one G) * mul G h = 1 := by
  obtain rfl : a = b := (add_zero a).symm.trans h
  rw [one, mul, left_cell, ← cell_comp]
  exact (congrArg cell (G.mul_unit a)).trans (cell_rightUnitor_hom (line G a))

theorem left_scalar_mul (h : a + b = c) :
    left (line G a) (scalar G b r) * mul G h = mul G h * scalar G c r := by
  rw [scalar, mul, scalar, left_cell, ← cell_comp, ← cell_comp,
    LocallyLinear.whiskerLeft_smul (k := ℂ), Bicategory.whiskerLeft_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id]

theorem right_scalar_mul (h : a + b = c) :
    right (line G b) (scalar G a r) * mul G h = mul G h * scalar G c r := by
  rw [scalar, mul, scalar, right_cell, ← cell_comp, ← cell_comp,
    LocallyLinear.smul_whiskerRight (k := ℂ), Bicategory.id_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id]

theorem scalar_mul_scalar : scalar G a r * scalar G a r' = scalar G a (r * r') := by
  rw [scalar, scalar, scalar, ← cell_comp, Linear.smul_comp, Category.id_comp, smul_smul]

/-- The product of a list of lines. -/
def lines : List (ZMod 2) → (pt C ⟶ pt C)
  | [] => 𝟙 _
  | s :: bs => line G s ≫ lines bs

variable {G} in
theorem eq_lines_singleton {f : pt C ⟶ pt C} {s : ZMod 2} (hf : f = line G s) : f = lines G [s] :=
  hf.trans (Strict.comp_id _).symm

theorem lines_append (bs cs : List (ZMod 2)) : lines G bs ≫ lines G cs = lines G (bs ++ cs) := by
  induction bs with
  | nil => exact Strict.id_comp _
  | cons s bs ih => exact (Strict.assoc _ _ _).trans (congrArg (line G s ≫ ·) ih)

/-- The product of a list of lines is the line of the sum. -/
def sumIso : ∀ bs : List (ZMod 2), lines G bs ≅ line G bs.sum
  | [] => G.unit
  | s :: bs => whiskerLeftIso (line G s) (sumIso bs) ≪≫ G.mul (rfl : s + bs.sum = _)

/-- The comparison of a product of lines with the line of the sum. -/
def sumCell (bs : List (ZMod 2)) : Cells (positiveTwoCat C ℂ) := cell (sumIso G bs).hom

theorem isUnit_sumCell (bs : List (ZMod 2)) : IsUnit (sumCell G bs) :=
  CoherentSections.isUnit_cell (sumIso G bs)

theorem sumCell_cons (s : ZMod 2) (bs : List (ZMod 2)) : sumCell G (s :: bs) =
    left (line G s) (sumCell G bs) * mul G (rfl : s + bs.sum = _) :=
  (cell_comp _ _).trans (congrArg (· * _) (left_cell _ _).symm)

theorem sumCell_append (bs : List (ZMod 2)) (s : ZMod 2) {t : ZMod 2} (h : bs.sum + s = t) :
    sumCell G (bs ++ [s]) = right (line G s) (sumCell G bs) * mul G h := by
  induction bs generalizing t with
  | nil => exact (sumCell_cons G s []).trans ((left_one_mul G _).trans (right_one_mul G _).symm)
  | cons b bs ih =>
    have e : bs.sum + s = (bs ++ [s]).sum := by simp
    have e' : b + (bs ++ [s]).sum = t := by rw [← e, ← add_assoc]; exact h
    rw [List.cons_append, sumCell_cons, sumCell_cons, ih e, map_mul, map_mul, mul_assoc, mul_assoc,
      left_right_apply, mul_congr G rfl rfl _ e']
    exact congrArg (_ * ·) (mul_mul G _ h e e').symm

theorem sumCell_pair {t : ZMod 2} (h : a + b = t) : sumCell G [a, b] = mul G h := by
  have h' : sumCell G [b] = 1 := (sumCell_cons G b []).trans (left_one_mul G _)
  rw [sumCell_cons, h', map_one, one_mul]
  exact mul_congr G rfl (add_zero b) _ _

/-- An element is a multiple of the comparison of two products of lines. -/
structure HasScalar (x : Cells (positiveTwoCat C ℂ)) (bs cs : List (ZMod 2)) (r : ℂ) : Prop where
  sum_eq : bs.sum = cs.sum
  mul_sumCell : x * sumCell G cs = sumCell G bs * scalar G cs.sum r

namespace HasScalar

variable {G} {x y : Cells (positiveTwoCat C ℂ)} {bs cs ds : List (ZMod 2)} {r r' : ℂ}

theorem of_eq (h : HasScalar G x bs cs r) (e : y = x) : HasScalar G y bs cs r := e ▸ h

/-- Scalars are multiplicative. -/
protected theorem mul (h : HasScalar G x bs cs r) (h' : HasScalar G y cs ds r') :
    HasScalar G (x * y) bs ds (r * r') where
  sum_eq := h.1.trans h'.1
  mul_sumCell := by
    rw [mul_assoc, h'.2, ← mul_assoc, h.2, mul_assoc, h'.1, scalar_mul_scalar]

/-- Whiskering by a product of lines on the left does not change the scalar. -/
theorem left (h : HasScalar G x bs cs r) {f : pt C ⟶ pt C} (hf : f = lines G ds) :
    HasScalar G (Cells.left f x) (ds ++ bs) (ds ++ cs) r := by
  subst hf
  induction ds with
  | nil => exact h.of_eq (left_one x)
  | cons s ds ih =>
    rw [lines, left_comp_apply]
    refine ⟨by simp [h.1], ?_⟩
    rw [List.cons_append, List.cons_append, sumCell_cons, sumCell_cons, ← mul_assoc, ← map_mul,
      ih.2, map_mul, mul_assoc, left_scalar_mul, ← mul_assoc, mul_congr G rfl ih.1]
    rfl

/-- Whiskering by a product of lines on the right does not change the scalar. -/
theorem right (h : HasScalar G x bs cs r) {f : pt C ⟶ pt C} (hf : f = lines G ds) :
    HasScalar G (Cells.right f x) (bs ++ ds) (cs ++ ds) r := by
  subst hf
  induction ds generalizing x bs cs with
  | nil =>
    rw [List.append_nil, List.append_nil]
    exact h.of_eq (right_one x)
  | cons s ds ih =>
    have e : cs.sum + s = (cs ++ [s]).sum := by simp
    have h' : HasScalar G (Cells.right (line G s) x) (bs ++ [s]) (cs ++ [s]) r := by
      refine ⟨by simp [h.1], ?_⟩
      rw [sumCell_append G cs s e, ← mul_assoc, ← map_mul, h.2, map_mul, mul_assoc,
        right_scalar_mul, ← mul_assoc, sumCell_append G bs s ((congrArg (· + s) h.1).trans e),
        mul_congr G h.1 rfl]
    rw [lines, right_comp_apply]
    simpa using ih h'

/-- The scalar of an inverse. -/
protected theorem symm (h : HasScalar G y cs bs r) (hxy : x * y = 1) (hr : r * r' = 1) :
    HasScalar G x bs cs r' where
  sum_eq := h.1.symm
  mul_sumCell := by
    have h₁ : x * (y * sumCell G bs) = sumCell G bs := by rw [← mul_assoc, hxy, one_mul]
    have h₂ : scalar G bs.sum 1 = 1 := by rw [scalar, one_smul, cell_id]
    rw [← h₁, h.2, h.1, mul_assoc, mul_assoc, scalar_mul_scalar, hr, h₂, mul_one]

/-- The scalar is determined by the element. -/
theorem unique (hG : ∀ s, 𝟙 (line G s) ≠ 0) (h : HasScalar G x bs cs r)
    (h' : HasScalar G x bs cs r') : r = r' :=
  smul_left_injective ℂ (hG _) (cell_injective
    ((isUnit_sumCell G bs).mul_left_cancel (h.2.symm.trans h'.2)))

/-- The element is determined by the scalar. -/
theorem eq (h : HasScalar G x bs cs r) (h' : HasScalar G y bs ds r) (e : cs = ds) : x = y := by
  subst e
  exact (isUnit_sumCell G cs).mul_right_cancel (h.2.trans h'.2.symm)

end HasScalar

/-- Lines are equivalences. -/
theorem isEquivalence_line (s : ZMod 2) : Bicategory.IsEquivalence (line G s) := by
  have h : s + s = 0 := CharTwo.add_self_eq_zero s
  exact ⟨line G s, ⟨G.unit ≪≫ (G.mul h).symm⟩, ⟨G.mul h ≪≫ G.unit.symm⟩⟩

/-- All scalars occur. -/
theorem exists_iso {f g : pt C ⟶ pt C} {bs cs : List (ZMod 2)} (hf : f = lines G bs)
    (hg : g = lines G cs) (h : bs.sum = cs.sum) (z : ℂˣ) :
    ∃ x : f ≅ g, HasScalar G (cell x.hom) bs cs z := by
  subst hf hg
  let y : line G cs.sum ≅ line G cs.sum :=
    { hom := (z : ℂ) • 𝟙 _
      inv := ((z⁻¹ : ℂˣ) : ℂ) • 𝟙 _
      hom_inv_id := by simp [smul_smul]
      inv_hom_id := by simp [smul_smul] }
  refine ⟨sumIso G bs ≪≫ eqToIso (congrArg (line G) h) ≪≫ y ≪≫ (sumIso G cs).symm, h, ?_⟩
  rw [sumCell, sumCell, ← cell_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    eqToIso.hom, cell_comp, cell_eqToHom, one_mul, scalar, y]

section Interchange

variable {G} {f g : pt C ⟶ pt C} (hf : f = line G a) (hg : g = line G b)
include hf hg

/-- The inverse interchange of two lines has the sign of their product. -/
theorem hasScalar_crossInv : HasScalar G
    (crossInv (positiveGray C ℂ) (i := 0) (j := 0) (l := 0) f g) [b, a] [a, b] (sign (b * a)) := by
  subst hf hg
  have h : a + b = [a, b].sum := by simp
  refine ⟨by simp [add_comm], ?_⟩
  rw [sumCell_pair G h, sumCell_pair G ((add_comm b a).trans h)]
  let β : line G b ≫ line G a ⟶ line G a ≫ line G b :=
    (BraidedCategory.braiding (G.line b) (G.line a)).hom
  change cell β * _ = _
  rw [mul, mul, scalar, ← cell_comp, ← cell_comp, Linear.comp_smul, Category.comp_id]
  exact congrArg cell (G.braiding ((add_comm b a).trans h) h)

/-- The interchange of two lines has the sign of their product. -/
theorem hasScalar_cross : HasScalar G
    (cross (positiveGray C ℂ) (i := 0) (j := 0) (l := 0) f g) [a, b] [b, a] (sign (a * b)) := by
  refine (hasScalar_crossInv hf hg).symm ?_ (by rw [mul_comm b a, sign_mul_self])
  exact (cell_comp _ _).symm.trans ((congrArg cell (Iso.hom_inv_id _)).trans (cell_id _))

end Interchange

section Fusion

variable [IsFusion ℂ (PositiveWord C)]

theorem id_line_ne_zero (s : ZMod 2) : 𝟙 (line G s) ≠ 0 := by
  have := simple_unit_of_isSemisimple ℂ (C := PositiveWord C)
  have := G.simple_line s
  exact id_nonzero (G.line s)

/-- Isomorphisms between lines are multiples of identities. -/
theorem exists_scalar {a b : ZMod 2} (y : line G a ≅ line G b) :
    ∃ c : ℂˣ, a = b ∧ cell y.hom = scalar G b c := by
  have := simple_unit_of_isSemisimple ℂ (C := PositiveWord C)
  have := G.simple_line a
  have hy : y.hom ≠ 0 := fun h => id_line_ne_zero G a (by rw [← y.hom_inv_id, h, Limits.zero_comp])
  obtain rfl : a = b := by_contra fun h => hy (G.eq_zero_of_ne h y.hom)
  have := IsLocallyFinite.finite_hom (k := ℂ) (G.line a) (G.line a)
  have h (f : G.line a ⟶ G.line a) : IsIso f ↔ f ≠ 0 :=
    ⟨fun _ hf => id_nonzero (G.line a) ((IsIso.hom_inv_id f).symm.trans
      ((congrArg (· ≫ inv f) hf).trans Limits.zero_comp)),
      (linearIsFiniteSemisimple_of_isFiniteAbelian ℂ (PositiveWord C)).isIso_of_ne_zero⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 (G.line a)) (id_nonzero _)).1
    (finrank_endomorphism_eq_one ℂ h) y.hom
  exact ⟨Units.mk0 c fun h => hy (hc.symm.trans ((congrArg (· • _) h).trans (zero_smul ℂ _))), rfl,
    congrArg cell hc.symm⟩

/-- **Isomorphisms between products of lines are multiples of the comparison.** -/
theorem exists_hasScalar {f g : pt C ⟶ pt C} (x : f ≅ g) {bs cs : List (ZMod 2)}
    (hf : f = lines G bs) (hg : g = lines G cs) : ∃ c : ℂˣ, HasScalar G (cell x.hom) bs cs c := by
  subst hf hg
  obtain ⟨c, h, hc⟩ := exists_scalar G ((sumIso G bs).symm ≪≫ x ≪≫ sumIso G cs)
  refine ⟨c, h, ?_⟩
  rw [← hc, sumCell, sumCell, ← cell_comp, ← cell_comp]
  exact congrArg cell (Iso.hom_inv_id_assoc (sumIso G bs) _).symm

end Fusion

end StatementNotions.LineWords
