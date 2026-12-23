import Canon.Lemmas.ShortProofs.FusionTwo.NumberLines

/-!
# Labelled lines

The strict linear bicategory with the natural numbers as objects, the natural numbers as
1-morphisms between any two of them, composed by addition, and the rationals as 2-morphisms, with
the functors that multiply degrees.
-/

open CategoryTheory Bicategory
open ShortProofs.FusionTwo.NonWhiskering

namespace ShortProofs.FusionTwo.TwistedTensor

/-- An object: a natural number. -/
structure Label : Type where
  /-- The natural number. -/
  num : ℕ

instance : Bicategory.{0, 0} Label where
  Hom _ _ := Line
  id _ := ⟨0⟩
  comp p q := ⟨p.deg + q.deg⟩
  homCategory _ _ := inferInstanceAs (Category Line)
  whiskerLeft _ _ _ η := cell (val η)
  whiskerRight η _ := cell (val η)
  associator p q r := eqToIso (Line.ext (add_assoc p.deg q.deg r.deg))
  leftUnitor p := eqToIso (Line.ext (zero_add p.deg))
  rightUnitor p := eqToIso (Line.ext (add_zero p.deg))
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := val_ext (by simp)
  comp_whiskerLeft _ _ _ _ η := val_ext (by simp)
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := val_ext (by simp)
  whiskerRight_comp η _ _ := val_ext (by simp)
  whisker_assoc _ _ _ η _ := val_ext (by simp)
  whisker_exchange η θ := val_ext (mul_comm _ _)
  pentagon _ _ _ _ := val_ext (by simp)
  triangle _ _ := val_ext (by simp)

instance : Bicategory.Strict Label where
  id_comp p := Line.ext (zero_add p.deg)
  comp_id p := Line.ext (add_zero p.deg)
  assoc p q r := Line.ext (add_assoc p.deg q.deg r.deg)
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

instance (x y : Label) : Preadditive (x ⟶ y) where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℚ)
  add_comp _ _ _ η η' θ := val_ext (add_mul (val η) (val η') (val θ))
  comp_add _ _ _ η θ θ' := val_ext (mul_add (val η) (val θ) (val θ'))

instance (x y : Label) : Linear ℚ (x ⟶ y) where
  homModule _ _ := inferInstanceAs (Module ℚ ℚ)
  smul_comp _ _ _ r η θ := val_ext (mul_assoc r (val η) (val θ))
  comp_smul _ _ _ η r θ := val_ext (mul_left_comm (val η) r (val θ))

instance : LocallyLinear ℚ Label where
  homFinite _ _ := ⟨fun _ _ => inferInstanceAs (FiniteDimensional ℚ ℚ)⟩
  whiskerLeft_add _ _ _ _ _ := rfl
  whiskerLeft_smul _ _ _ _ _ := rfl
  add_whiskerRight _ _ _ := rfl
  smul_whiskerRight _ _ _ := rfl

/-- Multiplying degrees by `n` and keeping scalars. -/
def scale (n : ℕ) : Line ⥤ Line where
  obj p := ⟨n * p.deg⟩
  map η := cell (val η)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An associator has scalar `1`. -/
theorem val_associator_hom {x y z w : Label} (p : x ⟶ y) (q : y ⟶ z) (s : z ⟶ w) :
    val (α_ p q s).hom = 1 :=
  val_eqToHom (Line.ext (add_assoc (Line.deg p) (Line.deg q) (Line.deg s)))

/-- The inverse of an associator has scalar `1`. -/
theorem val_associator_inv {x y z w : Label} (p : x ⟶ y) (q : y ⟶ z) (s : z ⟶ w) :
    val (α_ p q s).inv = 1 :=
  val_eqToHom (Line.ext (add_assoc (Line.deg p) (Line.deg q) (Line.deg s))).symm

/-- A composite of seven 2-morphisms with scalar `1` has scalar `1`. -/
theorem one_eq_prod {a b c d e f g : ℚ} (ha : a = 1) (hb : b = 1) (hc : c = 1) (hd : d = 1)
    (he : e = 1) (hf : f = 1) (hg : g = 1) : 1 = a * (b * (c * (d * (e * (f * g))))) := by
  subst_vars
  norm_num

/-- The invertible 2-morphism `1` between any two 1-morphisms. -/
def oneIso (p q : Line) : p ≅ q where
  hom := cell 1
  inv := cell 1
  hom_inv_id := val_ext (by simp)
  inv_hom_id := val_ext (by simp)

/-- Functors that multiply degrees by equal factors are equal. -/
theorem scale_congr {m n : ℕ} (h : m = n) : scale m = scale n := congrArg scale h

/-- Scaling twice multiplies the factors. -/
theorem scale_comp_scale (m n : ℕ) : scale m ⋙ scale n = scale (n * m) :=
  CategoryTheory.Functor.ext (fun p => Line.ext (mul_assoc n m p.deg).symm) fun p q η =>
    val_ext (by
    simp [scale]
    erw [val_eqToHom, one_mul, mul_one])

/-- Scaling by `1` is the identity. -/
theorem scale_one : scale 1 = 𝟭 Line :=
  CategoryTheory.Functor.ext (fun p => Line.ext (one_mul p.deg)) fun p q η => val_ext (by
    simp [scale]
    erw [val_eqToHom, one_mul, mul_one])

end ShortProofs.FusionTwo.TwistedTensor
