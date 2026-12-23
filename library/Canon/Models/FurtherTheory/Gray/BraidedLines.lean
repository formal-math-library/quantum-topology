import Canon.Lemmas.FurtherTheory.Gray.TriangulatorLaws
import Canon.Models.FurtherTheory.Gray.ScalarCells
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.Abel

/-!
# Coloured lines with folds

One object, the elements of a monoid `A` with an involution as 1-morphisms, the elements of an
abelian group `B` as 2-morphisms and the scalars as 3-morphisms of an element to itself. A line `x`
passing through a line `y` gives the scalar `χ x y`, the fold of the 1-morphism `f` is the line
`φ f` and `t f` is its triangulator.

These operations form a linear Gray category exactly when the scalars of lines passing through one
another are multiplicative in both lines. They form one with duals exactly when moreover the folds
are additive and do not see the reversal, the triangulator of a composite is the product of those of
the factors with the scalar of their folds passing through one another, and the triangulators of `f`
and of its reversal multiply to the scalar of the fold of `f` passing through itself.

## Main definitions

* `FurtherTheory.BraidedLines.operations`: the operations.

## Main results

* `FurtherTheory.BraidedLines.isLinearGrayCategoryWithDuals_iff`.
-/

universe w v u

open CategoryTheory Bicategory DefectTQFT

namespace FurtherTheory.BraidedLines

variable {k : Type w} [Field k] {B : Type v}

section Operations

variable [AddCommGroup B] [DecidableEq B] {A : Type u} [Monoid A] [StarMul A]

/-- The operations. The triangulator is zero where the Z and the identity differ. -/
def operations (χ : B → B → kˣ) (φ : A → B) (t : A → k) :
    GrayDualOperations.{w, v, u, 0} k False where
  Obj := Unit
  Hom₁ _ _ := A
  Hom₂ _ _ := B
  Hom₃ x y := cells k x y
  id₁ _ := 1
  comp₁ f g := f * g
  id₂ _ := 0
  comp₂ x y := x + y
  box₂ x y := x + y
  id₃ _ := cell rfl 1
  comp₃ := mulCells fun h h' => h.trans h'
  hcomp₃ := mulCells fun h h' => by rw [h, h']
  box₃ := mulCells fun h h' => by rw [h, h']
  tensorator x y := cell (by abel) (χ x y)
  sharp f := star f
  dagger x := -x
  ev x := cell (add_neg_cancel x) 1
  coev x := cell (neg_add_cancel x).symm 1
  fold f := φ f
  zorro f := φ f - φ (star f)
  straight _ := 0
  zorro_eq f := ⟨star_star f, (mul_assoc f (star f) f).symm,
    show φ f - φ (star f) = 0 + φ f + (-φ (star f) + 0) by abel⟩
  straight_eq f := ⟨(mul_one f).symm, (one_mul f).symm, rfl⟩
  triangulator f := if h : φ f - φ (star f) = 0 then cell h (t f) else 0

end Operations

theorem arrow_heq {x y : B} (h : x = y) : HEq x y := heq_of_eq h

theorem natural_scalar {χ : B → B → kˣ} {x x' y y' : B} (r : cells k x x') (s : cells k y y') :
    r.1 * 1 * (1 * s.1) * (χ x' y' : kˣ) = (χ x y : kˣ) * (1 * s.1 * (r.1 * 1)) := by
  by_cases h₁ : x = x'
  · by_cases h₂ : y = y'
    · subst h₁ h₂; ring
    · simp [s.2 h₂]
  · simp [r.2 h₁]

section Sums

variable [AddCommGroup B]

theorem split_box (x y : B) : x + y = x + 0 + (0 + y) := by abel

theorem spread_right (x y : B) : x + y + 0 = x + 0 + (y + 0) := by abel

theorem spread_left (x y : B) : 0 + (x + y) = 0 + x + (0 + y) := by abel

theorem exchanged_left (y : B) : 0 + y + (0 + 0) = 0 + y := by abel

theorem add_exchanged_left (y : B) : 0 + 0 + (0 + y) = 0 + y := by abel

theorem exchanged_right (x : B) : 0 + 0 + (x + 0) = x + 0 := by abel

theorem add_exchanged_right (x : B) : x + 0 + (0 + 0) = x + 0 := by abel

theorem split_left (x x' y : B) : x + x' + 0 + (0 + y) = x + 0 + (x' + 0 + (0 + y)) := by abel

theorem split_left' (x x' y : B) : 0 + y + (x + x' + 0) = 0 + y + (x + 0) + (x' + 0) := by abel

theorem split_right (x y y' : B) : x + 0 + (0 + (y + y')) = x + 0 + (0 + y) + (0 + y') := by abel

theorem split_right' (x y y' : B) : 0 + (y + y') + (x + 0) = 0 + y + (0 + y' + (x + 0)) := by abel

theorem move_right (x z : B) : x + 0 + 0 + (0 + z) = x + 0 + (0 + (0 + z)) := by abel

theorem move_right' (x z : B) : 0 + z + (x + 0 + 0) = 0 + (0 + z) + (x + 0) := by abel

theorem move_middle (y z : B) : 0 + y + 0 + (0 + z) = 0 + (y + 0 + (0 + z)) := by abel

theorem move_middle' (y z : B) : 0 + z + (0 + y + 0) = 0 + (0 + z + (y + 0)) := by abel

theorem move_back (x y : B) : x + 0 + (0 + y) + 0 = x + 0 + (0 + (y + 0)) := by abel

theorem move_back' (x y : B) : 0 + y + (x + 0) + 0 = 0 + (y + 0) + (x + 0) := by abel

theorem dagger_right (x : B) : -(x + 0) = -x + 0 := by abel

theorem dagger_left (y : B) : -(0 + y) = 0 + -y := by abel

theorem dagger_zero : -(0 : B) + 0 = 0 := by abel

theorem dagger_add (x y : B) : -(x + y) + (x + y) = -y + (-x + x + y) := by abel

theorem add_fold (x y : B) {e : B} (h : e = 0) : x + y = y + (e + (0 + (x + 0))) := by
  subst h; abel

theorem fold_one {A : Type u} [Monoid A] {φ : A → B} (h : ∀ f g, φ (f * g) = φ f + φ g) :
    φ 1 = 0 :=
  add_eq_left.1 ((h 1 1).symm.trans (congrArg φ (mul_one 1)))

variable (χ : B → B → kˣ)

theorem zorro_sum (x y : B) {e₁ e₂ : B} (h₁ : e₁ = 0) (h₂ : e₂ = 0) :
    x - y = 0 + x + (e₁ + (e₂ + -y + 0)) := by
  subst h₁ h₂; abel

/-- The scalar of two lines passing through one another. -/
def passing (x y : B) : k := χ x y

/-- Passing two lines back through one another. -/
def unexchange (x y : B) : cells k (0 + y + (x + 0)) (x + 0 + (0 + y)) :=
  cell (by abel) ((χ x y)⁻¹ : kˣ)

theorem scalar_move_right (x z : B) : (χ (x + 0) z : k) = χ x (0 + z) := by simp

theorem scalar_move_middle (y z : B) : (χ (0 + y) z : k) = 1 * χ y z := by simp

theorem scalar_move_back (x y : B) : (χ x y : k) * 1 = χ x (y + 0) := by simp

variable {χ}

theorem scalar_zero_left (h : ∀ x y z, χ (x + y) z = χ x z * χ y z) (y : B) : (χ 0 y : k) = 1 :=
  congrArg Units.val (mul_eq_left.1 ((h 0 0 y).symm.trans (congrArg (χ · y) (add_zero 0))))

theorem scalar_zero_right (h : ∀ x y z, χ x (y + z) = χ x y * χ x z) (x : B) : (χ x 0 : k) = 1 :=
  congrArg Units.val (mul_eq_left.1 ((h x 0 0).symm.trans (congrArg (χ x) (add_zero 0))))

theorem scalar_split_left (h : ∀ x y z, χ (x + y) z = χ x z * χ y z) (x x' y : B) :
    (χ (x + x') y : k) = 1 * χ x' y * (χ x y * 1) := by
  rw [h, Units.val_mul]
  ring

theorem scalar_split_right (h : ∀ x y z, χ x (y + z) = χ x y * χ x z) (x y y' : B) :
    (χ x (y + y') : k) = χ x y * 1 * (1 * χ x y') := by
  rw [h, Units.val_mul]
  ring

theorem passing_fold (h : ∀ x y z, χ (x + y) z = χ x z * χ y z) {x y e : B} (he : e = 0) :
    (passing χ (0 + (e + -y)) (x + 0))⁻¹ = passing χ y x := by
  subst he
  rw [zero_add, zero_add, add_zero]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [passing, passing, ← Units.val_mul, ← h, neg_add_cancel]
  exact scalar_zero_left h x

end Sums

variable [AddCommGroup B] [DecidableEq B] {A : Type u} [Monoid A] [StarMul A] {χ : B → B → kˣ}
  {φ : A → B} {t : A → k}

/-- Moving the source of a 3-morphism does not change its scalar. -/
theorem val_castSource {a b : (operations χ φ t).Obj} {f g : (operations χ φ t).Hom₁ a b}
    {x x' y : (operations χ φ t).Hom₂ f g} (h : x = x') (r : (operations χ φ t).Hom₃ x y) :
    ((operations χ φ t).toGrayOperations.castSource h r : cells k x' y).1 =
      (r : cells k x y).1 := by
  subst h; rfl

/-- The operations form a linear Gray category if passing is multiplicative in both lines. -/
theorem isCoherent (h₁ : ∀ x y z, χ (x + y) z = χ x z * χ y z)
    (h₂ : ∀ x y z, χ x (y + z) = χ x y * χ x z) :
    (operations χ φ t).toGrayOperations.IsCoherent where
  id_comp₁ f := one_mul (M := A) f
  comp₁_id f := mul_one (M := A) f
  comp₁_assoc f g h := mul_assoc (G := A) f g h
  id_comp₂ x := zero_add (M := B) x
  comp₂_id x := add_zero (M := B) x
  comp₂_assoc x y z := add_assoc (G := B) x y z
  box₂_eq x y := split_box (B := B) x y
  box₂_id _ _ := add_zero (M := B) 0
  box₂_comp_id x y _ := spread_right (B := B) x y
  box₂_id_comp _ _ _ _ x y := spread_left (B := B) x y
  box₂_assoc x y z := arrow_heq (B := B) (add_assoc (G := B) x y z)
  id_box₂ x := arrow_heq (B := B) (zero_add (M := B) x)
  box₂_id₁ x := arrow_heq (B := B) (add_zero (M := B) x)
  id_comp₃ r := Subtype.ext (one_mul _)
  comp₃_id r := Subtype.ext (mul_one _)
  comp₃_assoc r s u := Subtype.ext (mul_assoc _ _ _)
  hcomp₃_assoc r s u := cell_heq (add_assoc (G := B) _ _ _) (add_assoc (G := B) _ _ _)
    (mul_assoc _ _ _)
  id_hcomp₃ r := cell_heq (zero_add (M := B) _) (zero_add (M := B) _) (one_mul _)
  hcomp₃_id r := cell_heq (add_zero (M := B) _) (add_zero (M := B) _) (mul_one _)
  hcomp₃_id_id _ _ := Subtype.ext (one_mul _)
  interchange r r' s s' := Subtype.ext (mul_mul_mul_comm _ _ _ _)
  box₃_eq r s := cell_heq (by exact split_box (B := B) _ _) (by exact split_box (B := B) _ _)
    (show (r.1 : k) * s.1 = r.1 * 1 * (1 * s.1) by ring)
  box₃_id_id _ _ := Subtype.ext (one_mul _)
  box₃_comp r r' s s' := Subtype.ext (mul_mul_mul_comm _ _ _ _)
  box₃_hcomp_id r s _ := cell_heq (by exact spread_right (B := B) _ _)
    (by exact spread_right (B := B) _ _) (show (r.1 : k) * s.1 * 1 = r.1 * 1 * (s.1 * 1) by ring)
  box₃_id_hcomp _ _ _ _ _ _ _ _ r s :=
    cell_heq (by exact spread_left (B := B) _ _) (by exact spread_left (B := B) _ _)
      (show 1 * ((r.1 : k) * s.1) = 1 * r.1 * (1 * s.1) by ring)
  box₃_assoc r s u := cell_heq (add_assoc (G := B) _ _ _) (add_assoc (G := B) _ _ _)
    (mul_assoc _ _ _)
  id_box₃ r := cell_heq (zero_add (M := B) _) (zero_add (M := B) _) (one_mul _)
  box₃_id₁ r := cell_heq (add_zero (M := B) _) (add_zero (M := B) _) (mul_one _)
  tensorator_invertible x y := ⟨unexchange χ x y, Subtype.ext (Units.mul_inv _),
    Subtype.ext (Units.inv_mul _)⟩
  tensorator_natural r s := Subtype.ext (natural_scalar r s)
  tensorator_id_left _ _ _ y := cell_heq (add_exchanged_left (B := B) y)
    (exchanged_left (B := B) y) (scalar_zero_left h₁ y)
  tensorator_id_right x _ := cell_heq (add_exchanged_right (B := B) x)
    (exchanged_right (B := B) x) (scalar_zero_right h₂ x)
  tensorator_comp_left x x' y := by
    refine cell_heq (split_left (B := B) x x' y) (split_left' (B := B) x x' y) ?_
    refine (scalar_split_left h₁ x x' y).trans ?_
    refine congrArg₂ (fun s t : k => s * t) rfl (Eq.trans ?_ (val_castSource (A := A) _ _).symm)
    rfl
  tensorator_comp_right x y y' := by
    refine cell_heq (split_right (B := B) x y y') (split_right' (B := B) x y y') ?_
    refine (scalar_split_right h₂ x y y').trans ?_
    refine congrArg₂ (fun s t : k => s * t) rfl (Eq.trans ?_ (val_castSource (A := A) _ _).symm)
    rfl
  tensorator_box_left x _ _ _ z := cell_heq (move_right (B := B) x z) (move_right' (B := B) x z)
    (scalar_move_right χ x z)
  tensorator_box_middle _ _ _ y _ _ z := cell_heq (move_middle (B := B) y z)
    (move_middle' (B := B) y z) (scalar_move_middle χ y z)
  tensorator_box_right x _ _ y _ := cell_heq (move_back (B := B) x y) (move_back' (B := B) x y)
    (scalar_move_back χ x y)

/-- In a linear Gray category passing is multiplicative in the line in front. -/
theorem map_add_left (hc : (operations χ φ t).toGrayOperations.IsCoherent) (x y z : B) :
    χ (x + y) z = χ x z * χ y z := by
  have h := val_congr (split_left x y z) (split_left' x y z) (hc.tensorator_comp_left
    (a := ()) (b := ()) (c := ()) (f := (1 : A)) (f' := (1 : A)) (f'' := (1 : A)) (g := (1 : A))
    (g' := (1 : A)) x y z)
  have h' : (χ (x + y) z : k) = 1 * χ y z * (χ x z * 1) :=
    h.trans (congrArg ((1 : k) * χ y z * ·) (val_castSource (A := A) _ _))
  exact Units.ext (h'.trans (by rw [Units.val_mul]; ring))

/-- In a linear Gray category passing is multiplicative in the line behind. -/
theorem map_add_right (hc : (operations χ φ t).toGrayOperations.IsCoherent) (x y z : B) :
    χ x (y + z) = χ x y * χ x z := by
  have h := val_congr (split_right x y z) (split_right' x y z) (hc.tensorator_comp_right
    (a := ()) (b := ()) (c := ()) (f := (1 : A)) (f' := (1 : A)) (g := (1 : A))
    (g' := (1 : A)) (g'' := (1 : A)) x y z)
  have h' : (χ x (y + z) : k) = χ x y * 1 * (1 * χ x z) :=
    h.trans (congrArg ((χ x y : k) * 1 * ·) (val_castSource (A := A) _ _))
  exact Units.ext (h'.trans (by rw [Units.val_mul]; ring))

variable {a b c : (operations χ φ t).Obj}

theorem eqToHom_arrow {f g : (operations χ φ t).Hom₁ a b} (h : f = g) :
    (eqToHom h : f ⟶ g) = (0 : B) := by
  subst h; rfl

variable [Fact (operations χ φ t).toGrayOperations.IsCoherent]

/-- The scalar of a 3-morphism. -/
abbrev val {f g : (operations χ φ t).Hom₁ a b} {x y : f ⟶ g} (r : x ⟶ y) : k :=
  (r : cells k x y).1

theorem val_eqToHom {f g : (operations χ φ t).Hom₁ a b} {x y : f ⟶ g} (h : x = y) :
    val (eqToHom h) = 1 := by
  subst h; rfl

theorem hom₃_ext {f g : (operations χ φ t).Hom₁ a b} {x y : f ⟶ g} {r s : x ⟶ y}
    (h : val r = val s) : r = s :=
  Subtype.ext h

theorem val_comp {f g : (operations χ φ t).Hom₁ a b} {x y z : f ⟶ g} (r : x ⟶ y) (s : y ⟶ z) :
    val (r ≫ s) = val r * val s :=
  rfl

theorem val_whiskerLeft {f g h : (operations χ φ t).Hom₁ a b} (w : f ⟶ g) {x y : g ⟶ h}
    (r : x ⟶ y) : val (w ◁ r) = val r :=
  one_mul _

theorem val_whiskerRight {f g h : (operations χ φ t).Hom₁ a b} {x y : f ⟶ g} (r : x ⟶ y)
    (w : g ⟶ h) : val (r ▷ w) = val r :=
  mul_one _

theorem val_ev {f g : (operations χ φ t).Hom₁ a b} (x : f ⟶ g) :
    val ((operations χ φ t).evHom x) = 1 :=
  rfl

theorem val_coev {f g : (operations χ φ t).Hom₁ a b} (x : f ⟶ g) :
    val ((operations χ φ t).coevHom x) = 1 :=
  rfl

/-- The mate of a 3-morphism. -/
def mate {f g : (operations χ φ t).Hom₁ a b} {x y : f ⟶ g} (r : x ⟶ y) :
    (operations χ φ t).daggerHom y ⟶ (operations χ φ t).daggerHom x :=
  (⟨val r, fun h => (r : cells k x y).2 fun e => h (congrArg Neg.neg e.symm)⟩ : cells k _ _)

theorem val_mate {f g : (operations χ φ t).Hom₁ a b} {x y : f ⟶ g} (r : x ⟶ y) :
    val (mate r) = val r :=
  rfl

/-- The laws of the dual operations hold if the folds are additive. -/
theorem hasDualLaws (h : ∀ f g, φ (f * g) = φ f + φ g) : (operations χ φ t).HasDualLaws where
  dagger_id _ := neg_zero (G := B)
  dagger_comp x y := neg_add_rev (G := B) x y
  dagger_dagger x := neg_neg (G := B) x
  dagger_rmapHom x _ := dagger_right (B := B) x
  dagger_lmapHom _ _ _ y := dagger_left (B := B) y
  zigzag_dagger x := hom₃_ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_eqToHom, val_ev, val_coev, one_mul])
  zigzag x := hom₃_ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_eqToHom, val_ev, val_coev, one_mul])
  coev_id _ := cell_heq rfl (dagger_zero (B := B)) rfl
  coev_comp x y := cell_heq rfl (dagger_add (B := B) x y) (by
    show (1 : k) = val ((operations χ φ t).coevHom y ≫ eqToHom (by simp) ≫
      (operations χ φ t).daggerHom y ◁ (operations χ φ t).coevHom x ▷ y)
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_eqToHom, val_coev, one_mul])
  slide r := ⟨mate r, hom₃_ext (by
      simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_coev, val_mate]), hom₃_ext (by
      simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_coev, val_mate, val_eqToHom]
      erw [val_eqToHom]
      simp only [one_mul, mul_one])⟩
  sharp_sharp f := star_star (R := A) f
  sharp_id _ := star_one A
  fold_id _ := arrow_heq (B := B) (fold_one h)
  sharp_comp f g := star_mul (R := A) f g
  fold_comp f g := arrow_heq (B := B)
    ((h f g).trans (add_fold (φ f) (φ g) (eqToHom_arrow (A := A) _)))

variable (χ φ t) in
/-- The whiskering data of the operations. -/
noncomputable abbrev lineData : GrayData.{w, v, u, 0} :=
  GrayOperations.IsCoherent.grayData (operations χ φ t).toGrayOperations

/-- The scalar of a 3-morphism of the whiskering data. -/
def scalar {a b : (lineData χ φ t).Obj} {f g : (lineData χ φ t).Hom a b} {x y : f ⟶ g}
    (r : x ⟶ y) : k :=
  val (A := A) (χ := χ) (φ := φ) (t := t) (a := a) (b := b) r

section Scalar

variable {a b c : (lineData χ φ t).Obj} {f g h : (lineData χ φ t).Hom a b}

theorem scalar_comp {x y z : f ⟶ g} (r : x ⟶ y) (s : y ⟶ z) :
    scalar (r ≫ s) = scalar r * scalar s :=
  rfl

theorem scalar_eqToHom {x y : f ⟶ g} (e : x = y) : scalar (eqToHom e) = 1 := by
  subst e; rfl

theorem scalar_whiskerLeft (w : f ⟶ g) {x y : g ⟶ h} (r : x ⟶ y) : scalar (w ◁ r) = scalar r :=
  one_mul _

theorem scalar_whiskerRight {x y : f ⟶ g} (r : x ⟶ y) (w : g ⟶ h) : scalar (r ▷ w) = scalar r :=
  mul_one _

theorem scalar_rmap₂ {x y : f ⟶ g} (r : x ⟶ y) (w : (lineData χ φ t).Hom b c) :
    scalar ((lineData χ φ t).rmap₂ r w) = scalar r :=
  mul_one _

theorem scalar_lmap₂ (w : (lineData χ φ t).Hom c a) {x y : f ⟶ g} (r : x ⟶ y) :
    scalar ((lineData χ φ t).lmap₂ w r) = scalar r :=
  one_mul _

theorem scalar_tens (x : f ⟶ g) {p q : (lineData χ φ t).Hom b c} (y : p ⟶ q) :
    scalar ((lineData χ φ t).tens x y).hom = passing χ x y :=
  rfl

theorem scalar_inv {x y : f ⟶ g} (e : x ≅ y) : scalar e.inv = (scalar e.hom)⁻¹ :=
  eq_inv_of_mul_eq_one_right (congrArg scalar e.hom_inv_id)

end Scalar

variable (H : (operations χ φ t).HasDualLaws)

theorem val_mate_eq {f g : (operations χ φ t).Hom₁ a b} {x y : f ⟶ g} (r : x ⟶ y) :
    val ((H.pivotal a b).toRightDuals.mate r) = val r := by
  have h₁ : (operations χ φ t).coevHom x ≫ (operations χ φ t).daggerHom x ◁ r =
      (operations χ φ t).coevHom y ≫ mate r ▷ y := hom₃_ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_coev, val_mate])
  exact congrArg val (unit_comp_eq_iff (H.adjunction x) (H.adjunction y) (mate r) r |>.1 h₁)

theorem zorro_eq (f : (operations χ φ t).Hom₁ a b) :
    (operations χ φ t).zorro f = H.foldData.zorro f :=
  zorro_sum (φ (show A from f)) (φ (star (show A from f))) (eqToHom_arrow (A := A) _)
    (eqToHom_arrow (A := A) _)

theorem straight_eq (f : (operations χ φ t).Hom₁ a b) : (operations χ φ t).straight f =
    GrayData.straight (G := lineData χ φ t) f :=
  (eqToHom_arrow (A := A) _).symm

omit [Fact (operations χ φ t).toGrayOperations.IsCoherent] in
theorem val_triangulator (f : A) (h : φ (star f) = φ f) :
    ((operations χ φ t).triangulator (a := ()) (b := ()) f : cells k _ _).1 = t f := by
  show Subtype.val (if h : φ f - φ (star f) = 0 then cell h (t f) else (0 : cells k _ _)) = t f
  rw [dif_pos (sub_eq_zero.2 h.symm)]
  rfl

section Loops

variable {a b c : (lineData χ φ t).Obj}

theorem scalar_mate {f g : (lineData χ φ t).Hom a b} {x y : f ⟶ g} (r : x ⟶ y) :
    scalar ((H.foldData.pivotal a b).toRightDuals.mate r) = scalar r :=
  val_mate_eq (a := a) (b := b) H r

variable (T : ∀ {a b : (lineData χ φ t).Obj} (f : (lineData χ φ t).Hom a b),
  H.foldData.zorro f ≅ GrayData.straight f)

/-- The triangulator of the composite, as its axiom composes it from those of the factors. -/
theorem scalar_compTriangulator (f : (lineData χ φ t).Hom a b) (g : (lineData χ φ t).Hom b c) :
    scalar (H.foldData.compTriangulator T f g) = (passing χ
      ((lineData χ φ t).lmap f (H.foldData.ev g))
      ((lineData χ φ t).rmap (H.foldData.fold f) g))⁻¹ *
        (scalar (T g).hom * scalar (T f).hom) := by
  unfold GrayData.FoldData.compTriangulator
  simp only [scalar_comp, scalar_eqToHom, scalar_whiskerLeft, scalar_whiskerRight, scalar_inv,
    scalar_tens, scalar_lmap₂, scalar_rmap₂, one_mul, mul_one]

/-- The endomorphism of the fold of `f` that the untwisting law asks to be the identity. -/
theorem scalar_twistLoop (f : (lineData χ φ t).Hom a b) :
    scalar (H.foldData.twistLoop T f) = (scalar (T f).hom)⁻¹ *
      (passing χ (H.foldData.fold f) (H.foldData.fold f) *
        (scalar (T (H.foldData.sharp f)).hom)⁻¹) := by
  unfold GrayData.FoldData.twistLoop
  simp only [scalar_comp, scalar_eqToHom, scalar_whiskerLeft, scalar_whiskerRight, scalar_inv,
    scalar_tens, scalar_lmap₂, scalar_rmap₂, scalar_mate, one_mul, mul_one]

/-- Invertible triangulators force the fold of `f` and that of its reversal to be equal. -/
theorem fold_star (f : (lineData χ φ t).Hom a b)
    (e : H.foldData.zorro f ≅ GrayData.straight f) : φ (star (R := A) f) = φ f := by
  have h₁ : scalar e.hom ≠ 0 := fun h => zero_ne_one (α := k)
    (((congrArg (· * scalar e.inv) h).trans (zero_mul _)).symm.trans
      (congrArg scalar e.hom_inv_id))
  have h₂ : (H.foldData.zorro f : B) = (GrayData.straight f : B) :=
    not_not.1 fun h => h₁ ((e.hom : cells k _ _).2 h)
  have h₃ : φ (show A from f) - φ (star (R := A) f) = 0 := (zorro_eq (a := a) (b := b) H f).trans
    (h₂.trans (straight_eq (A := A) (a := a) (b := b) f).symm)
  exact (sub_eq_zero.1 h₃).symm

/-- The scalar of an isomorphism that is the triangulator. -/
theorem scalar_eq (f : (lineData χ φ t).Hom a b) (e : H.foldData.zorro f ≅ GrayData.straight f)
    (he : HEq e.hom ((operations χ φ t).triangulator (a := a) (b := b) f)) :
    scalar e.hom = t f :=
  (val_congr (zorro_eq (a := a) (b := b) H f).symm (straight_eq (A := A) (a := a) (b := b) f).symm
    he).trans (val_triangulator (A := A) f (fold_star H f e))

end Loops

/-- Equal lines are isomorphic by every nonzero scalar. -/
def scalarIso {f g : (operations χ φ t).Hom₁ a b} {x y : f ⟶ g} (h : x = y) (r : kˣ) : x ≅ y where
  hom := (cell h r.1 : cells k x y)
  inv := (cell h.symm (r⁻¹ : kˣ) : cells k y x)
  hom_inv_id := hom₃_ext r.mul_inv
  inv_hom_id := hom₃_ext r.inv_mul

theorem untwist_eq {r s p : k} (h : r * s = p) (hr : r ≠ 0) (hs : s ≠ 0) : r⁻¹ * (p * s⁻¹) = 1 := by
  rw [← h, mul_assoc, mul_inv_cancel₀ hs, mul_one, inv_mul_cancel₀ hr]

omit [Fact (operations χ φ t).toGrayOperations.IsCoherent] in
/-- Coloured lines with folds form a linear Gray category with duals exactly if passing is
multiplicative in both lines, the folds are additive and do not see the reversal, and the
triangulators satisfy the two axioms of a composite and of the untwisting. -/
theorem isLinearGrayCategoryWithDuals_iff : (operations χ φ t).IsLinearGrayCategoryWithDuals ↔
    ((∀ x y z, χ (x + y) z = χ x z * χ y z) ∧ ∀ x y z, χ x (y + z) = χ x y * χ x z) ∧
      ((∀ f g, φ (f * g) = φ f + φ g) ∧ ∀ f, φ (star f) = φ f) ∧
        (∀ f g, t (f * g) = χ (φ g) (φ f) * (t f * t g)) ∧
          ∀ f, t f * t (star f) = χ (φ f) (φ f) := by
  rw [GrayDuals.isLinearGrayCategoryWithDuals_iff]
  constructor
  · rintro ⟨hc, H, T⟩
    have h₁ := map_add_left hc.out
    have h₂ := map_add_right hc.out
    let e : ∀ {a b : (lineData χ φ t).Obj} (f : (lineData χ φ t).Hom a b),
      H.foldData.zorro f ≅ GrayData.straight f := fun f => (T.exists_iso f).choose
    have he : ∀ {a b : (lineData χ φ t).Obj} (f : (lineData χ φ t).Hom a b),
      scalar (e f).hom = t f := fun f => scalar_eq H f (e f) (T.exists_iso f).choose_spec
    refine ⟨⟨h₁, h₂⟩, ⟨fun f g => ?_, fun f => fold_star (a := ()) (b := ()) H f (e f)⟩,
      fun f g => ?_, fun f => ?_⟩
    · exact (eq_of_heq (H.fold_comp (a := ()) (b := ()) (c := ()) f g)).trans
        (add_fold (φ f) (φ g) (eqToHom_arrow (A := A) _)).symm
    · have h := congrArg scalar (T.triangulator_comp e (fun f => (T.exists_iso f).choose_spec)
        (a := ()) (b := ()) (c := ()) f g)
      refine (he (a := ()) (b := ()) (f * g)).symm.trans (h.trans
        ((scalar_compTriangulator (a := ()) (b := ()) (c := ()) H e f g).trans ?_))
      refine (congrArg₂ (· * ·) (passing_fold h₁ (eqToHom_arrow (A := A) _))
        (congrArg₂ (· * ·) (he (a := ()) (b := ()) g) (he (a := ()) (b := ()) f))).trans ?_
      exact congrArg₂ (· * ·) (congrArg (passing χ · (φ f))
        (fold_star (a := ()) (b := ()) H g (e g))) (mul_comm (t g) (t f))
    · have h := congrArg scalar (T.untwist e (fun f => (T.exists_iso f).choose_spec)
        (a := ()) (b := ()) f)
      have h' : (t f)⁻¹ * (passing χ (φ f) (φ f) * (t (star (R := A) f))⁻¹) = 1 :=
        (congrArg₂ (· * ·) (congrArg Inv.inv (he (a := ()) (b := ()) f)).symm
          (congrArg (passing χ (φ f) (φ f) * ·)
            (congrArg Inv.inv (he (a := ()) (b := ()) (star (R := A) f))).symm)).trans
          ((scalar_twistLoop (a := ()) (b := ()) H e f).symm.trans h)
      have h₁ : t f ≠ 0 := fun h₀ => by simp [h₀] at h'
      have h₂ : t (star f) ≠ 0 := fun h₀ => by simp [h₀] at h'
      field_simp at h'
      exact h'.symm
  · rintro ⟨⟨hl, hr⟩, ⟨h₁, h₂⟩, h₃, h₄⟩
    have h₀ : ∀ f, t f ≠ 0 := fun f h => (χ (φ f) (φ f)).ne_zero ((h₄ f).symm.trans (by simp [h]))
    have : Fact (operations χ φ t).toGrayOperations.IsCoherent := ⟨isCoherent hl hr⟩
    have H := hasDualLaws (χ := χ) (t := t) h₁
    have hz (f : A) : φ f - φ (star f) = 0 := sub_eq_zero.2 (h₂ f).symm
    refine ⟨this, H, zorro_eq H, straight_eq, fun {a b} f => ?_, fun _ => ?_,
      fun e he a b c f g => ?_, fun e he a b f => ?_⟩
    · exact ⟨scalarIso (A := A)
        ((zorro_eq H f).symm.trans ((hz f).trans (straight_eq (A := A) f)))
        (Units.mk0 _ (h₀ f)), cell_heq (zorro_eq H f).symm (straight_eq (A := A) f).symm
          (val_triangulator (A := A) f (h₂ f)).symm⟩
    · have h : t 1 = 1 := by
        simpa [fold_one h₁, scalar_zero_left hl, h₀] using h₃ 1 1
      exact cell_heq (hz 1) rfl ((val_triangulator 1 (h₂ 1)).trans h)
    · have hv {a b : (lineData χ φ t).Obj} (f : (lineData χ φ t).Hom a b) :
        scalar (e f).hom = t f := scalar_eq H f (e f) (he f)
      refine hom₃_ext (A := A) ((hv _).trans ((h₃ f g).trans ?_))
      refine Eq.trans ?_ (scalar_compTriangulator H e f g).symm
      refine Eq.trans ?_ (congrArg₂ (· * ·) (passing_fold hl (eqToHom_arrow (A := A) _)).symm
        (congrArg₂ (· * ·) (hv g).symm (hv f).symm))
      exact congrArg₂ (· * ·) (congrArg (passing χ · (φ f)) (h₂ g).symm) (mul_comm (t f) (t g))
    · have hv {a b : (lineData χ φ t).Obj} (f : (lineData χ φ t).Hom a b) :
        scalar (e f).hom = t f := scalar_eq H f (e f) (he f)
      refine hom₃_ext (A := A) ((scalar_twistLoop H e f).trans ?_)
      exact (congrArg₂ (· * ·) (congrArg Inv.inv (hv f)) (congrArg (passing χ (φ f) (φ f) * ·)
        (congrArg Inv.inv (hv (star (R := A) f))))).trans (untwist_eq (h₄ f) (h₀ f) (h₀ _))

end FurtherTheory.BraidedLines
