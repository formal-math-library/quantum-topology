import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Tactic.Ring

open CategoryTheory MonoidalCategory

namespace SkeletalVecG

/-- The skeletal category of `G`-graded vector spaces over `k` with one simple object per
element of `G`. -/
def SkVec (G : Type) (_k : Type) : Type := G

/-- The element of `G` underlying an object. -/
def toG {G k : Type} (g : SkVec G k) : G := g

variable {G : Type} [AddCommGroup G] {k : Type} [Field k]

variable (k) in
/-- The morphisms `g ⟶ h`: the scalars `x` with `x = 0` unless `g = h`, a `k`-submodule of `k`. -/
def homSubmodule (g h : G) : Submodule k k where
  carrier := {x | g ≠ h → x = 0}
  add_mem' := fun {a b} ha hb hne => by
    rw [Set.mem_ofPred_eq.mp ha hne, Set.mem_ofPred_eq.mp hb hne, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' := fun c x hx hne => by
    rw [smul_eq_mul, Set.mem_ofPred_eq.mp hx hne, mul_zero]

/-- The morphism `g ⟶ h` with scalar `x`, for `x` vanishing when `g ≠ h`. -/
def mk' {g h : G} (x : k) (hx : g ≠ h → x = 0) : homSubmodule k g h := ⟨x, hx⟩

/-- The scalar `1` as a morphism `g ⟶ h` for `g = h`. -/
def one' {g h : G} (e : g = h) : homSubmodule k g h := mk' 1 fun hne => absurd e hne

/-- A product of scalars of composable morphisms vanishes between distinct objects. -/
theorem mul_mem' {g h m : G} (x : homSubmodule k g h) (y : homSubmodule k h m) :
    g ≠ m → (x : k) * y = 0 := by
  intro hne
  by_cases e : g = h
  · subst e
    rw [y.2 hne, mul_zero]
  · rw [x.2 e, zero_mul]

/-- The category: composition is multiplication of scalars. -/
scoped instance instCategory : Category (SkVec G k) where
  Hom g h := homSubmodule k (toG g) (toG h)
  id g := one' (G := G) (rfl : toG g = toG g)
  comp x y := mk' ((x : k) * y) (mul_mem' x y)
  id_comp x := Subtype.ext (one_mul (x : k))
  comp_id x := Subtype.ext (mul_one (x : k))
  assoc x y z := Subtype.ext (mul_assoc (x : k) y z)

/-- The scalar of a morphism. -/
def val {g h : SkVec G k} (x : g ⟶ h) : k := (x : homSubmodule k (toG g) (toG h)).1

/-- Morphisms with the same scalar are equal. -/
theorem hom_ext {g h : SkVec G k} {x y : g ⟶ h} (e : val x = val y) : x = y := Subtype.ext e

/-- Composition multiplies scalars. -/
theorem val_comp {g h m : SkVec G k} (x : g ⟶ h) (y : h ⟶ m) : val (x ≫ y) = val x * val y :=
  rfl

/-- The identity has scalar `1`. -/
theorem val_id (g : SkVec G k) : val (𝟙 g) = 1 := rfl

/-- `eqToHom` has scalar `1`. -/
theorem val_eqToHom {g h : SkVec G k} (e : g = h) : val (eqToHom e) = 1 := by
  cases e
  rfl

/-- An isomorphism `g ≅ h` with scalar `1`, for `g = h`. -/
def isoOfEq {g h : SkVec G k} (e : toG g = toG h) : g ≅ h where
  hom := one' e
  inv := one' e.symm
  hom_inv_id := Subtype.ext (mul_one (1 : k))
  inv_hom_id := Subtype.ext (mul_one (1 : k))

/-- If two sums differ, one pair of summands differs. -/
theorem add_ne_of_ne {g h g' h' : G} (e : g + g' ≠ h + h') : g ≠ h ∨ g' ≠ h' := by
  by_contra hc
  push Not at hc
  exact e (by rw [hc.1, hc.2])

/-- The monoidal structure: `g ⊗ h = g + h`, tensor of morphisms the product of scalars, the
associator and unitors `1`. -/
scoped instance instMonoidal : MonoidalCategory (SkVec G k) where
  tensorObj g h := (toG g + toG h : G)
  whiskerLeft g {h m} x := mk' (x : homSubmodule k (toG h) (toG m)).1 fun e =>
    x.2 fun e' => e (by rw [e'])
  whiskerRight {h m} x g := mk' (x : homSubmodule k (toG h) (toG m)).1 fun e =>
    x.2 fun e' => e (by rw [e'])
  tensorHom {g h g' h'} x y := mk' ((x : homSubmodule k (toG g) (toG h)).1 *
      (y : homSubmodule k (toG g') (toG h')).1) fun e => by
    rcases add_ne_of_ne e with e | e
    · rw [x.2 e, zero_mul]
    · rw [y.2 e, mul_zero]
  tensorUnit := (0 : G)
  associator g h m := isoOfEq (add_assoc (toG g) (toG h) (toG m))
  leftUnitor g := isoOfEq (zero_add (toG g))
  rightUnitor g := isoOfEq (add_zero (toG g))
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := Subtype.ext (mul_one (1 : k))
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Subtype.ext (mul_mul_mul_comm _ _ _ _)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := Subtype.ext (by
    show (f₁.1 * f₂.1 * f₃.1 : k) * 1 = 1 * (f₁.1 * (f₂.1 * f₃.1))
    ring)
  leftUnitor_naturality f := Subtype.ext (by
    show (f.1 : k) * 1 = 1 * f.1
    ring)
  rightUnitor_naturality f := Subtype.ext (by
    show (f.1 : k) * 1 = 1 * f.1
    ring)
  pentagon _ _ _ _ := Subtype.ext (by
    show (1 : k) * (1 * 1) = 1 * 1
    ring)
  triangle _ _ := Subtype.ext (by
    show (1 : k) * 1 = 1
    ring)

/-- Left whiskering keeps the scalar. -/
theorem val_whiskerLeft (g : SkVec G k) {h m : SkVec G k} (x : h ⟶ m) : val (g ◁ x) = val x :=
  rfl

/-- Right whiskering keeps the scalar. -/
theorem val_whiskerRight {h m : SkVec G k} (x : h ⟶ m) (g : SkVec G k) : val (x ▷ g) = val x :=
  rfl

/-- The tensor product of morphisms multiplies scalars. -/
theorem val_tensorHom {g h g' h' : SkVec G k} (x : g ⟶ h) (y : g' ⟶ h') :
    val (x ⊗ₘ y) = val x * val y := rfl

/-- The associator has scalar `1`. -/
theorem val_associator_hom (g h m : SkVec G k) : val (α_ g h m).hom = 1 := rfl

/-- The inverse associator has scalar `1`. -/
theorem val_associator_inv (g h m : SkVec G k) : val (α_ g h m).inv = 1 := rfl

/-- The left unitor has scalar `1`. -/
theorem val_leftUnitor_hom (g : SkVec G k) : val (λ_ g).hom = 1 := rfl

/-- The inverse left unitor has scalar `1`. -/
theorem val_leftUnitor_inv (g : SkVec G k) : val (λ_ g).inv = 1 := rfl

/-- The right unitor has scalar `1`. -/
theorem val_rightUnitor_hom (g : SkVec G k) : val (ρ_ g).hom = 1 := rfl

/-- The inverse right unitor has scalar `1`. -/
theorem val_rightUnitor_inv (g : SkVec G k) : val (ρ_ g).inv = 1 := rfl

/-- Additive structure on the morphisms: that of the submodule. -/
scoped instance instPreadditive : Preadditive (SkVec G k) where
  homGroup g h := inferInstanceAs (AddCommGroup (homSubmodule k (toG g) (toG h)))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul (f.1 : k) f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add (f.1 : k) g.1 g'.1)

/-- `k`-linear structure on the morphisms: that of the submodule. -/
scoped instance instLinear : Linear k (SkVec G k) where
  homModule g h := inferInstanceAs (Module k (homSubmodule k (toG g) (toG h)))
  smul_comp _ _ _ r f g := Subtype.ext (smul_mul_assoc r (f.1 : k) g.1)
  comp_smul _ _ _ f r g := Subtype.ext (mul_smul_comm r (f.1 : k) g.1)

/-- Whiskering is additive. -/
scoped instance instMonoidalPreadditive : MonoidalPreadditive (SkVec G k) where
  whiskerLeft_zero := by intros; rfl
  zero_whiskerRight := by intros; rfl
  whiskerLeft_add := by intros; rfl
  add_whiskerRight := by intros; rfl

/-- Whiskering is `k`-linear. -/
scoped instance instMonoidalLinear : MonoidalLinear k (SkVec G k) where
  whiskerLeft_smul := by intros; rfl
  smul_whiskerRight := by intros; rfl

/-- The object `-g`. -/
def negObj (g : SkVec G k) : SkVec G k := (-toG g : G)

/-- `-g` is a left dual of `g`, with `η = ε = 1`. -/
@[instance_reducible] def exactPairing (g : SkVec G k) : ExactPairing (negObj g) g where
  coevaluation' := one' (neg_add_cancel (toG g)).symm
  evaluation' := one' (add_neg_cancel (toG g))
  coevaluation_evaluation' := Subtype.ext (by
    show (1 : k) * (1 * 1) = 1 * 1
    ring)
  evaluation_coevaluation' := Subtype.ext (by
    show (1 : k) * (1 * 1) = 1 * 1
    ring)

/-- Left rigidity: `ᘁg = -g`. -/
scoped instance instLeftRigid : LeftRigidCategory (SkVec G k) where
  leftDual g := { leftDual := negObj g, exact := exactPairing g }

/-- The coevaluation has scalar `1`. -/
theorem val_coevaluation (g : SkVec G k) : val (η_ (ᘁg : SkVec G k) g) = 1 := rfl

/-- The evaluation has scalar `1`. -/
theorem val_evaluation (g : SkVec G k) : val (ε_ (ᘁg : SkVec G k) g) = 1 := rfl

/-- The pivotal structure `g ≅ ᘁᘁg = --g`, the scalar `1`. -/
def pivot (g : SkVec G k) : g ≅ ᘁ(ᘁg : SkVec G k) := isoOfEq (neg_neg (toG g)).symm

/-- The pivotal isomorphism has scalar `1`. -/
theorem val_pivot_hom (g : SkVec G k) : val (pivot g).hom = 1 := rfl

/-- The inverse pivotal isomorphism has scalar `1`. -/
theorem val_pivot_inv (g : SkVec G k) : val (pivot g).inv = 1 := rfl

/-- A morphism between distinct objects is `0`. -/
theorem val_eq_zero_of_ne {g h : SkVec G k} (x : g ⟶ h) (e : toG g ≠ toG h) : val x = 0 := x.2 e

end SkeletalVecG
