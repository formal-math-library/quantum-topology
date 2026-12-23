import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PlanarMatching
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The Temperley–Lieb category

The `R`-linear category with a natural number as object, formal `R`-combinations of planar
matchings as morphisms and stacking as composition, each closed loop being replaced by a scalar
`δ`.
-/

noncomputable section

universe u

namespace Canon

open CategoryTheory

/-- An object of the Temperley–Lieb category with loop value `δ`: a number of marked points on a
line, of any parity.


-/
inductive TLCat {R : Type u} : R → Type where
  /-- The object of the given number of points. -/
  | of (δ : R) (n : ℕ) : TLCat δ

/-- The number of points of an object. -/
abbrev TLCat.n {R : Type u} {δ : R} (X : TLCat δ) : ℕ := X.1

@[ext]
theorem TLCat.ext {R : Type u} {δ : R} {X Y : TLCat δ} (h : X.n = Y.n) : X = Y := by
  cases X; cases Y; cases h; rfl

namespace TLCat

variable {R : Type u} [CommRing R] {δ : R}

/-- The morphisms of the linear Temperley–Lieb category, their identities and their composition:
a morphism from `n` to `m` is a formal `R`-combination of planar matchings with `n` bottom and `m`
top points, and composition is bilinear, stacking the second diagram on the first and multiplying
by `δ` once for each closed loop that is removed.



-/
instance categoryStruct : CategoryStruct (TLCat δ) where
  Hom X Y := PlanarMatching X.n Y.n →₀ R
  id X := Finsupp.single (PlanarMatching.id X.n) 1
  comp f g := f.sum fun D a => g.sum fun E b =>
    Finsupp.single (D.comp E) (a * b * δ ^ D.loopCount E)

instance (X Y : TLCat δ) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (PlanarMatching X.n Y.n →₀ R))

instance (X Y : TLCat δ) : Module R (X ⟶ Y) :=
  inferInstanceAs (Module R (PlanarMatching X.n Y.n →₀ R))

theorem id_def (X : TLCat δ) : 𝟙 X = Finsupp.single (PlanarMatching.id X.n) (1 : R) := rfl

theorem comp_def {X Y Z : TLCat δ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = Finsupp.sum f fun D a => Finsupp.sum g fun E b =>
      Finsupp.single (D.comp E) (a * b * δ ^ D.loopCount E) :=
  rfl

theorem single_comp_single {X Y Z : TLCat δ} (D : PlanarMatching X.n Y.n)
    (E : PlanarMatching Y.n Z.n) (a b : R) :
    CategoryStruct.comp (X := X) (Y := Y) (Z := Z) (Finsupp.single D a) (Finsupp.single E b) =
      Finsupp.single (D.comp E) (a * b * δ ^ D.loopCount E) := by
  rw [comp_def, Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp

theorem zero_comp' {X Y Z : TLCat δ} (g : Y ⟶ Z) : (0 : X ⟶ Y) ≫ g = 0 :=
  Finsupp.sum_zero_index

theorem comp_zero' {X Y Z : TLCat δ} (f : X ⟶ Y) : f ≫ (0 : Y ⟶ Z) = 0 :=
  Finset.sum_eq_zero fun _ _ => Finsupp.sum_zero_index

theorem add_comp' {X Y Z : TLCat δ} (f f' : X ⟶ Y) (g : Y ⟶ Z) :
    (f + f') ≫ g = f ≫ g + f' ≫ g := by
  refine Finsupp.sum_add_index' (fun D => ?_) fun D a a' => ?_
  · simp
  · simp only [add_mul, Finsupp.single_add, Finsupp.sum_add]

theorem comp_add' {X Y Z : TLCat δ} (f : X ⟶ Y) (g g' : Y ⟶ Z) :
    f ≫ (g + g') = f ≫ g + f ≫ g' := by
  rw [comp_def, comp_def, comp_def, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun D _ => ?_
  refine Finsupp.sum_add_index' (fun E => ?_) fun E b b' => ?_
  · simp
  · simp [mul_add, add_mul]

theorem smul_comp' {X Y Z : TLCat δ} (r : R) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (r • f) ≫ g = r • (f ≫ g) := by
  rw [comp_def, comp_def, Finsupp.smul_sum]
  refine (Finsupp.sum_smul_index (fun D => by simp)).trans (Finsupp.sum_congr fun D _ => ?_)
  rw [Finsupp.smul_sum]
  exact Finsupp.sum_congr fun E _ => by rw [Finsupp.smul_single, smul_eq_mul]; ring_nf

theorem comp_smul' {X Y Z : TLCat δ} (r : R) (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ (r • g) = r • (f ≫ g) := by
  rw [comp_def, comp_def, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun D _ => ?_
  rw [Finsupp.smul_sum]
  refine (Finsupp.sum_smul_index (fun E => by simp)).trans (Finsupp.sum_congr fun E _ => ?_)
  rw [Finsupp.smul_single, smul_eq_mul]
  ring_nf

theorem id_comp' {X Y : TLCat δ} (f : X ⟶ Y) : 𝟙 X ≫ f = f := by
  induction f using Finsupp.induction_linear with
  | zero => exact comp_zero' _
  | add f f' hf hf' => exact (comp_add' _ f f').trans (congrArg₂ _ hf hf')
  | single D a => simp [id_def, single_comp_single]

theorem comp_id' {X Y : TLCat δ} (f : X ⟶ Y) : f ≫ 𝟙 Y = f := by
  induction f using Finsupp.induction_linear with
  | zero => exact zero_comp' _
  | add f f' hf hf' => exact (add_comp' f f' _).trans (congrArg₂ _ hf hf')
  | single D a => simp [id_def, single_comp_single]

theorem assoc' {W X Y Z : TLCat δ} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (f ≫ g) ≫ h = f ≫ g ≫ h := by
  induction f using Finsupp.induction_linear with
  | zero => exact (congrArg (· ≫ h) (zero_comp' g)).trans ((zero_comp' h).trans (zero_comp' _).symm)
  | add f f' hf hf' =>
    refine (congrArg (· ≫ h) (add_comp' f f' g)).trans ?_
    exact (add_comp' _ _ h).trans ((congrArg₂ _ hf hf').trans (add_comp' f f' _).symm)
  | single D a =>
    induction g using Finsupp.induction_linear with
    | zero =>
      exact (congrArg (· ≫ h) (comp_zero' _)).trans
        ((zero_comp' h).trans ((comp_zero' _).symm.trans (congrArg _ (zero_comp' h).symm)))
    | add g g' hg hg' =>
      refine (congrArg (· ≫ h) (comp_add' _ g g')).trans ((add_comp' _ _ h).trans ?_)
      exact (congrArg₂ _ hg hg').trans
        ((comp_add' _ _ _).symm.trans (congrArg _ (add_comp' g g' h).symm))
    | single E b =>
      induction h using Finsupp.induction_linear with
      | zero =>
        exact (comp_zero' _).trans ((comp_zero' _).symm.trans (congrArg _ (comp_zero' _).symm))
      | add h h' hh hh' =>
        exact (comp_add' _ h h').trans ((congrArg₂ _ hh hh').trans
          ((comp_add' _ _ _).symm.trans (congrArg _ (comp_add' _ h h').symm)))
      | single F c =>
        simp only [single_comp_single]
        rw [PlanarMatching.comp_assoc]
        congr 1
        calc a * b * δ ^ D.loopCount E * c * δ ^ (D.comp E).loopCount F
            = a * b * c * δ ^ (D.loopCount E + (D.comp E).loopCount F) := by ring
          _ = a * b * c * δ ^ (E.loopCount F + D.loopCount (E.comp F)) := by
              rw [PlanarMatching.loopCount_assoc]
          _ = a * (b * c * δ ^ E.loopCount F) * δ ^ D.loopCount (E.comp F) := by ring

instance : Category (TLCat δ) where
  id_comp := id_comp'
  comp_id := comp_id'
  assoc := assoc'

instance : Preadditive (TLCat δ) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X ⟶ Y))
  add_comp P Q S f f' g := add_comp' (X := P) (Y := Q) (Z := S) f f' g
  comp_add P Q S f g g' := comp_add' (X := P) (Y := Q) (Z := S) f g g'

instance : Linear R (TLCat δ) where
  homModule X Y := inferInstanceAs (Module R (X ⟶ Y))
  smul_comp P Q S r f g := smul_comp' (X := P) (Y := Q) (Z := S) r f g
  comp_smul P Q S f r g := comp_smul' (X := P) (Y := Q) (Z := S) r f g

end TLCat

namespace TL

variable {R : Type u} [CommRing R] (δ : R) {n m k n' m' : ℕ}

/-- The morphism of the Temperley–Lieb category given by one planar matching, with coefficient
one.


-/
def diagram (D : PlanarMatching n m) : TLCat.of δ n ⟶ TLCat.of δ m :=
  Finsupp.single D 1

/-- The planar matchings form a basis of the morphisms from `n` to `m`.


-/
def basis (n m : ℕ) :
    Module.Basis (PlanarMatching n m) R (TLCat.of δ n ⟶ TLCat.of δ m) :=
  Finsupp.basisSingleOne

@[simp] theorem basis_apply (D : PlanarMatching n m) : basis δ n m D = diagram δ D :=
  congrFun Finsupp.coe_basisSingleOne D

theorem diagram_id (n : ℕ) : diagram δ (PlanarMatching.id n) = 𝟙 (TLCat.of δ n) := rfl

theorem diagram_comp (D : PlanarMatching n m) (E : PlanarMatching m k) :
    diagram δ D ≫ diagram δ E = δ ^ D.loopCount E • diagram δ (D.comp E) := by
  refine (TLCat.single_comp_single D E 1 1).trans ?_
  rw [diagram]
  exact (congrArg _ (by ring)).trans (Finsupp.smul_single_one _ _).symm

/-- Horizontal juxtaposition of morphisms, `f` to the left of `g`: the bilinear extension of
juxtaposition of diagrams.


-/
def tensorHom (f : TLCat.of δ n ⟶ TLCat.of δ m) (g : TLCat.of δ n' ⟶ TLCat.of δ m') :
    TLCat.of δ (n + n') ⟶ TLCat.of δ (m + m') :=
  Finsupp.sum f fun D a => Finsupp.sum g fun E b => Finsupp.single (D.tensor E) (a * b)

end TL

end Canon
