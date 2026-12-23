/-
The zero category and the zero bimodule category between two finite tensor categories.
-/
import Canon.Lemmas.TensorCat.InducedFunctor
import Canon.Lemmas.TensorCat.Lineators
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.Lemmas.TensorCat.TrivialAction
import Canon.Lemmas.TensorCat.ZeroCat
import Canon.TensorCat.BalancedCategory
import Canon.TensorCat.RelativeDeligne
import Canon.TensorCat.TC.Bicategory

/-!
# The zero bimodule category

The zero category `TensorCat.ZeroCat` is finite abelian. With every object of two finite tensor categories `A` and `B`
acting as the identity functor it is a finite bimodule category, the zero 1-morphism from
`A` to `B` of the 3-category of finite tensor categories.

* `TensorCat.isRelativeDeligneProduct_zeroCat`: a balanced functor `M × N → 0` is a relative
  Deligne tensor product when all objects of `M`, or all objects of `N`, are zero objects.
* `TensorCat.FinBimodCat.zero A B`: the zero bimodule category.
* `TensorCat.FinBimodCat.toZero`, `TensorCat.FinBimodCat.ofZero`: the bimodule functors to
  and from the zero bimodule category.
* `TensorCat.FinBimodCat.zeroBalanced M N`, `TensorCat.FinBimodCat.zeroLineators M N`: the
  balanced functor from `M × N` to the zero bimodule category, and its lineators.
* `TensorCat.isInducedFunctor_of_isZero`, `TensorCat.FinBimodCat.nonempty_iso_of_isZero`:
  into a bimodule category all of whose objects are zero objects, every bimodule functor is
  induced by every pair of bimodule functors, and any two bimodule functors are isomorphic.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Universal

open ZeroObject

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]

/-- A balanced functor `M × N → 0` into the zero category is a relative Deligne tensor
product of `M` and `N` as soon as every object of `M`, or every object of `N`, is a zero
object: balanced functors out of `M × N` then take zero objects as values, as do right exact
linear functors out of the zero category. -/
theorem isRelativeDeligneProduct_zeroCat (b : BalancedFunctor k C M N ZeroCat.{v, u})
    (h : (∀ m : M, IsZero m) ∨ ∀ n : N, IsZero n) : IsRelativeDeligneProduct k b where
  abelian := ⟨ZeroCat.abelian, rfl⟩
  isEquivalence L _ _ _ := by
    have hG : ∀ (G : (rightExactLinear k ZeroCat.{v, u} L).FullSubcategory) (z : ZeroCat.{v, u}),
        IsZero (G.obj.obj z) := fun G z => by
      have := G.property.1
      exact G.obj.map_isZero (ZeroCat.isZero z)
    have hF : ∀ (F : BalancedFunctor k C M N L) (m : M) (n : N),
        IsZero ((F.functor.obj m).obj n) := fun F m n => by
      rcases h with hM | hN
      · have := (F.isRightExactBilinear.2 n).1
        exact (F.functor.flip.obj n).map_isZero (hM m)
      · have := (F.isRightExactBilinear.1 m).1
        exact (F.functor.obj m).map_isZero (hN n)
    exact
      { faithful := ⟨fun {X Y} f g _ => by
          apply ObjectProperty.hom_ext
          ext z
          exact (hG X z).eq_of_src _ _⟩
        full := ⟨fun {X Y} f =>
          ⟨ObjectProperty.homMk
              { app := fun z => 0
                naturality := fun _ _ _ => (hG X _).eq_of_src _ _ },
            by
              apply BalancedFunctor.Hom.ext
              ext m n
              exact (hF _ m n).eq_of_src _ _⟩⟩
        essSurj := ⟨fun F =>
          ⟨⟨(Functor.const _).obj 0, isRightExactLinear_const_of_isZero (isZero_zero L)⟩,
            ⟨BalancedFunctor.isoMk
              (NatIso.ofComponents
                (fun m => NatIso.ofComponents (fun n => (isZero_zero L).iso (hF F m n))
                  (fun _ => (isZero_zero L).eq_of_src _ _))
                (fun _ => by
                  ext n
                  exact (isZero_zero L).eq_of_src _ _))
              (fun m c n => (isZero_zero L).eq_of_src _ _)⟩⟩⟩ }

end Universal

section Relations

variable {k : Type w} [Field k]
variable {A B C : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {M' : Type u} [Category.{v} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction A M'] [MonoidalRightAction B M'] [BimoduleCategory A B M']
variable {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction B N'] [MonoidalRightAction C N'] [BimoduleCategory B C N']
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [BimoduleCategory A C P']

/-- Into a bimodule category all of whose objects are zero objects, every bimodule functor
is induced by every pair of bimodule functors. -/
theorem isInducedFunctor_of_isZero (b : BalancedFunctor k B M N P)
    [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
    [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
    (b' : BalancedFunctor k B M' N' P')
    [∀ n : N', Functor.LeftLinear (b'.functor.flip.obj n) A]
    [∀ m : M', Functor.RightLinear (b'.functor.obj m) C]
    (F : BimoduleFunctor k A B M M') (G : BimoduleFunctor k B C N N')
    (H : BimoduleFunctor k A C P P') (hP' : ∀ x : P', IsZero x) :
    IsInducedFunctor b b' F G H :=
  ⟨fun _ _ => (hP' _).iso (hP' _), fun _ _ => (hP' _).eq_of_tgt _ _,
    fun _ _ _ => (hP' _).eq_of_tgt _ _, fun _ _ _ => (hP' _).eq_of_tgt _ _,
    fun _ _ _ => (hP' _).eq_of_tgt _ _⟩

end Relations

namespace FinBimodCat

variable {k : Type w} [Field k]

/-- Two bimodule functors into a finite bimodule category all of whose objects are zero
objects are isomorphic. -/
theorem nonempty_iso_of_isZero {A B : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k A B}
    (hN : ∀ n : N.carrier, IsZero n) (f g : M ⟶ N) : Nonempty (f ≅ g) :=
  ⟨{ hom := ⟨{ app := fun _ => (hN _).to_ _
               naturality := fun _ _ _ => (hN _).eq_of_tgt _ _ },
        fun _ _ => (hN _).eq_of_tgt _ _, fun _ _ => (hN _).eq_of_tgt _ _⟩
     inv := ⟨{ app := fun _ => (hN _).to_ _
               naturality := fun _ _ _ => (hN _).eq_of_tgt _ _ },
        fun _ _ => (hN _).eq_of_tgt _ _, fun _ _ => (hN _).eq_of_tgt _ _⟩
     hom_inv_id := by
       apply BimoduleFunctor.hom_ext
       ext m
       exact (hN _).eq_of_tgt _ _
     inv_hom_id := by
       apply BimoduleFunctor.hom_ext
       ext m
       exact (hN _).eq_of_tgt _ _ }⟩

/-- The zero bimodule category between two finite tensor categories `A` and `B`: the zero
category, on which every object of `A` and of `B` acts as the identity functor. It is a
finite bimodule category, the zero 1-morphism from `A` to `B`. -/
def zero (A B : FinTensorCat.{w, v, u} k) : FinBimodCat k A B :=
  letI : MonoidalLeftAction A.carrier ZeroCat.{v, u} := trivialLeftAction A.carrier ZeroCat
  letI : MonoidalRightAction B.carrier ZeroCat.{v, u} := trivialRightAction B.carrier ZeroCat
  { carrier := ZeroCat.{v, u}
    bimodule :=
      { middleAssocIso := fun _ m _ => Iso.refl m
        middleAssocIso_hom_naturality := fun _ _ _ => Subsingleton.elim _ _
        pentagon_left := fun _ _ _ _ => Subsingleton.elim _ _
        pentagon_right := fun _ _ _ _ => Subsingleton.elim _ _
        triangle_left := fun _ _ => Subsingleton.elim _ _
        triangle_right := fun _ _ => Subsingleton.elim _ _ }
    isFiniteAbelian := ZeroCat.isFiniteAbelian k
    leftAction_bilinear :=
      ⟨fun _ => isRightExactLinear_toZeroCat _, fun _ => isRightExactLinear_toZeroCat _⟩
    rightAction_bilinear :=
      ⟨fun _ => isRightExactLinear_toZeroCat _, fun _ => isRightExactLinear_toZeroCat _⟩ }

variable {A B C : FinTensorCat.{w, v, u} k}

instance zero_subsingleton_hom (x y : (zero A B).carrier) : Subsingleton (x ⟶ y) :=
  ZeroCat.subsingleton_hom x y

/-- Every object of the zero bimodule category is a zero object. -/
theorem zero_isZero (x : (zero A B).carrier) : IsZero x :=
  ZeroCat.isZero x

/-- The functor from a finite bimodule category to the zero bimodule category, a right exact
bimodule functor. -/
def toZero (M : FinBimodCat k A B) : M ⟶ zero A B where
  toFunctor := (Functor.const _).obj (default : ZeroCat.{v, u})
  leftLinear :=
    { μₗ := fun _ _ => PUnit.unit
      μₗ_naturality_left := fun _ _ => Subsingleton.elim _ _
      μₗ_naturality_right := fun _ _ _ _ => Subsingleton.elim _ _
      μₗ_associativity := fun _ _ _ => Subsingleton.elim _ _
      μₗ_unitality := fun _ => Subsingleton.elim _ _
      δₗ := fun _ _ => PUnit.unit
      δₗ_naturality_left := fun _ _ => Subsingleton.elim _ _
      δₗ_naturality_right := fun _ _ _ _ => Subsingleton.elim _ _
      δₗ_associativity := fun _ _ _ => Subsingleton.elim _ _
      δₗ_unitality_inv := fun _ => Subsingleton.elim _ _
      μₗ_comp_δₗ := fun _ _ => Subsingleton.elim _ _
      δₗ_comp_μₗ := fun _ _ => Subsingleton.elim _ _ }
  rightLinear :=
    { μᵣ := fun _ _ => PUnit.unit
      μᵣ_naturality_left := fun _ _ => Subsingleton.elim _ _
      μᵣ_naturality_right := fun _ _ _ _ => Subsingleton.elim _ _
      μᵣ_associativity := fun _ _ _ => Subsingleton.elim _ _
      μᵣ_unitality := fun _ => Subsingleton.elim _ _
      δᵣ := fun _ _ => PUnit.unit
      δᵣ_naturality_left := fun _ _ => Subsingleton.elim _ _
      δᵣ_naturality_right := fun _ _ _ _ => Subsingleton.elim _ _
      δᵣ_associativity := fun _ _ _ => Subsingleton.elim _ _
      δᵣ_unitality_inv := fun _ => Subsingleton.elim _ _
      μᵣ_comp_δᵣ := fun _ _ => Subsingleton.elim _ _
      δᵣ_comp_μᵣ := fun _ _ => Subsingleton.elim _ _ }
  isRightExactLinear := isRightExactLinear_toZeroCat _
  middle _ _ _ := Subsingleton.elim _ _

/-- A finite bimodule category has a zero object. -/
theorem exists_isZero (M : FinBimodCat k A B) : ∃ z : M.carrier, IsZero z := by
  obtain ⟨a, -⟩ := M.isFiniteAbelian.abelian
  exact ⟨_, Limits.isZero_zero M.carrier⟩

/-- A zero object of a finite bimodule category, chosen once and for all. -/
noncomputable def zeroObject (M : FinBimodCat k A B) : M.carrier :=
  (exists_isZero M).choose

theorem isZero_zeroObject (M : FinBimodCat k A B) : IsZero (zeroObject M) :=
  (exists_isZero M).choose_spec

/-- The left action of an object on a zero object is a zero object. -/
theorem isZero_leftAction (M : FinBimodCat k A B) (a : A.carrier) {m : M.carrier}
    (hm : IsZero m) : IsZero (a ⊙ₗ m) := by
  have := (M.leftAction_bilinear.1 a).1
  exact ((MonoidalLeftAction.curriedAction A.carrier M.carrier).obj a).map_isZero hm

/-- The right action of an object on a zero object is a zero object. -/
theorem isZero_rightAction (M : FinBimodCat k A B) {m : M.carrier} (hm : IsZero m)
    (b : B.carrier) : IsZero (m ⊙ᵣ b) := by
  have := (M.rightAction_bilinear.1 b).1
  exact ((MonoidalRightAction.curriedAction B.carrier M.carrier).obj b).map_isZero hm

/-- The zero functor from the zero bimodule category to a finite bimodule category, a right
exact bimodule functor: it takes the only object to a zero object. -/
noncomputable def ofZero (M : FinBimodCat k A B) : zero A B ⟶ M where
  toFunctor := (Functor.const _).obj (zeroObject M)
  leftLinear :=
    { μₗ := fun _ _ => (isZero_zeroObject M).from_ _
      μₗ_naturality_left := fun _ _ => (isZero_zeroObject M).eq_of_tgt _ _
      μₗ_naturality_right := fun _ _ _ _ => (isZero_zeroObject M).eq_of_tgt _ _
      μₗ_associativity := fun _ _ _ => (isZero_zeroObject M).eq_of_tgt _ _
      μₗ_unitality := fun _ => (isZero_zeroObject M).eq_of_tgt _ _
      δₗ := fun _ _ => (isZero_zeroObject M).to_ _
      δₗ_naturality_left := fun _ _ => (isZero_zeroObject M).eq_of_src _ _
      δₗ_naturality_right := fun _ _ _ _ => (isZero_zeroObject M).eq_of_src _ _
      δₗ_associativity := fun _ _ _ => (isZero_zeroObject M).eq_of_src _ _
      δₗ_unitality_inv := fun _ => (isZero_zeroObject M).eq_of_src _ _
      μₗ_comp_δₗ := fun a _ => (isZero_leftAction M a (isZero_zeroObject M)).eq_of_src _ _
      δₗ_comp_μₗ := fun _ _ => (isZero_zeroObject M).eq_of_src _ _ }
  rightLinear :=
    { μᵣ := fun _ _ => (isZero_zeroObject M).from_ _
      μᵣ_naturality_left := fun _ _ => (isZero_zeroObject M).eq_of_tgt _ _
      μᵣ_naturality_right := fun _ _ _ _ => (isZero_zeroObject M).eq_of_tgt _ _
      μᵣ_associativity := fun _ _ _ => (isZero_zeroObject M).eq_of_tgt _ _
      μᵣ_unitality := fun _ => (isZero_zeroObject M).eq_of_tgt _ _
      δᵣ := fun _ _ => (isZero_zeroObject M).to_ _
      δᵣ_naturality_left := fun _ _ => (isZero_zeroObject M).eq_of_src _ _
      δᵣ_naturality_right := fun _ _ _ _ => (isZero_zeroObject M).eq_of_src _ _
      δᵣ_associativity := fun _ _ _ => (isZero_zeroObject M).eq_of_src _ _
      δᵣ_unitality_inv := fun _ => (isZero_zeroObject M).eq_of_src _ _
      μᵣ_comp_δᵣ := fun _ b => (isZero_rightAction M (isZero_zeroObject M) b).eq_of_src _ _
      δᵣ_comp_μᵣ := fun _ _ => (isZero_zeroObject M).eq_of_src _ _ }
  isRightExactLinear := isRightExactLinear_const_of_isZero (isZero_zeroObject M)
  middle _ _ _ := (isZero_zeroObject M).eq_of_src _ _

/-- The balanced functor from the product of two finite bimodule categories to the zero
bimodule category. -/
def zeroBalanced (M : FinBimodCat k A B) (N : FinBimodCat k B C) :
    BalancedFunctor k B.carrier M.carrier N.carrier (zero A C).carrier where
  functor := (Functor.const _).obj ((Functor.const _).obj (default : ZeroCat.{v, u}))
  isRightExactBilinear :=
    ⟨fun _ => isRightExactLinear_toZeroCat _, fun _ => isRightExactLinear_toZeroCat _⟩
  balancing _ _ _ := Iso.refl _
  balancing_naturality _ _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- The lineators of the balanced functor to the zero bimodule category. -/
def zeroLineators (M : FinBimodCat k A B) (N : FinBimodCat k B C) :
    (zeroBalanced M N).Lineators A.carrier C.carrier where
  leftLineator _ _ _ := Iso.refl _
  leftLineator_naturality _ _ _ := Subsingleton.elim _ _
  leftLineator_assoc _ _ _ _ := Subsingleton.elim _ _
  leftLineator_unit _ _ := Subsingleton.elim _ _
  rightLineator _ _ _ := Iso.refl _
  rightLineator_naturality _ _ _ := Subsingleton.elim _ _
  rightLineator_assoc _ _ _ _ := Subsingleton.elim _ _
  rightLineator_unit _ _ := Subsingleton.elim _ _
  middle _ _ _ _ := Subsingleton.elim _ _
  leftLineator_balancing _ _ _ _ := Subsingleton.elim _ _
  rightLineator_balancing _ _ _ _ := Subsingleton.elim _ _

/-- The balanced functor to the zero bimodule category is a relative Deligne tensor product
as soon as every object of one of the two factors is a zero object: the composite of a zero
1-morphism with any 1-morphism is zero. -/
theorem isRelativeDeligneProduct_zeroBalanced (M : FinBimodCat k A B) (N : FinBimodCat k B C)
    (h : (∀ m : M.carrier, IsZero m) ∨ ∀ n : N.carrier, IsZero n) :
    IsRelativeDeligneProduct k (zeroBalanced M N) :=
  isRelativeDeligneProduct_zeroCat _ h

end FinBimodCat

end TensorCat
