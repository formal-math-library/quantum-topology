/-
Zero objects among finite tensor categories and finite bimodule categories: products with a
zero factor are zero, and the modules over the zero ring form a finite tensor category.
-/
import Canon.Lemmas.TensorCat.DegenerateMonoidal
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.RelativeDeligne
import Canon.TensorCat.TC.Product
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Zero finite tensor categories and zero bimodule categories

A linear category all of whose objects are zero objects is a degenerate finite tensor
category, or bimodule category. This file records how the universal properties of the
Deligne tensor product and of the relative Deligne tensor product behave in this case.

* `TensorCat.IsDeligneTensorProduct.isZero_of_isZero_obj`,
  `TensorCat.IsRelativeDeligneProduct.isZero_of_isZero_obj`: a (relative) Deligne tensor
  product whose universal functor takes only zero values has only zero objects.
* `TensorCat.isDeligneTensorProduct_of_isZero`: conversely, any functor of two variables
  into a category with only zero objects is a Deligne tensor product when one of the two
  factors has only zero objects.
* `TensorCat.FinTensorCat.zero k`: the zero finite tensor category, the finitely generated
  modules over the zero ring; `TensorCat.FinTensorCat.Product.zeroLeft`,
  `TensorCat.FinTensorCat.Product.zeroRight`: the projections present it as a product with
  any finite tensor category.
* `TensorCat.FinBimodCat.ExternalProduct.ofIsZero`: a constant functor presents a bimodule
  category with only zero objects as an external product with a zero factor.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped ZeroObject

universe w v u

section General

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A Deligne tensor product whose universal functor takes only zero values has only zero
objects: the identity functor and the zero functor of the product have isomorphic
composites with the universal functor, hence are isomorphic. -/
theorem IsDeligneTensorProduct.isZero_of_isZero_obj {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T) (h : ∀ m n, IsZero ((T.obj m).obj n)) (p : P) :
    IsZero p := by
  obtain ⟨a, ha⟩ := hT.abelian
  subst ha
  have hE := hT.isEquivalence P
  let G₁ : (rightExactLinear k P P).FullSubcategory := ⟨𝟭 P, isRightExactLinear_id⟩
  let G₂ : (rightExactLinear k P P).FullSubcategory :=
    ⟨(Functor.const P).obj 0, isRightExactLinear_const_of_isZero (isZero_zero P)⟩
  let Φ := postcompBilinear k P T hT.isRightExactBilinear
  let e : (Φ.obj G₁).obj ≅ (Φ.obj G₂).obj :=
    NatIso.ofComponents
      (fun m => NatIso.ofComponents (fun n => (h m n).iso (isZero_zero P))
        (fun _ => (h _ _).eq_of_src _ _))
      (fun _ => by
        ext n
        exact (h _ _).eq_of_src _ _)
  let i : G₁ ≅ G₂ := Φ.preimageIso ((ObjectProperty.ι _).preimageIso e)
  exact (isZero_zero P).of_iso (((ObjectProperty.ι _).mapIso i).app p)

/-- A functor of two variables into a category with only zero objects is a Deligne tensor
product as soon as one of the two factors has only zero objects: the categories of right
exact linear functors out of the target and of right exact bilinear functors out of the
two factors then have a unique morphism between any two objects. -/
theorem isDeligneTensorProduct_of_isZero (T : M ⥤ N ⥤ P)
    (hab : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›) (hP : ∀ p : P, IsZero p)
    (hMN : (∀ m : M, IsZero m) ∨ ∀ n : N, IsZero n) : IsDeligneTensorProduct k T := by
  have hT : IsRightExactBilinear k T := isRightExactBilinear_of_forall_isZero T fun _ _ => hP _
  refine ⟨hT, hab, fun L _ _ _ => ?_⟩
  have hG : ∀ (G : (rightExactLinear k P L).FullSubcategory) (q : P),
      IsZero (G.obj.obj q) := fun G q => by
    obtain ⟨h₁, -, -⟩ := G.property
    exact G.obj.map_isZero (hP q)
  have hF : ∀ (F : (rightExactBilinear k M N L).FullSubcategory) (m : M) (n : N),
      IsZero ((F.obj.obj m).obj n) := fun F m n => by
    rcases hMN with hM | hN
    · obtain ⟨h₁, -, -⟩ := F.property.2 n
      exact (F.obj.flip.obj n).map_isZero (hM m)
    · obtain ⟨h₁, -, -⟩ := F.property.1 m
      exact (F.obj.obj m).map_isZero (hN n)
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro G G' θ θ' _
    apply ObjectProperty.hom_ext
    ext q
    exact (hG G q).eq_of_src _ _
  · intro G G' η
    refine ⟨ObjectProperty.homMk
      { app := fun q => (hG G q).to_ _
        naturality := fun _ _ _ => (hG G _).eq_of_src _ _ }, ?_⟩
    apply ObjectProperty.hom_ext
    ext m n
    exact (hF _ m n).eq_of_src _ _
  · intro F
    let G : (rightExactLinear k P L).FullSubcategory :=
      ⟨(Functor.const P).obj 0, isRightExactLinear_const_of_isZero (isZero_zero L)⟩
    let e : ((postcompBilinear k L T hT).obj G).obj ≅ F.obj :=
      NatIso.ofComponents
        (fun m => NatIso.ofComponents (fun n => (isZero_zero L).iso (hF F m n))
          (fun _ => (isZero_zero L).eq_of_src _ _))
        (fun _ => by
          ext n
          exact (isZero_zero L).eq_of_src _ _)
    exact ⟨G, ⟨(ObjectProperty.ι _).preimageIso e⟩⟩

end General

section Relative

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A relative Deligne tensor product whose universal balanced functor takes only zero
values has only zero objects. -/
theorem IsRelativeDeligneProduct.isZero_of_isZero_obj {B : BalancedFunctor k C M N P}
    (hB : IsRelativeDeligneProduct k B) (h : ∀ m n, IsZero ((B.functor.obj m).obj n)) (p : P) :
    IsZero p := by
  obtain ⟨a, ha⟩ := hB.abelian
  subst ha
  have hE := hB.isEquivalence P
  let G₁ : (rightExactLinear k P P).FullSubcategory := ⟨𝟭 P, isRightExactLinear_id⟩
  let G₂ : (rightExactLinear k P P).FullSubcategory :=
    ⟨(Functor.const P).obj 0, isRightExactLinear_const_of_isZero (isZero_zero P)⟩
  let Ψ := B.postcompFunctor P
  let e : Ψ.obj G₁ ≅ Ψ.obj G₂ :=
    { hom :=
        { natTrans :=
            { app := fun m =>
                { app := fun n => (h m n).to_ _
                  naturality := fun _ _ _ => (h _ _).eq_of_src _ _ }
              naturality := fun _ _ _ => by
                ext n
                exact (h _ _).eq_of_src _ _ }
          comm := fun _ _ _ => (h _ _).eq_of_src _ _ }
      inv :=
        { natTrans :=
            { app := fun m =>
                { app := fun n => (isZero_zero P).to_ _
                  naturality := fun _ _ _ => (isZero_zero P).eq_of_src _ _ }
              naturality := fun _ _ _ => by
                ext n
                exact (isZero_zero P).eq_of_src _ _ }
          comm := fun _ _ _ => (isZero_zero P).eq_of_src _ _ }
      hom_inv_id := by
        apply BalancedFunctor.Hom.ext
        ext m n
        exact (h _ _).eq_of_src _ _
      inv_hom_id := by
        apply BalancedFunctor.Hom.ext
        ext m n
        exact (isZero_zero P).eq_of_src _ _ }
  let i : G₁ ≅ G₂ := Ψ.preimageIso e
  exact (isZero_zero P).of_iso (((ObjectProperty.ι _).mapIso i).app p)

end Relative

section Projections

universe v₁ v₂ u₁ u₂

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (D : Type u₂) [Category.{v₂} D]
  [MonoidalCategory D]

/-- The first projection of a product of monoidal categories is a monoidal functor, with
identity structure isomorphisms. -/
@[instance_reducible]
def monoidalFst : (CategoryTheory.Prod.fst C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

/-- The second projection of a product of monoidal categories is a monoidal functor, with
identity structure isomorphisms. -/
@[instance_reducible]
def monoidalSnd : (CategoryTheory.Prod.snd C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

end Projections

section Zero

variable (k : Type w) [Field k]

namespace FinTensorCat

/-- The zero finite tensor category: the finitely generated modules over the zero ring,
all of which are zero objects, with their tensor product. Its unit object is a zero
object. -/
noncomputable def zero : FinTensorCat.{w, w, w + 1} k where
  carrier := FGModuleCat.{w} PUnit.{w + 1}
  isFiniteAbelian := fgModuleCat_punit_isFiniteAbelian k
  tensor_bilinear := isRightExactBilinear_of_forall_isZero _ fun _ _ => isZero_fgModuleCat_punit _
  rigid := fgModuleCat_punit_nonempty_rigidCategory

/-- Every object of the zero finite tensor category is a zero object. -/
theorem isZero_zero (X : (zero k).carrier) : IsZero X :=
  isZero_fgModuleCat_punit X

namespace Product

/-- The first projection presents the zero finite tensor category as a product of itself
with any finite tensor category. -/
noncomputable def zeroLeft (C : FinTensorCat.{w, w, w + 1} k) : Product (zero k) C (zero k) where
  functor := CategoryTheory.Prod.fst _ _
  monoidal := monoidalFst _ _
  isDeligneTensorProduct :=
    isDeligneTensorProduct_of_isZero _ (zero k).isFiniteAbelian.abelian (isZero_zero k)
      (Or.inl (isZero_zero k))

/-- The second projection presents the zero finite tensor category as a product of any
finite tensor category with it. -/
noncomputable def zeroRight (C : FinTensorCat.{w, w, w + 1} k) : Product C (zero k) (zero k) where
  functor := CategoryTheory.Prod.snd _ _
  monoidal := monoidalSnd _ _
  isDeligneTensorProduct :=
    isDeligneTensorProduct_of_isZero _ (zero k).isFiniteAbelian.abelian (isZero_zero k)
      (Or.inr (isZero_zero k))

variable {k}

/-- Presentations of a finite tensor category with only zero objects as a triple product in
the two bracketings are identified by the associativity constraint. -/
theorem isAssociative_of_isZero {C₁ C₂ C₃ E₁₂ E₂₃ W : FinTensorCat.{w, w, w + 1} k}
    (T₁₂ : Product C₁ C₂ E₁₂) (T₂₃ : Product C₂ C₃ E₂₃) (T : Product C₁ E₂₃ W)
    (T' : Product E₁₂ C₃ W) (hW : ∀ x : W.carrier, IsZero x) :
    IsAssociative T₁₂ T₂₃ T T' :=
  ⟨fun _ _ _ => (hW _).iso (hW _), fun _ _ _ => (hW _).eq_of_src _ _,
    fun _ _ _ _ _ _ => (hW _).eq_of_src _ _, (hW _).eq_of_src _ _⟩

/-- A presentation of a finite tensor category with only zero objects as a product with
`Vect` on the right is a right unit presentation. -/
theorem isRightUnit_of_isZero {C : FinTensorCat.{w, w, w + 1} k}
    (T : Product C (FinTensorCat.vect k) C) (hC : ∀ x : C.carrier, IsZero x) : IsRightUnit T :=
  ⟨fun _ => (hC _).iso (hC _), fun _ => (hC _).eq_of_src _ _, fun _ _ => (hC _).eq_of_src _ _,
    (hC _).eq_of_src _ _⟩

/-- A presentation of a finite tensor category with only zero objects as a product with
`Vect` on the left is a left unit presentation. -/
theorem isLeftUnit_of_isZero {C : FinTensorCat.{w, w, w + 1} k}
    (T : Product (FinTensorCat.vect k) C C) (hC : ∀ x : C.carrier, IsZero x) : IsLeftUnit T :=
  ⟨fun _ => (hC _).iso (hC _), fun _ => (hC _).eq_of_src _ _, fun _ _ => (hC _).eq_of_src _ _,
    (hC _).eq_of_src _ _⟩

end Product

end FinTensorCat

namespace FinBimodCat

variable {k}

/-- A constant functor of two variables presents a bimodule category with only zero objects
as the product of two bimodule categories one of which has only zero objects: the
comparison isomorphisms are isomorphisms between zero objects. -/
noncomputable def ExternalProduct.ofIsZero {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k A₁ B₁) (N : FinBimodCat k A₂ B₂) (TA : FinTensorCat.Product A₁ A₂ A)
    (TB : FinTensorCat.Product B₁ B₂ B) (P : FinBimodCat k A B) (p : P.carrier)
    (hP : ∀ x : P.carrier, IsZero x)
    (hMN : (∀ m : M.carrier, IsZero m) ∨ ∀ n : N.carrier, IsZero n) :
    ExternalProduct M N TA TB P where
  functor := (Functor.const _).obj ((Functor.const _).obj p)
  isDeligneTensorProduct :=
    isDeligneTensorProduct_of_isZero _ P.isFiniteAbelian.abelian hP hMN
  leftIso _ _ _ _ := (hP _).iso (hP _)
  rightIso _ _ _ _ := (hP _).iso (hP _)
  leftIso_naturality _ _ _ _ := (hP _).eq_of_src _ _
  rightIso_naturality _ _ _ _ := (hP _).eq_of_src _ _
  leftIso_associativity _ _ _ _ _ _ := (hP _).eq_of_src _ _
  leftIso_unitality _ _ := (hP _).eq_of_src _ _
  rightIso_associativity _ _ _ _ _ _ := (hP _).eq_of_src _ _
  rightIso_unitality _ _ := (hP _).eq_of_src _ _
  middle _ _ _ _ _ _ := (hP _).eq_of_src _ _

end FinBimodCat

end Zero

end TensorCat
