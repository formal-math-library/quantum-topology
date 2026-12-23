import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Module categories supported on a set of weights

For a commutative ring `k` and a set `S` of weights, `WeightSupport.ModB k S` is the 2-category
with one object for every weight `l`: the category of all `k`-modules when `l ∈ S`, and the
category of zero `k`-modules otherwise. Its 1-arrows are functors and its 2-arrows are natural
transformations, so the categories of 1-arrows are `k`-linear. It is the home of the
representations of a 2-Kac-Moody algebra on which every `E_s` and `F_s` acts by zero.
-/

namespace TwoKacMoody.WeightSupport

open CategoryTheory Bicategory Limits

variable (k : Type) [CommRing k] {X : Type} (S : Set X)

/-- The `k`-modules allowed in weight `l`: all of them when `l ∈ S`, only the zero modules
otherwise. -/
def allowed (l : X) : ObjectProperty (ModuleCat.{0} k) := fun M => Subsingleton M ∨ l ∈ S

/-- The 2-category of the categories of allowed modules, one for every weight, with functors as
1-arrows and natural transformations as 2-arrows. -/
abbrev ModB : Type :=
  InducedBicategory Cat.{0, 1} fun l : X => Cat.of (allowed k S l).FullSubcategory

variable {k S}

/-- The functor underlying a 1-arrow of `ModB k S`. -/
abbrev functor {a b : ModB k S} (f : a ⟶ b) :
    (allowed k S a).FullSubcategory ⥤ (allowed k S b).FullSubcategory :=
  f.hom.toFunctor

/-- A 2-arrow of `ModB k S` is a natural transformation. -/
def homEquiv {a b : ModB k S} (f g : a ⟶ b) : (f ⟶ g) ≃ (functor f ⟶ functor g) where
  toFun η := η.hom.toNatTrans
  invFun η := ⟨⟨η⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The category of the 1-arrows between two objects of `ModB k S` is preadditive: natural
transformations are added pointwise. -/
instance (a b : ModB k S) : Preadditive (a ⟶ b) where
  homGroup f g := (homEquiv f g).addCommGroup
  add_comp f g h η θ ζ := InducedBicategory.hom₂_ext (Cat.Hom₂.ext
    (Preadditive.add_comp (functor f) (functor g) (functor h) (homEquiv f g η) (homEquiv f g θ)
      (homEquiv g h ζ)))
  comp_add f g h η θ ζ := InducedBicategory.hom₂_ext (Cat.Hom₂.ext
    (Preadditive.comp_add (functor f) (functor g) (functor h) (homEquiv f g η) (homEquiv g h θ)
      (homEquiv g h ζ)))

/-- The category of the 1-arrows between two objects of `ModB k S` is `k`-linear: natural
transformations are multiplied by scalars pointwise. -/
instance (a b : ModB k S) : Linear k (a ⟶ b) where
  homModule f g := (homEquiv f g).module k
  smul_comp f g h r η θ := InducedBicategory.hom₂_ext (Cat.Hom₂.ext
    (Linear.smul_comp (functor f) (functor g) (functor h) r (homEquiv f g η) (homEquiv g h θ)))
  comp_smul f g h η r θ := InducedBicategory.hom₂_ext (Cat.Hom₂.ext
    (Linear.comp_smul (functor f) (functor g) (functor h) (homEquiv f g η) r (homEquiv g h θ)))

/-- A 1-arrow all of whose values are zero objects is a zero object of its category of
1-arrows. -/
theorem isZero_of_forall {a b : ModB k S} (f : a ⟶ b)
    (h : ∀ M, IsZero (f.hom.toFunctor.obj M)) : IsZero f :=
  (IsZero.iff_id_eq_zero f).mpr <| InducedBicategory.hom₂_ext <| Cat.Hom₂.ext <|
    NatTrans.ext <| funext fun M => (h M).eq_of_src _ _

/-- The zero module, allowed in every weight. -/
def pt (l : X) : (allowed k S l).FullSubcategory := ⟨ModuleCat.of k PUnit, Or.inl inferInstance⟩

/-- An allowed module whose underlying type has at most one element is a zero object. -/
theorem isZero_of_subsingleton {l : X} (M : (allowed k S l).FullSubcategory)
    [Subsingleton M.obj] : IsZero M :=
  IsZero.of_full_of_faithful_of_isZero (allowed k S l).ι M (ModuleCat.isZero_of_subsingleton M.obj)

/-- The module `pt l` is a zero object of the category of the allowed modules of weight `l`. -/
theorem isZero_pt (l : X) : IsZero (pt (k := k) (S := S) l) :=
  haveI : Subsingleton (pt (k := k) (S := S) l).obj := inferInstanceAs (Subsingleton PUnit)
  isZero_of_subsingleton _

/-- The 1-arrow `a → b` that sends every module to zero. -/
def zeroHom (a b : ModB k S) : a ⟶ b :=
  InducedBicategory.mkHom ((Functor.const _).obj (pt b)).toCatHom

/-- The composite of a 1-arrow `f : a ⟶ b` with `zeroHom b c` is a zero object of `a ⟶ c`. -/
theorem isZero_comp_zeroHom {a b c : ModB k S} (f : a ⟶ b) : IsZero (f ≫ zeroHom b c) :=
  isZero_of_forall _ fun _ => isZero_pt c

/-- The 1-arrow `zeroHom a b` is a zero object of the category of the 1-arrows from `a` to `b`. -/
theorem isZero_zeroHom (a b : ModB k S) : IsZero (zeroHom a b) :=
  isZero_of_forall _ fun _ => isZero_pt b

/-- Off the support the identity 1-arrow is a zero object. -/
theorem isZero_id_of_notMem {l : ModB k S} (hl : l ∉ S) : IsZero (𝟙 l) :=
  isZero_of_forall _ fun M =>
    haveI : Subsingleton M.obj := M.property.resolve_right hl
    isZero_of_subsingleton M

/-- On the support the identity 1-arrow is not a zero object, when `k` is not the zero ring. -/
theorem not_isZero_id_of_mem [Nontrivial k] {l : ModB k S} (hl : l ∈ S) : ¬ IsZero (𝟙 l) := by
  intro h
  have h0 := (IsZero.iff_id_eq_zero _).mp h
  have h1 := congrArg (fun η => (η.hom.toNatTrans.app ⟨ModuleCat.of k k, Or.inr hl⟩).hom.hom
    (1 : k)) h0
  exact one_ne_zero (α := k) h1

/-- A formal direct sum of zero objects is a zero object. -/
theorem isZero_mat {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] (M : Mat_ 𝒞)
    (h : ∀ i, IsZero (M.X i)) : IsZero M :=
  (IsZero.iff_id_eq_zero M).mpr <| Mat_.hom_ext _ _ fun i _ => (h i).eq_of_src _ _

/-- Every arrow between zero objects is an isomorphism. -/
theorem isIso_of_isZero {𝒞 : Type*} [Category 𝒞] [HasZeroMorphisms 𝒞] {M N : 𝒞} (f : M ⟶ N)
    (hM : IsZero M) (hN : IsZero N) : IsIso f :=
  ⟨0, hM.eq_of_src _ _, hN.eq_of_src _ _⟩

/-- If a formal direct sum is isomorphic to one whose summands are all zero, its own summands
are zero. -/
theorem isZero_of_isIso_mat {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] {M N : Mat_ 𝒞} (f : M ⟶ N)
    [IsIso f] (hN : ∀ j, IsZero (N.X j)) (i : M.ι) : IsZero (M.X i) := by
  rw [IsZero.iff_id_eq_zero, ← Mat_.id_apply_self M i, ← IsIso.hom_inv_id f, Mat_.comp_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [(hN j).eq_of_tgt (f i j) 0, zero_comp]

end TwoKacMoody.WeightSupport
