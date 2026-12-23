/-
Families of objects that are zero in a given degree.
-/
import Canon.Lemmas.Published5.FamilyFinite
import Canon.Lemmas.Published5.FamilyUnit

/-!
# Families that are zero in a degree

* `Published5.isZero_of_mono`, `Published5.isZero_of_jointly_epi`: subobjects and quotients of
  families that are zero in a degree are zero there.
* `Published5.FamilyTensor.isZero_tensorObj`: the tensor product of two families is zero in degree
  `m` when the products `X g ⊗ Y h` with `g h = m` are.
* `Published5.familyBicone`: a family is the direct sum of its parts.
-/

noncomputable section

namespace Published5

open CategoryTheory CategoryTheory.Limits

universe t v u

section Zero

variable {G : Type t} {M : G → Type u} [∀ g, Category.{v} (M g)] [∀ g, HasZeroMorphisms (M g)]

open Classical in
/-- The endomorphism of a family that is zero in degree `h` and the identity in the others. -/
def eraseDegree (X : ∀ g, M g) (h : G) : X ⟶ X := fun g => if g = h then 0 else 𝟙 _

theorem eraseDegree_apply_self (X : ∀ g, M g) (h : G) : eraseDegree X h h = 0 :=
  if_pos rfl

theorem eraseDegree_apply_ne (X : ∀ g, M g) {g h : G} (p : g ≠ h) : eraseDegree X h g = 𝟙 _ :=
  if_neg p

/-- A family is zero in degree `h` when erasing this degree is the identity. -/
theorem isZero_of_eraseDegree {X : ∀ g, M g} {h : G} (e : 𝟙 X = eraseDegree X h) : IsZero (X h) :=
  (IsZero.iff_id_eq_zero _).2 ((congrFun e h).trans (eraseDegree_apply_self X h))

/-- A subobject of a family that is zero in degree `h` is zero in degree `h`. -/
theorem isZero_of_mono {X Y : ∀ g, M g} (i : X ⟶ Y) [Mono i] {h : G} (hY : IsZero (Y h)) :
    IsZero (X h) :=
  isZero_of_eraseDegree ((cancel_mono i).1 (funext fun g => by
    by_cases p : g = h
    · subst p
      exact hY.eq_of_tgt _ _
    · rw [Pi.comp_apply, Pi.comp_apply, eraseDegree_apply_ne X p, Pi.id_apply]))

/-- A family is zero in degree `h` when families that are zero there map to it by morphisms that are
jointly epimorphic. -/
theorem isZero_of_jointly_epi {J : Type*} {X : J → ∀ g, M g} {Y : ∀ g, M g} (f : ∀ j, X j ⟶ Y)
    (hf : ∀ a b : Y ⟶ Y, (∀ j, f j ≫ a = f j ≫ b) → a = b) {h : G} (hX : ∀ j, IsZero (X j h)) :
    IsZero (Y h) :=
  isZero_of_eraseDegree (hf _ _ fun j => funext fun g => by
    by_cases p : g = h
    · subst p
      exact (hX j).eq_of_src _ _
    · rw [Pi.comp_apply, Pi.comp_apply, eraseDegree_apply_ne Y p, Pi.id_apply])

end Zero

/-- The tensor product of two families is zero in degree `m` when one of `X g` and `Y h` is zero for
all `g` and `h` with `g h = m`. -/
theorem FamilyTensor.isZero_tensorObj {G : Type t} [Monoid G] [Finite G] {M : G → Type u}
    [∀ g, Category.{v} (M g)] [∀ g, Preadditive (M g)] [∀ g, HasFiniteBiproducts (M g)]
    {T : FamilyTensor M} {X Y : ∀ g, M g} {m : G}
    (h : ∀ g h, g * h = m → IsZero (X g) ∨ IsZero (Y h)) : IsZero (T.tensorObj X Y m) :=
  (IsZero.iff_id_eq_zero _).2 (hom_ext fun g h' p => ((h g h' p).elim
    (fun hX => isZero_mul_left p hX _) fun hY => isZero_mul_right p _ hY).eq_of_src _ _)

section Sum

variable {G : Type t} {M : G → Type u} [∀ g, Category.{v} (M g)] [∀ g, Preadditive (M g)]
  [∀ g, HasZeroObject (M g)]

attribute [local instance] PiAbelian.preadditive

open Classical in
/-- The projection of a family to its part of degree `g`. -/
def toSingle (X : ∀ g, M g) (g : G) : X ⟶ (single M g).obj (X g) := fun h =>
  if p : g = h then by subst p; exact (singleSelf _).inv else 0

open Classical in
/-- The inclusion in a family of its part of degree `g`. -/
def ofSingle (X : ∀ g, M g) (g : G) : (single M g).obj (X g) ⟶ X := fun h =>
  if p : g = h then by subst p; exact (singleSelf _).hom else 0

theorem toSingle_apply_self (X : ∀ g, M g) (g : G) : toSingle X g g = (singleSelf _).inv :=
  dif_pos rfl

theorem ofSingle_apply_self (X : ∀ g, M g) (g : G) : ofSingle X g g = (singleSelf _).hom :=
  dif_pos rfl

/-- In its own degree, the inclusion of a part is inverse to the projection. -/
theorem toSingle_comp_ofSingle (X : ∀ g, M g) {g h : G} (p : g = h) :
    toSingle X g h ≫ ofSingle X g h = 𝟙 (X h) := by
  subst p
  rw [toSingle_apply_self, ofSingle_apply_self, Iso.inv_hom_id]

/-- In another degree, the projection and the inclusion of a part compose to zero. -/
theorem toSingle_comp_ofSingle_ne (X : ∀ g, M g) {g h : G} (p : g ≠ h) :
    toSingle X g h ≫ ofSingle X g h = 0 := by
  rw [(isZero_single p (X g)).eq_of_src (ofSingle X g h) 0, comp_zero]

/-- A family of objects indexed by a finite set is the direct sum of its parts. -/
def familyBicone {J : Type*} (e : J ≃ G) (X : ∀ g, M g) :
    Bicone fun j => (single M (e j)).obj (X (e j)) where
  pt := X
  π j := toSingle X (e j)
  ι j := ofSingle X (e j)
  ι_π j j' := by
    split_ifs with p
    · subst p
      refine single_hom_ext ?_
      rw [Pi.comp_apply, toSingle_apply_self, ofSingle_apply_self, Iso.hom_inv_id]
      rfl
    · refine single_hom_ext ((isZero_single (fun h => p (e.injective h)) _).eq_of_src _ _)

/-- This direct sum is one of families. -/
def isBilimitFamilyBicone {J : Type*} [Fintype J] (e : J ≃ G) (X : ∀ g, M g) :
    (familyBicone e X).IsBilimit :=
  isBilimitOfTotal _ (funext fun h => by
    refine (Finset.sum_apply h _ _).trans ((Finset.sum_eq_single (e.symm h) ?_ ?_).trans ?_)
    · exact fun j _ hj => toSingle_comp_ofSingle_ne X fun p => hj (e.symm_apply_eq.2 p.symm).symm
    · exact fun hj => absurd (Finset.mem_univ _) hj
    · exact toSingle_comp_ofSingle X (e.apply_symm_apply h))

end Sum

end Published5

end
