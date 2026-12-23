/-
The unit of the tensor product of families.
-/
import Canon.Lemmas.Published5.FamilyTensor
import Canon.Lemmas.Published5.Single

/-!
# The unit of the tensor product of families

* `Published5.FamilyTensor.Unit T`: an object `e` of degree one with `e ⊗ e ≅ e`, with which one can
  tensor fully faithfully in every degree.
* `Published5.FamilyTensor.Unit.total`: it makes families a monoidal category.
-/

noncomputable section

namespace Published5

open CategoryTheory CategoryTheory.Limits

universe t v u

namespace FamilyTensor

variable {G : Type t} [Monoid G] [Finite G] {M : G → Type u} [∀ g, Category.{v} (M g)]
  [∀ g, Preadditive (M g)] [∀ g, HasFiniteBiproducts (M g)] {T : FamilyTensor M}

/-- A summand of the tensor product is all of it when the other summands are zero. -/
theorem isIso_inj {X Y : ∀ g, M g} {g h m : G} (p : g * h = m)
    (H : ∀ {g' h' : G} (p' : g' * h' = m), (g', h') ≠ (g, h) →
      IsZero (((T.mul p').obj (X g')).obj (Y h'))) : IsIso (T.inj X Y p) := by
  refine ⟨biproduct.π (fun p : { p : G × G // p.1 * p.2 = m } =>
    ((T.mul p.2).obj (X p.1.1)).obj (Y p.1.2)) ⟨(g, h), p⟩, biproduct.ι_π_self _ _,
    hom_ext fun g' h' p' => ?_⟩
  by_cases e : (g', h') = (g, h)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact (biproduct.ι_π_self_assoc _ _ _).trans (Category.comp_id _).symm
  · exact (H p' e).eq_of_src _ _

omit [Finite G] [∀ g, HasFiniteBiproducts (M g)] in
theorem isZero_mul_left {g h m : G} (p : g * h = m) {x : M g} (hx : IsZero x) (y : M h) :
    IsZero (((T.mul p).obj x).obj y) :=
  Functor.map_isZero ((T.mul p).flip.obj y) hx

omit [Finite G] [∀ g, HasFiniteBiproducts (M g)] in
theorem isZero_mul_right {g h m : G} (p : g * h = m) (x : M g) {y : M h} (hy : IsZero y) :
    IsZero (((T.mul p).obj x).obj y) :=
  Functor.map_isZero ((T.mul p).obj x) hy

theorem isIso_inj_single_left (x : M 1) (Y : ∀ g, M g) (m : G) :
    IsIso (T.inj ((single M 1).obj x) Y (one_mul m)) :=
  isIso_inj _ fun {g h} p e => isZero_mul_left p (isZero_single (fun q => e (by
    subst q
    rw [one_mul] at p
    rw [p])) x) _

theorem isIso_inj_single_right (X : ∀ g, M g) (y : M 1) (m : G) :
    IsIso (T.inj X ((single M 1).obj y) (mul_one m)) :=
  isIso_inj _ fun {g h} p e => isZero_mul_right p _ (isZero_single (fun q => e (by
    subst q
    rw [mul_one] at p
    rw [p])) y)

attribute [local instance] isIso_inj_single_left isIso_inj_single_right

variable (T) in
/-- Tensoring on the left with an object of degree one acts in each degree. -/
def tensorSingleLeft (x : M 1) :
    T.tensor.obj ((single M 1).obj x) ≅ Functor.pi fun g => (T.mul (one_mul g)).obj x :=
  NatIso.ofComponents (fun Y => Pi.isoMk fun m =>
    (asIso (T.inj ((single M 1).obj x) Y (one_mul m))).symm ≪≫
      ((T.mul (one_mul m)).mapIso (singleSelf x)).app (Y m)) fun {Y Y'} φ =>
    funext fun m => (cancel_epi (T.inj ((single M 1).obj x) Y (one_mul m))).1 <| by
      change T.inj _ Y _ ≫ T.whiskerLeft _ φ m ≫ inv (T.inj _ Y' _) ≫ _ =
        T.inj _ Y _ ≫ (inv (T.inj _ Y _) ≫ _) ≫ _
      rw [inj_whiskerLeft_assoc, IsIso.hom_inv_id_assoc, Category.assoc, IsIso.hom_inv_id_assoc]
      exact NatTrans.naturality _ _

variable (T) in
/-- Tensoring on the right with an object of degree one acts in each degree. -/
def tensorSingleRight (y : M 1) :
    T.tensor.flip.obj ((single M 1).obj y) ≅ Functor.pi fun g => (T.mul (mul_one g)).flip.obj y :=
  NatIso.ofComponents (fun X => Pi.isoMk fun m =>
    (asIso (T.inj X ((single M 1).obj y) (mul_one m))).symm ≪≫
      ((T.mul (mul_one m)).obj (X m)).mapIso (singleSelf y)) fun {X X'} φ =>
    funext fun m => (cancel_epi (T.inj X ((single M 1).obj y) (mul_one m))).1 <| by
      change T.inj X _ _ ≫ T.whiskerRight φ _ m ≫ inv (T.inj X' _ _) ≫ _ =
        T.inj X _ _ ≫ (inv (T.inj X _ _) ≫ _) ≫ _
      rw [inj_whiskerRight_assoc, IsIso.hom_inv_id_assoc, Category.assoc, IsIso.hom_inv_id_assoc]
      exact (NatTrans.naturality _ _).symm

variable (T) in
/-- The tensor product of two objects of degree one is their product, placed in degree one. -/
def singleMul (x y : M 1) :
    T.tensorObj ((single M 1).obj x) ((single M 1).obj y) ≅
      (single M 1).obj (((T.mul (one_mul 1)).obj x).obj y) :=
  isoSingle
    ((asIso (T.inj ((single M 1).obj x) ((single M 1).obj y) (one_mul 1))).symm ≪≫
      ((T.mul (one_mul 1)).mapIso (singleSelf x)).app _ ≪≫
        ((T.mul (one_mul 1)).obj x).mapIso (singleSelf y)) fun g hg =>
    (isZero_mul_right (one_mul g) _ (isZero_single hg y)).of_iso
      (asIso (T.inj ((single M 1).obj x) ((single M 1).obj y) (one_mul g))).symm

@[reassoc]
theorem inj_singleMul (x y : M 1) :
    T.inj ((single M 1).obj x) ((single M 1).obj y) (one_mul 1) ≫ (T.singleMul x y).hom 1 =
      ((T.mul (one_mul 1)).map (singleSelf x).hom).app ((single M 1).obj y 1) ≫
        ((T.mul (one_mul 1)).obj x).map (singleSelf y).hom ≫
          (singleSelf (((T.mul (one_mul 1)).obj x).obj y)).inv := by
  rw [singleMul, isoSingle_hom_apply]
  simp

/-- The tensor product of objects of degrees `g` and `h` is their product, in degree `g h`. -/
theorem nonempty_single_tensor {g h m : G} (p : g * h = m) (x : M g) (y : M h) :
    Nonempty (T.tensorObj ((single M g).obj x) ((single M h).obj y) ≅
      (single M m).obj (((T.mul p).obj x).obj y)) := by
  have hz {g' h' n : G} (q : g' * h' = n) (e : (g', h') ≠ (g, h)) :
      IsZero (((T.mul q).obj ((single M g).obj x g')).obj ((single M h).obj y h')) := by
    by_cases r : g = g'
    · exact isZero_mul_right q _ (isZero_single (fun r' => e (Prod.ext r.symm r'.symm)) y)
    · exact isZero_mul_left q (isZero_single r x) _
  have : IsIso (T.inj ((single M g).obj x) ((single M h).obj y) p) := isIso_inj p fun q => hz q
  refine ⟨isoSingle ((asIso (T.inj _ _ p)).symm ≪≫ ((T.mul p).mapIso (singleSelf x)).app _ ≪≫
    ((T.mul p).obj x).mapIso (singleSelf y)) fun n hn => ?_⟩
  refine (IsZero.iff_id_eq_zero _).2 (hom_ext fun g' h' q => (hz q ?_).eq_of_src _ _)
  rintro ⟨⟩
  exact hn (p.symm.trans q)

variable (T) in
/-- A unit of the product: an object `e` of degree one with `e ⊗ e ≅ e`, with which one can tensor
fully faithfully in every degree. -/
structure Unit where
  /-- The object. -/
  obj : M 1
  /-- It is isomorphic to its square. -/
  iso : ((T.mul (one_mul 1)).obj obj).obj obj ≅ obj
  /-- Tensoring with it on the left is fully faithful. -/
  left (g : G) : ((T.mul (one_mul g)).obj obj).FullyFaithful
  /-- Tensoring with it on the right is fully faithful. -/
  right (g : G) : ((T.mul (mul_one g)).flip.obj obj).FullyFaithful

/-- The tensor product on the objects of degree one. -/
def Unit.one (u : T.Unit) : IdempotentUnit (M 1) where
  tensor := T.mul (one_mul 1)
  assoc := T.assoc (one_mul 1) (one_mul 1) (one_mul 1) (one_mul 1)
  assoc_left := T.assoc_left _ _ _ _
  assoc_middle X _ _ f Z := T.assoc_middle _ _ _ _ X f Z
  assoc_right X Y _ _ f := T.assoc_right _ _ _ _ X Y f
  pentagon := T.pentagon _ _ _ _ _ _ _ _ _ _
  unit := u.obj
  unitIso := u.iso
  fullyFaithfulLeft := u.left 1
  fullyFaithfulRight := u.right 1

/-- Tensoring families on the left with the unit, placed in degree one, is fully faithful. -/
def Unit.fullyFaithfulLeft (u : T.Unit) : (T.tensor.obj ((single M 1).obj u.obj)).FullyFaithful :=
  (piFullyFaithful u.left).ofIso (T.tensorSingleLeft u.obj).symm

/-- Tensoring families on the right with the unit, placed in degree one, is fully faithful. -/
def Unit.fullyFaithfulRight (u : T.Unit) :
    (T.tensor.flip.obj ((single M 1).obj u.obj)).FullyFaithful :=
  (piFullyFaithful u.right).ofIso (T.tensorSingleRight u.obj).symm

/-- The tensor product of families, with the unit placed in degree one. -/
def Unit.total (u : T.Unit) : IdempotentUnit (∀ g, M g) where
  tensor := T.tensor
  assoc := T.assocIso
  assoc_left f Y Z := assocHom_left f Y Z
  assoc_middle X _ _ f Z := assocHom_middle X f Z
  assoc_right X Y _ _ f := assocHom_right X Y f
  pentagon := assocHom_pentagon
  unit := (single M 1).obj u.obj
  unitIso := T.singleMul u.obj u.obj ≪≫ (single M 1).mapIso u.iso
  fullyFaithfulLeft :=
    have := u.fullyFaithfulLeft.full
    have := u.fullyFaithfulLeft.faithful
    .ofFullyFaithful _
  fullyFaithfulRight :=
    have := u.fullyFaithfulRight.full
    have := u.fullyFaithfulRight.faithful
    .ofFullyFaithful _

end FamilyTensor

end Published5

end
