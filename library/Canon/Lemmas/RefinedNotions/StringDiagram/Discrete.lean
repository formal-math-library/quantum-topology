import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict.StringDiagram
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Fintype.BigOperators

/-!
# Diagrams in a 2-category without 2-cells

Let `G` and `X` be commutative monoids. There is a strict 2-category whose objects are the elements
of `G`, whose 1-cells from an object to itself are the elements of `X`, and which has no other
1-cells, and no 2-cells but identities. The products of `G` and `X` make it an unbiased semistrict
symmetric monoidal 2-category in which every `β^σ` is trivial.

* `RefinedNotions.StringDiagram.Graded.nonempty_wire_iff`: two regions are joined by strings exactly if
  the products of their letters agree.
* `RefinedNotions.StringDiagram.Graded.nonempty_diagram_iff`: two rows of strings are joined by a
  diagram exactly if the products of their labels agree.
-/

universe w v u u' u''

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.StringDiagram

/-- The 2-category with the elements of `G` as objects, the elements of `X` as 1-cells from an
object to itself, and identity 2-cells only. -/
abbrev Graded (G : Type u') (X : Type u) [CommMonoid G] [CommMonoid X] : Type u' :=
  LocallyDiscrete (Discrete G × SingleObj X)

namespace Graded

variable {G : Type u'} {X : Type u} [CommMonoid G] [CommMonoid X]

/-- The element of `G` that is an object. -/
def deg (a : Graded G X) : G := a.as.1.as

/-- The object of an element of `G`. -/
def obj (g : G) : Graded G X := ⟨(⟨g⟩, SingleObj.star X)⟩

@[simp] theorem deg_obj (g : G) : deg (obj (X := X) g) = g := rfl

theorem obj_ext {a b : Graded G X} (h : deg a = deg b) : a = b :=
  LocallyDiscrete.ext (Prod.ext (Discrete.ext h) (Subsingleton.elim (α := Unit) _ _))

/-- The element of `X` that is a 1-cell. -/
def val {a b : Graded G X} (f : a ⟶ b) : X := f.as.2

theorem deg_eq {a b : Graded G X} (f : a ⟶ b) : deg a = deg b := Discrete.eq_of_hom f.as.1

/-- The 1-cell of an element of `X`. -/
def hom {a b : Graded G X} (h : deg a = deg b) (x : X) : a ⟶ b := ⟨(Discrete.eqToHom h, x)⟩

@[simp] theorem val_hom {a b : Graded G X} (h : deg a = deg b) (x : X) : val (hom h x) = x := rfl

@[simp] theorem val_id (a : Graded G X) : val (𝟙 a) = 1 := rfl

@[simp] theorem val_comp {a b c : Graded G X} (f : a ⟶ b) (g : b ⟶ c) :
    val (f ≫ g) = val f * val g := mul_comm (val g) (val f)

theorem hom_ext {a b : Graded G X} {f g : a ⟶ b} (h : val f = val g) : f = g :=
  Discrete.ext (Prod.ext (Subsingleton.elim _ _) h)

@[simp] theorem val_eqToHom {a b : Graded G X} (p : a = b) : val (eqToHom p) = 1 := by
  subst p; rfl

/-- The 2-isomorphism between 1-cells of equal value. -/
def iso {a b : Graded G X} {f g : a ⟶ b} (h : val f = val g) : f ≅ g := eqToIso (hom_ext h)

theorem val_eq {a b : Graded G X} {f g : a ⟶ b} (η : f ⟶ g) : val f = val g :=
  congrArg val (LocallyDiscrete.eq_of_hom η)

theorem eq₂ {a b : Graded G X} {f g : a ⟶ b} (η θ : f ⟶ g) : η = θ := Subsingleton.elim _ _

theorem exists_eqToIso {a b : Graded G X} {f g : a ⟶ b} (α : f ≅ g) : ∃ e, α = eqToIso e :=
  ⟨LocallyDiscrete.eq_of_hom α.hom, Iso.ext (eq₂ _ _)⟩

theorem exists_eqToHom₂ {a b : Graded G X} {f g : a ⟶ b} (η : f ⟶ g) : ∃ e, η = eqToHom e :=
  ⟨LocallyDiscrete.eq_of_hom η, eq₂ _ _⟩

section HEq

variable {a b c d : Graded G X} (hac : deg a = deg c)

include hac

theorem heq₁ {f : a ⟶ b} {g : c ⟶ d} (h : val f = val g) : HEq f g := by
  obtain rfl := obj_ext hac
  obtain rfl := obj_ext ((deg_eq f).symm.trans (deg_eq g))
  exact heq_of_eq (hom_ext h)

theorem val_of_heq {f : a ⟶ b} {g : c ⟶ d} (h : HEq f g) : val f = val g := by
  obtain rfl := obj_ext hac
  obtain rfl := obj_ext ((deg_eq f).symm.trans (deg_eq g))
  exact congrArg val (eq_of_heq h)

theorem heq₂ {f g : a ⟶ b} {f' g' : c ⟶ d} (η : f ⟶ g) (θ : f' ⟶ g') (h : val f = val f') :
    HEq η θ := by
  obtain rfl := obj_ext hac
  obtain rfl := obj_ext ((deg_eq f).symm.trans (deg_eq f'))
  obtain rfl := hom_ext h
  obtain rfl := LocallyDiscrete.eq_of_hom η
  obtain rfl := LocallyDiscrete.eq_of_hom θ
  exact heq_of_eq (eq₂ _ _)

end HEq

section Equivalence

variable {B : Type u''} [Bicategory.{w, v} B] {F G' : B ⥤ᵖ Graded G X}
  (hob : ∀ a, deg (F.obj a) = deg (G'.obj a))
  (h : ∀ {a b : B} (f : a ⟶ b), val (F.map f) = val (G'.map f))

/-- The transformation with trivial components between homomorphisms with the same values. -/
def trans : F ⟶ G' where
  app a := hom (hob a) 1
  naturality f := iso (by simp only [val_comp, val_hom, one_mul, mul_one, h f])
  naturality_naturality _ := eq₂ _ _
  naturality_id _ := eq₂ _ _
  naturality_comp _ _ := eq₂ _ _

/-- Homomorphisms with the same values are equivalent, by trivial components. -/
def equiv : F ≌ G' :=
  Equivalence.mkOfAdjointifyCounit (f := trans hob h)
    (g := trans (fun a => (hob a).symm) fun f => (h f).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => iso (mul_one (1 : X)).symm) fun _ => eq₂ _ _)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => iso (mul_one (1 : X))) fun _ => eq₂ _ _)

end Equivalence

variable (G X)

/-- The tensor: the product of `G` on objects and the product of `X` on 1-cells. -/
def tensor : Graded G X × Graded G X ⥤ᵖ Graded G X :=
  (StrictPseudofunctor.mk''
    { obj := fun p => obj (deg p.1 * deg p.2)
      map := fun f => hom (congrArg₂ (· * ·) (deg_eq f.1) (deg_eq f.2)) (val f.1 * val f.2)
      map₂ := fun η => eqToHom (hom_ext (congrArg₂ (· * ·) (val_eq η.1) (val_eq η.2)))
      map₂_id := fun _ => eq₂ _ _
      map₂_comp := fun _ _ => eq₂ _ _
      map_id := fun _ => hom_ext (mul_one (1 : X))
      map_comp := fun f g => hom_ext (by
        rw [val_comp]
        change val (f.1 ≫ g.1) * val (f.2 ≫ g.2) = val f.1 * val f.2 * (val g.1 * val g.2)
        rw [val_comp, val_comp, mul_mul_mul_comm])
      map₂_whisker_left := fun _ _ _ _ => eq₂ _ _
      map₂_whisker_right := fun _ _ => eq₂ _ _ } :
    StrictPseudofunctor (Graded G X × Graded G X) (Graded G X)).toPseudofunctor

/-- The tensor with its associator. -/
def tensorAssociator : TensorAssociator (Graded G X) :=
  ⟨tensor G X, equiv (fun a => mul_assoc (deg a.1.1) (deg a.1.2) (deg a.2))
    fun f => mul_assoc (val f.1.1) (val f.1.2) (val f.2)⟩

variable {G X} in
@[simp] theorem deg_tensorObj (a b : Graded G X) :
    deg ((tensorAssociator G X).tensorObj a b) = deg a * deg b := rfl

variable {G X} in
@[simp] theorem val_tensorHom {a a' b b' : Graded G X} (f : a ⟶ a') (g : b ⟶ b') :
    val ((tensorAssociator G X).tensorHom f g) = val f * val g := rfl

variable {G X} in
@[simp] theorem val_assocApp (a b c : Graded G X) :
    val ((tensorAssociator G X).assocApp a b c) = 1 := rfl

/-- The pentagonator. -/
def pentagonator : Pentagonator (tensorAssociator G X) :=
  ⟨fun _ _ _ _ => iso (by simp), fun _ _ _ _ => eq₂ _ _⟩

/-- The unit object with its unitors. -/
def tensorUnit : TensorUnit (tensorAssociator G X) :=
  ⟨obj 1, equiv (fun a => one_mul (deg a)) fun f => one_mul (val f),
    equiv (fun a => mul_one (deg a)) fun f => mul_one (val f)⟩

@[simp] theorem deg_unit : deg (tensorUnit G X).unit = 1 := rfl

variable {G X} in
@[simp] theorem val_lApp (a : Graded G X) : val ((tensorUnit G X).lApp a) = 1 := rfl

variable {G X} in
@[simp] theorem val_rApp (a : Graded G X) : val ((tensorUnit G X).rApp a) = 1 := rfl

/-- The 2-unitors. -/
def twoUnitors : TwoUnitors (tensorUnit G X) :=
  ⟨fun _ _ => iso (by simp), fun _ _ => eq₂ _ _,
    fun _ _ => iso (by simp), fun _ _ => eq₂ _ _,
    fun _ _ => iso (by simp), fun _ _ => eq₂ _ _⟩

theorem isGrayMonoid :
    IsGrayMonoid (tensorAssociator G X) (pentagonator G X) (twoUnitors G X) where
  tensorObj_assoc _ _ _ := obj_ext (mul_assoc _ _ _)
  tensorObj_unit_left _ := obj_ext (one_mul _)
  tensorObj_unit_right _ := obj_ext (mul_one _)
  assocApp _ _ _ := hom_ext (val_eqToHom _).symm
  assocInvApp _ _ _ := hom_ext (val_eqToHom _).symm
  assocNat _ _ _ := exists_eqToIso _
  assocInvNat _ _ _ := exists_eqToIso _
  assocUnit _ _ _ := exists_eqToHom₂ _
  assocCounit _ _ _ := exists_eqToHom₂ _
  lApp _ := hom_ext (val_eqToHom _).symm
  rApp _ := hom_ext (val_eqToHom _).symm
  lInvApp _ := hom_ext (val_eqToHom _).symm
  rInvApp _ := hom_ext (val_eqToHom _).symm
  lNat _ := exists_eqToIso _
  rNat _ := exists_eqToIso _
  lUnit _ := exists_eqToHom₂ _
  lCounit _ := exists_eqToHom₂ _
  rUnit _ := exists_eqToHom₂ _
  rCounit _ := exists_eqToHom₂ _
  pentagonator _ _ _ _ := exists_eqToIso _
  leftApp _ _ := exists_eqToIso _
  middleApp _ _ := exists_eqToIso _
  rightApp _ _ := exists_eqToIso _
  isCubical := ⟨fun _ => exists_eqToIso _, fun _ _ _ => exists_eqToIso _,
    fun _ _ _ => exists_eqToIso _⟩

variable {G X}

/-- The object `⊗ⁿ x` is the product of the letters. -/
@[simp] theorem deg_tensorPow : ∀ {n : ℕ} (x : Fin n → Graded G X),
    deg (tensorPow (tensorAssociator G X) (tensorUnit G X) x) = ∏ i, deg (x i)
  | 0, _ => rfl
  | _ + 1, x => by
    rw [Fin.prod_univ_succ, ← deg_tensorPow fun i => x i.succ]
    rfl

/-- The value of `⊗ⁿ f` is the product of the values. -/
@[simp] theorem val_tensorPowHom : ∀ {n : ℕ} {x y : Fin n → Graded G X} (f : ∀ i, x i ⟶ y i),
    val (tensorPowHom (tensorAssociator G X) (tensorUnit G X) f) = ∏ i, val (f i)
  | 0, _, _, _ => rfl
  | _ + 1, _, _, f => by
    rw [Fin.prod_univ_succ, ← val_tensorPowHom fun i => f i.succ]
    rfl

/-- A product over all letters is the product of the products over the blocks. -/
theorem prod_blocks {Y : Type*} [CommMonoid Y] {n : ℕ} {m : Fin n → ℕ} (g : Fin (∑ i, m i) → Y) :
    ∏ i, g i = ∏ j, ∏ t, g (finSigmaFinEquiv ⟨j, t⟩) :=
  (Equiv.prod_comp finSigmaFinEquiv g).symm.trans (Fintype.prod_sigma _)

theorem deg_sum {k n : ℕ} (x : Fin (k + n) → Graded G X) :
    deg (tensorPow (tensorAssociator G X) (tensorUnit G X) x) =
      deg ((tensorAssociator G X).tensorObj
        (tensorPow (tensorAssociator G X) (tensorUnit G X) fun i => x (Fin.castAdd n i))
        (tensorPow (tensorAssociator G X) (tensorUnit G X) fun i => x (Fin.natAdd k i))) := by
  simp only [deg_tensorPow, deg_tensorObj, Fin.prod_univ_add]

theorem deg_blocks {n : ℕ} (m : Fin n → ℕ) (x : Fin (∑ i, m i) → Graded G X) :
    deg (tensorPow (tensorAssociator G X) (tensorUnit G X) x) =
      deg (tensorPow (tensorAssociator G X) (tensorUnit G X) fun j =>
        tensorPow (tensorAssociator G X) (tensorUnit G X) fun t =>
          x (finSigmaFinEquiv ⟨j, t⟩)) := by
  simp only [deg_tensorPow, prod_blocks]

theorem deg_concatWord {n : ℕ} {m : Fin n → ℕ} (xs : ∀ i, Fin (m i) → Graded G X) :
    deg (tensorPow (tensorAssociator G X) (tensorUnit G X) fun i =>
        tensorPow (tensorAssociator G X) (tensorUnit G X) (xs i)) =
      deg (tensorPow (tensorAssociator G X) (tensorUnit G X) (concatWord xs)) := by
  simp only [deg_tensorPow, prod_blocks]
  exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun t _ =>
    congrArg (fun q : Σ i, Fin (m i) => deg (xs q.1 q.2))
      (finSigmaFinEquiv.symm_apply_apply ⟨j, t⟩).symm

variable (G X)

/-- The unbiased semistrict symmetric monoidal structure: every `β^σ` is trivial. -/
def unbiased : UnbiasedSemistrictSymmetricMonoidal (tensorAssociator G X) (pentagonator G X)
    (twoUnitors G X) where
  isGrayMonoid := isGrayMonoid G X
  braid σ x := hom (by
    simp only [deg_tensorPow]
    exact (Equiv.prod_comp σ fun i => deg (x i)).symm) 1
  braidNat σ _ _ f := iso (by
    simp only [val_comp, val_hom, val_tensorPowHom, mul_one, one_mul]
    exact (Equiv.prod_comp σ fun i => val (f i)).symm)
  braidNat_id _ _ := exists_eqToIso _
  braidNat_comp _ _ _ _ _ _ := eq₂ _ _
  braidNat_naturality _ _ _ _ _ _ := eq₂ _ _
  X _ _ _ := iso (mul_one (1 : X))
  X_naturality _ _ _ _ _ := eq₂ _ _
  Xe _ := iso rfl
  Xe_naturality _ := eq₂ _ _
  X_assoc _ _ _ _ := heq₂ rfl _ _ rfl
  X_right_unit _ _ := eq₂ _ _
  X_left_unit _ _ := eq₂ _ _
  braid_sum_left _ x := heq₁ (deg_sum x) (mul_one (1 : X)).symm
  braid_sum_right _ x := heq₁ (deg_sum x) (mul_one (1 : X)).symm
  braidNat_sum_left _ x _ f := heq₂ (deg_sum x) _ _ (by simp [Fin.prod_univ_add])
  braidNat_sum_right _ x _ f := heq₂ (deg_sum x) _ _ (by simp [Fin.prod_univ_add])
  X_sum_left _ _ x := heq₂ (deg_sum x) _ _ (by simp)
  X_sum_right _ _ x := heq₂ (deg_sum x) _ _ (by simp)
  braid_blockComp m _ x := heq₁ (deg_blocks m x) rfl
  braidNat_blockComp m σ x _ f := heq₂ (deg_blocks m x) _ _ (by
    simp only [val_comp, val_hom, val_tensorPowHom, mul_one, prod_blocks])
  Xe_blockComp m x := heq₂ (deg_blocks m x) _ _ rfl
  X_blockComp m _ _ x := heq₂ (deg_blocks m x) _ _ rfl
  braid_zero _ := ⟨rfl, hom_ext (val_eqToHom _).symm⟩
  Xe_zero _ _ := eq₂ _ _
  X_interchange := by intros; exact heq₂ rfl _ _ rfl
  blockIso := @fun _ m _ xs _ hc => iso ((val_tensorPowHom _).trans
    ((by simp : _ = (1 : X)).trans (val_of_heq (deg_concatWord xs) hc).symm))
  blockIso_zero := by intros; exact heq₂ rfl _ _ rfl
  blockIso_succ := by intros; exact eq₂ _ _
  braidNat_braid := by intros; exact eq₂ _ _

variable {G X} {a b : Σ n, Fin n → Graded G X}

/-- Two regions are joined by strings exactly if the products of their letters agree. -/
theorem nonempty_wire_iff :
    Nonempty (UnbiasedWire (tensorAssociator G X) (tensorUnit G X) a b) ↔
      ∏ i, deg (a.2 i) = ∏ i, deg (b.2 i) := by
  rw [← deg_tensorPow, ← deg_tensorPow]
  exact ⟨fun ⟨p⟩ => deg_eq (p.eval (unbiased G X)), fun h => ⟨.arc (hom h 1)⟩⟩

/-- Two rows of strings are joined by a diagram exactly if the products of their labels agree. -/
theorem nonempty_diagram_iff {p q : UnbiasedWire (tensorAssociator G X) (tensorUnit G X) a b} :
    Nonempty (UnbiasedDiagram (unbiased G X) p q) ↔
      val (p.eval (unbiased G X)) = val (q.eval (unbiased G X)) :=
  ⟨fun ⟨d⟩ => val_eq d.eval, fun h => ⟨.coupon (iso h).hom⟩⟩

/-- No diagram begins without strings and ends in one string with a non-trivial label. -/
theorem isEmpty_diagram (a : Σ n, Fin n → Graded G X) {x : X} (hx : x ≠ 1) :
    IsEmpty (UnbiasedDiagram (unbiased G X) (.id a) (.arc (hom rfl x))) :=
  not_nonempty_iff.1 fun h => hx (nonempty_diagram_iff.1 h).symm

end Graded

end RefinedNotions.StringDiagram
