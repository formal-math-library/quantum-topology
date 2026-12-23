import Canon.Lemmas.HigherFusion.FusionTwo.ScalarGrayMonoid
import Canon.Lemmas.ShortProofs.FusionTwo.StrictFunctorLaws
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Nat.Defs

/-!
# The strict functors between linear Gray monoids of scalars

A strict functor from the scalar model of a monoid `M`, degrees `A` and a bicharacter `c` to that
of `N`, `B` and `c'` is the same as a monoid map `t : M →* N` and an additive map `φ : A →+ B`
that pulls `c'` back to `c`.  Each clause of a strict functor is used: units and tensor products
make `t` a monoid map, the tensorings make the map of degrees independent of the object, and the
interchange makes it respect the bicharacters.

## Main results

* `ShortProofs.FusionTwo.ScalarFunctors.equiv`: the classification.
* `ShortProofs.FusionTwo.ScalarFunctors.nonempty_functor_iff`: when a strict functor exists.
* `ShortProofs.FusionTwo.ScalarFunctors.not_exists_degree_eq_mul`: no strict functor has a map of
  degrees that depends on the object.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion HigherFusion.ScalarTwoCat

namespace ShortProofs.FusionTwo.ScalarFunctors

/-- Two strict functors with the same maps of objects and the same functors on the categories of
1-morphisms are equal. -/
theorem functor_ext {k : Type w} [Field k] {ι : Type} {D E : LinearGrayCat.{w, u} k ι}
    {Φ Ψ : LinearGrayCat.Functor D E} (hobj : Φ.obj = Ψ.obj)
    (hfn : ∀ i j x y, HEq ((Φ.fn i j).map x y) ((Ψ.fn i j).map x y)) : Φ = Ψ := by
  obtain ⟨o, F, _, _, _, _, _⟩ := Φ
  obtain ⟨o', F', _, _, _, _, _⟩ := Ψ
  obtain rfl : o = o' := hobj
  obtain rfl : F = F' := funext fun i => funext fun j =>
    eq_of_heq (linearTwoFun_heq rfl fun x y => hfn i j x y)
  rfl

variable {K : Type v} [Field K] {M N A B : Type v} [AddCommMonoid B]

/-- Functors into scalar lines that are equal up to transport have equal degrees. -/
theorem obj_val_eq {C : Type*} [Category C] {a b a' b' : ScalarTwoCat K N B} {P : C ⥤ (a ⟶ b)}
    {Q : C ⥤ (a' ⟶ b')} (ha : a = a') (hb : b = b') (h : HEq P Q) (x : C) :
    (P.obj x).val = (Q.obj x).val := by
  subst ha hb
  rw [eq_of_heq h]

/-- 2-morphisms of scalar lines that are equal up to transport have equal scalars. -/
theorem cell_val_eq {a b a' b' : ScalarTwoCat K N B} {p q : a ⟶ b} {p' q' : a' ⟶ b'} {η : p ⟶ q}
    {θ : p' ⟶ q'} (ha : a = a') (hb : b = b') (hp : p.val = p'.val) (hq : q.val = q'.val)
    (h : HEq η θ) : η.val = θ.val := by
  subst ha hb
  obtain rfl := Arrow.ext hp
  obtain rfl := Arrow.ext hq
  rw [eq_of_heq h]

variable [AddCommMonoid A]

/-- A strict linear 2-functor of scalar lines gives equal degrees to equal elements at equal
objects. -/
theorem map_obj_congr {f : twoCat K M A → twoCat K N B}
    (F : LinearTwoFun (twoCat K M A) (twoCat K N B) f) {x y x' y' : twoCat K M A} {p : x ⟶ y}
    {p' : x' ⟶ y'} (hx : x = x') (hy : y = y') (hp : p.val = p'.val) :
    ((F.map x y).obj p).val = ((F.map x' y').obj p').val := by
  subst hx hy
  obtain rfl := Arrow.ext hp
  rfl

/-- A strict linear 2-functor of scalar lines keeps scalars. -/
theorem map_map_val {f : twoCat K M A → twoCat K N B}
    (F : LinearTwoFun (twoCat K M A) (twoCat K N B) f) {x y : twoCat K M A} {p q : x ⟶ y}
    (η : p ⟶ q) : ((F.map x y).map η).val = η.val := by
  have := (F.linear x y).1
  have := (F.linear x y).2
  by_cases h : p = q
  · subst h
    have hη : η = η.val • 𝟙 p := cell_ext (mul_one _).symm
    conv_lhs => rw [hη, Functor.map_smul, CategoryTheory.Functor.map_id]
    exact mul_one _
  · have hη : η = 0 := cell_ext (η.eq_zero h)
    rw [hη, CategoryTheory.Functor.map_zero]
    rfl

variable [Monoid M] [Monoid N]

/-- A map of objects and an additive map of degrees, as a strict 2-functor of scalar lines. -/
def labelFun (t : M → N) (φ : A →+ B) :
    LinearTwoFun (twoCat K M A) (twoCat K N B) (fun x => ⟨t x.pt⟩) where
  map _ _ := translate (O' := N) (A' := B) t φ (RingHom.id K)
  linear _ _ := ⟨{ map_add := rfl }, { map_smul := fun _ _ => rfl }⟩
  map_id _ := Arrow.ext (map_zero φ)
  map_comp _ _ := Arrow.ext (map_add φ _ _)
  map_whiskerLeft _ _ _ _ := cell_ext (by
    erw [comp_val, comp_val, eqToHom_val, eqToHom_val, one_mul, mul_one]
    rfl)
  map_whiskerRight _ _ := cell_ext (by
    erw [comp_val, comp_val, eqToHom_val, eqToHom_val, one_mul, mul_one]
    rfl)

variable {c : A → A → Kˣ} {hl : ∀ a a' b, c (a + a') b = c a b * c a' b}
  {hr : ∀ a b b', c a (b + b') = c a b * c a b'}
  {c' : B → B → Kˣ} {hl' : ∀ a a' b, c' (a + a') b = c' a b * c' a' b}
  {hr' : ∀ a b b', c' a (b + b') = c' a b * c' a b'}

/-- A monoid map and an additive map pulling the bicharacter back give a strict functor. -/
def ofMaps (t : M →* N) (φ : A →+ B) (h : ∀ a b, c' (φ a) (φ b) = c a b) :
    LinearGrayCat.Functor (gray K M A c hl hr) (gray K N B c' hl' hr') where
  obj _ _ x := ⟨t x.pt⟩
  fn _ _ := labelFun t φ
  obj_unit _ := congrArg ScalarTwoCat.mk t.map_one
  obj_tensor _ _ := congrArg ScalarTwoCat.mk (t.map_mul _ _)
  fn_left _ _ _ := functor_heq (congrArg ScalarTwoCat.mk (t.map_mul _ _))
    (congrArg ScalarTwoCat.mk (t.map_mul _ _)) (fun _ => rfl) fun _ => rfl
  fn_right _ _ _ := functor_heq (congrArg ScalarTwoCat.mk (t.map_mul _ _))
    (congrArg ScalarTwoCat.mk (t.map_mul _ _)) (fun _ => rfl) fun _ => rfl
  fn_interchange f g := cell_heq (congrArg ScalarTwoCat.mk (t.map_mul _ _))
    (congrArg ScalarTwoCat.mk (t.map_mul _ _)) (map_add φ _ _) (map_add φ _ _)
    (congrArg Units.val (h f.val g.val).symm)

variable (Φ : LinearGrayCat.Functor (gray K M A c hl hr) (gray K N B c' hl' hr'))

/-- The map of objects under a strict functor of scalar models. -/
abbrev objMap : twoCat K M A → twoCat K N B := fun x => Φ.obj 0 0 x

/-- The strict 2-functor under a strict functor of scalar models. -/
abbrev twoFun : LinearTwoFun (twoCat K M A) (twoCat K N B) (objMap Φ) := Φ.fn 0 0

/-- The monoid map of the objects of a strict functor. -/
def pointHom : M →* N where
  toFun m := (Φ.obj 0 0 ⟨m⟩).pt
  map_one' := congrArg ScalarTwoCat.pt (Φ.obj_unit 0)
  map_mul' m n := congrArg ScalarTwoCat.pt
    (Φ.obj_tensor (i := 0) (j := 0) (l := 0) ⟨m⟩ ⟨n⟩)

/-- The map of degrees of a strict functor at the unit. -/
def degree (a : A) : B :=
  (((twoFun Φ).map ⟨1⟩ ⟨1⟩).obj ⟨a, rfl⟩).val

/-- A strict functor has the same map of degrees at every object. -/
theorem obj_val_eq_degree {x y : twoCat K M A} (p : x ⟶ y) :
    (((twoFun Φ).map x y).obj p).val = degree Φ p.val := by
  obtain rfl := p.eq
  let e : twoCat K M A := ⟨1⟩
  have hR : HEq ((translate (O' := M) (A' := A) (· * x.pt) (AddMonoidHom.id A) (RingHom.id K) :
        (e ⟶ e) ⥤ ((⟨1 * x.pt⟩ : twoCat K M A) ⟶ ⟨1 * x.pt⟩)) ⋙
          (twoFun Φ).map ⟨1 * x.pt⟩ ⟨1 * x.pt⟩)
      ((twoFun Φ).map e e ⋙ (shift (· * (objMap Φ x).pt)).map (objMap Φ e) (objMap Φ e)) :=
    Φ.fn_right (i := 0) (j := 0) (l := 0) x e e
  have h := obj_val_eq (Φ.obj_tensor (i := 0) (j := 0) (l := 0) e x)
    (Φ.obj_tensor (i := 0) (j := 0) (l := 0) e x) hR ⟨p.val, rfl⟩
  exact (map_obj_congr (twoFun Φ) (congrArg ScalarTwoCat.mk (one_mul x.pt).symm)
    (congrArg ScalarTwoCat.mk (one_mul x.pt).symm) rfl).trans h

/-- The additive map of degrees of a strict functor. -/
def degreeHom : A →+ B where
  toFun := degree Φ
  map_zero' := congrArg Arrow.val ((twoFun Φ).map_id (⟨1⟩ : twoCat K M A))
  map_add' a b := congrArg Arrow.val ((twoFun Φ).map_comp (x := (⟨1⟩ : twoCat K M A))
    (y := ⟨1⟩) (z := ⟨1⟩) ⟨a, rfl⟩ ⟨b, rfl⟩)

/-- A strict functor pulls the bicharacter of its target back to that of its source. -/
theorem bicharacter_degree (a b : A) : c' (degree Φ a) (degree Φ b) = c a b := by
  let e : twoCat K M A := ⟨1⟩
  let f : e ⟶ e := ⟨a, rfl⟩
  let g : e ⟶ e := ⟨b, rfl⟩
  have h := Φ.fn_interchange (i := 0) (j := 0) (l := 0) f g
  refine Units.ext ((cell_val_eq (Φ.obj_tensor (i := 0) (j := 0) (l := 0) e e)
    (Φ.obj_tensor (i := 0) (j := 0) (l := 0) e e) ?_ ?_ h).symm.trans (map_map_val (twoFun Φ) _))
  · exact (obj_val_eq_degree Φ _).trans ((degreeHom Φ).map_add a b)
  · exact (obj_val_eq_degree Φ _).trans ((degreeHom Φ).map_add b a)

/-- A strict functor of scalar models is given by its maps of objects and of degrees. -/
theorem ofMaps_pointHom_degreeHom :
    ofMaps (pointHom Φ) (degreeHom Φ) (bicharacter_degree Φ) = Φ := by
  refine functor_ext ?_ ?_
  · funext i j x
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  · intro i j x y
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact functor_heq rfl rfl (fun p => (obj_val_eq_degree Φ p).symm)
      fun η => (map_map_val (twoFun Φ) η).symm

/-- Strict functors between scalar models are the pairs of a monoid map and an additive map that
pulls the bicharacter back. -/
def equiv : LinearGrayCat.Functor (gray K M A c hl hr) (gray K N B c' hl' hr') ≃
    {p : (M →* N) × (A →+ B) // ∀ a b, c' (p.2 a) (p.2 b) = c a b} where
  toFun Ψ := ⟨(pointHom Ψ, degreeHom Ψ), bicharacter_degree Ψ⟩
  invFun p := ofMaps p.1.1 p.1.2 p.2
  left_inv := ofMaps_pointHom_degreeHom
  right_inv _ := rfl

/-- A strict functor between scalar models exists exactly when some additive map of degrees pulls
the bicharacter back. -/
theorem nonempty_functor_iff :
    Nonempty (LinearGrayCat.Functor (gray K M A c hl hr) (gray K N B c' hl' hr')) ↔
      ∃ φ : A →+ B, ∀ a b, c' (φ a) (φ b) = c a b :=
  ⟨fun ⟨Ψ⟩ => ⟨degreeHom Ψ, bicharacter_degree Ψ⟩, fun ⟨φ, h⟩ => ⟨ofMaps 1 φ h⟩⟩

/-- The composite of two strict functors has the composite maps of objects and of degrees. -/
theorem ofMaps_comp {L C : Type v} [Monoid L] [AddCommMonoid C] {c'' : C → C → Kˣ}
    {hl'' : ∀ a a' b, c'' (a + a') b = c'' a b * c'' a' b}
    {hr'' : ∀ a b b', c'' a (b + b') = c'' a b * c'' a b'} (t : M →* N) (φ : A →+ B)
    (h : ∀ a b, c' (φ a) (φ b) = c a b) (s : N →* L) (ψ : B →+ C)
    (h' : ∀ a b, c'' (ψ a) (ψ b) = c' a b) :
    (ofMaps (hl := hl) (hr := hr) (hl' := hl') (hr' := hr') t φ h).comp
        (ofMaps (hl' := hl'') (hr' := hr'') s ψ h') =
      ofMaps (s.comp t) (ψ.comp φ) fun a b => (h' _ _).trans (h a b) :=
  functor_ext rfl fun _ _ _ _ => functor_heq rfl rfl (fun _ => rfl) fun _ => rfl

section Example

/-- Lines with objects and degrees the natural numbers and trivial interchange. -/
abbrev natLabels : LinearGrayCat.{0, 0} ℚ (Fin 1) :=
  gray ℚ (Multiplicative ℕ) ℕ (fun _ _ => 1) (fun _ _ _ => (mul_one 1).symm)
    fun _ _ _ => (mul_one 1).symm

/-- No strict functor fixing the objects multiplies the degrees at the object `m` by `m`: the map
of degrees cannot depend on the object. -/
theorem not_exists_degree_eq_mul :
    ¬ ∃ Φ : LinearGrayCat.Functor natLabels natLabels,
      ∀ (m : Multiplicative ℕ) (p : (⟨m⟩ : twoCat ℚ (Multiplicative ℕ) ℕ) ⟶ ⟨m⟩),
        (((twoFun Φ).map ⟨m⟩ ⟨m⟩).obj p).val = m.toAdd * p.val := by
  rintro ⟨Φ, h⟩
  have h₀ := h (Multiplicative.ofAdd 0) ⟨1, rfl⟩
  have h₁ := h (Multiplicative.ofAdd 1) ⟨1, rfl⟩
  rw [obj_val_eq_degree] at h₀ h₁
  exact Nat.zero_ne_one (h₀.symm.trans h₁)

end Example

end ShortProofs.FusionTwo.ScalarFunctors
