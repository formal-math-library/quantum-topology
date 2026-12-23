import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.CategoryTheory.SingleObj

/-!
# Functors from a groupoid to a group

A functor from a groupoid `C` to a group `G`, seen as a category with one object, assigns an
element of `G` to every arrow of `C`, multiplicatively. On the arrows from an object `x` to
itself it is a homomorphism of groups. When every object of `C` receives an arrow from `x`,
every homomorphism from the arrows at `x` to `G` comes from such a functor, and two functors whose
homomorphisms at `x` are conjugate differ by a function from the objects of `C` to `G`.

For the fundamental groupoid of a space these are the parallel transports of flat connections;
the file also gives a transport on the circle with a prescribed value on a loop.
-/

open CategoryTheory

universe u v

namespace GroupoidTransport

variable {C : Type u} [Groupoid C] {G : Type v} [Group G]

/-- The values of a functor to the group `G` on the arrows from `x` to itself, as a homomorphism
of monoids. -/
def endHom (ρ : C ⥤ SingleObj G) (x : C) : End x →* G where
  toFun a := ρ.map a
  map_one' := ρ.map_id x
  map_mul' a b := ρ.map_comp b a

/-- The homomorphism `endHom ρ x` takes on an arrow from `x` to itself the value of the functor `ρ`.
-/
theorem endHom_apply (ρ : C ⥤ SingleObj G) (x : C) (a : End x) : endHom ρ x a = ρ.map a :=
  rfl

/-- The functor to the group `G` given by a function `c` on the objects: an arrow from `x` to `y`
goes to `c y * (c x)⁻¹`. -/
def coboundary (c : C → G) : C ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map {x y} _ := c y * (c x)⁻¹
  map_id x := mul_inv_cancel (c x)
  map_comp {x y z} _ _ := by
    show c z * (c x)⁻¹ = c z * (c y)⁻¹ * (c y * (c x)⁻¹)
    rw [mul_assoc, inv_mul_cancel_left]

/-- The functor `coboundary c` sends an arrow from `x` to `y` to `c y * (c x)⁻¹`. -/
theorem coboundary_map (c : C → G) {x y : C} (γ : x ⟶ y) :
    ((coboundary c).map γ : G) = c y * (c x)⁻¹ :=
  rfl

/-- The functor to the group `G` that sends every arrow to `1`. -/
def trivial (C : Type u) [Groupoid C] (G : Type v) [Group G] : C ⥤ SingleObj G :=
  coboundary fun _ => 1

/-- The functor `trivial C G` sends every arrow to `1`. -/
theorem trivial_map {x y : C} (γ : x ⟶ y) : ((trivial C G).map γ : G) = 1 := by
  show (1 : G) * 1⁻¹ = 1
  rw [inv_one, mul_one]

/-- A functor to the group `G` turns a composite into the product in the reverse order. -/
theorem map_comp_eq_mul (ρ : C ⥤ SingleObj G) {x y z : C} (γ : x ⟶ y) (δ : y ⟶ z) :
    (ρ.map (γ ≫ δ) : G) = (ρ.map δ : G) * (ρ.map γ : G) :=
  ρ.map_comp γ δ

/-- A functor to the group `G` sends the identity arrows to `1`. -/
theorem map_id_eq_one (ρ : C ⥤ SingleObj G) (x : C) : (ρ.map (𝟙 x) : G) = 1 :=
  ρ.map_id x

/-- A functor to the group `G` sends the inverse of an arrow to the inverse of its value. -/
theorem map_inv_eq_inv (ρ : C ⥤ SingleObj G) {x y : C} (γ : x ⟶ y) :
    (ρ.map (Groupoid.inv γ) : G) = (ρ.map γ : G)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_comp_eq_mul, Groupoid.comp_inv, map_id_eq_one]

/-- When every object receives an arrow from `x`, every homomorphism from the arrows at `x` to
`G` is the restriction of a functor to `G`. -/
theorem exists_endHom_eq (x : C) (hx : ∀ y, Nonempty (x ⟶ y)) (φ : End x →* G) :
    ∃ ρ : C ⥤ SingleObj G, endHom ρ x = φ := by
  classical
  let p : ∀ y, x ⟶ y := fun y => if h : y = x then h ▸ 𝟙 x else (hx y).some
  have hp : p x = 𝟙 x := by simp [p]
  let ρ : C ⥤ SingleObj G :=
    { obj := fun _ => SingleObj.star G
      map := fun {y z} γ => φ (p y ≫ γ ≫ Groupoid.inv (p z) : x ⟶ x)
      map_id := fun y => by
        show φ (p y ≫ 𝟙 y ≫ Groupoid.inv (p y) : x ⟶ x) = 1
        rw [Category.id_comp, Groupoid.comp_inv]
        exact map_one φ
      map_comp := fun {y z w} γ δ => by
        show φ (p y ≫ (γ ≫ δ) ≫ Groupoid.inv (p w) : x ⟶ x) =
          φ (p z ≫ δ ≫ Groupoid.inv (p w) : x ⟶ x) * φ (p y ≫ γ ≫ Groupoid.inv (p z) : x ⟶ x)
        rw [← map_mul, End.mul_def]
        congr 1
        simp only [Category.assoc]
        rw [← Category.assoc (Groupoid.inv (p z)), Groupoid.inv_comp, Category.id_comp] }
  refine ⟨ρ, MonoidHom.ext fun a => ?_⟩
  show φ (p x ≫ a ≫ Groupoid.inv (p x) : x ⟶ x) = φ a
  rw [hp]
  simp

/-- When every object receives an arrow from `x`, two functors to `G` whose homomorphisms at `x`
are conjugate by `g` differ by a function on the objects. -/
theorem exists_gauge_of_conj (x : C) (hx : ∀ y, Nonempty (x ⟶ y)) (ρ σ : C ⥤ SingleObj G) (g : G)
    (h : ∀ a : End x, (σ.map a : G) = g * (ρ.map a : G) * g⁻¹) :
    ∃ c : C → G, ∀ (y z : C) (γ : y ⟶ z), (σ.map γ : G) = c z * (ρ.map γ : G) * (c y)⁻¹ := by
  let p : ∀ y, x ⟶ y := fun y => (hx y).some
  refine ⟨fun y => (σ.map (p y) : G) * g * (ρ.map (p y) : G)⁻¹, fun y z γ => ?_⟩
  have key := h (p y ≫ γ ≫ Groupoid.inv (p z) : x ⟶ x)
  rw [map_comp_eq_mul, map_comp_eq_mul, map_inv_eq_inv, map_comp_eq_mul, map_comp_eq_mul,
    map_inv_eq_inv] at key
  show (σ.map γ : G) = (σ.map (p z) : G) * g * (ρ.map (p z) : G)⁻¹ * (ρ.map γ : G) *
    ((σ.map (p y) : G) * g * (ρ.map (p y) : G)⁻¹)⁻¹
  have key' : (σ.map γ : G) = (σ.map (p z) : G) * (g * ((ρ.map (p z) : G)⁻¹ * (ρ.map γ : G) *
      (ρ.map (p y) : G)) * g⁻¹) * (σ.map (p y) : G)⁻¹ := by
    rw [← key]
    group
  rw [key']
  group

/-- Two functors to `G` that differ by a function `c` on the objects have conjugate values on
the arrows from `x` to itself. -/
theorem map_end_of_gauge {ρ σ : C ⥤ SingleObj G} {c : C → G}
    (h : ∀ (y z : C) (γ : y ⟶ z), (σ.map γ : G) = c z * (ρ.map γ : G) * (c y)⁻¹) (x : C)
    (a : x ⟶ x) : (σ.map a : G) = c x * (ρ.map a : G) * (c x)⁻¹ :=
  h x x a

end GroupoidTransport

namespace FundamentalGroupoid

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- In a path-connected space every point receives a class of paths from a given point. -/
theorem nonempty_hom [PathConnectedSpace X] (x : X) (y : FundamentalGroupoid X) :
    Nonempty ((⟨x⟩ : FundamentalGroupoid X) ⟶ y) :=
  ⟨Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y.as)⟩

/-- On a simply connected space a functor from the fundamental groupoid to a group is `1` on
every class of loops. -/
theorem map_loop_eq_one [SimplyConnectedSpace X] (ρ : FundamentalGroupoid X ⥤ SingleObj G)
    (x : FundamentalGroupoid X) (a : x ⟶ x) : (ρ.map a : G) = 1 := by
  have : a = 𝟙 x := Subsingleton.elim (α := Path.Homotopic.Quotient x.as x.as) _ _
  rw [this]
  exact ρ.map_id x

/-- The functor induced by a constant map sends every class of paths to an identity. -/
theorem map_const_map {Y : Type*} [TopologicalSpace Y] (x : X) {y z : FundamentalGroupoid Y}
    (γ : y ⟶ z) : (FundamentalGroupoid.map (ContinuousMap.const Y x)).map γ = 𝟙 _ := by
  induction γ using Quotient.inductionOn with
  | _ p => exact congrArg Quotient.mk'' (Path.ext rfl)

/-- A functor from the fundamental groupoid to a group is `1` on the image of every class of
paths under a constant map. -/
theorem map_map_const {Y : Type*} [TopologicalSpace Y] (ρ : FundamentalGroupoid X ⥤ SingleObj G)
    (x : X) {y z : FundamentalGroupoid Y} (γ : y ⟶ z) :
    (ρ.map ((FundamentalGroupoid.map (ContinuousMap.const Y x)).map γ) : G) = 1 :=
  (congrArg (fun a : (⟨x⟩ : FundamentalGroupoid X) ⟶ ⟨x⟩ => (ρ.map a : G))
    (map_const_map x γ)).trans (ρ.map_id _)

/-- For every element `g` of a group there is a functor from the fundamental groupoid of the
circle to the group whose value on some class of loops at `1` is `g`. -/
theorem exists_map_loop_circle_eq (g : G) :
    ∃ (ρ : FundamentalGroupoid Circle ⥤ SingleObj G) (a : FundamentalGroup Circle 1),
      (ρ.map a : G) = g := by
  let e := Circle.fundamentalGroupEquiv (1 : Circle)
  obtain ⟨ρ, hρ⟩ := GroupoidTransport.exists_endHom_eq (G := G)
    (⟨1⟩ : FundamentalGroupoid Circle) (nonempty_hom 1)
    ((zpowersHom G g).comp e.toMonoidHom)
  refine ⟨ρ, e.symm (Multiplicative.ofAdd 1), ?_⟩
  have := congrArg (fun φ => φ (e.symm (Multiplicative.ofAdd 1))) hρ
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MulEquiv.apply_symm_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one] at this
  exact this

end FundamentalGroupoid
