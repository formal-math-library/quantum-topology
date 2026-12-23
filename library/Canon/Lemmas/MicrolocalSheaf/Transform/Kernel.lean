import Canon.Lemmas.MicrolocalSheaf.Transform.Region

/-!
# The geometry of the composite of the two unit transforms

The composite of the forward transform of the unit profile and the backward one integrates over
pairs `(v, w)` of displacements with `‖v‖ < 1` and `‖w‖ ≤ 1`. In the coordinates `(v, w - v)` the
source depends only on `w - v`, so that it is the inverse image by `(d, x, p) ↦ (x + d, p)`
followed by the integral over `v` of the intersection of the open unit ball with the closed one
about `-d`: a lens, empty of cohomology for `d ≠ 0`, and the open ball for `d = 0`.
-/

universe u

open TopologicalSpace CategoryTheory

noncomputable section

namespace MicrolocalSheaf.Transform

variable (E : Type u) [NormedAddCommGroup E] (P : Type u) [TopologicalSpace P]

/-- The map `(v, w, x, p) ↦ (v, x + w, p)`. -/
def liftedShiftMap : total E (E × P) ⟶ total E P :=
  TopCat.ofHom ⟨fun v ↦ (v.1, v.2.2.1 + v.2.1, v.2.2.2), by fun_prop⟩

/-- The shift and the projection form a square. -/
theorem liftedShiftMap_proj :
    liftedShiftMap E P ≫ proj E P = proj E (E × P) ≫ forwardShiftMap E P := rfl

/-- The change of coordinates `(v, w, x, p) ↦ (v, w - v, x, p)`. -/
def differenceIso : total E (E × P) ≅ total E (E × P) :=
  TopCat.isoOfHomeo
    { toFun := fun v ↦ (v.1, v.2.1 - v.1, v.2.2)
      invFun := fun v ↦ (v.1, v.2.1 + v.1, v.2.2)
      left_inv := fun v ↦ by simp
      right_inv := fun v ↦ by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The change of coordinates does not move the integration variable's complement. -/
theorem differenceIso_proj_proj :
    (differenceIso E P).hom ≫ proj E (E × P) ≫ proj E P = proj E (E × P) ≫ proj E P := rfl

/-- In the new coordinates the source is that of the backward transform. -/
theorem differenceIso_proj_forwardShiftMap :
    (differenceIso E P).hom ≫ proj E (E × P) ≫ forwardShiftMap E P =
      liftedShiftMap E P ≫ backwardShiftMap E P := by
  refine ConcreteCategory.hom_ext _ _ fun v ↦ ?_
  change ((v.2.2.1 + (v.2.1 - v.1), v.2.2.2) : E × P) = (v.2.2.1 + v.2.1 - v.1, v.2.2.2)
  rw [add_sub_assoc]

/-- The closed ball about `-d` in the coordinates `(v, d, x, p)`. -/
def lensRegion : Closeds (total E (E × P)) :=
  ⟨{v | ‖v.1 + v.2.1‖ ^ 2 ≤ 1}, isClosed_le (by fun_prop) (by fun_prop)⟩

/-- The pairs with open displacement, in the new coordinates. -/
theorem map_liftedShiftMap_openRegion :
    (Opens.map (liftedShiftMap E P)).obj (openRegion (0 : C(P × E × E, ℝ))) =
      (Opens.map (differenceIso E P).hom).obj (openRegion (0 : C((E × P) × E × E, ℝ))) := rfl

/-- The pairs with closed displacement, in the new coordinates. -/
theorem preimage_proj_closedRegion :
    (closedRegion (0 : C(P × E × E, ℝ))).preimage (proj E (E × P)).hom.continuous =
      (lensRegion E P).preimage (differenceIso E P).hom.hom.continuous := by
  refine Closeds.ext (Set.ext fun v ↦ ?_)
  change ‖v.2.1‖ ^ 2 ≤ 1 + 0 ↔ ‖v.1 + (v.2.1 - v.1)‖ ^ 2 ≤ 1
  rw [add_sub_cancel, add_zero]

/-- The section `(x, p) ↦ (0, x, p)`. -/
def zeroSection : base E P ⟶ total E P :=
  TopCat.ofHom ⟨fun y ↦ ((0 : E), y), by fun_prop⟩

/-- The zero section is a section. -/
theorem zeroSection_proj : zeroSection E P ≫ proj E P = 𝟙 _ := rfl

/-- At the zero section the source is the base point. -/
theorem zeroSection_forwardShiftMap : zeroSection E P ≫ forwardShiftMap E P = 𝟙 _ := by
  refine ConcreteCategory.hom_ext _ _ fun v ↦ ?_
  change ((v.1 + 0, v.2) : E × P) = v
  rw [add_zero]

/-- The subset `d = 0`. -/
def zeroRegion : Closeds (total E P) :=
  ⟨{v | v.1 = 0}, isClosed_eq (by fun_prop) (by fun_prop)⟩

/-- The map `(v, x, p) ↦ (v, 0, x, p)`. -/
def liftedZeroSection : total E P ⟶ total E (E × P) :=
  TopCat.ofHom ⟨fun v ↦ (v.1, (0 : E), v.2), by fun_prop⟩

/-- The zero section and the projection form a square. -/
theorem liftedZeroSection_proj :
    liftedZeroSection E P ≫ proj E (E × P) = proj E P ≫ zeroSection E P := rfl

/-- The open ball over the zero section. -/
theorem map_liftedZeroSection_openRegion :
    (Opens.map (liftedZeroSection E P)).obj (openRegion (0 : C((E × P) × E × E, ℝ))) =
      openRegion (0 : C(P × E × E, ℝ)) := rfl

/-- Over the zero section the open ball lies in the lens. -/
theorem openRegion_subset_lens :
    (openRegion (0 : C(P × E × E, ℝ)) : Set (E × E × P)) ⊆
      (lensRegion E P).preimage (liftedZeroSection E P).hom.continuous := by
  intro v hv
  change ‖v.1 + 0‖ ^ 2 ≤ 1
  have hv' : ‖v.1‖ ^ 2 < 1 + 0 := hv
  rw [add_zero]
  linarith

end MicrolocalSheaf.Transform
