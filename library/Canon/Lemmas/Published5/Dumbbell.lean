/-
A fat graph with two loops around punctures, its rotation and its reflection.
-/
import Canon.Skein.Teichmuller.Fock.RibbonGraph

/-!
# The rotation and the reflection of a sphere with three punctures

The fat graph `dumbbell` consists of two loops and an edge that joins them.  Its thickening is a
sphere with three punctures: one in each loop and one outside.

## Main definitions

* `Published5.dumbbell`: the fat graph.
* `Published5.dumbbell.rotation`: the rotation of its thickening, which exchanges the two loops.
* `Published5.dumbbell.reflection`: the reflection of its thickening, which reverses the two loops.
-/

noncomputable section

open Set unitInterval

namespace Published5

/-- The fat graph with two loops and an edge that joins them.  The half-edges `0` and `1` belong to
this edge; the loops have the half-edges `2` and `4`, with a puncture on the left, and `3` and `5`
in the opposite direction. -/
abbrev dumbbell : CombinatorialMap where
  H := Fin 6
  rot := ⟨![2, 4, 3, 0, 5, 1], ![3, 5, 0, 2, 1, 4], by decide, by decide⟩
  opp := ⟨![1, 0, 3, 2, 5, 4], ![1, 0, 3, 2, 5, 4], by decide, by decide⟩
  opp_opp := by decide
  opp_ne := by decide

namespace dumbbell

/-- The half-edge on the other side of the graph. -/
def turn (h : Fin 6) : Fin 6 := ![1, 0, 4, 5, 2, 3] h

/-- The rotation moves the strip along each half-edge to the strip on the other side. -/
def rotate : dumbbell.surface → dumbbell.surface :=
  Quot.lift (r := dumbbell.StripRel) (fun p => dumbbell.stripPoint (turn p.1) p.2.1 p.2.2) (by
    rintro _ _ (⟨h, x⟩ | ⟨h, y⟩)
    · have key : ∀ h : Fin 6, turn (dumbbell.opp h) = dumbbell.opp (turn h) := by decide
      exact (Quot.sound (.edge (Γ := dumbbell) (turn h) x)).trans
        (congrArg (dumbbell.stripPoint · (σ x) 0) (key h).symm)
    · have key : ∀ h : Fin 6, turn (dumbbell.facePerm h) = dumbbell.facePerm (turn h) := by decide
      exact (Quot.sound (.face (Γ := dumbbell) (turn h) y)).trans
        (congrArg (dumbbell.stripPoint · 0 y) (key h).symm))

theorem rotate_stripPoint (h : Fin 6) (x : I) (y : Ico (0 : ℝ) 1) :
    rotate (dumbbell.stripPoint h x y) = dumbbell.stripPoint (turn h) x y :=
  rfl

theorem continuous_rotate : Continuous rotate :=
  continuous_quot_lift _ (continuous_sigma fun h => continuous_quot_mk.comp
    (@continuous_sigmaMk dumbbell.H (fun _ => I × Ico (0 : ℝ) 1) _ (turn h)))

theorem rotate_rotate (z : dumbbell.surface) : rotate (rotate z) = z := by
  obtain ⟨h, x, y⟩ := z
  have key : ∀ h : Fin 6, turn (turn h) = h := by decide
  exact congrArg (dumbbell.stripPoint · x y) (key h)

/-- The **rotation of the sphere with three punctures** that exchanges two of them. -/
def rotation : dumbbell.surface ≃ₜ dumbbell.surface where
  toFun := rotate
  invFun := rotate
  left_inv := rotate_rotate
  right_inv := rotate_rotate
  continuous_toFun := continuous_rotate
  continuous_invFun := continuous_rotate

/-- The half-edge reflected in the line through the edge that joins the loops. -/
def flip (h : Fin 6) : Fin 6 := ![0, 1, 3, 2, 5, 4] h

/-- The reflection moves the strip on the left of a half-edge to the strip on the right of the
reflected half-edge. -/
def reflect : dumbbell.surface → dumbbell.surface :=
  Quot.lift (r := dumbbell.StripRel)
    (fun p => dumbbell.stripPoint (dumbbell.opp (flip p.1)) (σ p.2.1) p.2.2) (by
      rintro _ _ (⟨h, x⟩ | ⟨h, y⟩)
      · have key : ∀ h : Fin 6, dumbbell.opp (flip (dumbbell.opp h)) =
          dumbbell.opp (dumbbell.opp (flip h)) := by decide
        exact (Quot.sound (.edge (Γ := dumbbell) (dumbbell.opp (flip h)) (σ x))).trans
          (congrArg (dumbbell.stripPoint · (σ (σ x)) 0) (key h).symm)
      · have key : ∀ h : Fin 6, dumbbell.facePerm (dumbbell.opp (flip (dumbbell.facePerm h))) =
          dumbbell.opp (flip h) := by decide
        refine (congrArg₂ (dumbbell.stripPoint · · y) (key h).symm symm_one).trans (.trans ?_
          (congrArg (dumbbell.stripPoint _ · y) symm_zero.symm))
        exact (Quot.sound (.face (Γ := dumbbell) _ y)).symm)

theorem reflect_stripPoint (h : Fin 6) (x : I) :
    reflect (dumbbell.stripPoint h x 0) = dumbbell.stripPoint (flip h) x 0 := by
  refine (Quot.sound (.edge (Γ := dumbbell) (dumbbell.opp (flip h)) (σ x))).trans ?_
  exact congrArg₂ (dumbbell.stripPoint · · 0) (dumbbell.opp_opp _) (symm_symm x)

theorem continuous_reflect : Continuous reflect :=
  continuous_quot_lift _ (continuous_sigma fun h => continuous_quot_mk.comp
    ((@continuous_sigmaMk dumbbell.H (fun _ => I × Ico (0 : ℝ) 1) _ (dumbbell.opp (flip h))).comp
      (continuous_symm.prodMap continuous_id)))

theorem reflect_reflect (z : dumbbell.surface) : reflect (reflect z) = z := by
  obtain ⟨h, x, y⟩ := z
  have key : ∀ h : Fin 6, dumbbell.opp (flip (dumbbell.opp (flip h))) = h := by decide
  exact congrArg₂ (dumbbell.stripPoint · · y) (key h) (symm_symm x)

/-- The **reflection of the sphere with three punctures** in a line that meets all of them. -/
def reflection : dumbbell.surface ≃ₜ dumbbell.surface where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_reflect
  right_inv := reflect_reflect
  continuous_toFun := continuous_reflect
  continuous_invFun := continuous_reflect

end dumbbell

/-- A space is the complement of the empty set. -/
def complEmptyHomeomorph (X : Type*) [TopologicalSpace X] :
    X ≃ₜ (((∅ : Finset X) : Set X)ᶜ : Set X) :=
  (Homeomorph.Set.univ X).symm.trans (.setCongr (by simp))

end Published5
