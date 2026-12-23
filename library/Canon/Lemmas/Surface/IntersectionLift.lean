/-
A lower bound for the geometric intersection number from a map to the circle.
-/
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.GenusTwoHumphries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A loop that cannot be moved off a set

If a map to the circle has a real lift off the set `β` and is essential along the loop `γ`, then
no isotopy moves `γ` off `β`, so their geometric intersection number is at least one.  On the
surface of genus two this gives the value one for a hole and a section crossing it.

## Main results

* `Surface.one_le_geometricIntersection_of_lift`: the criterion.
* `Surface.GenusTwo.geometricIntersection_holeLoop_axisSection`: the boundary circle of the left
  hole and the left section of the plane `y = 0` have intersection number one.
-/

open Topology Set

noncomputable section

namespace Surface

/-- If the map `r` to the circle lifts to the real line off `β` and is not null-homotopic along
the loop `γ`, the intersection number of the image of `γ` with `β` is at least one. -/
theorem one_le_geometricIntersection_of_lift {X : Type*} [TopologicalSpace X] (γ : C(Circle, X))
    (β : Set X) (r : C(X, Circle)) (hγ : ¬ (r.comp γ).Nullhomotopic)
    (θ : C((βᶜ : Set X), ℝ)) (hθ : ∀ x, Circle.exp (θ x) = r x.1) :
    1 ≤ geometricIntersection (range γ) β := by
  by_contra hlt
  have h0 : geometricIntersection (range γ) β = 0 := Order.lt_one_iff.1 (not_le.1 hlt)
  obtain ⟨β', hβ', hcard⟩ := exists_isotopic_encard_inter_eq (range γ) β
  rw [h0, Set.encard_eq_zero, ← Set.disjoint_iff_inter_eq_empty] at hcard
  obtain ⟨k, kc, k0, -, k1⟩ := hβ'.symm
  have hmem : ∀ z, k 1 (γ z) ∈ (βᶜ : Set X) := fun z hz => by
    rw [← k1] at hz
    obtain ⟨y, hy, e⟩ := hz
    exact Set.disjoint_left.1 hcard (mem_range_self z) ((k 1).injective e ▸ hy)
  let γ' : C(Circle, (βᶜ : Set X)) :=
    ⟨fun z => ⟨k 1 (γ z), hmem z⟩,
      ((k 1).continuous.comp γ.continuous).subtype_mk _⟩
  let δ : C(Circle, Circle) := ⟨fun z => r (k 1 (γ z)),
    r.continuous.comp ((k 1).continuous.comp γ.continuous)⟩
  have hmove : (r.comp γ).Homotopic δ :=
    ⟨{ toFun := fun p => r (k p.1 (γ p.2))
       continuous_toFun := r.continuous.comp
         (kc.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd)))
       map_zero_left := fun z => by simp [k0]
       map_one_left := fun z => rfl }⟩
  have hshrink : δ.Homotopic (ContinuousMap.const Circle (Circle.exp 0)) :=
    ⟨{ toFun := fun p => Circle.exp ((1 - (p.1 : ℝ)) * θ (γ' p.2))
       continuous_toFun := by fun_prop
       map_zero_left := fun z => by simp [hθ, γ', δ]
       map_one_left := fun z => by simp }⟩
  exact hγ ⟨_, hmove.trans hshrink⟩

/-- Sets that cross once have intersection number at most one. -/
theorem geometricIntersection_le_one_of_crossOnce {X : Type*} [TopologicalSpace X] {a b : Set X}
    (h : CrossOnce a b) : geometricIntersection a b ≤ 1 :=
  (geometricIntersection_le_encard_inter_self a b).trans h.encard_inter.le

namespace GenusTwo

/-- The left hole and the left section of the plane `y = 0` have intersection number one. -/
theorem geometricIntersection_holeLoop_axisSection :
    geometricIntersection (range (holeLoop 2 0)) (axisSection (-1) (-2 / 3)) = 1 := by
  refine le_antisymm (geometricIntersection_le_one_of_crossOnce
    (crossOnce_hole_axisSection (σ := -1) (by norm_num)
      (fun r h1 h2 => ⟨by linarith, by linarith⟩) (by norm_num))) ?_
  have hslit : ∀ x : ((axisSection (-1) (-2 / 3))ᶜ : Set (standard 2)),
      holeVector 2 0 x.1 ∈ Complex.slitPlane := by
    rintro ⟨q, hq⟩
    by_contra h
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    have hre : (q : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 2 ≤ 0 := by
      simpa [holeVector, holeCentre_zero, neg_div] using h.1
    have hy : (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by simpa [holeVector] using h.2
    obtain ⟨b1, b2, -⟩ := sheet_bounds q
    rw [hy] at b1 b2
    exact hq ⟨hy, by nlinarith, by nlinarith⟩
  have hid : (holeAngle 2 0).comp (holeLoop 2 0) = ContinuousMap.id Circle :=
    ContinuousMap.ext fun z => holeAngle_holeLoop 2 0 z
  refine one_le_geometricIntersection_of_lift (holeLoop 2 0) _ (holeAngle 2 0)
    (hid ▸ Circle.not_nullhomotopic_id)
    ⟨fun x => Complex.arg (holeVector 2 0 x.1), continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp
        (f := fun y : ((axisSection (-1) (-2 / 3))ᶜ : Set (standard 2)) => holeVector 2 0 y.1)
        (Complex.continuousAt_arg (hslit x))
        ((continuous_holeVector 2 0).comp continuous_subtype_val).continuousAt⟩ fun x => ?_
  exact exp_arg (holeVector_ne_zero 2 0 x.1)

end GenusTwo

end Surface
