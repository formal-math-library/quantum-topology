/-
Part of the Canon library: a singular knot with one double point between the left trefoil and
the trivial knot.
-/
import Canon.Lemmas.Vassiliev.TrefoilUnfolding

/-!
# A singular knot between the left trefoil and the trivial knot

The family `Vassiliev.trefoilUnfolding` unfolds a singular knot with two double points. Its
member at the parameter `(-1, 0)`, in which the first double point has become a negative
crossing, is a singular knot with one double point, `Vassiliev.trefoilCrossingSingular`. The
two members of its positive resolution are a trivial knot, at the positive crossing, and the
left trefoil, at the negative crossing
(`Vassiliev.isPositiveResolution_trefoilCrossingResolution`).
-/

open scoped Manifold ContDiff

noncomputable section

namespace Vassiliev

open Knot Knot.MarkedSingularLink

/-- The parameter `(-1, 0)` of the family has a vanishing coordinate in the second place
only. -/
theorem trefoilCrossingCentre_eq_zero_iff (j : Fin 2) :
    (![(-1 : ℝ), 0] : Fin 2 → ℝ) j = 0 ↔ j ∈ Set.range fun _ : Fin 1 => (1 : Fin 2) := by
  fin_cases j <;> simp

/-- The singular knot with one double point that is the member of the family
`trefoilUnfolding` at the parameter `(-1, 0)`: the singular knot `trefoilUnfoldSingular` with
its first double point replaced by a negative crossing. -/
def trefoilCrossingSingular :
    MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 1 :=
  isUnfolding_trefoilUnfolding.face (e := fun _ : Fin 1 => (1 : Fin 2))
    (fun _ _ _ => Subsingleton.elim _ _) trefoilCrossingCentre_eq_zero_iff

/-- The two knots at the parameters `(-1, 1)` and `(-1, -1)` of the family, named `true` and
`false`. -/
def trefoilCrossingResolution (ε : Fin 1 → Bool) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  trefoilUnfoldResolution ![false, ε 0]

/-- The two knots form a positive resolution of the singular knot with one double point. -/
theorem isPositiveResolution_trefoilCrossingResolution :
    trefoilCrossingSingular.IsPositiveResolution trefoilCrossingResolution := by
  have he : Function.Injective fun _ : Fin 1 => (1 : Fin 2) :=
    fun _ _ _ => Subsingleton.elim _ _
  refine ⟨_, isUnfolding_trefoilUnfolding.isUnfolding_face he trefoilCrossingCentre_eq_zero_iff,
    fun w l hl => ?_, fun ε i t => ?_⟩
  · have hu : Function.extend (fun _ : Fin 1 => (1 : Fin 2)) w ![(-1 : ℝ), 0] 1 = 0 := by
      rw [show (1 : Fin 2) = (fun _ : Fin 1 => (1 : Fin 2)) l from rfl, he.extend_apply]
      exact hl
    have h := tripleProduct_trefoilUnfolding_wall
      (Function.extend (fun _ : Fin 1 => (1 : Fin 2)) w ![(-1 : ℝ), 0]) 1 hu
    simp only [velocity_eq_deriv]
    have hb : ∀ b, trefoilCrossingSingular.branch l b = trefoilUnfoldBranch 1 b := fun b => rfl
    rw [hb true, hb false]
    have hupd : ∀ s : ℝ, Function.extend (fun _ : Fin 1 => (1 : Fin 2)) (Function.update w l s)
        ![(-1 : ℝ), 0] = Function.update
          (Function.extend (fun _ : Fin 1 => (1 : Fin 2)) w ![(-1 : ℝ), 0]) 1 s :=
      fun s => he.extend_update w _ l s
    simp only [hupd]
    rw [h]
    norm_num
  · show trefoilUnfoldResolution ![false, ε 0] i t = trefoilUnfolding
      (Function.extend (fun _ : Fin 1 => (1 : Fin 2)) (fun j => if ε j then (1 : ℝ) else -1)
        ![(-1 : ℝ), 0]) i t
    rw [trefoilUnfoldResolution_apply, trefoilUnfolding_apply]
    have h0 : Function.extend (fun _ : Fin 1 => (1 : Fin 2))
        (fun j => if ε j then (1 : ℝ) else -1) ![(-1 : ℝ), 0] 0 = -1 := by
      rw [Function.extend_apply' _ _ _ (by simp)]
      rfl
    have h1 : Function.extend (fun _ : Fin 1 => (1 : Fin 2))
        (fun j => if ε j then (1 : ℝ) else -1) ![(-1 : ℝ), 0] 1 = if ε 0 then 1 else -1 := by
      rw [show (1 : Fin 2) = (fun _ : Fin 1 => (1 : Fin 2)) 0 from rfl, he.extend_apply]
    rw [h0, h1]
    simp

/-- The member of the resolution at the positive crossing is a trivial knot. -/
theorem trefoilCrossingResolution_true_isotopic :
    (trefoilCrossingResolution fun _ => true).IsotopicB unknot :=
  trefoilUnfoldResolution_false_true_isotopic

/-- The member of the resolution at the negative crossing is the left trefoil. -/
theorem trefoilCrossingResolution_false :
    trefoilCrossingResolution (fun _ => false) = leftTrefoil :=
  trefoilUnfoldResolution_false_false

end Vassiliev
