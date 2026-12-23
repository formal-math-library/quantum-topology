/-
Seifert states and links over diagrams without crossings.
-/
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Links3.SeifertAlgorithm.Window
import Canon.Lemmas.SingularHomology.KnotComplement
import Canon.Published3.SeifertAlgorithm.Picture

/-!
# Diagrams without crossings

A plane diagram without crossings is a family of disjoint simple closed curves.  They are its
Seifert circles, and at any constant heights they form a link over the diagram.

## Main statements

* `Published3.Crossingless.isSeifertState`: the curves are the Seifert circles.
* `Published3.Crossingless.exists_isProjectionOf`: the link at given heights.
-/

namespace Published3.Crossingless

open scoped Manifold ContDiff
open Set Diagram
open Diagram.PlaneDiagram (lift)
open Published3.Window

variable {n : ℕ} {P : PlaneDiagram n} (hP : P.crossings = ∅)

include hP

/-- The curves take each value at one point of the circles only. -/
theorem sameParam {i j : Fin n} {s t : ℝ} (h : P i s = P j t) : SameParam i j s t := by
  by_contra hne
  exact eq_empty_iff_forall_notMem.1 hP _ ⟨i, j, s, t, h, rfl, hne⟩

/-- **The curves of a diagram without crossings are its Seifert circles.** -/
theorem isSeifertState (φ : P.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsSeifertState P φ fun i => range (P i) := by
  have : IsEmpty P.crossings := isEmpty_coe_sort.2 hP
  refine ⟨isEmptyElim, fun x => isEmptyElim x, fun i => ?_, fun i j hij => ?_, rfl, isEmptyElim⟩
  · obtain ⟨γ, h1, h2⟩ := (P.periodic i).exists_circle_map (P.contDiff i).continuous
      fun s t h => (sameParam hP h).2
    exact ⟨γ, γ.continuous, h1, h2⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, h⟩
    exact hij (sameParam hP h).1.symm

/-- **The curves of a diagram without crossings form a link** at any constant heights. -/
theorem exists_isProjectionOf (c : Fin n → ℝ) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      P.IsProjectionOf L ∧ ∀ i t, L i t = lift (P i t) (c i) := by
  have hd : ∀ i, ContDiff ℝ ∞ fun t => lift (P i t) (c i) := fun i => by
    have h := contDiff_euclidean.1 (P.contDiff i)
    refine contDiff_euclidean.2 fun a => ?_
    fin_cases a
    exacts [h 0, h 1, contDiff_const]
  refine ⟨Knot.Link.ofContDiff (fun i t => lift (P i t) (c i)) hd (fun i t => ?_) (fun i t h => ?_)
    fun i j s t h => sameParam hP (lift_inj.1 h).1, ⟨fun i t => (vertProj_lift _ _).symm,
      fun i j s t h hne => absurd (sameParam hP h) hne⟩, fun i t => rfl⟩
  · simp only [P.periodic i t]
  · have e : P i = vertProj ∘ fun t => lift (P i t) (c i) :=
      funext fun t => (vertProj_lift _ _).symm
    refine P.deriv_ne_zero i t ?_
    rw [e, fderiv_comp_deriv t (contDiff_vertProj.differentiable (by simp) _)
      ((hd i).differentiable (by simp) t), h, map_zero]

end Published3.Crossingless
