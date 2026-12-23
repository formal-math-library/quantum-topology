/-
Exits from the halves of circles stay exits when the circles are moved off their arcs.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Exits

/-!
# Exits of moved circles

An exit from a half of an arc of a circle begins beside this arc and meets the circles on their arcs
only.  So it stays an exit when the circles are moved and their arcs are fixed.

## Main results

* `RefinedNotions.OpenBookClass.IsExit.of_eqOn`: the exit of the moved circles.
-/

open Set Filter HeegaardFloer FloerAnalysis
open scoped Real Topology

namespace RefinedNotions.OpenBookClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {R : Type*} [LinearOrder R] {d : ℕ}
  {a b b' : Fin d → Circle → S} {t : Fin d → ℝ} {P : Fin d → Set ℝ} {r : Fin d → SignType → R}
  {w : S} {j : Fin d} {s : SignType} {C : Set S}

/-- **Exits stay exits** when the circles are moved and their arcs are fixed. -/
theorem IsExit.of_eqOn (h : IsExit a b t P r w j s C)
    (hb : ∀ l, ∀ θ ∈ P l, b' l (Circle.exp θ) = b l (Circle.exp θ)) (ht : t j ∈ P j)
    (hP : IsOpen (P j))
    (hPa : ∀ θ ∈ closure (P j), θ ∉ P j → ∃ i, b j (Circle.exp θ) ∈ range (a i)) :
    IsExit a b' t P r w j s C := by
  refine ⟨h.isPreconnected, h.mem, h.notMem, ?_, fun l θ hθ hC => h.lt_rank l θ hθ (hb l θ hθ ▸ hC)⟩
  obtain ⟨e, he, hoff, hC⟩ := h.exists_start
  have hsub : uIcc (t j) e ⊆ P j :=
    isPreconnected_uIcc.subset_of_closure_inter_subset hP ⟨t j, left_mem_uIcc, ht⟩ fun θ hθ => by
      by_contra hn
      obtain ⟨i, hi⟩ := hPa θ hθ.1 hn
      exact hoff θ hθ.2 (fun h0 => hn (h0 ▸ ht)) i hi
  refine ⟨e, he, fun θ hθ hne i => hb j θ (hsub hθ) ▸ hoff θ hθ hne i, ?_⟩
  have hv : velocity (b' j) (Circle.exp e) = velocity (b j) (Circle.exp e) := by
    refine EventuallyEq.deriv_eq ?_
    have h0 : Tendsto (fun θ => e + θ) (𝓝 (0 : ℝ)) (𝓝 e) :=
      (by fun_prop : Continuous fun θ : ℝ => e + θ).tendsto' 0 e (add_zero e)
    filter_upwards [h0.eventually (hP.mem_nhds (hsub right_mem_uIcc))] with θ hθ
    rw [← Circle.exp_add, hb j _ hθ, hb j e (hsub right_mem_uIcc)]
  have hs : ∀ δ, sidePoint (b' j) e δ = sidePoint (b j) e δ := fun δ => by
    rw [sidePoint, sidePoint, hv, hb j e (hsub right_mem_uIcc)]
  simpa only [hs] using hC

end RefinedNotions.OpenBookClass
