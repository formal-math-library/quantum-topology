/-
Adding a vector to the minors of an echelon frame.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.Echelon
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.MinorWedge

/-!
# Adding a vector to the minors of an echelon frame

At the coordinates of the frame and one more coordinate the minor is the residual of the added
vector, so only the space of the frame is lost.

* `HodgeRiemann.mem_echelonSpace_of_minorWedge`
-/

open Finset

noncomputable section

namespace HodgeRiemann

variable {X : Type} {k : ℕ}

/-- Only the space of an echelon frame is lost. -/
theorem mem_echelonSpace_of_minorWedge [DecidableEq X] {K : Finset X} {g : X → X → ℂ}
    (hg : IsEchelon K g) (e : Fin k ≃ K) {w : X → ℂ}
    (h : minorWedge (tupleMinor fun i => g (e i)) w = 0) : w ∈ echelonSpace K g := by
  set M := tupleMinor fun i => g (e i) with hM
  refine LinearMap.mem_ker.2 (funext fun x => ?_)
  have hrange : echelonSpace K g ≤ Submodule.span ℂ (Set.range fun i => g (e i)) :=
    echelonSpace_le fun a ha => Submodule.subset_span ⟨e.symm ⟨a, ha⟩, by simp⟩
  have h1 : minorWedge M (residual K g w) = 0 := by
    rw [← sub_sub_cancel w (residual K g w), map_sub, h, zero_sub, neg_eq_zero]
    refine minorWedge_eq_zero _ (hrange ?_)
    rw [residual_apply, sub_sub_cancel]
    exact hg.sum_mem w
  have h2 := congrFun h1 (Fin.snoc (fun i => (e i : X)) x)
  rw [minorWedge_apply, Fin.sum_univ_castSucc, sum_eq_zero fun j _ => by
    rw [Fin.snoc_castSucc, hg.residual_apply_mem w (e j).2, mul_zero, zero_mul], zero_add] at h2
  have hone : M (fun i => (e i : X)) = 1 := by
    rw [hM, tupleMinor, ← Matrix.det_one (n := Fin k) (R := ℂ)]
    congr 1
    ext i j
    rw [Matrix.of_apply, hg _ (e i).2 _ (e j).2, Pi.single_apply, Matrix.one_apply]
    exact if_congr (Subtype.coe_inj.trans (e.injective.eq_iff.trans eq_comm)) rfl rfl
  simpa [Function.comp_def, hone, ← two_mul, pow_mul] using h2

end HodgeRiemann
