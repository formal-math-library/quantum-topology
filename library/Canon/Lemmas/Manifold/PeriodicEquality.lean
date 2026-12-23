import Canon.Lemmas.Manifold.FlatTorus

/-!
# Periodic functions take one value at each point of the torus

* `Manifold.FlatTorus.eq_of_proj_eq_of_forall_add_single`: a function on `ℝᵈ` that is periodic of
  period one in each coordinate takes the same value at two points with the same image in the torus.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FlatTorus

variable {d : ℕ}

/-- A function on `ℝᵈ` that is periodic of period one in each coordinate takes the same value
at two points with the same image in the torus. -/
theorem eq_of_proj_eq_of_forall_add_single {α : Type*} {g : EuclideanSpace ℝ (Fin d) → α}
    (hg : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      g (x + EuclideanSpace.single i (1 : ℝ)) = g x)
    {x y : EuclideanSpace ℝ (Fin d)} (h : proj x = proj y) : g x = g y := by
  let P : AddSubgroup (EuclideanSpace ℝ (Fin d)) :=
    { carrier := {v | ∀ x, g (x + v) = g x}
      add_mem' := fun {a b} ha hb x => by rw [← add_assoc, hb, ha]
      zero_mem' := fun x => by rw [add_zero]
      neg_mem' := fun {a} ha x => by
        have := ha (x + -a)
        rw [add_assoc, neg_add_cancel, add_zero] at this
        exact this.symm }
  have hmem : y - x ∈ P := by
    choose n hn using proj_eq_proj_iff.mp h
    have hsum : y - x = ∑ i, n i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp only [PiLp.sub_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, PiLp.single_apply]
      rw [Finset.sum_eq_single j (fun i _ hij => by simp [Ne.symm hij]) (by simp)]
      simp [hn j]
    rw [hsum]
    exact P.sum_mem fun i _ => P.zsmul_mem (hg i) (n i)
  have := hmem x
  rw [add_sub_cancel] at this
  exact this.symm

end Manifold.FlatTorus

end
