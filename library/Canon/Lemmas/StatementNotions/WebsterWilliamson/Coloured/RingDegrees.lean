import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Grading
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.RingPiece
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebClasses

/-!
# Degrees of the classes of an open web

The isomorphism from the ring of an open web to its cohomology preserves the degree, if the unit
class has degree zero.

## Main results

* `WebsterWilliamson.QuotientStack.FlagTheory.Grading.ringEquiv_mem`: the degrees.
-/

open CategoryTheory MvPolynomial Soergel

noncomputable section

universe w

namespace WebsterWilliamson.QuotientStack.FlagTheory.Grading

variable {k R : Type} [CommRing k] [CommRing R] {T : FlagTheory.{w} k R} (G : T.Grading)
  {S S' : QuotientStack k}

theorem mem_of_pull_mem {φ : Map S S'} {hφ : φ.IsSmooth} (h : Function.Injective (T.pull hφ))
    {p : ℤ} {x : T.H S'} (hx : T.pull hφ x ∈ G.piece S p) : x ∈ G.piece S' p := by
  have : G.proj S' p x = x := h (by rw [← G.proj_pull, proj_of_mem hx])
  exact this ▸ G.proj_mem p x

theorem eval_mem {κ : Type} [Fintype κ] (χ : κ → Character S) {f : MvPolynomial κ R} {d : ℤ}
    (hf : IsWeightedHomogeneous (fun _ ↦ (2 : ℤ)) f d) {p : ℤ} {x : T.H S}
    (hx : x ∈ G.piece S p) : T.eval χ f x ∈ G.piece S (p + d) := by
  rw [f.as_sum, map_sum, LinearMap.sum_apply]
  refine sum_mem fun e he ↦ ?_
  have hd : 2 * ∑ i, (e i : ℤ) = d := by
    rw [← hf (mem_support_iff.1 he), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), ← smul_eq_C_mul, map_smul,
    LinearMap.smul_apply, ← hd]
  exact Submodule.smul_mem _ _ (G.eval_monomial_mem χ e hx)

variable {N : ℕ} {W : Web N} [Finite W.Vertex] [Fintype W.Edge] [IsDomain R] {u : T.UnitClass}

/-- The isomorphism from the ring of an open web to its cohomology preserves the degree. -/
theorem ringEquiv_mem (hu : ∀ S, u.one S ∈ G.piece S 0) (hW : W.IsOpen) {p : ℤ} {x : W.ring R}
    (hx : x ∈ W.ringPiece R p) : u.ringEquiv hW x ∈ G.piece (W.stack k) p := by
  obtain ⟨f, hf, rfl⟩ := hx
  refine G.mem_of_pull_mem (T.injective_pull W.isFlag_fromFlags) ?_
  refine (u.pull_symmetricClass W f).symm ▸ ?_
  exact zero_add p ▸ G.eval_mem _ hf (hu _)

end WebsterWilliamson.QuotientStack.FlagTheory.Grading
