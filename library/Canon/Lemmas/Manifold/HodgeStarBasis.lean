/-
Lemmas only: the Hodge star by the formula for any orthonormal basis.
-/
import Canon.Lemmas.Manifold.HodgeStarOrthonormal

/-!
# The Hodge star does not depend on the orthonormal basis

The Hodge star is defined by a sum over the tuples of vectors of one orthonormal basis.  Every
orthonormal basis gives the same form.

## Main results

* `Orientation.hodgeStar_apply_eq_sum_orthonormalBasis`: the formula for any orthonormal basis.
-/

open Module

namespace Orientation

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l k : ℕ}

/-- **The Hodge star by any orthonormal basis `e`**: its value on `v` is the sum of
`vol (e_{i₁}, …, e_{iₖ}, v₁, …, vₗ) • α (e_{i₁}, …, e_{iₖ})` over all tuples, divided by `k!`. -/
theorem hodgeStar_apply_eq_sum_orthonormalBasis (o : Orientation ℝ W (Fin n)) (h : l + k = n)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ W) (α : W [⋀^Fin k]→L[ℝ] V)
    (v : Fin l → W) :
    o.hodgeStar l α v = (k.factorial : ℝ)⁻¹ • ∑ f : Fin k → ι,
      o.volumeForm (Fin.append (e ∘ f) v ∘ Fin.cast (h.symm.trans (Nat.add_comm l k))) •
        α (e ∘ f) := by
  subst h
  let F : MultilinearMap ℝ (fun _ : Fin k => W) ℝ :=
    ({ toFun := fun G => G v
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
        MultilinearMap ℝ (fun _ : Fin l => W) ℝ →ₗ[ℝ] ℝ).compMultilinearMap
      (o.volumeForm.toMultilinearMap.domDomCongr
        ((finCongr (Nat.add_comm l k)).trans finSumFinEquiv.symm)).currySum
  have hF (u) : F u = o.volumeForm (Fin.append u v ∘ Fin.cast (Nat.add_comm l k)) := by
    refine congrArg o.volumeForm (funext fun i => ?_)
    obtain ⟨j, rfl⟩ := (finCongr (Nat.add_comm k l)).surjective i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j <;> simp
  rw [show o.hodgeStar l α = (k.factorial : ℝ)⁻¹ • ∑ f : Fin k → Fin (finrank ℝ W),
      ((o.volumeFormL rfl).iteratedCurryLeft (stdOrthonormalBasis ℝ W ∘ f)).smulRight
        (α (stdOrthonormalBasis ℝ W ∘ f)) from dif_pos rfl]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smulRight_apply, iteratedCurryLeft_apply_append]
  have key := (stdOrthonormalBasis ℝ W).sum_smul_comp_eq e F α.toAlternatingMap.toMultilinearMap
  simp only [hF] at key
  exact congrArg _ key

end Orientation
