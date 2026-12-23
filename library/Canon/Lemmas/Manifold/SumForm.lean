/-
Differential forms on a disjoint union.
-/
import Canon.Lemmas.Manifold.CutAlongExact
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Forms on a disjoint union

Smooth forms on two manifolds make a smooth form on their disjoint union, and a form on the union
is determined by its pull-backs to the summands.

## Main results

* `Manifold.exists_sum_form`, `Manifold.sum_form_ext`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] {q : ℕ}

/-- The pull-back to the left summand is the value. -/
theorem pullback_inl_apply (θ : (p : M ⊕ M') → TangentSpace I p [⋀^Fin q]→L[ℝ] ℝ) (x : M)
    (v : Fin q → TangentSpace I x) : pullback I I Sum.inl θ x v = θ (Sum.inl x) v := by
  have h := mfderiv_inl_comp (I := I) (I₂ := I) (M' := M') (id : M → M) x
  rw [mfderiv_id] at h
  rw [pullback_apply]
  exact congrArg (θ (Sum.inl x)) (funext fun i => DFunLike.congr_fun h (v i))

/-- The pull-back to the right summand is the value. -/
theorem pullback_inr_apply (θ : (p : M ⊕ M') → TangentSpace I p [⋀^Fin q]→L[ℝ] ℝ) (x : M')
    (v : Fin q → TangentSpace I x) : pullback I I Sum.inr θ x v = θ (Sum.inr x) v := by
  have h := mfderiv_inr_comp (I := I) (I₂ := I) (M := M) (id : M' → M') x
  rw [mfderiv_id] at h
  rw [pullback_apply]
  exact congrArg (θ (Sum.inr x)) (funext fun i => DFunLike.congr_fun h (v i))

/-- Forms on a disjoint union with equal pull-backs to the summands are equal. -/
theorem sum_form_ext {θ θ' : (p : M ⊕ M') → TangentSpace I p [⋀^Fin q]→L[ℝ] ℝ}
    (hl : pullback I I Sum.inl θ = pullback I I Sum.inl θ')
    (hr : pullback I I Sum.inr θ = pullback I I Sum.inr θ') : θ = θ' := by
  funext p
  ext v
  rcases p with x | x
  · exact (pullback_inl_apply θ x v).symm.trans
      ((congrArg (fun T => (T : E [⋀^Fin q]→L[ℝ] ℝ) v) (congrFun hl x)).trans
        (pullback_inl_apply θ' x v))
  · exact (pullback_inr_apply θ x v).symm.trans
      ((congrArg (fun T => (T : E [⋀^Fin q]→L[ℝ] ℝ) v) (congrFun hr x)).trans
        (pullback_inr_apply θ' x v))

variable [IsManifold I ∞ M] [IsManifold I ∞ M']

/-- Smooth forms on two manifolds make a smooth form on their disjoint union. -/
theorem exists_sum_form {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    {ζ : (x : M') → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hη : IsSmoothForm I η)
    (hζ : IsSmoothForm I ζ) :
    ∃ θ : (p : M ⊕ M') → TangentSpace I p [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm I θ ∧
      pullback I I Sum.inl θ = η ∧ pullback I I Sum.inr θ = ζ := by
  let θ : (p : M ⊕ M') → TangentSpace I p [⋀^Fin q]→L[ℝ] ℝ := fun p => match p with
    | Sum.inl x => (show E [⋀^Fin q]→L[ℝ] ℝ from η x)
    | Sum.inr x => (show E [⋀^Fin q]→L[ℝ] ℝ from ζ x)
  refine ⟨θ, isSmoothForm_of_eventually_eq ?_, funext fun x => ?_, funext fun x => ?_⟩
  · rintro (x | x)
    · let g : M ⊕ M' → M := Sum.elim id fun _ => x
      have hg : ContMDiff I I ∞ g := contMDiff_id.sumElim contMDiff_const
      refine ⟨pullback I I g η, (hη.pullback hg).contDiffWithinAt _, ?_⟩
      filter_upwards [isOpen_range_inl.mem_nhds (mem_range_self x)] with p hp
      obtain ⟨y, rfl⟩ := hp
      ext v
      rw [pullback_apply]
      refine congrArg (η y) (funext fun i => ?_)
      rw [← mfderiv_comp_inl g y, show g ∘ Sum.inl = id from rfl, mfderiv_id]
      rfl
    · let g : M ⊕ M' → M' := Sum.elim (fun _ => x) id
      have hg : ContMDiff I I ∞ g := contMDiff_const.sumElim contMDiff_id
      refine ⟨pullback I I g ζ, (hζ.pullback hg).contDiffWithinAt _, ?_⟩
      filter_upwards [isOpen_range_inr.mem_nhds (mem_range_self x)] with p hp
      obtain ⟨y, rfl⟩ := hp
      ext v
      rw [pullback_apply]
      refine congrArg (ζ y) (funext fun i => ?_)
      rw [← mfderiv_comp_inr g y, show g ∘ Sum.inr = id from rfl, mfderiv_id]
      rfl
  · ext v
    exact pullback_inl_apply θ x v
  · ext v
    exact pullback_inr_apply θ x v

end Manifold
