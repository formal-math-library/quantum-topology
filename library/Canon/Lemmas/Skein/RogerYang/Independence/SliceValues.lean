/-
The skein algebra at `-1` of a punctured surface as functions on representations.
-/
import Canon.Lemmas.CharacterVariety.SurfaceTypeReduced
import Canon.Lemmas.Skein.CharacterRing.SurfaceAssembly
import Canon.Lemmas.Skein.CurveClassProduct
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer

/-!
# The skein algebra at `-1` on representations

For a surface of finite type without boundary the skein algebra at `A = -1` is the ring of
invariant regular functions on the representations of the fundamental group in `SL(2, ℂ)`; a
multicurve takes at a representation the product over its components of minus the traces.

## Main results

* `Skein.RogerYang.exists_algEquiv_invariantRing`: the isomorphism with these values.
-/

open scoped Manifold ContDiff
open CharacterVariety Matrix Set Function

noncomputable section

namespace Skein.RogerYang

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [ConnectedSpace F]

/-- **The skein algebra at `-1` as functions on representations.** -/
theorem exists_algEquiv_invariantRing (o : Manifold.Orientation (𝓡∂ 2) F) {g p : ℕ}
    (hS : Surface.IsOfType F g 0 p) (x₀ : F) :
    ∃ ψ : SkeinModule (thickenedOrientation o) ℂ (-1) ≃ₐ[ℂ]
        invariantRing (FundamentalGroup F x₀),
      ∀ (n : ℕ) (γ : Fin n → C(Circle, F)), (∀ i, Injective (γ i)) →
        (∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γ i (Circle.exp t)) →
        (∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ i (Circle.exp t)) t ≠ 0) →
        Pairwise (Disjoint on fun i => range (γ i)) →
        ∀ w : Fin n → FundamentalGroup F x₀,
          (∀ i, FundamentalGroup.RepresentsLoop (w i) (γ i)) →
          ∀ r : FundamentalGroup F x₀ →* SpecialLinearGroup (Fin 2) ℂ,
            evalAlgHom r (ψ (curveClass o ℂ (-1) (⋃ i, range (γ i)))) =
              ∏ i, -(r (w i) : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨hfg, hred⟩ := hS.fundamentalGroup_fg_and_isReduced x₀
  obtain ⟨e, he⟩ := KCF.exists_algEquiv_groupSkeinAlgebra hE o x₀
  obtain ⟨φ, hφ⟩ :=
    GroupSkeinAlgebra.exists_algEquiv_invariantRing_of_isReduced (FundamentalGroup F x₀)
  refine ⟨e.trans φ, fun n γ hinj hsm himm hdisj w hw r => ?_⟩
  have hint : ∀ i z, (𝓡∂ 2).IsInteriorPoint (γ i z) := fun i z => hS.isInteriorPoint _ _
  -- the components
  have hone : ∀ i, evalAlgHom r ((e.trans φ) (curveClass o ℂ (-1) (range (γ i)))) =
      -(r (w i) : Matrix (Fin 2) (Fin 2) ℂ).trace := fun i => by
    change evalAlgHom r (φ (e (curveClass o ℂ (-1) (range (γ i))))) = _
    rw [he (γ i) (hinj i) (hsm i) (himm i) (hint i) (w i) (hw i), map_neg, map_neg, evalAlgHom_apply,
      hφ]
    rfl
  -- their product
  let c : Fin n → ℝ → F := fun i t => γ i (Circle.exp (2 * Real.pi * t))
  have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => 2 * Real.pi * t :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hc : ∀ i, range (c i) = range (γ i) := fun i => by
    refine Set.Subset.antisymm (range_subset_iff.2 fun t => mem_range_self _) ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨(z : ℂ).arg / (2 * Real.pi), by
      show γ i _ = _
      rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
  have hprod := curveClass_iUnion_range o ℂ (-1) (γ := c) (fun i => (hsm i).comp hlin)
    (fun i t => congrArg (γ i) (show Circle.exp (2 * Real.pi * (t + 1)) = _ by
      rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]))
    (fun i t h => himm i (2 * Real.pi * t) ?_) (fun i j t t' h => ?_) (fun i t => hint i _)
  · simp only [hc] at hprod
    rw [hprod, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, List.prod_ofFn]
    exact Finset.prod_congr rfl fun i _ => hone i
  · have hd := mfderiv_comp t ((hsm i).mdifferentiableAt (by simp) (x := 2 * Real.pi * t))
      (hlin.mdifferentiableAt (by simp))
    rw [show c i = (fun t : ℝ => γ i (Circle.exp t)) ∘ fun t : ℝ => 2 * Real.pi * t from rfl,
      hd] at h
    have hd' : HasFDerivAt (fun t : ℝ => 2 * Real.pi * t)
        ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) t :=
      (hasFDerivAt_id t).const_mul (2 * Real.pi)
    refine ContinuousLinearMap.ext fun v : ℝ => ?_
    have := DFunLike.congr_fun h ((2 * Real.pi)⁻¹ * v : ℝ)
    rw [mfderiv_eq_fderiv, hd'.fderiv] at this
    have e2 : ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) ((2 * Real.pi)⁻¹ * v) = v := by
      change 2 * Real.pi * ((2 * Real.pi)⁻¹ * v) = v
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ i (Circle.exp t)) (2 * Real.pi * t))
      e2).symm.trans this
  · obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hdisj hij) (mem_range_self _)
        (h.symm ▸ mem_range_self (f := γ j) (Circle.exp (2 * Real.pi * t')) :
          c i t ∈ range (γ j))
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hinj i h)
    exact ⟨rfl, -k, mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) (by
      push_cast
      linear_combination -hk)⟩

end Skein.RogerYang
