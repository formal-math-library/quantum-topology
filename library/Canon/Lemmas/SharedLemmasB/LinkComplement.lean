import Canon.Knot.Complement
import Canon.Lemmas.Port.Notions.Knot.Link.Basic
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Links in Euclidean space with period one and with period `2π`

A `Port.Link` is a link in `ℝ³` whose components have period one and which carries the number of
its components; a `Knot.Link` in `ℝ³` has components of period `2π` and the number of components
as a parameter. Rescaling the parameter is a bijection from the first links to the second, for all
numbers of components together, and it keeps the complement.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB.LinkComplement

open Real

/-- The links with period one in `ℝ³` are the links with period `2π`: the parameter is rescaled. -/
noncomputable def linkEquiv :
    Port.Link ≃ Σ n : ℕ,
      Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n where
  toFun L :=
    { fst := L.numComponents
      snd :=
        { toFun i t := L.curve i ((2 * π)⁻¹ * t)
          contMDiff' i :=
            contMDiff_iff_contDiff.2 ((L.smooth i).comp (contDiff_const.mul contDiff_id))
          periodic' i t := by
            beta_reduce
            rw [mul_add, inv_mul_cancel₀ two_pi_pos.ne', L.periodic i]
          mfderiv_ne_zero' i t h := by
            rw [mfderiv_eq_fderiv] at h
            have hd : deriv (L.curve i <| (2 * π)⁻¹ * ·) t = 0 := by
              rw [← fderiv_apply_one_eq_deriv, h]
              rfl
            rw [deriv_comp_mul_left] at hd
            exact smul_ne_zero (inv_ne_zero two_pi_pos.ne') (L.deriv_ne_zero i _) hd
          injective' i j s t h := by
            obtain ⟨hij, k, hk⟩ := L.eq_imp i j _ _ h
            refine ⟨hij, -k, ?_⟩
            field_simp at hk
            push_cast
            linarith } }
  invFun L :=
    { numComponents := L.1
      curve i t := L.2 i (2 * π * t)
      smooth i := (contMDiff_iff_contDiff.1 (L.2.contMDiff i)).comp
        (contDiff_const.mul contDiff_id)
      periodic i t := by
        beta_reduce
        rw [mul_add, mul_one, L.2.periodic i]
      deriv_ne_zero i t h := by
        rw [deriv_comp_mul_left] at h
        refine L.2.mfderiv_ne_zero i (2 * π * t) ?_
        rw [mfderiv_eq_fderiv]
        refine ContinuousLinearMap.ext_ring ?_
        exact fderiv_apply_one_eq_deriv.trans
          ((smul_eq_zero.1 h).resolve_left two_pi_pos.ne')
      eq_imp i j s t h := by
        obtain ⟨hij, k, hk⟩ := L.2.injective h
        refine ⟨hij, -k, ?_⟩
        have h2 : 2 * π * (s - t - k) = 0 := by linarith
        have h3 := (mul_eq_zero.1 h2).resolve_left two_pi_pos.ne'
        push_cast
        linarith }
  left_inv L := by
    have h (t : ℝ) : (2 * π)⁻¹ * (2 * π * t) = t := inv_mul_cancel_left₀ two_pi_pos.ne' t
    simp only [h]
  right_inv L := by
    have h (t : ℝ) : 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ two_pi_pos.ne' t
    exact Sigma.ext rfl (heq_of_eq (Knot.Link.ext fun i t => congrArg (L.2 i) (h t)))

/-- The complement of a link with period one is the complement of the link with period `2π`. -/
theorem coe_complement_linkEquiv (L : Port.Link) :
    ((linkEquiv L).2.complement : Set (EuclideanSpace ℝ (Fin 3))) = L.complement := by
  refine congrArg compl (Set.iUnion_congr fun i => ?_)
  exact (mul_left_surjective₀ (inv_ne_zero two_pi_pos.ne')).range_comp (L.curve i)

end SharedLemmasB.LinkComplement
