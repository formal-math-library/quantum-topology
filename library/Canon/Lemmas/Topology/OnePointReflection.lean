import Canon.Lemmas.Topology.SphereDegree
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Reflections of one-point compactifications

The reflection of a finite-dimensional real inner product space `V` in a hyperplane extends to a
self-map of `OnePoint V` that is not homotopic to the identity: under stereographic projection from
the pole `(0, 1)` it is the reflection of the unit sphere of `V × ℝ` in a hyperplane through that
pole.
-/

open Metric OnePoint
open scoped RealInnerProductSpace

namespace SphereDegree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The reflection of `OnePoint V` in the hyperplane orthogonal to a nonzero vector is not
homotopic to the identity. -/
theorem not_homotopic_id_onePoint_reflection {v : V} (hv : v ≠ 0) :
    ¬ (ContinuousMap.id (OnePoint V)).Homotopic
      ⟨_, ((ℝ ∙ v)ᗮ.reflection.toHomeomorph.onePointCongr).continuous⟩ := by
  intro h
  let N : WithLp 2 (V × ℝ) := WithLp.toLp 2 (0, 1)
  let v' : WithLp 2 (V × ℝ) := WithLp.toLp 2 (v, 0)
  have hN : ‖N‖ = 1 := by simp [N]
  have hv' : v' ≠ 0 := fun e => hv (by simpa [v'] using congrArg WithLp.fst e)
  have hmem : ∀ w : WithLp 2 (V × ℝ), w ∈ (ℝ ∙ N)ᗮ ↔ w.snd = 0 := fun w => by
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right, N, WithLp.prod_inner_apply]
  let ι : V ≃ₜ ↥(ℝ ∙ N)ᗮ :=
    { toFun := fun a => ⟨WithLp.toLp 2 (a, 0), (hmem _).2 rfl⟩
      invFun := fun w => w.1.fst
      left_inv := fun a => rfl
      right_inv := fun w => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl ((hmem _).1 w.2).symm))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e : OnePoint V ≃ₜ sphere (0 : WithLp 2 (V × ℝ)) 1 :=
    ι.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere hN)
  have e_coe : ∀ a : V, (e a : WithLp 2 (V × ℝ)) =
      (‖a‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • WithLp.toLp 2 (a, (0 : ℝ)) + (‖a‖ ^ 2 - 4) • N) := by
    intro a
    show (stereoInvFun hN (ι a) : WithLp 2 (V × ℝ)) = _
    rw [stereoInvFun_apply]
    show (‖WithLp.toLp 2 (a, (0 : ℝ))‖ ^ 2 + 4)⁻¹ • _ = _
    have hn : ‖WithLp.toLp 2 (a, (0 : ℝ))‖ = ‖a‖ := by simp
    rw [← hn]
    rfl
  have e_infty : (e ∞ : WithLp 2 (V × ℝ)) = N := rfl
  let φ : C(sphere (0 : WithLp 2 (V × ℝ)) 1, sphere (0 : WithLp 2 (V × ℝ)) 1) :=
    ⟨fun z => e (((ℝ ∙ v)ᗮ.reflection.toHomeomorph.onePointCongr) (e.symm z)), by fun_prop⟩
  refine not_homotopic_id_of_eq_reflection hv' φ (fun z => ?_) ?_
  · obtain ⟨x, rfl⟩ := e.surjective z
    show (e _ : WithLp 2 (V × ℝ)) = _
    rw [e.symm_apply_apply]
    have hN' : (ℝ ∙ v')ᗮ.reflection N = N :=
      Submodule.reflection_mem_subspace_eq_self (by
        simp [Submodule.mem_orthogonal_singleton_iff_inner_right, N, v', WithLp.prod_inner_apply])
    induction x using OnePoint.rec with
    | infty =>
      show (e ∞ : WithLp 2 (V × ℝ)) = _
      rw [e_infty, hN']
    | coe a =>
      show (e (OnePoint.some ((ℝ ∙ v)ᗮ.reflection a)) : WithLp 2 (V × ℝ)) = _
      have hl : (ℝ ∙ v')ᗮ.reflection (WithLp.toLp 2 (a, (0 : ℝ))) =
          WithLp.toLp 2 ((ℝ ∙ v)ᗮ.reflection a, (0 : ℝ)) := by
        rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
          Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [v', WithLp.prod_inner_apply]
      rw [e_coe, e_coe, _root_.map_smul, map_add, _root_.map_smul, _root_.map_smul, hl, hN',
        LinearIsometryEquiv.norm_map]
  · obtain ⟨F⟩ := h
    exact ⟨{ toFun := fun x => e (F (x.1, e.symm x.2))
             continuous_toFun := by fun_prop
             map_zero_left := fun z => by simp
             map_one_left := fun z => by simp [φ] }⟩

end SphereDegree
