import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# The Gelfand–Naimark–Segal construction of a bounded symmetric action

A `*`-algebra acting on a vector space with a positive semidefinite sesquilinear form, by
operators that are bounded for the form and with `⟪z u, v⟫ = ⟪u, z⋆ v⟫`, is represented by
bounded operators on the Hilbert space completion of the space.

## Main results

* `exists_starAlgHom_of_action`: the representation on the completion, with the dense linear
  map from the space intertwining the action.
-/

open scoped InnerProductSpace

universe u

/-- A `*`-algebra `C` acting on a space `V` with a positive semidefinite form `c`, symmetrically
and by bounded operators, is represented on a Hilbert space `K` into which `V` maps linearly
with dense range, isometrically for `c`, and so that the action becomes the representation. -/
theorem exists_starAlgHom_of_action {C : Type u} [Ring C] [StarRing C] [Algebra ℂ C]
    [StarModule ℂ C] {V : Type u} [AddCommGroup V] [Module ℂ V]
    (c : PreInnerProductSpace.Core ℂ V) (act : C →ₐ[ℂ] Module.End ℂ V)
    (hstar : ∀ z u v, c.inner (act z u) v = c.inner u (act (star z) v))
    (hbound : ∀ z, ∃ r : ℝ, ∀ v, (c.inner (act z v) (act z v)).re ≤ r * (c.inner v v).re) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (π : C →⋆ₐ[ℂ] (K →L[ℂ] K)) (vec : V →ₗ[ℂ] K),
      DenseRange vec ∧ (∀ u v, ⟪vec u, vec v⟫_ℂ = c.inner u v) ∧
        ∀ z v, π z (vec v) = vec (act z v) := by
  let : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (c := c)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore c
  have hnorm : ∀ v : V, ‖v‖ = Real.sqrt (c.inner v v).re := fun v => rfl
  have hb : ∀ z, ∃ r : ℝ, ∀ v : V, ‖act z v‖ ≤ r * ‖v‖ := by
    intro z
    obtain ⟨r, hr⟩ := hbound z
    refine ⟨Real.sqrt (max r 0), fun v => ?_⟩
    rw [hnorm, hnorm, ← Real.sqrt_mul (le_max_right _ _)]
    refine Real.sqrt_le_sqrt ((hr v).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (c.re_inner_nonneg v)
  let K := UniformSpace.Completion V
  let vec : V →ₗ[ℂ] K := (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := V)).toLinearMap
  let rep : C → (K →L[ℂ] K) := fun z => ((act z).mkContinuousOfExistsBound (hb z)).completion
  have hvec : ∀ v : V, vec v = (v : K) := fun v => rfl
  have hdense : DenseRange vec := UniformSpace.Completion.denseRange_coe
  have hinner : ∀ u v : V, ⟪vec u, vec v⟫_ℂ = c.inner u v := fun u v =>
    UniformSpace.Completion.inner_coe u v
  have hrep : ∀ z v, rep z (vec v) = vec (act z v) := fun z v =>
    ContinuousLinearMap.completion_apply_coe _ _
  have hext : ∀ {S T : K →L[ℂ] K}, (∀ v : V, S (vec v) = T (vec v)) → S = T := by
    intro S T h
    ext ξ
    exact hdense.induction_on ξ (isClosed_eq S.continuous T.continuous) h
  have hmul : ∀ a b, rep (a * b) = rep a * rep b := fun a b => hext fun v => by
    rw [mul_apply_eq_comp, hrep, hrep, hrep, map_mul, Module.End.mul_apply]
  have hone : rep 1 = 1 := hext fun v => by
    rw [hrep, map_one, Module.End.one_apply, one_apply_eq_self]
  have hadd : ∀ a b, rep (a + b) = rep a + rep b := fun a b => hext fun v => by
    rw [add_apply, hrep, hrep, hrep, map_add, LinearMap.add_apply, map_add]
  have hsmul : ∀ (t : ℂ) a, rep (t • a) = t • rep a := fun t a => hext fun v => by
    rw [smul_apply, hrep, hrep, map_smul, LinearMap.smul_apply, map_smul]
  have hstar' : ∀ a, rep (star a) = star (rep a) := by
    intro a
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro ξ η
    refine hdense.induction_on₂ (p := fun ξ η => ⟪rep (star a) ξ, η⟫_ℂ = ⟪ξ, rep a η⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun u v => ?_) ξ η
    rw [hrep, hrep, hinner, hinner, hstar, star_star]
  refine ⟨K, inferInstance, inferInstance, inferInstance,
    { toFun := rep
      map_one' := hone
      map_mul' := hmul
      map_zero' := by
        have h := hsmul 0 0
        rwa [zero_smul, zero_smul] at h
      map_add' := hadd
      commutes' := fun t => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hsmul, hone]
      map_star' := hstar' }, vec, hdense, hinner, hrep⟩
