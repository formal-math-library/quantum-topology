import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

/-!
# Modules over algebras with matrix units

Let `U` be a free module with a finite basis and `j : End U →ₐ A`. A module `M` over `A` is
`U ⊗ N`, where `N` is the space of maps `f : U → M` with `f (e u) = j e • f u`: every `m` is
`∑ i, f i (b i)` for exactly one such family (`PComplex.exists_sum_eval`,
`PComplex.eq_zero_of_sum_eval`). With differentials on `U` and `M` for which `j` is compatible,
`f ↦ dM f - f dU` preserves these maps (`PComplex.commutator_equivariant`), and when the rank of
`U` is invertible they are a direct summand of all linear maps, compatibly with the differentials
(`PComplex.averageHom`). This is the Morita argument for `p`-DG matrix algebras.
-/

open Module

namespace PComplex

variable {k U A M ι : Type*} [CommRing k] [AddCommGroup U] [Module k U] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [SMulCommClass A k M]
  [Fintype ι] (j : Module.End k U →ₐ[k] A) (b : Basis ι k U)

/-- The map `f ↦ (u ↦ c ∑ i, j (E u i) • f (b i))`, with `E u i` the rank one endomorphism
`v ↦ (coordinate i of v) u`; for `c` inverse to the rank it projects onto the equivariant maps. -/
noncomputable def averageHom (c : k) : (U →ₗ[k] M) →ₗ[k] (U →ₗ[k] M) where
  toFun f :=
    { toFun := fun u => c • ∑ i, j ((b.coord i).smulRight u) • f (b i)
      map_add' := fun u v => by
        have h : ∀ i, (b.coord i).smulRight (u + v) =
            (b.coord i).smulRight u + (b.coord i).smulRight v :=
          fun i => LinearMap.ext fun w => smul_add _ _ _
        simp [h, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        have h : ∀ i, (b.coord i).smulRight (r • u) = r • (b.coord i).smulRight u :=
          fun i => LinearMap.ext fun w => smul_comm _ _ _
        simp [h, smul_assoc, ← Finset.smul_sum, smul_comm c r] }
  map_add' f g := LinearMap.ext fun u => by simp [Finset.sum_add_distrib]
  map_smul' r f := LinearMap.ext fun u => by
    simp [smul_comm (_ : A) r, ← Finset.smul_sum, smul_comm c r]

/-- The average is `c` times the sum over the basis of the matrix units applied to the values. -/
@[simp] theorem averageHom_apply (c : k) (f : U →ₗ[k] M) (u : U) :
    averageHom j b c f u = c • ∑ i, j ((b.coord i).smulRight u) • f (b i) := rfl

/-- An averaged map is equivariant. -/
theorem averageHom_equivariant (c : k) (f : U →ₗ[k] M) (e : Module.End k U) (u : U) :
    averageHom j b c f (e u) = j e • averageHom j b c f u := by
  simp only [averageHom_apply]
  rw [smul_comm (j e) c, Finset.smul_sum (r := j e)]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← mul_smul, ← map_mul]
  exact congrArg (fun a => j a • f (b i)) (LinearMap.ext fun v => by simp)

/-- With `c` inverse to the rank, averaging fixes equivariant maps. -/
theorem averageHom_eq_self {c : k} (hc : c * (Fintype.card ι : k) = 1) {f : U →ₗ[k] M}
    (hf : ∀ e u, f (e u) = j e • f u) : averageHom j b c f = f := by
  classical
  refine LinearMap.ext fun u => ?_
  simp only [averageHom_apply, ← hf, LinearMap.smulRight_apply, Basis.coord_apply,
    Basis.repr_self, Finsupp.single_eq_same, one_smul, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, hc, one_smul]

/-- Averaging commutes with composition with `A`-linear maps. -/
theorem averageHom_comp {M' : Type*} [AddCommGroup M'] [Module k M'] [Module A M']
    [IsScalarTower k A M'] [SMulCommClass A k M'] (c : k) {g : M →ₗ[k] M'}
    (hg : ∀ (a : A) m, g (a • m) = a • g m) (f : U →ₗ[k] M) :
    averageHom j b c (g.comp f) = g.comp (averageHom j b c f) := by
  refine LinearMap.ext fun u => ?_
  simp [hg]

section Differential

variable {dU : Module.End k U} {dM : M →ₗ[k] M}
  (hd : ∀ (e : Module.End k U) (m : M),
    dM (j e • m) = j (dU * e - e * dU) • m + j e • dM m)

include hd in
omit [IsScalarTower k A M] [SMulCommClass A k M] in
/-- The differential of an equivariant map is equivariant. -/
theorem commutator_equivariant {f : U →ₗ[k] M} (hf : ∀ e u, f (e u) = j e • f u)
    (e : Module.End k U) (u : U) :
    (dM.comp f - f.comp dU) (e u) = j e • (dM.comp f - f.comp dU) u := by
  have h : f (dU (e u)) = j (dU * e - e * dU) • f u + j e • f (dU u) := by
    rw [← hf, ← hf, ← map_add]
    simp
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, hf e u, hd, h, smul_sub]
  abel

include hd in
/-- Averaging commutes with the differential `f ↦ dM f - f dU`. -/
theorem averageHom_commutator (c : k) (f : U →ₗ[k] M) :
    averageHom j b c (dM.comp f - f.comp dU) =
      dM.comp (averageHom j b c f) - (averageHom j b c f).comp dU := by
  refine LinearMap.ext fun u => ?_
  let E : ι → Module.End k U := fun i => (b.coord i).smulRight u
  have hswap : ∑ i, j (E i) • f (dU (b i)) = ∑ i, j (E i * dU) • f (b i) := by
    have h1 : ∀ i, f (dU (b i)) = ∑ l, b.repr (dU (b i)) l • f (b l) := fun i => by
      conv_lhs => rw [← b.sum_repr (dU (b i)), map_sum]
      simp
    have h2 : ∀ l, E l * dU = ∑ i, b.repr (dU (b i)) l • E i := fun l => b.ext fun i => by
      classical
      simp [E, Finsupp.single_apply]
    simp only [h1, h2, Finset.smul_sum, map_sum, map_smul, Finset.sum_smul, smul_assoc,
      smul_comm (_ : A) (_ : k)]
    exact Finset.sum_comm
  have hE : ∀ i, (b.coord i).smulRight (dU u) = dU * E i := fun i =>
    LinearMap.ext fun v => by simp [E]
  have hterm : ∀ i, dM (j (E i) • f (b i)) - j (dU * E i) • f (b i) =
      j (E i) • dM (f (b i)) - j (E i * dU) • f (b i) := fun i => by
    rw [hd, map_sub, sub_smul]
    abel
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, averageHom_apply, hE, map_smul, map_sum,
    ← smul_sub]
  refine congrArg _ ?_
  simp only [smul_sub, E]
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, hswap]

end Differential

omit [SMulCommClass A k M] in
/-- Every element of `M` is `∑ i, f i (b i)` for equivariant maps `f i`. -/
theorem exists_sum_eval (m : M) : ∃ f : ι → U →ₗ[k] M,
    (∀ i e u, f i (e u) = j e • f i u) ∧ ∑ i, f i (b i) = m := by
  classical
  refine ⟨fun i =>
    { toFun := fun u => j ((b.coord i).smulRight u) • m
      map_add' := fun u v => by
        rw [show (b.coord i).smulRight (u + v) =
          (b.coord i).smulRight u + (b.coord i).smulRight v from
            LinearMap.ext fun w => smul_add _ _ _, map_add, add_smul]
      map_smul' := fun r u => by
        rw [show (b.coord i).smulRight (r • u) = r • (b.coord i).smulRight u from
          LinearMap.ext fun w => smul_comm _ _ _, map_smul, smul_assoc, RingHom.id_apply] },
    fun i e u => ?_, ?_⟩
  · change j ((b.coord i).smulRight (e u)) • m = j e • j ((b.coord i).smulRight u) • m
    rw [← mul_smul, ← map_mul]
    exact congrArg (fun a => j a • m) (LinearMap.ext fun v => by simp)
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_smul, ← map_sum]
    rw [show (∑ i, (b.coord i).smulRight (b i) : Module.End k U) = 1 from
      b.ext fun l => by simp [Finsupp.single_apply], map_one, one_smul]

omit [IsScalarTower k A M] [SMulCommClass A k M] in
/-- The family of equivariant maps with a given sum of values on the basis is unique. -/
theorem eq_zero_of_sum_eval {f : ι → U →ₗ[k] M} (hf : ∀ i e u, f i (e u) = j e • f i u)
    (h : ∑ i, f i (b i) = 0) (l : ι) : f l = 0 := by
  classical
  refine LinearMap.ext fun u => ?_
  have h' := congrArg (fun m => j ((b.coord l).smulRight u) • m) h
  simp only [Finset.smul_sum, smul_zero, ← hf, LinearMap.smulRight_apply, Basis.coord_apply,
    Basis.repr_self] at h'
  rw [Finset.sum_eq_single l] at h'
  · simpa using h'
  · intro i _ hi
    simp [Finsupp.single_eq_of_ne hi.symm]
  · simp

end PComplex
