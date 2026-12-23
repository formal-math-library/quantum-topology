import Canon.Lemmas.PDG.MoritaHomotopy
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Pi

/-!
# Evaluation of equivariant maps

With the notation of `Canon.Lemmas.PDG.MatrixUnits`, evaluation on a basis of `U` identifies `M`
with families of equivariant maps (`PComplex.evalEquiv`), the differential of `M` becoming the
commutator plus the matrix of the differential of `U` (`PComplex.evalEquiv_differential`). A
homotopy sum componentwise is a homotopy sum for such differentials
(`PComplex.sum_homotopy_pi`); so a map of modules is a homotopy equivalence of `p`-complexes as soon
as its restriction to equivariant maps is one.
-/

open Finset Module

namespace PComplex

variable {k U A M ι : Type*} [CommRing k] [AddCommGroup U] [Module k U] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [SMulCommClass A k M]
  [Fintype ι] (j : Module.End k U →ₐ[k] A) (b : Basis ι k U)

/-- The equivariant maps from `U` to `M`. -/
def equivariantMaps : Submodule k (U →ₗ[k] M) where
  carrier := {f | ∀ e u, f (e u) = j e • f u}
  add_mem' hf hg e u := by simp [hf e u, hg e u]
  zero_mem' e u := by simp
  smul_mem' c f hf e u := by simp [hf e u, smul_comm (j e) c]

/-- Evaluation on the basis identifies families of equivariant maps with the module. -/
noncomputable def evalEquiv : (ι → equivariantMaps (M := M) j) ≃ₗ[k] M :=
  LinearEquiv.ofBijective
    { toFun := fun f => ∑ i, (f i : U →ₗ[k] M) (b i)
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum] }
    ⟨fun f g h => funext fun i => Subtype.ext <| sub_eq_zero.mp <|
      eq_zero_of_sum_eval j b (f := fun i => (f i : U →ₗ[k] M) - (g i : U →ₗ[k] M))
        (fun i => (sub_mem (f i).2 (g i).2 :
          (f i : U →ₗ[k] M) - (g i : U →ₗ[k] M) ∈ equivariantMaps j))
        (by simpa [Finset.sum_sub_distrib, sub_eq_zero] using h) i,
    fun m => by
      obtain ⟨f, hf, hm⟩ := exists_sum_eval j b m
      exact ⟨fun i => ⟨f i, hf i⟩, hm⟩⟩

/-- The evaluation equivalence sends a family to the sum of its values at the basis. -/
theorem evalEquiv_apply (f : ι → equivariantMaps (M := M) j) :
    evalEquiv j b f = ∑ i, (f i : U →ₗ[k] M) (b i) := rfl

/-- The differential of the module in terms of families of equivariant maps. -/
theorem evalEquiv_differential {dU : Module.End k U} {dM : M →ₗ[k] M}
    (hd : ∀ (e : Module.End k U) (m : M),
      dM (j e • m) = j (dU * e - e * dU) • m + j e • dM m)
    (f : ι → equivariantMaps (M := M) j) :
    dM (evalEquiv j b f) = evalEquiv j b fun l =>
      ⟨dM.comp (f l).1 - (f l).1.comp dU, commutator_equivariant j hd (f l).2⟩ +
        ∑ i, b.repr (dU (b i)) l • f i := by
  have hsum : ∑ i, (f i : U →ₗ[k] M) (dU (b i)) =
      ∑ l, ∑ i, b.repr (dU (b i)) l • (f i : U →ₗ[k] M) (b l) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← b.sum_repr (dU (b i)), map_sum]
    simp
  simp only [evalEquiv_apply, map_sum, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hsum,
    sub_add_cancel]

omit [Ring A] [Algebra k A] [Module A M] [IsScalarTower k A M] [SMulCommClass A k M] in
/-- A homotopy sum taken componentwise is the homotopy sum of the componentwise homotopy, for
differentials that add the same scalar matrix to the componentwise ones. -/
theorem sum_homotopy_pi {M' : Type*} [AddCommGroup M'] [Module k M'] {p : ℕ} (hp : p.Prime)
    (hpk : (p : k) = 0) (dM : M →ₗ[k] M) (dM' : M' →ₗ[k] M') (c : ι → ι → k)
    (D : (ι → M) →ₗ[k] (ι → M)) (hD : ∀ f l, D f l = dM (f l) + ∑ i, c i l • f i)
    (D' : (ι → M') →ₗ[k] (ι → M')) (hD' : ∀ f l, D' f l = dM' (f l) + ∑ i, c i l • f i)
    (h : M →ₗ[k] M') :
    LinearMap.compLeft (∑ i ∈ range p, (dM' ^ (p - 1 - i)).comp (h.comp (dM ^ i))) ι =
      ∑ i ∈ range p, (D' ^ (p - 1 - i)).comp ((LinearMap.compLeft h ι).comp (D ^ i)) := by
  let Φ : (M →ₗ[k] M') →ₗ[k] ((ι → M) →ₗ[k] (ι → M')) :=
    { toFun := fun g => LinearMap.compLeft g ι
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine map_sum_homotopy dM dM' hp hpk D D' Φ (fun g => ?_) h
  refine LinearMap.ext fun f => funext fun l => ?_
  change dM' (g (f l)) - g (dM (f l)) = D' (fun i => g (f i)) l - g (D f l)
  simp [hD, hD']

end PComplex
