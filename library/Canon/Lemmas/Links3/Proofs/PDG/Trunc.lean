/-
The truncations of the proofs on p-DG modules as tensor products.
-/
import Canon.Lemmas.PDG.Box.Cone
import Canon.Lemmas.PDG.Derived.Trunc
import Canon.Published3.PDG.Indecomposable
import Canon.Published3.PDG.Tensor
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Truncations as tensor products

The proofs on p-DG modules tensor a module `M` with `k[∂] / (∂ʲ)` for `j ≤ p`, written as tuples of
elements of `M`.  Up to a shift of the grading the result is the official tensor product of `M` with
the indecomposable p-complex `V_i`, where `j = i + 1`.

## Main results

* `Published3.Links.PDG.Trunc.nonempty_iso`
-/

open CategoryTheory TensorProduct

namespace Published3.Links.PDG.Trunc

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A : _root_.PDG.Alg k p δ} (M : _root_.PDG.Mod A)

/-- The map `m ⊗ v ↦ (v_l m)_l`. -/
noncomputable def tuples (n : ℕ) :
    M.carrier ⊗[k] (Fin n → k) ≃ₗ[A.carrier] Fin n → M.carrier where
  __ := piScalarRight k k M.carrier (Fin n)
  map_smul' a x := by
    change piScalarRight k k M.carrier (Fin n) (a • x) = a • piScalarRight k k M.carrier (Fin n) x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m v =>
      simp only [TensorProduct.smul_tmul', piScalarRight_apply, piScalarRightHom_tmul]
      exact funext fun l => smul_comm (v l) a m
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

theorem tuples_tmul {n : ℕ} (m : M.carrier) (v : Fin n → k) :
    tuples M n (m ⊗ₜ v) = fun l => v l • m :=
  piScalarRightHom_tmul k k M.carrier (Fin n) m v

theorem tuples_smul {n : ℕ} (c : k) (x : M.carrier ⊗[k] (Fin n → k)) :
    tuples M n (c • x) = c • tuples M n x :=
  map_smul (piScalarRight k k M.carrier (Fin n)) c x

/-- The map has degree zero up to the shift. -/
theorem tuples_mem {n : ℕ} {e : ℤ} {x : M.carrier ⊗[k] (Fin (n + 1) → k)}
    (hx : x ∈ Submodule.tensorGrading M.grading (Published3.PDG.vectorGrading k δ n)
      (e - -(((p : ℤ) - 1) * δ))) :
    tuples M (n + 1) x ∈ _root_.PDG.Mod.truncGrading M (n + 1) e := by
  refine Submodule.tensorGrading_induction (p := fun x =>
    tuples M (n + 1) x ∈ _root_.PDG.Mod.truncGrading M (n + 1) e) (by simp) ?_ ?_ ?_ hx
  · intro a b hab m hm v hv
    rw [tuples_tmul]
    refine Submodule.mem_pi.2 fun l _ => ?_
    by_cases h : (l : ℤ) * δ = b
    · have : a = e + ((p : ℤ) - 1 - l) * δ := by rw [← h] at hab; linear_combination hab
      exact Submodule.smul_mem _ _ (this ▸ hm)
    · rw [Published3.PDG.mem_vectorGrading.1 hv l h, zero_smul]
      exact zero_mem _
  · intro s t hs ht
    rw [map_add]
    exact add_mem hs ht
  · intro c t ht
    rw [tuples_smul]
    exact Submodule.smul_mem _ c ht

/-- The map commutes with the differentials. -/
theorem tuples_d {n : ℕ} (x : M.carrier ⊗[k] (Fin (n + 1) → k)) :
    tuples M (n + 1) ((TensorProduct.map M.d LinearMap.id +
        TensorProduct.map LinearMap.id (Published3.PDG.nextVector k n) :
          Module.End k (M.carrier ⊗[k] (Fin (n + 1) → k))) x) =
      (_root_.PDG.Mod.truncDiag M (n + 1) + _root_.PDG.Mod.truncStep M (n + 1))
        (tuples M (n + 1) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m v =>
    funext l
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_add,
      tuples_tmul, Pi.add_apply, _root_.PDG.Mod.truncDiag, _root_.PDG.Mod.truncStep,
      LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_smul]
    congr 1
    induction l using Fin.cases with
    | zero => simp [Published3.PDG.nextVector]
    | succ l =>
      simp [Published3.PDG.nextVector]
      rfl
  | add x y hx hy => simp only [map_add, hx, hy]

variable [Fact p.Prime] [CharP k p] (i : Fin p)

/-- **A truncation is the tensor product with an indecomposable p-complex**, up to a shift of the
grading. -/
theorem nonempty_iso : Nonempty
    ((Published3.PDG.tensor M (Published3.PDG.indecomposable k δ i)).shift (-(((p : ℤ) - 1) * δ)) ≅
      _root_.PDG.Mod.trunc M (i + 1) i.isLt) := by
  let f : (Published3.PDG.tensor M (Published3.PDG.indecomposable k δ i)).shift
      (-(((p : ℤ) - 1) * δ)) ⟶ _root_.PDG.Mod.trunc M (i + 1) i.isLt :=
    ⟨(tuples M (i + 1)).toLinearMap, fun _ _ h => tuples_mem M h, tuples_d M⟩
  have := _root_.PDG.Mod.isIso_of_bijective f (tuples M (i + 1)).bijective
  exact ⟨asIso f⟩

end Published3.Links.PDG.Trunc
