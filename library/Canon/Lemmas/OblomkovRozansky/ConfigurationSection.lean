/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.StrongTrivialisation
import Canon.OblomkovRozansky.Space

/-!
# The group coordinates as sections

On the space `𝒳_ℓ` of Oblomkov and Rozansky every group coordinate `g_k` is an equivariant regular
map to `GL_n`, the `k`-th copy of the Borel subgroup acting on its right.  So an equivariant
factorization on `𝒳_ℓ`, `ℓ ≥ 1`, is isomorphic to one with `GL_n` acting trivially
(`StrongSection.trivialiseIso`).
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

variable {n ℓ : ℕ}

open LinearAlgebraicGroup (regularFunctions)

/-- The entries of the inverse of `g_k` are regular functions. -/
theorem gInv_mem_configRing (k : Fin ℓ) (i j : Fin n) :
    (fun z : ConfigPoint n ℓ => ((z.g k)⁻¹).val i j) ∈ configRing n ℓ := by
  simpa [Matrix.coe_units_inv] using
    matrixInv_mem (g_mem_configRing k) (detInv_mem_configRing k) i j

/-- The coordinate `g_k` as an equivariant regular map to `GL_n`. -/
def coordinateSection (k : Fin ℓ) : StrongSection (configurationSpace n ℓ) where
  copy := k
  right := (borelSubgroup n).subtype
  toFun := fun (z : ConfigPoint n ℓ) => z.g k
  equivariant _ _ := rfl
  regular a ha := by
    show (fun z : ConfigPoint n ℓ => a (z.g k)) ∈ configRing n ℓ
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨p, rfl⟩ | rfl
      · exact g_mem_configRing k p.1 p.2
      · exact detInv_mem_configRing k
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  right_regular a ha := by
    show (fun h : EquivGroup (GL (Fin n) ℂ) n ℓ => a (h.2.1 k : GL (Fin n) ℂ)) ∈
      equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨p, rfl⟩ | rfl
      · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(k, p.1, p.2), rfl⟩)))
      · have hdiag : ∀ i, (fun h : EquivGroup (GL (Fin n) ℂ) n ℓ =>
            ((h.2.1 k : GL (Fin n) ℂ).val i i)⁻¹) ∈
            equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ := fun i =>
          Algebra.subset_adjoin (Or.inl (Or.inr ⟨(k, i), rfl⟩))
        convert prod_mem (t := Finset.univ) fun i _ => hdiag i using 1
        funext h
        show (h.2.1 k : GL (Fin n) ℂ).val.det⁻¹ = _
        rw [det_of_isUpperTriangular (h.2.1 k).2]
        simp
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

end OblomkovRozansky
