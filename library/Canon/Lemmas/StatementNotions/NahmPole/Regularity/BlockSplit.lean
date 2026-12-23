/-
The part of the blocks given algebraically under the constraint.
-/
import Canon.Lemmas.StatementNotions.NahmPole.KernelRegularity.Polyhomogeneity
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.BlockEquation

/-!
# The normal component of the connection

Under the constraint `c · p = 0` on the blocks and on their normal derivative the equations off
the row of the gauge condition determine the entry left out through the invertible Casimir, as
`blockPole (blockPole u) = blockPole u + C u`, and the rest has a symmetric residue.

## Main results

* `KapustinWitten.StatementNotions.exists_blockSplit`: the residue and the algebraic part.
-/

open NahmPole Polynomial
open scoped RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.StatementNotions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {cl : Fin 3 → V →ₗ[ℝ] V}

/-- **The split of the blocks.**  Where `gaugeFree (Y + poleMap x + g) = 0` with `x` and `Y` in the
constraint, `gaugeFree x` solves an equation with a constant residue annihilated by a polynomial
with simple real roots, and the entry left out is a linear image of `g` that sees no symbol of
itself. -/
theorem exists_blockSplit (hskew : ∀ a p q, ⟪cl a p, q⟫ = -⟪p, cl a q⟫) (hb : IsTriple cl)
    (hC : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir cl p⟫) :
    ∃ (S : Finset ℝ) (A L T : Blocks V →L[ℝ] Blocks V), S.Nonempty ∧
      aeval A (Lagrange.nodal S id) = 0 ∧
      (∀ Y x g : Blocks V, gaugeFree (Y + poleMap cl x + g) = 0 →
        gaugeFree (poleMap cl x) = poleMap cl x → gaugeFree (poleMap cl Y) = poleMap cl Y →
        gaugeFree Y + A (gaugeFree x) = L g ∧ x - gaugeFree x = T g) ∧
      ∀ ξ v, T (symbolMap ξ (v - gaugeFree v)) = 0 := by
  have hidem : ∀ x : Blocks V, gaugeFree (gaugeFree x) = gaugeFree x :=
    fun x => gaugeFree_eq_self (by simp [blockEquiv_gaugeFree])
  set A₀ := poleMap cl
  set A : Blocks V →L[ℝ] Blocks V := (gaugeFree.comp A₀).comp gaugeFree with hA
  obtain ⟨S, hS, hann⟩ := exists_nodal_eq_zero (A := A) fun x y => by
    simp only [hA, ContinuousLinearMap.comp_apply]
    rw [inner_gaugeFree, poleMap_symm hskew, inner_gaugeFree]
  -- the Casimir and the entry left out
  set C : V →ₗ[ℝ] V := -∑ a, cl a ∘ₗ cl a
  have hCa : ∀ v, C v = casimir cl v := fun v => by simp [C, casimir]
  have hCi : Function.Injective C := (injective_iff_map_eq_zero C).2 fun v hv => by
    have h := hC v
    rw [← hCa, hv, inner_zero_right] at h
    exact inner_self_eq_zero.1 (le_antisymm (by linarith) real_inner_self_nonneg)
  set Ce := LinearEquiv.ofInjectiveEndo C hCi
  set k : Blocks V →ₗ[ℝ] V :=
    LinearMap.proj 3 ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ (blockEquiv V).toLinearMap ∘ₗ A₀.toLinearMap
  have hk : ∀ x, k x = cl 0 ((blockEquiv V x).2 0) + cl 1 ((blockEquiv V x).2 1) +
      cl 2 ((blockEquiv V x).2 2) := fun x => by
    simp [k, A₀, blockEquiv_poleMap, modelPole, blockPole]
  have hkπ : ∀ x, k (gaugeFree x) = k x := fun x => by simp [hk, blockEquiv_gaugeFree]
  have hk0 : ∀ x, gaugeFree (A₀ x) = A₀ x → k x = 0 := fun x h => by
    have h' := congrArg (fun p => (blockEquiv V p).2 3) h
    simp only [blockEquiv_gaugeFree] at h'
    simpa [k] using h'.symm
  set ι : V →ₗ[ℝ] Blocks V :=
    (blockEquiv V).symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.single ℝ (fun _ => V) 3
  set T := LinearMap.toContinuousLinearMap (-(ι ∘ₗ Ce.symm.toLinearMap ∘ₗ k))
  refine ⟨S, A, -gaugeFree - (gaugeFree.comp A₀).comp T, T, hS, hann, fun Y x g he hx hY => ?_,
    fun ξ v => ?_⟩
  · have hrest : x - gaugeFree x = T g := by
      have h1 : k Y + k (A₀ x) + k g = 0 := by
        have h := congrArg k he
        rwa [hkπ, map_zero, map_add, map_add] at h
      have h2 : k (A₀ x) = k x + C ((blockEquiv V x).2 3) := by
        have h := congrFun (blockPole_sq hb (blockEquiv V x).2) 3
        simp only [k, A₀, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe,
          blockEquiv_poleMap, LinearMap.snd_apply, LinearMap.proj_apply, modelPole, hCa]
        simpa using h
      rw [hk0 Y hY, h2, hk0 x hx, zero_add, zero_add, add_eq_zero_iff_eq_neg] at h1
      have h3 : (blockEquiv V x).2 3 = -Ce.symm (k g) := by
        rw [← map_neg, LinearEquiv.eq_symm_apply]
        exact h1
      refine (blockEquiv V).injective ?_
      rw [map_sub, blockEquiv_gaugeFree, show T g = -ι (Ce.symm (k g)) from rfl, map_neg,
        show ι (Ce.symm (k g)) = (blockEquiv V).symm (0, Pi.single 3 (Ce.symm (k g))) from rfl,
        LinearEquiv.apply_symm_apply]
      refine Prod.ext ?_ (funext fun i => ?_)
      · simp
      · fin_cases i <;> simp [h3]
    refine ⟨?_, hrest⟩
    have hxs : A₀ x = A₀ (gaugeFree x) + A₀ (T g) := by rw [← map_add, ← hrest, add_sub_cancel]
    simp only [hA, ContinuousLinearMap.comp_apply, sub_apply, neg_apply, hidem]
    rw [map_add, map_add, hxs, map_add] at he
    linear_combination (norm := module) he
  · have h : k (symbolMap ξ (v - gaugeFree v)) = 0 := by
      simp [hk, blockEquiv_symbolMap, blockEquiv_gaugeFree, modelSymbol, blockSymbol,
        Matrix.vecHead, Matrix.vecTail]
    show -ι (Ce.symm (k _)) = 0
    rw [h, map_zero, map_zero, neg_zero]

end KapustinWitten.StatementNotions

end
