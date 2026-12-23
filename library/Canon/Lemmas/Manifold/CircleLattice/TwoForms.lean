/-
Closed two-forms of three-manifolds with zero pairings with the angular forms.
-/
import Canon.Lemmas.Manifold.CircleLattice.Lattice
import Canon.Lemmas.Manifold.HodgeStarFour
import Canon.Lemmas.Manifold.LocalCohomology.ClosedDuality

/-!
# Exact two-forms of a three-manifold

On a closed oriented three-manifold a closed two-form is exact when its product with the angular
form of every map to the circle has integral zero: by duality closed one-forms detect it, and
modulo exact forms they are combinations of angular forms.

## Main results

* `CircleLattice.exists_extDeriv_eq_of_integral_angularForm`.
-/

open Set Module Manifold Manifold.LocalCohomology Equiv
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace CircleLattice

/-- The signed sum over the permutations of three letters, written out. -/
theorem altSum_three {α : Type*} (G : (Fin 3 → α) → ℝ) (v : Fin 3 → α) :
    WedgeAlgebra.altSum G v =
      G ![v 0, v 1, v 2] - G ![v 0, v 2, v 1] - G ![v 1, v 0, v 2] + G ![v 1, v 2, v 0]
        + G ![v 2, v 0, v 1] - G ![v 2, v 1, v 0] := by
  have e : ∀ σ : Perm (Fin 3), v ∘ ⇑σ = ![v (σ 0), v (σ 1), v (σ 2)] := fun σ => by
    funext i
    fin_cases i <;> rfl
  simp only [WedgeAlgebra.altSum, e, Finset.univ_perm_fin_succ, Finset.sum_map,
    ← Finset.univ_product_univ, Finset.sum_product, Fin.sum_univ_succ, Equiv.coe_toEmbedding]
  have d32 : ∀ (q : Fin 3) (τ : Perm (Fin 2)),
      Perm.decomposeFin.symm (q, τ) 2 = Equiv.swap 0 q (τ 1).succ := fun q τ =>
    Perm.decomposeFin_symm_apply_succ τ q 1
  simp [d32, Equiv.swap_apply_def, Fin.ext_iff]
  ring

/-- The product of a two-form and a one-form in the two descriptions. -/
theorem wedgeAt_two_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (b : E [⋀^Fin 1]→L[ℝ] ℝ) :
    wedgeAt a b = wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) b a := by
  ext v
  have e : (fun u : Fin (2 + 1) → E => a (u ∘ Fin.castAdd 1) * b (u ∘ Fin.natAdd 2)) =
      fun u => a ![u 0, u 1] * b ![u 2] := funext fun u => by
    congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl
  have r0 : Fin.removeNth (0 : Fin 3) v = ![v 1, v 2] := by funext i; fin_cases i <;> rfl
  have r1 : Fin.removeNth (1 : Fin 3) v = ![v 0, v 2] := by funext i; fin_cases i <;> rfl
  have r2 : Fin.removeNth (2 : Fin 3) v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [WedgeAlgebra.wedgeAt_apply, e, wedgeOneAt_apply, Fin.sum_univ_three, r0, r1, r2]
  refine (congrArg _ (altSum_three _ v)).trans ?_
  simp only [Matrix.cons_val, a.apply_pair_swap (v 0) (v 1), a.apply_pair_swap (v 0) (v 2),
    a.apply_pair_swap (v 1) (v 2)]
  norm_num [Nat.factorial]
  ring

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **A closed two-form is exact** when its products with the angular forms have zero integral. -/
theorem exists_extDeriv_eq_of_integral_angularForm (o : Manifold.Orientation (𝓡 3) M)
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 3) η)
    (hd : Manifold.extDeriv (𝓡 3) η = 0)
    (h : ∀ F : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F → (∀ x, ‖F x‖ = 1) →
      Manifold.integral (𝓡 3) o (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
        (angularForm (𝓡 3) F) η) = 0) :
    ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 3) β ∧ Manifold.extDeriv (𝓡 3) β = η := by
  have hfin : 2 + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  have hc : η ∈ cocyclesOn (I := 𝓡 3) unrestricted univ 2 :=
    ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted hη univ, fun x _ => congrFun hd x⟩
  have hsmooth : ∀ {q : ℕ} {θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin q]→L[ℝ] ℝ},
      θ ∈ smoothFormsOn (I := 𝓡 3) unrestricted univ q → IsSmoothForm (𝓡 3) θ := fun hθ =>
    isSmoothForm_of_forall_contDiffWithinAt fun x => (hθ x (mem_univ x)).1
  have hcomp : ∀ {q : ℕ} {θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin q]→L[ℝ] ℝ},
      IsSmoothForm (𝓡 3) θ → θ ∈ compactFormsIn (I := 𝓡 3) unrestricted univ q := fun hθ =>
    ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted hθ univ, univ, isCompact_univ, subset_rfl,
      fun x hx => absurd (mem_univ x) hx⟩
  obtain ⟨n, F, hF, hF1, hspan⟩ := exists_angularForm_span (I := 𝓡 3) (M := M)
  obtain ⟨β, hβ, hβd⟩ := mem_coboundariesOn_of_pairing_eq_zero (q := 1)
    (isDualityDetermined_of_isCompact (o := o) isCompact_univ) hfin hc fun θ hθ => by
      obtain ⟨r, g, hg, hsum⟩ := hspan θ (hsmooth hθ.1) (funext fun x => hθ.2 x (mem_univ x))
      have hang : ∀ s : Finset (Fin n),
          pairing o η (∑ m ∈ s, r m • angularForm (𝓡 3) (F m)) = 0 ∧
          IsSmoothForm (𝓡 3) (∑ m ∈ s, r m • angularForm (𝓡 3) (F m)) := fun s => by
        induction s using Finset.cons_induction with
        | empty =>
          rw [Finset.sum_empty, ← zero_smul ℝ
            (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ), pairing_smul_right o hfin,
            zero_smul]
          exact ⟨rfl, isSmoothForm_zero.const_smul _⟩
        | cons m s hm ih =>
          have hs := (smooth_closed_angularForm (hF m) (hF1 m)).1
          rw [Finset.sum_cons, pairing_add_right o hfin isOpen_univ hc.1
            (hcomp (hs.const_smul (r m))) (hcomp ih.2), ih.1, pairing_smul_right o hfin]
          refine ⟨?_, (hs.const_smul _).add ih.2⟩
          have hw : wedgeForms η (angularForm (𝓡 3) (F m)) =
              wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡 3) (F m)) η :=
            funext fun x => wedgeAt_two_one _ _
          rw [pairing, hw, h (F m) (hF m) (hF1 m), smul_zero, add_zero]
      let G : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] ℝ := fun x =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) x) (Fin 0) (g x)
      have hG : IsSmoothForm (𝓡 3) G := (isSmoothForm_constOfIsEmpty_iff g).2 hg
      have e : θ = ∑ m, r m • angularForm (𝓡 3) (F m) + Manifold.extDeriv (𝓡 3) G := by
        funext x
        refine ContinuousAlternatingMap.ext fun v => ?_
        rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl, hsum x (v 0), Pi.add_apply,
          Finset.sum_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
          extDeriv_constOfIsEmpty_apply g x (hg.mdifferentiableAt (by simp))]
        rfl
      rw [e, pairing_add_right o hfin isOpen_univ hc.1 (hcomp (hang _).2) (hcomp hG.extDeriv),
        (hang _).1, zero_add]
      exact pairing_coboundary_eq_zero (isStokesPair_unrestricted o) hfin isOpen_univ hc
        ⟨G, hcomp hG, fun x => rfl⟩
  exact ⟨β, hsmooth hβ, funext fun x => hβd x (mem_univ x)⟩

end CircleLattice
