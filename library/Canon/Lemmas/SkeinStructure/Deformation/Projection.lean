/-
The projections of the symmetric functions to finitely many variables.
-/
import Canon.Lemmas.SkeinStructure.Deformation.RayElement
import Canon.Lemmas.SkeinStructure.Interface.Macdonald
import Canon.Lemmas.SymmetricFunction.CompleteFunctions
import Canon.Lemmas.SymmetricFunction.PowerSumPlethysm
import Canon.Lemmas.SymmetricFunction.SchurBasis
import Canon.Lemmas.TopologicalVertex.LittlewoodRichardson
import Canon.SymmetricFunction.Macdonald

/-!
# Symmetric functions in finitely many variables

The projection to `n + 1` variables sends `h_k` to the complete function of the variables.  Its
kernel is spanned by the Schur functions with more than `n + 1` rows, so the kernels decrease
with `n` and have intersection zero.

## Main definitions

* `SkeinStructure.Deformation.projection K n`: the projection.
* `SkeinStructure.Deformation.laurentOfPolynomial`: polynomials as Laurent polynomials.

## Main results

* `SkeinStructure.Deformation.projection_powerSum`: power sums go to power sums.
* `SkeinStructure.Deformation.simpleSwap_projection`: the values are symmetric.
* `SkeinStructure.Deformation.projection_eq_zero_iff`: the kernel.
* `SkeinStructure.Deformation.projection_eq_zero_of_isMacdonaldFunction`: a Macdonald function
  with more rows than variables vanishes.
-/

noncomputable section

namespace SkeinStructure.Deformation

open DAHA.TypeA SymmetricFunction MvPolynomial

variable (K : Type*) [Field K]

/-- The projection of the symmetric functions to the variables `X_1, …, X_(n+1)`. -/
def projection (n : ℕ) : MvPolynomial ℕ K →ₐ[K] Laurent K n :=
  aeval fun m => JacobiTrudi.completeHom (fun j : Fin (n + 1) => mon (eps j)) (m + 1)

variable {K} {n : ℕ}

/-- The projection sends a complete function to that of the variables. -/
theorem projection_complete (k : ℕ) :
    projection K n (complete K k) =
      JacobiTrudi.completeHom (fun j : Fin (n + 1) => mon (eps j)) k := by
  cases k with
  | zero => simp [complete, JacobiTrudi.completeHom_zero]
  | succ k => rw [complete_succ, projection, aeval_X]

/-- The projection sends a power sum to that of the variables. -/
theorem projection_powerSum {k : ℕ} (hk : 0 < k) :
    projection K n (powerSum K k) = powerSumVars K n k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [JacobiTrudi.eq_sum_pow_of_newton (p := fun j => projection K n (powerSum K j))
    (fun j : Fin (n + 1) => mon (eps j)) (fun j => ?_) k]
  · simp [powerSumVars, mon, AddMonoidAlgebra.single_pow]
  · have h := congrArg (projection K n) (succ_mul_complete K j)
    simpa only [map_mul, map_sum, map_natCast, projection_complete] using h

/-- The values of the projection are symmetric. -/
theorem simpleSwap_projection (i : Fin n) (f : MvPolynomial ℕ K) :
    simpleSwap i (projection K n f) = projection K n f := by
  have h : (simpleSwap i : Laurent K n ≃ₐ[K] Laurent K n).toAlgHom.comp (projection K n) =
      projection K n := MvPolynomial.algHom_ext fun m => by
    have hswap : ∀ j : Fin (n + 1), simpleSwap (K := K) i (mon (eps j)) =
        mon (eps (Equiv.swap i.castSucc i.succ j)) := fun j => by
      rw [simpleSwap, mon, AddMonoidAlgebra.domCongr_single]
      refine congrArg (AddMonoidAlgebra.single · 1) (funext fun l => ?_)
      simp [swapExponent, eps, Pi.single_apply, Equiv.swap_apply_eq_iff]
    have hmap := JacobiTrudi.map_completeHom
      (simpleSwap i : Laurent K n ≃ₐ[K] Laurent K n).toAlgHom.toRingHom
      (fun j : Fin (n + 1) => mon (eps j)) (m + 1)
    simp only [AlgHom.comp_apply, projection, aeval_X]
    refine hmap.trans ?_
    rw [JacobiTrudi.completeHom, JacobiTrudi.completeHom]
    refine congrArg (PowerSeries.coeff (m + 1)) (Fintype.prod_equiv
      (Equiv.swap i.castSucc i.succ) _ _ fun j => ?_)
    exact congrArg JacobiTrudi.geomSeries (hswap j)
  exact DFunLike.congr_fun h f

/-- The polynomials in the variables inside the Laurent polynomials. -/
def laurentOfPolynomial (n : ℕ) : MvPolynomial (Fin (n + 1)) K →ₐ[K] Laurent K n :=
  aeval fun j => mon (eps j)

/-- Polynomials embed into Laurent polynomials. -/
private theorem laurentOfPolynomial_injective :
    Function.Injective (laurentOfPolynomial (K := K) n) := by
  let e : (Fin (n + 1) →₀ ℕ) →+ Exponent n :=
    { toFun := fun d j => d j
      map_zero' := funext fun _ => by simp
      map_add' := fun _ _ => funext fun _ => by simp }
  have he : Function.Injective e := fun a b h => Finsupp.ext fun j => by
    simpa [e] using congrFun h j
  have h : laurentOfPolynomial (K := K) n = AddMonoidAlgebra.mapDomainAlgHom K K e :=
    MvPolynomial.algHom_ext fun j => by
      rw [laurentOfPolynomial, aeval_X]
      show mon (eps j) = AddMonoidAlgebra.mapDomain e (AddMonoidAlgebra.single _ 1)
      rw [AddMonoidAlgebra.mapDomain_single, mon]
      refine congrArg (AddMonoidAlgebra.single · 1) (funext fun l => ?_)
      simp [e, eps, Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [h]
  exact AddMonoidAlgebra.mapDomain_injective he

/-- The projection through the map to finitely many variables. -/
theorem projection_eq_laurentOfPolynomial (f : MvPolynomial ℕ K) :
    projection K n f =
      laurentOfPolynomial n (TopologicalVertex.toVariables K (n + 1) f) := by
  refine DFunLike.congr_fun (f := (projection K n).toRingHom)
    (g := (laurentOfPolynomial n).toRingHom.comp (TopologicalVertex.toVariables K (n + 1)))
    (MvPolynomial.ringHom_ext (fun c => ?_) fun m => ?_) f
  · simp [TopologicalVertex.toVariables]
  · have hmap := JacobiTrudi.map_completeHom (laurentOfPolynomial (K := K) n).toRingHom
      (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) (m + 1)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hmap
    simp only [TopologicalVertex.toVariables, projection, RingHom.comp_apply, eval₂Hom_X',
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, hmap]
    refine congrArg (fun x => JacobiTrudi.completeHom x (m + 1)) (funext fun j => ?_)
    simp [laurentOfPolynomial]

/-- A Schur function with more rows than variables vanishes. -/
theorem projection_schur_eq_zero {μ : YoungDiagram} (hμ : n + 1 < μ.colLen 0) :
    projection K n (schur K μ) = 0 :=
  JacobiTrudi.map_schur_completeHom_eq_zero (projection K n).toRingHom
    (fun j : Fin (n + 1) => mon (eps j)) (fun m => by simp [projection]) μ hμ

/-- **The kernel of the projection**: the coefficients at the Schur functions with at most
`n + 1` rows vanish. -/
theorem projection_eq_zero_iff (f : MvPolynomial ℕ K) :
    projection K n f = 0 ↔
      ∀ μ : YoungDiagram, μ.colLen 0 ≤ n + 1 → (schurBasis K).repr f μ = 0 := by
  have hf := (schurBasis K).linearCombination_repr f
  rw [Finsupp.linearCombination_apply] at hf
  simp only [schurBasis_apply] at hf
  constructor
  · intro h μ hμ
    rw [← TopologicalVertex.coeff_toVariables_sum_mul_alternantPoly ((schurBasis K).repr f) μ hμ,
      hf, laurentOfPolynomial_injective (by
        rw [← projection_eq_laurentOfPolynomial, h, map_zero] :
        laurentOfPolynomial n (TopologicalVertex.toVariables K (n + 1) f) =
          laurentOfPolynomial n 0), zero_mul, coeff_zero]
  · intro h
    rw [← hf, map_finsuppSum]
    refine Finset.sum_eq_zero fun μ _ => (map_smul (projection K n) _ _).trans ?_
    rcases le_or_gt (μ.colLen 0) (n + 1) with hμ | hμ
    · rw [h μ hμ, zero_smul]
    · rw [projection_schur_eq_zero hμ, smul_zero]

/-- The kernels decrease with the number of variables. -/
theorem projection_eq_zero_of_le {n n' : ℕ} (hn : n ≤ n') {f : MvPolynomial ℕ K}
    (h : projection K n' f = 0) : projection K n f = 0 :=
  (projection_eq_zero_iff f).2 fun μ hμ => (projection_eq_zero_iff f).1 h μ (by omega)

/-- The projections are jointly injective. -/
theorem eq_zero_of_forall_projection_eq_zero {f : MvPolynomial ℕ K}
    (h : ∀ n, projection K n f = 0) : f = 0 :=
  (schurBasis K).repr.map_eq_zero_iff.1 <| Finsupp.ext fun μ =>
    (projection_eq_zero_iff f).1 (h (μ.colLen 0)) μ (Nat.le_succ _)

/-- A diagram below one with more than `N` rows in the dominance order has more than `N`
rows. -/
theorem lt_colLen_of_dominanceLE {μ ν : YoungDiagram} (h : DominanceLE ν μ) {N : ℕ}
    (hμ : N < μ.colLen 0) : N < ν.colLen 0 := by
  by_contra hν
  have h1 := h.2 N
  rw [YoungDiagram.sum_rowLen (not_lt.1 hν)] at h1
  have h2 : ∑ i ∈ Finset.range (N + 1), μ.rowLen i ≤ μ.card :=
    (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hμ)).trans_eq
      (YoungDiagram.sum_rowLen le_rfl)
  have h3 : 0 < μ.rowLen N :=
    YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 hμ)
  rw [Finset.sum_range_succ] at h2
  have h4 : ν.card = μ.card := h.1
  omega

/-- A Macdonald function with more rows than variables vanishes. -/
theorem projection_eq_zero_of_isMacdonaldFunction {q t : K} {μ : YoungDiagram}
    {P : MvPolynomial ℕ K} (hP : IsMacdonaldFunction q t μ P) (hμ : n + 1 < μ.colLen 0) :
    projection K n P = 0 := by
  have := hP.1
  obtain ⟨c, -, hdom, rfl, -⟩ := exists_coeff_of_isMacdonaldFunction hP
  rw [map_finsuppSum]
  refine Finset.sum_eq_zero fun ν hν => ?_
  simp [projection_schur_eq_zero (lt_colLen_of_dominanceLE (hdom ν hν) hμ)]

end SkeinStructure.Deformation

end
