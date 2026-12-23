/-
Expansions of solutions of systems with a diagonalisable residue at the boundary.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.FullExpansion
import Mathlib.LinearAlgebra.Lagrange

/-!
# Systems with a diagonalisable residue

In a system `y ∂_y u + N(x) u = E u + ∑ P (y ∂_y u, ∂ₓ u)` the residue `N(x)` may depend on the
boundary point, as long as it is annihilated by one polynomial with simple real roots.  The
Lagrange projections on its eigenspaces turn such a system into one with constant exponents, so
conormal solutions have expansions to every order.

## Main definitions

* `KapustinWitten.eigenProjection S r N`: the Lagrange projection of `N` on the root `r` of `S`.

## Main results

* `KapustinWitten.hasFullExpansion_of_residue`: the expansions.
-/

open Set Filter Topology Polynomial
open scoped ContDiff

noncomputable section

namespace KapustinWitten

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {S : Finset ℝ} {r : ℝ}

/-- The Lagrange projection of an operator on the root `r` of the roots `S`. -/
def eigenProjection (S : Finset ℝ) (r : ℝ) (N : H →L[ℝ] H) : H →L[ℝ] H :=
  aeval N (Lagrange.basis S id r)

/-- The projections add up to the identity. -/
theorem sum_eigenProjection (hS : S.Nonempty) (N : H →L[ℝ] H) (p : H) :
    ∑ r ∈ S, eigenProjection S r N p = p := by
  simp only [eigenProjection, ← _root_.sum_apply, ← map_sum,
    Lagrange.sum_basis Function.injective_id.injOn hS, map_one,
    one_apply_eq_self]

/-- A projection takes an operator annihilated by the roots to its root. -/
theorem eigenProjection_apply_self {N : H →L[ℝ] H} (hN : aeval N (Lagrange.nodal S id) = 0)
    (hr : r ∈ S) (p : H) : eigenProjection S r N (N p) = r • eigenProjection S r N p := by
  have h : aeval N (Lagrange.basis S id r * (X - C r)) = 0 := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hr, ← Lagrange.nodal_erase_eq_nodal_div hr,
      mul_assoc, mul_comm (Lagrange.nodal (S.erase r) id),
      show (X - C r) * Lagrange.nodal (S.erase r) id = Lagrange.nodal S id from
        (Lagrange.nodal_eq_mul_nodal_erase (v := id) hr).symm,
      map_mul, hN, mul_zero]
  have := DFunLike.congr_fun h p
  simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    mul_apply_eq_comp, sub_apply, smul_apply,
    one_apply_eq_self, zero_apply, map_smul, sub_eq_zero] at this
  exact this

/-- A polynomial of a smooth family of operators is smooth. -/
theorem contDiff_aeval (q : ℝ[X]) : ContDiff ℝ ∞ fun N : H →L[ℝ] H => aeval N q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial k c =>
    simp only [aeval_monomial, ← Algebra.smul_def]
    exact (contDiff_id.pow k).const_smul c

variable [FiniteDimensional ℝ H] {W : Set Coord}

/-- **The bootstrap with a residue.** -/
theorem hasFullExpansion_of_residue (hW : IsOpen W) {δ σ : ℝ} (hδ : 0 < δ) (hS : S.Nonempty)
    {N : (Fin 3 → ℝ) → H →L[ℝ] H} (hN : ContDiffOn ℝ ∞ N (boundaryPart W))
    (hNS : ∀ x ∈ boundaryPart W, aeval (N x) (Lagrange.nodal S id) = 0)
    {U : Coord → H} (hU : IsConormalNear W σ U) (hUs : ∀ z ∈ W ∩ upperPart, ContDiffAt ℝ ∞ U z)
    {E : Coord → H →L[ℝ] H} (hE : HasFullExpansion W E) (hEδ : IsConormalNear W δ E)
    {P : Fin 4 → Coord → H →L[ℝ] H} (hP : ∀ μ, HasFullExpansion W (P μ))
    (hPδ : ∀ μ, IsConormalNear W δ (P μ))
    (heq : EqOn (fun z => conormalDeriv [3] U z + N (Fin.init z) (U z))
      (fun z => E z (U z) + ∑ μ, P μ z (conormalDeriv [μ] U z)) (overBoundary W ∩ upperPart)) :
    HasFullExpansion W U := by
  classical
  set W' := overBoundary W
  have hW' : IsOpen W' := isOpen_overBoundary hW
  set Pr : {r // r ∈ S} → Coord → H →L[ℝ] H := fun r z => eigenProjection S r.1 (N (Fin.init z))
  have hPr : ∀ r, ContDiffOn ℝ ∞ (Pr r) (W' ∩ closedUpperPart) := fun r =>
    ((contDiff_aeval _).comp_contDiffOn hN).comp tangentialProj.contDiff.contDiffOn
      fun z hz => hz.1.2
  have hPrs : ∀ r z, z ∈ W' ∩ upperPart → ContDiffAt ℝ ∞ (Pr r) z := fun r z hz =>
    contDiffAt_of_contDiffOn_closedUpperPart hW' (hPr r) hz
  have hPr0 : ∀ r z, z ∈ W' ∩ upperPart → fderiv ℝ (Pr r) z (Pi.single 3 1) = 0 := fun r z hz => by
    have hd : DifferentiableAt ℝ (fun x => eigenProjection S r.1 (N x)) (tangentialProj z) :=
      (((contDiff_aeval _).comp_contDiffOn hN).contDiffAt
        ((isOpen_boundaryPart hW).mem_nhds hz.1.2)).differentiableAt (by simp)
    rw [show Pr r = (fun x => eigenProjection S r.1 (N x)) ∘ tangentialProj from rfl,
      fderiv_comp z hd tangentialProj.differentiableAt, ContinuousLinearMap.fderiv]
    simp [tangentialProj_apply, tangentialProj_normal]
  set b := Module.finBasis ℝ H
  set q : Fin (Module.finrank ℝ H) → H →L[ℝ] ℝ := fun j =>
    LinearMap.toContinuousLinearMap (b.coord j)
  set v : {r // r ∈ S} × Fin (Module.finrank ℝ H) → Coord → ℂ := fun i z =>
    (q i.2 (Pr i.1 z (U z)) : ℂ)
  have hbd : boundaryPart W' = boundaryPart W := boundaryPart_overBoundary W
  have hexp : ∀ {k : Coord → ℂ}, (∀ M, HasExpansionTo W M k) → ∀ M, HasExpansionTo W' M k :=
    fun hk M => by
    obtain ⟨T, hT, hR⟩ := hk M
    exact ⟨T, hbd ▸ hT, fun V Y hV hY hVW => hR V Y hV hY fun z hz => (hVW hz).1⟩
  have hPrc : ∀ r, IsConormalNear W' 0 (Pr r) := fun r =>
    .of_isConormal (isConormal_of_contDiffOn hW' (hPr r))
  have happ : ∀ {a : ℝ} {f : Coord → H} (r : {r // r ∈ S}),
      IsConormalNear W' a f → IsConormalNear W' a fun z => Pr r z (f z) := fun r hf =>
    ((hPrc r).bilinear (ContinuousLinearMap.id ℝ (H →L[ℝ] H)) hf).mono (zero_add _).ge
  have hcoef : ∀ (A : Coord → H →L[ℝ] H), HasFullExpansion W A → IsConormalNear W δ A →
      ∀ (r : {r // r ∈ S}) i j,
        (∀ M, HasExpansionTo W' M fun z => (q i (Pr r z (A z (b j))) : ℂ)) ∧
          IsConormalNear W' δ fun z => (q i (Pr r z (A z (b j))) : ℂ) := fun A hA hAδ r i j => by
    refine ⟨fun M => ?_, ?_⟩
    · refine ((hasFullExpansion_of_contDiffOn hW' (hPr r)).bilinear hW'
        (ContinuousLinearMap.id ℝ (H →L[ℝ] H))
        (?_ : HasFullExpansion W' fun z => A z (b j))) (q i) M
      exact fun L N => hexp (fun M => (hA.clm (ContinuousLinearMap.apply ℝ H (b j))) L M) N
    · have hAj : IsConormalNear W' δ fun z => A z (b j) := fun V Y hV hY hVW =>
        ((hAδ V Y hV hY fun z hz => (hVW hz).1).clm (isOpen_boundaryBox hV Y)
          (ContinuousLinearMap.apply ℝ H (b j)))
      exact fun V Y hV hY hVW => (happ r hAj V Y hV hY hVW).clm (isOpen_boundaryBox hV Y)
        (Complex.ofRealCLM.comp (q i))
  have hUH : IsConormalNear W' σ U := fun V Y hV hY hVW => hU V Y hV hY fun z hz => (hVW hz).1
  have hv : ∀ i, IsConormalNear W' σ (v i) := fun i V Y hV hY hVW =>
    (happ i.1 hUH V Y hV hY hVW).clm (isOpen_boundaryBox hV Y) (Complex.ofRealCLM.comp (q i.2))
  have hsum : ∀ j z, ∑ s, v (s, j) z = (q j (U z) : ℂ) := fun j z => by
    simp only [v, ← Complex.ofReal_sum, ← map_sum, Pr]
    rw [Finset.sum_coe_sort S fun r => eigenProjection S r (N (Fin.init z)) (U z),
      sum_eigenProjection hS]
  have hUs' : ∀ z ∈ W' ∩ upperPart, DifferentiableAt ℝ U z := fun z hz =>
    (hUs z ⟨hz.1.1, hz.2⟩).differentiableAt (by simp)
  have hderiv : ∀ j μ z, z ∈ W' ∩ upperPart → ∑ s, conormalDeriv [μ] (v (s, j)) z =
      (q j (conormalDeriv [μ] U z) : ℂ) := fun j μ z hz => by
    have hd : ∀ s, DifferentiableAt ℝ (v (s, j)) z := fun s =>
      (Complex.ofRealCLM.comp (q j)).differentiableAt.fun_comp' z
        (((hPrs s z hz).differentiableAt (by simp)).clm_apply (hUs' z hz))
    have h1 : fderiv ℝ (fun w => ∑ s, v (s, j) w) z = (Complex.ofRealCLM.comp (q j)).comp
        (fderiv ℝ U z) := by
      rw [funext (hsum j)]
      exact ((Complex.ofRealCLM.comp (q j)).hasFDerivAt.comp z (hUs' z hz).hasFDerivAt).fderiv
    rw [fderiv_fun_sum fun s _ => hd s] at h1
    have h2 := DFunLike.congr_fun h1 (Pi.single μ 1)
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] at h2
    simp only [conormalDeriv, map_smul, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul,
      ← Finset.mul_sum, h2]
  set K := fun (i i' : {r // r ∈ S} × Fin (Module.finrank ℝ H)) z =>
    (q i.2 (Pr i.1 z (E z (b i'.2))) : ℂ)
  set Q := fun (i i' : {r // r ∈ S} × Fin (Module.finrank ℝ H)) μ z =>
    (q i.2 (Pr i.1 z (P μ z (b i'.2))) : ℂ)
  have hexpand : ∀ (A : H →L[ℝ] H) (i : Fin (Module.finrank ℝ H)) (p : H),
      (q i (A p) : ℂ) = ∑ j, (q i (A (b j)) : ℂ) * (q j p : ℂ) := fun A i p => by
    rw [show A p = A (∑ j, b.repr p j • b j) by rw [b.sum_repr]]
    simp only [map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, q,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hmain : ∀ M i, HasExpansionTo W' M (v i) := fun M =>
    hasExpansionTo_of_system hW' (r := fun i => i.1.1) hδ hv (K := K) (P := Q)
      (fun i i' => hcoef E hE hEδ i.1 i.2 i'.2)
      (fun i i' μ => hcoef (P μ) (hP μ) (hPδ μ) i.1 i.2 i'.2)
      (fun i z hz => by
        have hzW : z ∈ W' ∩ upperPart := hz
        have h0 := hPr0 i.1 z hzW
        have hd : fderiv ℝ (v i) z (Pi.single 3 1) =
            (q i.2 (Pr i.1 z (fderiv ℝ U z (Pi.single 3 1))) : ℂ) := by
          have h1 : HasFDerivAt (v i) _ z := (Complex.ofRealCLM.comp (q i.2)).hasFDerivAt.comp z
            ((((hPrs i.1 z hzW).differentiableAt (by simp)).hasFDerivAt).clm_apply
              (hUs' z hzW).hasFDerivAt)
          rw [h1.fderiv]
          simp [h0]
        have he := congrArg (fun p => (q i.2 (Pr i.1 z p) : ℂ)) (heq hzW)
        simp only [map_add, map_sum, Complex.ofReal_add, Complex.ofReal_sum, Pr,
          eigenProjection_apply_self (hNS (Fin.init z) hz.1.2) i.1.2, map_smul, smul_eq_mul,
          Complex.ofReal_mul] at he
        show conormalDeriv [3] (v i) z + (i.1.1 : ℂ) * v i z =
          ∑ i', (K i i' z * v i' z + ∑ μ, Q i i' μ z * conormalDeriv [μ] (v i') z)
        have hL : conormalDeriv [3] (v i) z =
            (q i.2 (Pr i.1 z (conormalDeriv [3] U z)) : ℂ) := by
          simp [conormalDeriv, hd]
        rw [hL]
        refine he.trans ?_
        rw [Fintype.sum_prod_type_right]
        simp only [Finset.sum_add_distrib, K, Q]
        congr 1
        · rw [show (q i.2 (eigenProjection S i.1.1 (N (Fin.init z)) (E z (U z))) : ℂ) =
            ∑ j, (q i.2 (Pr i.1 z (E z (b j))) : ℂ) * (q j (U z) : ℂ) from
              hexpand ((Pr i.1 z).comp (E z)) i.2 (U z)]
          simp only [← hsum, Finset.mul_sum]
        · rw [Finset.sum_congr rfl fun μ _ =>
            show (q i.2 (eigenProjection S i.1.1 (N (Fin.init z))
              (P μ z (conormalDeriv [μ] U z))) : ℂ) =
            ∑ j, (q i.2 (Pr i.1 z (P μ z (b j))) : ℂ) * (q j (conormalDeriv [μ] U z) : ℂ) from
              hexpand ((Pr i.1 z).comp (P μ z)) i.2 (conormalDeriv [μ] U z)]
          simp only [← hderiv _ _ z hzW, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_comm) M
  intro L M
  refine HasExpansionTo.of_overBoundary ?_
  have key : ∀ z, (L (U z) : ℂ) = ∑ j, (L (b j) : ℂ) * ∑ s, v (s, j) z := fun z => by
    simp only [hsum]
    rw [show L (U z) = L (∑ j, b.repr (U z) j • b j) by rw [b.sum_repr]]
    simp only [map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, q,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp only [key, Finset.mul_sum]
  exact HasExpansionTo.sum _ fun j _ => HasExpansionTo.sum _ fun s _ =>
    hasExpansionTo_mul hW' (hasExpansionTo_of_contDiffOn hW' contDiffOn_const)
      (fun N => hmain N (s, j)) M

end KapustinWitten
