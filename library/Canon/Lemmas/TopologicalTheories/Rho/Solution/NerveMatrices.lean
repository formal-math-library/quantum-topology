/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rho.Duality.NerveMatrix
import Canon.Lemmas.TopologicalTheories.Rho.Rank
import Canon.Lemmas.TopologicalFour.LTwoSignature.NerveCohomology

/-!
# Matrices of the complex of a fine nerve

The coboundary of twisted cochains of a fine nerve, the round trip through singular cochains and
the homotopy between the round trip and its square are twisted matrices of local operators on
based chains. Their augmentations are the integral coefficient matrices, which give the same
operators on cochains with trivial coefficients, and the passage between singular cochains and
cochains of the nerve is natural in equivariant maps of coefficients.

## Main definitions

* `FarTopology.Rho.cobdryMatrix`, `FarTopology.Rho.roundTripMatrix`,
  `FarTopology.Rho.homotopyMatrix`: the matrices.
* `FarTopology.Rho.extendLinearMap`: extension from the nerve as a map of right modules.

## Main results

* `FarTopology.Rho.roundTripMatrix_mul_self`: the round trip is idempotent up to homotopy.
-/

open Finsupp Matrix SingularSubdivision AlgebraicTopology MulOpposite
open TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rho

section Coefficients

variable {I J K : Type}

/-- The complex matrix of coefficients of an operator on based chains. -/
def coefficientMatrix (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) : Matrix I J ℂ :=
  (Duality.opBlock D).map (algebraMap ℚ ℂ)

/-- An entry of the matrix of coefficients. -/
theorem coefficientMatrix_apply (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) (i : I) (j : J) :
    coefficientMatrix D i j = ((D (single i 1) j : ℤ) : ℂ) := by
  simp [coefficientMatrix, Duality.opBlock]

/-- The coefficients of a sum. -/
theorem coefficientMatrix_add (D E : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) :
    coefficientMatrix (D + E) = coefficientMatrix D + coefficientMatrix E :=
  Matrix.ext fun i j => by simp [coefficientMatrix_apply]

/-- The coefficients of a composite are the product of the coefficients in the other order. -/
theorem coefficientMatrix_comp [Fintype J] (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ))
    (E : (J →₀ ℤ) →ₗ[ℤ] (K →₀ ℤ)) :
    coefficientMatrix (E ∘ₗ D) = coefficientMatrix D * coefficientMatrix E := by
  rw [coefficientMatrix, Duality.opBlock_comp, Matrix.map_mul, coefficientMatrix, coefficientMatrix]

/-- The coefficients of a local operator form a local matrix. -/
theorem isLocal_coefficientMatrix {X : Type} [PseudoMetricSpace X] {p : I → X} {q : J → X} {r : ℝ}
    {D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)}
    (h : ∀ i, ∀ j ∈ (D (single i 1)).support, dist (p i) (q j) ≤ r) :
    IsLocal p q r (coefficientMatrix D) := fun i j hij =>
  h i j (Finsupp.mem_support_iff.2 fun h0 => hij (by simp [coefficientMatrix_apply, h0]))

variable {X : Type} {Γ : Type} [Group Γ] {c : X → X → Γ} {p : I → X} {q : J → X}

/-- Twisting is additive. -/
theorem twist_add (A B : Matrix I J ℂ) : twist c p q (A + B) = twist c p q A + twist c p q B :=
  Matrix.ext fun i j => by simp [twist]

/-- The twist of zero. -/
theorem twist_zero : twist c p q (0 : Matrix I J ℂ) = 0 :=
  Matrix.ext fun i j => by simp [twist]

/-- The augmentation of a twisted matrix is the matrix. -/
theorem map_twist (A : Matrix I J ℂ) :
    (twist c p q A).map (MonoidAlgebra.lift ℂ ℂ Γ 1) = A :=
  Matrix.ext fun i j => by simp [twist]

/-- A map on functions on a finite type that is linear on the right is a row. -/
theorem linearMap_apply_eq_dotProduct {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (L : (ι → R) →ₗ[Rᵐᵒᵖ] R) (φ : ι → R) : L φ = (fun t => L (Pi.single t 1)) ⬝ᵥ φ := by
  have h : φ = ∑ t, op (φ t) • (Pi.single t 1 : ι → R) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  simp [dotProduct]

end Coefficients

variable {X : Type} [MetricSpace X] {ε : ℝ} (N : Nerve X ε) (n : ℕ)

/-- Straightening a tuple and taking nearest tuples. -/
def roundTrip : (N.Tuple n →₀ ℤ) →ₗ[ℤ] (N.Tuple n →₀ ℤ) := N.toTuples n ∘ₗ N.ofTuples n

/-- The homotopy between the round trip and its square. -/
def roundTripHomotopy : (N.Tuple n →₀ ℤ) →ₗ[ℤ] (N.Tuple (n + 1) →₀ ℤ) :=
  N.toTuples (n + 1) ∘ₗ N.retractionHomotopy n ∘ₗ N.ofTuples n

/-- The round trip is a chain map. -/
theorem tupleBdry_comp_roundTrip :
    N.tupleBdry n ∘ₗ roundTrip N (n + 1) = roundTrip N n ∘ₗ N.tupleBdry n :=
  LinearMap.ext fun d => by
    simp [roundTrip, N.tupleBdry_toTuples, N.sbdry_ofTuples]

/-- The square of the round trip differs from it by a homotopy. -/
theorem roundTrip_comp_roundTrip :
    roundTrip N (n + 1) ∘ₗ roundTrip N (n + 1) = roundTrip N (n + 1) +
      (N.tupleBdry (n + 1) ∘ₗ roundTripHomotopy N (n + 1) +
        roundTripHomotopy N n ∘ₗ N.tupleBdry n) :=
  LinearMap.ext fun d => by
    simp only [roundTrip, roundTripHomotopy, LinearMap.comp_apply, LinearMap.add_apply,
      N.ofTuples_toTuples, map_add, N.tupleBdry_toTuples, N.sbdry_ofTuples]

/-- The round trip moves tuples by at most three times the scale. -/
theorem dist_le_of_mem_roundTrip {w v : N.Tuple n}
    (hv : v ∈ (roundTrip N n (single w 1)).support) :
    dist (N.tuplePos w) (N.tuplePos v) ≤ 3 * ε := by
  rw [roundTrip, LinearMap.comp_apply, N.ofTuples_single] at hv
  have h := N.dist_le_of_mem_toTuples (d := 2 * ε)
    (Twisted.dist_le_of_isSmall (N.isSmall_realise le_rfl w)) hv
  rw [Twisted.simplexPos, N.realise_vertex w.2] at h
  exact h.trans (by linarith)

/-- The homotopy moves tuples by at most eight times the scale. -/
theorem dist_le_of_mem_roundTripHomotopy (hε : 0 < ε) {w : N.Tuple n} {v : N.Tuple (n + 1)}
    (hv : v ∈ (roundTripHomotopy N n (single w 1)).support) :
    dist (N.tuplePos w) (N.tuplePos v) ≤ 8 * ε := by
  classical
  rw [roundTripHomotopy, LinearMap.comp_apply, LinearMap.comp_apply, N.ofTuples_single,
    ← (N.retractionHomotopy n (single (N.realise w.1) 1)).sum_single, map_finsuppSum] at hv
  obtain ⟨τ, hτ, hvτ⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hv)
  rw [← smul_single_one, map_smul] at hvτ
  obtain ⟨h1, h2⟩ := N.dist_le_of_mem_retractionHomotopy hε (d := 2 * ε)
    (Twisted.dist_le_of_isSmall (N.isSmall_realise le_rfl w)) hτ
  have h3 := N.dist_le_of_mem_toTuples (d := 4 * ε) (fun t u => (h1 t u).trans (by linarith))
    (Finsupp.support_smul hvτ)
  rw [Twisted.simplexPos, N.realise_vertex w.2] at h2
  exact (dist_triangle _ (Twisted.simplexPos τ) _).trans (by
    linarith [show dist (N.tuplePos w) (Twisted.simplexPos τ) ≤ 2 * ε + ε from h2])

/-- The boundary operator is local. -/
theorem isLocal_tupleBdry :
    IsLocal N.tuplePos N.tuplePos ε (coefficientMatrix (N.tupleBdry n)) :=
  isLocal_coefficientMatrix fun _ _ hv => N.dist_le_of_mem_tupleBdry hv

/-- The round trip is local. -/
theorem isLocal_roundTrip :
    IsLocal N.tuplePos N.tuplePos (3 * ε) (coefficientMatrix (roundTrip N n)) :=
  isLocal_coefficientMatrix fun _ _ hv => dist_le_of_mem_roundTrip N n hv

/-- The homotopy is local. -/
theorem isLocal_roundTripHomotopy (hε : 0 < ε) :
    IsLocal N.tuplePos N.tuplePos (8 * ε) (coefficientMatrix (roundTripHomotopy N n)) :=
  isLocal_coefficientMatrix fun _ _ hv => dist_le_of_mem_roundTripHomotopy N n hε hv

variable {Γ : Type} [Group Γ] (c : X → X → Γ)

/-- The matrix of the coboundary of twisted cochains of the nerve. -/
def cobdryMatrix : Matrix (N.Tuple (n + 1)) (N.Tuple n) (MonoidAlgebra ℂ Γ) :=
  twist c N.tuplePos N.tuplePos (coefficientMatrix (N.tupleBdry n))

/-- The matrix of the round trip on twisted cochains of the nerve. -/
def roundTripMatrix : Matrix (N.Tuple n) (N.Tuple n) (MonoidAlgebra ℂ Γ) :=
  twist c N.tuplePos N.tuplePos (coefficientMatrix (roundTrip N n))

/-- The matrix of the homotopy on twisted cochains of the nerve. -/
def homotopyMatrix : Matrix (N.Tuple n) (N.Tuple (n + 1)) (MonoidAlgebra ℂ Γ) :=
  twist c N.tuplePos N.tuplePos (coefficientMatrix (roundTripHomotopy N n))

variable {c} {ρ : ℝ} (hε : 0 < ε) (hρ : 12 * ε ≤ ρ) (hc : IsLocalCocycle ρ c)
include hε hρ hc

/-- The coboundary matrices compose to zero. -/
theorem cobdryMatrix_mul_self : cobdryMatrix N (n + 1) c * cobdryMatrix N n c = 0 := by
  rw [cobdryMatrix, cobdryMatrix,
    ← twist_mul hc (isLocal_tupleBdry N (n + 1)) (isLocal_tupleBdry N n) hε.le hε.le (by linarith),
    ← coefficientMatrix_comp,
    show N.tupleBdry n ∘ₗ N.tupleBdry (n + 1) = 0 from LinearMap.ext N.tupleBdry_tupleBdry,
    show coefficientMatrix (0 : (N.Tuple (n + 2) →₀ ℤ) →ₗ[ℤ] (N.Tuple n →₀ ℤ)) = 0 from
      Matrix.ext fun _ _ => by simp [coefficientMatrix_apply], twist_zero]

/-- The round trip commutes with the coboundary. -/
theorem roundTripMatrix_mul_cobdryMatrix :
    roundTripMatrix N (n + 1) c * cobdryMatrix N n c =
      cobdryMatrix N n c * roundTripMatrix N n c := by
  have h3 : (0 : ℝ) ≤ 3 * ε := by positivity
  rw [cobdryMatrix, roundTripMatrix, roundTripMatrix,
    ← twist_mul hc (isLocal_roundTrip N (n + 1)) (isLocal_tupleBdry N n) h3 hε.le (by linarith),
    ← twist_mul hc (isLocal_tupleBdry N n) (isLocal_roundTrip N n) hε.le h3 (by linarith),
    ← coefficientMatrix_comp, ← coefficientMatrix_comp, tupleBdry_comp_roundTrip]

/-- The square of the round trip differs from it by a homotopy. -/
theorem roundTripMatrix_mul_self :
    roundTripMatrix N (n + 1) c * roundTripMatrix N (n + 1) c = roundTripMatrix N (n + 1) c +
      (homotopyMatrix N (n + 1) c * cobdryMatrix N (n + 1) c +
        cobdryMatrix N n c * homotopyMatrix N n c) := by
  have h3 : (0 : ℝ) ≤ 3 * ε := by positivity
  have h8 : (0 : ℝ) ≤ 8 * ε := by positivity
  rw [cobdryMatrix, cobdryMatrix, roundTripMatrix, homotopyMatrix, homotopyMatrix,
    ← twist_mul hc (isLocal_roundTrip N (n + 1)) (isLocal_roundTrip N (n + 1)) h3 h3
      (by linarith),
    ← twist_mul hc (isLocal_roundTripHomotopy N (n + 1) hε) (isLocal_tupleBdry N (n + 1)) h8 hε.le
      (by linarith),
    ← twist_mul hc (isLocal_tupleBdry N n) (isLocal_roundTripHomotopy N n hε) hε.le h8
      (by linarith),
    ← coefficientMatrix_comp, ← coefficientMatrix_comp, ← coefficientMatrix_comp, ← twist_add,
    ← twist_add, ← coefficientMatrix_add, ← coefficientMatrix_add, roundTrip_comp_roundTrip]

omit hε hρ hc in
/-- The coboundary matrix gives the coboundary of the nerve. -/
theorem cobdryMatrix_mulVec (φ : N.Tuple n → MonoidAlgebra ℂ Γ) :
    cobdryMatrix N n c *ᵥ φ = N.tupleCobdry (groupAlgebraAct Γ) c φ :=
  (pullback_eq_twist_mulVec _ _ (groupAlgebraAct Γ) groupAlgebraAct_apply φ).symm

variable {a : singularCochain X Γ 1} (hac : Twisted.IsEdgeValue ρ c a) (ha : Twisted.IsCocycle a)
include hac ha

/-- The round trip matrix gives restriction after extension. -/
theorem roundTripMatrix_mulVec (φ : N.Tuple n → MonoidAlgebra ℂ Γ) :
    roundTripMatrix N n c *ᵥ φ = N.restrictCochain (groupAlgebraAct Γ) c
      (N.extendCochain (groupAlgebraAct Γ) c a φ) := by
  rw [N.restrictCochain_extendCochain hε (by linarith) hc hac ha]
  exact (pullback_eq_twist_mulVec _ _ (groupAlgebraAct Γ) groupAlgebraAct_apply φ).symm

omit hε hρ hc hac ha

omit [MetricSpace X] [Group Γ] in
/-- With trivial coefficients the twisted pullback is the product with the coefficients. -/
theorem pullback_one_eq_mulVec {G I J : Type} [Group G] [Fintype J] (c : X → X → G) (p : I → X)
    (q : J → X) (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) (x : J → ℂ) :
    pullback (1 : G →* AddMonoid.End ℂ) c p q D x = coefficientMatrix D *ᵥ x := by
  funext i
  refine (Finsupp.sum_fintype _ (fun j (m : ℤ) => m • (1 : G →* AddMonoid.End ℂ) (c (p i) (q j))
    (x j)) fun _ => zero_smul ℤ _).trans ?_
  simp [coefficientMatrix_apply, mulVec, dotProduct, zsmul_eq_mul]

/-- The augmented coboundary matrix gives the coboundary of the nerve with trivial coefficients. -/
theorem map_cobdryMatrix_mulVec (x : N.Tuple n → ℂ) :
    (cobdryMatrix N n c).map (MonoidAlgebra.lift ℂ ℂ Γ 1) *ᵥ x =
      N.tupleCobdry (1 : Γ →* AddMonoid.End ℂ) c x := by
  rw [cobdryMatrix, map_twist, Nerve.tupleCobdry, pullback_one_eq_mulVec]

include hε hρ hc hac ha in
/-- The augmented round trip matrix gives restriction after extension with trivial coefficients. -/
theorem map_roundTripMatrix_mulVec (x : N.Tuple n → ℂ) :
    (roundTripMatrix N n c).map (MonoidAlgebra.lift ℂ ℂ Γ 1) *ᵥ x =
      N.restrictCochain (1 : Γ →* AddMonoid.End ℂ) c
        (N.extendCochain (1 : Γ →* AddMonoid.End ℂ) c a x) := by
  rw [roundTripMatrix, map_twist, N.restrictCochain_extendCochain hε (by linarith) hc hac ha,
    pullback_one_eq_mulVec, roundTrip]

/-- The twisted coboundary with trivial coefficients is the singular coboundary. -/
theorem cobdry_one_eq_singularCoboundary {Y : Type} [TopologicalSpace Y] {G : Type} [Group G]
    (b : singularCochain Y G 1) (f : singularCochain Y ℂ n) :
    Twisted.cobdry (1 : G →* AddMonoid.End ℂ) b f = singularCoboundary ℂ Y ℂ n f := by
  funext σ
  simp [Twisted.cobdry, Twisted.bdryOne, Twisted.ev, singularCoboundary, zsmul_eq_mul]

section Naturality

variable {M M' : Type} [AddCommGroup M] [AddCommGroup M'] {act : Γ →* AddMonoid.End M}
  {act' : Γ →* AddMonoid.End M'} (f : M →+ M') (hf : ∀ g m, f (act g m) = act' g (f m))
include hf

/-- Twisted values are natural in the coefficients. -/
theorem map_ev {Y : Type} [TopologicalSpace Y] {m : ℕ} (φ : Twisted.Simplex Y m → M)
    (d : Twisted.Chain Y Γ m) :
    f (Twisted.ev act φ d) = Twisted.ev act' (f ∘ φ) d := by
  simp [Twisted.ev, Finsupp.linearCombination_apply, map_finsuppSum, hf]

omit [MetricSpace X] in
/-- Twisted pullbacks are natural in the coefficients. -/
theorem map_pullback {I J : Type} (p : I → X) (q : J → X) (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ))
    (φ : J → M) :
    f ∘ pullback act c p q D φ = pullback act' c p q D (f ∘ φ) := by
  funext i
  simp [pullback, map_finsuppSum, hf]

/-- Extension from the nerve is natural in the coefficients. -/
theorem map_extendCochain (a : singularCochain X Γ 1) (φ : N.Tuple n → M) :
    f ∘ N.extendCochain act c a φ = N.extendCochain act' c a (f ∘ φ) := by
  funext σ
  simp only [Function.comp_apply, Nerve.extendCochain, Twisted.smallCochain, map_ev f hf]
  exact congrArg (fun ψ => Twisted.ev act' ψ _)
    (funext fun τ => congrFun (map_pullback (c := c) f hf _ _ _ φ) _)

end Naturality

/-- The augmentation ignores the action of the group. -/
theorem lift_one_groupAlgebraAct (g : Γ) (m : MonoidAlgebra ℂ Γ) :
    MonoidAlgebra.lift ℂ ℂ Γ 1 (groupAlgebraAct Γ g m) =
      (1 : Γ →* AddMonoid.End ℂ) g (MonoidAlgebra.lift ℂ ℂ Γ 1 m) := by
  simp

variable (a c) in
/-- Extension from the nerve as a map of right modules over the group algebra. -/
def extendLinearMap : (N.Tuple n → MonoidAlgebra ℂ Γ) →ₗ[(MonoidAlgebra ℂ Γ)ᵐᵒᵖ]
    singularCochain X (MonoidAlgebra ℂ Γ) n where
  toFun φ := N.extendCochain (groupAlgebraAct Γ) c a φ
  map_add' φ ψ := by
    simp only [Nerve.extendCochain]
    rw [← Twisted.smallCochain_add]
    exact congrArg _ (funext fun σ => congrFun (pullback_add_cochain _ _ _ _ _) _)
  map_smul' r φ := extendCochain_mul_right N c φ r.unop

/-- The linear map is extension from the nerve. -/
@[simp] theorem extendLinearMap_apply (φ : N.Tuple n → MonoidAlgebra ℂ Γ) :
    extendLinearMap N n c a φ = N.extendCochain (groupAlgebraAct Γ) c a φ := rfl

end FarTopology.Rho

end
