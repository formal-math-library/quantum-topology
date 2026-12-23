/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rank.Duality.Closed
import Canon.Lemmas.TopologicalTheories.Rho.CubeLocality
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Additivity
import Canon.Lemmas.TopologicalTheories.Rho.Rank
import Canon.Lemmas.TopologicalTheories.Rho.Solution.Fractions
import Canon.Lemmas.TopologicalFour.LTwoSignature.Fractions

/-!
# Non-degeneracy on closed three-manifolds

Let a twisted cocycle of degree two on a closed three-manifold pair to zero with the cocycles of
degree one on a locally generating cycle.  On a fine nerve the functional it gives annihilates the
kernel of the coboundary, so over the fractions of the group algebra it is a combination of rows of
the coboundary; a common denominator makes it the values of a twisted boundary, and the twisted
inverse of the cup product makes the multiple of the cocycle exact.

## Main results

* `FarTopology.Rho.exists_vecMul_eq_mul_of_annihilates`: rows that annihilate a kernel, over the
  group algebra.
* `FarTopology.Rho.isSeamNondegenerate`: the non-degeneracy.
-/

open Matrix Finsupp AlgebraicTopology GroupRing MulOpposite
open TopManifold TopManifold.IsEquivariantL2Signature
open TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank
open FarTopology.Rank FarTopology.Rho.Duality
open scoped nonZeroDivisors

noncomputable section

namespace FarTopology.Rho

variable {Γ : Type} [Group Γ] [NoZeroDivisors (MonoidAlgebra ℂ Γ)]

/-- A row that annihilates the kernel of a matrix over the group algebra is, up to a nonzero
factor, a combination of its rows. -/
theorem exists_vecMul_eq_mul_of_annihilates (hΓ : HasFolnerSets Γ) {μ κ : Type} [Fintype μ]
    [Fintype κ] (D : Matrix μ κ (MonoidAlgebra ℂ Γ)) (r : κ → MonoidAlgebra ℂ Γ)
    (h : ∀ V, D *ᵥ V = 0 → r ⬝ᵥ V = 0) :
    ∃ d ≠ 0, ∃ g, g ᵥ* D = fun j => d * r j := by
  classical
  obtain ⟨K, _, φ, hφ, hden⟩ : ∃ (K : Type) (_ : DivisionRing K)
      (φ : MonoidAlgebra ℂ Γ →+* K),
      Function.Injective φ ∧ ∀ x : K, ∃ d ≠ 0, ∃ r, φ d * x = φ r := by
    let := oreSet (k := ℂ) hΓ
    refine ⟨OreLocalization (MonoidAlgebra ℂ Γ)⁰ (MonoidAlgebra ℂ Γ), inferInstance,
      OreLocalization.numeratorRingHom, OreLocalization.numeratorHom_inj inf_le_left, fun x => ?_⟩
    induction x using OreLocalization.ind with
    | _ r s => exact ⟨s, nonZeroDivisors.coe_ne_zero s, r, OreLocalization.mul_cancel⟩
  obtain ⟨y, hy⟩ := exists_vecMul_eq_of_forall (D.map φ) (φ ∘ r) fun x hx => by
    obtain ⟨s, hs, hsx⟩ := exists_common_right_denominator hΓ hφ hden Finset.univ x
    choose V hV using fun i => hsx i (Finset.mem_univ i)
    have hDV : D *ᵥ V = 0 := funext fun i => hφ <| by
      have h1 := congrArg (· * φ s) (congrFun hx i)
      simp only [mulVec, dotProduct, Matrix.map_apply, Finset.sum_mul, mul_assoc, hV,
        Pi.zero_apply, zero_mul] at h1
      simp only [mulVec, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero, h1]
    have h1 : ((φ ∘ r) ⬝ᵥ x) * φ s = 0 := by
      simp only [dotProduct, Finset.sum_mul, mul_assoc, hV, Function.comp_apply]
      simp only [← map_mul, ← map_sum]
      exact (congrArg φ (h V hDV)).trans (map_zero φ)
    exact (mul_eq_zero.1 h1).resolve_right ((map_ne_zero_iff φ hφ).2 hs)
  obtain ⟨d, hd, hdy⟩ := exists_common_denominator hden Finset.univ y
  choose g hg using fun i => hdy i (Finset.mem_univ i)
  refine ⟨d, hd, g, funext fun j => hφ ?_⟩
  have h1 := congrArg (φ d * ·) (congrFun hy j)
  simp only [vecMul, dotProduct, Matrix.map_apply, Finset.mul_sum, ← mul_assoc, hg,
    Function.comp_apply] at h1
  simp only [vecMul, dotProduct, map_sum, map_mul, h1]

omit [NoZeroDivisors (MonoidAlgebra ℂ Γ)] in
/-- The values of a twisted boundary vanish on twisted cocycles. -/
theorem apply_eq_zero_of_mem_boundaryFunctionals {X : Type} [TopologicalSpace X]
    {a : singularCochain X Γ 1} {n : ℕ}
    {F : singularCochain X (MonoidAlgebra ℂ Γ) n → MonoidAlgebra ℂ Γ}
    (hF : F ∈ boundaryFunctionals a n) {ψ : singularCochain X (MonoidAlgebra ℂ Γ) n}
    (hψ : equivariantCoboundary a ψ = 0) : F ψ = 0 := by
  obtain ⟨C, hC⟩ := mem_boundaryFunctionals.1 hF
  rw [hC, hψ]
  clear hC hF
  induction C using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Pi.add_apply, hf, hg, add_zero]
  | single σ r => simp [chainValue_single]

/-- **Non-degeneracy of a closed three-manifold.** A twisted cocycle of degree two that pairs to
zero with the cocycles of degree one is exact up to a nonzero factor. -/
theorem isSeamNondegenerate {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [SecondCountableTopology M]
    (hM : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ Φ.source)
    {zM : singularChain M 3} (hz : IsLocallyGenerating zM) (hΓ : HasFolnerSets Γ)
    {a : singularCochain M Γ 1} (ha : IsGroupCocycle a) : IsSeamNondegenerate a zM := by
  classical
  intro y hy horth
  rcases isEmpty_or_nonempty M with hM' | hM'
  · exact ⟨1, one_ne_zero, 0,
      funext fun σ => isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))⟩
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have hman : IsTopologicalManifold 3 M :=
    ⟨inferInstance, inferInstance, fun x => Or.inl (hM x)⟩
  have ha' := isCocycle_of_isGroupCocycle ha
  obtain ⟨ρ, hρ, c, hc, hac⟩ := exists_pairCocycle hman ha'
  obtain ⟨ε₀, hε₀, hε⟩ := exists_leftInverse (d := 2) hM hz (by norm_num [cupSign])
    (show 0 < ρ / 4 by positivity)
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = min ε₀ (ρ / 16) := ⟨_, rfl⟩
  have hεpos : 0 < ε := hεdef ▸ lt_min hε₀ (by positivity)
  have hερ : ε ≤ ρ / 16 := hεdef ▸ min_le_right _ _
  obtain ⟨N⟩ := exists_nerve hman hεpos
  obtain ⟨χ, H, E, hχ, hH, hdχ, hinv, hE⟩ := hε ε N hεpos (hεdef ▸ min_le_left _ _)
  have hρ8 : 8 * ε ≤ ρ := by linarith
  have hy' : Twisted.cobdry (groupAlgebraAct Γ) a y = 0 := by
    rw [← equivariantCoboundary_eq_cobdry ha, hy]
  obtain ⟨η, hη⟩ := N.exists_extendCochain_restrictCochain hεpos hρ8 hc hac ha' hy'
  set u := N.restrictCochain (groupAlgebraAct Γ) c y with hudef
  have hu : N.tupleCobdry (groupAlgebraAct Γ) c u = 0 := by
    rw [hudef, ← N.restrictCochain_cobdry hεpos hρ8 hc hac ha', hy']
    exact pullback_zero_cochain _ _ _
  -- the functional of `y` on the nerve
  let Pu : N.Tuple 1 → MonoidAlgebra ℂ Γ := fun v =>
    ∑ w, MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
      ((cupBlock N (smallCycle N zM) (N.toTuples 1) (N.toTuples 2) v w : ℚ) : ℂ) * u w
  let D : Matrix (N.Tuple 2) (N.Tuple 1) (MonoidAlgebra ℂ Γ) := Matrix.of fun x v =>
    MonoidAlgebra.single (c (N.tuplePos x) (N.tuplePos v))
      ((opBlock (N.tupleBdry 1) x v : ℚ) : ℂ)
  have hann : ∀ V, D *ᵥ V = 0 → (fun v => adjointElement (Pu v)) ⬝ᵥ V = 0 := by
    intro V hV
    have hV' : N.tupleCobdry (groupAlgebraAct Γ) c V = 0 := by
      rw [← hV]
      exact funext fun x => tupleCobdry_apply V x
    set ψ := N.extendCochain (groupAlgebraAct Γ) c a V with hψdef
    have hψ : equivariantCoboundary a ψ = 0 := by
      rw [equivariantCoboundary_eq_cobdry ha, hψdef,
        N.cobdry_extendCochain hεpos hρ8 hc hac ha', hV']
      funext σ
      simp [Nerve.extendCochain, Twisted.smallCochain, pullback_zero_cochain, Twisted.ev,
        linearCombination_apply]
    have h1 := apply_eq_zero_of_mem_boundaryFunctionals
      (cupValue_smallCycle_sub_mem ha N (p := 1) (q := 1) hz.1 hy) hψ
    have h2 := apply_eq_zero_of_mem_boundaryFunctionals
      (cupValue_coboundary_right_mem ha (p := 1) (q := 1)
        (singularChainBoundary_smallCycle N hz.1) η) hψ
    simp only [horth ψ hψ, sub_zero] at h1
    have h3 : cupValue a 1 2 3 (smallCycle N zM) ψ
        (N.extendCochain (groupAlgebraAct Γ) c a u) = 0 := by
      rw [hη, map_add, ← equivariantCoboundary_eq_cobdry ha]
      exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
    rw [hψdef, cupValue_extendCochain N hρ8 hc hac] at h3
    simp only [← Finset.mul_sum] at h3
    have h4 := congrArg adjointAddHom h3
    simp only [map_sum, map_zero, adjointAddHom_apply, adjointElement_mul,
      adjointElement_adjointElement] at h4
    simpa only [dotProduct, Pu, map_sum, ← adjointAddHom_apply] using h4
  obtain ⟨d, hd, g, hg⟩ := exists_vecMul_eq_mul_of_annihilates hΓ D _ hann
  set t := adjointElement d with ht
  have hcap : ∀ v : N.Tuple 1,
      ∑ w, MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
          ((cupBlock N (smallCycle N zM) (N.toTuples 1) (N.toTuples (1 + 1)) v w : ℚ) : ℂ) *
            (u w * t) =
        ∑ x, MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos x))
          ((opBlock (N.tupleBdry 1) x v : ℚ) : ℂ) * adjointElement (g x) := fun v => by
    have h1 := congrArg adjointAddHom (congrFun hg v)
    simp only [vecMul, dotProduct, map_sum, adjointAddHom_apply, adjointElement_mul,
      adjointElement_adjointElement, ← ht] at h1
    simp only [← mul_assoc, ← Finset.sum_mul]
    refine h1.symm.trans (Finset.sum_congr rfl fun x _ => ?_)
    rw [show D x v = MonoidAlgebra.single _ _ from rfl, adjointElement_single, map_ratCast]
    rcases eq_or_ne (opBlock (N.tupleBdry 1) x v) 0 with h0 | h0
    · simp [h0]
    · rw [Rho.localCocycle_swap hc hρ.le
        ((N.dist_le_of_mem_tupleBdry (mem_support_of_opBlock h0)).trans (by linarith))]
  have hu' : N.tupleCobdry (groupAlgebraAct Γ) c (fun w => u w * t) = 0 := funext fun x => by
    refine (pullback_mul_right c _ _ _ u t x).trans ?_
    rw [show pullback _ _ _ _ _ u x = 0 from congrFun hu x, zero_mul, Pi.zero_apply]
  obtain ⟨F, hF⟩ := exists_tupleCobdry_eq_roundTrip hεpos.le hc (p := 1) (q := 1) rfl zM
    (by positivity) (by linarith) hχ hH hdχ hinv hE hu' _ hcap
  have hc' : Twisted.cobdry (groupAlgebraAct Γ) a (N.extendCochain (groupAlgebraAct Γ) c a u) =
      0 := by
    rw [hη, Twisted.cobdry_add, Twisted.cobdry_cobdry _ ha', hy', add_zero]
  obtain ⟨θ, hθ⟩ := N.exists_extendCochain_restrictCochain hεpos hρ8 hc hac ha' hc'
  have hF' : N.tupleCobdry (groupAlgebraAct Γ) c F = fun w =>
      N.restrictCochain (groupAlgebraAct Γ) c
        (N.extendCochain (groupAlgebraAct Γ) c a u) w * t := by
    rw [hF, N.restrictCochain_extendCochain hεpos hρ8 hc hac ha']
    exact funext fun w => pullback_mul_right c _ _ _ u t w
  have key : equivariantCoboundary a (N.extendCochain (groupAlgebraAct Γ) c a F) =
      op t • (y + equivariantCoboundary a η + equivariantCoboundary a θ) := by
    rw [equivariantCoboundary_eq_cobdry ha, N.cobdry_extendCochain hεpos hρ8 hc hac ha', hF',
      extendCochain_mul_right, hθ, hη, equivariantCoboundary_eq_cobdry ha,
      equivariantCoboundary_eq_cobdry ha]
    rfl
  refine ⟨t, fun h0 => hd (adjointElement_eq_zero.1 h0),
    N.extendCochain (groupAlgebraAct Γ) c a F - op t • (η + θ), ?_⟩
  rw [← twistedCoboundary_apply, map_sub, map_smul, map_add]
  simp only [twistedCoboundary_apply, key, smul_add]
  abel

end FarTopology.Rho

end
