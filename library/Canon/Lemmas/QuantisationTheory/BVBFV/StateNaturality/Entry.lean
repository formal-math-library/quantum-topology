/-
The state is linear across residual coordinates of one kind.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Kind
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeProduct

/-!
# A residual variable as a sum of others

If the form of a residual variable is the sum of the forms of finitely many variables of its
component, side and degree, the value of the state on a list with that variable is the sum of its
values with each of the others in its place, and the integrals converge if those do.

## Main definitions

* `QuantisationTheory.BVBFV.ConvergesAt`: absolute convergence of the integrals at one list.
* `QuantisationTheory.BVBFV.IsFormSum`: the residual form of a variable is such a sum.

## Main results

* `QuantisationTheory.BVBFV.feynmanState_eq_sum_of_isFormSum`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

/-- The residual form of `z` is the sum of those of the variables `ys`, in one degree. -/
def IsFormSum (z : (G.variables ι).Point) {J : Type*} [Fintype J]
    (ys : J → (G.variables ι).Point) : Prop :=
  ∀ x : M, ∃ q : ℕ, ∃ A : J → EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ,
    residualForm (G := G) (l := [z]) 0 x = ⟨q, ∑ j, A j⟩ ∧
      ∀ j, residualForm (G := G) (l := [ys j]) 0 x = ⟨q, A j⟩

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

variable (V G oM oN) in
/-- The integrals of the coefficients of the state on the list converge absolutely. -/
def ConvergesAt (l : List (G.variables ι).Point) : Prop :=
  ∀ (k : ℕ) (τ : Fin k → V.Monomial) (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length),
    IsGraph V G τ l P → IsConfigurationIntegrable oM oN (graphIntegrand V G τ l P)

/-- **The state is linear across coordinates of one kind.** -/
theorem feynmanState_eq_sum_of_isFormSum (pre post : List (G.variables ι).Point)
    {z : (G.variables ι).Point} (hz : CompositeIndex.block? z.1 = none) {J : Type*} [Fintype J]
    {ys : J → (G.variables ι).Point} (hk : ∀ j, IsSameKind (ys j) z) (hform : IsFormSum z ys)
    (hconv : ∀ j, ConvergesAt V G oM oN (pre ++ ys j :: post)) :
    ConvergesAt V G oM oN (pre ++ z :: post) ∧
      feynmanState V G oM oN (pre ++ z :: post) =
        ∑ j, feynmanState V G oM oN (pre ++ ys j :: post) := by
  classical
  set l := pre ++ z :: post
  let a : Fin l.length := ⟨pre.length, by simp [l]⟩
  have hget : l.get a = z := by simp [l, a]
  have hset : ∀ y : (G.variables ι).Point, l.set a.1 y = pre ++ y :: post := fun y => by
    simp [l, a]
  have hzk : IsSameKind z (l.get a) := .of_index_eq (by rw [hget])
  have hyk : ∀ j, IsSameKind (ys j) (l.get a) := fun j => hget.symm ▸ hk j
  -- one graph: the integrand with `z` at its slot is the sum of those with the others there
  have key : ∀ (k : ℕ) (τ : Fin k → V.Monomial)
      (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length), IsGraph V G τ l P →
      IsConfigurationIntegrable oM oN (graphIntegrand V G τ (l.set a.1 z)
        (graphTransport V (boundaryPositions_setPositions hzk.block)
          (block_setPositions hzk.block) τ P)) ∧
      graphWeight V G oM oN τ (l.set a.1 z)
        (graphTransport V (boundaryPositions_setPositions hzk.block)
          (block_setPositions hzk.block) τ P) =
      ∑ j, graphWeight V G oM oN τ (l.set a.1 (ys j))
        (graphTransport V (boundaryPositions_setPositions (hyk j).block)
          (block_setPositions (hyk j).block) τ P) := by
    intro k τ P hP
    obtain ⟨s, hs, hsa⟩ := exists_slot_of_position hP a
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hs
    rcases s with (v | b) | h
    · simp [slotPosition] at hsa
    · have hb := isSome_block_boundaryPositions (G := G) (l := l) b
      rw [Option.some.inj hsa, hget, hz] at hb
      simp at hb
    have hint : ∀ j, IsConfigurationIntegrable oM oN (entryIntegrand P A B (Sum.inr h) (ys j)) :=
      fun j => by
      have hj := (hset (ys j)).symm ▸ hconv j
      have hQ := hj k τ _ ((isGraph_setKind (hyk j) P).mpr hP)
      rwa [funext fun x => funext fun y => funext fun w =>
          graphIntegrand_setKind (hyk j) hP hAB hsa x y w,
        isConfigurationIntegrable_cast oM oN
          (boundaryCount_relabel (boundaryPositions_setPositions (hyk j).block))] at hQ
    have hI : entryIntegrand P A B (Sum.inr h) z = fun x y w =>
        ∑ j, entryIntegrand P A B (Sum.inr h) (ys j) x y w := by
      funext x y w
      obtain ⟨q, F, e₀, e₁⟩ := hform (h.point x y)
      have hs₀ : slotVariableForm x y z (Sum.inr h) =
          ⟨q, ∑ j, (F j).compContinuousLinearMap (h.pointDeriv y)⟩ := by
        rw [slotVariableForm, e₀]
        exact congrArg (Sigma.mk q) (ContinuousAlternatingMap.ext fun u => by simp)
      have hs₁ : ∀ j, slotVariableForm x y (ys j) (Sum.inr h) =
          ⟨q, (F j).compContinuousLinearMap (h.pointDeriv y)⟩ := fun j => by
        rw [slotVariableForm, e₁ j]; rfl
      simp only [entryIntegrand, hs₀, hs₁, wedgeValue_sum, Complex.ofReal_sum, Finset.mul_sum]
    obtain ⟨hint₀, heq⟩ := configurationIntegral_finsetSum Finset.univ _ fun j _ => hint j
    constructor
    · rw [funext fun x => funext fun y => funext fun w =>
          graphIntegrand_setKind hzk hP hAB hsa x y w,
        isConfigurationIntegrable_cast oM oN
          (boundaryCount_relabel (boundaryPositions_setPositions hzk.block)), hI]
      exact hint₀
    · rw [(graphWeight_setKind hzk hP hAB hsa).1, hI, heq, Finset.mul_sum]
      simp only [fun j => (graphWeight_setKind (oM := oM) (oN := oN) (hyk j) hP hAB hsa).1,
        hbarMonomial, map_sum, Finset.sum_mul]
  refine ⟨?_, ?_⟩
  · rw [show l = l.set a.1 z from (hset z).symm]
    intro k τ Q hQ
    obtain ⟨P, rfl⟩ := (graphTransport V (boundaryPositions_setPositions hzk.block)
      (block_setPositions hzk.block) τ).surjective Q
    exact (key k τ P ((isGraph_setKind hzk P).mp hQ)).1
  ext1 K
  simp only [← hset, map_sum]
  refine (congrArg (fun m => PowerSeries.coeff K (feynmanState V G oM oN m))
    (hset z).symm).trans ?_
  rw [coeff_feynmanState_setKind hzk]
  rw [Finset.sum_congr rfl fun j _ => coeff_feynmanState_setKind (hyk j) K, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun P hP => (key K τ P (Finset.mem_filter.1 hP).2).2

end QuantisationTheory.BVBFV
