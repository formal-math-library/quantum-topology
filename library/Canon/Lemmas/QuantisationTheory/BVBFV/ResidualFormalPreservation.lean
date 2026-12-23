/-
The boundary operator of a space of residual fields keeps the symmetric functionals.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualSquareKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricKernel

/-!
# `Ω` keeps the formal functionals symmetric in the letters

The perturbation of `Ω` on the states with test coordinates is given by the master equation, so it
is symmetric there.  So the values of its kernel are symmetric on all formal functionals symmetric
in the letters, as those of every such field of constants and words.

## Main results

* `QuantisationTheory.BVBFV.exists_collapseField_testsState`: the perturbation on test states.
* `QuantisationTheory.BVBFV.isSymmetricFunctional_operatorKernel`: the kernel respects relations.
* `QuantisationTheory.BVBFV.isSymmetricFunctional_boundaryOperator`: `Ω` keeps the functionals.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section Exactness

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} (V : Interaction n M ι)
  (G : GaugeData n M N) (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The coefficients of the kernel have at most `K` vertices. -/
theorem coeff_operatorKernel_eq_zero {K : ℕ} {S : List (G.variables ι).Point}
    {c : StateRing × List (G.variables ι).Point} (hc : c ∈ operatorKernel V G oN K S) {i : ℕ}
    (hi : K < i) : PowerSeries.coeff i c.1 = 0 := by
  simp only [operatorKernel, List.mem_flatMap] at hc
  obtain ⟨inA, -, hc⟩ := hc
  split_ifs at hc with h
  · simp only [List.mem_flatMap, graphEntry, List.mem_map, List.mem_range] at hc
    obtain ⟨k', hk', τ, -, Q, -, d, hd, rfl⟩ := hc
    obtain ⟨z, hz⟩ : ∃ z : LaurentPolynomial ℂ, d.1 = PowerSeries.C z := by
      unfold collapsedEntry at hd
      split_ifs at hd
      · exact ⟨1, (congrArg Prod.fst (List.mem_singleton.1 hd)).trans (map_one _).symm⟩
      · simp at hd
      · exact ⟨_, congrArg Prod.fst (List.mem_singleton.1 hd)⟩
      · simp at hd
    rw [show collapseScalar V G inA τ S Q * d.1 = PowerSeries.C (_ * z) by
        rw [hz, collapseScalar, constantCoefficient, ← map_mul],
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
    split_ifs <;> first | rfl | omega
  · simp at hc

end Exactness

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction n P.M ι}
  (hn : n ≠ 0) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
  (hhidden : HiddenFacesVanish V W.gaugeData)

section Tests

variable {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
  (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)

include hn hcme hV hhidden hβ hβ0 in
/-- **The perturbation on a state with test coordinates** is symmetric up to each order. -/
theorem exists_collapseField_testsState (K : ℕ)
    {L : List ((withTests W inA hp β).variables ι).Point}
    (hL : ∀ x ∈ L, CompositeIndex.block? x.1 = none) :
    ∃ F : List ((boundaryFieldData W).variables ι).Point → StateRing, IsSymmetricFunctional F ∧
      ∀ U, AgreeUpTo K
        (collapseField (operatorKernel V (boundaryFieldData W) P.boundaryOrientation K)
          (testsState W V L) U) (F U) := by
  have hG := isStokesGaugeData_withTests W (inA := inA) (hp := hp) hβ
  revert hL
  revert L
  set G := withTests W inA hp β
  intro L hL
  set oN := P.boundaryOrientation
  have hA : IsClopen G.aPart := hG.isClopen_aPart
  set ψ := feynmanState V G P.orientation oN
  have hψ : IsSymmetricFunctional ψ :=
    ⟨feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V),
      isWordSymmetric_feynmanState V _ hG.deg_le P.orientation oN⟩
  set a := constantCoefficient 1 2
  set b := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  set D := testsDifferential W inA hp β ι
  set F₀ := (-a) • residualLaplacian G ψ + (-b) • derivation D ψ +
    (-b) • derivation (boundaryMap G hA) ψ
  have hF₀ : IsSymmetricFunctional F₀ :=
    ((hψ.residualLaplacian.smul _).add ((isSymmetricFunctional_derivation_residual
      (isResidualField_testsDifferential W inA hp β) hψ).smul _)).add
        ((isSymmetricFunctional_derivation_boundaryMap hA hψ).smul _)
  refine ⟨fun U => F₀ (U.map (boundaryInclusion G G.eta) ++ L),
    ⟨mem_formalFunctionals_inclusion_append G hF₀.1 L,
      isWordSymmetric_inclusion_append G hF₀.2 L⟩, fun U i hi => ?_⟩
  set l := U.map (boundaryInclusion G G.eta) ++ L
  have htop : collapseField (operatorKernel V G oN K) ψ l =
      collapseField (operatorKernel V (boundaryFieldData W) oN K) (testsState W V L) U := by
    rw [collapseField, splitSum_append_of_marked
      (p := fun x : (G.variables ι).Point => CompositeIndex.block? x.1 = none)
      (fun S T hS => by rw [operatorKernel_eq_nil_of_mem V G oN K hS]; rfl) _ hL]
    refine (splitSum_map (W' := (G.boundaryData G.eta).variables ι) (boundaryInclusion G G.eta)
      (fun x => (degree_boundaryInclusion G x).1) _ U).trans (splitSum_congr fun S T _ => ?_)
    rw [listKernelValue_operatorKernel_inclusion]
    refine listKernelValue_congr fun c _ => ?_
    simp only [testsState, ψ, G, oN]
    rw [← List.append_assoc]
    exact congrArg (fun z => feynmanState V _ _ _ (z ++ L)) List.map_append.symm
  have hmaster := coeff_master_withTests_add_derivation_eq_zero W (hp := hp) hcme hV hhidden
    hβ hβ0 i l
  have hsplit := agreeUpTo_boundaryOperator G hA V hn oN K ψ l i hi
  simp only [masterOperator, Pi.add_apply, map_add] at hmaster hsplit
  rw [← htop]
  simp only [F₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, map_add, map_neg]
  linear_combination hmaster - hsplit

end Tests

include hn hcme hV hhidden

/-- The values of the kernel are symmetric functionals of its variables. -/
theorem isSymmetricFunctional_operatorKernel (K : ℕ)
    {g : List ((boundaryFieldData W).variables ι).Point → StateRing}
    (hg : IsSymmetricFunctional g) :
    IsSymmetricFunctional fun U => listKernelValue
      (operatorKernel V (boundaryFieldData W) P.boundaryOrientation K U) g :=
  isSymmetricFunctional_of_testsStates W
    (fun _ c hc => shape_of_mem_operatorKernel V (boundaryFieldData W) P.boundaryOrientation K
      (c := c) hc)
    (fun _ c hc _ hi => coeff_operatorKernel_eq_zero V (boundaryFieldData W) _ (c := c) hc hi)
    (fun _ _ _ _ _ _ hβ hβ0 _ hL =>
      exists_collapseField_testsState W hn hcme hV hhidden hβ hβ0 K hL)
    hg

/-- **`Ω` keeps the formal functionals of composite fields symmetric in the letters.** -/
theorem isSymmetricFunctional_boundaryOperator
    {g : List ((boundaryFieldData W).variables ι).Point → StateRing}
    (hg : IsSymmetricFunctional g) :
    IsSymmetricFunctional (boundaryOperator V (boundaryFieldData W) P.boundaryOrientation g) := by
  refine isSymmetricFunctional_of_relations fun m r hr => PowerSeries.ext fun j => ?_
  rw [map_zero]
  have hA : IsClopen (boundaryFieldData W).aPart := P.isClopen_aPart
  have h := AgreeUpTo.list_sum r (fun e _ =>
    (agreeUpTo_boundaryOperator (boundaryFieldData W) hA V hn P.boundaryOrientation j g
      e.2).mul_left e.1) j le_rfl
  refine h.trans ?_
  have hF := hr.2 _ (((isSymmetricFunctional_derivation_boundaryMap hA hg).smul
    (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1)).add
      (isSymmetricFunctional_collapseField
        (fun g hg => isSymmetricFunctional_operatorKernel W hn hcme hV hhidden j hg) hg))
  exact (congrArg (PowerSeries.coeff j) hF).trans (map_zero _)

end QuantisationTheory.BVBFV
