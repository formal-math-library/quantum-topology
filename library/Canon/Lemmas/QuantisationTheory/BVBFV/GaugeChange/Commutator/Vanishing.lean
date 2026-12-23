/-
The derivative of the boundary operator as a commutator.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.Differentiated
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualSquareKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFunctional

/-!
# `Ω' = τ Ω - Ω τ` from the velocities of states with test coordinates

The kernel of `Ω' + Ω τ - τ Ω` kills the states with test coordinates of a space of residual fields
when their velocities are `τ ψ + c ψ + M ξ` and satisfy the differentiated master equation.  These
states separate constants and words, so by induction on the list the kernel vanishes and, to the
order, `Ω' = τ Ω - Ω τ` on the formal functionals symmetric in the letters.

## Main results

* `QuantisationTheory.BVBFV.coeff_commutatorValue_eq_zero`: from the states with test coordinates.
* `QuantisationTheory.BVBFV.coeff_commutatorValue_eq_zero_of_velocity`: from their velocities.
* `QuantisationTheory.BVBFV.coeff_collapseField_eq_commutator`: the operators.
* `QuantisationTheory.BVBFV.coeff_collapseField_eq_commutator_of_kernel`: the same on any variables.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section Restriction

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An extended field on boundary variables followed by residual ones is the field. -/
theorem collapseField_liftKernel_append
    (κ : List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))
    (f : List (G.variables ι).Point → StateRing)
    (U : List ((G.boundaryData G.eta).variables ι).Point) {L : List (G.variables ι).Point}
    (hL : ∀ x ∈ L, CompositeIndex.block? x.1 = none) :
    collapseField (liftKernel G κ) f (U.map (boundaryInclusion G G.eta) ++ L) =
      collapseField κ (fun m => f (m.map (boundaryInclusion G G.eta) ++ L)) U := by
  rw [collapseField, splitSum_append_of_marked (p := fun x => CompositeIndex.block? x.1 = none)
      (fun S T hS => by rw [liftKernel_eq_nil_of_mem κ hS, listKernelValue_nil]) _ hL,
    splitSum_map _ (fun x => (degree_boundaryInclusion G x).1)]
  refine splitSum_congr fun S T _ => ?_
  rw [listKernelValue_liftKernel]
  refine listKernelValue_congr fun c _ => ?_
  simp [List.map_append, List.append_assoc]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The truncated operator on boundary variables followed by residual ones is that of the boundary
data. -/
theorem truncatedOperator_inclusion_append [T2Space N] [CompactSpace N] [Fintype ι]
    (V : Interaction n M ι) (hA : IsClopen G.aPart) (oN : Manifold.Orientation (𝓡 n) N) (K : ℕ)
    (f : List (G.variables ι).Point → StateRing)
    (U : List ((G.boundaryData G.eta).variables ι).Point) {L : List (G.variables ι).Point}
    (hL : ∀ x ∈ L, CompositeIndex.block? x.1 = none) :
    truncatedOperator G V hA oN K f (U.map (boundaryInclusion G G.eta) ++ L) =
      truncatedOperator (G.boundaryData G.eta) V hA oN K
        (fun m => f (m.map (boundaryInclusion G G.eta) ++ L)) U := by
  have hnil : ∀ x ∈ L, (boundaryMap G hA).apply x = [] := fun x hx => by
    obtain ⟨_ | c, α⟩ := x
    · rfl
    · exact absurd (hL _ hx) (Option.some_ne_none _)
  have hzero : ∀ (l : List (G.variables ι).Point) (g : List (G.variables ι).Point → StateRing),
      (∀ x ∈ l, (boundaryMap G hA).apply x = []) → derivation (boundaryMap G hA) g l = 0 := by
    intro l
    induction l with
    | nil => exact fun g _ => rfl
    | cons x l ih =>
      intro g h
      rw [derivation_cons, h x List.mem_cons_self, ih _ fun y hy => h y (List.mem_cons_of_mem _ hy)]
      simp
  have hD : ∀ (A : List (G.variables ι).Point) (g : List (G.variables ι).Point → StateRing),
      derivation (boundaryMap G hA) g (A ++ L) =
        derivation (boundaryMap G hA) (fun m => g (m ++ L)) A := by
    intro A
    induction A with
    | nil => exact fun g => hzero L g hnil
    | cons x A ih =>
      exact fun g => by rw [List.cons_append, derivation_cons, derivation_cons, ih]; rfl
  simp only [truncatedOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine congrArg₂ (· + ·) (congrArg (_ * ·) ?_) ?_
  · rw [hD, derivation_map (boundaryMap G hA) (boundaryMap (G.boundaryData G.eta) hA) _
      (fun x => (degree_boundaryInclusion G x).1) (apply_boundaryMap_inclusion G hA)]
  · rw [collapseField, splitSum_append_of_marked (p := fun x => CompositeIndex.block? x.1 = none)
        (fun S T hS => by rw [operatorKernel_eq_nil_of_mem V G oN K hS, listKernelValue_nil]) _ hL,
      splitSum_map _ (fun x => (degree_boundaryInclusion G x).1)]
    refine splitSum_congr fun S T _ => ?_
    rw [listKernelValue_operatorKernel_inclusion]
    refine listKernelValue_congr fun c _ => ?_
    simp [List.map_append, List.append_assoc]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- When the kernel of `Ω' + Ω τ - τ Ω` vanishes, `Ω' = τ Ω - Ω τ` to the order. -/
theorem coeff_collapseField_eq_commutator_of_kernel [T2Space N] [CompactSpace N] [Fintype ι]
    (V : Interaction n M ι) (hA : IsClopen G.aPart) (oN : Manifold.Orientation (𝓡 n) N) {K : ℕ}
    (hn : n ≠ 0) {κ' τ : List (G.variables ι).Point → List (StateRing × List (G.variables ι).Point)}
    (h : ∀ (U : List (G.variables ι).Point), ∀ g ∈ formalFunctionals (G.variables ι) StateRing,
      IsWordSymmetric G g → ∀ i ≤ K,
        PowerSeries.coeff i (commutatorValue G hA V oN K κ' τ U g) = 0)
    {f : List (G.variables ι).Point → StateRing} (hf : IsSymmetricFunctional f)
    (hτ : IsEvenKernel τ f) (l : List (G.variables ι).Point) {j : ℕ} (hj : j ≤ K) :
    PowerSeries.coeff j (collapseField κ' f l) =
      PowerSeries.coeff j (collapseField τ (truncatedOperator G V hA oN K f) l -
        truncatedOperator G V hA oN K (collapseField τ f) l) := by
  have hzero : PowerSeries.coeff j (collapseField κ' f l +
      truncatedOperator G V hA oN K (collapseField τ f) l -
        collapseField τ (truncatedOperator G V hA oN K f) l) = 0 := by
    rw [collapseField_add_commutator_eq_splitSum G hA V oN K hn hf.1 hτ, splitSum, map_list_sum,
      List.map_map]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
    simp only [Function.comp_apply, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun a ha => mul_eq_zero_of_right _ ?_
    have hi : a.2 ≤ K := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 ha
      omega
    exact h s.1 _ (IsSymmetricFunctional.append hf s.2.1).1
      (IsSymmetricFunctional.append hf s.2.1).2 _ hi
  rw [map_sub, map_add] at hzero
  rw [map_sub]
  linear_combination hzero

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **`Ω' = τ Ω - Ω τ` to the order** on the formal functionals symmetric in the letters, residual
coordinates being spectators, if the kernel vanishes without them. -/
theorem coeff_collapseField_eq_commutator [T2Space N] [CompactSpace N] [Fintype ι]
    (V : Interaction n M ι) (hA : IsClopen G.aPart) (oN : Manifold.Orientation (𝓡 n) N) (K : ℕ)
    (hn : n ≠ 0)
    {κ' τ : List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point)}
    (hτ : ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
      IsEvenKernel τ g)
    (h : ∀ (U : List ((G.boundaryData G.eta).variables ι).Point),
      ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
      IsWordSymmetric (G.boundaryData G.eta) g → ∀ i ≤ K,
      PowerSeries.coeff i (commutatorValue (G.boundaryData G.eta) hA V oN K κ' τ U g) = 0)
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (hFw : IsWordSymmetric G F) {j : ℕ}
    (hj : j ≤ K) (l : List (G.variables ι).Point) :
    PowerSeries.coeff j (collapseField (liftKernel G κ') F l) =
      PowerSeries.coeff j (collapseField (liftKernel G τ) (truncatedOperator G V hA oN K F) l -
        truncatedOperator G V hA oN K (collapseField (liftKernel G τ) F) l) := by
  refine coeff_collapseField_eq_commutator_of_kernel V hA oN hn (fun U g hg hw i hi => ?_)
    ⟨hF, hFw⟩ (isEvenKernel_liftKernel hτ hF) l hj
  by_cases hU : ∃ y ∈ U, CompositeIndex.block? y.1 = none
  · rw [commutatorValue_eq_zero_of_mem G hA V oN K κ' τ hU, map_zero]
  obtain ⟨U', rfl⟩ := exists_map_boundaryInclusion G U fun y hy e => hU ⟨y, hy, e⟩
  rw [commutatorValue_inclusion G hA V oN K κ' τ U']
  have hF' := mem_formalFunctionals_inclusion_append G hg []
  have hw' := isWordSymmetric_inclusion_append G hw []
  simp only [List.append_nil] at hF' hw'
  exact h U' _ hF' hw' i hi

end Restriction

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction n P.M ι}
  {κ' τ : List ((boundaryFieldData W).variables ι).Point →
    List (StateRing × List ((boundaryFieldData W).variables ι).Point)}
  {K : ℕ} (hn : n ≠ 0) (hκ'w : IsWordKernel (boundaryFieldData W) κ')
  (hτw : IsWordKernel (boundaryFieldData W) τ)
  (hτ : ∀ g ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing, IsEvenKernel τ g)

include hn hκ'w hτw hτ

omit [Fintype ι] in
/-- **The kernel of `Ω' + Ω τ - τ Ω` vanishes** if that operator kills the states with test
coordinates. -/
theorem coeff_commutatorValue_eq_zero
    (hstates : ∀ (T : Type) [Fintype T] (d : T → ℕ) (inA : T → Bool) (hd : ∀ t, d t ≤ n)
      (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (d t)]→L[ℝ] ℝ),
      (∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t)) →
      (∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
        Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0) →
      ∀ L : List ((withTests W inA hd β).variables ι).Point,
        (∀ x ∈ L, CompositeIndex.block? x.1 = none) → ∀ U, ∀ j ≤ K,
          PowerSeries.coeff j (collapseField κ' (testsState W V L) U +
            truncatedOperator (boundaryFieldData W) V P.isClopen_aPart P.boundaryOrientation K
              (collapseField τ (testsState W V L)) U -
            collapseField τ (truncatedOperator (boundaryFieldData W) V P.isClopen_aPart
              P.boundaryOrientation K (testsState W V L)) U) = 0)
    (U : List ((boundaryFieldData W).variables ι).Point)
    {g : List ((boundaryFieldData W).variables ι).Point → StateRing}
    (hg : g ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing)
    (hw : IsWordSymmetric (boundaryFieldData W) g) {i : ℕ} (hi : i ≤ K) :
    PowerSeries.coeff i (commutatorValue (boundaryFieldData W) P.isClopen_aPart V
      P.boundaryOrientation K κ' τ U g) = 0 := by
  induction hlen : U.length using Nat.strong_induction_on generalizing U g i with
  | _ k ihk =>
  subst hlen
  have ih : ∀ U' : List ((boundaryFieldData W).variables ι).Point, U'.Sublist U → U' ≠ U →
      ∀ g ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing,
        IsWordSymmetric (boundaryFieldData W) g → ∀ i ≤ K, PowerSeries.coeff i
          (commutatorValue (boundaryFieldData W) P.isClopen_aPart V P.boundaryOrientation K κ' τ
            U' g) = 0 :=
    fun U' hU' hne g hg hw i hi =>
      ihk _ (hU'.length_le.lt_of_ne fun e => hne (hU'.eq_of_length e)) U' hg hw hi rfl
  obtain ⟨p, hp, hpv⟩ := exists_combination_commutatorValue (boundaryFieldData W)
    P.isClopen_aPart V P.boundaryOrientation K hκ'w hτw U
  have hkill : KillsTestsStates W V K p := fun T _ d inA hd β hβ hβ0 L hL j hj => by
    rw [← hpv]
    have hf := testsState_mem W (V := V) (inA := inA) (hp := hd) hβ L
    let Φ : List ((boundaryFieldData W).variables ι).Point →
        List ((boundaryFieldData W).variables ι).Point → StateRing := fun S T =>
      commutatorValue (boundaryFieldData W) P.isClopen_aPart V P.boundaryOrientation K κ' τ S
        fun m => testsState W V L (m ++ T)
    have hdvd := dvd_splitSum_append_sub (a := (PowerSeries.X : StateRing) ^ (K + 1)) (A := U)
      (B := []) (Φ := Φ) (p := fun _ => False) (fun x hx => absurd hx List.not_mem_nil)
      (fun S T ⟨_, _, h⟩ => h.elim) fun S T hS hne => PowerSeries.X_pow_dvd_iff.2 fun i hi =>
        ih S hS hne _ (IsSymmetricFunctional.append hf T).1 (IsSymmetricFunctional.append hf T).2 i
          (Nat.le_of_lt_succ hi)
    have htop : (PowerSeries.X : StateRing) ^ (K + 1) ∣ splitSum Φ (U ++ []) :=
      PowerSeries.X_pow_dvd_iff.2 fun i hi => by
        rw [List.append_nil, ← collapseField_add_commutator_eq_splitSum (boundaryFieldData W)
          P.isClopen_aPart V P.boundaryOrientation K hn hf.1 (hτ _ hf.1) U]
        exact hstates T d inA hd β hβ hβ0 L hL U i (Nat.le_of_lt_succ hi)
    have h := PowerSeries.X_pow_dvd_iff.1 ((dvd_sub_right htop).1 hdvd) j (Nat.lt_succ_of_le hj)
    simpa [Φ] using h
  rw [hpv]
  exact coeff_listKernelValue_eq_zero_of_probes p hp (exists_constantProbe_residualSpace W hkill)
    (eq_zero_of_wordProbes_residualSpace W hkill) g hg hw hi

variable (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
  (hhidden : HiddenFacesVanish V W.gaugeData)

include hcme hV hhidden

/-- **The kernel of `Ω' + Ω τ - τ Ω` vanishes** if the velocities of the states with test
coordinates are `τ ψ + c ψ + M ξ` and satisfy the differentiated master equation. -/
theorem coeff_commutatorValue_eq_zero_of_velocity
    (hvelocity : ∀ (T : Type) [Fintype T] (d : T → ℕ) (inA : T → Bool) (hd : ∀ t, d t ≤ n)
      (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (d t)]→L[ℝ] ℝ),
      (∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t)) →
      (∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
        Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0) →
      let G := withTests W inA hd β
      let ψ := feynmanState V G P.orientation P.boundaryOrientation
      let b := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
      let D := testsDifferential W inA hd β ι
      ∃ (c : StateRing) (ξ ψ' : List (G.variables ι).Point → StateRing),
        ξ ∈ formalFunctionals (G.variables ι) StateRing ∧ IsWordSymmetric G ξ ∧
        (∀ m, residualLaplacian G (derivation D ξ) m = -derivation D (residualLaplacian G ξ) m) ∧
        (∀ m, ∀ j ≤ K, PowerSeries.coeff j (ψ' m) =
          PowerSeries.coeff j (collapseField (liftKernel G τ) ψ m + c * ψ m +
            (masterOperator V G P.boundaryOrientation ξ m + b * derivation D ξ m))) ∧
        ∀ m, ∀ j ≤ K, PowerSeries.coeff j (collapseField (liftKernel G κ') ψ m +
          (masterOperator V G P.boundaryOrientation ψ' m + b * derivation D ψ' m)) = 0)
    (U : List ((boundaryFieldData W).variables ι).Point)
    {g : List ((boundaryFieldData W).variables ι).Point → StateRing}
    (hg : g ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing)
    (hw : IsWordSymmetric (boundaryFieldData W) g) {i : ℕ} (hi : i ≤ K) :
    PowerSeries.coeff i (commutatorValue (boundaryFieldData W) P.isClopen_aPart V
      P.boundaryOrientation K κ' τ U g) = 0 := by
  refine coeff_commutatorValue_eq_zero W hn hκ'w hτw hτ
    (fun T _ d inA hd β hβ hβ0 L hL U' j hj => ?_) U hg hw hi
  obtain ⟨c, ξ, ψ', hξ, hξw, hpair, hvel, hdiff⟩ := hvelocity T d inA hd β hβ hβ0
  have hG := isStokesGaugeData_withTests W (inA := inA) (hp := hd) hβ
  have hψ : feynmanState V (withTests W inA hd β) P.orientation P.boundaryOrientation ∈
      formalFunctionals ((withTests W inA hd β).variables ι) StateRing :=
    feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V)
  have hbd : ∀ U, ∀ g ∈ formalFunctionals
      (((withTests W inA hd β).boundaryData (withTests W inA hd β).eta).variables ι) StateRing,
      IsWordSymmetric ((withTests W inA hd β).boundaryData (withTests W inA hd β).eta) g →
      ∀ i ≤ K, PowerSeries.coeff i
        (squareValue ((withTests W inA hd β).boundaryData (withTests W inA hd β).eta)
          P.isClopen_aPart V P.boundaryOrientation K U g) = 0 := by
    intro U g hg hw i hi
    exact coeff_squareValue_residualSpace_eq_zero W hn hcme hV hhidden U hg hw hi
  have hsquare : ∀ m, ∀ i ≤ K,
      PowerSeries.coeff i (boundaryOperator V (withTests W inA hd β) P.boundaryOrientation
        (boundaryOperator V (withTests W inA hd β) P.boundaryOrientation ξ) m) = 0 := by
    intro m i hi
    exact coeff_boundaryOperator_boundaryOperator_eq_zero V (withTests W inA hd β)
      P.isClopen_aPart P.boundaryOrientation K hn hbd hξ hξw hi m
  have h := coeff_commutator_eq_zero_of_differentiated (G := withTests W inA hd β) (κ' := κ')
    (τ := τ) hτw hτ
    P.isClopen_aPart hn (testsDifferential W inA hd β ι)
    (isResidualField_testsDifferential W inA hd β) (squaresToZero_testsDifferential W) hψ hξ
    (fun m i _ => coeff_master_withTests_add_derivation_eq_zero W (hp := hd) hcme hV hhidden hβ
      hβ0 i m)
    hsquare hpair hvel hdiff
    (U'.map (boundaryInclusion (withTests W inA hd β) (withTests W inA hd β).eta) ++ L) hj
  rw [collapseField_liftKernel_append (G := withTests W inA hd β) κ' _ U' (L := L) hL,
    truncatedOperator_inclusion_append (G := withTests W inA hd β) V P.isClopen_aPart _ K _ U'
      (L := L) hL,
    collapseField_liftKernel_append (G := withTests W inA hd β) τ _ U' (L := L) hL] at h
  simp only [collapseField_liftKernel_append (G := withTests W inA hd β) τ _ _ (L := L) hL,
    truncatedOperator_inclusion_append (G := withTests W inA hd β) V P.isClopen_aPart _ K _ _
      (L := L) hL] at h
  exact h

end QuantisationTheory.BVBFV
