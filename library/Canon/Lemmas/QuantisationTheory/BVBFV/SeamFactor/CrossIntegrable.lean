/-
The whole forms of two pieces integrate against each other and a form at one point more.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.CancelTerms
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.GraphKernels
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.JointIntegrable
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.SeamMaps
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.TermKernel

/-!
# The whole forms of the sums with marked variables

The dependences of the sums with marked variables on seam fields have kernels cut out of
combinations of the fibre forms of products of regular factors.  The product of two such
combinations on the two sides with a smooth form at one point of the seam is a combination of
products of fibre forms of both pieces at seam points, hence absolutely integrable.

## Main definitions

* `QuantisationTheory.BVBFV.IsPieceCombination`: combinations of fibre forms.

## Main results

* `QuantisationTheory.BVBFV.markedCrossIntegrable`

This file contains lemmas and auxiliary definitions only.
-/

open Function Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n k : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}

variable (G) in
/-- Forms of every degree on tuples of seam points that are finite combinations of the forms of
products of regular factors of a piece. -/
def IsPieceCombination {Q : PolarisedManifold n} (σ : G.S → Q.N) (gd : GaugeData n Q.M Q.N)
    (A : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) : Prop :=
  ∀ (v : Bool) (D : ℕ), ∃ (K m T : ℕ) (L : Fin T → List (PointFactor n K (k + m) Q.M Q.N))
    (c : Fin T → ℝ), (∀ t, ∀ j ∈ L t, j.IsRegular) ∧
      A v D = fun y => ∑ t, c t • pieceFibre σ id gd (L t) D y

/-- **An expansion gives whole forms** of combinations of fibre forms. -/
theorem exists_fullForms {Q : PolarisedManifold n} {σ : G.S → Q.N} {ε : ℝ}
    (h : IsSeamMap G.seamOrientation Q.boundaryOrientation σ ε) {gd : GaugeData n Q.M Q.N}
    (hincl : gd.incl = Q.incl) (heta : IsSmoothOnTwoPoints Q gd.eta) {inA : Bool} {K : ℕ}
    {val : (u : Fin k → ℕ) → (∀ r, formsOn Q (Set.range σ) (u r)) → ℤ → ℂ}
    (hexp : HasSeamExpansion Q gd inA (Set.range σ) K val) (e : ℤ) :
    ∃ A : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ,
      IsPieceCombination G σ gd A ∧
      ∀ (u deg : Fin k → ℕ), (∀ r, u r + deg r = n) → ∀ β : ∀ r, formsOn Q (Set.range σ) (u r),
        IsConfigurationIntegrable P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun r =>
              seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) σ (β r).1) r y)
              (blockKernel G A (realSign (pairExponent n inA u)) deg)) ∧
          val u β e = configurationIntegral P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun r =>
              seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) σ (β r).1) r y)
              (blockKernel G A (realSign (pairExponent n inA u)) deg)) := by
  classical
  obtain ⟨m, T, ex, D₀, L, z, hL, hval⟩ := hexp
  set c : ℕ → Fin T → ℂ := fun D t => if ex t = e ∧ D₀ t = D then
    z t * ((frameConstant n k K m : ℂ) * (ε : ℂ) ^ k) else 0 with hc
  set A : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ := fun v D y =>
    ∑ t, (bif v then (c D t).im else (c D t).re) • pieceFibre σ id gd (L t) D y with hA
  refine ⟨A, fun v D => ⟨K, m, T, L, _, hL, rfl⟩, fun u deg hu β => ?_⟩
  set D := ∑ r, deg r with hD
  set fs : (Fin k → G.S) → List (HomForm (PowerVector n k)) := fun y => List.ofFn fun r =>
    seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) σ (β r).1) r y
  set F : Fin T → (Fin 0 → P.M) → (Fin k → G.S) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun t _ y w =>
    (wedgeValue (fs y ++ [⟨D, pieceFibre σ id gd (L t) D y⟩]) (fun a => (w a).2) : ℂ) with hF
  have hsum : (∑ r, u r) + D = k * n := by
    rw [hD, ← Finset.sum_add_distrib]
    simp [hu]
  have hterm : ∀ t, IsConfigurationIntegrable P.orientation G.seamOrientation (F t) ∧
      configurationIntegral Q.orientation Q.boundaryOrientation
          (frontIntegrand (factorForms gd (L t)) (q := u) fun r => (β r).1) =
        (frameConstant n k K m : ℂ) * (ε : ℂ) ^ k *
          configurationIntegral P.orientation G.seamOrientation (F t) := fun t =>
    h.configurationIntegral_termKernel P.orientation hincl heta (hL t) hu hsum β fun x y w =>
      congrArg Complex.ofReal (wedgeValue_front_blockPart hu
        (fun r => Manifold.pullback (𝓡 n) (𝓡 n) σ (β r).1 (y r))
        (pieceFibre σ id gd (L t) D y) _).symm
  have hfull : kernelIntegrand G fs (fullPair G A D) = fun x y w => ∑ t, c D t * F t x y w := by
    funext x y w
    have hlin : ∀ v : Bool, wedgeValue (fs y ++ [⟨D, A v D y⟩]) (fun a => (w a).2) =
        ∑ t, (bif v then (c D t).im else (c D t).re) *
          wedgeValue (fs y ++ [⟨D, pieceFibre σ id gd (L t) D y⟩]) fun a => (w a).2 := fun v => by
      simp only [hA]
      rw [wedgeValue_sum (fs y) []]
      exact Finset.sum_congr rfl fun t _ => wedgeValue_smul (fs y) [] _ _ _
    simp only [kernelIntegrand, fullPair, hlin, hF, cond_true, cond_false]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    conv_rhs => rw [← Complex.re_add_im (c D t)]
    ring
  obtain ⟨hI, hV⟩ := configurationIntegral_weightedSum (G := G) Finset.univ (c D) F
    fun t _ => (hterm t).1
  rw [kernelIntegrand_blockKernel hu _ hD.symm, hfull]
  refine ⟨Supplements.isConfigurationIntegrable_const_mul _ hI, ?_⟩
  rw [configurationIntegral_mul_left, hV, hval u (fun r => by have := hu r; omega) β e,
    ofReal_realSign, ← degreePairSign_eq, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [hc]
  by_cases ht : ex t = e ∧ D₀ t = D
  · rw [if_pos ht, if_pos ⟨ht.1, by rw [ht.2]; exact hsum⟩, (hterm t).2]
    ring
  · rw [if_neg ht, if_neg fun h' => ht ⟨h'.1, by omega⟩]
    simp

/-- A product of fibre forms of two pieces, the first on the points other than one with a form at
it, is integrable. -/
theorem isConfigurationIntegrable_slotPieceFibre {Q₁ Q₂ : PolarisedManifold n}
    {σ₁ : G.S → Q₁.N} {σ₂ : G.S → Q₂.N} {ε₁ ε₂ : ℝ}
    (h₁ : IsSeamMap G.seamOrientation Q₁.boundaryOrientation σ₁ ε₁)
    (h₂ : IsSeamMap G.seamOrientation Q₂.boundaryOrientation σ₂ ε₂)
    {gd₁ : GaugeData n Q₁.M Q₁.N} {gd₂ : GaugeData n Q₂.M Q₂.N}
    (hi₁ : gd₁.incl = Q₁.incl) (hη₁ : IsSmoothOnTwoPoints Q₁ gd₁.eta)
    (hi₂ : gd₂.incl = Q₂.incl) (hη₂ : IsSmoothOnTwoPoints Q₂ gd₂.eta)
    {A : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ}
    (hA : IsPieceCombination G σ₁ gd₁ A)
    {M : Bool → ∀ D, (Fin (k + 1) → G.S) → PowerVector n (k + 1) [⋀^Fin D]→L[ℝ] ℝ}
    (hM : IsPieceCombination G σ₂ gd₂ M) {p : ℕ}
    {χ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ} (hχ : IsSmoothForm (𝓡 n) χ)
    (r : Fin (k + 1)) (u v : Bool) (D D' : ℕ) :
    IsConfigurationIntegrable P.orientation G.seamOrientation
      (slotIntegrand χ (M v D') r fun y => [⟨D, A u D y⟩]) := by
  classical
  obtain ⟨K₁, m₁, T₁, L₁, a, hL₁, hAeq⟩ := hA u D
  obtain ⟨K₂, m₂, T₂, L₂, b, hL₂, hMeq⟩ := hM v D'
  have hJ : ∀ q : Fin T₁ × Fin T₂, IsConfigurationIntegrable P.orientation G.seamOrientation
      fun (_ : Fin 0 → P.M) y w => (wedgeValue (seamFormFactors [(r, ⟨p, χ⟩)] y ++
        [⟨D, pieceFibre σ₁ r.succAbove gd₁ (L₁ q.1) D y⟩,
          ⟨D', pieceFibre σ₂ id gd₂ (L₂ q.2) D' y⟩]) (fun i => (w i).2) : ℂ) := fun q =>
    isConfigurationIntegrable_jointFibre P.orientation h₁ h₂ Fin.succAbove_right_injective
      injective_id hi₁ hη₁ hi₂ hη₂ (fun j hj => by
        rw [List.mem_singleton.1 hj]
        exact hχ) (hL₁ q.1) (hL₂ q.2) D D'
  have heq : slotIntegrand (M := P.M) χ (M v D') r (fun y => [⟨D, A u D y⟩]) = fun x y w =>
      ∑ q : Fin T₁ × Fin T₂, ((a q.1 * b q.2 * (-1) ^ (D * p) : ℝ) : ℂ) *
        (wedgeValue (seamFormFactors [(r, ⟨p, χ⟩)] y ++
          [⟨D, pieceFibre σ₁ r.succAbove gd₁ (L₁ q.1) D y⟩,
            ⟨D', pieceFibre σ₂ id gd₂ (L₂ q.2) D' y⟩]) (fun i => (w i).2) : ℂ) := by
    funext x y w
    simp only [slotIntegrand, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    refine congrArg Complex.ofReal ?_
    simp only [slotForms, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      hAeq, hMeq, HomForm.comp]
    set X : HomForm (PowerVector n (k + 1)) :=
      ⟨p, (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from
        χ (y r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩
    rw [show (∑ t, a t • pieceFibre σ₁ id gd₁ (L₁ t) D (y ∘ r.succAbove)).compContinuousLinearMap
        (slotRest (n := n) r) = ∑ t, a t • pieceFibre σ₁ r.succAbove gd₁ (L₁ t) D y from
      ContinuousAlternatingMap.ext fun v => by
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
          ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]
        rfl]
    refine (wedgeValue_sum [] [X, _] _ _ _).trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine (wedgeValue_sum [(⟨D, a t • pieceFibre σ₁ r.succAbove gd₁ (L₁ t) D y⟩ :
      HomForm (PowerVector n (k + 1))), X] [] _ _ _).trans (Finset.sum_congr rfl fun t' _ => ?_)
    refine (wedgeValue_smul [_, X] [] (b t') _ _).trans ?_
    refine (congrArg (b t' * ·) (wedgeValue_smul [] [X, _] (a t) _ _)).trans ?_
    have hswap := wedgeValue_move_front
      [(⟨D, pieceFibre σ₁ r.succAbove gd₁ (L₁ t) D y⟩ : HomForm (PowerVector n (k + 1)))] X
      [⟨D', pieceFibre σ₂ id gd₂ (L₂ t') D' y⟩] fun i => (w i).2
    simp only [degreeSum, Nat.add_zero, List.cons_append, List.nil_append] at hswap
    simp only [List.nil_append, seamFormFactors]
    rw [hswap]
    ring_nf
    rfl
  rw [heq]
  exact (configurationIntegral_weightedSum (G := G) (k := k + 1)
    (Finset.univ : Finset (Fin T₁ × Fin T₂))
    (fun q => ((a q.1 * b q.2 * (-1) ^ (D * p) : ℝ) : ℂ)) _ fun q _ => hJ q).1

variable (G) {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁)
  (c₂ : ResidualBases gf₂) {ι : Type} (V₁ : Interaction n P₁.M ι) (V₂ : Interaction n P₂.M ι)

/-- **The sums with marked variables of two pieces integrate against each other and a form.** -/
theorem markedCrossIntegrable : MarkedCrossIntegrable G c₁ c₂ V₁ V₂ := by
  classical
  choose A hA hAv using fun (Y a : List (c₁.gaugeData.variables ι).Point) (k : ℕ) (i : Fin k → ι)
      (K : ℕ) (e : ℤ) => exists_fullForms (G := G) (isSeamMap_seam₁ G) (gd := c₁.gaugeData) rfl
    gf₁.isPropagator.1 (hasSeamExpansion_seamB (K := K) (G := G) (V₁ := V₁) i Y a) e
  choose M hM hMv using fun (Y b : List (c₂.gaugeData.variables ι).Point) (k : ℕ) (i : Fin k → ι)
      (K : ℕ) (e : ℤ) => exists_fullForms (G := G) (isSeamMap_seam₂ G) (gd := c₂.gaugeData) rfl
    gf₂.isPropagator.1 (hasSeamExpansion_seamA (K := K) (G := G) (V₂ := V₂) i Y b) e
  refine ⟨A, M, fun Y a k i q K e => ⟨isBlockHomogeneous_blockKernel _ _, fun β => ?_⟩,
    fun Y b k i q K e => ⟨isBlockHomogeneous_blockKernel _ _, fun α => ?_⟩,
    fun Y₁ a Y₂ b k p χ hχ r i K e i' K' e' u v D D' => ⟨?_, ?_⟩⟩
  · exact hAv Y a k i K e (fun r => (q r : ℕ)) (fun r => n - (q r : ℕ))
      (fun r => Nat.add_sub_cancel' (Nat.le_of_lt_succ (q r).2)) β
  · exact hMv Y b k i K e (fun r => n - (q r : ℕ)) (fun r => (q r : ℕ))
      (fun r => Nat.sub_add_cancel (Nat.le_of_lt_succ (q r).2)) α
  · exact isConfigurationIntegrable_slotPieceFibre (isSeamMap_seam₁ G) (isSeamMap_seam₂ G) rfl
      gf₁.isPropagator.1 rfl gf₂.isPropagator.1 (hA Y₁ a k i K e) (hM Y₂ b (k + 1) i' K' e')
      hχ r u v D D'
  · exact isConfigurationIntegrable_slotPieceFibre (isSeamMap_seam₂ G) (isSeamMap_seam₁ G) rfl
      gf₂.isPropagator.1 rfl gf₁.isPropagator.1 (hM Y₂ b k i K e) (hA Y₁ a (k + 1) i' K' e')
      hχ r u v D D'

end QuantisationTheory.BVBFV

end
