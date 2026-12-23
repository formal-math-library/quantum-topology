/-
Terms of the contraction of marked sums with one variable in front.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.FeynmanStateConverges
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.ContractionFront
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Family
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Residual

/-!
# A variable in front of a term

In the contraction of sums with marked variables a residual coordinate in front is single, or
meets an outer field, or a field on the seam.  The last pair, integrated out, puts the field that
the coordinate's representative restricts to on the seam among the outer variables of the other
piece.

## Main definitions

* `QuantisationTheory.BVBFV.MarkedCrossIntegrable`: kernels of the marked sums are integrable
  against each other with a smooth form at one point more.

## Main results

* `QuantisationTheory.BVBFV.seamTerm_markedSum_cons_residual_left`
* `QuantisationTheory.BVBFV.seamTerm_markedSum_cons_residual_right`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  {ι : Type} (V₁ : Interaction n P₁.M ι) (V₂ : Interaction n P₂.M ι)

/-- **Kernels of the sums with marked variables integrate against each other and a form**: the
dependences on seam fields have kernels cut out of forms of every degree, with integrable
products of each whole form with any smooth form at one point more of the other. -/
def MarkedCrossIntegrable : Prop :=
  ∃ (A : List (c₁.gaugeData.variables ι).Point → List (c₁.gaugeData.variables ι).Point →
      ∀ k, (Fin k → ι) → ℕ → ℤ → Bool → ∀ D, (Fin k → G.S) →
        PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (M : List (c₂.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point →
      ∀ k, (Fin k → ι) → ℕ → ℤ → Bool → ∀ D, (Fin k → G.S) →
        PowerVector n k [⋀^Fin D]→L[ℝ] ℝ),
    (∀ Y a k i q K e, IsSeamKernelB G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y)
        a i q K e (fullKernelB G (A Y a k i K e) q)) ∧
    (∀ Y b k i q K e, IsSeamKernelA G (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y)
        b i q K e (fullKernelA G (M Y b k i K e) q)) ∧
    ∀ Y₁ a Y₂ b {k p : ℕ} (χ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ),
      Manifold.IsSmoothForm (𝓡 n) χ → ∀ (r : Fin (k + 1)) i K e i' K' e' (u v : Bool) (D D' : ℕ),
        IsConfigurationIntegrable P.orientation G.seamOrientation
            (slotIntegrand χ (M Y₂ b (k + 1) i' K' e' v D') r
              fun y => [⟨D, A Y₁ a k i K e u D y⟩]) ∧
          IsConfigurationIntegrable P.orientation G.seamOrientation
            (slotIntegrand χ (A Y₁ a (k + 1) i' K' e' v D') r
              fun y => [⟨D, M Y₂ b k i K e u D y⟩])

variable {G c₁ c₂ V₁ V₂}

/-- The degrees of the residual coordinates of the first piece. -/
theorem deg_gaugeData_le {P₀ : PolarisedManifold n} {gf₀ : GaugeFixing P₀}
    (c₀ : ResidualBases gf₀) (r : c₀.gaugeData.Res) : c₀.gaugeData.deg r ≤ n + 1 :=
  Nat.le_of_lt_succ r.1.2

/-- A component is of the parity of its first variable in the second. -/
theorem isLinearOfParity_leafPairing {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M]
    [CompactSpace M] {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {D : GaugeData n M N}
    (oN : Manifold.Orientation (𝓡 n) N) (hdeg : ∀ r, D.deg r ≤ n + 1)
    (x : (D.variables ι).Point) :
    IsLinearOfParity ((D.variables ι).degree x.1) (leafPairing oN x) := fun b w => by
  conv_lhs => rw [← leafPairing_parity oN hdeg b x w]
  rw [koszulSign_add_right, ← mul_assoc, mul_left_comm, koszulSign_mul_self, mul_one]

/-- The parities of fields on the seam of the first piece. -/
theorem listDegree_seamVariableB {k : ℕ} (i : Fin k → ι) (q : Fin k → Fin (n + 1))
    (β : ∀ j, formsOn P₁ (Set.range G.seam₁) (q j : ℕ)) :
    (((c₁.gaugeData.variables ι).listDegree (List.ofFn fun j => seamVariableB G (i j) (β j)) : ℤ) :
      ZMod 2) = ((∑ j, seamParity n (q j) : ℤ) : ZMod 2) := by
  simp only [GradedSpace.listDegree, List.map_ofFn, List.sum_ofFn, Int.cast_sum, comp_apply]
  exact Finset.sum_congr rfl fun j _ => degree_seamVariableB_parity (i j) (β j)

/-- The parities of fields on the seam of the second piece. -/
theorem listDegree_seamVariableA {k : ℕ} (i : Fin k → ι) (q : Fin k → Fin (n + 1))
    (α : ∀ j, formsOn P₂ (Set.range G.seam₂) (n - (q j : ℕ))) :
    (((c₂.gaugeData.variables ι).listDegree (List.ofFn fun j => seamVariableA G (i j) (α j)) : ℤ) :
      ZMod 2) = ((∑ j, seamParity n (q j) : ℤ) : ZMod 2) := by
  simp only [GradedSpace.listDegree, List.map_ofFn, List.sum_ofFn, Int.cast_sum, comp_apply]
  exact Finset.sum_congr rfl fun j _ =>
    degree_seamVariableA_parity (i j) (Nat.le_of_lt_succ (q j).2) (α j)

/-- A kernel made zero gives nothing. -/
theorem kernel_zero_properties {k : ℕ} (D : ℕ) (deg : Fin k → ℕ) :
    IsBlockHomogeneous G (⟨D, fun _ => 0, fun _ => 0⟩ : SeamKernel G k) deg ∧
      (∀ fs, kernelIntegrand G fs (⟨D, fun _ => 0, fun _ => 0⟩ : SeamKernel G k) = fun _ _ _ => 0) ∧
      ∀ μ x y v, kernelProduct G (⟨D, fun _ => 0, fun _ => 0⟩ : SeamKernel G k) μ x y v = 0 := by
  have h : ∀ (pre post : List (HomForm (PowerVector n k))) (N : ℕ) (v : Fin N → PowerVector n k),
      wedgeValue (pre ++ ⟨D, (0 : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)⟩ :: post) v = 0 :=
    fun pre post N v => by
      simpa using wedgeValue_smul pre post (0 : ℝ) (0 : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) v
  refine ⟨fun y c v => by simp, fun fs => funext fun x => funext fun y => funext fun v => ?_,
    fun μ x y v => ?_⟩
  · simp [kernelIntegrand, h]
  · have h₁ := h [] [⟨μ.1, μ.2.1 y⟩] _ fun r => (v r).2
    have h₂ := h [] [⟨μ.1, μ.2.2 y⟩] _ fun r => (v r).2
    simp only [List.nil_append] at h₁ h₂
    simp [kernelProduct, kernelIntegrand, h₁, h₂]

section Terms

variable (hn : n ≠ 0) (hcon : MarkedContractible G c₁ c₂ V₁ V₂)
include hn hcon

/-- **An entry in front of a term on the first piece that meets no field on the seam.** -/
theorem seamTerm_markedSum_cons_left {k : ℕ} (Y₁ : List (c₁.gaugeData.variables ι).Point)
    (Y₂ : List (c₂.gaugeData.variables ι).Point) (x : (c₁.gaugeData.variables ι).Point)
    (a : List (c₁.gaugeData.variables ι).Point) (b : List (c₂.gaugeData.variables ι).Point)
    (i : Fin k → ι) (K₁ K₂ : ℕ) (e₁ e₂ : ℤ)
    (hx : ∀ (r : Fin k) (q : ℕ) (β : formsOn P₁ (Set.range G.seam₁) q),
      leafValue P₁.boundaryOrientation x (seamVariableB G (i r) β) = 0) :
    seamTerm G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
        (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂) (x :: a) b i K₁ K₂ e₁ e₂ =
      seamTerm G (markedSum P₁.orientation P₁.boundaryOrientation V₁ (Y₁ ++ [x]))
          (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂) a b i K₁ K₂ e₁ e₂ +
        ∑ j : Fin a.length,
          signParity ((c₁.gaugeData.variables ι).listDegree (a.take j) *
              (c₁.gaugeData.variables ι).degree (a.get j).1) *
            leafValue P₁.boundaryOrientation x (a.get j) *
          seamTerm G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
            (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂) (a.eraseIdx j) b i
            K₁ K₂ (e₁ + 1) e₂ := by
  classical
  choose μ hμ using fun q => (hcon Y₁ Y₂).kernelA b i q K₂ e₂
  have hz := fun q : Fin k → Fin (n + 1) => kernel_zero_properties (G := G) 0
    fun j => n - (q j : ℕ)
  rw [seamTerm_cons_left (hcon Y₁ Y₂) (hcon (Y₁ ++ [x]) Y₂) (x := x) (a := a)
    (fun j : Fin a.length => signParity ((c₁.gaugeData.variables ι).listDegree (a.take j) *
        (c₁.gaugeData.variables ι).degree (a.get j).1) *
      leafValue P₁.boundaryOrientation x (a.get j))
    μ hμ (fun _ _ => 0) (fun _ _ => ⟨0, fun _ => 0, fun _ => 0⟩)
    (fun r q => (hz q).1) (fun r q β => ?_) (fun q β => ?_) (fun r => ?_)]
  · simp only [mul_zero, zero_mul, Finset.sum_const_zero]
    rw [show configurationIntegral P.orientation G.seamOrientation (fun (_ : Fin 0 → P.M)
        (_ : Fin k → G.S) (_ : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) => (0 : ℂ)) = 0
      by simpa using
        BVBFV.configurationIntegral_mul_left P.orientation G.seamOrientation (0 : ℂ)
          (fun (_ : Fin 0 → P.M) (_ : Fin k → G.S) _ => (0 : ℂ))]
    simp
  · rw [(hz q).2.1]
    exact Supplements.isConfigurationIntegrable_zero
  · rw [coeff_markedSum_expand hn (deg_gaugeData_le c₁)
        (feynmanStateConverges_gaugeData P₁ V₁ gf₁ c₁),
      Finset.sum_eq_zero (fun j _ => by
        rw [List.get_eq_getElem, List.getElem_ofFn, hx, zero_mul, mul_zero]), add_zero, mul_add,
      Finset.mul_sum]
    have hL := listDegree_seamVariableB (c₁ := c₁) i q β
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    refine congrArg₂ (· + ·) (congrArg (· * _) (signParity_congr ?_))
      (Finset.sum_congr rfl fun j _ => ?_)
    · rw [Int.cast_mul, hL, Int.cast_mul]
    · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← signParity_add, ← signParity_add]
      refine congrArg₂ (· * ·) (congrArg (· * _) (signParity_congr ?_)) rfl
      push_cast at hL ⊢
      rw [hL]
      ring
  · simp only [mul_zero, zero_mul, Finset.sum_const_zero]
    exact Supplements.isConfigurationIntegrable_zero

/-- **A residual coordinate in front of a term on the first piece.** -/
theorem seamTerm_markedSum_cons_residual_left {k : ℕ} (hX : MarkedCrossIntegrable G c₁ c₂ V₁ V₂)
    (Y₁ : List (c₁.gaugeData.variables ι).Point) (Y₂ : List (c₂.gaugeData.variables ι).Point)
    [DecidableEq ι] (i₀ : ι) (s : c₁.gaugeData.Res) (v : ℝ) (hp : c₁.gaugeData.deg s ≤ n)
    (α : formsOn P₂ (Set.range G.seam₂) (c₁.gaugeData.deg s))
    (hα : Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ α.1 = seamChi G c₁ s v)
    (a : List (c₁.gaugeData.variables ι).Point) (b : List (c₂.gaugeData.variables ι).Point)
    (i : Fin (k + 1) → ι) (K₁ K₂ : ℕ) (e₁ e₂ : ℤ) :
    seamTerm G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
        (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂)
        ((⟨Sum.inl (true, i₀, s), v⟩ : (c₁.gaugeData.variables ι).Point) :: a) b i K₁ K₂ e₁ e₂ =
      seamTerm G (markedSum P₁.orientation P₁.boundaryOrientation V₁
            (Y₁ ++ [(⟨Sum.inl (true, i₀, s), v⟩ : (c₁.gaugeData.variables ι).Point)]))
          (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂) a b i K₁ K₂ e₁ e₂ +
        (∑ j : Fin a.length,
          signParity ((c₁.gaugeData.variables ι).listDegree (a.take j) *
              (c₁.gaugeData.variables ι).degree (a.get j).1) *
            leafValue P₁.boundaryOrientation
              (⟨Sum.inl (true, i₀, s), v⟩ : (c₁.gaugeData.variables ι).Point) (a.get j) *
          seamTerm G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
            (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂) (a.eraseIdx j) b i
            K₁ K₂ (e₁ + 1) e₂) +
        ∑ r, if i r = i₀ then
          signParity (n + (1 - (c₁.gaugeData.deg s : ℤ)) *
              (c₁.gaugeData.variables ι).listDegree a) * Complex.I *
            seamTerm G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
              (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂) a
              (seamVariableA G i₀ α :: b) (fun j => i (r.succAbove j)) K₁ K₂ (e₁ + 1) e₂
          else 0 := by
  classical
  obtain ⟨Af, Mf, hAf, hMf, hcross⟩ := hX
  set y : (c₁.gaugeData.variables ι).Point := ⟨Sum.inl (true, i₀, s), v⟩
  have hdy : (c₁.gaugeData.variables ι).degree y.1 = 1 - (c₁.gaugeData.deg s : ℤ) := rfl
  set μ := fullKernelA G (Mf Y₂ b (k + 1) i K₂ e₂)
  -- each place of the pair
  have hplace : ∀ r : Fin (k + 1), ∃ (w : (Fin (k + 1) → Fin (n + 1)) → ℂ)
      (κc : (Fin (k + 1) → Fin (n + 1)) → SeamKernel G (k + 1)),
      (∀ q, IsBlockHomogeneous G (κc q) fun j => n - (q j : ℕ)) ∧
      (∀ q (β : ∀ j, formsOn P₁ (Set.range G.seam₁) (q j : ℕ)),
        IsConfigurationIntegrable P.orientation G.seamOrientation
          (kernelIntegrand G (fun y => List.ofFn fun j =>
            seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β j).1) j y) (κc q)) ∧
        w q * configurationIntegral P.orientation G.seamOrientation
          (kernelIntegrand G (fun y => List.ofFn fun j =>
            seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β j).1) j y) (κc q)) =
          if i r = i₀ then signParity ((1 - (c₁.gaugeData.deg s : ℤ)) * n + n + (1 - (c₁.gaugeData.deg s : ℤ)) * laterParity r q) *
            Complex.I * ((Manifold.integral (𝓡 n) G.seamOrientation (Manifold.wedgeForms
              (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β r).1) (seamChi G c₁ s v)) : ℝ) : ℂ) *
            (PowerSeries.coeff K₁ ((markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁) (List.ofFn (fun j => seamVariableB G (i (r.succAbove j))
              (β (r.succAbove j))) ++ a))).coeff (e₁ + 1) else 0) ∧
      IsConfigurationIntegrable P.orientation G.seamOrientation (fun x' y' v' =>
        ∑ q, contractionSign n q (1 - (c₁.gaugeData.deg s : ℤ) + (c₁.gaugeData.variables ι).listDegree a) *
          interleavingSign n q * w q * kernelProduct G (κc q) (μ q) x' y' v') ∧
      configurationIntegral P.orientation G.seamOrientation (fun x' y' v' =>
        ∑ q, contractionSign n q (1 - (c₁.gaugeData.deg s : ℤ) + (c₁.gaugeData.variables ι).listDegree a) *
          interleavingSign n q * w q * kernelProduct G (κc q) (μ q) x' y' v') =
        if i r = i₀ then signParity (n + (1 - (c₁.gaugeData.deg s : ℤ)) * (c₁.gaugeData.variables ι).listDegree a) *
          Complex.I * seamTerm G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁) (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂) a (seamVariableA G i₀ α :: b) (fun j => i (r.succAbove j))
            K₁ K₂ (e₁ + 1) e₂ else 0 := by
    intro r
    by_cases hr : i r = i₀
    · obtain ⟨w, κc, h1, h2, h3, h4⟩ := exists_slotTerm_left (a := a)
        (b := b) (K₁ := K₁) (K₂ := K₂) (e₁ := e₁ + 1) (e₂ := e₂) hn
        (movesToFront_markedSum (deg_gaugeData_le c₂) Y₂) hp α r i
        (Af Y₁ a k (fun j => i (r.succAbove j)) K₁ (e₁ + 1)) (fun q' => hAf _ _ _ _ _ _ _)
        (Mf Y₂ b (k + 1) i K₂ e₂) (fun q => hMf _ _ _ _ _ _ _)
        (fun u v D D' => (hcross Y₁ a Y₂ b _ (α.2.1.pullback G.seam₂_spec.1) r _ K₁ (e₁ + 1) i
          K₂ e₂ u v D D').1)
      refine ⟨w, κc, h1, fun q β => ⟨(h2 q β).1, ?_⟩, h3, ?_⟩
      · rw [if_pos hr]
        exact ((h2 q β).2).trans (by rw [← hα])
      · rw [if_pos hr, ← hr]
        exact h4
    · refine ⟨fun _ => 0, fun _ => ⟨0, fun _ => 0, fun _ => 0⟩,
        fun q => (kernel_zero_properties 0 _).1, fun q β => ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [(kernel_zero_properties (G := G) 0 fun _ => 0).2.1]
        exact Supplements.isConfigurationIntegrable_zero
      · rw [if_neg hr, zero_mul]
      · simp only [mul_zero, zero_mul, Finset.sum_const_zero]
        exact Supplements.isConfigurationIntegrable_zero
      · simp only [if_neg hr, mul_zero, zero_mul, Finset.sum_const_zero]
        simpa using BVBFV.configurationIntegral_mul_left P.orientation G.seamOrientation (0 : ℂ)
          (fun (_ : Fin 0 → P.M) (_ : Fin (k + 1) → G.S) _ => (0 : ℂ))
  choose w κc hhom hval hF hV using hplace
  rw [seamTerm_cons_left (hcon Y₁ Y₂) (hcon (Y₁ ++ [y]) Y₂) (x := y) (a := a)
    (fun j : Fin a.length => signParity ((c₁.gaugeData.variables ι).listDegree (a.take j) *
        (c₁.gaugeData.variables ι).degree (a.get j).1) *
      leafValue P₁.boundaryOrientation y (a.get j))
    μ (fun q => hMf _ _ _ _ _ _ _) w κc hhom (fun r q β => (hval r q β).1)
    (fun q β => ?_) (fun r => by rw [hdy]; exact hF r)]
  · refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
    rw [hdy]
    exact hV r
  refine (coeff_markedSum_ofFn_expand (V := V₁) (oM := P₁.orientation)
    (oN := P₁.boundaryOrientation) hn (deg_gaugeData_le c₁)
    (feynmanStateConverges_gaugeData P₁ V₁ gf₁ c₁) Y₁ a
    (fun j => seamVariableB G (i j) (β j)) y K₁ e₁).trans ?_
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, add_right_comm]
  have hL := listDegree_seamVariableB (c₁ := c₁) i q β
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (· * _) (signParity_congr ?_))
    (Finset.sum_congr rfl fun j _ => ?_)) (Finset.sum_congr rfl fun r _ => ?_)
  · rw [Int.cast_mul, hL, Int.cast_mul]
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← signParity_add, ← signParity_add]
    refine congrArg₂ (· * ·) (congrArg (· * _) (signParity_congr ?_)) rfl
    push_cast at hL ⊢
    rw [hL]
    ring
  · rw [(hval r q β).2, leafValue_residual_seamVariableB G true i₀ s v (i r) (β r)]
    by_cases hr : i r = i₀
    swap
    · rw [if_neg hr, if_neg (fun h => hr h.2.symm)]
      simp
    rw [if_pos hr, if_pos ⟨rfl, hr.symm⟩]
    by_cases hJ : (q r : ℕ) + c₁.gaugeData.deg s = n
    swap
    · rw [Manifold.integral, dif_neg (by rw [finrank_euclideanSpace_fin]; exact hJ)]
      simp
    rw [show ((-1 : ℂ) ^ n) = signParity n from (signParity_natCast n).symm]
    refine Eq.trans (b := signParity ((c₁.gaugeData.variables ι).listDegree (List.ofFn fun j =>
        seamVariableB G (i j) (β j)) * (1 - (c₁.gaugeData.deg s : ℤ)) +
      (∑ j, if j < r then (c₁.gaugeData.variables ι).degree (seamVariableB G (i j) (β j)).1 else 0) *
        (c₁.gaugeData.variables ι).degree (seamVariableB G (i r) (β r)).1 +
      (1 - (c₁.gaugeData.deg s : ℤ)) * ((n : ℤ) - 1) + (n : ℤ)) * Complex.I *
      ((Manifold.integral (𝓡 n) G.seamOrientation (Manifold.wedgeForms
        (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β r).1) (seamChi G c₁ s v)) : ℝ) : ℂ) *
      (PowerSeries.coeff K₁ ((markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁) (List.ofFn (fun j => seamVariableB G (i (r.succAbove j))
        (β (r.succAbove j))) ++ a))).coeff (e₁ + 1)) ?_ ?_
    · rw [hdy, signParity_add, signParity_add, signParity_add]
      simp only [comp_def]
      ring
    refine congrArg (fun c : ℂ => c * Complex.I * _ * _) (signParity_congr ?_)
    have hb := fun j => degree_seamVariableB_parity (c₁ := c₁) (i j) (β j)
    have hπ : ((seamParity n (q r) : ℤ) : ZMod 2) = 1 - (c₁.gaugeData.deg s : ZMod 2) := by
      have hJ' := congrArg (Nat.cast : ℕ → ZMod 2) hJ
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp only [seamParity]
      push_cast at hJ' ⊢
      linear_combination hJ' + ((q r : ℕ) : ZMod 2) * h2 * 0 + (n : ZMod 2) * h2 * 0 +
        ((n : ZMod 2)) * h2
    rw [Fin.sum_univ_succAbove (fun j => seamParity n (q j)) r] at hL
    push_cast at hL
    rw [laterParity, sum_ite_lt_eq_sum_succAbove r]
    push_cast [apply_ite (Int.cast : ℤ → ZMod 2), hb, hL, hπ]
    rw [show (∑ j : Fin k, ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2)) =
        (∑ j : Fin k, if r ≤ j.castSucc then 0 else
          ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2)) +
        ∑ j : Fin k, if r ≤ j.castSucc then
          ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2) else 0 by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp]
    generalize (∑ j : Fin k, if r ≤ j.castSucc then 0 else
      ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2)) = B₁
    generalize (∑ j : Fin k, if r ≤ j.castSucc then
      ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2) else 0) = B₂
    generalize (n : ZMod 2) = n'
    generalize (c₁.gaugeData.deg s : ZMod 2) = p'
    revert B₁ B₂ n' p'
    decide

omit hn hcon in
/-- The parity of the fields on the seam where a sum of the first piece lives. -/
theorem coeff_markedSum_seamB_eq_zero {k : ℕ} (Y₁ a : List (c₁.gaugeData.variables ι).Point)
    (i : Fin k → ι) (q : Fin k → Fin (n + 1))
    (hq : ((∑ j, seamParity n (q j) : ℤ) : ZMod 2) ≠
      (((c₁.gaugeData.variables ι).listDegree Y₁ + (c₁.gaugeData.variables ι).listDegree a : ℤ) :
        ZMod 2))
    (β : ∀ j, formsOn P₁ (Set.range G.seam₁) (q j : ℕ)) (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁
      (List.ofFn (fun j => seamVariableB G (i j) (β j)) ++ a))).coeff e = 0 := by
  rw [markedSum_eq_zero_of_listDegree_ne (deg_gaugeData_le c₁)]
  · rfl
  intro h0
  refine hq ?_
  have h := congrArg (fun t : ℤ => (t : ZMod 2)) h0
  have hL := listDegree_seamVariableB (c₁ := c₁) i q β
  simp only [GradedSpace.listDegree, List.map_append, List.sum_append, Int.cast_add,
    Int.cast_zero] at h hL ⊢
  rw [hL] at h
  refine (sub_eq_zero.1 ?_)
  rw [CharTwo.sub_eq_add]
  linear_combination h

omit hn hcon in
/-- The kernels of a sum of the first piece that vanish off its parity. -/
theorem exists_parityKernels {k : ℕ} (Y₁ a : List (c₁.gaugeData.variables ι).Point)
    (i : Fin k → ι) (K : ℕ) (e : ℤ) (κ : (Fin k → Fin (n + 1)) → SeamKernel G k)
    (hκ : ∀ q, IsSeamKernelB G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
      a i q K e (κ q)) :
    ∃ κ' : (Fin k → Fin (n + 1)) → SeamKernel G k,
      (∀ q, IsSeamKernelB G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
        a i q K e (κ' q) ∧ (κ' q).1 = (κ q).1 ∧
        (κ' q = κ q ∨ κ' q = ⟨(κ q).1, fun _ => 0, fun _ => 0⟩)) ∧
      ∀ q : Fin k → Fin (n + 1), ((∑ j, seamParity n (q j) : ℤ) : ZMod 2) ≠
          (((c₁.gaugeData.variables ι).listDegree Y₁ +
            (c₁.gaugeData.variables ι).listDegree a : ℤ) : ZMod 2) →
        ∀ μ x y v, kernelProduct G (κ' q) μ x y v = 0 := by
  classical
  refine ⟨fun q => if ((∑ j, seamParity n (q j) : ℤ) : ZMod 2) =
      (((c₁.gaugeData.variables ι).listDegree Y₁ + (c₁.gaugeData.variables ι).listDegree a : ℤ) :
        ZMod 2) then κ q else ⟨(κ q).1, fun _ => 0, fun _ => 0⟩, fun q => ?_, fun q hq => ?_⟩
  · dsimp only
    split_ifs with hq
    · exact ⟨hκ q, rfl, Or.inl rfl⟩
    · obtain ⟨h1, h2, -⟩ := kernel_zero_properties (G := G) (κ q).1 fun j => n - (q j : ℕ)
      refine ⟨⟨h1, fun β => ?_⟩, rfl, Or.inr rfl⟩
      rw [h2, coeff_markedSum_seamB_eq_zero Y₁ a i q hq β]
      refine ⟨Supplements.isConfigurationIntegrable_zero, ?_⟩
      · symm
        simpa using BVBFV.configurationIntegral_mul_left P.orientation G.seamOrientation (0 : ℂ)
          (fun (_ : Fin 0 → P.M) (_ : Fin k → G.S) _ => (0 : ℂ))
  · simp only [if_neg hq]
    exact (kernel_zero_properties (G := G) (κ q).1 fun j => n - (q j : ℕ)).2.2

omit hn hcon in
/-- The whole forms of a sum of the first piece that vanish off its parity. -/
theorem exists_parityForms {k : ℕ} (Y₁ a : List (c₁.gaugeData.variables ι).Point)
    (i : Fin k → ι) (K : ℕ) (e : ℤ)
    (A : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (hA : ∀ q, IsSeamKernelB G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
      a i q K e (fullKernelB G A q)) :
    ∃ A' : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ,
      (∀ q, IsSeamKernelB G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
        a i q K e (fullKernelB G A' q)) ∧
      (∀ v D, A' v D = A v D ∨ A' v D = fun _ => 0) ∧
      ∀ q : Fin k → Fin (n + 1), ((∑ j, seamParity n (q j) : ℤ) : ZMod 2) ≠
          (((c₁.gaugeData.variables ι).listDegree Y₁ +
            (c₁.gaugeData.variables ι).listDegree a : ℤ) : ZMod 2) →
        ∀ μ x y v, kernelProduct G (fullKernelB G A' q) μ x y v = 0 := by
  classical
  set good : ℕ → Prop := fun D => ((k : ℤ) * ((n : ℤ) + 1) + ((k : ℤ) * n - D) : ℤ) =
    ((((c₁.gaugeData.variables ι).listDegree Y₁ + (c₁.gaugeData.variables ι).listDegree a : ℤ) :
      ZMod 2)) with hgood
  have hiff : ∀ q : Fin k → Fin (n + 1), good (∑ j, (n - (q j : ℕ))) ↔
      ((∑ j, seamParity n (q j) : ℤ) : ZMod 2) =
        (((c₁.gaugeData.variables ι).listDegree Y₁ + (c₁.gaugeData.variables ι).listDegree a : ℤ) :
          ZMod 2) := fun q => by
    simp only [hgood, seamParity]
    push_cast [Nat.cast_sub (Nat.le_of_lt_succ (q _).2)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring_nf
  refine ⟨fun v D => if good D then A v D else fun _ => 0, fun q => ?_, fun v D => ?_,
    fun q hq => ?_⟩
  · by_cases hq : good (∑ j, (n - (q j : ℕ)))
    · simpa [fullKernelB, blockKernel, if_pos hq] using hA q
    · refine ⟨isBlockHomogeneous_blockKernel _ _, fun β => ?_⟩
      have h0 : fullKernelB G (fun v D => if good D then A v D else fun _ => 0) q =
          ⟨∑ j, (n - (q j : ℕ)), fun _ => 0, fun _ => 0⟩ := by
        simp [fullKernelB, blockKernel, if_neg hq, blockPart_zero]
      rw [h0, (kernel_zero_properties (G := G) _ fun j => n - (q j : ℕ)).2.1,
        coeff_markedSum_seamB_eq_zero Y₁ a i q (fun h => hq ((hiff q).2 h)) β]
      refine ⟨Supplements.isConfigurationIntegrable_zero, ?_⟩
      · symm
        simpa using BVBFV.configurationIntegral_mul_left P.orientation G.seamOrientation (0 : ℂ)
          (fun (_ : Fin 0 → P.M) (_ : Fin k → G.S) _ => (0 : ℂ))
  · dsimp only
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have hq' : ¬ good (∑ j, (n - (q j : ℕ))) := fun h => hq ((hiff q).1 h)
    rw [show fullKernelB G (fun v D => if good D then A v D else fun _ => 0) q =
        ⟨∑ j, (n - (q j : ℕ)), fun _ => 0, fun _ => 0⟩ by
      simp [fullKernelB, blockKernel, if_neg hq', blockPart_zero]]
    exact (kernel_zero_properties (G := G) _ fun j => n - (q j : ℕ)).2.2

/-- **An entry in front of a term on the second piece that meets no field on the seam.** -/
theorem seamTerm_markedSum_cons_right {k : ℕ} (Y₁ : List (c₁.gaugeData.variables ι).Point)
    (Y₂ : List (c₂.gaugeData.variables ι).Point) (x : (c₂.gaugeData.variables ι).Point)
    (a : List (c₁.gaugeData.variables ι).Point) (b : List (c₂.gaugeData.variables ι).Point)
    (i : Fin k → ι) (K₁ K₂ : ℕ) (e₁ e₂ : ℤ)
    (hx : ∀ (r : Fin k) (q : ℕ) (α : formsOn P₂ (Set.range G.seam₂) q),
      leafValue P₂.boundaryOrientation x (seamVariableA G (i r) α) = 0) :
    seamTerm G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
        (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂) a (x :: b) i K₁ K₂ e₁ e₂ =
      signParity (((c₁.gaugeData.variables ι).listDegree Y₁ +
            (c₁.gaugeData.variables ι).listDegree a) * (c₂.gaugeData.variables ι).degree x.1) *
          seamTerm G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
            (markedSum P₂.orientation P₂.boundaryOrientation V₂ (Y₂ ++ [x])) a b i K₁ K₂ e₁ e₂ +
        ∑ j : Fin b.length,
          signParity ((c₂.gaugeData.variables ι).listDegree (b.take j) *
              (c₂.gaugeData.variables ι).degree (b.get j).1) *
            leafValue P₂.boundaryOrientation x (b.get j) *
          seamTerm G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
            (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂) a (b.eraseIdx j) i
            K₁ K₂ e₁ (e₂ + 1) := by
  classical
  choose κ₁ hκ₁ using fun q => (hcon Y₁ Y₂).kernelB a i q K₁ e₁
  obtain ⟨κ, hκ, hκD⟩ := exists_parityKernels Y₁ a i K₁ e₁ κ₁ hκ₁
  have hz := fun q : Fin k → Fin (n + 1) => kernel_zero_properties (G := G) 0 fun j => (q j : ℕ)
  rw [seamTerm_cons_right (hcon Y₁ Y₂) (hcon Y₁ (Y₂ ++ [x])) (x := x) (b := b)
    (fun j : Fin b.length => signParity ((c₂.gaugeData.variables ι).listDegree (b.take j) *
        (c₂.gaugeData.variables ι).degree (b.get j).1) *
      leafValue P₂.boundaryOrientation x (b.get j))
    _ κ (fun q => (hκ q).1) hκD (fun _ _ => 0) (fun _ _ => ⟨0, fun _ => 0, fun _ => 0⟩)
    (fun r q => (hz q).1) (fun r q α => ?_) (fun q α => ?_) (fun r => ?_)]
  · simp only [mul_zero, zero_mul, Finset.sum_const_zero]
    rw [show configurationIntegral P.orientation G.seamOrientation (fun (_ : Fin 0 → P.M)
        (_ : Fin k → G.S) (_ : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) => (0 : ℂ)) = 0
      by simpa using
        BVBFV.configurationIntegral_mul_left P.orientation G.seamOrientation (0 : ℂ)
          (fun (_ : Fin 0 → P.M) (_ : Fin k → G.S) _ => (0 : ℂ))]
    simp only [Finset.sum_const_zero, add_zero]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    rw [← mul_add, mul_left_comm (signParity (_ * (_ + _))),
      signParity_mul_leafValue (deg_gaugeData_le c₂)]
  · rw [(hz q).2.1]
    exact Supplements.isConfigurationIntegrable_zero
  · rw [coeff_markedSum_expand hn (deg_gaugeData_le c₂)
        (feynmanStateConverges_gaugeData P₂ V₂ gf₂ c₂),
      Finset.sum_eq_zero (fun j _ => by
        rw [List.get_eq_getElem, List.getElem_ofFn, hx, zero_mul, mul_zero]), add_zero, mul_add,
      Finset.mul_sum]
    have hL := listDegree_seamVariableA (c₂ := c₂) i q α
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    refine congrArg₂ (· + ·) (congrArg (· * _) (signParity_congr ?_))
      (Finset.sum_congr rfl fun j _ => ?_)
    · rw [Int.cast_mul, hL, Int.cast_mul]
    · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← signParity_add, ← signParity_add]
      refine congrArg₂ (· * ·) (congrArg (· * _) (signParity_congr ?_)) rfl
      push_cast at hL ⊢
      rw [hL]
      ring
  · simp only [mul_zero, zero_mul, Finset.sum_const_zero]
    exact Supplements.isConfigurationIntegrable_zero

/-- **A residual coordinate in front of a term on the second piece.** -/
theorem seamTerm_markedSum_cons_residual_right {k : ℕ} (hX : MarkedCrossIntegrable G c₁ c₂ V₁ V₂)
    (Y₁ : List (c₁.gaugeData.variables ι).Point) (Y₂ : List (c₂.gaugeData.variables ι).Point)
    [DecidableEq ι] (i₀ : ι) (s : c₂.gaugeData.Res) (v : ℝ)
    (hp : n + 1 - c₂.gaugeData.deg s ≤ n)
    (β : formsOn P₁ (Set.range G.seam₁) (n + 1 - c₂.gaugeData.deg s))
    (hβ : Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ β.1 = seamChiDual G c₂ s v)
    (a : List (c₁.gaugeData.variables ι).Point) (b : List (c₂.gaugeData.variables ι).Point)
    (i : Fin (k + 1) → ι) (K₁ K₂ : ℕ) (e₁ e₂ : ℤ) :
    seamTerm G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
        (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂) a
        ((⟨Sum.inl (false, i₀, s), v⟩ : (c₂.gaugeData.variables ι).Point) :: b) i K₁ K₂ e₁ e₂ =
      signParity (((c₁.gaugeData.variables ι).listDegree Y₁ +
            (c₁.gaugeData.variables ι).listDegree a) * ((c₂.gaugeData.deg s : ℤ) - 2)) *
          seamTerm G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
            (markedSum P₂.orientation P₂.boundaryOrientation V₂
              (Y₂ ++ [(⟨Sum.inl (false, i₀, s), v⟩ : (c₂.gaugeData.variables ι).Point)]))
            a b i K₁ K₂ e₁ e₂ +
        (∑ j : Fin b.length,
          signParity ((c₂.gaugeData.variables ι).listDegree (b.take j) *
              (c₂.gaugeData.variables ι).degree (b.get j).1) *
            leafValue P₂.boundaryOrientation
              (⟨Sum.inl (false, i₀, s), v⟩ : (c₂.gaugeData.variables ι).Point) (b.get j) *
          seamTerm G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
            (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂) a (b.eraseIdx j) i
            K₁ K₂ e₁ (e₂ + 1)) +
        ∑ r, if i r = i₀ then
          signParity (n + ((n : ℤ) - 1 - ((n + 1 - c₂.gaugeData.deg s : ℕ) : ℤ)) *
              (c₁.gaugeData.variables ι).listDegree a) * Complex.I *
            seamTerm G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
              (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂)
              (seamVariableB G i₀ β :: a) b (fun j => i (r.succAbove j)) K₁ K₂ e₁ (e₂ + 1)
          else 0 := by
  classical
  obtain ⟨Af, Mf, hAf, hMf, hcross⟩ := hX
  obtain ⟨A', hA', hA'or, hA'D⟩ := exists_parityForms Y₁ a i K₁ e₁
    (Af Y₁ a (k + 1) i K₁ e₁) fun q => hAf _ _ _ _ _ _ _
  set κ := fullKernelB G A' with hκdef
  set z : (c₂.gaugeData.variables ι).Point := ⟨Sum.inl (false, i₀, s), v⟩
  have hdz : (c₂.gaugeData.variables ι).degree z.1 = (c₂.gaugeData.deg s : ℤ) - 2 := rfl
  -- each place of the pair
  have hplace : ∀ r : Fin (k + 1), ∃ (w : (Fin (k + 1) → Fin (n + 1)) → ℂ)
      (μc : (Fin (k + 1) → Fin (n + 1)) → SeamKernel G (k + 1)),
      (∀ q, IsBlockHomogeneous G (μc q) fun j => (q j : ℕ)) ∧
      (∀ q (α : ∀ j, formsOn P₂ (Set.range G.seam₂) (n - (q j : ℕ))),
        IsConfigurationIntegrable P.orientation G.seamOrientation
          (kernelIntegrand G (fun y => List.ofFn fun j =>
            seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (α j).1) j y) (μc q)) ∧
        w q * configurationIntegral P.orientation G.seamOrientation
          (kernelIntegrand G (fun y => List.ofFn fun j =>
            seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (α j).1) j y) (μc q)) =
          if i r = i₀ then
            signParity (1 + ((n : ℤ) - 1 - ((n + 1 - c₂.gaugeData.deg s : ℕ) : ℤ)) *
              laterParity r q) *
            Complex.I * ((Manifold.integral (𝓡 n) G.seamOrientation (Manifold.wedgeForms
              (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (α r).1) (seamChiDual G c₂ s v)) : ℝ) : ℂ) *
            (PowerSeries.coeff K₂ (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂
              (List.ofFn (fun j => seamVariableA G (i (r.succAbove j))
                (α (r.succAbove j))) ++ b))).coeff (e₂ + 1) else 0) ∧
      IsConfigurationIntegrable P.orientation G.seamOrientation (fun x' y' v' =>
        ∑ q, contractionSign n q ((c₁.gaugeData.variables ι).listDegree a) *
          interleavingSign n q * w q * kernelProduct G (κ q) (μc q) x' y' v') ∧
      configurationIntegral P.orientation G.seamOrientation (fun x' y' v' =>
        ∑ q, contractionSign n q ((c₁.gaugeData.variables ι).listDegree a) *
          interleavingSign n q * w q * kernelProduct G (κ q) (μc q) x' y' v') =
        if i r = i₀ then
          signParity (n + ((n : ℤ) - 1 - ((n + 1 - c₂.gaugeData.deg s : ℕ) : ℤ)) *
            (c₁.gaugeData.variables ι).listDegree a) * Complex.I *
          seamTerm G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
            (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂)
            (seamVariableB G i₀ β :: a) b (fun j => i (r.succAbove j)) K₁ K₂ e₁ (e₂ + 1)
        else 0 := by
    intro r
    by_cases hr : i r = i₀
    · obtain ⟨w, μc, h1, h2, h3, h4⟩ := exists_slotTerm_right (a := a) (b := b)
        (f₂ := markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂)
        (K₁ := K₁) (K₂ := K₂) (e₁ := e₁) (e₂ := e₂ + 1) hn
        (movesToFront_markedSum (deg_gaugeData_le c₁) Y₁) hp β r i A' hA'
        (Mf Y₂ b k (fun j => i (r.succAbove j)) K₂ (e₂ + 1)) (fun q' => hMf _ _ _ _ _ _ _)
        (fun u v D D' => by
          rcases hA'or v D' with h0 | h0
          · rw [h0]
            exact (hcross Y₁ a Y₂ b _ (β.2.1.pullback G.seam₁_spec.1) r _ K₂ (e₂ + 1) i K₁ e₁
              u v D D').2
          · rw [h0]
            refine (congrArg (IsConfigurationIntegrable P.orientation G.seamOrientation)
              (funext₂ fun c ch => funext fun w => ?_)).mpr
                Supplements.isConfigurationIntegrable_zero
            simp only [slotIntegrand, slotForms, List.map_cons, List.map_nil, List.cons_append,
              List.nil_append]
            rw [_root_.BVBFV.wedgeValue_eq_zero_of_mem (q := D') (by simp)]
            simp)
      refine ⟨w, μc, h1, fun q α => ⟨(h2 q α).1, ?_⟩, h3, ?_⟩
      · rw [if_pos hr]
        exact ((h2 q α).2).trans (by rw [← hβ])
      · rw [if_pos hr, ← hr]
        exact h4
    · refine ⟨fun _ => 0, fun _ => ⟨0, fun _ => 0, fun _ => 0⟩,
        fun q => (kernel_zero_properties 0 _).1, fun q α => ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [(kernel_zero_properties (G := G) 0 fun _ => 0).2.1]
        exact Supplements.isConfigurationIntegrable_zero
      · rw [if_neg hr, zero_mul]
      · simp only [mul_zero, zero_mul, Finset.sum_const_zero]
        exact Supplements.isConfigurationIntegrable_zero
      · simp only [if_neg hr, mul_zero, zero_mul, Finset.sum_const_zero]
        simpa using BVBFV.configurationIntegral_mul_left P.orientation G.seamOrientation (0 : ℂ)
          (fun (_ : Fin 0 → P.M) (_ : Fin (k + 1) → G.S) _ => (0 : ℂ))
  choose w μc hhom hval hF hV using hplace
  rw [seamTerm_cons_right (hcon Y₁ Y₂) (hcon Y₁ (Y₂ ++ [z])) (x := z) (b := b)
    (fun j : Fin b.length => signParity ((c₂.gaugeData.variables ι).listDegree (b.take j) *
        (c₂.gaugeData.variables ι).degree (b.get j).1) *
      leafValue P₂.boundaryOrientation z (b.get j))
    _ κ hA' hA'D w μc hhom (fun r q α => (hval r q α).1)
    (fun q α => ?_) hF]
  · rw [hdz]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_))
      (Finset.sum_congr rfl fun r _ => hV r)
    rw [← hdz, ← mul_add, mul_left_comm (signParity (_ * (_ + _))),
      signParity_mul_leafValue (deg_gaugeData_le c₂)]
  refine (coeff_markedSum_ofFn_expand (V := V₂) (oM := P₂.orientation)
    (oN := P₂.boundaryOrientation) hn (deg_gaugeData_le c₂)
    (feynmanStateConverges_gaugeData P₂ V₂ gf₂ c₂) Y₂ b
    (fun j => seamVariableA G (i j) (α j)) z K₂ e₂).trans ?_
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, add_right_comm]
  have hL := listDegree_seamVariableA (c₂ := c₂) i q α
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (· * _) (signParity_congr ?_))
    (Finset.sum_congr rfl fun j _ => ?_)) (Finset.sum_congr rfl fun r _ => ?_)
  · rw [Int.cast_mul, hL, Int.cast_mul]
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← signParity_add, ← signParity_add]
    refine congrArg₂ (· * ·) (congrArg (· * _) (signParity_congr ?_)) rfl
    push_cast at hL ⊢
    rw [hL]
    ring
  · rw [(hval r q α).2, leafValue_residual_seamVariableA G false i₀ s v (i r) (α r)]
    by_cases hr : i r = i₀
    swap
    · rw [if_neg hr, if_neg (fun h => hr h.2.symm)]
      simp
    rw [if_pos hr, if_pos ⟨rfl, hr.symm⟩]
    have hqn := Nat.le_of_lt_succ (q r).2
    by_cases hJ : n - (q r : ℕ) + (n + 1 - c₂.gaugeData.deg s) = n
    swap
    · rw [Manifold.integral, dif_neg (by rw [finrank_euclideanSpace_fin]; exact hJ)]
      simp
    refine Eq.trans (b := signParity ((c₂.gaugeData.variables ι).listDegree (List.ofFn fun j =>
        seamVariableA G (i j) (α j)) * ((c₂.gaugeData.deg s : ℤ) - 2) +
      (∑ j, if j < r then (c₂.gaugeData.variables ι).degree (seamVariableA G (i j) (α j)).1 else 0) *
        (c₂.gaugeData.variables ι).degree (seamVariableA G (i r) (α r)).1 +
      ((c₂.gaugeData.deg s : ℤ) - 2) + 1) * Complex.I *
      ((Manifold.integral (𝓡 n) G.seamOrientation (Manifold.wedgeForms
        (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (α r).1) (seamChiDual G c₂ s v)) : ℝ) : ℂ) *
      (PowerSeries.coeff K₂ (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂
        (List.ofFn (fun j => seamVariableA G (i (r.succAbove j))
          (α (r.succAbove j))) ++ b))).coeff (e₂ + 1)) ?_ ?_
    · rw [hdz, signParity_add, signParity_add, signParity_add,
        show signParity 1 = -1 by simpa using signParity_natCast 1]
      simp only [comp_def]
      ring
    refine congrArg (fun c : ℂ => c * Complex.I * _ * _) (signParity_congr ?_)
    have hb := fun j => degree_seamVariableA_parity (c₂ := c₂) (i j)
      (Nat.le_of_lt_succ (q j).2) (α j)
    have hqr : (q r : ℕ) = n + 1 - c₂.gaugeData.deg s := by omega
    have hm : (((n + 1 - c₂.gaugeData.deg s : ℕ)) : ZMod 2) =
        (n : ZMod 2) + 1 - (c₂.gaugeData.deg s : ZMod 2) := by
      rw [Nat.cast_sub (deg_gaugeData_le c₂ s)]
      push_cast
      rfl
    have hπ : ((seamParity n (q r) : ℤ) : ZMod 2) = (c₂.gaugeData.deg s : ZMod 2) := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp only [seamParity, hqr]
      push_cast [hm]
      linear_combination ((n : ZMod 2) + 1 - (c₂.gaugeData.deg s : ZMod 2)) * h2
    rw [Fin.sum_univ_succAbove (fun j => seamParity n (q j)) r] at hL
    push_cast at hL
    rw [laterParity, sum_ite_lt_eq_sum_succAbove r]
    push_cast [apply_ite (Int.cast : ℤ → ZMod 2), hb, hL, hπ, hm]
    rw [show (∑ j : Fin k, ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2)) =
        (∑ j : Fin k, if r ≤ j.castSucc then 0 else
          ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2)) +
        ∑ j : Fin k, if r ≤ j.castSucc then
          ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2) else 0 by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp]
    generalize (∑ j : Fin k, if r ≤ j.castSucc then 0 else
      ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2)) = B₁
    generalize (∑ j : Fin k, if r ≤ j.castSucc then
      ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2) else 0) = B₂
    generalize (n : ZMod 2) = n'
    generalize (c₂.gaugeData.deg s : ZMod 2) = p'
    revert B₁ B₂ n' p'
    decide

end Terms

end QuantisationTheory.BVBFV

end
