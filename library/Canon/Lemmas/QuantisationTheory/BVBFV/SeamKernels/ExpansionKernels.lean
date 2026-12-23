/-
Kernels along a seam from expansions of the dependence on seam fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamKernelUnique
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Linear
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.JointIntegrable
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.KernelExpansion
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.SeamMaps
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.TermKernel

/-!
# Kernels from expansions

An expansion of a dependence on seam fields gives kernels of all degrees, combinations of parts of
fibre forms of products of regular factors.  Two functionals with expansions on the two sides of a
seam, the first vanishing on many seam fields at each order, can be contracted along it: by the
signs of Wick's rule the sum over the degrees of the products of parts is a constant times the
product of two whole fibre forms, which is absolutely integrable.

## Main results

* `QuantisationTheory.BVBFV.exists_expansionKernels`
* `QuantisationTheory.BVBFV.isConfigurationIntegrable_expansionKernels`
* `QuantisationTheory.BVBFV.seamContractible_of_expansions`
-/

open MeasureTheory Module Set Function Filter Manifold
open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n k : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}

/-- A kernel of one product is homogeneous in the blocks. -/
theorem isBlockHomogeneous_termKernel {P' : PolarisedManifold n} {gd : GaugeData n P'.M P'.N}
    {K m : ℕ} (L : List (PointFactor n K (k + m) P'.M P'.N)) (σ : G.S → P'.N) (D : ℕ)
    (deg : Fin k → ℕ) : IsBlockHomogeneous G (termKernel gd L σ D deg) deg := fun _ c w =>
  ⟨blockPart_scale deg _ c w, show (0 : ℝ) = _ * (0 : ℝ) from (mul_zero _).symm⟩

/-- **An expansion gives kernels.** -/
theorem exists_expansionKernels {P' : PolarisedManifold n} {σ : G.S → P'.N} {ε : ℝ}
    (h : IsSeamMap G.seamOrientation P'.boundaryOrientation σ ε) {gd : GaugeData n P'.M P'.N}
    (hincl : gd.incl = P'.incl) (heta : IsSmoothOnTwoPoints P' gd.eta) {inA : Bool} {K : ℕ}
    {val : (u : Fin k → ℕ) → (∀ r, formsOn P' (range σ) (u r)) → ℤ → ℂ}
    (hexp : HasSeamExpansion P' gd inA (range σ) K val)
    (u deg : (Fin k → Fin (n + 1)) → Fin k → ℕ) (hq : ∀ q r, u q r + deg q r = n) :
    ∃ (m T : ℕ) (ex : Fin T → ℤ) (D : Fin T → ℕ)
      (L : Fin T → List (PointFactor n K (k + m) P'.M P'.N)) (c : Fin T → ℂ)
      (κ : (Fin k → Fin (n + 1)) → ℤ → SeamKernel G k),
      (∀ t, ∀ j ∈ L t, j.IsRegular) ∧
      (∀ q e, IsBlockHomogeneous G (κ q e) (deg q) ∧ ∀ β : ∀ r, formsOn P' (range σ) (u q r),
        IsConfigurationIntegrable P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun r =>
              seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) σ (β r).1) r y) (κ q e)) ∧
        val (u q) β e = configurationIntegral P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun r =>
              seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) σ (β r).1) r y) (κ q e))) ∧
      (∀ q, ∀ e ∉ Finset.univ.image ex, ∀ β, val (u q) β e = 0) ∧
      ∀ q e μ x y w,
        kernelProduct G (κ q e) μ x y w = ∑ t ∈ Finset.univ.filter (fun t => ex t = e),
          c t * degreePairSign n inA (u q) *
            kernelProduct G (termKernel gd (L t) σ (D t) (deg q)) μ x y w ∧
        kernelProduct G μ (κ q e) x y w = ∑ t ∈ Finset.univ.filter (fun t => ex t = e),
          c t * degreePairSign n inA (u q) *
            kernelProduct G μ (termKernel gd (L t) σ (D t) (deg q)) x y w := by
  classical
  obtain ⟨m, T, ex, D, L, z, hL, hval⟩ := hexp
  set c : Fin T → ℂ := fun t => z t * ((frameConstant n k K m : ℂ) * (ε : ℂ) ^ k)
  choose κ hκ hfs hprod using fun q (e : ℤ) => exists_kernel_sum
    (Finset.univ.filter fun t => ex t = e) (fun t => c t * degreePairSign n inA (u q))
    (fun t => (termKernel gd (L t) σ (D t) (deg q) : SeamKernel G k))
    fun t _ => isBlockHomogeneous_termKernel (L t) σ (D t) (deg q)
  have hu : ∀ q r, u q r ≤ n := fun q r => hq q r ▸ Nat.le_add_right _ _
  refine ⟨m, T, ex, D, L, c, κ, hL, fun q e => ⟨hκ q e, fun β => ?_⟩, fun q e he β => ?_, hprod⟩
  swap
  · rw [hval (u q) (hu q) β e, Finset.sum_eq_zero]
    exact fun t ht => absurd
      (Finset.mem_image.2 ⟨t, Finset.mem_univ _, (Finset.mem_filter.1 ht).2.1⟩) he
  set F : Fin T → (Fin 0 → P.M) → (Fin k → G.S) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun t =>
    kernelIntegrand G (fun y => List.ofFn fun r =>
      seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) σ (β r).1) r y)
      (termKernel gd (L t) σ (D t) (deg q))
  have hdeg : (∑ r, u q r) + ∑ r, deg q r = k * n := by
    rw [← Finset.sum_add_distrib]
    simp [hq]
  have hFzero : ∀ t, (∑ r, u q r) + D t ≠ k * n → F t = fun _ _ _ => 0 := fun t ht => by
    funext x y w
    simp only [F, kernelIntegrand, termKernel, Pi.zero_apply,
      blockPart_eq_zero_of_sum_ne (deg := deg q) (D := D t) (by omega)]
    rw [wedgeValue_eq_zero_of_mem (q := D t) (by simp)]
    simp
  have hF : ∀ t, IsConfigurationIntegrable P.orientation G.seamOrientation (F t) ∧
      ((∑ r, u q r) + D t = k * n →
        configurationIntegral P'.orientation P'.boundaryOrientation
            (frontIntegrand (factorForms gd (L t)) (q := u q) fun r => (β r).1) =
          (frameConstant n k K m : ℂ) * (ε : ℂ) ^ k *
            configurationIntegral P.orientation G.seamOrientation (F t)) := fun t => by
    by_cases ht : (∑ r, u q r) + D t = k * n
    · have h' := h.configurationIntegral_termKernel P.orientation hincl heta (hL t) (hq q) ht β
        (F := F t) fun x y w => by
          simp only [F, kernelIntegrand, termKernel, Pi.zero_apply, seamFactor]
          rw [wedgeValue_eq_zero_of_mem (q := D t)
            (l := _ ++ [(⟨D t, 0⟩ : HomForm (PowerVector n k))]) (by simp)]
          simp
      exact ⟨h'.1, fun _ => h'.2⟩
    · refine ⟨?_, fun h' => absurd h' ht⟩
      rw [hFzero t ht]
      exact Supplements.isConfigurationIntegrable_zero
  have hcF : ∀ t ∈ Finset.univ.filter (fun t => ex t = e),
      IsConfigurationIntegrable P.orientation G.seamOrientation fun x y w =>
        c t * degreePairSign n inA (u q) * F t x y w :=
    fun t _ => (hF t).1.mul_left (c t * degreePairSign n inA (u q))
  obtain ⟨h1, h2⟩ := configurationIntegral_finsetSum (oM := P.orientation)
    (oN := G.seamOrientation) _ _ hcF
  rw [hfs]
  refine ⟨h1, ?_⟩
  rw [h2, hval (u q) (hu q) β e]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun t _ =>
    (configurationIntegral_mul_left _ _ (c t * degreePairSign n inA (u q)) (F t)).symm)
  rw [← Finset.filter_filter]
  refine (Finset.sum_congr rfl fun t ht => ?_).trans (Finset.sum_filter_of_ne
    (s := Finset.univ.filter fun t => ex t = e) (p := fun t => (∑ r, u q r) + D t = k * n)
    fun t _ hne => by_contra fun ht => hne ?_)
  · rw [(hF t).2 (Finset.mem_filter.1 ht).2]
    simp only [c]
    ring
  · rw [hFzero t ht]
    simp [Supplements.configurationIntegral_zero]

/-- **The signed sum of products of kernels from expansions is integrable.** -/
theorem isConfigurationIntegrable_expansionKernels (d : ℤ) {gd₁ : GaugeData n P₁.M P₁.N}
    {gd₂ : GaugeData n P₂.M P₂.N} (hincl₁ : gd₁.incl = P₁.incl)
    (heta₁ : IsSmoothOnTwoPoints P₁ gd₁.eta) (hincl₂ : gd₂.incl = P₂.incl)
    (heta₂ : IsSmoothOnTwoPoints P₂ gd₂.eta) {K₁ K₂ m₁ m₂ T₁ T₂ : ℕ} {D₁ : Fin T₁ → ℕ}
    {D₂ : Fin T₂ → ℕ} {L₁ : Fin T₁ → List (PointFactor n K₁ (k + m₁) P₁.M P₁.N)}
    {L₂ : Fin T₂ → List (PointFactor n K₂ (k + m₂) P₂.M P₂.N)} {z₁ : Fin T₁ → ℂ}
    {z₂ : Fin T₂ → ℂ} (hL₁ : ∀ t, ∀ j ∈ L₁ t, j.IsRegular) (hL₂ : ∀ t, ∀ j ∈ L₂ t, j.IsRegular)
    {s₁ : Finset (Fin T₁)} {s₂ : Finset (Fin T₂)} {κ μ : (Fin k → Fin (n + 1)) → SeamKernel G k}
    (hκ : ∀ q μ x y w, kernelProduct G (κ q) μ x y w = ∑ t ∈ s₁,
      z₁ t * degreePairSign n false (fun r => (q r : ℕ)) *
        kernelProduct G (termKernel gd₁ (L₁ t) G.seam₁ (D₁ t) fun r => n - (q r : ℕ)) μ x y w)
    (hμ : ∀ q κ x y w, kernelProduct G κ (μ q) x y w = ∑ t ∈ s₂,
      z₂ t * degreePairSign n true (fun r => n - (q r : ℕ)) *
        kernelProduct G κ (termKernel gd₂ (L₂ t) G.seam₂ (D₂ t) fun r => (q r : ℕ)) x y w) :
    IsConfigurationIntegrable P.orientation G.seamOrientation (signedKernelSum G d κ μ) := by
  classical
  have hle : ∀ (q : Fin k → Fin (n + 1)) r, (q r : ℕ) ≤ n := fun q r => Nat.le_of_lt_succ (q r).2
  obtain ⟨C, hC⟩ := exists_contractionSign_mul_degreePairSign n k d
  set J : Fin T₁ × Fin T₂ → (Fin 0 → P.M) → (Fin k → G.S) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun p _ y w =>
    z₁ p.1 * z₂ p.2 * C (k * n - D₁ p.1) *
      (wedgeValue (seamFormFactors [] y ++
        [⟨D₁ p.1, pieceFibre G.seam₁ id gd₁ (L₁ p.1) (D₁ p.1) y⟩,
          ⟨D₂ p.2, pieceFibre G.seam₂ id gd₂ (L₂ p.2) (D₂ p.2) y⟩]) (fun a => (w a).2) : ℂ)
  have hJ : ∀ p ∈ s₁ ×ˢ s₂, IsConfigurationIntegrable P.orientation G.seamOrientation (J p) :=
    fun p _ => (isConfigurationIntegrable_jointFibre P.orientation (isSeamMap_seam₁ G)
      (isSeamMap_seam₂ G) injective_id injective_id hincl₁ heta₁ hincl₂ heta₂ (L₀ := []) (by simp)
      (hL₁ p.1) (hL₂ p.2) (D₁ p.1) (D₂ p.2)).mul_left (z₁ p.1 * z₂ p.2 * C (k * n - D₁ p.1))
  refine (congrArg (IsConfigurationIntegrable P.orientation G.seamOrientation)
    (funext fun x => funext fun y => funext fun w => ?_)).mpr
      (configurationIntegral_finsetSum _ J hJ).1
  set W : (Fin k → Fin (n + 1)) → Fin T₁ × Fin T₂ → ℂ := fun q p => (wedgeValue
    [(⟨D₁ p.1, blockPart (fun r => n - (q r : ℕ))
        (pieceFibre G.seam₁ id gd₁ (L₁ p.1) (D₁ p.1) y)⟩ : HomForm (PowerVector n k)),
      ⟨D₂ p.2, blockPart (fun r => (q r : ℕ))
        (pieceFibre G.seam₂ id gd₂ (L₂ p.2) (D₂ p.2) y)⟩] (fun a => (w a).2) : ℂ)
  have hterm : ∀ q t s, kernelProduct G (termKernel gd₁ (L₁ t) G.seam₁ (D₁ t)
        fun r => n - (q r : ℕ)) (termKernel gd₂ (L₂ s) G.seam₂ (D₂ s)
        fun r => (q r : ℕ)) x y w = W q (t, s) := fun q t s => by
    simp only [kernelProduct, kernelIntegrand, termKernel, Pi.zero_apply, List.cons_append,
      List.nil_append, W]
    rw [wedgeValue_eq_zero_of_mem (q := D₂ s) (l := [_, ⟨D₂ s, 0⟩]) (by simp),
      wedgeValue_eq_zero_of_mem (q := D₁ t) (l := [⟨D₁ t, 0⟩, _]) (by simp),
      wedgeValue_eq_zero_of_mem (q := D₁ t) (l := [⟨D₁ t, 0⟩, _]) (by simp)]
    simp
  have hconst : ∀ q p, contractionSign n q d * interleavingSign n q *
      ((z₁ p.1 * degreePairSign n false fun r => (q r : ℕ)) *
        ((z₂ p.2 * degreePairSign n true fun r => n - (q r : ℕ)) * W q p)) =
      z₁ p.1 * z₂ p.2 * C (k * n - D₁ p.1) * W q p := fun q p => by
    by_cases hq : ∑ r, (n - (q r : ℕ)) = D₁ p.1
    · have hsq : ∑ r, (q r : ℕ) = k * n - D₁ p.1 := by
        have : (∑ r, (n - (q r : ℕ))) + ∑ r, (q r : ℕ) = k * n := by
          rw [← Finset.sum_add_distrib]
          simp [Nat.sub_add_cancel (hle q _)]
        omega
      rw [← hsq, ← hC q]
      ring
    · have hW : W q p = 0 := by
        simp only [W, blockPart_eq_zero_of_sum_ne (Ne.symm hq)]
        rw [wedgeValue_eq_zero_of_mem (q := D₁ p.1) (by simp)]
        simp
      simp [hW]
  simp only [signedKernelSum, Finset.sum_product, hκ, hμ, hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [J, seamFormFactors, List.map_nil, List.nil_append, hconst _ (t, s)]
  rw [← Finset.mul_sum, ← wedgeValue_pair_blockPart, Complex.ofReal_sum]

variable {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁}
  {c₂ : ResidualBases gf₂} {ι : Type} {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
  {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}

/-- **The signed sum of products of any kernels is integrable**, if both dependences have
expansions. -/
theorem isConfigurationIntegrable_signedKernelSum (d : ℤ)
    {a : List (c₁.gaugeData.variables ι).Point} {b : List (c₂.gaugeData.variables ι).Point}
    {i : Fin k → ι} {K₁ K₂ : ℕ} {e₁ e₂ : ℤ}
    (h₁ : HasSeamExpansion P₁ c₁.gaugeData false (range G.seam₁) K₁ fun _ β e =>
      (PowerSeries.coeff K₁
        (f₁ (List.ofFn (fun r : Fin k => seamVariableB G (i r) (β r)) ++ a))).coeff e)
    (h₂ : HasSeamExpansion P₂ c₂.gaugeData true (range G.seam₂) K₂ fun _ β e =>
      (PowerSeries.coeff K₂
        (f₂ (List.ofFn (fun r : Fin k => seamVariableA G (i r) (β r)) ++ b))).coeff e)
    {κ μ : (Fin k → Fin (n + 1)) → SeamKernel G k}
    (hκ : ∀ q, IsSeamKernelB G f₁ a i q K₁ e₁ (κ q))
    (hμ : ∀ q, IsSeamKernelA G f₂ b i q K₂ e₂ (μ q)) :
    IsConfigurationIntegrable P.orientation G.seamOrientation (signedKernelSum G d κ μ) := by
  have hle : ∀ (q : Fin k → Fin (n + 1)) r, (q r : ℕ) ≤ n := fun q r => Nat.le_of_lt_succ (q r).2
  obtain ⟨m₁, T₁, ex₁, D₁, L₁, z₁, κs, hL₁, hκs, -, hp₁⟩ := exists_expansionKernels
    (isSeamMap_seam₁ G) (gd := c₁.gaugeData) rfl gf₁.isPropagator.1 h₁
    (fun q r => (q r : ℕ)) (fun q r => n - (q r : ℕ)) fun q r => by have := hle q r; omega
  obtain ⟨m₂, T₂, ex₂, D₂, L₂, z₂, μs, hL₂, hμs, -, hp₂⟩ := exists_expansionKernels
    (isSeamMap_seam₂ G) (gd := c₂.gaugeData) rfl gf₂.isPropagator.1 h₂
    (fun q r => n - (q r : ℕ)) (fun q r => (q r : ℕ)) fun q r => by have := hle q r; omega
  refine ⟨(isTopForm_signedKernelSum d κ μ).isConfigurationForm, fun c' e' => ?_⟩
  refine ((isConfigurationIntegrable_expansionKernels d (gd₁ := c₁.gaugeData)
    (gd₂ := c₂.gaugeData) rfl gf₁.isPropagator.1 rfl gf₂.isPropagator.1 hL₁ hL₂
    (fun q μ x y w => (hp₁ q e₁ μ x y w).1) fun q κ x y w =>
      (hp₂ q e₂ κ x y w).2).2 c' e').congr ?_
  filter_upwards [eventually_all.2 fun q => (hκ q).ae_kernelProduct_eq
      (⟨(hκs q e₁).1, (hκs q e₁).2⟩) (μ q) c' e',
    eventually_all.2 fun q => (hμ q).ae_kernelProduct_eq
      (⟨(hμs q e₂).1, (hμs q e₂).2⟩) (κs q e₁) c' e'] with v hv hv'
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun q _ =>
    congrArg (_ * ·) ((hv q _).trans (hv' q _)).symm)

/-- **Functionals with expansions can be contracted**, the first vanishing on many seam fields. -/
theorem seamContractible_of_expansions
    (hvanish : ∀ a (K : ℕ), ∃ m, ∀ k, m < k → ∀ K' ≤ K, ∀ (i : Fin k → ι)
      (q : Fin k → Fin (n + 1)) (β : ∀ r, formsOn P₁ (range G.seam₁) (q r : ℕ)),
      PowerSeries.coeff K' (f₁ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a)) = 0)
    (h₁ : ∀ a {k : ℕ} (i : Fin k → ι) (K : ℕ),
      HasSeamExpansion P₁ c₁.gaugeData false (range G.seam₁) K fun _ β e =>
        (PowerSeries.coeff K (f₁ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a))).coeff e)
    (h₂ : ∀ b {k : ℕ} (i : Fin k → ι) (K : ℕ),
      HasSeamExpansion P₂ c₂.gaugeData true (range G.seam₂) K fun _ β e =>
        (PowerSeries.coeff K
          (f₂ (List.ofFn (fun r => seamVariableA G (i r) (β r)) ++ b))).coeff e) :
    SeamContractible G f₁ f₂ where
  vanish := hvanish
  kernelB a k i q K e := by
    obtain ⟨-, -, -, -, -, -, κ, -, hκ, -⟩ := exists_expansionKernels (isSeamMap_seam₁ G)
      (gd := c₁.gaugeData) rfl gf₁.isPropagator.1 (h₁ a i K) (fun q r => (q r : ℕ))
      (fun q r => n - (q r : ℕ)) fun q r => Nat.add_sub_cancel' (Nat.le_of_lt_succ (q r).2)
    exact ⟨κ q e, hκ q e⟩
  kernelA b k i q K e := by
    obtain ⟨-, -, -, -, -, -, κ, -, hκ, -⟩ := exists_expansionKernels (isSeamMap_seam₂ G)
      (gd := c₂.gaugeData) rfl gf₂.isPropagator.1 (h₂ b i K) (fun q r => n - (q r : ℕ))
      (fun q r => (q r : ℕ)) fun q r => Nat.sub_add_cancel (Nat.le_of_lt_succ (q r).2)
    exact ⟨κ q e, hκ q e⟩
  finiteB a k i K := by
    obtain ⟨-, T, ex, -, -, -, -, -, -, hz, -⟩ := exists_expansionKernels (isSeamMap_seam₁ G)
      (gd := c₁.gaugeData) rfl gf₁.isPropagator.1 (h₁ a i K) (fun q r => (q r : ℕ))
      (fun q r => n - (q r : ℕ)) fun q r => Nat.add_sub_cancel' (Nat.le_of_lt_succ (q r).2)
    exact ⟨Finset.univ.image ex, fun e he q β => hz q e he β⟩
  finiteA b k i K := by
    obtain ⟨-, T, ex, -, -, -, -, -, -, hz, -⟩ := exists_expansionKernels (isSeamMap_seam₂ G)
      (gd := c₂.gaugeData) rfl gf₂.isPropagator.1 (h₂ b i K) (fun q r => n - (q r : ℕ))
      (fun q r => (q r : ℕ)) fun q r => Nat.sub_add_cancel (Nat.le_of_lt_succ (q r).2)
    exact ⟨Finset.univ.image ex, fun e he q β => hz q e he β⟩
  integrable a b k i K₁ K₂ _ _ _ _ hκ hμ :=
    isConfigurationIntegrable_signedKernelSum _ (h₁ a i K₁) (h₂ b i K₂) hκ hμ

end QuantisationTheory.BVBFV
