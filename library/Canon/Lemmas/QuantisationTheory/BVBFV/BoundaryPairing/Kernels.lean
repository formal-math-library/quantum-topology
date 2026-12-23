/-
Principal kernels of regular functionals of boundary fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Terms
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.BlockParts
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionRegular
import Canon.Lemmas.QuantisationTheory.BVBFV.PrincipalKernelUnique

/-!
# Principal kernels

The parts of complementary degrees of forms with logarithmic corners, restricted to the parts of
the manifold of the fields and combined with complex coefficients, form a principal kernel: with
fields of the given degrees they have the same products as the forms themselves.

## Main definitions

* `QuantisationTheory.BVBFV.partsIndicator`: the configurations in the parts of the fields.
* `QuantisationTheory.BVBFV.combinedPart`: a combination of parts of forms of several degrees.
* `QuantisationTheory.BVBFV.combinedKernel`: the complex kernel.

## Main results

* `QuantisationTheory.BVBFV.wedgeValue_combinedPart`
* `QuantisationTheory.BVBFV.isPrincipalKernel_combinedKernel`
* `QuantisationTheory.BVBFV.kernelsProduct_combinedKernel`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Function
open scoped Manifold ContDiff
open _root_.BVBFV _root_.FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k D J : ℕ} {N : Type}

/-- The indicator of the configurations with every point in the part of its field. -/
def partsIndicator (aPart : Set N) (b : Fin k → Bool) (y : Fin k → N) : ℝ :=
  ∏ a, (bif b a then aPart else aPartᶜ).indicator 1 (y a)

/-- Inside the parts the indicator is one. -/
theorem partsIndicator_of_mem {aPart : Set N} {b : Fin k → Bool} {y : Fin k → N}
    (h : ∀ a, y a ∈ bif b a then aPart else aPartᶜ) : partsIndicator aPart b y = 1 :=
  Finset.prod_eq_one fun a _ => Set.indicator_of_mem (h a) _

/-- Outside the parts the indicator is zero. -/
theorem partsIndicator_of_notMem {aPart : Set N} {b : Fin k → Bool} {y : Fin k → N}
    (h : ¬ ∀ a, y a ∈ bif b a then aPart else aPartᶜ) : partsIndicator aPart b y = 0 := by
  obtain ⟨a, ha⟩ := not_forall.1 h
  exact Finset.prod_eq_zero (Finset.mem_univ a) (Set.indicator_of_notMem ha _)

/-- The indicator is idempotent. -/
theorem partsIndicator_mul_self (aPart : Set N) (b : Fin k → Bool) (y : Fin k → N) :
    partsIndicator aPart b y * partsIndicator aPart b y = partsIndicator aPart b y := by
  by_cases h : ∀ a, y a ∈ bif b a then aPart else aPartᶜ
  · rw [partsIndicator_of_mem h, one_mul]
  · rw [partsIndicator_of_notMem h, zero_mul]

/-- Exchanging the parts and the representations. -/
theorem partsIndicator_compl (aPart : Set N) (b : Fin k → Bool) (y : Fin k → N) :
    partsIndicator aPartᶜ (fun a => !b a) y = partsIndicator aPart b y :=
  Finset.prod_congr rfl fun a _ => by cases h : b a <;> simp [h]

/-- Taking a part and renaming the degree, as a continuous linear map. -/
def partMap (deg : Fin k → ℕ) (h : D = ∑ r, deg r) :
    (PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) →L[ℝ] PowerVector n k [⋀^Fin (∑ r, deg r)]→L[ℝ] ℝ :=
  haveI := finiteDimensional_blockForms (n := n) (k := k) (D := D)
  LinearMap.toContinuousLinearMap
    { toFun := fun a => castDegree h (blockPart deg a)
      map_add' := fun a a' => ContinuousAlternatingMap.ext fun v => by
        simp [blockPart_apply, Finset.sum_add_distrib]
      map_smul' := fun c a => ContinuousAlternatingMap.ext fun v => by
        simp [blockPart_apply, Finset.mul_sum] }

/-- The values of the map taking a part. -/
theorem partMap_apply (deg : Fin k → ℕ) (h : D = ∑ r, deg r)
    (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) : partMap deg h a = castDegree h (blockPart deg a) :=
  rfl

/-- Parts commute with maps in each block. -/
theorem blockPart_compBlocks (deg : Fin k → ℕ) (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (A : Fin k → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    blockPart deg (a.compContinuousLinearMap
        (ContinuousLinearMap.pi fun v => (A v).comp (ContinuousLinearMap.proj v))) =
      (blockPart deg a).compContinuousLinearMap
        (ContinuousLinearMap.pi fun v => (A v).comp (ContinuousLinearMap.proj v)) := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, blockPart_apply]
  refine Finset.sum_congr rfl fun g _ => congrArg a (funext fun i => funext fun v => ?_)
  show A v ((Pi.single (g i) (w i (g i)) : PowerVector n k) v) =
    (Pi.single (g i) (A (g i) (w i (g i))) : PowerVector n k) v
  rcases eq_or_ne v (g i) with rfl | hv
  · simp
  · simp [Pi.single_eq_of_ne hv]

variable (D' : Fin J → ℕ) (γ : ∀ j, (Fin k → N) → PowerVector n k [⋀^Fin (D' j)]→L[ℝ] ℝ)

/-- A combination of the parts of given degrees of forms of several degrees, restricted to the
parts of the manifold of the fields. -/
def combinedPart (aPart : Set N) (b : Fin k → Bool) (deg : Fin k → ℕ) (s : Fin J → ℝ)
    (y : Fin k → N) : PowerVector n k [⋀^Fin (∑ r, deg r)]→L[ℝ] ℝ :=
  partsIndicator aPart b y •
    ∑ j, if h : D' j = ∑ r, deg r then s j • partMap deg h (γ j y) else 0

/-- The sign of moving a form of the multidegree `deg` past fields of the complementary degrees. -/
def leftSign (n : ℕ) (deg : Fin k → ℕ) : ℝ :=
  (-1) ^ ((∑ r, deg r) * ∑ r, (n - deg r))

/-- The sign is its own inverse. -/
theorem leftSign_mul_self (n : ℕ) (deg : Fin k → ℕ) : leftSign n deg * leftSign n deg = 1 := by
  rw [leftSign, ← mul_pow]; norm_num

/-- The signs of complementary multidegrees agree. -/
theorem leftSign_mul_complement {n : ℕ} {deg deg' : Fin k → ℕ} (h : ∀ r, deg r + deg' r = n) :
    leftSign n deg * leftSign n deg' = 1 := by
  have h1 : ∀ r, n - deg r = deg' r := fun r => by have := h r; omega
  have h2 : ∀ r, n - deg' r = deg r := fun r => by have := h r; omega
  simp only [leftSign, h1, h2, mul_comm (∑ r, deg' r)]
  rw [← mul_pow]; norm_num

/-- The complex kernel which, standing to the left of fields, has the products that the forms with
coefficients `C` have standing to their right. -/
def combinedKernel (aPart : Set N) (b : Fin k → Bool) (deg : Fin k → ℕ) (C : Fin J → ℂ) :
    ComplexKernel n N k :=
  ⟨∑ r, deg r, combinedPart D' γ aPart b deg (fun j => leftSign n deg * (C j).re),
    combinedPart D' γ aPart b deg fun j => leftSign n deg * (C j).im⟩

/-- **A product with a combination of parts.** -/
theorem wedgeValue_combinedPart (aPart : Set N) (b : Fin k → Bool) (deg : Fin k → ℕ)
    (s : Fin J → ℝ) (y : Fin k → N) (pre post : List (HomForm (PowerVector n k))) {m : ℕ}
    (w : Fin m → PowerVector n k) :
    wedgeValue (pre ++ ⟨∑ r, deg r, combinedPart D' γ aPart b deg s y⟩ :: post) w =
      partsIndicator aPart b y *
        ∑ j, s j * wedgeValue (pre ++ ⟨D' j, blockPart deg (γ j y)⟩ :: post) w := by
  rw [combinedPart, _root_.BVBFV.wedgeValue_smul, QuantisationTheory.BVBFV.wedgeValue_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : D' j = ∑ r, deg r
  · rw [dif_pos h, _root_.BVBFV.wedgeValue_smul, partMap_apply]
    congr 1
    generalize ∑ r, deg r = e at h ⊢
    subst h
    rfl
  · rw [dif_neg h, wedgeValue_eq_zero_of_mem (q := ∑ r, deg r) (by simp),
      wedgeValue_eq_zero_of_mem (q := D' j) (by simp [blockPart_eq_zero_of_sum_ne h]), mul_zero]

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

variable {D' γ}

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] in
/-- The combination is homogeneous in every block. -/
theorem combinedPart_scale {aPart : Set N} (b : Fin k → Bool) (deg : Fin k → ℕ) (s : Fin J → ℝ)
    (y : Fin k → N) (c : Fin k → ℝ) (w : Fin (∑ r, deg r) → PowerVector n k) :
    combinedPart D' γ aPart b deg s y (fun a r => c r • w a r) =
      (∏ r, c r ^ deg r) * combinedPart D' γ aPart b deg s y w := by
  simp only [combinedPart, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply, smul_eq_mul]
  rw [mul_left_comm, Finset.mul_sum (a := ∏ r, c r ^ deg r)]
  refine congrArg (partsIndicator aPart b y * ·) (Finset.sum_congr rfl fun j _ => ?_)
  by_cases hj : D' j = ∑ r, deg r
  · simp only [dif_pos hj, ContinuousAlternatingMap.smul_apply, smul_eq_mul, partMap_apply,
      castDegree_apply]
    rw [mul_left_comm]
    exact congrArg (s j * ·) (blockPart_scale _ (γ j y) c fun a => w (Fin.cast hj a))
  · simp [dif_neg hj]


/-- The combination is smooth at distinct points. -/
theorem isSmooth_combinedPart {aPart : Set N} (hA : IsClopen aPart) (b : Fin k → Bool)
    (deg : Fin k → ℕ) (s : Fin J → ℝ) (hγ : ∀ j, (formTerm (γ j)).IsSmooth) :
    (formTerm (combinedPart D' γ aPart b deg s)).IsSmooth := by
  classical
  intro c
  have hind : ContDiffOn ℝ ∞ (fun u : PowerVector n k =>
      partsIndicator aPart b fun v => (extChartAt (𝓡 n) (c v)).symm (u v))
      {u | (∀ v, u v ∈ (extChartAt (𝓡 n) (c v)).target) ∧
        Injective fun v => (extChartAt (𝓡 n) (c v)).symm (u v)} := by
    refine contDiffOn_prod (t := Finset.univ) fun a _ => ?_
    exact (Union.contDiffOn_indicator_chart
      (⟨bif b a then aPart else aPartᶜ, by cases b a; exacts [hA.compl, hA]⟩ :
        TopologicalSpace.Clopens N) (c a)).comp
      (contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) a).contDiffOn fun u hu => hu.1 a
  refine (hind.smul (ContDiffOn.sum (s := Finset.univ) fun j _ =>
    (show ContDiffOn ℝ ∞ (fun u : PowerVector n k =>
      if h : D' j = ∑ r, deg r then s j • partMap deg h
        ((γ j fun v => (extChartAt (𝓡 n) (c v)).symm (u v)).compContinuousLinearMap
          (ContinuousLinearMap.pi fun v =>
            (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
              tangentCoordChange (𝓡 n) (c v) ((extChartAt (𝓡 n) (c v)).symm (u v))
                ((extChartAt (𝓡 n) (c v)).symm (u v))).comp (ContinuousLinearMap.proj v)))
      else 0) {u | (∀ v, u v ∈ (extChartAt (𝓡 n) (c v)).target) ∧
        Injective fun v => (extChartAt (𝓡 n) (c v)).symm (u v)} from ?_))).congr fun u _ => ?_
  · by_cases h : D' j = ∑ r, deg r
    · simp only [dif_pos h]
      exact ((partMap deg h).contDiff.comp_contDiffOn (hγ j c)).const_smul (s j)
    · simp only [dif_neg h]
      exact contDiffOn_const
  · refine ContinuousAlternatingMap.ext fun w => ?_
    dsimp only
    simp only [combinedPart, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply]
    refine congrArg (_ • ·) ?_
    refine (ContinuousAlternatingMap.sum_apply ..).trans
      (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (ContinuousAlternatingMap.sum_apply ..).symm)
    by_cases h : D' j = ∑ r, deg r
    · simp only [dif_pos h, partMap_apply, ContinuousAlternatingMap.smul_apply]
      rw [blockPart_compBlocks]
      simp only [castDegree_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      rfl
    · simp only [dif_neg h]
      rfl

omit [IsManifold (𝓡 n) ∞ N] in
/-- A product of forms with one factor from fields supported in the parts ignores the indicator. -/
theorem partsIndicator_mul_wedgeValue {aPart : Set N} {b : Fin k → Bool} {q : Fin k → ℕ}
    {β : ∀ a, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (q a)]→L[ℝ] ℝ}
    (hβ : ∀ a, ∀ y ∉ (bif b a then aPart else aPartᶜ), β a y = 0) (y : Fin k → N)
    (post : List (HomForm (PowerVector n k))) {m : ℕ} (w : Fin m → PowerVector n k) :
    partsIndicator aPart b y * wedgeValue (fieldFactors β y ++ post) w =
      wedgeValue (fieldFactors β y ++ post) w := by
  by_cases h : ∀ a, y a ∈ bif b a then aPart else aPartᶜ
  · rw [partsIndicator_of_mem h, one_mul]
  · obtain ⟨a, ha⟩ := not_forall.1 h
    have hmem : (⟨q a, 0⟩ : HomForm (PowerVector n k)) ∈ fieldFactors β y := by
      refine List.mem_ofFn.2 ⟨a, congrArg (Sigma.mk (q a)) ?_⟩
      exact ContinuousAlternatingMap.ext fun v => by
        show β a (y a) _ = 0
        rw [hβ a _ ha]; rfl
    rw [wedgeValue_eq_zero_of_mem (List.mem_append_left _ hmem), mul_zero]

omit [IsManifold (𝓡 n) ∞ N] in
/-- **The product of the kernel with fields** is that of the fields with the forms. -/
theorem kernelPairing_combinedKernel {aPart : Set N} {b : Fin k → Bool} {q : Fin k → ℕ}
    {deg : Fin k → ℕ} (hq : ∀ r, q r + deg r = n)
    {β : ∀ a, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (q a)]→L[ℝ] ℝ}
    (hβ : ∀ a, ∀ y ∉ (bif b a then aPart else aPartᶜ), β a y = 0) (C : Fin J → ℂ)
    (x : Fin 0 → Empty) (y : Fin k → N)
    (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) :
    kernelPairing (fieldFactors β) (combinedKernel D' γ aPart b deg C) x y v =
      ∑ j, C j * ((wedgeValue (fieldFactors β y ++ [⟨D' j, γ j y⟩]) fun r => (v r).2 : ℝ) : ℂ) := by
  have h : ∀ s : Fin J → ℝ, wedgeValue (fieldFactors β y ++
        [⟨∑ r, deg r, combinedPart D' γ aPart b deg s y⟩]) (fun r => (v r).2) =
      ∑ j, s j * wedgeValue (fieldFactors β y ++ [⟨D' j, γ j y⟩]) (fun r => (v r).2) := fun s => by
    rw [wedgeValue_combinedPart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, fieldFactors,
      wedgeValue_front_blockPart hq (fun r => β r (y r)) (γ j y) fun r => (v r).2]
    exact congrArg (s j * ·) (partsIndicator_mul_wedgeValue hβ y _ _)
  have hd : degreeSum (fieldFactors β y) = ∑ r, (n - deg r) := by
    rw [fieldFactors, degreeSum_fields]
    exact Finset.sum_congr rfl fun r _ => by have := hq r; simp only; omega
  rw [kernelPairing_eq_append]
  simp only [combinedKernel, h, hd]
  have hs : ((leftSign n deg : ℝ) : ℂ) = (-1) ^ ((∑ r, deg r) * ∑ r, (n - deg r)) := by
    simp [leftSign]
  have h1 : ((leftSign n deg : ℝ) : ℂ) * (leftSign n deg : ℝ) = 1 := by
    rw [← Complex.ofReal_mul, leftSign_mul_self, Complex.ofReal_one]
  rw [← hs]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← Complex.re_add_im (C j), ← one_mul ((_ : ℂ) + _), ← h1]
  ring

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] in
/-- **The product of two kernels** of complementary representations. -/
theorem kernelsProduct_combinedKernel {J' : ℕ} {E : Fin J' → ℕ}
    {δ : ∀ j, (Fin k → N) → PowerVector n k [⋀^Fin (E j)]→L[ℝ] ℝ} (aPart : Set N)
    (b : Fin k → Bool) (deg deg' : Fin k → ℕ) (hdd : ∀ r, deg r + deg' r = n) (C : Fin J → ℂ)
    (C' : Fin J' → ℂ)
    (x : Fin 0 → Empty) (y : Fin k → N)
    (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) :
    kernelsProduct (combinedKernel D' γ aPart b deg C)
        (combinedKernel E δ aPartᶜ (fun a => !b a) deg' C') x y v =
      (partsIndicator aPart b y : ℂ) * ∑ j, ∑ j', C j * C' j' *
        ((wedgeValue [(⟨D' j, blockPart deg (γ j y)⟩ : HomForm (PowerVector n k)),
          ⟨E j', blockPart deg' (δ j' y)⟩] fun r => (v r).2 : ℝ) : ℂ) := by
  have h : ∀ (s : Fin J → ℝ) (t : Fin J' → ℝ), wedgeValue
      [(⟨∑ r, deg r, combinedPart D' γ aPart b deg s y⟩ : HomForm (PowerVector n k)),
        ⟨∑ r, deg' r, combinedPart E δ aPartᶜ (fun a => !b a) deg' t y⟩] (fun r => (v r).2) =
      partsIndicator aPart b y * ∑ j, ∑ j', s j * t j' *
        wedgeValue [(⟨D' j, blockPart deg (γ j y)⟩ : HomForm (PowerVector n k)),
          ⟨E j', blockPart deg' (δ j' y)⟩] (fun r => (v r).2) := fun s t => by
    refine (wedgeValue_combinedPart D' γ aPart b deg s y [] _ fun r => (v r).2).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 := wedgeValue_combinedPart E δ aPartᶜ (fun a => !b a) deg' t y
      [(⟨D' j, blockPart deg (γ j y)⟩ : HomForm (PowerVector n k))] [] fun r => (v r).2
    simp only [List.cons_append, List.nil_append] at h2 ⊢
    rw [h2, partsIndicator_compl, ← mul_assoc, ← mul_assoc, mul_right_comm _ (s j),
      partsIndicator_mul_self, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j' _ => by ring
  have h1 : ((leftSign n deg : ℝ) : ℂ) * (leftSign n deg' : ℝ) = 1 := by
    rw [← Complex.ofReal_mul, leftSign_mul_complement hdd, Complex.ofReal_one]
  simp only [kernelsProduct, kernelPairing, combinedKernel, h]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  conv_rhs => rw [← Complex.re_add_im (C j), ← Complex.re_add_im (C' j'),
    ← one_mul ((_ : ℂ) * _ * _), ← h1]
  ring_nf

variable [T2Space N] [CompactSpace N] {ι : Type}

/-- The product of fields with a form with logarithmic corners is absolutely integrable. -/
theorem isConfigurationIntegrable_fieldFactors_append (oN : Manifold.Orientation (𝓡 n) N)
    {q : Fin k → ℕ} {β : ∀ a, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (q a)]→L[ℝ] ℝ}
    (hβ : ∀ a, Manifold.IsSmoothForm (𝓡 n) (β a))
    {δ : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ} (hδ : IsLogForm δ) :
    IsConfigurationIntegrable (emptyOrientation n) oN
      (fun _ y (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
        ((wedgeValue (fieldFactors β y ++ [⟨D, δ y⟩]) fun r => (v r).2 : ℝ) : ℂ)) := by
  have h := isConfigurationIntegrable_wedgeValue oN
    (List.ofFn (fun a => (⟨q a, pointForm a (β a)⟩ :
      Σ d, (Fin k → N) → PowerVector n k [⋀^Fin d]→L[ℝ] ℝ)) ++ [⟨D, δ⟩]) (fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨r, rfl⟩ := List.mem_ofFn.1 ha
        exact isLogForm_pointForm r (hβ r)
      · obtain rfl := List.mem_singleton.1 ha
        exact hδ)
  simp only [List.map_append, List.map_ofFn, List.map_singleton] at h
  exact h

/-- A constant factor keeps integrability and comes out of the integral. -/
private theorem kernelIntegral_const_mul (oN : Manifold.Orientation (𝓡 n) N) (a : ℂ)
    {f : (Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ}
    (h : IsConfigurationIntegrable (emptyOrientation n) oN f) :
    IsConfigurationIntegrable (emptyOrientation n) oN (fun x z w => a * f x z w) ∧
      configurationIntegral (emptyOrientation n) oN (fun x z w => a * f x z w) =
        a * configurationIntegral (emptyOrientation n) oN f := by
  have key : ∀ c e u, configurationIntegrand (emptyOrientation n) oN
      (fun x z w => a * f x z w) c e u =
        a * configurationIntegrand (emptyOrientation n) oN f c e u := fun c e u => by
    simp only [configurationIntegrand]
    ring
  have hs : IsConfigurationIntegrable (emptyOrientation n) oN (fun x z w => a * f x z w) := by
    unfold IsConfigurationIntegrable at h ⊢
    refine ⟨fun c e => ?_, fun c e => ?_⟩
    · have h1 := h.1 c e
      intros
      repeat specialize h1 ‹_›
      obtain ⟨Ω, hΩ⟩ := h1
      exact ⟨a • Ω, fun w => by simp [hΩ w]⟩
    · exact IntegrableOn.congr_fun ((h.2 c e).const_mul a) (fun u _ => (key c e u).symm)
        measurableSet_target
  refine ⟨hs, ?_⟩
  simp only [configurationIntegral, if_pos hs, if_pos h, key, integral_const_mul, mul_finsum]

/-- **The integral of the kernel with fields.** -/
theorem configurationIntegral_combinedKernel {aPart : Set N}
    {oN : Manifold.Orientation (𝓡 n) N} {b : Fin k → Bool} {q : Fin k → ℕ} {deg : Fin k → ℕ}
    (hq : ∀ r, q r + deg r = n)
    {β : ∀ a, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (q a)]→L[ℝ] ℝ}
    (hβ : ∀ a, ∀ y ∉ (bif b a then aPart else aPartᶜ), β a y = 0) (C : Fin J → ℂ)
    (hint : ∀ j, IsConfigurationIntegrable (emptyOrientation n) oN
      (fun _ y (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
        ((wedgeValue (fieldFactors β y ++ [⟨D' j, γ j y⟩]) fun r => (v r).2 : ℝ) : ℂ))) :
    IsConfigurationIntegrable (emptyOrientation n) oN
        (kernelPairing (fieldFactors β) (combinedKernel D' γ aPart b deg C)) ∧
      configurationIntegral (emptyOrientation n) oN
          (kernelPairing (fieldFactors β) (combinedKernel D' γ aPart b deg C)) =
        ∑ j, C j * configurationIntegral (emptyOrientation n) oN
          (fun _ y (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
            ((wedgeValue (fieldFactors β y ++ [⟨D' j, γ j y⟩]) fun r => (v r).2 : ℝ) : ℂ)) := by
  let H : Fin J → (Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun j _ y v => C j *
    ((wedgeValue (fieldFactors β y ++ [⟨D' j, γ j y⟩]) fun r => (v r).2 : ℝ) : ℂ)
  rw [show kernelPairing (fieldFactors β) (combinedKernel D' γ aPart b deg C) =
      fun x y v => ∑ j, H j x y v from funext fun x => funext fun y => funext fun v =>
    kernelPairing_combinedKernel hq hβ C x y v]
  obtain ⟨h1, h2⟩ := configurationIntegral_finsetSum (oM := emptyOrientation n) (oN := oN)
    (Finset.univ : Finset (Fin J)) H fun j _ => (kernelIntegral_const_mul oN (C j) (hint j)).1
  exact ⟨h1, h2.trans (Finset.sum_congr rfl fun j _ =>
    (kernelIntegral_const_mul oN (C j) (hint j)).2)⟩

/-- **The kernel is a principal kernel** of a functional that is this combination on fields with
disjoint supports, for forms that are smooth at distinct points and integrable with fields. -/
theorem isPrincipalKernel_combinedKernel_of_isSmooth {aPart : Set N} (hA : IsClopen aPart)
    {oN : Manifold.Orientation (𝓡 n) N} (hγ : ∀ j, (formTerm (γ j)).IsSmooth)
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ} {b : Fin k → Bool}
    {i : Fin k → ι} {q : Fin k → Fin (n + 1)} {e : ℤ} {C : Fin J → ℂ}
    (hint : ∀ j (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))),
      IsConfigurationIntegrable (emptyOrientation n) oN
        (fun _ y (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
          ((wedgeValue (fieldFactors (fun a => (β a).1) y ++ [⟨D' j, γ j y⟩])
            fun r => (v r).2 : ℝ) : ℂ)))
    (hF : ∀ β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a)),
      (∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) →
      (F (List.ofFn fun a => ⟨Sum.inr (oneLetter (b a) (i a) (q a)), β a⟩)).coeff e =
        ∑ j, C j * configurationIntegral (emptyOrientation n) oN
          (fun _ y (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
            ((wedgeValue (fieldFactors (fun a => (β a).1) y ++ [⟨D' j, γ j y⟩])
              fun r => (v r).2 : ℝ) : ℂ))) :
    IsPrincipalKernel aPart oN F b i q e
      (combinedKernel D' γ aPart b (fun r => n - (q r : ℕ)) C) := by
  refine ⟨fun y hy => ⟨?_, ?_⟩,
    fun y c w => ⟨combinedPart_scale _ _ _ y c w, combinedPart_scale _ _ _ y c w⟩,
    ⟨isSmooth_combinedPart hA b _ _ hγ, isSmooth_combinedPart hA b _ _ hγ⟩, fun β => ?_⟩
  · exact (congrArg (· • _) (partsIndicator_of_notMem hy)).trans (zero_smul ℝ _)
  · exact (congrArg (· • _) (partsIndicator_of_notMem hy)).trans (zero_smul ℝ _)
  have h := configurationIntegral_combinedKernel (deg := fun r => n - (q r : ℕ))
    (fun r => Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (q r).isLt)) (fun a => (β a).2.2) C
    fun j => hint j β
  exact ⟨h.1, fun hβ => (hF β hβ).trans h.2.symm⟩

/-- **The kernel of forms with logarithmic corners is a principal kernel** of a functional that is
this combination on fields with disjoint supports. -/
theorem isPrincipalKernel_combinedKernel {aPart : Set N} (hA : IsClopen aPart)
    (oN : Manifold.Orientation (𝓡 n) N) (hγ : ∀ j, IsLogForm (γ j))
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ} {b : Fin k → Bool}
    {i : Fin k → ι} {q : Fin k → Fin (n + 1)} {e : ℤ} {C : Fin J → ℂ}
    (hF : ∀ β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a)),
      (∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) →
      (F (List.ofFn fun a => ⟨Sum.inr (oneLetter (b a) (i a) (q a)), β a⟩)).coeff e =
        ∑ j, C j * configurationIntegral (emptyOrientation n) oN
          (fun _ y (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
            ((wedgeValue (fieldFactors (fun a => (β a).1) y ++ [⟨D' j, γ j y⟩])
              fun r => (v r).2 : ℝ) : ℂ))) :
    IsPrincipalKernel aPart oN F b i q e
      (combinedKernel D' γ aPart b (fun r => n - (q r : ℕ)) C) :=
  isPrincipalKernel_combinedKernel_of_isSmooth hA (fun j => (hγ j).1) (fun j β =>
    isConfigurationIntegrable_fieldFactors_append oN (fun a => (β a).2.1) (hγ j)) hF

end QuantisationTheory.BVBFV

end
