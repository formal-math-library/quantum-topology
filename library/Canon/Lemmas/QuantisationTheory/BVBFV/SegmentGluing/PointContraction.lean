/-
Contractions of formal functionals along a seam of one point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.PointSeam
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Contraction
import Canon.Lemmas.FieldTheoryResults.BVBFV.FinitePoints

/-!
# The contraction along one point

The seam fields on one point form a line and have odd coordinates, so a formal functional vanishes
on two of them.  All formal functionals can thus be paired along one point, and the contraction is
the product of the values without seam fields plus `-iħ` times the sign of the point times that of
the coefficients of one seam field.

## Main results

* `QuantisationTheory.BVBFV.SegmentGluing.seamContractible_point`
* `QuantisationTheory.BVBFV.SegmentGluing.seamTerm_point_one`, `seamTerm_eq_zero_of_coeff`

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SegmentGluing

section Line

variable {W : GradedSpace.{0}} {f : List W.Point → StateRing}
  (hf : f ∈ formalFunctionals W StateRing)
include hf

/-- A zero vector gives zero. -/
theorem eq_zero_of_vector (pre post : List W.Point) (i : W.Index) :
    f (pre ++ ⟨i, 0⟩ :: post) = 0 := by
  simpa using hf.2.1 pre post i 0 0

/-- An odd vector twice gives zero. -/
theorem eq_zero_of_odd_twice (pre post : List W.Point) {x : W.Point} (hx : Odd (W.degree x.1)) :
    f (pre ++ x :: x :: post) = 0 := by
  have h := hf.2.2 pre post x x
  rw [koszulSign, Int.negOnePow_odd _ (hx.mul hx)] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h
  have h2 : (2 : ℝ) • f (pre ++ x :: x :: post) = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

variable {V : Type} [AddCommGroup V] [Module ℝ V] {j : W.Index} (L : V →ₗ[ℝ] W.space j)
  (val : V →ₗ[ℝ] ℝ) (hval : ∀ v, val v = 0 → v = 0)
include hval

/-- On a line one argument is the value times a coefficient. -/
theorem exists_coefficient_line (a : List W.Point) (K : ℕ) (e : ℤ) :
    ∃ c : ℂ, ∀ v, (PowerSeries.coeff K (f (⟨j, L v⟩ :: a))).coeff e = (val v : ℂ) * c := by
  by_cases h : ∃ v, val v ≠ 0
  · obtain ⟨u, hu⟩ := h
    refine ⟨(val u : ℂ)⁻¹ * (PowerSeries.coeff K (f (⟨j, L u⟩ :: a))).coeff e, fun v => ?_⟩
    have hv : v = (val v / val u) • u := sub_eq_zero.1 (hval _ (by simp [hu]))
    have hs := hf.2.1 [] a j (val v / val u) (L u)
    rw [List.nil_append, List.nil_append, ← map_smul, ← hv] at hs
    rw [hs, coeff_smul_stateRing]
    push_cast
    field_simp
  · refine ⟨0, fun v => ?_⟩
    rw [show v = 0 from hval v (not_not.1 fun hv => h ⟨v, hv⟩), map_zero,
      show f (⟨j, (0 : W.space j)⟩ :: a) = 0 from eq_zero_of_vector hf [] a j]
    simp

/-- Two arguments on an odd line give zero. -/
theorem eq_zero_of_line_twice (hj : Odd (W.degree j)) (v v' : V) (a : List W.Point) :
    f (⟨j, L v⟩ :: ⟨j, L v'⟩ :: a) = 0 := by
  by_cases h : val v = 0
  · rw [hval v h, map_zero]
    exact eq_zero_of_vector hf [] _ j
  · have hv : v' = (val v' / val v) • v := sub_eq_zero.1 (hval _ (by simp [h]))
    rw [hv, map_smul]
    have hs := hf.2.1 [⟨j, L v⟩] a j (val v' / val v) (L v)
    simp only [List.cons_append, List.nil_append] at hs
    rw [hs, show f (⟨j, L v⟩ :: ⟨j, L v⟩ :: a) = 0 from
      eq_zero_of_odd_twice hf [] a (x := ⟨j, L v⟩) hj, smul_zero]

end Line

/-- The value at a point of a form of degree zero supported on a set. -/
def valueAt {P : PolarisedManifold 0} {s : Set P.N} (z : P.N) : formsOn P s 0 →ₗ[ℝ] ℝ where
  toFun η := η.1 z ![]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A form supported on a point is zero if its value there is. -/
theorem eq_zero_of_valueAt {S : Type} [Subsingleton S] {P : PolarisedManifold 0} {g : S → P.N}
    (y : S) (η : formsOn P (range g) 0) (h : valueAt (g y) η = 0) : η = 0 := by
  refine Subtype.ext (funext fun z => ContinuousAlternatingMap.ext fun v => ?_)
  by_cases hz : z ∈ range g
  · obtain ⟨y', rfl⟩ := hz
    obtain rfl := Subsingleton.elim y' y
    rw [Subsingleton.elim v ![]]
    exact h
  · rw [η.2.2 z hz]; rfl

/-- The value of a pulled back form of degree zero. -/
theorem pullback_zero_form {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] (g : M → N)
    (η : (z : N) → TangentSpace (𝓡 0) z [⋀^Fin 0]→L[ℝ] ℝ) (y : M) :
    Manifold.pullback (𝓡 0) (𝓡 0) g η y ![] = η (g y) ![] :=
  (Manifold.pullback_apply ..).trans (congrArg _ (Subsingleton.elim _ _))

variable {P₁ P₂ P : PolarisedManifold 0} (G : BoundaryGluing P₁ P₂ P) [Subsingleton G.S] (y : G.S)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {f₁ : List (c₁.gaugeData.variables Unit).Point → StateRing}
  {f₂ : List (c₂.gaugeData.variables Unit).Point → StateRing}

include y in
/-- The integral without seam fields. -/
theorem integral_constantKernel_zero (c : ℂ)
    (fs : (Fin 0 → G.S) → List (HomForm (PowerVector 0 0))) (hfs : ∀ y, fs y = []) :
    configurationIntegral P.orientation G.seamOrientation
      (kernelIntegrand G fs (constantKernel G c)) = c := by
  rw [configurationIntegral_point_of_le_one _ _ (Nat.zero_le 1) y,
    kernelIntegrand_constantKernel_zero G c fs hfs, pow_zero, one_mul]

/-- The integral of one seam field. -/
theorem integral_constantKernel_one (η : (s : G.S) → TangentSpace (𝓡 0) s [⋀^Fin 0]→L[ℝ] ℝ)
    (c : ℂ) : configurationIntegral P.orientation G.seamOrientation
      (kernelIntegrand G (fun y => [seamFactor G η (0 : Fin 1) y]) (constantKernel G c)) =
        (pointSign G.seamOrientation y : ℂ) * ((η y ![] : ℂ) * c) := by
  rw [configurationIntegral_point_of_le_one _ _ le_rfl y,
    kernelIntegrand_constantKernel_one G η c, pow_one]

omit [Subsingleton G.S] in
/-- The sign of a seam field is odd. -/
theorem odd_degree_seamVariableB (β : formsOn P₁ (range G.seam₁) 0) :
    Odd ((c₁.gaugeData.variables Unit).degree
      (seamVariableB G (c₁ := c₁) (() : Unit) β).1) :=
  ⟨-1, rfl⟩

/-- The seam fields as a linear map. -/
def seamMapB : formsOn P₁ (range G.seam₁) 0 →ₗ[ℝ]
    (c₁.gaugeData.variables Unit).space (seamVariableB G (c₁ := c₁) (() : Unit)
      (0 : formsOn P₁ (range G.seam₁) 0)).1 where
  toFun β := (seamVariableB G (c₁ := c₁) (() : Unit) β).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The seam fields of the second piece as a linear map. -/
def seamMapA : formsOn P₂ (range G.seam₂) 0 →ₗ[ℝ]
    (c₂.gaugeData.variables Unit).space (seamVariableA G (c₂ := c₂) (() : Unit)
      (0 : formsOn P₂ (range G.seam₂) 0)).1 where
  toFun α := (seamVariableA G (c₂ := c₂) (() : Unit) α).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Subsingleton G.S] in
/-- The sign of the point is not zero. -/
theorem pointSign_ne_zero : pointSign G.seamOrientation y ≠ 0 := by
  unfold pointSign Manifold.frameSign
  split <;> norm_num

include y in
/-- **All dependences on the fields of one point have kernels.** -/
theorem exists_isSeamKernelB (hf : f₁ ∈ formalFunctionals _ StateRing)
    (a : List (c₁.gaugeData.variables Unit).Point) {k : ℕ} (i : Fin k → Unit)
    (q : Fin k → Fin (0 + 1)) (K : ℕ) (e : ℤ) :
    ∃ κ, IsSeamKernelB G f₁ a i q K e κ := by
  obtain rfl : q = fun _ => 0 := funext fun r => Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : i = fun _ => () := Subsingleton.elim _ _
  match k with
  | 0 =>
    refine ⟨constantKernel G ((PowerSeries.coeff K (f₁ a)).coeff e),
      isBlockHomogeneous_constantKernel G _ fun r => r.elim0,
      fun β => ⟨FieldTheoryResults.BVBFV.isConfigurationIntegrable_of_dim_zero _ _ _, ?_⟩⟩
    rw [integral_constantKernel_zero G y _ _ fun _ => List.ofFn_zero]
    simp
  | 1 =>
    obtain ⟨c, hc⟩ := exists_coefficient_line hf (seamMapB G (c₁ := c₁))
      (valueAt (G.seam₁ y)) (eq_zero_of_valueAt y) a K e
    refine ⟨constantKernel G ((pointSign G.seamOrientation y : ℂ)⁻¹ * c),
      isBlockHomogeneous_constantKernel G _ fun r => rfl,
      fun β => ⟨FieldTheoryResults.BVBFV.isConfigurationIntegrable_of_dim_zero _ _ _, ?_⟩⟩
    simp only [List.ofFn_succ, List.ofFn_zero]
    refine ((hc (β 0)).trans ?_).trans (integral_constantKernel_one G y _ _).symm
    erw [pullback_zero_form]
    have hs := Complex.ofReal_ne_zero.2 (pointSign_ne_zero G y)
    show _ = (pointSign G.seamOrientation y : ℂ) * ((valueAt (G.seam₁ y) (β 0) : ℂ) * _)
    field_simp
  | k + 2 =>
    refine ⟨constantKernel G 0, isBlockHomogeneous_constantKernel G _ fun r => rfl,
      fun β => ⟨FieldTheoryResults.BVBFV.isConfigurationIntegrable_of_dim_zero _ _ _, ?_⟩⟩
    rw [configurationIntegral_point_eq_zero _ _ (Nat.le_add_left 2 k), List.ofFn_succ,
      List.ofFn_succ]
    have h0 := eq_zero_of_line_twice hf (seamMapB G (c₁ := c₁)) (valueAt (G.seam₁ y))
      (eq_zero_of_valueAt y) (odd_degree_seamVariableB G 0) (β 0) (β 1)
      (List.ofFn (fun j : Fin k => seamVariableB G (() : Unit) (β j.succ.succ)) ++ a)
    refine Eq.trans (congrArg (fun z : StateRing => (PowerSeries.coeff K z).coeff e) h0) ?_
    simp

omit [Subsingleton G.S] in
/-- The sign of the point squares to one. -/
theorem pointSign_mul_self :
    (pointSign G.seamOrientation y : ℂ) * (pointSign G.seamOrientation y : ℂ) = 1 := by
  unfold pointSign Manifold.frameSign
  split <;> simp

omit [Subsingleton G.S] in
/-- The sign of a seam field of the second piece is odd. -/
theorem odd_degree_seamVariableA (α : formsOn P₂ (range G.seam₂) 0) :
    Odd ((c₂.gaugeData.variables Unit).degree
      (seamVariableA G (c₂ := c₂) (() : Unit) α).1) :=
  ⟨0, rfl⟩

include y in
/-- All dependences of the second piece on the fields of one point have kernels. -/
theorem exists_isSeamKernelA (hf : f₂ ∈ formalFunctionals _ StateRing)
    (a : List (c₂.gaugeData.variables Unit).Point) {k : ℕ} (i : Fin k → Unit)
    (q : Fin k → Fin (0 + 1)) (K : ℕ) (e : ℤ) :
    ∃ κ, IsSeamKernelA G f₂ a i q K e κ := by
  obtain rfl : q = fun _ => 0 := funext fun r => Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : i = fun _ => () := Subsingleton.elim _ _
  match k with
  | 0 =>
    refine ⟨constantKernel G ((PowerSeries.coeff K (f₂ a)).coeff e),
      isBlockHomogeneous_constantKernel G _ fun r => r.elim0,
      fun α => ⟨FieldTheoryResults.BVBFV.isConfigurationIntegrable_of_dim_zero _ _ _, ?_⟩⟩
    rw [integral_constantKernel_zero G y _ _ fun _ => List.ofFn_zero]
    simp
  | 1 =>
    obtain ⟨c, hc⟩ := exists_coefficient_line hf (seamMapA G (c₂ := c₂))
      (valueAt (G.seam₂ y)) (eq_zero_of_valueAt y) a K e
    refine ⟨constantKernel G ((pointSign G.seamOrientation y : ℂ)⁻¹ * c),
      isBlockHomogeneous_constantKernel G _ fun r => rfl,
      fun α => ⟨FieldTheoryResults.BVBFV.isConfigurationIntegrable_of_dim_zero _ _ _, ?_⟩⟩
    simp only [List.ofFn_succ, List.ofFn_zero]
    refine ((hc (α 0)).trans ?_).trans (integral_constantKernel_one G y _ _).symm
    erw [pullback_zero_form]
    have hs := Complex.ofReal_ne_zero.2 (pointSign_ne_zero G y)
    show _ = (pointSign G.seamOrientation y : ℂ) * ((valueAt (G.seam₂ y) (α 0) : ℂ) * _)
    field_simp
  | k + 2 =>
    refine ⟨constantKernel G 0, isBlockHomogeneous_constantKernel G _ fun r => rfl,
      fun α => ⟨FieldTheoryResults.BVBFV.isConfigurationIntegrable_of_dim_zero _ _ _, ?_⟩⟩
    rw [configurationIntegral_point_eq_zero _ _ (Nat.le_add_left 2 k), List.ofFn_succ,
      List.ofFn_succ]
    have h0 := eq_zero_of_line_twice hf (seamMapA G (c₂ := c₂)) (valueAt (G.seam₂ y))
      (eq_zero_of_valueAt y) (odd_degree_seamVariableA G 0) (α 0) (α 1)
      (List.ofFn (fun j : Fin k => seamVariableA G (() : Unit) (α j.succ.succ)) ++ a)
    refine Eq.trans (congrArg (fun z : StateRing => (PowerSeries.coeff K z).coeff e) h0) ?_
    simp

include y in
/-- **Formal functionals can be contracted along one point.** -/
theorem seamContractible_point (hf₁ : f₁ ∈ formalFunctionals _ StateRing)
    (hf₂ : f₂ ∈ formalFunctionals _ StateRing) : SeamContractible G f₁ f₂ where
  vanish a _ := by
    refine ⟨1, fun k hk K _ i q β => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k from hk)
    obtain rfl : q = fun _ => 0 := funext fun r => Subsingleton.elim (α := Fin 1) _ _
    rw [List.ofFn_succ, List.ofFn_succ]
    have h0 := eq_zero_of_line_twice hf₁ (seamMapB G (c₁ := c₁)) (valueAt (G.seam₁ y))
      (eq_zero_of_valueAt y) (odd_degree_seamVariableB G 0) (β 0) (β 1)
      (List.ofFn (fun j : Fin k => seamVariableB G (i j.succ.succ) (β j.succ.succ)) ++ a)
    exact (congrArg (PowerSeries.coeff K) h0).trans (map_zero _)
  kernelB a _ i q K e := exists_isSeamKernelB G y hf₁ a i q K e
  kernelA c _ i q K e := exists_isSeamKernelA G y hf₂ c i q K e
  finiteB a k i K := by
    match k with
    | 0 =>
      exact ⟨(PowerSeries.coeff K (f₁ a)).coeff.support, fun e he _ β => by
        simpa [List.ofFn_zero] using Finsupp.notMem_support_iff.1 he⟩
    | 1 =>
      obtain rfl : i = fun _ => () := Subsingleton.elim _ _
      by_cases h : ∃ u : formsOn P₁ (range G.seam₁) 0, valueAt (G.seam₁ y) u ≠ 0
      · obtain ⟨u, hu⟩ := h
        refine ⟨(PowerSeries.coeff K (f₁ (seamVariableB G (() : Unit) u :: a))).coeff.support,
          fun e he q β => ?_⟩
        obtain rfl : q = fun _ => 0 := funext fun r => Subsingleton.elim (α := Fin 1) _ _
        obtain ⟨c, hc⟩ := exists_coefficient_line hf₁ (seamMapB G (c₁ := c₁))
          (valueAt (G.seam₁ y)) (eq_zero_of_valueAt y) a K e
        have h0 : (valueAt (G.seam₁ y) u : ℂ) * c = 0 :=
          (hc u).symm.trans (Finsupp.notMem_support_iff.1 he)
        simp only [List.ofFn_succ, List.ofFn_zero]
        refine (hc (β 0)).trans ?_
        rw [(mul_eq_zero.1 h0).resolve_left (Complex.ofReal_ne_zero.2 hu), mul_zero]
      · refine ⟨∅, fun e _ q β => ?_⟩
        obtain rfl : q = fun _ => 0 := funext fun r => Subsingleton.elim (α := Fin 1) _ _
        obtain ⟨c, hc⟩ := exists_coefficient_line hf₁ (seamMapB G (c₁ := c₁))
          (valueAt (G.seam₁ y)) (eq_zero_of_valueAt y) a K e
        simp only [List.ofFn_succ, List.ofFn_zero]
        refine (hc (β 0)).trans ?_
        rw [not_not.1 fun hv => h ⟨β 0, hv⟩, Complex.ofReal_zero, zero_mul]
    | k + 2 =>
      refine ⟨∅, fun e _ q β => ?_⟩
      obtain rfl : q = fun _ => 0 := funext fun r => Subsingleton.elim (α := Fin 1) _ _
      rw [List.ofFn_succ, List.ofFn_succ]
      have h0 := eq_zero_of_line_twice hf₁ (seamMapB G (c₁ := c₁)) (valueAt (G.seam₁ y))
        (eq_zero_of_valueAt y) (odd_degree_seamVariableB G 0) (β 0) (β 1)
        (List.ofFn (fun j : Fin k => seamVariableB G (i j.succ.succ) (β j.succ.succ)) ++ a)
      refine Eq.trans (congrArg (fun z : StateRing => (PowerSeries.coeff K z).coeff e) h0) ?_
      simp
  finiteA a k i K := by
    match k with
    | 0 =>
      exact ⟨(PowerSeries.coeff K (f₂ a)).coeff.support, fun e he _ α => by
        simpa [List.ofFn_zero] using Finsupp.notMem_support_iff.1 he⟩
    | 1 =>
      obtain rfl : i = fun _ => () := Subsingleton.elim _ _
      by_cases h : ∃ u : formsOn P₂ (range G.seam₂) 0, valueAt (G.seam₂ y) u ≠ 0
      · obtain ⟨u, hu⟩ := h
        refine ⟨(PowerSeries.coeff K (f₂ (seamVariableA G (() : Unit) u :: a))).coeff.support,
          fun e he q α => ?_⟩
        obtain rfl : q = fun _ => 0 := funext fun r => Subsingleton.elim (α := Fin 1) _ _
        obtain ⟨c, hc⟩ := exists_coefficient_line hf₂ (seamMapA G (c₂ := c₂))
          (valueAt (G.seam₂ y)) (eq_zero_of_valueAt y) a K e
        have h0 : (valueAt (G.seam₂ y) u : ℂ) * c = 0 :=
          (hc u).symm.trans (Finsupp.notMem_support_iff.1 he)
        simp only [List.ofFn_succ, List.ofFn_zero]
        refine (hc (α 0)).trans ?_
        rw [(mul_eq_zero.1 h0).resolve_left (Complex.ofReal_ne_zero.2 hu), mul_zero]
      · refine ⟨∅, fun e _ q α => ?_⟩
        obtain rfl : q = fun _ => 0 := funext fun r => Subsingleton.elim (α := Fin 1) _ _
        obtain ⟨c, hc⟩ := exists_coefficient_line hf₂ (seamMapA G (c₂ := c₂))
          (valueAt (G.seam₂ y)) (eq_zero_of_valueAt y) a K e
        simp only [List.ofFn_succ, List.ofFn_zero]
        refine (hc (α 0)).trans ?_
        rw [not_not.1 fun hv => h ⟨α 0, hv⟩, Complex.ofReal_zero, zero_mul]
    | k + 2 =>
      refine ⟨∅, fun e _ q α => ?_⟩
      obtain rfl : q = fun _ => 0 := funext fun r => Subsingleton.elim (α := Fin 1) _ _
      rw [List.ofFn_succ, List.ofFn_succ]
      have h0 := eq_zero_of_line_twice hf₂ (seamMapA G (c₂ := c₂)) (valueAt (G.seam₂ y))
        (eq_zero_of_valueAt y) (odd_degree_seamVariableA G 0) (α 0) (α 1)
        (List.ofFn (fun j : Fin k => seamVariableA G (i j.succ.succ) (α j.succ.succ)) ++ a)
      refine Eq.trans (congrArg (fun z : StateRing => (PowerSeries.coeff K z).coeff e) h0) ?_
      simp
  integrable _ _ _ _ _ _ _ _ _ _ _ _ := FieldTheoryResults.BVBFV.isConfigurationIntegrable_of_dim_zero _ _ _

variable {a : List (c₁.gaugeData.variables Unit).Point}
  {c : List (c₂.gaugeData.variables Unit).Point} {K₁ K₂ : ℕ} {e₁ e₂ : ℤ}

include y in
/-- The term without seam fields is the product of the values. -/
theorem seamTerm_point_zero (i : Fin 0 → Unit) :
    seamTerm G f₁ f₂ a c i K₁ K₂ e₁ e₂ =
      (PowerSeries.coeff K₁ (f₁ a)).coeff e₁ * (PowerSeries.coeff K₂ (f₂ c)).coeff e₂ := by
  rw [seamTerm_eq (κ := fun _ => constantKernel G ((PowerSeries.coeff K₁ (f₁ a)).coeff e₁))
    (μ := fun _ => constantKernel G ((PowerSeries.coeff K₂ (f₂ c)).coeff e₂))
    (fun q => ⟨isBlockHomogeneous_constantKernel G _ fun r => r.elim0,
      fun β => ⟨FieldTheoryResults.BVBFV.isConfigurationIntegrable_of_dim_zero _ _ _, by
        rw [integral_constantKernel_zero G y _ _ fun _ => List.ofFn_zero]; simp⟩⟩)
    (fun q => ⟨isBlockHomogeneous_constantKernel G _ fun r => r.elim0,
      fun β => ⟨FieldTheoryResults.BVBFV.isConfigurationIntegrable_of_dim_zero _ _ _, by
        rw [integral_constantKernel_zero G y _ _ fun _ => List.ofFn_zero]; simp⟩⟩),
    configurationIntegral_point_of_le_one _ _ (Nat.zero_le 1) y, pow_zero, one_mul]
  simp only [signedKernelSum, Fintype.sum_unique, kernelProduct_constantKernel]
  simp [contractionSign, interleavingSign]

/-- **The term with one seam field.** -/
theorem seamTerm_point_one (i : Fin 1 → Unit) {z₁ z₂ : ℂ}
    (h₁ : ∀ β, (PowerSeries.coeff K₁ (f₁ (seamVariableB G (() : Unit) β :: a))).coeff e₁ =
      (valueAt (G.seam₁ y) β : ℂ) * z₁)
    (h₂ : ∀ α, (PowerSeries.coeff K₂ (f₂ (seamVariableA G (() : Unit) α :: c))).coeff e₂ =
      (valueAt (G.seam₂ y) α : ℂ) * z₂) :
    seamTerm G f₁ f₂ a c i K₁ K₂ e₁ e₂ =
      -((((c₁.gaugeData.variables Unit).listDegree a).negOnePow : ℤˣ) : ℤ) *
        (pointSign G.seamOrientation y : ℂ) * (z₁ * z₂) := by
  obtain rfl : i = fun _ => () := Subsingleton.elim _ _
  have hs := pointSign_mul_self G y
  have hκ : ∀ (q : Fin 1 → Fin (0 + 1)), IsSeamKernelB G f₁ a (fun _ => ()) q K₁ e₁
      (constantKernel G ((pointSign G.seamOrientation y : ℂ) * z₁)) := fun q => by
    obtain rfl : q = fun _ => 0 := funext fun r => Subsingleton.elim (α := Fin 1) _ _
    refine ⟨isBlockHomogeneous_constantKernel G _ fun r => rfl,
      fun β => ⟨FieldTheoryResults.BVBFV.isConfigurationIntegrable_of_dim_zero _ _ _, ?_⟩⟩
    simp only [List.ofFn_succ, List.ofFn_zero]
    refine ((h₁ (β 0)).trans ?_).trans (integral_constantKernel_one G y _ _).symm
    erw [pullback_zero_form]
    show _ = (pointSign G.seamOrientation y : ℂ) * ((valueAt (G.seam₁ y) (β 0) : ℂ) * _)
    linear_combination -(valueAt (G.seam₁ y) (β 0) : ℂ) * z₁ * hs
  have hμ : ∀ (q : Fin 1 → Fin (0 + 1)), IsSeamKernelA G f₂ c (fun _ => ()) q K₂ e₂
      (constantKernel G ((pointSign G.seamOrientation y : ℂ) * z₂)) := fun q => by
    obtain rfl : q = fun _ => 0 := funext fun r => Subsingleton.elim (α := Fin 1) _ _
    refine ⟨isBlockHomogeneous_constantKernel G _ fun r => rfl,
      fun β => ⟨FieldTheoryResults.BVBFV.isConfigurationIntegrable_of_dim_zero _ _ _, ?_⟩⟩
    simp only [List.ofFn_succ, List.ofFn_zero]
    refine ((h₂ (β 0)).trans ?_).trans (integral_constantKernel_one G y _ _).symm
    erw [pullback_zero_form]
    show _ = (pointSign G.seamOrientation y : ℂ) * ((valueAt (G.seam₂ y) (β 0) : ℂ) * _)
    linear_combination -(valueAt (G.seam₂ y) (β 0) : ℂ) * z₂ * hs
  rw [seamTerm_eq hκ hμ, configurationIntegral_point_of_le_one _ _ le_rfl y, pow_one]
  simp only [signedKernelSum, kernelProduct_constantKernel]
  rw [Fintype.sum_eq_single (fun _ : Fin 1 => (0 : Fin (0 + 1))) fun q hq =>
    absurd (funext fun r => Subsingleton.elim (α := Fin 1) _ _) hq]
  have hsign : contractionSign 0 (fun _ : Fin 1 => (0 : Fin (0 + 1)))
      ((c₁.gaugeData.variables Unit).listDegree a) *
        interleavingSign 0 (fun _ : Fin 1 => (0 : Fin (0 + 1))) =
      -((((c₁.gaugeData.variables Unit).listDegree a).negOnePow : ℤˣ) : ℤ) := by
    simp [contractionSign, interleavingSign, Int.negOnePow_add, Int.negOnePow_one,
      Finset.filter_singleton]
  rw [hsign]
  linear_combination -(pointSign G.seamOrientation y : ℂ) * z₁ * z₂ *
    ((((c₁.gaugeData.variables Unit).listDegree a).negOnePow : ℤˣ) : ℤ) * hs

include y in
/-- A term in which either coefficient vanishes, or with two seam fields, is zero. -/
theorem seamTerm_eq_zero_of_coeff (hf₁ : f₁ ∈ formalFunctionals _ StateRing)
    (hf₂ : f₂ ∈ formalFunctionals _ StateRing) {k : ℕ} (i : Fin k → Unit) (hk : 1 < k ∨
      (∀ b, (PowerSeries.coeff K₁ (f₁ b)).coeff e₁ = 0) ∨
      ∀ b, (PowerSeries.coeff K₂ (f₂ b)).coeff e₂ = 0) :
    seamTerm G f₁ f₂ a c i K₁ K₂ e₁ e₂ = 0 := by
  match k with
  | 0 =>
    rw [seamTerm_point_zero G y]
    rcases hk with hk | h | h
    · exact absurd hk (by omega)
    · rw [h, zero_mul]
    · rw [h, mul_zero]
  | 1 =>
    obtain ⟨z₁, h₁⟩ := exists_coefficient_line hf₁ (seamMapB G (c₁ := c₁))
      (valueAt (G.seam₁ y)) (eq_zero_of_valueAt y) a K₁ e₁
    obtain ⟨z₂, h₂⟩ := exists_coefficient_line hf₂ (seamMapA G (c₂ := c₂))
      (valueAt (G.seam₂ y)) (eq_zero_of_valueAt y) c K₂ e₂
    rcases hk with hk | h | h
    · exact absurd hk (by omega)
    · rw [seamTerm_point_one G y i (z₁ := 0) (fun β => by rw [h, mul_zero]) h₂, zero_mul,
        mul_zero]
    · rw [seamTerm_point_one G y i h₁ (z₂ := 0) (fun α => by rw [h, mul_zero]), mul_zero,
        mul_zero]
  | k + 2 =>
    rw [seamTerm]
    split
    · exact configurationIntegral_point_eq_zero _ _ (Nat.le_add_left 2 k) _
    · rfl

end QuantisationTheory.BVBFV.SegmentGluing

end
