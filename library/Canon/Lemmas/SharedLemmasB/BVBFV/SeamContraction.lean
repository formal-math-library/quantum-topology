/-
The contraction along a seam in the plain and in the composite form.
-/
import Canon.FieldTheory.BVBFV.SeamPairing
import Canon.Lemmas.SharedLemmasB.BVBFV.PlainFields
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Nondegenerate
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.ProductIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.Substitution
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.DiagonalValue
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.FullKernels
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Linear
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Contraction

/-!
# The two contractions along a seam

Gluing two theories along a seam contracts the seam fields of a functional on the first piece with
those of a functional on the second.  In abelian BF theory the values of the first functional are
sums of products of integrals over the seam, and the forms in these are inserted into the second.
In a theory with interactions both functionals have kernels on configurations of points of the seam,
and products of kernels are integrated.  For one component the two prescriptions agree: products of
forms on the seam are kernels, and the integral does not depend on the kernels.

## Main results

* `SharedLemmasB.configurationIntegral_fieldFactors_seam`: the integral of a product of fields and of
  forms at the same points is a product of integrals over the seam.
* `SharedLemmasB.exists_isSeamKernelB_forms`: sums of such products have kernels.
* `SharedLemmasB.eq_hbarValue_of_isSeamContraction`: the two contractions agree.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Function
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace SharedLemmasB

attribute [local instance] emptyChartedSpace emptyIsManifold

section Bulk

variable {n k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]

/-- Without bulk points the integrand does not depend on the bulk. -/
theorem configurationIntegrand_bulk (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N)
    (F : (Fin k → N) → (Fin (0 * (n + 1) + k * n) → PowerVector n k) → ℂ) (c : Fin 0 → M)
    (c' : Fin 0 → Empty) (e : Fin k → N) :
    configurationTarget (n := n) c e = configurationTarget (n := n) c' e ∧
      configurationIntegrand oM oN (fun _ y w => F y fun a => (w a).2) c e =
        configurationIntegrand (emptyOrientation n) oN (fun _ y w => F y fun a => (w a).2)
          c' e := by
  refine ⟨?_, funext fun u => ?_⟩
  · ext u
    simp [configurationTarget, injective_of_subsingleton]
  · simp only [configurationIntegrand, configurationSign, Finset.univ_eq_empty, Finset.prod_empty,
      snd_configurationFrame_eq]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
  [CompactSpace N] in
/-- Whether some values are those of a form of top degree on the configurations without bulk points
does not depend on the bulk. -/
theorem isConfigurationForm_bulk
    {F : (Fin k → N) → (Fin (0 * (n + 1) + k * n) → PowerVector n k) → ℂ} :
    Supplements.IsConfigurationForm (M := M) (fun _ y w => F y fun a => (w a).2) ↔
      Supplements.IsConfigurationForm (M := Empty) fun _ y w => F y fun a => (w a).2 :=
  ⟨fun h _ y _ hy _ => h Fin.elim0 y (injective_of_subsingleton _) hy fun v => v.elim0,
    fun h _ y _ hy _ => h Fin.elim0 y (injective_of_subsingleton _) hy fun v => v.elim0⟩

/-- Integrability over configurations without bulk points does not depend on the bulk. -/
theorem isConfigurationIntegrable_bulk_iff (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    {oN : Manifold.Orientation (𝓡 n) N}
    {F : (Fin k → N) → (Fin (0 * (n + 1) + k * n) → PowerVector n k) → ℂ} :
    IsConfigurationIntegrable oM oN (fun _ y w => F y fun a => (w a).2) ↔
      IsConfigurationIntegrable (emptyOrientation n) oN fun _ y w => F y fun a => (w a).2 := by
  refine and_congr isConfigurationForm_bulk ⟨fun h c e => ?_, fun h c e => ?_⟩
  · obtain ⟨h₁, h₂⟩ := configurationIntegrand_bulk oM oN F Fin.elim0 c e
    rw [← h₁, ← h₂]
    exact h _ _
  · obtain ⟨h₁, h₂⟩ := configurationIntegrand_bulk oM oN F c Fin.elim0 e
    rw [h₁, h₂]
    exact h _ _

/-- What is integrable over configurations in an empty bulk is so over those without bulk points in
any bulk. -/
theorem isConfigurationIntegrable_bulk (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    {oN : Manifold.Orientation (𝓡 n) N}
    {F : (Fin k → N) → (Fin (0 * (n + 1) + k * n) → PowerVector n k) → ℂ}
    (h : IsConfigurationIntegrable (emptyOrientation n) oN fun _ y w => F y fun a => (w a).2) :
    IsConfigurationIntegrable oM oN fun _ y w => F y fun a => (w a).2 :=
  (isConfigurationIntegrable_bulk_iff oM).2 h

/-- **Integrals over configurations without bulk points do not depend on the bulk.** -/
theorem configurationIntegral_bulk (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N)
    (F : (Fin k → N) → (Fin (0 * (n + 1) + k * n) → PowerVector n k) → ℂ) :
    configurationIntegral oM oN (fun _ y w => F y fun a => (w a).2) =
      configurationIntegral (emptyOrientation n) oN fun _ y w => F y fun a => (w a).2 := by
  have hiff := isConfigurationIntegrable_bulk_iff oM (oN := oN) (F := F)
  by_cases h : IsConfigurationIntegrable (emptyOrientation n) oN fun _ y w => F y fun a => (w a).2
  · rw [configurationIntegral, if_pos (hiff.2 h), configurationIntegral, if_pos h]
    refine finsum_eq_of_bijective (fun ce => (Fin.elim0, ce.2))
      ⟨fun a b h => Prod.ext (Subsingleton.elim _ _) (Prod.ext_iff.1 h).2,
        fun b => ⟨(Fin.elim0, b.2), Prod.ext (Subsingleton.elim _ _) rfl⟩⟩ fun ce => ?_
    obtain ⟨h₁, h₂⟩ := configurationIntegrand_bulk oM oN F ce.1 Fin.elim0 ce.2
    rw [h₁, h₂]
  · rw [configurationIntegral, if_neg (mt hiff.1 h), configurationIntegral, if_neg h]

end Bulk

variable {n k : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

section Product

variable {p q : Fin k → ℕ}
  {θ : ∀ r, (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (p r)]→L[ℝ] ℝ}
  (J : ∀ r, (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (q r)]→L[ℝ] ℝ)

/-- The product of forms at the points of the seam, as a kernel. -/
def productKernel : SeamKernel G k :=
  ⟨∑ r, q r, fun y => wedgeForm _ (fieldFactors J y), 0⟩

/-- It has the degrees of the forms at their points. -/
theorem isBlockHomogeneous_productKernel : IsBlockHomogeneous G (productKernel G J) q := by
  intro y c w
  have key : ∀ w : Fin (∑ r, q r) → PowerVector n k,
      wedgeForm (∑ r, q r) (fieldFactors J y) (fun i r => c r • w i r) =
        (∏ r, c r ^ q r) * wedgeForm (∑ r, q r) (fieldFactors J y) w := fun w => by
    rw [wedgeForm_apply, wedgeForm_apply, wedgeValue_fieldFactors_scale]
  exact ⟨key w, (mul_zero _).symm⟩

/-- A product with the kernel behind. -/
theorem kernelIntegrand_productKernel (fs : (Fin k → G.S) → List (HomForm (PowerVector n k))) :
    kernelIntegrand G fs (productKernel G J) = fun _ y w =>
      ((wedgeValue (fs y ++ fieldFactors J y) fun a => (w a).2 : ℝ) : ℂ) := by
  funext x y w
  have h := wedgeValue_append_wedgeForm (fieldFactors J y) (degreeSum_ofFn _) (fs y)
    fun a => (w a).2
  have h₀ : wedgeValue (fs y ++ [(⟨∑ r, q r, 0⟩ : HomForm (PowerVector n k))])
      (fun a => (w a).2) = 0 :=
    wedgeValue_eq_zero_of_mem (q := ∑ r, q r) (List.mem_append_right _ List.mem_cons_self) _
  show ((wedgeValue (fs y ++ [(⟨∑ r, q r, wedgeForm _ (fieldFactors J y)⟩ :
    HomForm (PowerVector n k))]) fun a => (w a).2 : ℝ) : ℂ) + Complex.I *
      ((wedgeValue (fs y ++ [(⟨∑ r, q r, 0⟩ : HomForm (PowerVector n k))]) fun a => (w a).2 : ℝ) :
        ℂ) = _
  rw [h₀, h]
  simp

/-- The product with another kernel behind. -/
theorem kernelProduct_productKernel (μ : SeamKernel G k) :
    kernelProduct G (productKernel G J) μ = kernelIntegrand G (fieldFactors J) μ := by
  funext x y w
  have h : ∀ t : PowerVector n k [⋀^Fin μ.1]→L[ℝ] ℝ,
      wedgeValue [(⟨∑ r, q r, wedgeForm _ (fieldFactors J y)⟩ : HomForm (PowerVector n k)),
          ⟨μ.1, t⟩] (fun a => (w a).2) =
        wedgeValue (fieldFactors J y ++ [⟨μ.1, t⟩]) fun a => (w a).2 := fun t => by
    have h₁ := wedgeValue_append_wedgeForm (fieldFactors J y) (degreeSum_ofFn _)
      [(⟨μ.1, t⟩ : HomForm (PowerVector n k))] fun a => (w a).2
    rw [wedgeValue_kernel_left, show degreeSum (fieldFactors J y) = ∑ r, q r from
      degreeSum_ofFn _, wedgeValue_swap, Nat.mul_comm μ.1]
    exact congrArg (_ * ·) h₁
  have h₀ : ∀ t : PowerVector n k [⋀^Fin μ.1]→L[ℝ] ℝ,
      wedgeValue [(⟨∑ r, q r, 0⟩ : HomForm (PowerVector n k)), ⟨μ.1, t⟩] (fun a => (w a).2) = 0 :=
    fun t => wedgeValue_eq_zero_of_mem (q := ∑ r, q r) List.mem_cons_self _
  show (((wedgeValue [(⟨∑ r, q r, wedgeForm _ (fieldFactors J y)⟩ : HomForm (PowerVector n k)),
      ⟨μ.1, μ.2.1 y⟩] fun a => (w a).2 : ℝ) : ℂ) + Complex.I *
    ((wedgeValue [(⟨∑ r, q r, wedgeForm _ (fieldFactors J y)⟩ : HomForm (PowerVector n k)),
      ⟨μ.1, μ.2.2 y⟩] fun a => (w a).2 : ℝ) : ℂ)) + Complex.I *
    (((wedgeValue [(⟨∑ r, q r, 0⟩ : HomForm (PowerVector n k)), ⟨μ.1, μ.2.1 y⟩] fun a => (w a).2 :
      ℝ) : ℂ) + Complex.I * ((wedgeValue [(⟨∑ r, q r, 0⟩ : HomForm (PowerVector n k)),
        ⟨μ.1, μ.2.2 y⟩] fun a => (w a).2 : ℝ) : ℂ)) = _
  rw [h, h, h₀, h₀]
  simp [kernelIntegrand]

variable {J}

/-- **The integral of a product of fields and of forms at the same points** is, up to the sign of
gathering them, the product of the integrals over the seam. -/
theorem configurationIntegral_fieldFactors_seam (hn : 1 ≤ n) (hpq : ∀ r, p r + q r = n)
    (hθ : ∀ r, Manifold.IsSmoothForm (𝓡 n) (θ r)) (hJ : ∀ r, Manifold.IsSmoothForm (𝓡 n) (J r)) :
    IsConfigurationIntegrable P.orientation G.seamOrientation
        (kernelIntegrand G (fieldFactors θ) (productKernel G J)) ∧
      configurationIntegral P.orientation G.seamOrientation
          (kernelIntegrand G (fieldFactors θ) (productKernel G J)) =
        (-1) ^ (∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), q a * p a') *
          ∏ r, (formPairing G.seamOrientation (θ r) (J r) : ℂ) := by
  rw [kernelIntegrand_productKernel]
  let F : (Fin k → G.S) → (Fin (0 * (n + 1) + k * n) → PowerVector n k) → ℂ := fun y w =>
    ((wedgeValue (fieldFactors θ y ++ fieldFactors J y) w : ℝ) : ℂ)
  refine ⟨isConfigurationIntegrable_bulk (F := F) P.orientation ?_,
    (configurationIntegral_bulk P.orientation G.seamOrientation F).trans ?_⟩
  · have h := isConfigurationIntegrable_wedgeValue G.seamOrientation
      ((List.ofFn fun r => ⟨p r, pointForm r (θ r)⟩) ++ List.ofFn fun r => ⟨q r, pointForm r (J r)⟩)
      fun a ha => (List.mem_append.1 ha).elim
        (fun ha => by obtain ⟨r, rfl⟩ := List.mem_ofFn.1 ha; exact isLogForm_pointForm r (hθ r))
        fun ha => by obtain ⟨r, rfl⟩ := List.mem_ofFn.1 ha; exact isLogForm_pointForm r (hJ r)
    simp only [List.map_append, List.map_ofFn] at h
    exact h
  · refine (configurationIntegral_fieldFactors hn G.seamOrientation p q
      (fun r => (Nat.add_comm _ _).trans (hpq r))
      (fun r => ⟨θ r, hθ r, fun _ h => (h trivial).elim⟩)
      fun r => ⟨J r, hJ r, fun _ h => (h trivial).elim⟩).trans ?_
    have hcomm : ∀ r, (formPairing G.seamOrientation (J r) (θ r) : ℂ) =
        (-1) ^ (q r * p r) * formPairing G.seamOrientation (θ r) (J r) := fun r => by
      rw [RegularPrimitive.formPairing_comm]
      push_cast
      rfl
    have hsq : (-1 : ℂ) ^ (∑ r, q r * p r) * (-1) ^ (∑ r, q r * p r) = 1 := by
      rw [← mul_pow]; norm_num
    simp only [hcomm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [pow_add, mul_comm ((-1 : ℂ) ^ (∑ r, q r * p r)), mul_assoc, ← mul_assoc _ _ (∏ r, _), hsq,
      one_mul]

end Product

/-- The sign of gathering the forms at the seam points as a power. -/
theorem interleavingSign_eq_pow (q : Fin k → Fin (n + 1)) :
    interleavingSign n q =
      (-1) ^ (∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), (n - (q a : ℕ)) * (q a' : ℕ)) := by
  have hle : ∀ a, ((n - (q a : ℕ) : ℕ) : ℤ) = (n : ℤ) - (q a : ℕ) := fun a =>
    Nat.cast_sub (Nat.lt_succ_iff.1 (q a).isLt)
  rw [interleavingSign, ← Int.cast_negOnePow_natCast]
  simp only [Nat.cast_sum, Nat.cast_mul, hle]

/-- It is a sign. -/
theorem interleavingSign_mul_self (q : Fin k → Fin (n + 1)) :
    interleavingSign n q * interleavingSign n q = 1 := by
  rw [interleavingSign_eq_pow, ← mul_pow]
  norm_num

variable {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁}
  {c₂ : ResidualBases gf₂} {F₁ : List (c₁.gaugeData.variables Unit).Point → StateRing}
  {F₂ : List (c₂.gaugeData.variables Unit).Point → StateRing}
  {a : List (c₁.gaugeData.variables Unit).Point} {c : List (c₂.gaugeData.variables Unit).Point}
  {i : Fin k → Unit} {q : Fin k → Fin (n + 1)} {S : Finset ℤ} {ħ : ℝ} (hħ : ħ ≠ 0)

/-- The functional with the constant coefficients that the values at `ħ` are. -/
def frozen {W : GradedSpace} (F : List W.Point → StateRing) (l : List W.Point) : StateRing :=
  PowerSeries.C (LaurentPolynomial.C (hbarValue hħ (F l)))

/-- Its only coefficient. -/
theorem coeff_frozen {W : GradedSpace} (F : List W.Point → StateRing) (l : List W.Point) :
    (PowerSeries.coeff 0 (frozen hħ F l)).coeff 0 = hbarValue hħ (F l) := by
  have h : LaurentPolynomial.C (hbarValue hħ (F l)) = hbarMonomial (hbarValue hħ (F l)) 0 := by
    rw [hbarMonomial, LaurentPolynomial.T_zero, mul_one]
  rw [frozen, PowerSeries.coeff_zero_C, h, coeff_hbarMonomial, if_pos rfl]

/-- The kernels of the powers of `ħ` give one for the values at `ħ`. -/
theorem exists_isSeamKernelB_frozen {κ : ℤ → SeamKernel G k}
    (hκ : ∀ e, IsSeamKernelB G F₁ a i q 0 e (κ e))
    (hS : ∀ e ∉ S, ∀ β : ∀ r, formsOn P₁ (range G.seam₁) (q r : ℕ), (PowerSeries.coeff 0
      (F₁ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a))).coeff e = 0) :
    ∃ κs, IsSeamKernelB G (frozen hħ F₁) a i q 0 0 κs ∧ ∀ μ x y w,
      kernelProduct G κs μ x y w = ∑ e ∈ S, (ħ : ℂ) ^ e * kernelProduct G (κ e) μ x y w := by
  obtain ⟨κs, hhom, hint, hprod⟩ := exists_kernel_sum S (fun e => (ħ : ℂ) ^ e) κ
    fun e _ => (hκ e).1
  refine ⟨κs, ⟨hhom, fun β => ?_⟩, fun μ x y w => (hprod μ x y w).1⟩
  obtain ⟨h₁, h₂⟩ := configurationIntegral_weightedSum (G := G) S (fun e => (ħ : ℂ) ^ e) _
    fun e _ => ((hκ e).2 β).1
  rw [hint]
  refine ⟨h₁, ?_⟩
  rw [h₂, coeff_frozen, hbarValue_eq_sum hħ fun e he => hS e he β]
  exact Finset.sum_congr rfl fun e _ => congrArg (_ * ·) ((hκ e).2 β).2

/-- The kernels of the powers of `ħ` give one for the values at `ħ`, on the second piece. -/
theorem exists_isSeamKernelA_frozen {μ : ℤ → SeamKernel G k}
    (hμ : ∀ e, IsSeamKernelA G F₂ c i q 0 e (μ e))
    (hS : ∀ e ∉ S, ∀ α : ∀ r, formsOn P₂ (range G.seam₂) (n - (q r : ℕ)), (PowerSeries.coeff 0
      (F₂ (List.ofFn (fun r => seamVariableA G (i r) (α r)) ++ c))).coeff e = 0) :
    ∃ μs, IsSeamKernelA G (frozen hħ F₂) c i q 0 0 μs ∧ ∀ κ x y w,
      kernelProduct G κ μs x y w = ∑ e ∈ S, (ħ : ℂ) ^ e * kernelProduct G κ (μ e) x y w := by
  obtain ⟨μs, hhom, hint, hprod⟩ := exists_kernel_sum S (fun e => (ħ : ℂ) ^ e) μ
    fun e _ => (hμ e).1
  refine ⟨μs, ⟨hhom, fun α => ?_⟩, fun κ x y w => (hprod κ x y w).2⟩
  obtain ⟨h₁, h₂⟩ := configurationIntegral_weightedSum (G := G) S (fun e => (ħ : ℂ) ^ e) _
    fun e _ => ((hμ e).2 α).1
  rw [hint]
  refine ⟨h₁, ?_⟩
  rw [h₂, coeff_frozen, hbarValue_eq_sum hħ fun e he => hS e he α]
  exact Finset.sum_congr rfl fun e _ => congrArg (_ * ·) ((hμ e).2 α).2

variable {D : ℤ}

include hħ in
/-- **The terms of all powers of `ħ`** add up to the integral for the kernels of the values. -/
theorem sum_seamTerm_eq (h : SeamContractible G F₁ F₂) {S₁ S₂ : Finset ℤ}
    {κ μ : (Fin k → Fin (n + 1)) → ℤ → SeamKernel G k}
    {κs μs : (Fin k → Fin (n + 1)) → SeamKernel G k}
    (hκ : ∀ q e, IsSeamKernelB G F₁ a i q 0 e (κ q e))
    (hμ : ∀ q e, IsSeamKernelA G F₂ c i q 0 e (μ q e))
    (hκs : ∀ q ν x y w, kernelProduct G (κs q) ν x y w =
      ∑ e ∈ S₁, (ħ : ℂ) ^ e * kernelProduct G (κ q e) ν x y w)
    (hμs : ∀ q ν x y w, kernelProduct G ν (μs q) x y w =
      ∑ e ∈ S₂, (ħ : ℂ) ^ e * kernelProduct G ν (μ q e) x y w) :
    ∑ e ∈ S₁ ×ˢ S₂, (ħ : ℂ) ^ (e.1 + e.2) * seamTerm G F₁ F₂ a c i 0 0 e.1 e.2 =
      configurationIntegral P.orientation G.seamOrientation
        (signedKernelSum G ((c₁.gaugeData.variables Unit).listDegree a) κs μs) := by
  have hsum : signedKernelSum G ((c₁.gaugeData.variables Unit).listDegree a) κs μs = fun x y v =>
      ∑ e ∈ S₁ ×ˢ S₂, (ħ : ℂ) ^ (e.1 + e.2) *
        signedKernelSum G ((c₁.gaugeData.variables Unit).listDegree a) (fun q => κ q e.1)
          (fun q => μ q e.2) x y v := by
    funext x y v
    simp only [signedKernelSum, hκs, hμs, Finset.sum_product, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ => Finset.sum_congr rfl fun q _ => ?_
    rw [zpow_add₀ (Complex.ofReal_ne_zero.2 hħ)]
    ring
  rw [hsum, (configurationIntegral_weightedSum (G := G) (S₁ ×ˢ S₂) _ _ fun e _ =>
    h.integrable a c i 0 0 e.1 e.2 _ _ (fun q => hκ q e.1) fun q => hμ q e.2).2]
  exact Finset.sum_congr rfl fun e _ => congrArg (_ * ·)
    (seamTerm_eq (fun q => hκ q e.1) fun q => hμ q e.2)

variable {T : (Fin k → Fin (n + 1)) → ℕ} {z : ∀ q, Fin (T q) → ℂ}
  {J : ∀ q, Fin (T q) → ∀ r, formsOn P₂ (range G.seam₂) (n - (q r : ℕ))}

variable (J) in
/-- A form of the second piece on the seam. -/
def seamForms (q : Fin k → Fin (n + 1)) (t : Fin (T q)) (r : Fin k) :
    (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (n - (q r : ℕ))]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (J q t r).1

/-- **A sum of products of integrals over the seam** has the forms in it as a kernel. -/
theorem exists_isSeamKernelB_forms (hn : 1 ≤ n)
    (hrep : ∀ β : ∀ r, formsOn P₁ (range G.seam₁) (q r : ℕ),
      hbarValue hħ (F₁ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a)) =
        ∑ t, z q t * ∏ r, (seamIntegral G (β r) (J q t r) : ℂ)) :
    ∃ κ, IsSeamKernelB G (frozen hħ F₁) a i q 0 0 κ ∧ ∀ μ x y w, kernelProduct G κ μ x y w =
      ∑ t, interleavingSign n q * z q t *
        kernelIntegrand G (fieldFactors (seamForms G J q t)) μ x y w := by
  obtain ⟨κ, hhom, hint, hprod⟩ := exists_kernel_sum Finset.univ
    (fun t => interleavingSign n q * z q t) (fun t => productKernel G (seamForms G J q t))
    fun t _ => isBlockHomogeneous_productKernel G (seamForms G J q t)
  refine ⟨κ, ⟨hhom, fun β => ?_⟩, fun μ x y w => ?_⟩
  · have ht := fun t => configurationIntegral_fieldFactors_seam G (p := fun r => (q r : ℕ)) hn
      (fun r => Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (q r).isLt))
      (fun r => (β r).2.1.pullback G.seam₁_spec.1) (J := seamForms G J q t)
      fun r => (J q t r).2.1.pullback G.seam₂_spec.1
    obtain ⟨h₁, h₂⟩ := configurationIntegral_weightedSum (G := G) Finset.univ
      (fun t => interleavingSign n q * z q t) _ fun t _ => (ht t).1
    rw [hint]
    refine ⟨h₁, (coeff_frozen hħ F₁ _).trans ((hrep β).trans (Eq.trans ?_ h₂.symm))⟩
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [(ht t).2, ← interleavingSign_eq_pow]
    have hform : ∏ r, (seamIntegral G (β r) (J q t r) : ℂ) = ∏ r, (formPairing G.seamOrientation
      (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β r).1) (seamForms G J q t r) : ℂ) := rfl
    rw [hform]
    linear_combination (-z q t * ∏ r, (formPairing G.seamOrientation
      (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β r).1) (seamForms G J q t r) : ℂ)) *
      interleavingSign_mul_self q
  · rw [(hprod μ x y w).1]
    exact Finset.sum_congr rfl fun t _ => by rw [kernelProduct_productKernel]

/-- **The integral for a sum of products of forms** inserts the forms into the second
functional. -/
theorem configurationIntegral_forms {κ μ : (Fin k → Fin (n + 1)) → SeamKernel G k}
    (hκ : ∀ q ν x y w, kernelProduct G (κ q) ν x y w = ∑ t, interleavingSign n q * z q t *
      kernelIntegrand G (fieldFactors (seamForms G J q t)) ν x y w)
    (hμ : ∀ q, IsSeamKernelA G (frozen hħ F₂) c i q 0 0 (μ q)) :
    configurationIntegral P.orientation G.seamOrientation (signedKernelSum G D κ μ) =
      ∑ q, contractionSign n q D *
        ∑ t, z q t *
          hbarValue hħ (F₂ (List.ofFn (fun r => seamVariableA G (i r) (J q t r)) ++ c)) := by
  have hval : ∀ q t, IsConfigurationIntegrable P.orientation G.seamOrientation
      (kernelIntegrand G (fieldFactors (seamForms G J q t)) (μ q)) ∧
      configurationIntegral P.orientation G.seamOrientation
          (kernelIntegrand G (fieldFactors (seamForms G J q t)) (μ q)) =
        hbarValue hħ (F₂ (List.ofFn (fun r => seamVariableA G (i r) (J q t r)) ++ c)) := fun q t =>
    ⟨((hμ q).2 (J q t)).1, ((hμ q).2 (J q t)).2.symm.trans (coeff_frozen hħ F₂ _)⟩
  have hsum : signedKernelSum G D κ μ = fun x y v => ∑ b : Σ q, Fin (T q),
      contractionSign n b.1 D * z b.1 b.2 *
        kernelIntegrand G (fieldFactors (seamForms G J b.1 b.2)) (μ b.1) x y v := by
    funext x y v
    simp only [signedKernelSum, hκ, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun t _ => ?_
    linear_combination (contractionSign n q D * z q t * kernelIntegrand G
      (fieldFactors (seamForms G J q t)) (μ q) x y v) * interleavingSign_mul_self q
  have hint := (configurationIntegral_weightedSum (G := G) Finset.univ
    (fun b : Σ q, Fin (T q) => contractionSign n b.1 D * z b.1 b.2)
    (fun b => kernelIntegrand G (fieldFactors (seamForms G J b.1 b.2)) (μ b.1))
    fun b _ => (hval b.1 b.2).1).2
  rw [hsum, hint, Fintype.sum_sigma]
  simp only [hval, Finset.mul_sum, mul_assoc]

/-- **One term of the contraction at a number `ħ`**: if the values of the first functional on seam
fields are sums of products of integrals over the seam, the forms in these are inserted into the
second. -/
theorem sum_seamTerm (hn : 1 ≤ n) (h : SeamContractible G F₁ F₂) {S₁ S₂ : Finset ℤ}
    (hS₁ : ∀ e ∉ S₁, ∀ (q : Fin k → Fin (n + 1)) (β : ∀ r, formsOn P₁ (range G.seam₁) (q r : ℕ)),
      (PowerSeries.coeff 0
        (F₁ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a))).coeff e = 0)
    (hS₂ : ∀ e ∉ S₂, ∀ (q : Fin k → Fin (n + 1))
      (α : ∀ r, formsOn P₂ (range G.seam₂) (n - (q r : ℕ))),
      (PowerSeries.coeff 0
        (F₂ (List.ofFn (fun r => seamVariableA G (i r) (α r)) ++ c))).coeff e = 0)
    (hrep : ∀ q (β : ∀ r, formsOn P₁ (range G.seam₁) (q r : ℕ)),
      hbarValue hħ (F₁ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a)) =
        ∑ t, z q t * ∏ r, (seamIntegral G (β r) (J q t r) : ℂ)) :
    ∑ e ∈ S₁ ×ˢ S₂, (ħ : ℂ) ^ (e.1 + e.2) * seamTerm G F₁ F₂ a c i 0 0 e.1 e.2 =
      ∑ q, contractionSign n q ((c₁.gaugeData.variables Unit).listDegree a) *
        ∑ t, z q t *
          hbarValue hħ (F₂ (List.ofFn (fun r => seamVariableA G (i r) (J q t r)) ++ c)) := by
  choose κ hκ using fun q e => h.kernelB a i q 0 e
  choose μ hμ using fun q e => h.kernelA c i q 0 e
  choose κs hκs hκp using fun q => exists_isSeamKernelB_frozen G hħ (hκ q) fun e he => hS₁ e he q
  choose μs hμs hμp using fun q => exists_isSeamKernelA_frozen G hħ (hμ q) fun e he => hS₂ e he q
  choose lam hlam hlp using fun q => exists_isSeamKernelB_forms G hħ hn (hrep q)
  have h₁ := sum_seamTerm_eq G hħ h hκ hμ hκp hμp
  have h₂ := configurationIntegral_signedKernelSum_eq
    ((c₁.gaugeData.variables Unit).listDegree a) hκs hlam hμs hμs
  have h₃ := configurationIntegral_forms G hħ (D := (c₁.gaugeData.variables Unit).listDegree a)
    hlp hμs
  exact h₁.trans (h₂.trans h₃)

include hħ in
/-- The powers of `ħ` of a sum of products, gathered. -/
theorem sum_shifted_powers {S₁ S₂ E : Finset ℤ} {g : ℤ → ℤ → ℂ} {m : ℤ}
    (hE : ∀ e₁ ∈ S₁, ∀ e₂ ∈ S₂, e₁ + e₂ + m ∈ E) (hg : ∀ e₁, ∀ e₂ ∉ S₂, g e₁ e₂ = 0) :
    ∑ e ∈ E, (ħ : ℂ) ^ e * ∑ e₁ ∈ S₁, g e₁ (e - e₁ - m) =
      (ħ : ℂ) ^ m * ∑ e ∈ S₁ ×ˢ S₂, (ħ : ℂ) ^ (e.1 + e.2) * g e.1 e.2 := by
  simp only [Finset.mul_sum, Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₁ he₁ => ?_
  have hinj : Function.Injective fun e₂ : ℤ => e₁ + e₂ + m := fun x y h => by
    simp only at h; omega
  rw [← Finset.sum_subset (s₁ := S₂.image fun e₂ => e₁ + e₂ + m)
    (fun e he => by obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.1 he; exact hE e₁ he₁ e₂ he₂)
    fun e _ he => ?_, Finset.sum_image fun x _ y _ h => hinj h]
  · refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [show e₁ + e₂ + m - e₁ - m = e₂ by ring, zpow_add₀ (Complex.ofReal_ne_zero.2 hħ) (e₁ + e₂)]
    ring
  · rw [hg e₁ _ fun h => he (Finset.mem_image.2 ⟨_, h, by ring⟩), mul_zero]

/-- The seam fields of the first piece are plain. -/
theorem isPlain_seamVariableB {p : ℕ} (β : formsOn P₁ (range G.seam₁) p) :
    IsPlain (seamVariableB (c₁ := c₁) G () β).1 := fun b hb => by
  obtain rfl := Option.some_injective _ hb
  rfl

/-- The seam fields of the second piece are plain. -/
theorem isPlain_seamVariableA {p : ℕ} (α : formsOn P₂ (range G.seam₂) p) :
    IsPlain (seamVariableA (c₂ := c₂) G () α).1 := fun b hb => by
  obtain rfl := Option.some_injective _ hb
  rfl

variable {f₁ : List (stateFields P₁).Point → ℂ} {f₂ : List (stateFields P₂).Point → ℂ}

/-- **The two contractions along a seam agree**: for functionals of one component, in dimension at
least two, the composite contraction at a number `ħ` is the plain contraction of the values at
`ħ`. -/
theorem eq_hbarValue_of_isSeamContraction (hn : 1 ≤ n) (h : SeamContractible G F₁ F₂)
    (hf₁ : IsValueAt hħ F₁ f₁) (hf₂ : IsValueAt hħ F₂ f₂)
    (ha : ∀ x ∈ a, IsPlain x.1) (hc : ∀ x ∈ c, IsPlain x.1) {z : ℂ} {w : StateRing}
    (hz : IsSeamContraction G ħ f₁ f₂ (a.map (plainField c₁)) (c.map (plainField c₂)) z)
    (hw : IsCompositeSeamContraction G F₁ F₂ a c w) : z = hbarValue hħ w := by
  obtain ⟨K, T, coeff, J, hvan, hrep, rfl⟩ := hz
  obtain ⟨m₀, hm₀⟩ := h.vanish a 0
  set m := max K m₀
  have hm : VanishesBeyond G F₁ a 0 m := VanishesBeyond.mono hm₀ (le_max_right _ _)
  choose S₁ hS₁ using fun k => h.finiteB a (fun _ : Fin k => ()) 0
  choose S₂ hS₂ using fun k => h.finiteA c (fun _ : Fin k => ()) 0
  have hB : ∀ {k : ℕ} (q : Fin k → ℕ) (β : ∀ r, formsOn P₁ (range G.seam₁) (q r)),
      hbarValue hħ (F₁ (List.ofFn (fun r => seamVariableB G () (β r)) ++ a)) =
        f₁ (List.ofFn (fun r => seamFieldB G (β r)) ++ a.map (plainField c₁)) := fun q β => by
    have h₁ := hf₁ (List.ofFn (fun r => seamVariableB G () (β r)) ++ a) fun x hx =>
      (List.mem_append.1 hx).elim (fun hx => by
        obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
        exact isPlain_seamVariableB G (β r)) (ha x)
    rw [List.map_append, List.map_ofFn] at h₁
    exact h₁
  have hA : ∀ {k : ℕ} (q : Fin k → ℕ) (α : ∀ r, formsOn P₂ (range G.seam₂) (q r)),
      hbarValue hħ (F₂ (List.ofFn (fun r => seamVariableA G () (α r)) ++ c)) =
        f₂ (List.ofFn (fun r => seamFieldA G (α r)) ++ c.map (plainField c₂)) := fun q α => by
    have h₂ := hf₂ (List.ofFn (fun r => seamVariableA G () (α r)) ++ c) fun x hx =>
      (List.mem_append.1 hx).elim (fun hx => by
        obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
        exact isPlain_seamVariableA G (α r)) (hc x)
    rw [List.map_append, List.map_ofFn] at h₂
    exact h₂
  -- the terms with `k` seam fields
  let g : ∀ k : ℕ, ℤ → ℤ → ℂ := fun k => seamTerm G F₁ F₂ a c (fun _ : Fin k => ()) 0 0
  have hg₁ : ∀ k e₁ e₂, e₁ ∉ S₁ k → g k e₁ e₂ = 0 := fun k e₁ e₂ he =>
    seamTerm_eq_zero_left h fun q β => hS₁ k e₁ he q β
  have hg₂ : ∀ k e₁ e₂, e₂ ∉ S₂ k → g k e₁ e₂ = 0 := fun k e₁ e₂ he =>
    seamTerm_eq_zero_right h fun q α => hS₂ k e₂ he q α
  have hcoeff : ∀ e, (PowerSeries.coeff 0 w).coeff e = ∑ k ∈ Finset.range (m + 1),
      (Complex.I * (-1) ^ (n + 1)) ^ k / (k.factorial : ℂ) *
        ∑ e₁ ∈ S₁ k, g k e₁ (e - e₁ - k) := fun e => by
    rw [coeff_eq_contractionCoeff h hw hm e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_unique, zero_add, Finset.sum_range_one]
    exact congrArg _ (finsum_eq_sum_of_support_subset _ fun e₁ he₁ => by
      by_contra hn
      exact he₁ (hg₁ k e₁ _ hn))
  set E : Finset ℤ := (Finset.range (m + 1)).biUnion fun k =>
    (S₁ k ×ˢ S₂ k).image fun p => p.1 + p.2 + k
  have hmem : ∀ k ∈ Finset.range (m + 1), ∀ e₁ ∈ S₁ k, ∀ e₂ ∈ S₂ k, e₁ + e₂ + k ∈ E :=
    fun k hk e₁ h₁ e₂ h₂ => Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_image.2
      ⟨(e₁, e₂), Finset.mem_product.2 ⟨h₁, h₂⟩, rfl⟩⟩
  have hE : ∀ e ∉ E, (PowerSeries.coeff 0 w).coeff e = 0 := fun e he => by
    rw [hcoeff]
    refine Finset.sum_eq_zero fun k hk => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e₁ h₁ =>
      hg₂ k e₁ _ fun h₂ => he ?_)
    have := hmem k hk e₁ h₁ _ h₂
    rwa [show e₁ + (e - e₁ - k) + k = e by ring] at this
  have hterm : ∀ k ∈ Finset.range (m + 1), ∑ e ∈ E, (ħ : ℂ) ^ e * ∑ e₁ ∈ S₁ k,
      g k e₁ (e - e₁ - k) = (ħ : ℂ) ^ k * ∑ e ∈ S₁ k ×ˢ S₂ k, (ħ : ℂ) ^ (e.1 + e.2) * g k e.1 e.2 :=
    fun k hk => by
      rw [sum_shifted_powers hħ (hmem k hk) (hg₂ k), zpow_natCast]
  have hw' : hbarValue hħ w = ∑ k ∈ Finset.range (m + 1), seamValue n ħ ^ k / (k.factorial : ℂ) *
      ∑ e ∈ S₁ k ×ˢ S₂ k, (ħ : ℂ) ^ (e.1 + e.2) * g k e.1 e.2 := by
    rw [hbarValue_eq_sum hħ hE]
    simp only [hcoeff]
    refine (Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl
      fun k _ => mul_left_comm _ _ _)).trans (Finset.sum_comm.trans (Finset.sum_congr rfl
        fun k hk => ?_))
    rw [← Finset.mul_sum, hterm k hk, seamValue]
    ring
  rw [hw']
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left K m₀)))
    fun k _ hk => mul_eq_zero_of_right _ ?_)
  · refine Finset.sum_congr rfl fun k hk =>
      congrArg (seamValue n ħ ^ k / (k.factorial : ℂ) * ·) ?_
    refine Eq.trans ?_ (sum_seamTerm G hħ hn h (hS₁ k) (hS₂ k) (z := coeff k) (J := J k)
      fun q β => (hB _ β).trans (hrep k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) q β)).symm
    simp only [listDegree_map_plainField ha, hA]
  · have hk' : K < k := by simpa using hk
    refine (sum_seamTerm G hħ hn h (hS₁ k) (hS₂ k) (T := fun _ => 0) (z := fun _ t => t.elim0)
      (J := fun _ t => t.elim0) fun q β => ?_).trans (by simp)
    rw [hB, hvan k hk']
    simp

end SharedLemmasB
