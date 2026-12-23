/-
Complex combinations of seam kernels and the terms they give.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeProduct
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.SeamTerm

/-!
# Complex combinations of seam kernels

A finite complex combination of kernels of the same degrees is a kernel, and its products are the
combinations of the products.  So a term of a contraction along a seam is evaluated from any
expansion of one dependence on seam fields in dependences with kernels, the coefficients depending
on the degrees of the fields.

## Main results

* `QuantisationTheory.BVBFV.exists_kernel_sum`
* `QuantisationTheory.BVBFV.seamTerm_eq_sum_left`, `QuantisationTheory.BVBFV.seamTerm_eq_sum_right`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n k : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {deg : Fin k → ℕ} {J : Type*}

/-- A combination of block homogeneous kernels, with the products computed by linearity. -/
theorem exists_kernel_sum (S : Finset J) (z : J → ℂ) (κ : J → SeamKernel G k)
    (hκ : ∀ j ∈ S, IsBlockHomogeneous G (κ j) deg) :
    ∃ κs : SeamKernel G k, IsBlockHomogeneous G κs deg ∧
      (∀ fs, kernelIntegrand G fs κs = fun x y w =>
        ∑ j ∈ S, z j * kernelIntegrand G fs (κ j) x y w) ∧
      ∀ μ x y w, kernelProduct G κs μ x y w = ∑ j ∈ S, z j * kernelProduct G (κ j) μ x y w ∧
        kernelProduct G μ κs x y w = ∑ j ∈ S, z j * kernelProduct G μ (κ j) x y w := by
  classical
  choose! a b hab hw using fun j (hj : j ∈ S) => (hκ j hj).exists_parts
  set as := fun y : Fin k → G.S => ∑ j ∈ S, ((z j).re • a j y + (-(z j).im) • b j y) with has
  set bs := fun y : Fin k → G.S => ∑ j ∈ S, ((z j).re • b j y + (z j).im • a j y) with hbs
  have hlin : ∀ (y : Fin k → G.S) (pre post : List (HomForm (PowerVector n k))) (N : ℕ)
      (w : Fin N → PowerVector n k),
      ((wedgeValue (pre ++ ⟨∑ r, deg r, as y⟩ :: post) w : ℝ) : ℂ) +
          Complex.I * (wedgeValue (pre ++ ⟨∑ r, deg r, bs y⟩ :: post) w : ℝ) =
        ∑ j ∈ S, z j *
          (((wedgeValue (pre ++ ⟨(κ j).1, (κ j).2.1 y⟩ :: post) w : ℝ) : ℂ) +
            Complex.I * (wedgeValue (pre ++ ⟨(κ j).1, (κ j).2.2 y⟩ :: post) w : ℝ)) := by
    intro y pre post N w
    simp only [has, hbs, _root_.BVBFV.wedgeValue_sum, wedgeValue_add, wedgeValue_smul]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← (hw j hj y pre post N w).1, ← (hw j hj y pre post N w).2]
    conv_rhs => rw [← Complex.re_add_im (z j)]
    ring_nf
    rw [Complex.I_sq]
    ring
  refine ⟨⟨∑ r, deg r, as, bs⟩, fun y c w => ⟨?_, ?_⟩,
    fun fs => funext fun x => funext fun y => funext fun w => hlin y (fs y) [] _ _,
    fun μ x y w => ⟨?_, ?_⟩⟩
  · simp only [has, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(hab j hj y c w).1, (hab j hj y c w).2]
    ring
  · simp only [hbs, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(hab j hj y c w).1, (hab j hj y c w).2]
    ring
  all_goals simp only [kernelProduct, kernelIntegrand, List.cons_append, List.nil_append]
  · have h₁ := hlin y [] [⟨μ.1, μ.2.1 y⟩] _ fun r => (w r).2
    have h₂ := hlin y [] [⟨μ.1, μ.2.2 y⟩] _ fun r => (w r).2
    simp only [List.nil_append] at h₁ h₂
    refine Eq.trans ?_ ((congrArg₂ (fun u v : ℂ => u + Complex.I * v) h₁ h₂).trans ?_)
    · ring
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
  · have h₁ := hlin y [⟨μ.1, μ.2.1 y⟩] [] _ fun r => (w r).2
    have h₂ := hlin y [⟨μ.1, μ.2.2 y⟩] [] _ fun r => (w r).2
    simp only [List.cons_append, List.nil_append] at h₁ h₂
    rw [h₁, h₂, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

variable {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁}
  {c₂ : ResidualBases gf₂} {ι : Type} {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
  {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
  {a : List (c₁.gaugeData.variables ι).Point} {b : List (c₂.gaugeData.variables ι).Point}
  {i : Fin k → ι} {K₁ K₂ : ℕ} {e₁ e₂ : ℤ}

/-- **A term from an expansion of the first dependence.** -/
theorem seamTerm_eq_sum_left (S : Finset J) (z : (Fin k → Fin (n + 1)) → J → ℂ)
    (κ : J → (Fin k → Fin (n + 1)) → SeamKernel G k)
    (hhom : ∀ j ∈ S, ∀ q, IsBlockHomogeneous G (κ j q) fun r => n - (q r : ℕ))
    (hint : ∀ j ∈ S, ∀ (q : Fin k → Fin (n + 1))
      (β : ∀ r, formsOn P₁ (Set.range G.seam₁) (q r : ℕ)),
      IsConfigurationIntegrable P.orientation G.seamOrientation
        (kernelIntegrand G (fun y => List.ofFn fun r =>
          seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β r).1) r y) (κ j q)))
    (hval : ∀ (q : Fin k → Fin (n + 1)) (β : ∀ r, formsOn P₁ (Set.range G.seam₁) (q r : ℕ)),
      (PowerSeries.coeff K₁
        (f₁ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a))).coeff e₁ =
        ∑ j ∈ S, z q j * configurationIntegral P.orientation G.seamOrientation
          (kernelIntegrand G (fun y => List.ofFn fun r =>
            seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β r).1) r y) (κ j q)))
    (μ : (Fin k → Fin (n + 1)) → SeamKernel G k)
    (hμ : ∀ q, IsSeamKernelA G f₂ b i q K₂ e₂ (μ q))
    (hF : ∀ j ∈ S, IsConfigurationIntegrable P.orientation G.seamOrientation fun x y w =>
      ∑ q, contractionSign n q ((c₁.gaugeData.variables ι).listDegree a) * interleavingSign n q *
        z q j * kernelProduct G (κ j q) (μ q) x y w) :
    seamTerm G f₁ f₂ a b i K₁ K₂ e₁ e₂ =
      ∑ j ∈ S, configurationIntegral P.orientation G.seamOrientation fun x y w =>
        ∑ q, contractionSign n q ((c₁.gaugeData.variables ι).listDegree a) * interleavingSign n q *
          z q j * kernelProduct G (κ j q) (μ q) x y w := by
  classical
  choose κs hκs hfs hprod using fun q =>
    exists_kernel_sum S (z q) (fun j => κ j q) fun j hj => hhom j hj q
  have hB : ∀ q, IsSeamKernelB G f₁ a i q K₁ e₁ (κs q) := by
    refine fun q => ⟨hκs q, fun β => ?_⟩
    have hz : ∀ j ∈ S, IsConfigurationIntegrable P.orientation G.seamOrientation fun x y w =>
        z q j * kernelIntegrand G (fun y => List.ofFn fun r =>
          seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β r).1) r y) (κ j q) x y w :=
      fun j hj => (hint j hj q β).mul_left (z q j)
    obtain ⟨h1, h2⟩ := configurationIntegral_finsetSum (oM := P.orientation)
      (oN := G.seamOrientation) S _ hz
    refine ⟨(hfs q _).symm ▸ h1, ?_⟩
    rw [hfs, h2, hval]
    exact Finset.sum_congr rfl fun j _ => (BVBFV.configurationIntegral_mul_left _ _ _ _).symm
  rw [seamTerm_eq hB hμ, ← (configurationIntegral_finsetSum S _ hF).2]
  refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
  simp only [signedKernelSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [(hprod q (μ q) x y w).1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **A term from an expansion of the second dependence.** -/
theorem seamTerm_eq_sum_right (S : Finset J) (z : (Fin k → Fin (n + 1)) → J → ℂ)
    (κ : J → (Fin k → Fin (n + 1)) → SeamKernel G k)
    (hhom : ∀ j ∈ S, ∀ q, IsBlockHomogeneous G (κ j q) fun r => (q r : ℕ))
    (hint : ∀ j ∈ S, ∀ (q : Fin k → Fin (n + 1))
      (β : ∀ r, formsOn P₂ (Set.range G.seam₂) (n - (q r : ℕ))),
      IsConfigurationIntegrable P.orientation G.seamOrientation
        (kernelIntegrand G (fun y => List.ofFn fun r =>
          seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (β r).1) r y) (κ j q)))
    (hval : ∀ (q : Fin k → Fin (n + 1)) (β : ∀ r, formsOn P₂ (Set.range G.seam₂) (n - (q r : ℕ))),
      (PowerSeries.coeff K₂
        (f₂ (List.ofFn (fun r => seamVariableA G (i r) (β r)) ++ b))).coeff e₂ =
        ∑ j ∈ S, z q j * configurationIntegral P.orientation G.seamOrientation
          (kernelIntegrand G (fun y => List.ofFn fun r =>
            seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (β r).1) r y) (κ j q)))
    (μ : (Fin k → Fin (n + 1)) → SeamKernel G k)
    (hμ : ∀ q, IsSeamKernelB G f₁ a i q K₁ e₁ (μ q))
    (hF : ∀ j ∈ S, IsConfigurationIntegrable P.orientation G.seamOrientation fun x y w =>
      ∑ q, contractionSign n q ((c₁.gaugeData.variables ι).listDegree a) * interleavingSign n q *
        z q j * kernelProduct G (μ q) (κ j q) x y w) :
    seamTerm G f₁ f₂ a b i K₁ K₂ e₁ e₂ =
      ∑ j ∈ S, configurationIntegral P.orientation G.seamOrientation fun x y w =>
        ∑ q, contractionSign n q ((c₁.gaugeData.variables ι).listDegree a) * interleavingSign n q *
          z q j * kernelProduct G (μ q) (κ j q) x y w := by
  classical
  choose κs hκs hfs hprod using fun q =>
    exists_kernel_sum S (z q) (fun j => κ j q) fun j hj => hhom j hj q
  have hA : ∀ q, IsSeamKernelA G f₂ b i q K₂ e₂ (κs q) := by
    refine fun q => ⟨hκs q, fun β => ?_⟩
    have hz : ∀ j ∈ S, IsConfigurationIntegrable P.orientation G.seamOrientation fun x y w =>
        z q j * kernelIntegrand G (fun y => List.ofFn fun r =>
          seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (β r).1) r y) (κ j q) x y w :=
      fun j hj => (hint j hj q β).mul_left (z q j)
    obtain ⟨h1, h2⟩ := configurationIntegral_finsetSum (oM := P.orientation)
      (oN := G.seamOrientation) S _ hz
    refine ⟨(hfs q _).symm ▸ h1, ?_⟩
    rw [hfs, h2, hval]
    exact Finset.sum_congr rfl fun j _ => (BVBFV.configurationIntegral_mul_left _ _ _ _).symm
  rw [seamTerm_eq hμ hA, ← (configurationIntegral_finsetSum S _ hF).2]
  refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
  simp only [signedKernelSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [(hprod q (μ q) x y w).2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end QuantisationTheory.BVBFV

end
