/-
Kernels on a seam made of fibre integrals over the points of the glued boundary.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.SeamTails
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.SeparatedTerms
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.FullKernels

/-!
# Kernels of fibre integrals

A form on configurations of points of the seam and of the glued boundary, wedged with fields at
the latter points and integrated over these, gives kernels on the seam: its parts of given
degrees.  The integral of two such kernels summed over all degrees is a function of the degrees of
the fields times the integral of the product of all the forms.

## Main definitions

* `QuantisationTheory.BVBFV.GluedRegular.tailKernel`: these kernels.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.configurationIntegral_tailKernel`
* `QuantisationTheory.BVBFV.GluedRegular.sum_kernelProduct_tailKernel`
* `QuantisationTheory.BVBFV.GluedRegular.exists_integral_tailPair`

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k m m₁ m₂ D D₁ D₂ : ℕ}

/-- The degree on `k` points of a form of degree `D` integrated over `m` points carrying fields of
total degree `Q`, and a degree above all if there is none. -/
def tailDegree (n k m D Q : ℕ) : ℕ :=
  if m * n ≤ Q + D then Q + D - m * n else k * n + 1

/-- A degree that is not above all is that of the fibre integral. -/
theorem tailDegree_spec {Q r : ℕ} (h : tailDegree n k m D Q = r) (hr : r ≤ k * n) :
    Q + D = r + m * n := by
  unfold tailDegree at h
  split_ifs at h with h' <;> omega

variable {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- The zero integrand on tuples of seam points is integrable. -/
private theorem integrable_zero_seam :
    IsConfigurationIntegrable P.orientation G.seamOrientation
      (fun (_ : Fin 0 → P.M) (_ : Fin k → G.S) _ => (0 : ℂ)) := by
  have h0 : ∀ c e, configurationIntegrand P.orientation G.seamOrientation
      (fun (_ : Fin 0 → P.M) (_ : Fin k → G.S) _ => (0 : ℂ)) c e = fun _ => 0 :=
    fun c e => funext fun v => by simp [configurationIntegrand]
  simp [IsConfigurationIntegrable, h0]
  first
    | exact fun _ _ => ⟨0, fun _ => rfl⟩
    | exact fun _ _ => ⟨0, rfl⟩
    | (simp [Supplements.IsConfigurationForm]; done)
    | (unfold Supplements.IsConfigurationForm; intros; refine ⟨0, ?_⟩; intros; simp; done)

/-- The part of degrees `deg` of the fibre integral of a form and fields. -/
def tailKernel (δ : (Fin (k + m) → G.S ⊕ P.N) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ)
    {q : Fin m → ℕ} (α : ∀ a, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ)
    (deg : Fin k → ℕ) : SeamKernel G k :=
  ⟨tailDegree n k m D (∑ a, q a), fun y => blockPart deg
    (seamTails G.seamOrientation P.boundaryOrientation δ α
      (tailDegree n k m D (∑ a, q a)) y), 0⟩

variable {δ : (Fin (k + m) → G.S ⊕ P.N) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ}
  {q : Fin m → ℕ} {α : ∀ a, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ}

/-- The kernel is homogeneous in the blocks. -/
theorem isBlockHomogeneous_tailKernel (deg : Fin k → ℕ) :
    IsBlockHomogeneous G (tailKernel G δ α deg) deg := fun _ c w =>
  ⟨blockPart_scale deg _ c w, show (0 : ℝ) = _ * (0 : ℝ) from (mul_zero _).symm⟩

/-- **Seam fields against the kernel give the integral with all fields.** -/
theorem configurationIntegral_tailKernel (hδ : IsLogForm δ)
    (hα : ∀ a, Manifold.IsSmoothForm (𝓡 n) (α a)) {u deg : Fin k → ℕ}
    (h : ∀ r, u r + deg r = n)
    {θ : ∀ r, (z : G.S) → TangentSpace (𝓡 n) z [⋀^Fin (u r)]→L[ℝ] ℝ}
    (hθ : ∀ r, Manifold.IsSmoothForm (𝓡 n) (θ r)) :
    IsConfigurationIntegrable P.orientation G.seamOrientation
        (kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y)
          (tailKernel G δ α deg)) ∧
      formIntegral (G.seamOrientation.sum P.boundaryOrientation) δ (fun y =>
          List.ofFn (fun a => ⟨u a, pointForm (Fin.castAdd m a) (seamHead (θ a)) y⟩) ++
          List.ofFn fun a => ⟨q a, pointForm (Fin.natAdd k a) (boundaryTail (α a)) y⟩) =
        (-1) ^ (((∑ a, u a) + ∑ a, q a) * D) * (frameConstant n k 0 m : ℂ) *
          configurationIntegral P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y)
              (tailKernel G δ α deg)) := by
  set r := tailDegree n k m D (∑ a, q a) with hrdef
  have hker : kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y)
      (tailKernel G δ α deg) = tupleIntegrand θ
        (seamTails G.seamOrientation P.boundaryOrientation δ α r) := by
    funext x y w
    simp only [kernelIntegrand, tailKernel, Pi.zero_apply]
    rw [_root_.BVBFV.wedgeValue_eq_zero_of_mem (q := r)
      (l := _ ++ [(⟨r, 0⟩ : HomForm (PowerVector n k))]) (by simp), Complex.ofReal_zero, mul_zero,
      add_zero]
    exact congrArg Complex.ofReal (wedgeValue_front_blockPart h (fun j => θ j (y j)) _ _)
  rw [hker]
  by_cases hr : (∑ a, u a) + r = k * n
  · exact configurationIntegral_seamHeads P.orientation hδ hα hθ hr
  have hzero : tupleIntegrand θ (seamTails G.seamOrientation P.boundaryOrientation δ α r) =
      fun (_ : Fin 0 → P.M) _ _ => (0 : ℂ) := by
    funext x y w
    refine Complex.ofReal_eq_zero.2 (wedgeValue_of_degreeSum_ne (fun hd => hr ?_) _)
    simpa [degreeSum_append, tupleFactors, List.ofFn_eq_map, degreeSum_map_mk, ← List.sum_ofFn,
      degreeSum] using hd
  rw [hzero]
  refine ⟨integrable_zero_seam G, ?_⟩
  · have hu : (∑ a, u a) ≤ k * n :=
      (Finset.sum_le_sum fun a _ => h a ▸ Nat.le_add_right _ _).trans (by simp)
    rw [formIntegral_eq_zero δ fun y hd => hr ?_]
    · simp [configurationIntegral, configurationIntegrand]
    · have e : (∑ a, u a) + (∑ a, q a) + D = k * n + m * n := by
        rw [← Nat.add_mul]
        simpa [degreeSum_append, List.ofFn_eq_map, degreeSum_map_mk, ← List.sum_ofFn,
          add_comm, add_left_comm] using hd
      rw [hrdef, tailDegree, if_pos (by omega)]
      omega

variable {δ₁ : (Fin (k + m₁) → G.S ⊕ P.N) → PowerVector n (k + m₁) [⋀^Fin D₁]→L[ℝ] ℝ}
  {δ₂ : (Fin (k + m₂) → G.S ⊕ P.N) → PowerVector n (k + m₂) [⋀^Fin D₂]→L[ℝ] ℝ}

/-- The product of two fibre integrals, as an integrand on tuples of seam points. -/
def tailPair (δ₁ : (Fin (k + m₁) → G.S ⊕ P.N) → PowerVector n (k + m₁) [⋀^Fin D₁]→L[ℝ] ℝ)
    (δ₂ : (Fin (k + m₂) → G.S ⊕ P.N) → PowerVector n (k + m₂) [⋀^Fin D₂]→L[ℝ] ℝ)
    {q₁ : Fin m₁ → ℕ} (α₁ : ∀ a, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (q₁ a)]→L[ℝ] ℝ)
    {q₂ : Fin m₂ → ℕ} (α₂ : ∀ a, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (q₂ a)]→L[ℝ] ℝ) :
    (Fin 0 → P.M) → (Fin k → G.S) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun _ y w =>
  (wedgeValue [⟨tailDegree n k m₁ D₁ (∑ a, q₁ a),
      seamTails G.seamOrientation P.boundaryOrientation δ₁ α₁ _ y⟩,
    ⟨tailDegree n k m₂ D₂ (∑ a, q₂ a),
      seamTails G.seamOrientation P.boundaryOrientation δ₂ α₂ _ y⟩] (fun a => (w a).2) : ℂ)

variable {q₁ : Fin m₁ → ℕ} {α₁ : ∀ a, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (q₁ a)]→L[ℝ] ℝ}
  {q₂ : Fin m₂ → ℕ} {α₂ : ∀ a, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (q₂ a)]→L[ℝ] ℝ}

/-- **The signed sum of the products of the parts is the product of the fibre integrals.** -/
theorem sum_kernelProduct_tailKernel (z : (Fin k → Fin (n + 1)) → ℂ) (z₀ : ℂ)
    (hz : ∀ p : Fin k → Fin (n + 1), ∑ j, (n - (p j : ℕ)) =
      tailDegree n k m₁ D₁ (∑ a, q₁ a) → z p = z₀)
    (x : Fin 0 → P.M) (y : Fin k → G.S)
    (w : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) :
    ∑ p, z p * kernelProduct G (tailKernel G δ₁ α₁ fun j => n - (p j : ℕ))
        (tailKernel G δ₂ α₂ fun j => (p j : ℕ)) x y w =
      z₀ * tailPair G δ₁ δ₂ α₁ α₂ x y w := by
  set r₁ := tailDegree n k m₁ D₁ (∑ a, q₁ a)
  set r₂ := tailDegree n k m₂ D₂ (∑ a, q₂ a)
  set a := seamTails G.seamOrientation P.boundaryOrientation δ₁ α₁ r₁ y
  set b := seamTails G.seamOrientation P.boundaryOrientation δ₂ α₂ r₂ y
  set W : (Fin k → Fin (n + 1)) → ℂ := fun p => (wedgeValue
    [(⟨r₁, blockPart (fun j => n - (p j : ℕ)) a⟩ : HomForm (PowerVector n k)),
      ⟨r₂, blockPart (fun j => (p j : ℕ)) b⟩] (fun a => (w a).2) : ℂ)
  have hW : ∀ p, kernelProduct G (tailKernel G δ₁ α₁ fun j => n - (p j : ℕ))
      (tailKernel G δ₂ α₂ fun j => (p j : ℕ)) x y w = W p := fun p => by
    simp only [kernelProduct, kernelIntegrand, tailKernel, Pi.zero_apply, List.cons_append,
      List.nil_append, W]
    rw [_root_.BVBFV.wedgeValue_eq_zero_of_mem (q := r₂) (l := [_, ⟨r₂, 0⟩]) (by simp),
      _root_.BVBFV.wedgeValue_eq_zero_of_mem (q := r₁) (l := [⟨r₁, 0⟩, _]) (by simp),
      _root_.BVBFV.wedgeValue_eq_zero_of_mem (q := r₁) (l := [⟨r₁, 0⟩, _]) (by simp)]
    simp [a, b, r₁, r₂]
  have hterm : ∀ p, z p * W p = z₀ * W p := fun p => by
    by_cases hp : ∑ j, (n - (p j : ℕ)) = r₁
    · rw [hz p hp]
    · have h0 : W p = 0 := by
        simp only [W, blockPart_eq_zero_of_sum_ne (Ne.symm hp)]
        rw [_root_.BVBFV.wedgeValue_eq_zero_of_mem (q := r₁) (by simp)]
        simp
      simp [h0]
  simp only [hW, hterm, ← Finset.mul_sum]
  refine congrArg (z₀ * ·) ?_
  simp only [W]
  rw [← Complex.ofReal_sum]
  exact congrArg Complex.ofReal (wedgeValue_pair_blockPart a b _)

variable (n k m₁ m₂ D₁ D₂) in
/-- **The integral of the product of two fibre integrals.** -/
theorem exists_integral_tailPair (hn : 1 ≤ n) :
    ∃ g : ℕ → ℕ → ℂ, ∀ (δ₁ : (Fin (k + m₁) → G.S ⊕ P.N) →
          PowerVector n (k + m₁) [⋀^Fin D₁]→L[ℝ] ℝ)
        (δ₂ : (Fin (k + m₂) → G.S ⊕ P.N) → PowerVector n (k + m₂) [⋀^Fin D₂]→L[ℝ] ℝ),
      IsLogForm δ₁ → (∀ y, δ₁ y ≠ 0 → ∀ r, (y (Fin.castAdd m₁ r)).isLeft = true) → IsLogForm δ₂ →
      ∀ (q₁ : Fin m₁ → ℕ) (α₁ : ∀ a, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (q₁ a)]→L[ℝ] ℝ)
        (q₂ : Fin m₂ → ℕ) (α₂ : ∀ a, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (q₂ a)]→L[ℝ] ℝ),
      (∀ a, Manifold.IsSmoothForm (𝓡 n) (α₁ a)) → (∀ a, Manifold.IsSmoothForm (𝓡 n) (α₂ a)) →
      IsConfigurationIntegrable P.orientation G.seamOrientation (tailPair G δ₁ δ₂ α₁ α₂) ∧
        configurationIntegral P.orientation G.seamOrientation (tailPair G δ₁ δ₂ α₁ α₂) =
          g (∑ a, q₁ a) (∑ a, q₂ a) * configurationIntegral (emptyOrientation n)
            (G.seamOrientation.sum P.boundaryOrientation) (fun (_ : Fin 0 → Empty) y w =>
              (wedgeValue (evalForms (productForms δ₁ δ₂ (fun a => boundaryTail (α₁ a))
                fun a => boundaryTail (α₂ a)) y) (fun a => (w a).2) : ℂ)) := by
  classical
  refine ⟨fun Q₁ Q₂ => if tailDegree n k m₁ D₁ Q₁ + tailDegree n k m₂ D₂ Q₂ = k * n then
      (-1) ^ ((tailDegree n k m₁ D₁ Q₁ + m₁ * n) * tailDegree n k m₂ D₂ Q₂ +
          tailDegree n k m₁ D₁ Q₁ * tailDegree n k m₂ D₂ Q₂) *
        ((frameConstant n (k + m₁) 0 m₂ : ℂ) * (frameConstant n k 0 m₁ : ℂ))⁻¹ else 0,
    fun δ₁ δ₂ h₁ hs₁ h₂ q₁ α₁ q₂ α₂ hα₁ hα₂ => ?_⟩
  by_cases hr : tailDegree n k m₁ D₁ (∑ a, q₁ a) + tailDegree n k m₂ D₂ (∑ a, q₂ a) = k * n
  · simp only [if_pos hr]
    exact configurationIntegral_seamTails_pair P.orientation hn h₁ hs₁ h₂ hα₁ hα₂ hr
      (tailDegree_spec rfl (by omega))
  have hzero : tailPair G δ₁ δ₂ α₁ α₂ = fun _ _ _ => (0 : ℂ) := by
    funext x y w
    exact Complex.ofReal_eq_zero.2
      (wedgeValue_of_degreeSum_ne (by simpa [degreeSum] using hr) _)
  simp only [if_neg hr, zero_mul]
  rw [hzero]
  exact ⟨integrable_zero_seam G, by simp [configurationIntegral, configurationIntegrand]⟩

end QuantisationTheory.BVBFV.GluedRegular

end
