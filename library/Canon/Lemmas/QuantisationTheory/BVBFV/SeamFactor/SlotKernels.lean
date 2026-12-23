/-
Kernels of the seam with one slot added or integrated out.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.SeamForms
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.SlotProduct
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.KernelCombination

/-!
# Kernels with a slot added or integrated out

A form `χ` on the seam times a kernel on `k` points is a kernel on `k + 1` points, and a kernel
on `k + 1` points has a fibre integral against `χ` along one of them, a kernel on `k` points.
The two operations are adjoint for the products of kernels.

## Main definitions

* `QuantisationTheory.BVBFV.slotKernel`: the kernel with a slot added.

## Main results

* `QuantisationTheory.BVBFV.configurationIntegral_slotKernel`
* `QuantisationTheory.BVBFV.exists_fibreKernel`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Function Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n k p D : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}

/-- The kernel with the form `χ` at the `r`th point, on one point more. -/
def slotKernel (χ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ) (κ : SeamKernel G k)
    (r : Fin (k + 1)) : SeamKernel G (k + 1) :=
  ⟨p + κ.1, slotProductForm χ κ.2.1 r, slotProductForm χ κ.2.2 r⟩

/-- It is homogeneous, of degree `p` at the new point. -/
theorem isBlockHomogeneous_slotKernel (χ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ)
    {κ : SeamKernel G k} {deg : Fin (k + 1) → ℕ} {r : Fin (k + 1)}
    (hκ : IsBlockHomogeneous G κ fun j => deg (r.succAbove j)) (hr : deg r = p) :
    IsBlockHomogeneous G (slotKernel χ κ r) deg := by
  intro y c w
  have hkey : ∀ A : (Fin k → G.S) → PowerVector n k [⋀^Fin κ.1]→L[ℝ] ℝ,
      (∀ (y : Fin k → G.S) (c : Fin k → ℝ) (v : Fin κ.1 → PowerVector n k),
        A y (fun a j => c j • v a j) = (∏ j, c j ^ deg (r.succAbove j)) * A y v) →
      slotProductForm χ A r y (fun a j => c j • w a j) =
        (∏ j, c j ^ deg j) * slotProductForm χ A r y w := by
    intro A hA
    simp only [slotProductForm, wedgeForm_apply]
    show wedgeValue _ (⇑(blockScale (n := n) c) ∘ w) = _
    refine (_root_.BVBFV.wedgeValue_map_comp _ _ w).symm.trans ?_
    set χ₁ : HomForm (PowerVector n (k + 1)) := ⟨p, (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ
      from χ (y r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩
    set A₁ := (A (y ∘ r.succAbove)).compContinuousLinearMap (slotRest (n := n) r)
    have h1 : χ₁.2.compContinuousLinearMap (blockScale c) = c r ^ p • χ₁.2 := by
      refine (isBlockForm_proj r (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from χ (y r))
        c).trans ?_
      rw [Finset.prod_eq_single r (fun s _ hs => by simp [hs]) (by simp), Pi.single_eq_same]
    have h2 : A₁.compContinuousLinearMap (blockScale c) =
        (∏ j, c (r.succAbove j) ^ deg (r.succAbove j)) • A₁ :=
      ContinuousAlternatingMap.ext fun v => hA _ (c ∘ r.succAbove) fun a j => v a (r.succAbove j)
    show wedgeValue [(⟨p, χ₁.2.compContinuousLinearMap (blockScale c)⟩ : HomForm _),
      ⟨κ.1, A₁.compContinuousLinearMap (blockScale c)⟩] w = _
    rw [h1, h2]
    have e1 := wedgeValue_smul [] [(⟨κ.1, (∏ j, c (r.succAbove j) ^ deg (r.succAbove j)) • A₁⟩ :
      HomForm (PowerVector n (k + 1)))] (c r ^ p) χ₁.2 w
    have e2 := wedgeValue_smul [χ₁] [] (∏ j, c (r.succAbove j) ^ deg (r.succAbove j)) A₁ w
    simp only [List.nil_append, List.cons_append] at e1 e2
    rw [e1, e2, Fin.prod_univ_succAbove (fun j => c j ^ deg j) r, hr, mul_assoc]
    exact congrArg _ (congrArg _ (wedgeForm_apply _ w).symm)
  exact ⟨hkey _ fun y c v => (hκ y c v).1, hkey _ fun y c v => (hκ y c v).2⟩

/-- The two real parts of an integrable product with a kernel. -/
theorem isConfigurationIntegrable_parts {fs : (Fin k → G.S) → List (HomForm (PowerVector n k))}
    {κ : SeamKernel G k}
    (h : IsConfigurationIntegrable P.orientation G.seamOrientation (kernelIntegrand G fs κ)) :
    IsConfigurationIntegrable P.orientation G.seamOrientation (pairIntegrand fs κ.2.1) ∧
      IsConfigurationIntegrable P.orientation G.seamOrientation (pairIntegrand fs κ.2.2) := by
  refine ⟨⟨fun x y hx hy hxy => ?_, fun c e => ?_⟩, ⟨fun x y hx hy hxy => ?_, fun c e => ?_⟩⟩
  · obtain ⟨g, hg⟩ := h.1 x y hx hy hxy
    have hre : ∀ w, pairIntegrand fs κ.2.1 x y w = (((g w).re : ℝ) : ℂ) := fun w => by
      rw [← hg w]
      simp only [kernelIntegrand, pairIntegrand]
      simp
    first
      | exact ⟨(Complex.ofRealCLM.comp Complex.reCLM).compContinuousAlternatingMap g, hre⟩
      | exact ⟨(Complex.ofRealCLM.comp Complex.reCLM).toLinearMap.compAlternatingMap g, hre⟩
  · refine (h.2 c e).re.ofReal.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [configurationIntegrand, kernelIntegrand, pairIntegrand]
    rw [RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
    simp
  · obtain ⟨g, hg⟩ := h.1 x y hx hy hxy
    have him : ∀ w, pairIntegrand fs κ.2.2 x y w = (((g w).im : ℝ) : ℂ) := fun w => by
      rw [← hg w]
      simp only [kernelIntegrand, pairIntegrand]
      simp
    first
      | exact ⟨(Complex.ofRealCLM.comp Complex.imCLM).compContinuousAlternatingMap g, him⟩
      | exact ⟨(Complex.ofRealCLM.comp Complex.imCLM).toLinearMap.compAlternatingMap g, him⟩
  · refine (h.2 c e).im.ofReal.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [configurationIntegrand, kernelIntegrand, pairIntegrand]
    rw [RCLike.im_eq_complex_im, Complex.im_ofReal_mul]
    simp

/-- The integral of a product with a kernel, by its two parts. -/
theorem configurationIntegral_kernelIntegrand
    {fs : (Fin k → G.S) → List (HomForm (PowerVector n k))} {κ : SeamKernel G k}
    (h1 : IsConfigurationIntegrable P.orientation G.seamOrientation (pairIntegrand fs κ.2.1))
    (h2 : IsConfigurationIntegrable P.orientation G.seamOrientation (pairIntegrand fs κ.2.2)) :
    IsConfigurationIntegrable P.orientation G.seamOrientation (kernelIntegrand G fs κ) ∧
      configurationIntegral P.orientation G.seamOrientation (kernelIntegrand G fs κ) =
        configurationIntegral P.orientation G.seamOrientation (pairIntegrand fs κ.2.1) +
          Complex.I * configurationIntegral P.orientation G.seamOrientation
            (pairIntegrand fs κ.2.2) := by
  have h := configurationIntegral_combination (G := G) 1 Complex.I h1 h2
  simp only [one_mul] at h
  exact h

/-- **The integral against a kernel with a slot added.** -/
theorem configurationIntegral_slotKernel (hn : n ≠ 0) {q : Fin (k + 1) → ℕ} (r : Fin (k + 1))
    (θ : ∀ j, (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (q j)]→L[ℝ] ℝ)
    (hθ : IsSmoothForm (𝓡 n) (θ r))
    {χ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ} (hχ : IsSmoothForm (𝓡 n) χ)
    (hq : q r + p = n) {κ : SeamKernel G k}
    (hint : IsConfigurationIntegrable P.orientation G.seamOrientation
      (kernelIntegrand G (fun y => List.ofFn fun j => seamFactor G (θ (r.succAbove j)) j y) κ)) :
    IsConfigurationIntegrable P.orientation G.seamOrientation
        (kernelIntegrand G (fun y => List.ofFn fun j => seamFactor G (θ j) j y)
          (slotKernel χ κ r)) ∧
      configurationIntegral P.orientation G.seamOrientation
          (kernelIntegrand G (fun y => List.ofFn fun j => seamFactor G (θ j) j y)
            (slotKernel χ κ r)) =
        (-1 : ℂ) ^ (q r * (∑ j : Fin k, if r ≤ j.castSucc then q j.succ else 0) + n * κ.1 +
            k * n + r.1 * n) *
          ((Manifold.integral (𝓡 n) G.seamOrientation (wedgeForms (θ r) χ) : ℝ) : ℂ) *
          configurationIntegral P.orientation G.seamOrientation (kernelIntegrand G
            (fun y => List.ofFn fun j => seamFactor G (θ (r.succAbove j)) j y) κ) := by
  obtain ⟨hr, hi⟩ := isConfigurationIntegrable_parts hint
  obtain ⟨a1, a2⟩ := configurationIntegral_slotProduct hn r θ hθ hχ hq κ.2.1 hr
  obtain ⟨b1, b2⟩ := configurationIntegral_slotProduct hn r θ hθ hχ hq κ.2.2 hi
  obtain ⟨c1, c2⟩ := configurationIntegral_kernelIntegrand (G := G)
    (fs := fun y => List.ofFn fun j => seamFactor G (θ j) j y) (κ := slotKernel χ κ r) a1 b1
  refine ⟨c1, c2.trans ?_⟩
  rw [(configurationIntegral_kernelIntegrand hr hi).2]
  refine (congrArg₂ (fun u v : ℂ => u + Complex.I * v) a2 b2).trans ?_
  show _ = _ * (configurationIntegral P.orientation G.seamOrientation
      (pairIntegrand (tupleFactors fun j => θ (r.succAbove j)) κ.2.1) +
    Complex.I * configurationIntegral P.orientation G.seamOrientation
      (pairIntegrand (tupleFactors fun j => θ (r.succAbove j)) κ.2.2))
  ring

/-- The product of two kernels by the parts of the first. -/
theorem configurationIntegral_kernelProduct {κ μ : SeamKernel G k}
    (h1 : IsConfigurationIntegrable P.orientation G.seamOrientation
      (kernelIntegrand G (fun y => [⟨κ.1, κ.2.1 y⟩]) μ))
    (h2 : IsConfigurationIntegrable P.orientation G.seamOrientation
      (kernelIntegrand G (fun y => [⟨κ.1, κ.2.2 y⟩]) μ)) :
    IsConfigurationIntegrable P.orientation G.seamOrientation (kernelProduct G κ μ) ∧
      configurationIntegral P.orientation G.seamOrientation (kernelProduct G κ μ) =
        configurationIntegral P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => [⟨κ.1, κ.2.1 y⟩]) μ) +
          Complex.I * configurationIntegral P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => [⟨κ.1, κ.2.2 y⟩]) μ) := by
  have h := configurationIntegral_combination (G := G) 1 Complex.I h1 h2
  simp only [one_mul] at h
  exact h

/-- Products of kernels in the other order. -/
theorem kernelProduct_swap (κ μ : SeamKernel G k) (x : Fin 0 → P.M) (y : Fin k → G.S)
    (w : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) :
    kernelProduct G μ κ x y w = (-1 : ℂ) ^ (κ.1 * μ.1) * kernelProduct G κ μ x y w := by
  have hswap : ∀ (a : PowerVector n k [⋀^Fin μ.1]→L[ℝ] ℝ) (b : PowerVector n k [⋀^Fin κ.1]→L[ℝ] ℝ),
      wedgeValue [(⟨μ.1, a⟩ : HomForm (PowerVector n k)), ⟨κ.1, b⟩] (fun i => (w i).2) =
        (-1) ^ (κ.1 * μ.1) *
          wedgeValue [(⟨κ.1, b⟩ : HomForm (PowerVector n k)), ⟨μ.1, a⟩] fun i => (w i).2 := by
    intro a b
    have h := wedgeValue_move_right [] (⟨μ.1, a⟩ : HomForm (PowerVector n k)) [⟨κ.1, b⟩] []
      fun i => (w i).2
    simp only [List.nil_append, degreeSum, Nat.add_zero, List.cons_append] at h
    rw [h, Nat.mul_comm]
  simp only [kernelProduct, kernelIntegrand, List.cons_append, List.nil_append, hswap]
  push_cast
  ring

/-- A form with a slot added against a form on all points. -/
theorem pairIntegrand_slotProductForm {D₂ : ℕ}
    (χ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ)
    (a : (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (m : (Fin (k + 1) → G.S) → PowerVector n (k + 1) [⋀^Fin D₂]→L[ℝ] ℝ) (r : Fin (k + 1)) :
    pairIntegrand (M := P.M) (fun y => [⟨p + D, slotProductForm χ a r y⟩]) m = fun x y w =>
      (-1 : ℂ) ^ (p * D) * slotIntegrand χ m r (fun y => [⟨D, a y⟩]) x y w := by
  funext x y w
  simp only [pairIntegrand, slotProductForm, slotIntegrand, slotForms, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil]
  rw [← List.nil_append ((⟨p + D, _⟩ : HomForm (PowerVector n (k + 1))) :: _),
    wedgeValue_wedgeForm_block _ _ _ (by simp [degreeSum])]
  simp only [List.nil_append, List.cons_append]
  rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ?_
  have h := wedgeValue_move_right [] (⟨p, (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from
    χ (y r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩ :
      HomForm (PowerVector n (k + 1)))
    [⟨D, (a (y ∘ r.succAbove)).compContinuousLinearMap (slotRest r)⟩] [⟨D₂, m y⟩]
    fun i => (w i).2
  simp only [List.nil_append, List.cons_append, degreeSum, Nat.add_zero] at h
  exact h

/-- The product of a kernel with a slot added with a kernel on all points, by the real parts. -/
theorem kernelProduct_slotKernel (χ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ)
    (κ : SeamKernel G k) (μ : SeamKernel G (k + 1)) (r : Fin (k + 1)) (x : Fin 0 → P.M)
    (y : Fin (k + 1) → G.S)
    (w : Fin (0 * (n + 1) + (k + 1) * n) → ConfigurationVector n 0 (k + 1)) :
    kernelProduct G (slotKernel χ κ r) μ x y w = (-1 : ℂ) ^ (p * κ.1) *
      (slotIntegrand χ μ.2.1 r (fun y => [⟨κ.1, κ.2.1 y⟩]) x y w +
        Complex.I * slotIntegrand χ μ.2.2 r (fun y => [⟨κ.1, κ.2.1 y⟩]) x y w +
        Complex.I * (slotIntegrand χ μ.2.1 r (fun y => [⟨κ.1, κ.2.2 y⟩]) x y w +
          Complex.I * slotIntegrand χ μ.2.2 r (fun y => [⟨κ.1, κ.2.2 y⟩]) x y w)) := by
  show (pairIntegrand (M := P.M) (fun y => [⟨p + κ.1, slotProductForm χ κ.2.1 r y⟩]) μ.2.1 x y w +
      Complex.I * pairIntegrand (M := P.M) (fun y => [⟨p + κ.1, slotProductForm χ κ.2.1 r y⟩])
        μ.2.2 x y w) +
    Complex.I * (pairIntegrand (M := P.M) (fun y => [⟨p + κ.1, slotProductForm χ κ.2.2 r y⟩])
        μ.2.1 x y w +
      Complex.I * pairIntegrand (M := P.M) (fun y => [⟨p + κ.1, slotProductForm χ κ.2.2 r y⟩])
        μ.2.2 x y w) = _
  rw [pairIntegrand_slotProductForm, pairIntegrand_slotProductForm,
    pairIntegrand_slotProductForm, pairIntegrand_slotProductForm]
  ring

variable {deg : Fin (k + 1) → ℕ} {r : Fin (k + 1)}

/-- Forms at every point with one of them given, as a product. -/
theorem wedgeValue_slot_insertNth (hr : p = n - deg r)
    (χ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ)
    (θ : ∀ j, (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (n - deg (r.succAbove j))]→L[ℝ] ℝ)
    {D₂ : ℕ} (m : (Fin (k + 1) → G.S) → PowerVector n (k + 1) [⋀^Fin D₂]→L[ℝ] ℝ) :
    slotIntegrand (M := P.M) χ m r (tupleFactors θ) = fun x y w =>
      (-1 : ℂ) ^ (p * ∑ j : Fin k, if r ≤ j.castSucc then n - deg j.succ else 0) *
        pairIntegrand (tupleFactors (Fin.insertNth
          (α := fun j => (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (n - deg j)]→L[ℝ] ℝ) r
          (Manifold.LocalCohomology.castForm hr χ) θ)) m x y w := by
  funext x y w
  set Θ := Fin.insertNth (α := fun j => (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (n - deg j)]→L[ℝ] ℝ)
    r (Manifold.LocalCohomology.castForm hr χ) θ with hΘ
  set fs : Fin (k + 1) → HomForm (PowerVector n (k + 1)) := fun j => seamFactor G (Θ j) j y
  have hfr : fs r = ⟨p, (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from
      χ (y r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩ := by
    simp only [fs, seamFactor, hΘ, Fin.insertNth_apply_same]
    subst hr
    rfl
  have hfrest : List.ofFn (fs ∘ r.succAbove) =
      (tupleFactors θ (y ∘ r.succAbove)).map (·.comp (slotRest r)) := by
    rw [tupleFactors, List.map_ofFn]
    refine congrArg List.ofFn (funext fun j => ?_)
    simp only [fs, comp_apply, seamFactor, hΘ, Fin.insertNth_apply_succAbove]
    rfl
  simp only [slotIntegrand, pairIntegrand, slotForms]
  rw [show tupleFactors Θ y = List.ofFn fs from rfl,
    ← List.nil_append (List.ofFn fs), wedgeValue_ofFn_succAbove fs r [], List.nil_append,
    hfrest, hfr]
  push_cast
  rw [show (∑ j : Fin k, if r ≤ j.castSucc then (fs j.succ).1 else 0) =
    ∑ j : Fin k, if r ≤ j.castSucc then n - deg j.succ else 0 from rfl, ← mul_assoc, ← pow_add,
    Even.neg_one_pow ⟨_, rfl⟩, one_mul]

/-- The integral of a kernel against fields sees the fields alone. -/
theorem seamFactor_castForm {u u' : ℕ} (h : u = u')
    (θ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin u]→L[ℝ] ℝ) (j : Fin k) (y : Fin k → G.S) :
    seamFactor G (Manifold.LocalCohomology.castForm h θ) j y = seamFactor G θ j y := by
  subst h
  rfl

/-- A form of the same degree under another name is smooth. -/
theorem isSmoothForm_castForm {u u' : ℕ} (h : u = u')
    {θ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin u]→L[ℝ] ℝ}
    (hθ : Manifold.IsSmoothForm (𝓡 n) θ) :
    Manifold.IsSmoothForm (𝓡 n) (Manifold.LocalCohomology.castForm h θ) := by
  subst h
  exact hθ

/-- **Whole forms with one slot integrated out against a form.** -/
theorem exists_fibreKernel (μ : SeamKernel G (k + 1))
    {χ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ} (hχ : IsSmoothForm (𝓡 n) χ)
    (r : Fin (k + 1)) {D' : ℕ} (hD : p + μ.1 = D' + n)
    (hint : ∀ deg : Fin (k + 1) → ℕ, (∀ j, deg j ≤ n) → ∑ j, deg j = μ.1 →
      ∀ θ : ∀ j, (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (n - deg j)]→L[ℝ] ℝ,
      (∀ j, IsSmoothForm (𝓡 n) (θ j)) → IsConfigurationIntegrable P.orientation G.seamOrientation
        (kernelIntegrand G (fun y => List.ofFn fun j => seamFactor G (θ j) j y) μ)) :
    ∃ νr νi : (Fin k → G.S) → PowerVector n k [⋀^Fin D']→L[ℝ] ℝ,
      (∀ deg : Fin (k + 1) → ℕ, (∀ j, deg j ≤ n) → ∑ j, deg j = μ.1 →
        ∀ (hr : p = n - deg r)
        (θ : ∀ j, (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (n - deg (r.succAbove j))]→L[ℝ] ℝ),
        (∀ j, IsSmoothForm (𝓡 n) (θ j)) →
          IsConfigurationIntegrable P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun j => seamFactor G (θ j) j y) ⟨D', νr, νi⟩) ∧
          configurationIntegral P.orientation G.seamOrientation
              (kernelIntegrand G (fun y => List.ofFn fun j => seamFactor G (θ j) j y)
                ⟨D', νr, νi⟩) =
            (-1 : ℂ) ^ (p * ∑ j : Fin k, if r ≤ j.castSucc then n - deg j.succ else 0) *
              configurationIntegral P.orientation G.seamOrientation
                (kernelIntegrand G (fun y => List.ofFn fun j => seamFactor G (Fin.insertNth
                  (α := fun j => (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (n - deg j)]→L[ℝ] ℝ) r
                  (Manifold.LocalCohomology.castForm hr χ) θ j) j y) μ)) ∧
      ∀ κ : SeamKernel G k, κ.1 + D' = k * n →
        (∀ a ∈ [κ.2.1, κ.2.2], ∀ m ∈ [μ.2.1, μ.2.2],
          IsConfigurationIntegrable P.orientation G.seamOrientation
            (slotIntegrand χ m r fun y => [⟨κ.1, a y⟩])) →
        IsConfigurationIntegrable P.orientation G.seamOrientation
            (kernelProduct G (slotKernel χ κ r) μ) ∧
          IsConfigurationIntegrable P.orientation G.seamOrientation
            (kernelProduct G κ ⟨D', νr, νi⟩) ∧
          configurationIntegral P.orientation G.seamOrientation
              (kernelProduct G (slotKernel χ κ r) μ) =
            (-1 : ℂ) ^ (p * κ.1) *
              configurationIntegral P.orientation G.seamOrientation
                (kernelProduct G κ ⟨D', νr, νi⟩) := by
  obtain ⟨D₂, mr, mi⟩ := μ
  simp only at hD hint ⊢
  -- each real part has a fibre integral
  have hsm : ∀ m : (Fin (k + 1) → G.S) → PowerVector n (k + 1) [⋀^Fin D₂]→L[ℝ] ℝ,
      (∀ deg : Fin (k + 1) → ℕ, (∀ j, deg j ≤ n) → ∑ j, deg j = D₂ →
        ∀ θ : ∀ j, (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (n - deg j)]→L[ℝ] ℝ,
        (∀ j, IsSmoothForm (𝓡 n) (θ j)) → IsConfigurationIntegrable P.orientation G.seamOrientation
          (pairIntegrand (tupleFactors θ) m)) →
      ∃ ν : (Fin k → G.S) → PowerVector n k [⋀^Fin D']→L[ℝ] ℝ,
        ∀ F : (Fin k → G.S) → List (HomForm (PowerVector n k)),
        (∀ y, degreeSum (F y) + D' = 0 * (n + 1) + k * n) →
        IsConfigurationIntegrable P.orientation G.seamOrientation (slotIntegrand χ m r F) →
          IsConfigurationIntegrable P.orientation G.seamOrientation (pairIntegrand F ν) ∧
            configurationIntegral P.orientation G.seamOrientation (slotIntegrand χ m r F) =
              configurationIntegral P.orientation G.seamOrientation (pairIntegrand F ν) := by
    intro m hmi
    refine exists_slotFibre P.orientation G.seamOrientation χ m r hD fun q θ hθ hq => ?_
    by_cases hle : (∀ j, q j ≤ n) ∧ p ≤ n
    · obtain ⟨hle, hp⟩ := hle
      set deg : Fin (k + 1) → ℕ := Fin.insertNth (α := fun _ => ℕ) r (n - p) fun j => n - q j
        with hdeg
      have hr : p = n - deg r := by simp only [hdeg, Fin.insertNth_apply_same]; omega
      have hj : ∀ j, q j = n - deg (r.succAbove j) := fun j => by
        simp only [hdeg, Fin.insertNth_apply_succAbove]
        have := hle j
        omega
      have hdle : ∀ j, deg j ≤ n := fun j => by
        induction j using Fin.succAboveCases r with
        | x => simp [hdeg]
        | p j => simp [hdeg]
      have hdsum : ∑ j, deg j = D₂ := by
        rw [Fin.sum_univ_succAbove _ r]
        simp only [hdeg, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        have h : (∑ j, (n - q j)) + ∑ j, q j = k * n := by
          rw [← Finset.sum_add_distrib]
          simp [Nat.sub_add_cancel (hle _)]
        omega
      have hs : ∀ j, IsSmoothForm (𝓡 n) (Fin.insertNth
          (α := fun j => (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (n - deg j)]→L[ℝ] ℝ) r
          (Manifold.LocalCohomology.castForm hr χ)
          (fun j => Manifold.LocalCohomology.castForm (hj j) (θ j)) j) := fun j => by
        induction j using Fin.succAboveCases r with
        | x =>
          rw [Fin.insertNth_apply_same]
          exact isSmoothForm_castForm _ hχ
        | p j =>
          rw [Fin.insertNth_apply_succAbove]
          exact isSmoothForm_castForm _ (hθ j)
      have htuple : tupleFactors θ =
          tupleFactors fun j => Manifold.LocalCohomology.castForm (hj j) (θ j) :=
        funext fun y => congrArg List.ofFn (funext fun j => (seamFactor_castForm (hj j) _ j y).symm)
      rw [htuple, wedgeValue_slot_insertNth hr χ _ m]
      have hm := hmi deg hdle hdsum _ hs
      have h := (configurationIntegral_combination (G := G)
        ((-1 : ℂ) ^ (p * ∑ j : Fin k, if r ≤ j.castSucc then n - deg j.succ else 0)) 0 hm hm).1
      simp only [zero_mul, add_zero] at h
      exact h
    · suffices h0 : slotIntegrand (M := P.M) χ m r (tupleFactors θ) = fun _ _ _ => 0 by
        rw [h0]
        refine ⟨fun x y _ _ _ => ⟨0, fun _ => rfl⟩, fun c e => ?_⟩
        rw [show configurationIntegrand P.orientation G.seamOrientation _ c e = 0 from
          funext fun u => by simp [configurationIntegrand]]
        exact integrableOn_zero
      funext x y w
      simp only [slotIntegrand, slotForms, Complex.ofReal_eq_zero]
      rcases not_and_or.1 hle with hle | hle
      · push Not at hle
        obtain ⟨j, hj⟩ := hle
        refine _root_.BVBFV.wedgeValue_eq_zero_of_mem (q := q j) (List.mem_append_left _
          (List.mem_map.2 ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, ?_⟩)) _
        rw [ContinuousAlternatingMap.eq_zero_of_finrank_lt (by rw [finrank_euclideanSpace_fin]; exact hj) (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q j)]→L[ℝ] ℝ from θ j _)]
        rfl
      · refine _root_.BVBFV.wedgeValue_eq_zero_of_mem (q := p) (List.mem_append_right _
          (List.mem_cons.2 (Or.inl (congrArg (Sigma.mk p) ?_)))) _
        refine Eq.symm (ContinuousAlternatingMap.ext fun v => ?_)
        show (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from χ (y r)) (fun i => v i r) = 0
        exact DFunLike.congr_fun (ContinuousAlternatingMap.eq_zero_of_finrank_lt
          (by rw [finrank_euclideanSpace_fin]; exact not_le.1 hle)
          (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from χ (y r))) _
  obtain ⟨νr, hνr⟩ := hsm mr
    fun deg h h' θ hθ => (isConfigurationIntegrable_parts (hint deg h h' θ hθ)).1
  obtain ⟨νi, hνi⟩ := hsm mi
    fun deg h h' θ hθ => (isConfigurationIntegrable_parts (hint deg h h' θ hθ)).2
  refine ⟨νr, νi, fun deg hle hdeg hr θ hθ => ?_, fun κ hκd hcross => ?_⟩
  · have hcompl : ∀ j, n - deg j + deg j = n := fun j => Nat.sub_add_cancel (hle j)
    have hs : ∀ j, IsSmoothForm (𝓡 n) (Fin.insertNth
        (α := fun j => (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (n - deg j)]→L[ℝ] ℝ) r
        (Manifold.LocalCohomology.castForm hr χ) θ j) := fun j => by
      induction j using Fin.succAboveCases r with
      | x =>
        rw [Fin.insertNth_apply_same]
        exact isSmoothForm_castForm _ hχ
      | p j => rw [Fin.insertNth_apply_succAbove]; exact hθ j
    obtain ⟨hr1, hi1⟩ := isConfigurationIntegrable_parts (hint deg hle hdeg _ hs)
    set T := ∑ j : Fin k, if r ≤ j.castSucc then n - deg j.succ else 0
    have hdsum : ∀ y, degreeSum (tupleFactors θ y) + D' = 0 * (n + 1) + k * n := fun y => by
      rw [tupleFactors, List.ofFn_eq_map, degreeSum_map, ← List.ofFn_eq_map, List.sum_ofFn]
      have h : (∑ j, (n - deg (r.succAbove j))) + ∑ j, deg (r.succAbove j) = k * n := by
        rw [← Finset.sum_add_distrib]
        simp [hcompl]
      have := hcompl r
      rw [Fin.sum_univ_succAbove _ r] at hdeg
      omega
    have key : ∀ (m : (Fin (k + 1) → G.S) → PowerVector n (k + 1) [⋀^Fin D₂]→L[ℝ] ℝ)
        (ν' : (Fin k → G.S) → PowerVector n k [⋀^Fin D']→L[ℝ] ℝ),
        (∀ F : (Fin k → G.S) → List (HomForm (PowerVector n k)),
        (∀ y, degreeSum (F y) + D' = 0 * (n + 1) + k * n) →
        IsConfigurationIntegrable P.orientation G.seamOrientation (slotIntegrand χ m r F) →
          IsConfigurationIntegrable P.orientation G.seamOrientation (pairIntegrand F ν') ∧
            configurationIntegral P.orientation G.seamOrientation (slotIntegrand χ m r F) =
              configurationIntegral P.orientation G.seamOrientation (pairIntegrand F ν')) →
        IsConfigurationIntegrable P.orientation G.seamOrientation (pairIntegrand (tupleFactors
          (Fin.insertNth (α := fun j => (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (n - deg j)]→L[ℝ] ℝ)
            r (Manifold.LocalCohomology.castForm hr χ) θ)) m) →
        IsConfigurationIntegrable P.orientation G.seamOrientation
            (pairIntegrand (tupleFactors θ) ν') ∧
          configurationIntegral P.orientation G.seamOrientation
              (pairIntegrand (tupleFactors θ) ν') =
            (-1 : ℂ) ^ (p * T) * configurationIntegral P.orientation G.seamOrientation
              (pairIntegrand (tupleFactors (Fin.insertNth
                (α := fun j => (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (n - deg j)]→L[ℝ] ℝ)
                r (Manifold.LocalCohomology.castForm hr χ) θ)) m) := by
      intro m ν' hν' hm
      have hslot : IsConfigurationIntegrable P.orientation G.seamOrientation
          (slotIntegrand χ m r (tupleFactors θ)) := by
        rw [wedgeValue_slot_insertNth hr χ θ m]
        have h := (configurationIntegral_combination (G := G) ((-1 : ℂ) ^ (p * T)) 0 hm hm).1
        simp only [zero_mul, add_zero] at h
        exact h
      obtain ⟨h1, h2⟩ := hν' (tupleFactors θ) hdsum hslot
      refine ⟨h1, h2.symm.trans ?_⟩
      rw [wedgeValue_slot_insertNth hr χ θ m, configurationIntegral_mul_left]
    obtain ⟨a1, a2⟩ := key mr νr hνr hr1
    obtain ⟨b1, b2⟩ := key mi νi hνi hi1
    obtain ⟨c1, c2⟩ := configurationIntegral_kernelIntegrand (G := G)
      (fs := fun y => List.ofFn fun j => seamFactor G (θ j) j y) (κ := ⟨D', νr, νi⟩) a1 b1
    refine ⟨c1, c2.trans ?_⟩
    rw [(configurationIntegral_kernelIntegrand hr1 hi1).2, mul_add, ← mul_assoc,
      mul_comm _ Complex.I, mul_assoc]
    exact congrArg₂ (fun u v : ℂ => u + Complex.I * v) a2 b2
  · obtain ⟨Dκ, ar, ai⟩ := κ
    simp only at hκd hcross
    have key : ∀ (a : (Fin k → G.S) → PowerVector n k [⋀^Fin Dκ]→L[ℝ] ℝ)
        (m : (Fin (k + 1) → G.S) → PowerVector n (k + 1) [⋀^Fin D₂]→L[ℝ] ℝ)
        (ν' : (Fin k → G.S) → PowerVector n k [⋀^Fin D']→L[ℝ] ℝ),
        (∀ F : (Fin k → G.S) → List (HomForm (PowerVector n k)),
        (∀ y, degreeSum (F y) + D' = 0 * (n + 1) + k * n) →
        IsConfigurationIntegrable P.orientation G.seamOrientation (slotIntegrand χ m r F) →
          IsConfigurationIntegrable P.orientation G.seamOrientation (pairIntegrand F ν') ∧
            configurationIntegral P.orientation G.seamOrientation (slotIntegrand χ m r F) =
              configurationIntegral P.orientation G.seamOrientation (pairIntegrand F ν')) →
        IsConfigurationIntegrable P.orientation G.seamOrientation
          (slotIntegrand χ m r fun y => [⟨Dκ, a y⟩]) →
        (IsConfigurationIntegrable P.orientation G.seamOrientation
            (pairIntegrand (fun y => [⟨p + Dκ, slotProductForm χ a r y⟩]) m) ∧
          IsConfigurationIntegrable P.orientation G.seamOrientation
            (pairIntegrand (fun y => [⟨Dκ, a y⟩]) ν')) ∧
          configurationIntegral P.orientation G.seamOrientation
              (pairIntegrand (fun y => [⟨p + Dκ, slotProductForm χ a r y⟩]) m) =
            (-1 : ℂ) ^ (p * Dκ) * configurationIntegral P.orientation G.seamOrientation
              (pairIntegrand (fun y => [⟨Dκ, a y⟩]) ν') := by
      intro a m ν' hν' hslot
      obtain ⟨h1, h2⟩ := hν' (fun y => [⟨Dκ, a y⟩]) (fun y => by
        simp only [degreeSum, Nat.add_zero]
        simpa using hκd) hslot
      rw [pairIntegrand_slotProductForm]
      refine ⟨⟨?_, h1⟩, ?_⟩
      · have h := (configurationIntegral_combination (G := G)
          ((-1 : ℂ) ^ (p * Dκ)) 0 hslot hslot).1
        simp only [zero_mul, add_zero] at h
        exact h
      · rw [configurationIntegral_mul_left, h2]
    obtain ⟨⟨a1, a2⟩, a3⟩ := key ar mr νr hνr (hcross _ (by simp) _ (by simp))
    obtain ⟨⟨b1, b2⟩, b3⟩ := key ar mi νi hνi (hcross _ (by simp) _ (by simp))
    obtain ⟨⟨c1, c2⟩, c3⟩ := key ai mr νr hνr (hcross _ (by simp) _ (by simp))
    obtain ⟨⟨d1, d2⟩, d3⟩ := key ai mi νi hνi (hcross _ (by simp) _ (by simp))
    obtain ⟨e1, e1'⟩ := configurationIntegral_kernelIntegrand (G := G)
      (fs := fun y => [⟨p + Dκ, slotProductForm χ ar r y⟩]) (κ := ⟨D₂, mr, mi⟩) a1 b1
    obtain ⟨e2, e2'⟩ := configurationIntegral_kernelIntegrand (G := G)
      (fs := fun y => [⟨p + Dκ, slotProductForm χ ai r y⟩]) (κ := ⟨D₂, mr, mi⟩) c1 d1
    obtain ⟨f1, f1'⟩ := configurationIntegral_kernelIntegrand (G := G)
      (fs := fun y => [⟨Dκ, ar y⟩]) (κ := ⟨D', νr, νi⟩) a2 b2
    obtain ⟨f2, f2'⟩ := configurationIntegral_kernelIntegrand (G := G)
      (fs := fun y => [⟨Dκ, ai y⟩]) (κ := ⟨D', νr, νi⟩) c2 d2
    obtain ⟨g1, g1'⟩ := configurationIntegral_kernelProduct (G := G)
      (κ := slotKernel χ ⟨Dκ, ar, ai⟩ r) (μ := ⟨D₂, mr, mi⟩) e1 e2
    obtain ⟨g2, g2'⟩ := configurationIntegral_kernelProduct (G := G)
      (κ := ⟨Dκ, ar, ai⟩) (μ := ⟨D', νr, νi⟩) f1 f2
    refine ⟨g1, g2, ?_⟩
    simp only [slotKernel] at g1' ⊢
    rw [g1', g2', e1', e2', f1', f2', a3, b3, c3, d3]
    ring

end QuantisationTheory.BVBFV

end
