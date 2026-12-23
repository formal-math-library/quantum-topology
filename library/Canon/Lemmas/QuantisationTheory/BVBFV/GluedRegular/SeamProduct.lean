/-
The product of two fibre integrals over the first points as one integral.
-/
import Canon.Lemmas.FieldTheory.BVBFV.State.BlockWedge
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.FibreHead
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.SeamSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.WedgeTools
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.HeadIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.TermProduct

/-!
# Two forms sharing their first points

Two forms with logarithmic corners, each wedged with forms at its last points, are integrated over
these points.  The product of the two fibre integrals is integrable on the tuples of the first
points, and its integral is a constant times the integral of the product of all forms on the
configurations of the first points and both sets of last points.

## Main definitions

* `QuantisationTheory.BVBFV.GluedRegular.tailForms`: a form after forms at the last points.
* `QuantisationTheory.BVBFV.GluedRegular.tailFibre`: the fibre integral over the last points.
* `QuantisationTheory.BVBFV.GluedRegular.productForms`: the factors on all the points.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.configurationIntegral_headForms`
* `QuantisationTheory.BVBFV.GluedRegular.configurationIntegral_tailFibre_pair`

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV
open _root_.BVBFV (HomForm wedgeValue wedgeForm degreeSum PowerVector ConfigurationVector
  IsConfigurationIntegrable configurationIntegral)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k l m m₁ m₂ D D₁ D₂ : ℕ}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- A list of forms on configurations. -/
abbrev FormList (n m : ℕ) (N : Type) : Type :=
  List (Σ d : ℕ, (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ)

/-- The values of a list of forms. -/
def evalForms (L : FormList n m N) (y : Fin m → N) : List (HomForm (PowerVector n m)) :=
  L.map fun f => ⟨f.1, f.2 y⟩

/-- The forms at some of the points. -/
def pullForms (φ : Fin k → Fin l) (L : FormList n k N) : FormList n l N :=
  L.map fun f => ⟨f.1, pointsPullback φ f.2⟩

/-- Forms at the last points, then a form. -/
def tailForms (δ : (Fin (k + m) → N) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ) {q : Fin m → ℕ}
    (α : ∀ a, (x : N) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ) : FormList n (k + m) N :=
  List.ofFn (fun a => ⟨q a, pointForm (Fin.natAdd k a) (α a)⟩) ++ [⟨D, δ⟩]

/-- The total degree of forms at the last points and a form. -/
theorem sum_degree_tailForms (δ : (Fin (k + m) → N) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ)
    {q : Fin m → ℕ} (α : ∀ a, (x : N) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ) :
    ((tailForms δ α).map fun f => f.1).sum = (∑ a, q a) + D := by
  simp [tailForms, Function.comp_def, List.sum_ofFn]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- The total degree of the values of a list of forms. -/
theorem degreeSum_evalForms (L : FormList n m N) (y : Fin m → N) :
    degreeSum (evalForms L y) = (L.map fun f => f.1).sum :=
  _root_.BVBFV.degreeSum_map_mk L _ _

variable [IsManifold (𝓡 n) ∞ N]

/-- Forms at some of the points of forms with logarithmic corners have them. -/
theorem isLogForm_of_mem_pullForms {φ : Fin k → Fin l} (hφ : Injective φ) {L : FormList n k N}
    (hL : ∀ f ∈ L, IsLogForm f.2) : ∀ f ∈ pullForms φ L, IsLogForm f.2 := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  exact (hL g hg).pointsPullback hφ

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}

/-- Smooth forms at the last points and a form with logarithmic corners. -/
theorem isLogForm_of_mem_tailForms {δ : (Fin (k + m) → N) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ}
    (hδ : IsLogForm δ) {q : Fin m → ℕ}
    {α : ∀ a, (x : N) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ}
    (hα : ∀ a, Manifold.IsSmoothForm (𝓡 n) (α a)) : ∀ f ∈ tailForms δ α, IsLogForm f.2 := by
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hf
    exact isLogForm_pointForm _ (hα a)
  · obtain rfl := List.mem_singleton.1 hf
    exact hδ

/-- Products of forms with logarithmic corners are integrable. -/
theorem isConfigurationIntegrable_evalForms {L : FormList n m N} (hL : ∀ f ∈ L, IsLogForm f.2) :
    IsConfigurationIntegrable (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y w =>
      (wedgeValue (evalForms L y) (fun r => (w r).2) : ℂ) := by
  have h := isConfigurationIntegrable_of_isLogForm oN
    (isLogForm_wedgeForm L hL (0 * (n + 1) + m * n))
  simpa only [_root_.BVBFV.wedgeForm_apply, evalForms] using h

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- A product with forms at some of the points, read on all of them. -/
theorem headIntegrand_selectForms (φ : Fin l → Fin (k + m)) (F : FormList n k N)
    (L : FormList n l N) :
    headIntegrand (selectForms φ (evalForms L)) (evalForms F) = fun (_ : Fin 0 → Empty) y w =>
      (wedgeValue (evalForms (pullForms (Fin.castAdd m) F ++ pullForms φ L) y)
        (fun r => (w r).2) : ℂ) := by
  funext x y w
  simp only [headIntegrand, selectForms, evalForms, pullForms, List.map_append, List.map_map]
  refine congrArg Complex.ofReal ?_
  rw [show (fun r => (w r).2) =
    ⇑(ContinuousLinearMap.snd ℝ (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))
      (PowerVector n (k + m))) ∘ w from rfl, ← _root_.BVBFV.wedgeValue_map_comp, List.map_append,
    List.map_map, List.map_map]
  rfl

/-- The fibre integral of forms at the last points and a form. -/
def tailFibre (oN : Manifold.Orientation (𝓡 n) N)
    (δ : (Fin (k + m) → N) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ) {q : Fin m → ℕ}
    (α : ∀ a, (x : N) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ) (r : ℕ) :
    (Fin k → N) → PowerVector n k [⋀^Fin r]→L[ℝ] ℝ :=
  fibreForm (emptyOrientation n) oN (selectForms id (evalForms (tailForms δ α))) r

/-- Forms at the last points and a form with logarithmic corners are integrable against smooth
forms at the first. -/
theorem isConfigurationIntegrable_frontIntegrand_selectForms {φ : Fin l → Fin (k + m)}
    (hφ : Injective φ) {L : FormList n l N} (hL : ∀ f ∈ L, IsLogForm f.2) (u : Fin k → ℕ)
    (θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (u r)]→L[ℝ] ℝ)
    (hθ : ∀ r, Manifold.IsSmoothForm (𝓡 n) (θ r)) :
    IsConfigurationIntegrable (emptyOrientation n) oN
      (frontIntegrand (selectForms φ (evalForms L)) θ) := by
  rw [frontIntegrand_eq_headIntegrand, show tupleFactors θ =
    evalForms (List.ofFn fun r => ⟨u r, pointForm r (θ r)⟩) from funext fun y => by
      simp only [tupleFactors, evalForms, List.map_ofFn]
      rfl, headIntegrand_selectForms]
  refine isConfigurationIntegrable_evalForms fun f hf => ?_
  rcases List.mem_append.1 hf with hf | hf
  · refine isLogForm_of_mem_pullForms (Fin.castAdd_injective k m) (fun g hg => ?_) f hf
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hg
    exact isLogForm_pointForm _ (hθ r)
  · exact isLogForm_of_mem_pullForms hφ hL f hf

/-- **Smooth forms at the first points against the fibre integral.** -/
theorem configurationIntegral_headForms
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
    (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    {δ : (Fin (k + m) → N) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ} (hδ : IsLogForm δ)
    {q : Fin m → ℕ} {α : ∀ a, (x : N) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ}
    (hα : ∀ a, Manifold.IsSmoothForm (𝓡 n) (α a)) {u : Fin k → ℕ}
    {θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (u r)]→L[ℝ] ℝ}
    (hθ : ∀ r, Manifold.IsSmoothForm (𝓡 n) (θ r)) {r : ℕ} (hr : (∑ a, u a) + r = k * n) :
    IsConfigurationIntegrable oM oN (tupleIntegrand θ (tailFibre oN δ α r)) ∧
      formIntegral oN δ (fun y => List.ofFn (fun a => ⟨u a, pointForm (Fin.castAdd m a) (θ a) y⟩) ++
          List.ofFn fun a => ⟨q a, pointForm (Fin.natAdd k a) (α a) y⟩) =
        (-1) ^ (((∑ a, u a) + ∑ a, q a) * D) * (frameConstant n k 0 m : ℂ) *
          configurationIntegral oM oN (tupleIntegrand θ (tailFibre oN δ α r)) := by
  obtain ⟨h1, h2⟩ := configurationIntegral_frontIntegrand (oM := emptyOrientation n) (oN := oN)
    (R := selectForms id (evalForms (tailForms δ α))) (θ := θ) (D := r) oM
    (fun u θ hθ => isConfigurationIntegrable_frontIntegrand_selectForms injective_id
      (isLogForm_of_mem_tailForms hδ hα) u θ hθ) hθ (by simpa using hr)
  refine ⟨h1, ?_⟩
  rw [mul_assoc, show tailFibre oN δ α r = fibreForm (emptyOrientation n) oN
    (selectForms id (evalForms (tailForms δ α))) r from rfl, ← h2,
    ← _root_.BVBFV.configurationIntegral_mul_left, formIntegral]
  refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
  set H : List (HomForm (PowerVector n (k + m))) :=
    List.ofFn fun a => ⟨u a, pointForm (Fin.castAdd m a) (θ a) y⟩
  set T : List (HomForm (PowerVector n (k + m))) :=
    List.ofFn fun a => ⟨q a, pointForm (Fin.natAdd k a) (α a) y⟩
  have hd : degreeSum (H ++ T) = (∑ a, u a) + ∑ a, q a := by
    rw [_root_.BVBFV.degreeSum_append]
    simp [H, T, List.ofFn_eq_map, _root_.BVBFV.degreeSum_map_mk, ← List.sum_ofFn]
  have hf : frontIntegrand (selectForms id (evalForms (tailForms δ α))) θ x y w =
      (wedgeValue ((H ++ T) ++ [⟨D, δ y⟩]) (fun a => (w a).2) : ℂ) := by
    rw [show (fun a => (w a).2) = ⇑(ContinuousLinearMap.snd ℝ
      (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) (PowerVector n (k + m))) ∘ w from rfl,
      ← _root_.BVBFV.wedgeValue_map_comp]
    simp only [frontIntegrand, selectForms, evalForms, tailForms, H, T, List.map_append,
      List.map_ofFn, List.map_cons, List.map_nil, List.append_assoc]
    rfl
  rw [hf, wedgeValue_move_front, hd, List.append_nil]
  push_cast
  rw [← mul_assoc, ← mul_pow]
  simp

/-- The factors on the first points and both sets of last points. -/
def productForms (δ₁ : (Fin (k + m₁) → N) → PowerVector n (k + m₁) [⋀^Fin D₁]→L[ℝ] ℝ)
    (δ₂ : (Fin (k + m₂) → N) → PowerVector n (k + m₂) [⋀^Fin D₂]→L[ℝ] ℝ)
    {q₁ : Fin m₁ → ℕ} (α₁ : ∀ a, (x : N) → TangentSpace (𝓡 n) x [⋀^Fin (q₁ a)]→L[ℝ] ℝ)
    {q₂ : Fin m₂ → ℕ} (α₂ : ∀ a, (x : N) → TangentSpace (𝓡 n) x [⋀^Fin (q₂ a)]→L[ℝ] ℝ) :
    FormList n (k + m₁ + m₂) N :=
  pullForms (Fin.castAdd m₂) (tailForms δ₁ α₁) ++
    pullForms (Fin.append (fun r => Fin.castAdd m₂ (Fin.castAdd m₁ r))
      fun a => Fin.natAdd (k + m₁) a) (tailForms δ₂ α₂)

/-- **The product of two fibre integrals.** -/
theorem configurationIntegral_tailFibre_pair
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
    (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (hn : 1 ≤ n)
    {δ₁ : (Fin (k + m₁) → N) → PowerVector n (k + m₁) [⋀^Fin D₁]→L[ℝ] ℝ} (h₁ : IsLogForm δ₁)
    {δ₂ : (Fin (k + m₂) → N) → PowerVector n (k + m₂) [⋀^Fin D₂]→L[ℝ] ℝ} (h₂ : IsLogForm δ₂)
    {q₁ : Fin m₁ → ℕ} {α₁ : ∀ a, (x : N) → TangentSpace (𝓡 n) x [⋀^Fin (q₁ a)]→L[ℝ] ℝ}
    (hα₁ : ∀ a, Manifold.IsSmoothForm (𝓡 n) (α₁ a))
    {q₂ : Fin m₂ → ℕ} {α₂ : ∀ a, (x : N) → TangentSpace (𝓡 n) x [⋀^Fin (q₂ a)]→L[ℝ] ℝ}
    (hα₂ : ∀ a, Manifold.IsSmoothForm (𝓡 n) (α₂ a))
    {r₁ r₂ : ℕ} (hr : r₁ + r₂ = k * n) (hd₁ : (∑ a, q₁ a) + D₁ = r₁ + m₁ * n) :
    let pair : (Fin 0 → M) → (Fin k → N) →
        (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun _ y w =>
      (wedgeValue [⟨r₁, tailFibre oN δ₁ α₁ r₁ y⟩, ⟨r₂, tailFibre oN δ₂ α₂ r₂ y⟩]
        (fun a => (w a).2) : ℂ)
    IsConfigurationIntegrable oM oN pair ∧
      configurationIntegral oM oN pair =
        (-1) ^ ((r₁ + m₁ * n) * r₂ + r₁ * r₂) *
          ((frameConstant n (k + m₁) 0 m₂ : ℂ) * (frameConstant n k 0 m₁ : ℂ))⁻¹ *
          configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
            (wedgeValue (evalForms (productForms δ₁ δ₂ α₁ α₂) y) (fun a => (w a).2) : ℂ)) := by
  intro pair
  let φ : Fin (k + m₂) → Fin (k + m₁ + m₂) :=
    Fin.append (fun r => Fin.castAdd m₂ (Fin.castAdd m₁ r)) fun a => Fin.natAdd (k + m₁) a
  have hφ : Injective φ := by
    intro a b h
    induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp only [φ, Fin.append_left, Fin.append_right, Fin.ext_iff, Fin.val_castAdd,
        Fin.val_natAdd] at h ⊢ <;> omega
  set L₁ := tailForms δ₁ α₁
  set L₂ := tailForms δ₂ α₂
  set A := tailFibre oN δ₁ α₁ r₁
  set B := tailFibre oN δ₂ α₂ r₂
  have hL₁ := isLogForm_of_mem_tailForms h₁ hα₁
  have hdeg : ∀ y : Fin (k + m₁) → N, degreeSum (evalForms L₁ y) = r₁ + m₁ * n := fun y => by
    rw [degreeSum_evalForms, sum_degree_tailForms, hd₁]
  -- the last points of the second form
  obtain ⟨hint, hI⟩ := configurationIntegral_headIntegrand (oM := emptyOrientation n) (oN := oN)
    (k := k + m₁) (m := m₂) (R := selectForms φ (evalForms L₂)) (F := evalForms L₁) (D := r₂)
    (fun y => by rw [hdeg, Nat.add_mul k m₁ n]; omega)
    (fun u θ hθ => isConfigurationIntegrable_frontIntegrand_selectForms hφ
      (isLogForm_of_mem_tailForms h₂ hα₂) u θ hθ) (emptyOrientation n) (by
        rw [headIntegrand_selectForms]
        exact isConfigurationIntegrable_evalForms fun f hf => (List.mem_append.1 hf).elim
          (isLogForm_of_mem_pullForms (Fin.castAdd_injective _ _) hL₁ f)
          (isLogForm_of_mem_pullForms hφ (isLogForm_of_mem_tailForms h₂ hα₂) f))
  -- the fibre integral sees the first points only
  set F : (Fin k → N) → List (HomForm (PowerVector n k)) := fun y => [⟨r₂, B y⟩]
  set s : ℂ := (-1) ^ ((r₁ + m₁ * n) * r₂)
  have hG : ∀ (x : Fin 0 → Empty) (y : Fin (k + m₁) → N), Injective x → Injective y →
      (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      ∀ w : Fin (0 * (n + 1) + (k + m₁) * n) → ConfigurationVector n 0 (k + m₁),
      (wedgeValue (evalForms L₁ y ++ [⟨r₂, fibreForm (emptyOrientation n) oN
        (selectForms φ (evalForms L₂)) r₂ y⟩]) (fun a => (w a).2) : ℂ) =
        s * headIntegrand (selectForms id (evalForms L₁)) F x y w := by
    intro x y _ hy _ w
    rw [show φ = Fin.append (fun r => Fin.castAdd m₂ (Fin.castAdd m₁ r))
      (fun a => Fin.natAdd (k + m₁) a) from rfl, fibreForm_selectForms hn oN _ hy,
      wedgeValue_move_front, hdeg, List.append_nil]
    push_cast
    refine congrArg (s * ·) ?_
    simp only [headIntegrand, selectForms, F, List.map_cons, List.map_nil]
    rw [show (fun a => (w a).2) = ⇑(ContinuousLinearMap.snd ℝ
      (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) (PowerVector n (k + m₁))) ∘ w from rfl,
      ← _root_.BVBFV.wedgeValue_map_comp]
    rfl
  obtain ⟨hint₁, heq₁⟩ := _root_.BVBFV.configurationIntegral_congr (oM := emptyOrientation n)
    (oN := oN) hG
  have hhead : IsConfigurationIntegrable (emptyOrientation n) oN
      (headIntegrand (selectForms id (evalForms L₁)) F) := by
    have hs : s * s = 1 := by simp [s, ← mul_pow]
    have h := (hint₁.1 hint).mul_left s
    simpa only [← mul_assoc, hs, one_mul] using h
  -- the last points of the first form
  obtain ⟨hint₂, hJ⟩ := configurationIntegral_headIntegrand (oM := emptyOrientation n) (oN := oN)
    (k := k) (m := m₁) (R := selectForms id (evalForms L₁)) (F := F) (D := r₁)
    (fun y => by simp [F, degreeSum]; omega)
    (fun u θ hθ => isConfigurationIntegrable_frontIntegrand_selectForms injective_id hL₁ u θ hθ)
    oM hhead
  set rev : (Fin 0 → M) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun _ y w =>
    (wedgeValue (F y ++ [⟨r₁, A y⟩]) (fun a => (w a).2) : ℂ)
  have hpair : pair = fun x y w => (-1 : ℂ) ^ (r₁ * r₂) * rev x y w := by
    funext x y w
    simp only [pair, rev, F, A, B, List.singleton_append]
    rw [_root_.BVBFV.wedgeValue_swap]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · rw [hpair]
    exact hint₂.mul_left ((-1 : ℂ) ^ (r₁ * r₂))
  · rw [hpair, _root_.BVBFV.configurationIntegral_mul_left]
    rw [headIntegrand_selectForms] at hI
    rw [show productForms δ₁ δ₂ α₁ α₂ = pullForms (Fin.castAdd m₂) L₁ ++ pullForms φ L₂ from rfl,
      hI, heq₁, _root_.BVBFV.configurationIntegral_mul_left, hJ,
      show ((-1 : ℂ) ^ ((r₁ + m₁ * n) * r₂ + r₁ * r₂)) = s * (-1) ^ (r₁ * r₂) from pow_add ..]
    have hc₁ : (frameConstant n (k + m₁) 0 m₂ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (frameConstant_ne_zero _ _ _ _)
    have hc₂ : (frameConstant n k 0 m₁ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (frameConstant_ne_zero _ _ _ _)
    have hs : s * s = 1 := by simp [s, ← mul_pow]
    simp only [rev, A, tailFibre]
    rw [show ∀ I : ℂ, s * (-1) ^ (r₁ * r₂) *
        ((frameConstant n (k + m₁) 0 m₂ : ℂ) * (frameConstant n k 0 m₁ : ℂ))⁻¹ *
          ((frameConstant n (k + m₁) 0 m₂ : ℂ) * (s * ((frameConstant n k 0 m₁ : ℂ) * I))) =
        (-1) ^ (r₁ * r₂) * I from fun I => by
      have hc := inv_mul_cancel₀ (mul_ne_zero hc₁ hc₂)
      linear_combination ((-1 : ℂ) ^ (r₁ * r₂) * I) * hs + (s * s * (-1 : ℂ) ^ (r₁ * r₂) * I) * hc]

end QuantisationTheory.BVBFV.GluedRegular

end
