/-
Fibre integrals over the points of the boundary, as forms on tuples of seam points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.GluedPieces
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.SeamProduct

/-!
# Fibre integrals on a seam

A form on configurations in the disjoint union of a seam and a boundary, wedged with forms on the
boundary at its last points and integrated over these, is read on the tuples of points of the seam.

## Main definitions

* `QuantisationTheory.BVBFV.GluedRegular.seamTails`: these fibre integrals.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.configurationIntegral_seamHeads`
* `QuantisationTheory.BVBFV.GluedRegular.configurationIntegral_seamTails_pair`

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV
open _root_.BVBFV (HomForm wedgeValue wedgeForm PowerVector ConfigurationVector IsTopForm
  IsConfigurationIntegrable configurationIntegral)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k m m₁ m₂ D D₁ D₂ : ℕ}
  {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin n)) A]
  [IsManifold (𝓡 n) ∞ A] [T2Space A] [CompactSpace A]
  {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [IsManifold (𝓡 n) ∞ B] [T2Space B] [CompactSpace B]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
  {oA : Manifold.Orientation (𝓡 n) A} {oB : Manifold.Orientation (𝓡 n) B}

omit [T2Space A] [CompactSpace A] [T2Space B] [CompactSpace B] in
/-- The left summand is an open part of a disjoint union. -/
theorem isSeamMap_inl : IsSeamMap oA (oA.sum oB) (Sum.inl : A → A ⊕ B) (1 : ℝ) where
  smooth := ContMDiff.inl
  injective := Sum.inl_injective
  isOpenMap := isOpenMap_inl
  bijective s := (isPointMap_inl oA oB isOpen_univ).bijective s trivial
  mul_self := one_mul 1
  frameSign c s hs := (isPointMap_inl oA oB isOpen_univ).frameSign c s ⟨hs, trivial⟩

omit [IsManifold (𝓡 n) ∞ A] [T2Space A] [CompactSpace A] [IsManifold (𝓡 n) ∞ B] [T2Space B]
  [CompactSpace B] in
/-- Tuples of points of the left summand keep their vectors. -/
theorem powerDeriv_inl (y : Fin k → A) :
    powerDeriv (n := n) (Sum.inl : A → A ⊕ B) y = ContinuousLinearMap.id ℝ (PowerVector n k) :=
  ContinuousLinearMap.ext fun v => funext fun r =>
    DFunLike.congr_fun (mfderiv_sumInl (I := 𝓡 n) (M := A) (M' := B) (p := Sum.inl (y r))) (v r)

/-- The fibre integral over the last points, on tuples of points of the seam. -/
def seamTails (oA : Manifold.Orientation (𝓡 n) A) (oB : Manifold.Orientation (𝓡 n) B)
    (δ : (Fin (k + m) → A ⊕ B) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ) {q : Fin m → ℕ}
    (α : ∀ a, (x : B) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ) (r : ℕ) (y : Fin k → A) :
    PowerVector n k [⋀^Fin r]→L[ℝ] ℝ :=
  tailFibre (oA.sum oB) δ
    (fun a => joinForm (0 : (x : A) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ) (α a)) r
    (Sum.inl ∘ y)

/-- The forms on the seam, on the disjoint union. -/
abbrev seamHead {u : ℕ} (θ : (x : A) → TangentSpace (𝓡 n) x [⋀^Fin u]→L[ℝ] ℝ) :
    (x : A ⊕ B) → TangentSpace (𝓡 n) x [⋀^Fin u]→L[ℝ] ℝ :=
  joinForm θ (0 : (x : B) → TangentSpace (𝓡 n) x [⋀^Fin u]→L[ℝ] ℝ)

omit [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin n)) A] [IsManifold (𝓡 n) ∞ A]
  [T2Space A] [CompactSpace A] in
/-- A product of forms on tuples of points is of top degree. -/
theorem isTopForm_wedgeValue {N : Type} (L : (Fin k → N) → List (HomForm (PowerVector n k))) :
    IsTopForm (n := n) fun (_ : Fin 0 → Empty) y
      (w : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
        (wedgeValue (L y) (fun a => (w a).2) : ℂ) := fun _ y => by
  obtain ⟨Ω, hΩ⟩ := _root_.BVBFV.exists_alternatingMap_eq_wedgeValue (L y) (0 * (n + 1) + k * n)
  exact ⟨Complex.ofRealCLM.toLinearMap.compAlternatingMap
    (Ω.compLinearMap (LinearMap.snd ℝ _ _)), fun w => by
    simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply, hΩ]
    rfl⟩

/-- **Smooth forms on the seam against the fibre integral.** -/
theorem configurationIntegral_seamHeads
    {δ : (Fin (k + m) → A ⊕ B) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ} (hδ : IsLogForm δ)
    {q : Fin m → ℕ} {α : ∀ a, (x : B) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ}
    (hα : ∀ a, Manifold.IsSmoothForm (𝓡 n) (α a)) {u : Fin k → ℕ}
    {θ : ∀ r, (z : A) → TangentSpace (𝓡 n) z [⋀^Fin (u r)]→L[ℝ] ℝ}
    (hθ : ∀ r, Manifold.IsSmoothForm (𝓡 n) (θ r)) {r : ℕ} (hr : (∑ a, u a) + r = k * n) :
    IsConfigurationIntegrable oM oA (tupleIntegrand θ (seamTails oA oB δ α r)) ∧
      formIntegral (oA.sum oB) δ (fun y =>
          List.ofFn (fun a => ⟨u a, pointForm (Fin.castAdd m a) (seamHead (θ a)) y⟩) ++
          List.ofFn fun a => ⟨q a, pointForm (Fin.natAdd k a)
            (joinForm (0 : (x : A) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ) (α a)) y⟩) =
        (-1) ^ (((∑ a, u a) + ∑ a, q a) * D) * (frameConstant n k 0 m : ℂ) *
          configurationIntegral oM oA (tupleIntegrand θ (seamTails oA oB δ α r)) := by
  obtain ⟨hint, hI⟩ := configurationIntegral_headForms (emptyOrientation n) (oN := oA.sum oB)
    (δ := δ) hδ (α := fun a => joinForm (0 : (x : A) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ)
      (α a)) (fun a => isSmoothForm_joinForm Manifold.isSmoothForm_zero (hα a))
    (θ := fun a => seamHead (θ a))
    (fun a => isSmoothForm_joinForm (hθ a) Manifold.isSmoothForm_zero) hr
  obtain ⟨h1, h2⟩ := (isSeamMap_inl (oA := oA) (oB := oB)).powerPullback_integral (oM := oM)
    (F := tupleIntegrand (M' := Empty) (fun a => seamHead (θ a)) (tailFibre (oA.sum oB) δ
      (fun a => joinForm (0 : (x : A) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ) (α a)) r))
    (isTopForm_wedgeValue _) hint fun x y ⟨a, ha⟩ w => by
      refine Complex.ofReal_eq_zero.2 (_root_.BVBFV.wedgeValue_eq_zero_of_mem (q := u a)
        (List.mem_append_left _ (List.mem_ofFn.2 ⟨a, ?_⟩)) _)
      cases hy : y a with
      | inl z => exact absurd ⟨z, hy.symm⟩ ha
      | inr z =>
        refine congrArg (Sigma.mk (u a)) ?_
        exact ContinuousAlternatingMap.ext fun v => rfl
  have heq : powerPullback (M := M) (Sum.inl : A → A ⊕ B)
      (tupleIntegrand (M' := Empty) (fun a => seamHead (θ a)) (tailFibre (oA.sum oB) δ
        (fun a => joinForm (0 : (x : A) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ) (α a)) r)) =
      tupleIntegrand θ (seamTails oA oB δ α r) := by
    funext x y w
    simp only [powerPullback, powerDeriv_inl, ContinuousLinearMap.id_apply]
    rfl
  rw [heq] at h1 h2
  refine ⟨h1, ?_⟩
  rw [hI, h2]
  simp

/-- A form vanishing off the seam at the first points has no fibre integral there. -/
theorem tailFibre_eq_zero {oN : Manifold.Orientation (𝓡 n) (A ⊕ B)}
    {δ : (Fin (k + m) → A ⊕ B) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ}
    (hsupp : ∀ y, δ y ≠ 0 → ∀ r, (y (Fin.castAdd m r)).isLeft = true) {q : Fin m → ℕ}
    (α : ∀ a, (x : A ⊕ B) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ) (r : ℕ)
    {y : Fin k → A ⊕ B} {a : Fin k} (ha : y a ∉ Set.range Sum.inl) :
    tailFibre oN δ α r y = 0 := by
  have h0 : ∀ z, δ (Fin.append y z) = 0 := fun z => by
    by_contra h
    have := hsupp _ h a
    rw [Fin.append_left] at this
    cases hy : y a with
    | inl x => exact ha ⟨x, hy.symm⟩
    | inr x => simp [hy] at this
  refine finsum_eq_zero_of_forall_eq_zero fun ce =>
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun v _ => ?_
  refine ContinuousAlternatingMap.ext fun w => ?_
  simp only [fibreValue, ContinuousAlternatingMap.smul_apply,
    secondSlot_apply, _root_.BVBFV.wedgeForm_apply, smul_eq_mul]
  rw [_root_.BVBFV.wedgeValue_eq_zero_of_mem (q := D), mul_zero]
  · rfl
  show _ ∈ List.map _ (List.map _ (evalForms _ _))
  simp only [evalForms, tailForms, List.map_append, List.map_cons, List.map_nil,
    List.mem_append, List.mem_singleton, Function.comp_id]
  refine Or.inr ?_
  rw [h0]
  rfl

/-- **The product of two fibre integrals on the seam.** -/
theorem configurationIntegral_seamTails_pair (hn : 1 ≤ n)
    {δ₁ : (Fin (k + m₁) → A ⊕ B) → PowerVector n (k + m₁) [⋀^Fin D₁]→L[ℝ] ℝ} (h₁ : IsLogForm δ₁)
    (hs₁ : ∀ y, δ₁ y ≠ 0 → ∀ r, (y (Fin.castAdd m₁ r)).isLeft = true)
    {δ₂ : (Fin (k + m₂) → A ⊕ B) → PowerVector n (k + m₂) [⋀^Fin D₂]→L[ℝ] ℝ} (h₂ : IsLogForm δ₂)
    {q₁ : Fin m₁ → ℕ} {α₁ : ∀ a, (x : B) → TangentSpace (𝓡 n) x [⋀^Fin (q₁ a)]→L[ℝ] ℝ}
    (hα₁ : ∀ a, Manifold.IsSmoothForm (𝓡 n) (α₁ a))
    {q₂ : Fin m₂ → ℕ} {α₂ : ∀ a, (x : B) → TangentSpace (𝓡 n) x [⋀^Fin (q₂ a)]→L[ℝ] ℝ}
    (hα₂ : ∀ a, Manifold.IsSmoothForm (𝓡 n) (α₂ a))
    {r₁ r₂ : ℕ} (hr : r₁ + r₂ = k * n) (hd₁ : (∑ a, q₁ a) + D₁ = r₁ + m₁ * n) :
    let pair : (Fin 0 → M) → (Fin k → A) →
        (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun _ y w =>
      (wedgeValue [⟨r₁, seamTails oA oB δ₁ α₁ r₁ y⟩, ⟨r₂, seamTails oA oB δ₂ α₂ r₂ y⟩]
        (fun a => (w a).2) : ℂ)
    IsConfigurationIntegrable oM oA pair ∧
      configurationIntegral oM oA pair =
        (-1) ^ ((r₁ + m₁ * n) * r₂ + r₁ * r₂) *
          ((frameConstant n (k + m₁) 0 m₂ : ℂ) * (frameConstant n k 0 m₁ : ℂ))⁻¹ *
          configurationIntegral (emptyOrientation n) (oA.sum oB) (fun (_ : Fin 0 → Empty) y w =>
            (wedgeValue (evalForms (productForms δ₁ δ₂
              (fun a => joinForm (0 : (x : A) → TangentSpace (𝓡 n) x [⋀^Fin (q₁ a)]→L[ℝ] ℝ) (α₁ a))
              (fun a => joinForm (0 : (x : A) → TangentSpace (𝓡 n) x [⋀^Fin (q₂ a)]→L[ℝ] ℝ)
                (α₂ a))) y) (fun a => (w a).2) : ℂ)) := by
  intro pair
  obtain ⟨hint, hI⟩ := configurationIntegral_tailFibre_pair (emptyOrientation n) hn
    (oN := oA.sum oB) h₁ h₂ (fun a => isSmoothForm_joinForm Manifold.isSmoothForm_zero (hα₁ a))
    (fun a => isSmoothForm_joinForm Manifold.isSmoothForm_zero (hα₂ a)) hr hd₁
  obtain ⟨p1, p2⟩ := (isSeamMap_inl (oA := oA) (oB := oB)).powerPullback_integral (oM := oM)
    (isTopForm_wedgeValue _) hint fun x y ⟨a, ha⟩ w =>
      Complex.ofReal_eq_zero.2 (_root_.BVBFV.wedgeValue_eq_zero_of_mem (q := r₁)
        (by simp [tailFibre_eq_zero hs₁ _ _ ha]) _)
  have heq : ∀ (F₁ : (Fin k → A ⊕ B) → PowerVector n k [⋀^Fin r₁]→L[ℝ] ℝ)
      (F₂ : (Fin k → A ⊕ B) → PowerVector n k [⋀^Fin r₂]→L[ℝ] ℝ),
      powerPullback (M := M) (M' := Empty) (Sum.inl : A → A ⊕ B)
        (fun _ y w => (wedgeValue [⟨r₁, F₁ y⟩, ⟨r₂, F₂ y⟩] (fun a => (w a).2) : ℂ)) =
      fun _ y w => (wedgeValue [⟨r₁, F₁ (Sum.inl ∘ y)⟩, ⟨r₂, F₂ (Sum.inl ∘ y)⟩]
        (fun a => (w a).2) : ℂ) := fun F₁ F₂ => by
    funext x y w
    simp [powerPullback, powerDeriv_inl]
  rw [heq] at p1 p2
  refine ⟨p1, p2.trans ?_⟩
  rw [hI]
  simp

end QuantisationTheory.BVBFV.GluedRegular

end
