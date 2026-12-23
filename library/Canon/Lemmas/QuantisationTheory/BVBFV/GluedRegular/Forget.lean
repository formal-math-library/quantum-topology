/-
The seam points integrated out of a form on configurations.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.GluedPieces
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.Indicator
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.LogPullback
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.AnyPoint
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionParts

/-!
# The first points integrated out

A form with logarithmic corners on configurations whose first points lie in one manifold and whose
last points lie in given clopen parts of another gives, by integration over the first points, a
form with logarithmic corners on configurations of the second manifold alone.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.exists_forgetHead`: the first points integrated out.
* `QuantisationTheory.BVBFV.GluedRegular.exists_seamForgotten`: the same, read on the second manifold.
-/

open Function Set
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV
open _root_.BVBFV (HomForm PowerVector ConfigurationVector configurationIntegral wedgeValue
  wedgeForm wedgeForm_apply wedgeValue_map_comp wedgeValue_eq_zero_of_mem)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

section Points

variable {n k m D : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]

/-- **The first points integrated out.** -/
theorem exists_forgetHead (oN : Manifold.Orientation (𝓡 n) N)
    {γ : (Fin (k + m) → N) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ} (hγ : IsLogForm γ) :
    ∃ (D' : ℕ) (γ' : (Fin m → N) → PowerVector n m [⋀^Fin D']→L[ℝ] ℝ), IsLogForm γ' ∧
      ∀ (q : Fin m → ℕ) (θ : ∀ a, (x : N) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ),
        (∀ a, Manifold.IsSmoothForm (𝓡 n) (θ a)) →
        formIntegral oN γ (fun y => List.ofFn fun a =>
            ⟨q a, pointForm (Fin.natAdd k a) (θ a) y⟩) =
          formIntegral oN γ' fun y => List.ofFn fun a => ⟨q a, pointForm a (θ a) y⟩ := by
  suffices h : ∀ (k l : ℕ) (D : ℕ), l = k + m → ∀ φ : Fin m → Fin l, (∀ a, (φ a : ℕ) = k + a) →
      ∀ γ : (Fin l → N) → PowerVector n l [⋀^Fin D]→L[ℝ] ℝ, IsLogForm γ →
      ∃ (D' : ℕ) (γ' : (Fin m → N) → PowerVector n m [⋀^Fin D']→L[ℝ] ℝ), IsLogForm γ' ∧
        ∀ (q : Fin m → ℕ) (θ : ∀ a, (x : N) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ),
          (∀ a, Manifold.IsSmoothForm (𝓡 n) (θ a)) →
          formIntegral oN γ (fun y => List.ofFn fun a => ⟨q a, pointForm (φ a) (θ a) y⟩) =
            formIntegral oN γ' fun y => List.ofFn fun a => ⟨q a, pointForm a (θ a) y⟩ from
    h k _ D rfl _ (fun _ => rfl) γ hγ
  clear hγ γ
  intro k
  induction k with
  | zero =>
    intro l D hl φ hφ γ hγ
    obtain rfl : l = m := by omega
    obtain rfl : φ = id := funext fun a => Fin.ext (by simpa using hφ a)
    exact ⟨D, γ, hγ, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro l D hl φ hφ γ hγ
    obtain rfl : l = (k + m) + 1 := by omega
    obtain ⟨γ₁, hγ₁, h₁⟩ := exists_forgetPoint oN hγ 0
    obtain ⟨D', γ', hγ', h'⟩ := ih (k + m) (D - n) rfl (Fin.natAdd k) (fun _ => rfl) γ₁ hγ₁
    obtain rfl : φ = fun a => (0 : Fin (k + m + 1)).succAbove (Fin.natAdd k a) :=
      funext fun a => Fin.ext (by simp [hφ a]; omega)
    refine ⟨D', γ', hγ', fun q θ hθ => Eq.trans ?_ (h' q θ hθ)⟩
    have h := h₁ (List.ofFn fun a => (Fin.natAdd k a, ⟨q a, θ a⟩)) fun f hf => by
      obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hf
      exact hθ a
    simp only [List.map_ofFn] at h
    exact h

end Points

variable {n k m D : ℕ}
  {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin n)) A]
  [IsManifold (𝓡 n) ∞ A] [T2Space A] [CompactSpace A]
  {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [IsManifold (𝓡 n) ∞ B] [T2Space B] [CompactSpace B]

/-- **The points of the first manifold integrated out**, read on the second. -/
theorem exists_seamForgotten (oA : Manifold.Orientation (𝓡 n) A)
    (oB : Manifold.Orientation (𝓡 n) B) {U : Fin m → Set B} (hU : ∀ a, IsClopen (U a))
    {γ : (Fin (k + m) → A ⊕ B) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ} (hγ : IsLogForm γ)
    (hsupp : ∀ y, γ y ≠ 0 → IsHeadTail U y) :
    ∃ (D' : ℕ) (lam : (Fin m → B) → PowerVector n m [⋀^Fin D']→L[ℝ] ℝ), IsLogForm lam ∧
      (∀ y, lam y ≠ 0 → ∀ a, y a ∈ U a) ∧
      ∀ (q : Fin m → ℕ) (α : ∀ a, (x : B) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ),
        (∀ a, Manifold.IsSmoothForm (𝓡 n) (α a)) →
        formIntegral (oA.sum oB) γ (fun y => List.ofFn fun a =>
            ⟨q a, pointForm (Fin.natAdd k a) (joinForm (0 : (x : A) →
              TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ) (α a)) y⟩) =
          formIntegral oB lam fun y => List.ofFn fun a => ⟨q a, pointForm a (α a) y⟩ := by
  classical
  obtain ⟨D', γ', hγ', h'⟩ := exists_forgetHead (oA.sum oB) hγ
  have hinr : ∀ x : B, mfderiv (𝓡 n) (𝓡 n) (Sum.inr : B → A ⊕ B) x =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) x) := fun x => mfderiv_sumInr
  refine ⟨D', fun y => if ∀ a, y a ∈ U a then clopenPullback (Sum.inr : B → A ⊕ B) univ γ' y
      else 0,
    (isLogForm_clopenPullback isClopen_univ ContMDiff.inr Sum.inr_injective.injOn
      (fun x _ => by rw [hinr]; exact bijective_id) hγ').indicator hU,
    fun y hy => by_contra fun h => hy (if_neg h), fun q α hα => ?_⟩
  let α' : ∀ a, (x : B) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ := fun a x =>
    if x ∈ U a then α a x else 0
  let θ : ∀ a, (x : A ⊕ B) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ := fun a =>
    joinForm 0 (α' a)
  have hθ : ∀ a, Manifold.IsSmoothForm (𝓡 n) (θ a) := fun a =>
    isSmoothForm_joinForm Manifold.isSmoothForm_zero (Union.isSmoothForm_indicator (hU a) (hα a))
  refine Eq.trans (_root_.BVBFV.configurationIntegral_congr fun x y _ _ _ w => ?_).2
    ((h' q θ hθ).trans ?_)
  · refine congrArg Complex.ofReal ?_
    by_cases hy : γ y = 0
    · rw [hy, wedgeValue_eq_zero_of_mem List.mem_cons_self,
        wedgeValue_eq_zero_of_mem List.mem_cons_self]
    refine congrArg (fun l => wedgeValue (_ :: l) _) (congrArg List.ofFn (funext fun a => ?_))
    obtain ⟨b, hb, hya⟩ := (hsupp y hy).2 a
    refine congrArg (Sigma.mk (q a)) (ContinuousAlternatingMap.ext fun v => ?_)
    simp only [pointForm, θ]
    generalize y (Fin.natAdd k a) = p at hya ⊢
    subst hya
    simp only [joinForm, α', if_pos hb]
  -- read on the second manifold
  let F : (Fin 0 → Empty) → (Fin m → A ⊕ B) →
      (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ := fun _ y w =>
    (wedgeValue (⟨D', γ' y⟩ :: List.ofFn fun a =>
      (⟨q a, pointForm a (θ a) y⟩ : HomForm (PowerVector n m))) (fun r => (w r).2) : ℂ)
  have hF : _root_.BVBFV.IsTopForm F := fun x y =>
    ⟨(Complex.ofRealCLM.compContinuousAlternatingMap ((wedgeForm _ (⟨D', γ' y⟩ ::
      List.ofFn fun a => (⟨q a, pointForm a (θ a) y⟩ : HomForm (PowerVector n m)))
        ).compContinuousLinearMap (ContinuousLinearMap.snd ℝ _ _))).toAlternatingMap,
      fun w => (congrArg Complex.ofReal (wedgeForm_apply _ _)).symm⟩
  have hsuppF : ∀ x y w, F x y w ≠ 0 → (∀ v, x v ∈ id '' (univ : Set Empty)) ∧
      ∀ a, y a ∈ (Sum.inr : B → A ⊕ B) '' univ := fun x y w h =>
    ⟨fun v => v.elim0, fun a => by
      rcases ha : y a with z | z
      · refine absurd (Complex.ofReal_eq_zero.2 (wedgeValue_eq_zero_of_mem
          (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨a, congrArg (Sigma.mk (q a))
            (ContinuousAlternatingMap.ext fun v => ?_)⟩)) _)) h
        simp only [pointForm, θ]
        generalize y a = p at ha ⊢
        subst ha
        rfl
      · exact ⟨z, trivial, rfl⟩⟩
  have hint : _root_.BVBFV.IsConfigurationIntegrable (emptyOrientation n) (oA.sum oB) F := by
    have h := isConfigurationIntegrable_wedgeValue (oA.sum oB)
      ((⟨D', γ'⟩ : Σ p, (Fin m → A ⊕ B) → PowerVector n m [⋀^Fin p]→L[ℝ] ℝ) ::
        List.ofFn fun a => ⟨q a, pointForm a (θ a)⟩) fun f hf => by
      rcases List.mem_cons.1 hf with rfl | hf
      · exact hγ'
      · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hf
        exact isLogForm_pointForm a (hθ a)
    simp only [List.map_cons, List.map_ofFn] at h
    exact h
  refine ((configurationIntegral_piecePullback (oA := emptyOrientation n) (oB := oB)
    (isPointMap_id (emptyOrientation n) isOpen_univ) (isPointMap_inr oA oB isOpen_univ) hF hsuppF
    fun _ _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩).2 hint).trans
      (_root_.BVBFV.configurationIntegral_congr fun x y _ _ _ w => ?_).2
  refine congrArg Complex.ofReal ?_
  show wedgeValue _ (⇑(powerDeriv (Sum.inr : B → A ⊕ B) y) ∘ fun r => (w r).2) = _
  rw [← wedgeValue_map_comp, List.map_cons, List.map_ofFn]
  dsimp only
  by_cases hall : ∀ a, y a ∈ U a
  · rw [if_pos hall, clopenPullback, if_pos fun a => mem_univ (y a)]
    refine congrArg (fun l => wedgeValue (_ :: l) _) (congrArg List.ofFn (funext fun a => ?_))
    refine congrArg (Sigma.mk (q a)) (ContinuousAlternatingMap.ext fun v => ?_)
    show (if y a ∈ U a then α a (y a) else 0) (fun i =>
      mfderiv (𝓡 n) (𝓡 n) (Sum.inr : B → A ⊕ B) (y a) (v i a)) = α a (y a) fun i => v i a
    rw [if_pos (hall a), hinr]
    rfl
  · obtain ⟨a, ha⟩ := not_forall.1 hall
    rw [if_neg hall, wedgeValue_eq_zero_of_mem List.mem_cons_self]
    refine wedgeValue_eq_zero_of_mem (q := q a)
      (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨a, ?_⟩)) _
    refine congrArg (Sigma.mk (q a)) (ContinuousAlternatingMap.ext fun v => ?_)
    show (if y a ∈ U a then α a (y a) else 0) (fun i =>
      mfderiv (𝓡 n) (𝓡 n) (Sum.inr : B → A ⊕ B) (y a) (v i a)) = 0
    rw [if_neg ha]
    rfl

end QuantisationTheory.BVBFV.GluedRegular

end
