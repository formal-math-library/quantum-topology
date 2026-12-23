/-
Forms of sharp orders with two heights from two smooth forms and two sides.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.LegSide
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SharpAssembly

/-!
# Two smooth quadrants and two sides

A smooth form on the quadrant of two positive heights, another on that of two negative heights, a
sum of two sides on one mixed quadrant and zero on the other form a form of sharp orders, when
each smooth form vanishes on one edge and each side has the other smooth form as its limit.

## Main definitions

* `QuantisationTheory.BVBFV.axisEdge`: the edge of a single height.
* `QuantisationTheory.BVBFV.quadrantPoint`: two heights with signs.

## Main results

* `QuantisationTheory.BVBFV.exists_isSharp_quadrants`: the form on every
  stratum.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open QuantisationTheory.BVBFV.SeamRegularisation
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} {p : ℕ} {δ : ℝ}
  {κ : Type*} {b : Basis κ ℝ X}

/-- The parameter zero and a height. -/
def axisEdge : X × ℝ →L[ℝ] (X × ℝ) × (Unit → ℝ) :=
  ((ContinuousLinearMap.fst ℝ X ℝ).prod 0).prod
    (ContinuousLinearMap.pi fun _ : Unit => ContinuousLinearMap.snd ℝ X ℝ)

/-- Its values. -/
@[simp] theorem axisEdge_apply (z : X × ℝ) : axisEdge z = ((z.1, 0), fun _ => z.2) :=
  rfl

/-- The face of an axis is the edge of its height. -/
theorem axisFace_eq_axisEdge_comp {ι : Type*} (i : ι) :
    (axisFace i : X × (ι → ℝ) →L[ℝ] (X × ℝ) × (Unit → ℝ)) = axisEdge.comp (heightParameter i) :=
  rfl

/-- The first height times `σ` as a height and the second times `σ'` as parameter. -/
def quadrantPoint (σ σ' : ℝ) : X × (Fin 2 → ℝ) →L[ℝ] (X × ℝ) × (Unit → ℝ) :=
  ((ContinuousLinearMap.fst ℝ X (Fin 2 → ℝ)).prod
      (σ' • (ContinuousLinearMap.proj (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ X (Fin 2 → ℝ)))).prod
    (ContinuousLinearMap.pi fun _ : Unit => σ • (ContinuousLinearMap.proj (0 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ X (Fin 2 → ℝ)))

/-- Its values. -/
@[simp] theorem quadrantPoint_apply (σ σ' : ℝ) (z : X × (Fin 2 → ℝ)) :
    quadrantPoint σ σ' z = ((z.1, σ' * z.2 1), fun _ => σ * z.2 0) :=
  rfl

/-- **Two smooth quadrants and two sides** make a form of sharp orders. -/
theorem exists_isSharp_quadrants (hU : IsOpen U) (hδ₀ : 0 < δ) (hδ : δ < 1) {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X]
    (π : (X × ℝ) × (Unit → ℝ) →L[ℝ] Y) {g₁ g₂ : Y → Y [⋀^Fin p]→L[ℝ] ℝ}
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    {A₀ A₁ : (X × ℝ) × (Unit → ℝ) → ((X × ℝ) × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}
    {L₀ L₁ : X × ℝ → (X × ℝ) [⋀^Fin p]→L[ℝ] ℝ}
    (hA₀ : HasSideLimit (b.prod (Basis.singleton Unit ℝ)) (U ×ˢ univ) δ A₀ L₀)
    (hA₁ : HasSideLimit (b.prod (Basis.singleton Unit ℝ)) (U ×ˢ univ) δ A₁ L₁)
    (hL₀ : ContDiffOn ℝ ∞ L₀ (U ×ˢ univ)) (hL₁ : ContDiffOn ℝ ∞ L₁ (U ×ˢ univ))
    (h₁ : ∀ x ∈ U, ∀ r : ℝ, 0 ≤ r → linearPullback (π.comp axisEdge) g₁ (x, r) = 0)
    (h₂ : ∀ x ∈ U, ∀ r : ℝ, 0 ≤ r →
      linearPullback (π.comp (ContinuousLinearMap.inl ℝ (X × ℝ) (Unit → ℝ))) g₂ (x, r) = 0)
    (he₀ : ∀ x ∈ U, ∀ r : ℝ, 0 < r → linearPullback axisEdge A₀ (x, r) = 0)
    (he₁ : ∀ x ∈ U, ∀ r : ℝ, 0 < r → linearPullback axisEdge A₁ (x, r) = 0)
    (hl₀ : ∀ x ∈ U, ∀ r : ℝ, 0 ≤ r → L₀ (x, r) =
      linearPullback (π.comp (ContinuousLinearMap.inl ℝ (X × ℝ) (Unit → ℝ))) g₁ (x, r))
    (hl₁ : ∀ x ∈ U, ∀ r : ℝ, 0 ≤ r → L₁ (x, r) = linearPullback (π.comp axisEdge) g₂ (x, r)) :
    ∃ F : X × (Fin 2 → ℝ) → (X × (Fin 2 → ℝ)) [⋀^Fin p]→L[ℝ] ℝ, IsSharp b U δ F ∧
      ((∀ z, 0 < z.2 0 → 0 < z.2 1 → F z = linearPullback (π.comp (quadrantPoint 1 1)) g₁ z) ∧
        (∀ z, z.2 0 < 0 → z.2 1 < 0 →
          F z = linearPullback (π.comp (quadrantPoint (-1) (-1))) g₂ z) ∧
        (∀ z, 0 < z.2 0 → z.2 1 < 0 → F z = 0) ∧
        ∀ z, z.2 0 < 0 → 0 < z.2 1 → F z = linearPullback (signedAxis ![false, true] 0) A₀ z +
          linearPullback (signedAxis ![false, true] 1) A₁ z) ∧
      ((∀ z, z.1 ∈ U → z.2 0 = 0 → 0 < z.2 1 →
          F z = linearPullback (π.comp (quadrantPoint 0 1)) g₁ z ∧
          SeamRegularisation.strataDeriv F z =
            linearPullback (π.comp (quadrantPoint 0 1)) (extDeriv g₁) z) ∧
        (∀ z, z.1 ∈ U → z.2 0 < 0 → z.2 1 = 0 →
          F z = linearPullback (π.comp (quadrantPoint (-1) 0)) g₂ z ∧
          SeamRegularisation.strataDeriv F z =
            linearPullback (π.comp (quadrantPoint (-1) 0)) (extDeriv g₂) z) ∧
        ∀ z, z.1 ∈ U → ((z.2 0 = 0 ∧ z.2 1 < 0) ∨ (0 < z.2 0 ∧ z.2 1 = 0) ∨
          (z.2 0 = 0 ∧ z.2 1 = 0)) → F z = 0 ∧ SeamRegularisation.strataDeriv F z = 0) := by
  classical
  let inl := ContinuousLinearMap.inl ℝ (X × ℝ) (Unit → ℝ)
  let H : (Fin 2 → Bool) → Fin 2 →
      (X × ℝ) × (Unit → ℝ) → ((X × ℝ) × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ := fun c =>
    bif c 0 then (bif c 1 then ![linearPullback π g₁, fun _ => 0] else ![fun _ => 0, fun _ => 0])
    else bif c 1 then ![A₀, A₁] else ![linearPullback π g₂, fun _ => 0]
  let L : (Fin 2 → Bool) → Fin 2 → X × ℝ → (X × ℝ) [⋀^Fin p]→L[ℝ] ℝ := fun c =>
    bif c 0 then (bif c 1 then ![linearPullback (π.comp inl) g₁, fun _ => 0]
      else ![fun _ => 0, fun _ => 0])
    else bif c 1 then ![L₀, L₁] else ![linearPullback (π.comp inl) g₂, fun _ => 0]
  let Ke : Fin 2 → Bool → X × ℝ → (X × ℝ) [⋀^Fin p]→L[ℝ] ℝ :=
    ![fun σ => bif σ then (fun _ => 0) else linearPullback (π.comp axisEdge) g₂,
      fun σ => bif σ then linearPullback (π.comp inl) g₁ else fun _ => 0]
  have hH : ∀ c j, HasSideLimit (b.prod (Basis.singleton Unit ℝ)) (U ×ˢ univ) δ
      (H c j) (L c j) := fun c j => by
    rcases hc : c 0 <;> rcases hc' : c 1 <;> fin_cases j <;>
      simp only [H, L, hc, hc', cond_true, cond_false] <;>
      first
        | exact hA₀
        | exact hA₁
        | exact hasSideLimit_zero hδ₀.le
        | exact hasSideLimit_linearPullback_smooth hg₁ π hδ₀.le
        | exact hasSideLimit_linearPullback_smooth hg₂ π hδ₀.le
  have hL : ∀ c j, ContDiffOn ℝ ∞ (L c j) (U ×ˢ univ) := fun c j => by
    rcases hc : c 0 <;> rcases hc' : c 1 <;> fin_cases j <;>
      simp only [L, hc, hc', cond_true, cond_false] <;>
      first
        | exact hL₀
        | exact hL₁
        | exact contDiffOn_const
        | exact contDiffOn_linearPullback _ hg₁.contDiffOn (mapsTo_univ _ _)
        | exact contDiffOn_linearPullback _ hg₂.contDiffOn (mapsTo_univ _ _)
  have hsum : ∀ (c : Fin 2 → Bool) (x : X) (r : ℝ), x ∈ U → 0 < r →
      (linearPullback axisEdge (H c 0) (x, r) + L c 1 (x, r) = Ke 0 (c 0) (x, r)) ∧
      (linearPullback axisEdge (H c 1) (x, r) + L c 0 (x, r) = Ke 1 (c 1) (x, r)) := by
    intro c x r hx hr
    have hz : ∀ (A : (X × ℝ) →L[ℝ] (X × ℝ) × (Unit → ℝ)) (z : X × ℝ),
        linearPullback A (fun _ => (0 : ((X × ℝ) × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ)) z = 0 :=
      fun A z => ContinuousAlternatingMap.ext fun v => rfl
    rcases hc : c 0 <;> rcases hc' : c 1 <;>
      simp only [H, L, Ke, hc, hc', cond_true, cond_false, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hz, zero_add, add_zero, linearPullback_comp]
    · exact ⟨trivial, h₂ x hx r hr.le⟩
    · exact ⟨by rw [he₀ x hx r hr, zero_add, hl₁ x hx r hr.le],
        by rw [he₁ x hx r hr, zero_add, hl₀ x hx r hr.le]⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨h₁ x hx r hr.le, trivial⟩
  have hedge : ∀ (c : Fin 2 → Bool) (j : Fin 2), ∀ y ∈ U ×ˢ univ.pi fun _ => Ioi (0 : ℝ),
      linearPullback (axisFace (edgeIndex j)) (H c j) y +
          linearPullback (heightParameter (edgeIndex j)) (L c j.rev) y =
        linearPullback (heightParameter (edgeIndex j)) (Ke j (c j)) y := by
    intro c j y hy
    rw [axisFace_eq_axisEdge_comp, ← linearPullback_comp]
    have hs := hsum c y.1 (y.2 (edgeIndex j)) hy.1 (hy.2 _ (mem_univ _))
    have h : linearPullback axisEdge (H c j) (heightParameter (edgeIndex j) y) +
        L c j.rev (heightParameter (edgeIndex j) y) =
          Ke j (c j) (heightParameter (edgeIndex j) y) := by
      revert hs hy
      revert j
      refine Fin.forall_fin_two.2 ⟨fun y _ hs => hs.1, fun y _ hs => hs.2⟩
    simp only [linearPullback, ← h]
    exact ContinuousAlternatingMap.ext fun v => rfl
  have hcorner : ∀ (c : Fin 2 → Bool) (y : X × ((∅ : Finset (Fin 2)) → ℝ)), y.1 ∈ U →
      ∑ j, linearPullback
        ((ContinuousLinearMap.fst ℝ X _).prod 0 : X × ((∅ : Finset (Fin 2)) → ℝ) →L[ℝ] X × ℝ)
          (L c j) y = linearPullback (ContinuousLinearMap.fst ℝ X _) (fun _ => 0) y := by
    intro c y hy
    have hsame : ∀ (g : Y → Y [⋀^Fin p]→L[ℝ] ℝ),
        linearPullback ((ContinuousLinearMap.fst ℝ X _).prod 0 :
          X × ((∅ : Finset (Fin 2)) → ℝ) →L[ℝ] X × ℝ) (linearPullback (π.comp inl) g) y =
        linearPullback ((ContinuousLinearMap.fst ℝ X _).prod 0 :
          X × ((∅ : Finset (Fin 2)) → ℝ) →L[ℝ] X × ℝ) (linearPullback (π.comp axisEdge) g) y :=
      fun g => ContinuousAlternatingMap.ext fun v => by
        simp only [linearPullback, inl, ContinuousAlternatingMap.compContinuousLinearMap_apply,
          comp_def, ContinuousLinearMap.comp_apply]
        rfl
    have k₂ : linearPullback ((ContinuousLinearMap.fst ℝ X _).prod 0 :
        X × ((∅ : Finset (Fin 2)) → ℝ) →L[ℝ] X × ℝ) (linearPullback (π.comp inl) g₂) y = 0 :=
      ContinuousAlternatingMap.ext fun v => congrArg (fun T : (X × ℝ) [⋀^Fin p]→L[ℝ] ℝ =>
        T fun i => ((v i).1, 0)) (h₂ y.1 hy 0 le_rfl)
    have k₁ : linearPullback ((ContinuousLinearMap.fst ℝ X _).prod 0 :
        X × ((∅ : Finset (Fin 2)) → ℝ) →L[ℝ] X × ℝ) (linearPullback (π.comp inl) g₁) y = 0 :=
      (hsame g₁).trans (ContinuousAlternatingMap.ext fun v =>
        congrArg (fun T : (X × ℝ) [⋀^Fin p]→L[ℝ] ℝ => T fun i => ((v i).1, 0))
          (h₁ y.1 hy 0 le_rfl))
    have kl : ∀ (K : X × ℝ → (X × ℝ) [⋀^Fin p]→L[ℝ] ℝ) (K' : X × ℝ → (X × ℝ) [⋀^Fin p]→L[ℝ] ℝ),
        K (y.1, 0) = K' (y.1, 0) → linearPullback ((ContinuousLinearMap.fst ℝ X _).prod 0 :
          X × ((∅ : Finset (Fin 2)) → ℝ) →L[ℝ] X × ℝ) K y =
        linearPullback ((ContinuousLinearMap.fst ℝ X _).prod 0 :
          X × ((∅ : Finset (Fin 2)) → ℝ) →L[ℝ] X × ℝ) K' y := fun K K' h =>
      ContinuousAlternatingMap.ext fun v =>
        congrArg (fun T : (X × ℝ) [⋀^Fin p]→L[ℝ] ℝ => T fun i => ((v i).1, 0)) h
    have kz : linearPullback ((ContinuousLinearMap.fst ℝ X _).prod 0 :
        X × ((∅ : Finset (Fin 2)) → ℝ) →L[ℝ] X × ℝ) (fun _ => 0) y =
          (0 : (X × ((∅ : Finset (Fin 2)) → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) :=
      ContinuousAlternatingMap.ext fun v => rfl
    have kr : linearPullback (ContinuousLinearMap.fst ℝ X _) (fun _ => 0) y =
        (0 : (X × ((∅ : Finset (Fin 2)) → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) :=
      ContinuousAlternatingMap.ext fun v => rfl
    rw [Fin.sum_univ_two, kr]
    rcases hc : c 0 <;> rcases hc' : c 1 <;>
      simp only [L, hc, hc', cond_true, cond_false, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, k₁, k₂, kz, add_zero]
    rw [kl _ _ (hl₀ y.1 hy 0 le_rfl), kl _ _ (hl₁ y.1 hy 0 le_rfl), k₁, ← hsame g₂, k₂, add_zero]
  obtain ⟨F, hF, hquad, hedgeF, hzero, hrest, hrest0⟩ :=
    exists_isSharp_of_axes hU hδ₀.le hδ hH hL hedge hcorner
  refine ⟨F, hF, ⟨fun z h h' => ?_, fun z h h' => ?_, fun z h h' => ?_, fun z h h' => ?_⟩,
    fun z hzU h h' => ?_, fun z hzU h h' => ?_, fun z hzU h => ?_⟩
  · rw [hquad z (Fin.forall_fin_two.2 ⟨h.ne', h'.ne'⟩)]
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp [Fin.sum_univ_two, H, h, h', linearPullback, comp_def, signedAxis, axisIndex,
      axisCoordinates, signedProjection]
  · rw [hquad z (Fin.forall_fin_two.2 ⟨h.ne, h'.ne⟩)]
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp [Fin.sum_univ_two, H, h.not_gt, h'.not_gt, linearPullback, comp_def, signedAxis,
      axisIndex, axisCoordinates, signedProjection]
  · rw [hquad z (Fin.forall_fin_two.2 ⟨h.ne', h'.ne⟩)]
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp [Fin.sum_univ_two, H, h, h'.not_gt, linearPullback]
  · have hd : (fun i => decide (0 < z.2 i)) = ![false, true] :=
      funext (Fin.forall_fin_two.2 ⟨decide_eq_false h.not_gt, decide_eq_true h'⟩)
    rw [hquad z (Fin.forall_fin_two.2 ⟨h.ne, h'.ne'⟩), Fin.sum_univ_two, hd]
    simp [H]
  · have hd : decide (0 < z.2 1) = true := decide_eq_true h'
    have hA : ∀ y, π (inl (signedParameter 1 true y)) = π (quadrantPoint 0 1 y) := fun y =>
      congrArg π (Prod.ext (Prod.ext rfl (by simp [inl, signedParameter, signedProjection,
        edgeIndex])) (funext fun _ => by simp [inl]))
    constructor
    · rw [hedgeF 1 z h'.ne' h, hd]
      exact ContinuousAlternatingMap.ext fun v => by simp [Ke, linearPullback, comp_def, hA]
    · rw [strataDeriv_eq_of_eqOn hU ((π.comp inl).comp (heightParameter (edgeIndex 1))) (K := g₁)
        (fun y hy => (hrest 1 true hy).trans (congrFun (linearPullback_comp _ _ _) y)) hzU
        (Fin.forall_fin_two.2 ⟨by simp [h], by simp [h'.ne']⟩)
        (fun i => by rw [Finset.mem_singleton.1 i.2, hd]) (hg₁.differentiable (by simp) _)]
      exact congrArg (fun A => linearPullback A (extDeriv g₁) z) (ContinuousLinearMap.ext hA)
  · have hd : decide (0 < z.2 0) = false := decide_eq_false h.not_gt
    have hA : ∀ y, π (axisEdge (signedParameter 0 false y)) = π (quadrantPoint (-1) 0 y) :=
      fun y => congrArg π (Prod.ext (Prod.ext rfl (by simp))
        (funext fun _ => by simp [signedParameter, signedProjection, edgeIndex]))
    constructor
    · rw [hedgeF 0 z h.ne h', hd]
      exact congrArg (fun A => linearPullback A g₂ z) (ContinuousLinearMap.ext hA :
        (π.comp axisEdge).comp (signedParameter 0 false) = π.comp (quadrantPoint (-1) 0))
    · rw [strataDeriv_eq_of_eqOn hU ((π.comp axisEdge).comp (heightParameter (edgeIndex 0)))
        (K := g₂) (fun y hy => (hrest 0 false hy).trans (congrFun (linearPullback_comp _ _ _) y))
        hzU (Fin.forall_fin_two.2 ⟨by simp [h.ne], by simp [h']⟩)
        (fun i => by rw [Finset.mem_singleton.1 i.2, hd]) (hg₂.differentiable (by simp) _)]
      exact congrArg (fun A => linearPullback A (extDeriv g₂) z) (ContinuousLinearMap.ext hA)
  · have hzero' : ∀ (S : Finset (Fin 2)) (c : S → Bool), (∀ i, i ∈ S ↔ z.2 i ≠ 0) →
        (∀ i : S, c i = decide (0 < z.2 i)) →
        EqOn (linearPullback (signedHeights S c) F) (fun _ => 0)
          (U ×ˢ univ.pi fun _ => Ioi 0) → SeamRegularisation.strataDeriv F z = 0 :=
      fun S c hS hc he => by
        rw [strataDeriv_eq_of_eqOn hU (ContinuousLinearMap.id ℝ (X × (S → ℝ))) (K := fun _ => 0)
          (fun y hy => (he hy).trans (ContinuousAlternatingMap.ext fun v => rfl)) hzU hS hc
          (differentiableAt_const _)]
        refine ContinuousAlternatingMap.ext fun v => ?_
        simp [linearPullback, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · have hd : decide (0 < z.2 1) = false := decide_eq_false h'.not_gt
      refine ⟨?_, hzero' {1} (fun _ => false) (Fin.forall_fin_two.2 ⟨by simp [h],
        by simp [h'.ne]⟩) (fun i => by rw [Finset.mem_singleton.1 i.2, hd])
        fun y hy => (hrest 1 false hy).trans (ContinuousAlternatingMap.ext fun v => rfl)⟩
      rw [hedgeF 1 z h'.ne h, hd]
      exact ContinuousAlternatingMap.ext fun v => rfl
    · have hd : decide (0 < z.2 0) = true := decide_eq_true h
      refine ⟨?_, hzero' {0} (fun _ => true) (Fin.forall_fin_two.2 ⟨by simp [h.ne'],
        by simp [h']⟩) (fun i => by rw [Finset.mem_singleton.1 i.2, hd])
        fun y hy => (hrest 0 true hy).trans (ContinuousAlternatingMap.ext fun v => rfl)⟩
      rw [hedgeF 0 z h.ne' h', hd]
      exact ContinuousAlternatingMap.ext fun v => rfl
    · refine ⟨?_, hzero' ∅ isEmptyElim (Fin.forall_fin_two.2 ⟨by simp [h], by simp [h']⟩)
        (fun i => isEmptyElim i)
        fun y hy => (hrest0 hy).trans (ContinuousAlternatingMap.ext fun v => rfl)⟩
      rw [hzero z (Fin.forall_fin_two.2 ⟨h, h'⟩)]
      exact ContinuousAlternatingMap.ext fun v => rfl

end QuantisationTheory.BVBFV

end
