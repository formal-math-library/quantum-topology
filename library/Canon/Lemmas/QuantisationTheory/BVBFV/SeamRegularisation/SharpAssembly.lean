/-
Forms of sharp orders with two heights, assembled from their axes.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SharpAxes

/-!
# Forms assembled from axes

Sides along two axes, with one form on each edge and one at the corner which they give from every
quadrant next to it, are the restrictions of a form of sharp orders with two heights.  On a
stratum the differential of such a form is that of any form which restricts to it there.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_isSharp_of_axes`: the assembled form.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSharp.extDeriv_eq_strataDeriv`: off the strata.
* `QuantisationTheory.BVBFV.SeamRegularisation.strataDeriv_eq_of_eqOn`: on a stratum.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} {p : ℕ} {δ : ℝ}
  {κ : Type*} {b : Basis κ ℝ X}

section Strata

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}

omit [Fintype ι] in
/-- The signed inclusion inverts the signed heights off the other strata. -/
theorem signedHeights_signedProjection {S : Finset ι} (c : S → Bool) {z : X × (ι → ℝ)}
    (hz : ∀ i ∉ S, z.2 i = 0) : signedHeights S c (signedProjection S c z) = z := by
  rw [signedHeights_apply]
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i ∈ S
  · by_cases hc : c ⟨i, hi⟩ <;> simp [signedProjection, hi, hc]
  · simp [hi, hz i hi]

omit [Fintype ι] [DecidableEq ι] in
/-- The signed heights of a point of a stratum are positive. -/
theorem signedProjection_pos {S : Finset ι} {c : S → Bool} {z : X × (ι → ℝ)}
    (hS : ∀ i : S, z.2 i ≠ 0) (hc : ∀ i : S, c i = decide (0 < z.2 i)) (i : S) :
    0 < (signedProjection S c z).2 i := by
  rcases (hS i).lt_or_gt with h | h <;> simp [signedProjection, hc i, h, h.not_gt]

/-- A form of sharp orders is smooth off the strata. -/
theorem IsSharp.contDiffOn_offStrata (h : IsSharp b U δ F) :
    ContDiffOn ℝ ∞ F (U ×ˢ univ.pi fun _ => {a : ℝ | a ≠ 0}) := by
  intro z hz
  let c : ↥(Finset.univ : Finset ι) → Bool := fun i => decide (0 < z.2 i)
  have hO : IsOpen (U ×ˢ univ.pi fun _ : (Finset.univ : Finset ι) => Ioi (0 : ℝ)) :=
    h.isOpen.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
  have hzp : signedProjection Finset.univ c z ∈ U ×ˢ univ.pi fun _ => Ioi (0 : ℝ) :=
    ⟨hz.1, fun i _ => signedProjection_pos (S := Finset.univ) (c := c)
      (fun i => hz.2 i.1 (mem_univ _)) (fun _ => rfl) i⟩
  have hid : F = linearPullback (signedProjection Finset.univ c)
      (linearPullback (signedHeights Finset.univ c) F) := funext fun y =>
    ContinuousAlternatingMap.ext fun v => by
      simp [linearPullback, comp_def,
        signedHeights_signedProjection c (z := y) fun i hi => absurd (Finset.mem_univ i) hi,
        fun w => signedHeights_signedProjection c (z := w) fun i hi =>
          absurd (Finset.mem_univ i) hi]
  rw [hid]
  exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM (signedProjection Finset.univ c) :
      ((X × (↥(Finset.univ : Finset ι) → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ]
        (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ).contDiff.contDiffAt.comp z
    (((h.smooth Finset.univ c).contDiffAt (hO.mem_nhds hzp)).comp z
      (signedProjection (X := X) Finset.univ c).contDiff.contDiffAt)).contDiffWithinAt

/-- **Off the strata** its differential is the differential formed on the stratum. -/
theorem IsSharp.extDeriv_eq_strataDeriv (h : IsSharp b U δ F) {z : X × (ι → ℝ)} (hzU : z.1 ∈ U)
    (hz : ∀ i, z.2 i ≠ 0) : extDeriv F z = SeamRegularisation.strataDeriv F z := by
  classical
  let c : ↥(Finset.univ : Finset ι) → Bool := fun i => decide (0 < z.2 i)
  set y := signedProjection Finset.univ c z
  have hy : signedHeights Finset.univ c y = z :=
    signedHeights_signedProjection c fun i hi => absurd (Finset.mem_univ i) hi
  have hd : DifferentiableAt ℝ F z :=
    (h.contDiffOn_offStrata.contDiffAt ((h.isOpen.prod (isOpen_set_pi finite_univ fun _ _ =>
      isOpen_ne)).mem_nhds ⟨hzU, fun i _ => hz i⟩)).differentiableAt (by simp)
  refine ContinuousAlternatingMap.ext fun v => ?_
  have e := congrArg (fun A => A fun k => signedProjection Finset.univ c (v k))
    (linearPullback_strataDeriv (F := F) Finset.univ c
      (fun i => signedProjection_pos (fun i => hz i) (fun _ => rfl) i) (y := y))
  rw [extDeriv_linearPullback (signedHeights Finset.univ c) (x := y) (hy.symm ▸ hd)] at e
  simp only [linearPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_def,
    fun w => signedHeights_signedProjection c (z := w) fun i hi => absurd (Finset.mem_univ i) hi,
    y] at e
  exact e.symm

/-- **On a stratum** the differential is that of a form which restricts to it there. -/
theorem strataDeriv_eq_of_eqOn (hU : IsOpen U) {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {S : Finset ι} {c : S → Bool} (A : X × (S → ℝ) →L[ℝ] Y)
    {K : Y → Y [⋀^Fin p]→L[ℝ] ℝ}
    (he : EqOn (linearPullback (signedHeights S c) F) (linearPullback A K)
      (U ×ˢ univ.pi fun _ => Ioi 0)) {z : X × (ι → ℝ)} (hzU : z.1 ∈ U)
    (hS : ∀ i, i ∈ S ↔ z.2 i ≠ 0) (hc : ∀ i : S, c i = decide (0 < z.2 i))
    (hK : DifferentiableAt ℝ K (A (signedProjection S c z))) :
    SeamRegularisation.strataDeriv F z =
      linearPullback (A.comp (signedProjection S c)) (extDeriv K) z := by
  classical
  have hT : (Finset.univ.filter fun i => z.2 i ≠ 0) = S := Finset.ext fun i => by simp [hS i]
  subst hT
  obtain rfl : c = fun i => decide (0 < z.2 i.1) := funext hc
  let T := Finset.univ.filter fun i => z.2 i ≠ 0
  let c : T → Bool := fun i => decide (0 < z.2 i)
  have hy : signedProjection T c z ∈ U ×ˢ univ.pi fun _ => Ioi (0 : ℝ) :=
    ⟨hzU, fun i _ => signedProjection_pos (fun i => (hS i).1 i.2) (fun _ => rfl) i⟩
  have hO : IsOpen (U ×ˢ univ.pi fun _ : T => Ioi (0 : ℝ)) :=
    hU.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
  have hev : linearPullback (signedHeights T c) F =ᶠ[𝓝 (signedProjection T c z)]
      linearPullback A K := eventually_of_mem (hO.mem_nhds hy) fun y hy => he hy
  have hd := hev.extDeriv_eq
  rw [extDeriv_linearPullback A hK] at hd
  simp only [SeamRegularisation.strataDeriv]
  simp only [T, c] at hd
  rw [hd]
  exact ContinuousAlternatingMap.ext fun _ => rfl

end Strata

section Axes

variable (c : Fin 2 → Bool) (j : Fin 2) (s : Bool)

/-- The other height as parameter and the height `j`, with signs. -/
def signedAxis : X × (Fin 2 → ℝ) →L[ℝ] (X × ℝ) × (Unit → ℝ) :=
  (axisCoordinates (axisIndex j) (axisIndex j.rev)).comp
    (signedProjection Finset.univ fun i => c i.1)

/-- The height `j`, with a sign, as parameter. -/
def signedParameter : X × (Fin 2 → ℝ) →L[ℝ] X × ℝ :=
  (heightParameter (edgeIndex j)).comp (signedProjection {j} fun _ => s)

variable {H : (Fin 2 → Bool) → Fin 2 →
    (X × ℝ) × (Unit → ℝ) → ((X × ℝ) × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}
  {L : (Fin 2 → Bool) → Fin 2 → X × ℝ → (X × ℝ) [⋀^Fin p]→L[ℝ] ℝ}
  {Ke : Fin 2 → Bool → X × ℝ → (X × ℝ) [⋀^Fin p]→L[ℝ] ℝ}
  {Kc : X → X [⋀^Fin p]→L[ℝ] ℝ}

/-- **A form assembled from axes.**  It has sharp orders, on the quadrants it is the sum of the
axes, on the edges and at the corner the given forms. -/
theorem exists_isSharp_of_axes (hU : IsOpen U) (hδ₀ : 0 ≤ δ) (hδ : δ < 1)
    (hH : ∀ c j, HasSideLimit (b.prod (Basis.singleton Unit ℝ)) (U ×ˢ univ) δ (H c j) (L c j))
    (hL : ∀ c j, ContDiffOn ℝ ∞ (L c j) (U ×ˢ univ))
    (hedge : ∀ (c : Fin 2 → Bool) (j : Fin 2), ∀ y ∈ U ×ˢ univ.pi fun _ => Ioi (0 : ℝ),
      linearPullback (axisFace (edgeIndex j)) (H c j) y +
          linearPullback (heightParameter (edgeIndex j)) (L c j.rev) y =
        linearPullback (heightParameter (edgeIndex j)) (Ke j (c j)) y)
    (hcorner : ∀ (c : Fin 2 → Bool) (y : X × ((∅ : Finset (Fin 2)) → ℝ)), y.1 ∈ U →
      ∑ j, linearPullback
        ((ContinuousLinearMap.fst ℝ X _).prod 0 : X × ((∅ : Finset (Fin 2)) → ℝ) →L[ℝ] X × ℝ)
          (L c j) y = linearPullback (ContinuousLinearMap.fst ℝ X _) Kc y) :
    ∃ F : X × (Fin 2 → ℝ) → (X × (Fin 2 → ℝ)) [⋀^Fin p]→L[ℝ] ℝ, IsSharp b U δ F ∧
      (∀ z, (∀ i, z.2 i ≠ 0) → F z = ∑ j, linearPullback
        (signedAxis (fun i => decide (0 < z.2 i)) j)
          (H (fun i => decide (0 < z.2 i)) j) z) ∧
      (∀ j z, z.2 j ≠ 0 → z.2 j.rev = 0 →
        F z = linearPullback (signedParameter j (decide (0 < z.2 j)))
          (Ke j (decide (0 < z.2 j))) z) ∧
      (∀ z, (∀ i, z.2 i = 0) → F z = linearPullback (ContinuousLinearMap.fst ℝ X _) Kc z) ∧
      (∀ j (s : Bool), EqOn (linearPullback (signedHeights {j} fun _ => s) F)
        (linearPullback (heightParameter (edgeIndex j)) (Ke j s))
          (U ×ˢ univ.pi fun _ => Ioi 0)) ∧
      EqOn (linearPullback (signedHeights ∅ isEmptyElim) F)
        (linearPullback (ContinuousLinearMap.fst ℝ X _) Kc) (U ×ˢ univ.pi fun _ => Ioi 0) := by
  classical
  set F : X × (Fin 2 → ℝ) → (X × (Fin 2 → ℝ)) [⋀^Fin p]→L[ℝ] ℝ := fun z =>
    if ∀ i, z.2 i ≠ 0 then ∑ j, linearPullback
      (signedAxis (fun i => decide (0 < z.2 i)) j) (H (fun i => decide (0 < z.2 i)) j) z
    else if z.2 0 ≠ 0 then linearPullback (signedParameter 0 (decide (0 < z.2 0)))
      (Ke 0 (decide (0 < z.2 0))) z
    else if z.2 1 ≠ 0 then linearPullback (signedParameter 1 (decide (0 < z.2 1)))
      (Ke 1 (decide (0 < z.2 1))) z
    else linearPullback (ContinuousLinearMap.fst ℝ X _) Kc z
  have hquad : ∀ z : X × (Fin 2 → ℝ), (∀ i, z.2 i ≠ 0) → F z = ∑ j, linearPullback
      (signedAxis (fun i => decide (0 < z.2 i)) j) (H (fun i => decide (0 < z.2 i)) j) z :=
    fun z hz => if_pos hz
  have hedge' : ∀ j (z : X × (Fin 2 → ℝ)), z.2 j ≠ 0 → z.2 j.rev = 0 →
      F z = linearPullback (signedParameter j (decide (0 < z.2 j)))
        (Ke j (decide (0 < z.2 j))) z := fun j z hj hr => by
    have h : ¬∀ i, z.2 i ≠ 0 := fun h => h _ hr
    simp only [F, if_neg h]
    revert hj hr
    refine Fin.cases (fun hj hr => ?_) (fun i hj hr => ?_) j
    · rw [if_pos hj]
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [if_neg (show ¬z.2 0 ≠ 0 from not_not.2 hr), if_pos (show z.2 1 ≠ 0 from hj)]
      rfl
  have hzero : ∀ z : X × (Fin 2 → ℝ), (∀ i, z.2 i = 0) →
      F z = linearPullback (ContinuousLinearMap.fst ℝ X _) Kc z := fun z hz => by
    simp [F, hz]
  have hsigns : ∀ (S : Finset (Fin 2)) (c : S → Bool) (y : X × (S → ℝ)), (∀ i, 0 < y.2 i) →
      ∀ i : S, decide (0 < (signedHeights S c y).2 i) = c i := fun S c y hy i => by
    rw [signedHeights_apply]
    by_cases hc : c i <;> simp [hc, hy i, (hy i).le]
  have hrest : ∀ (c : Fin 2 → Bool), ∀ y ∈ U ×ˢ univ.pi fun _ => Ioi (0 : ℝ),
      linearPullback (signedHeights Finset.univ fun i => c i.1) F y =
        ∑ j, linearPullback (axisCoordinates (axisIndex j) (axisIndex j.rev)) (H c j) y := by
    intro c y hy
    have hne : ∀ i, (signedHeights Finset.univ (fun i => c i.1) y).2 i ≠ 0 := fun i => by
      have hlt : (0 : ℝ) < y.2 ⟨i, Finset.mem_univ i⟩ := hy.2 _ (mem_univ _)
      have := hlt.ne'
      rw [signedHeights_apply]
      by_cases hc : c i <;> simp [hc, this]
    have hc : (fun i => decide (0 < (signedHeights Finset.univ (fun i => c i.1) y).2 i)) = c :=
      funext fun i => hsigns _ _ y (fun i => hy.2 i (mem_univ _)) ⟨i, Finset.mem_univ i⟩
    have hcs : (fun i : (Finset.univ : Finset (Fin 2)) =>
        decide (0 < (signedHeights Finset.univ (fun i => c i.1) y).2 i.1)) = fun i => c i.1 :=
      funext fun i => congrFun hc i.1
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [linearPullback, hquad _ hne, hc, hcs, signedAxis,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.sum_apply,
      comp_def, ContinuousLinearMap.comp_apply, signedProjection_signedHeights]
  have hrest1 : ∀ j (s : Bool), EqOn (linearPullback (signedHeights {j} fun _ => s) F)
      (linearPullback (heightParameter (edgeIndex j)) (Ke j s)) (U ×ˢ univ.pi fun _ => Ioi 0) :=
    fun j s y hy => by
    have hyj : 0 < y.2 (edgeIndex j) := hy.2 _ (mem_univ _)
    have hj : (signedHeights {j} (fun _ => s) y).2 j ≠ 0 := by
      rw [signedHeights_apply]
      cases s <;> simp [show (⟨j, _⟩ : ({j} : Finset (Fin 2))) = edgeIndex j from rfl, hyj.ne']
    have hr : (signedHeights {j} (fun _ => s) y).2 j.rev = 0 := by
      rw [signedHeights_apply]
      exact dif_neg (by simp only [Finset.mem_singleton]; clear! s y; revert j; decide)
    have hs : decide (0 < (signedHeights {j} (fun _ => s) y).2 j) = s :=
      hsigns _ _ y (fun i => hy.2 i (mem_univ _)) (edgeIndex j)
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [linearPullback, hedge' j _ hj hr, hs, signedParameter,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_def,
      ContinuousLinearMap.comp_apply, signedProjection_signedHeights]
  have hrest0 : ∀ (c : (∅ : Finset (Fin 2)) → Bool) (y : X × ((∅ : Finset (Fin 2)) → ℝ)),
      linearPullback (signedHeights ∅ c) F y =
        linearPullback (ContinuousLinearMap.fst ℝ X _) Kc y := fun c y => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [linearPullback, hzero _ fun i => by simp [signedHeights_apply]]
    simp [linearPullback, comp_def, signedHeights_apply]
  refine ⟨F, isSharp_of_axes hU hδ₀ hδ hH hL hrest (fun c j y hy => ?_) (fun c y hy => ?_),
    hquad, hedge', hzero, hrest1, fun y _ => hrest0 _ y⟩
  · have he : (fun i : ({j} : Finset (Fin 2)) => c i.1) = fun _ => c j :=
      funext fun i => by rw [Finset.mem_singleton.1 i.2]
    rw [he, hrest1 j (c j) hy, hedge c j y hy]
  · rw [hrest0, hcorner c y hy]

end Axes

end QuantisationTheory.BVBFV.SeamRegularisation

end
