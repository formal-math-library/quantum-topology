/-
Slices of forms on products with tangent vectors of the other factor fixed.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.Integral.Fubini
import Canon.Lemmas.Manifold.ProductForm.Slots

/-!
# Slices of a form on a product

For a form `Θ` on `X × Y`, a point `y` of `Y` and tangent vectors `w` at `y`, the slice
`Manifold.sliceLeft` is the form on `X` whose value on `u` is that of `Θ` on `u` followed by `w`;
`Manifold.sliceRight` exchanges the factors, keeping the order of the arguments.

* `Manifold.extDeriv_apply_prod`: `dΘ` on vectors of `X` followed by vectors of `Y`.
* `Manifold.sliceLeft_eq_det_smul`, `Manifold.sliceRight_eq_det_smul`: dependence on the fixed
  vectors when their number is the dimension.
* `Manifold.continuousOn_extDeriv_sliceLeft`: continuity in charts of the derivative of slices.
-/

open scoped Manifold ContDiff Topology
open Module Set Function Filter ContinuousAlternatingMap

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a k l m q : ℕ}

omit [IsManifold I ∞ M] in
/-- Near a point of the image of a chart, the exterior derivative within the range of the model is
that within the image of the chart. -/
theorem extDerivWithin_target_eq {f : E → E [⋀^Fin k]→L[ℝ] V} {c : M} {z : E}
    (hz : z ∈ (extChartAt I c).target) (hf : DifferentiableWithinAt ℝ f (range I) z) :
    extDerivWithin f (range I) z = extDerivWithin f (extChartAt I c).target z :=
  congrArg alternatizeUncurryFin
    ((hf.hasFDerivWithinAt.mono (extChartAt_target_subset_range c)).fderivWithin
      (uniqueDiffOn_extChartAt_target c z hz)).symm

variable (Θ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] V)

/-- The slice at `y` of a form on `M × N`, with the tangent vectors `w` of `N` put last. -/
def sliceLeft (h : k + q = m) (y : N) (w : Fin q → TangentSpace J y) :
    (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V := fun x =>
  show E [⋀^Fin k]→L[ℝ] V from
    insertSlots (ContinuousLinearMap.inl ℝ E F) (appendSlots h)
      (ContinuousLinearMap.inr ℝ E F ∘ (show Fin q → F from w))
      (show (E × F) [⋀^Fin m]→L[ℝ] V from Θ (x, y))

/-- The slice at `x` of a form on `M × N`, with the tangent vectors `v` of `M` put first. -/
def sliceRight (h : a + l = m) (x : M) (v : Fin a → TangentSpace I x) :
    (y : N) → TangentSpace J y [⋀^Fin l]→L[ℝ] V := fun y =>
  show F [⋀^Fin l]→L[ℝ] V from
    insertSlots (ContinuousLinearMap.inr ℝ E F) (prependSlots h)
      (ContinuousLinearMap.inl ℝ E F ∘ (show Fin a → E from v))
      (show (E × F) [⋀^Fin m]→L[ℝ] V from Θ (x, y))

variable {Θ}

/-- The vectors of a product made of vectors of the factors in given places. -/
def elimVectors {x : M} {y : N} (h : a + q = m) (v : Fin a → TangentSpace I x)
    (w : Fin q → TangentSpace J y) : Fin m → TangentSpace (I.prod J) (x, y) := fun i =>
  Sum.elim (fun b => ((v b, 0) : E × F)) (fun b => ((0, w b) : E × F)) ((appendSlots h).symm i)

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The value of a slice with the vectors of the second factor fixed. -/
theorem sliceLeft_apply (h : k + q = m) (x : M) (y : N) (u : Fin k → TangentSpace I x)
    (w : Fin q → TangentSpace J y) : sliceLeft Θ h y w x u = Θ (x, y) (elimVectors h u w) := by
  show Θ (x, y) _ = Θ (x, y) _
  congr 1

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The value of a slice with the vectors of the first factor fixed. -/
theorem sliceRight_apply (h : a + l = m) (x : M) (y : N) (v : Fin a → TangentSpace I x)
    (u : Fin l → TangentSpace J y) : sliceRight Θ h x v y u = Θ (x, y) (elimVectors h v u) := by
  show Θ (x, y) _ = Θ (x, y) _
  congr 1
  exact elim_comp_prependSlots h _ _

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The frames of a product are vectors in given places. -/
theorem concatFrame_eq_elimVectors [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {x : M} {y : N}
    (v : Fin (finrank ℝ E) → TangentSpace I x) (w : Fin (finrank ℝ F) → TangentSpace J y)
    (h : a + q = m) (ha : a = finrank ℝ E) (hq : q = finrank ℝ F) (hm : m = finrank ℝ (E × F)) :
    (fun i => concatFrame v w (Fin.cast hm i)) =
      elimVectors h (fun i => v (Fin.cast ha i)) (fun i => w (Fin.cast hq i)) := by
  subst ha hq hm
  rfl

/-- A slice with fixed vectors, read in a chart, is the form read in the product chart with the
coordinates of the vectors fixed. -/
theorem formInChartB_sliceLeft (h : k + q = m) {c : M} {c' y : N} (w : Fin q → F) {z : E}
    (hz : z ∈ (extChartAt I c).target) (hy : y ∈ (extChartAt J c').source) :
    formInChartB I c (sliceLeft Θ h y fun b => tangentCoordChange J c' y y (w b)) z =
      insertSlots (ContinuousLinearMap.inl ℝ E F) (appendSlots h)
        (ContinuousLinearMap.inr ℝ E F ∘ w)
        (formInChartB (I.prod J) (c, c') Θ (z, extChartAt J c' y)) := by
  set p : M := (extChartAt I c).symm z
  have hp : p ∈ (extChartAt I c).source := (extChartAt I c).map_target hz
  have hsymm : (extChartAt (I.prod J) (c, c')).symm (z, extChartAt J c' y) = (p, y) := by
    rw [extChartAt_prod]
    exact Prod.ext rfl ((extChartAt J c').left_inv hy)
  have hc : formInChartB (I.prod J) (c, c') Θ (z, extChartAt J c' y) =
      (show (E × F) [⋀^Fin m]→L[ℝ] V from Θ (p, y)).compContinuousLinearMap
        (tangentCoordChange (I.prod J) (c, c') (p, y) (p, y)) := by
    rw [formInChartB, hsymm]
    rfl
  have ht := tangentCoordChange_prod (I := I) (J := J) (p := (c, c')) (q := (p, y)) (z := (p, y))
    ⟨hp, mem_extChartAt_source p⟩ ⟨hy, mem_extChartAt_source y⟩
  ext u
  rw [hc, insertSlots_apply, compContinuousLinearMap_apply, ht]
  show Θ (p, y) _ = Θ (p, y) _
  congr 1
  funext i
  simp only [comp_apply]
  cases (appendSlots h).symm i <;> simp [p]
  all_goals rfl

/-- A slice with fixed vectors, read in a chart, is the form read in the product chart with the
coordinates of the vectors fixed. -/
theorem formInChartB_sliceRight (h : a + l = m) {c x : M} {c' : N} (v : Fin a → E) {z : F}
    (hz : z ∈ (extChartAt J c').target) (hx : x ∈ (extChartAt I c).source) :
    formInChartB J c' (sliceRight Θ h x fun b => tangentCoordChange I c x x (v b)) z =
      insertSlots (ContinuousLinearMap.inr ℝ E F) (prependSlots h)
        (ContinuousLinearMap.inl ℝ E F ∘ v)
        (formInChartB (I.prod J) (c, c') Θ (extChartAt I c x, z)) := by
  set p : N := (extChartAt J c').symm z
  have hp : p ∈ (extChartAt J c').source := (extChartAt J c').map_target hz
  have hsymm : (extChartAt (I.prod J) (c, c')).symm (extChartAt I c x, z) = (x, p) := by
    rw [extChartAt_prod]
    exact Prod.ext ((extChartAt I c).left_inv hx) rfl
  have hc : formInChartB (I.prod J) (c, c') Θ (extChartAt I c x, z) =
      (show (E × F) [⋀^Fin m]→L[ℝ] V from Θ (x, p)).compContinuousLinearMap
        (tangentCoordChange (I.prod J) (c, c') (x, p) (x, p)) := by
    rw [formInChartB, hsymm]
    rfl
  have ht := tangentCoordChange_prod (I := I) (J := J) (p := (c, c')) (q := (x, p)) (z := (x, p))
    ⟨hx, mem_extChartAt_source x⟩ ⟨hp, mem_extChartAt_source p⟩
  ext u
  rw [hc, insertSlots_apply, compContinuousLinearMap_apply, ht]
  show Θ (x, p) _ = Θ (x, p) _
  congr 1
  funext i
  simp only [comp_apply]
  cases (prependSlots h).symm i <;> simp [p]
  all_goals rfl

/-- The slices of a smooth form with fixed vectors are smooth. -/
theorem isSmoothForm_sliceLeft (hΘ : IsSmoothForm (I.prod J) Θ) (h : k + q = m) (y : N)
    (w : Fin q → TangentSpace J y) : IsSmoothForm I (sliceLeft Θ h y w) := by
  intro c
  have hsub : ∀ z ∈ (extChartAt I c).target,
      (z, extChartAt J y y) ∈ (extChartAt (I.prod J) (c, y)).target := fun z hz => by
    rw [extChartAt_prod]
    exact ⟨hz, mem_extChartAt_target y⟩
  refine ((insertSlots (ContinuousLinearMap.inl ℝ E F) (appendSlots h)
    (ContinuousLinearMap.inr ℝ E F ∘ (show Fin q → F from w))).contDiff.comp_contDiffOn
      ((hΘ (c, y)).comp (contDiffOn_id.prodMk contDiffOn_const) hsub)).congr fun z hz => ?_
  refine Eq.trans ?_ (formInChartB_sliceLeft h (show Fin q → F from w) hz (mem_extChartAt_source y))
  congr 2
  funext b
  exact (tangentCoordChange_self (I := J) (v := (show F from w b)) (mem_extChartAt_source y)).symm

/-- The slices of a smooth form with fixed vectors are smooth. -/
theorem isSmoothForm_sliceRight (hΘ : IsSmoothForm (I.prod J) Θ) (h : a + l = m) (x : M)
    (v : Fin a → TangentSpace I x) : IsSmoothForm J (sliceRight Θ h x v) := by
  intro c'
  have hsub : ∀ z ∈ (extChartAt J c').target,
      (extChartAt I x x, z) ∈ (extChartAt (I.prod J) (x, c')).target := fun z hz => by
    rw [extChartAt_prod]
    exact ⟨mem_extChartAt_target x, hz⟩
  refine ((insertSlots (ContinuousLinearMap.inr ℝ E F) (prependSlots h)
    (ContinuousLinearMap.inl ℝ E F ∘ (show Fin a → E from v))).contDiff.comp_contDiffOn
      ((hΘ (x, c')).comp (contDiffOn_const.prodMk contDiffOn_id) hsub)).congr fun z hz => ?_
  refine Eq.trans ?_ (formInChartB_sliceRight h (show Fin a → E from v) hz (mem_extChartAt_source x))
  congr 2
  funext b
  exact (tangentCoordChange_self (I := I) (v := (show E from v b)) (mem_extChartAt_source x)).symm

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- As many fixed vectors of the second factor as its dimension enter through their determinant. -/
theorem sliceLeft_eq_det_smul (h : k + q = m) (y : N)
    (b : Basis (Fin q) ℝ F) (w : Fin q → TangentSpace J y) :
    sliceLeft Θ h y w = b.det (show Fin q → F from w) •
      sliceLeft Θ h y (show Fin q → TangentSpace J y from b) := by
  funext x
  ext u
  refine (sliceLeft_apply h x y u w).trans ?_
  show _ = b.det (show Fin q → F from w) •
    sliceLeft Θ h y (show Fin q → TangentSpace J y from b) x u
  rw [sliceLeft_apply]
  have e := alternatingMap_eq_det_smul b (insertSlotsAlternating (ContinuousLinearMap.inr ℝ E F)
    (prependSlots h) (ContinuousLinearMap.inl ℝ E F ∘ (show Fin k → E from u))
    (show (E × F) [⋀^Fin m]→L[ℝ] V from Θ (x, y))) (show Fin q → F from w)
  refine Eq.trans ?_ (e.trans ?_)
  · show Θ (x, y) _ = Θ (x, y) _
    congr 1
    exact (elim_comp_prependSlots h _ _).symm
  · congr 1
    show Θ (x, y) _ = Θ (x, y) _
    congr 1
    exact elim_comp_prependSlots h _ _

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- As many fixed vectors of the first factor as its dimension enter through their determinant. -/
theorem sliceRight_eq_det_smul (h : a + l = m) (x : M)
    (b : Basis (Fin a) ℝ E) (v : Fin a → TangentSpace I x) :
    sliceRight Θ h x v = b.det (show Fin a → E from v) •
      sliceRight Θ h x (show Fin a → TangentSpace I x from b) := by
  funext y
  ext u
  refine (sliceRight_apply h x y v u).trans ?_
  show _ = b.det (show Fin a → E from v) •
    sliceRight Θ h x (show Fin a → TangentSpace I x from b) y u
  rw [sliceRight_apply]
  exact alternatingMap_eq_det_smul b (insertSlotsAlternating (ContinuousLinearMap.inl ℝ E F)
    (appendSlots h) (ContinuousLinearMap.inr ℝ E F ∘ (show Fin l → F from u))
    (show (E × F) [⋀^Fin m]→L[ℝ] V from Θ (x, y))) (show Fin a → E from v)

variable (hΘ : IsSmoothForm (I.prod J) Θ)
include hΘ

/-- The derivative of a slice, read in charts, is that of the form read in the product chart. -/
theorem extDeriv_sliceLeft_apply_chart (h : k + q = m) {c x : M} {c' y : N}
    (hx : x ∈ (extChartAt I c).source) (hy : y ∈ (extChartAt J c').source) (v : Fin (k + 1) → E)
    (w : Fin q → F) :
    extDeriv I (sliceLeft Θ h y fun b => tangentCoordChange J c' y y (w b)) x
        (fun b => tangentCoordChange I c x x (v b)) =
      extDerivWithin (fun z => insertSlots (ContinuousLinearMap.inl ℝ E F) (appendSlots h)
        (ContinuousLinearMap.inr ℝ E F ∘ w)
        (formInChartB (I.prod J) (c, c') Θ (z, extChartAt J c' y)))
        (extChartAt I c).target (extChartAt I c x) v := by
  set S := sliceLeft Θ h y fun b => tangentCoordChange J c' y y (w b)
  have hS : IsSmoothForm I S := isSmoothForm_sliceLeft hΘ h y _
  have hz : extChartAt I c x ∈ (extChartAt I c).target := (extChartAt I c).map_source hx
  have hcongr : EqOn (formInChartB I c S) (fun z => insertSlots (ContinuousLinearMap.inl ℝ E F)
      (appendSlots h) (ContinuousLinearMap.inr ℝ E F ∘ w)
      (formInChartB (I.prod J) (c, c') Θ (z, extChartAt J c' y))) (extChartAt I c).target :=
    fun z hz => formInChartB_sliceLeft h w hz hy
  rw [extDerivWithin, ← fderivWithin_congr hcongr (hcongr hz)]
  show _ = extDerivWithin (formInChartB I c S) (extChartAt I c).target (extChartAt I c x) v
  rw [← extDerivWithin_target_eq hz (hS.differentiableWithinAt_of_mem_target c hz),
    ← formInChart_extDeriv hS c hz]
  show _ = extDeriv I S ((extChartAt I c).symm (extChartAt I c x)) _
  rw [(extChartAt I c).left_inv hx]
  rfl

/-- The derivative of a slice, read in charts, is that of the form read in the product chart. -/
theorem extDeriv_sliceRight_apply_chart (h : a + l = m) {c x : M} {c' y : N}
    (hx : x ∈ (extChartAt I c).source) (hy : y ∈ (extChartAt J c').source) (v : Fin a → E)
    (w : Fin (l + 1) → F) :
    extDeriv J (sliceRight Θ h x fun b => tangentCoordChange I c x x (v b)) y
        (fun b => tangentCoordChange J c' y y (w b)) =
      extDerivWithin (fun z => insertSlots (ContinuousLinearMap.inr ℝ E F) (prependSlots h)
        (ContinuousLinearMap.inl ℝ E F ∘ v)
        (formInChartB (I.prod J) (c, c') Θ (extChartAt I c x, z)))
        (extChartAt J c').target (extChartAt J c' y) w := by
  set S := sliceRight Θ h x fun b => tangentCoordChange I c x x (v b)
  have hS : IsSmoothForm J S := isSmoothForm_sliceRight hΘ h x _
  have hz : extChartAt J c' y ∈ (extChartAt J c').target := (extChartAt J c').map_source hy
  have hcongr : EqOn (formInChartB J c' S) (fun z => insertSlots (ContinuousLinearMap.inr ℝ E F)
      (prependSlots h) (ContinuousLinearMap.inl ℝ E F ∘ v)
      (formInChartB (I.prod J) (c, c') Θ (extChartAt I c x, z))) (extChartAt J c').target :=
    fun z hz => formInChartB_sliceRight h v hz hx
  rw [extDerivWithin, ← fderivWithin_congr hcongr (hcongr hz)]
  show _ = extDerivWithin (formInChartB J c' S) (extChartAt J c').target (extChartAt J c' y) w
  rw [← extDerivWithin_target_eq hz (hS.differentiableWithinAt_of_mem_target c' hz),
    ← formInChart_extDeriv hS c' hz]
  show _ = extDeriv J S ((extChartAt J c').symm (extChartAt J c' y)) _
  rw [(extChartAt J c').left_inv hy]
  rfl

/-- **The exterior derivative on a product**, on vectors of the first factor followed by vectors of
the second: the derivative of the slice in the first variable plus, with the sign of the number of
the first vectors, that of the slice in the second. -/
theorem extDeriv_apply_prod (hm : k + 1 + (l + 1) = m + 1) (hk : k + (l + 1) = m)
    (hl : k + 1 + l = m) (x : M) (y : N) (v : Fin (k + 1) → TangentSpace I x)
    (w : Fin (l + 1) → TangentSpace J y) :
    extDeriv (I.prod J) Θ (x, y) (elimVectors hm v w) =
      extDeriv I (sliceLeft Θ hk y w) x v +
        (-1 : ℝ) ^ (k + 1) • extDeriv J (sliceRight Θ hl x v) y w := by
  have hidv : (fun b => tangentCoordChange I x x x (show E from v b)) = v :=
    funext fun b => tangentCoordChange_self (I := I) (v := (show E from v b)) (mem_extChartAt_source x)
  have hidw : (fun b => tangentCoordChange J y y y (show F from w b)) = w :=
    funext fun b => tangentCoordChange_self (I := J) (v := (show F from w b)) (mem_extChartAt_source y)
  have hL := extDeriv_sliceLeft_apply_chart hΘ hk (mem_extChartAt_source x)
    (mem_extChartAt_source y) (show Fin (k + 1) → E from v) (show Fin (l + 1) → F from w)
  have hR := extDeriv_sliceRight_apply_chart hΘ hl (mem_extChartAt_source x)
    (mem_extChartAt_source y) (show Fin (k + 1) → E from v) (show Fin (l + 1) → F from w)
  rw [hidv, hidw] at hL hR
  rw [hL, hR]
  set f := formInChartB (I.prod J) (x, y) Θ
  have htgt : (extChartAt (I.prod J) (x, y)).target =
      (extChartAt I x).target ×ˢ (extChartAt J y).target := by
    rw [extChartAt_prod]; rfl
  have hpt : extChartAt (I.prod J) (x, y) (x, y) = (extChartAt I x x, extChartAt J y y) := by
    rw [extChartAt_prod]; rfl
  have hd := hΘ.differentiableWithinAt (x, y)
  show extDerivWithin f (range (I.prod J)) (extChartAt (I.prod J) (x, y) (x, y)) _ = _
  rw [extDerivWithin_target_eq (mem_extChartAt_target (x, y)) hd]
  have hd' := hd.mono (extChartAt_target_subset_range (x, y))
  rw [htgt, hpt] at hd' ⊢
  refine Eq.trans ?_ (extDerivWithin_prod_append (f := f) hd'
    (uniqueDiffOn_extChartAt_target x _ (mem_extChartAt_target x))
    (uniqueDiffOn_extChartAt_target y _ (mem_extChartAt_target y))
    (mem_extChartAt_target x) (mem_extChartAt_target y) hm hk hl v w)
  congr 1

/-- The exterior derivative on a product, on vectors of the second factor alone. -/
theorem extDeriv_apply_prod_zero (hm : 0 + (l + 1) = m + 1) (hl : 0 + l = m) (x : M) (y : N)
    (v : Fin 0 → TangentSpace I x) (w : Fin (l + 1) → TangentSpace J y) :
    extDeriv (I.prod J) Θ (x, y) (elimVectors hm v w) =
      extDeriv J (sliceRight Θ hl x v) y w := by
  have hidw : (fun b => tangentCoordChange J y y y (show F from w b)) = w :=
    funext fun b => tangentCoordChange_self (I := J) (v := (show F from w b))
      (mem_extChartAt_source y)
  have hidv : (fun b => tangentCoordChange I x x x (show E from v b)) = v := funext fun b => b.elim0
  have hR := extDeriv_sliceRight_apply_chart hΘ hl (mem_extChartAt_source x)
    (mem_extChartAt_source y) (show Fin 0 → E from v) (show Fin (l + 1) → F from w)
  rw [hidv, hidw] at hR
  rw [hR]
  set f := formInChartB (I.prod J) (x, y) Θ
  have htgt : (extChartAt (I.prod J) (x, y)).target =
      (extChartAt I x).target ×ˢ (extChartAt J y).target := by
    rw [extChartAt_prod]; rfl
  have hpt : extChartAt (I.prod J) (x, y) (x, y) = (extChartAt I x x, extChartAt J y y) := by
    rw [extChartAt_prod]; rfl
  have hd := hΘ.differentiableWithinAt (x, y)
  show extDerivWithin f (range (I.prod J)) (extChartAt (I.prod J) (x, y) (x, y)) _ = _
  rw [extDerivWithin_target_eq (mem_extChartAt_target (x, y)) hd]
  have hd' := hd.mono (extChartAt_target_subset_range (x, y))
  rw [htgt, hpt] at hd' ⊢
  refine Eq.trans ?_ (extDerivWithin_prod_append_zero (f := f) hd'
    (uniqueDiffOn_extChartAt_target y _ (mem_extChartAt_target y)) (mem_extChartAt_target x)
    hm hl v w)
  congr 1

/-- The derivatives of the slices with fixed coordinate vectors are continuous in charts. -/
theorem continuousOn_extDeriv_sliceLeft (h : k + q = m) (c : M) (c' : N) (v : Fin (k + 1) → E)
    (w : Fin q → F) :
    ContinuousOn (fun p : M × N =>
        extDeriv I (sliceLeft Θ h p.2 fun b => tangentCoordChange J c' p.2 p.2 (w b)) p.1
          (fun b => tangentCoordChange I c p.1 p.1 (v b)))
      ((extChartAt I c).source ×ˢ (extChartAt J c').source) := by
  set f := formInChartB (I.prod J) (c, c') Θ
  set L := insertSlots (V := V) (ContinuousLinearMap.inl ℝ E F) (appendSlots h)
    (ContinuousLinearMap.inr ℝ E F ∘ w)
  set T := (extChartAt I c).target ×ˢ (extChartAt J c').target
  have htgt : (extChartAt (I.prod J) (c, c')).target = T := by
    rw [extChartAt_prod]; rfl
  have hf : ContDiffOn ℝ ∞ f T := htgt ▸ hΘ (c, c')
  have hu : UniqueDiffOn ℝ T :=
    (uniqueDiffOn_extChartAt_target c).prod (uniqueDiffOn_extChartAt_target c')
  set Φ : (E × F →L[ℝ] (E × F) [⋀^Fin m]→L[ℝ] V) →L[ℝ] V :=
    ((ContinuousAlternatingMap.apply ℝ E V v).comp
      (alternatizeUncurryFinCLM ℝ E V)).comp
    ((ContinuousLinearMap.compL ℝ E ((E × F) [⋀^Fin m]→L[ℝ] V) (E [⋀^Fin k]→L[ℝ] V) L).comp
      ((ContinuousLinearMap.compL ℝ E (E × F) ((E × F) [⋀^Fin m]→L[ℝ] V)).flip
        (ContinuousLinearMap.inl ℝ E F)))
  have hψ : MapsTo (fun p : M × N => (extChartAt I c p.1, extChartAt J c' p.2))
      ((extChartAt I c).source ×ˢ (extChartAt J c').source) T := fun p hp =>
    ⟨(extChartAt I c).map_source hp.1, (extChartAt J c').map_source hp.2⟩
  have hc : ContinuousOn (fun p : M × N =>
      Φ (fderivWithin ℝ f T (extChartAt I c p.1, extChartAt J c' p.2)))
      ((extChartAt I c).source ×ˢ (extChartAt J c').source) :=
    Φ.continuous.comp_continuousOn ((hf.continuousOn_fderivWithin hu (by simp)).comp
      (((continuousOn_extChartAt c).comp continuousOn_fst fun p hp => hp.1).prodMk
        ((continuousOn_extChartAt c').comp continuousOn_snd fun p hp => hp.2)) hψ)
  refine hc.congr fun p hp => ?_
  rw [extDeriv_sliceLeft_apply_chart hΘ h hp.1 hp.2, extDerivWithin_insertSlots_left
    (((hf _ (hψ hp)).differentiableWithinAt (by simp)).hasFDerivWithinAt)
    (uniqueDiffOn_extChartAt_target c _ (hψ hp).1) (hψ hp).2]
  rfl

end Manifold
