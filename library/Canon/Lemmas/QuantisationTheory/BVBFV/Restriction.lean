/-
Restrictions of composite fields along smooth maps compose, and pull back by the derivative.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.RestrictionParts
import Canon.Lemmas.FieldTheory.BVBFV.VectorField
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# Restriction of composite fields along smooth maps

The restriction along a composite of two smooth maps is the composite of the restrictions, and so
is the substitution of functionals along it.  On the line the restriction along `x ↦ c x` takes
the field with value the one-form `dx` to the one with value `c dx`: the pull-back uses the
derivative of the map.

## Main definitions

* `QuantisationTheory.BVBFV.Restriction.lineForm`: the field `dx` on the line.

## Main results

* `QuantisationTheory.BVBFV.Restriction.apply_comp`: restriction along a composite.
* `QuantisationTheory.BVBFV.Restriction.comap_comp`: substitution along a composite.
* `QuantisationTheory.BVBFV.Restriction.apply_lineMap`: restriction along a dilation of the line.
* `QuantisationTheory.BVBFV.Restriction.apply_reflection_ne`: the reflection moves `dx`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Restriction

/-! ### Composition of substitutions -/

variable {R : Type*} [CommRing R] [Algebra ℝ R] {A B C : GradedSpace}

omit [Algebra ℝ R] in
/-- A substitution respects finite sums of functionals. -/
theorem comap_list_sum (L : GradedMap A B 0) {X : Type*} (xs : List X)
    (f : X → List B.Point → R) (l : List A.Point) :
    comap L (fun m => (xs.map fun x => f x m).sum) l =
      (xs.map fun x => comap L (f x) l).sum := by
  induction xs with
  | nil => simp [comap]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [show (fun m => f x m + (xs.map fun y => f y m).sum) =
        f x + fun m => (xs.map fun y => f y m).sum from rfl, comap_add, Pi.add_apply, ih]

omit [Algebra ℝ R] in
/-- When the images under `N` are those under `M` of those under `L`, substituting along `N` is
substituting along `M` and then along `L`. -/
theorem comap_comap_eq {L : GradedMap A B 0} {M : GradedMap B C 0} {N : GradedMap A C 0}
    (h : ∀ x, (L.apply x).flatMap M.apply = N.apply x) (f : List C.Point → R) :
    comap L (comap M f) = comap N f := by
  funext l
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    rw [comap_cons, comap_cons, ← h x, List.map_flatMap, List.flatMap_def, List.sum_flatten,
      List.map_map]
    refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
    rw [show insertion y (comap M f) =
        fun m => ((M.apply y).map fun z => comap M (insertion z f) m).sum from
      funext fun m => comap_cons M f y m, comap_list_sum]
    exact congrArg List.sum (List.map_congr_left fun z _ => ih (insertion z f))

/-! ### Composition of restrictions -/

variable {n : ℕ} {N N' N'' : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N'] [IsManifold (𝓡 n) ∞ N']
  [TopologicalSpace N''] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N'']
  [IsManifold (𝓡 n) ∞ N'']
  {ι ρ ρ' ρ'' : Type} {aPart : Set N} {aPart' : Set N'} {aPart'' : Set N''}
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {deg'' : ρ'' → ℕ}

/-- The pull-back of the forms on a part along a composite is the composite of the pull-backs. -/
theorem sidePullback_comp {j : N' → N} (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j) {j' : N'' → N'}
    (hj' : ContMDiff (𝓡 n) (𝓡 n) ∞ j') {s : Set N} {s' : Set N'} {s'' : Set N''}
    (hs : s' = j ⁻¹' s) (hs' : s'' = j' ⁻¹' s') (q : ℕ) (α : sideForms n N s q) :
    sidePullback j' hj' hs' q (sidePullback j hj hs q α) =
      sidePullback (j ∘ j') (hj.comp hj') (hs'.trans (congrArg (j' ⁻¹' ·) hs)) q α :=
  Subtype.ext (Manifold.pullback_comp (hj.mdifferentiable (by simp))
    (hj'.mdifferentiable (by simp)) α.1).symm

/-- **Functoriality of restriction:** the restriction of fields along `j ∘ j'` is the restriction
along `j` followed by that along `j'`. -/
theorem apply_comp {j : N' → N} (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j) (ha : aPart' = j ⁻¹' aPart)
    {res : ρ → Option ρ'} (hres : ∀ r r', res r = some r' → deg' r' = deg r)
    {j' : N'' → N'} (hj' : ContMDiff (𝓡 n) (𝓡 n) ∞ j') (ha' : aPart'' = j' ⁻¹' aPart')
    {res' : ρ' → Option ρ''} (hres' : ∀ r r', res' r = some r' → deg'' r' = deg' r)
    (ha'' : aPart'' = (j ∘ j') ⁻¹' aPart)
    (hres'' : ∀ r r'', (res r).bind res' = some r'' → deg'' r'' = deg r)
    (x : (compositeSpace n N ι ρ aPart deg).Point) :
    ((restrictionParts j hj ha res hres).apply x).flatMap
        (restrictionParts j' hj' ha' res' hres').apply =
      (restrictionParts (j ∘ j') (hj.comp hj') ha'' (fun r => (res r).bind res') hres'').apply x := by
  obtain ⟨⟨b, i, r⟩ | ⟨b, I, q⟩, α⟩ := x
  · simp only [GradedMap.apply, restrictionParts]
    rcases res r with _ | r'
    · rfl
    · simp [GradedMap.apply, List.map_map, Function.comp_def]
      exact fun _ _ => rfl
  · simp only [GradedMap.apply, restrictionParts, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    exact congrArg
      (fun y => [(⟨Sum.inr (b, I, q), y⟩ : (compositeSpace n N'' ι ρ'' aPart'' deg'').Point)])
      (sidePullback_comp hj hj' (preimage_side ha b) (preimage_side ha' b) q α)

omit [Algebra ℝ R] in
/-- Substituting along the restriction to `N''` is substituting along the two restrictions. -/
theorem comap_comp {j : N' → N} (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j) (ha : aPart' = j ⁻¹' aPart)
    {res : ρ → Option ρ'} (hres : ∀ r r', res r = some r' → deg' r' = deg r)
    {j' : N'' → N'} (hj' : ContMDiff (𝓡 n) (𝓡 n) ∞ j') (ha' : aPart'' = j' ⁻¹' aPart')
    {res' : ρ' → Option ρ''} (hres' : ∀ r r', res' r = some r' → deg'' r' = deg' r)
    (ha'' : aPart'' = (j ∘ j') ⁻¹' aPart)
    (hres'' : ∀ r r'', (res r).bind res' = some r'' → deg'' r'' = deg r)
    (f : List (compositeSpace n N'' ι ρ'' aPart'' deg'').Point → R) :
    comap (restrictionParts j hj ha res hres) (comap (restrictionParts j' hj' ha' res' hres') f) =
      comap (restrictionParts (j ∘ j') (hj.comp hj') ha'' (fun r => (res r).bind res') hres'') f :=
  comap_comap_eq (apply_comp hj ha hres hj' ha' hres' ha'' hres'') f

/-! ### The line -/

/-- The boundary manifold used in the test: a line. -/
abbrev Line : Type := EuclideanSpace ℝ (Fin 1)

/-- The dilation `x ↦ c x` of the line. -/
def lineMap (c : ℝ) : Line →L[ℝ] Line := c • ContinuousLinearMap.id ℝ Line

/-- The dilation is smooth. -/
theorem contMDiff_lineMap (c : ℝ) : ContMDiff (𝓡 1) (𝓡 1) ∞ (lineMap c) :=
  (lineMap c).contDiff.contMDiff

/-- The one-form `dx` as an alternating map. -/
def dx : Line [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Line ℝ (0 : Fin 1)
    (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0)

/-- The form `dx` on the whole line, with all of it in the `A`-representation. -/
def lineForm : sideForms 1 Line (bif true then (Set.univ : Set Line) else Set.univᶜ) 1 :=
  ⟨fun _ => dx,
    (Manifold.isSmoothForm_modelSpace_iff (I := 𝓡 1) fun _ : Line => dx).2 contDiffOn_const,
    fun y hy => absurd (Set.mem_univ y) hy⟩

/-- The field `[𝔸]` of form degree one with value `dx`. -/
def lineField : (compositeSpace 1 Line Unit Empty (Set.univ : Set Line) Empty.elim).Point :=
  ⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 1), lineForm⟩

/-- The restriction along a dilation of the line. -/
def lineRestriction (c : ℝ) :
    GradedMap (compositeSpace 1 Line Unit Empty (Set.univ : Set Line) Empty.elim)
      (compositeSpace 1 Line Unit Empty (Set.univ : Set Line) Empty.elim) 0 :=
  restrictionParts (lineMap c) (contMDiff_lineMap c) Set.preimage_univ.symm some fun r => r.elim

/-- The pull-back of `dx` along `x ↦ c x` is `c dx`. -/
theorem sidePullback_lineMap (c : ℝ) :
    sidePullback (lineMap c) (contMDiff_lineMap c)
      (preimage_side (Set.preimage_univ (f := lineMap c)).symm true) 1 lineForm =
        c • lineForm := by
  refine Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun v => ?_)
  change Manifold.pullback (𝓡 1) (𝓡 1) (lineMap c) lineForm.1 y v = c * dx v
  rw [Manifold.pullback_apply, mfderiv_eq_fderiv, (lineMap c).fderiv]
  simp [lineForm, dx, lineMap]
  rfl

/-- **Restriction along `x ↦ c x` multiplies the one-form field `dx` by `c`.** -/
theorem apply_lineMap (c : ℝ) :
    (lineRestriction c).apply lineField =
      [(⟨lineField.1, c • lineForm⟩ :
        (compositeSpace 1 Line Unit Empty (Set.univ : Set Line) Empty.elim).Point)] :=
  congrArg
    (fun y => [(⟨lineField.1, y⟩ :
      (compositeSpace 1 Line Unit Empty (Set.univ : Set Line) Empty.elim).Point)])
    (sidePullback_lineMap c)

/-- **The reflection of the line does not leave `dx`:** the restriction uses the derivative. -/
theorem apply_reflection_ne : (lineRestriction (-1)).apply lineField ≠ [lineField] := by
  rw [apply_lineMap]
  intro h
  have h' : (-1 : ℝ) • lineForm = lineForm :=
    eq_of_heq (Sigma.mk.inj_iff.1 (List.singleton_inj.1 h)).2
  have h0 : (-1 : ℝ) • dx = dx := congrArg (fun α => α.1 0) h'
  have h1 := congrArg
    (fun α : Line [⋀^Fin 1]→L[ℝ] ℝ => α fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) h0
  norm_num [dx] at h1

end QuantisationTheory.BVBFV.Restriction

end
