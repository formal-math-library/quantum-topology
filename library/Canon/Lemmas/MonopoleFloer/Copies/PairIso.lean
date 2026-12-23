/-
Pairs over two three-manifolds which correspond to each other.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic

/-!
# Isomorphisms of pairs

The pairs of a one-form and a spinor over two three-manifolds correspond to each other at each point
by an affine map.  If this carries one gradient to the other one and gauge transforms to gauge
transforms, then the monopoles and the non-degenerate monopoles correspond to each other, too.

## Main definitions

* `FurtherProofs.MonopoleKnot.PairIso`: pointwise affine bijections of pairs.
* `FurtherProofs.MonopoleKnot.PairIso.CarriesGradient`: the gradients correspond to each other.

## Main results

* `FurtherProofs.MonopoleKnot.PairIso.CarriesGradient.trans`: composites.
* `FurtherProofs.MonopoleKnot.PairIso.CarriesGradient.isMorseAt_pair_iff`,
  `FurtherProofs.MonopoleKnot.PairIso.CarriesGradient.isNondegenerate_pair_iff`: monopoles.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A bijection between the pairs over `Y` and those over `Y'` which is affine at each point. -/
structure PairIso (Y Y' : Type*) where
  /-- The points which correspond to each other. -/
  map : Y' ≃ Y
  /-- The variations of one-forms which correspond to each other. -/
  form : Y' → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)
  /-- The spinors which correspond to each other. -/
  spinor : Y' → ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]
  /-- The one-form over `Y'` which corresponds to zero. -/
  base : Y' → Fin 3 → ℝ

namespace PairIso

variable {Y Y' Y'' : Type*} (F : PairIso Y Y') (F' : PairIso Y' Y'')

/-- The variation over `Y'` which corresponds to `v`. -/
def variation (v : MonopoleFloer.Field Y) : MonopoleFloer.Field Y' :=
  (fun y => F.form y (v.1 (F.map y)), fun y => F.spinor y (v.2 (F.map y)))

/-- The pair over `Y'` which corresponds to `x`. -/
def pair (x : MonopoleFloer.Field Y) : MonopoleFloer.Field Y' :=
  F.variation x + (F.base, 0)

/-- The composite of two bijections. -/
@[simps]
def trans : PairIso Y Y'' where
  map := F'.map.trans F.map
  form y := (F.form (F'.map y)).trans (F'.form y)
  spinor y := (F.spinor (F'.map y)).trans (F'.spinor y)
  base y := F'.form y (F.base (F'.map y)) + F'.base y

theorem variation_trans (v : MonopoleFloer.Field Y) :
    (F.trans F').variation v = F'.variation (F.variation v) := rfl

theorem variation_add (v w : MonopoleFloer.Field Y) :
    F.variation (v + w) = F.variation v + F.variation w :=
  Prod.ext (funext fun y => (F.form y).map_add _ _) (funext fun y => (F.spinor y).map_add _ _)

theorem variation_smul (s : ℝ) (v : MonopoleFloer.Field Y) :
    F.variation (s • v) = s • F.variation v :=
  Prod.ext (funext fun y => (F.form y).map_smul _ _) (funext fun y => (F.spinor y).map_smul _ _)

theorem pair_trans (x : MonopoleFloer.Field Y) : (F.trans F').pair x = F'.pair (F.pair x) := by
  refine Eq.trans ?_ (congrArg (· + (F'.base, 0)) (F'.variation_add _ _).symm)
  rw [add_assoc]
  refine congrArg (F'.variation (F.variation x) + ·) (Prod.ext rfl (funext fun y => ?_))
  exact ((congrArg (· + 0) (F'.spinor y).map_zero).trans (add_zero _)).symm

theorem pair_add (x v : MonopoleFloer.Field Y) : F.pair (x + v) = F.pair x + F.variation v := by
  rw [pair, variation_add, add_right_comm, pair]

theorem variation_eq_zero_iff {v : MonopoleFloer.Field Y} : F.variation v = 0 ↔ v = 0 := by
  refine ⟨fun h => Prod.ext (funext fun y => ?_) (funext fun y => ?_), fun h => h ▸ Prod.ext
    (funext fun y => (F.form y).map_zero) (funext fun y => (F.spinor y).map_zero)⟩
  · rw [← F.map.apply_symm_apply y]
    exact (F.form _).map_eq_zero_iff.1 (congrFun (congrArg Prod.fst h) (F.map.symm y))
  · rw [← F.map.apply_symm_apply y]
    exact (F.spinor _).map_eq_zero_iff.1 (congrFun (congrArg Prod.snd h) (F.map.symm y))

theorem surjective_variation : Function.Surjective F.variation := fun w =>
  ⟨(fun y => (F.form (F.map.symm y)).symm (w.1 (F.map.symm y)),
    fun y => (F.spinor (F.map.symm y)).symm (w.2 (F.map.symm y))), Prod.ext
      (funext fun y => by simp [variation]) (funext fun y => by simp [variation])⟩

/-- Derivatives of maps of pairs which correspond to each other. -/
theorem fieldDerivative_variation {P : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {P' : MonopoleFloer.Field Y' → MonopoleFloer.Field Y'} {x v : MonopoleFloer.Field Y}
    (h : ∀ s : ℝ, P' (F.pair (x + s • v)) = F.variation (P (x + s • v))) :
    fieldDerivative P' ![F.variation v] (F.pair x) = F.variation (fieldDerivative P ![v] x) := by
  have h1 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (R : V ≃L[ℝ] V) (f : ℝ → V) :
      deriv (fun s => R (f s)) 0 = R (deriv f 0) := by
    have h2 : fderiv ℝ (R ∘ f) 0 = (R : V →L[ℝ] V).comp (fderiv ℝ f 0) := R.comp_fderiv
    exact congrArg (fun L : ℝ →L[ℝ] V => L 1) h2
  have h2 (s : ℝ) : P' (F.pair x + s • F.variation v) = F.variation (P (x + s • v)) := by
    rw [← h, pair_add, variation_smul]
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · show deriv (fun s : ℝ => (P' (F.pair x + s • F.variation v)).1 y) 0 = _
    simp only [h2]
    exact h1 (F.form y) _
  · show deriv (fun s : ℝ => (P' (F.pair x + s • F.variation v)).2 y) 0 = _
    simp only [h2]
    exact h1 (F.spinor y) _

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] {e' : Fin 3 → (x : Y') → TangentSpace (𝓡 3) x}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (x : Y') → TangentSpace (𝓡 3) x} {q' : MonopoleFloer.Field Y' → MonopoleFloer.Field Y'}
  [TopologicalSpace Y''] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'']
  [IsManifold (𝓡 3) ∞ Y''] {e'' : Fin 3 → (x : Y'') → TangentSpace (𝓡 3) x}
  {he'' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e'' univ}
  {u'' : (x : Y'') → TangentSpace (𝓡 3) x}
  {q'' : MonopoleFloer.Field Y'' → MonopoleFloer.Field Y''}

variable (he u q he' u' q') in
/-- The bijection `F` of pairs carries smooth pairs to smooth pairs, one gradient to the other one
and gauge transforms to gauge transforms. -/
structure CarriesGradient : Prop where
  isSmoothField_pair_iff (x : MonopoleFloer.Field Y) : IsSmoothField (F.pair x) ↔ IsSmoothField x
  gradient_pair (x : MonopoleFloer.Field Y) (hx : IsSmoothField x) :
    gradient he' u' q' (F.pair x) = F.variation (gradient he u q x)
  orbitAdjoint_variation (x v : MonopoleFloer.Field Y) (hv : IsSmoothField v) :
    orbitAdjoint he' u' (F.pair x) (F.variation v) = orbitAdjoint he u x v ∘ F.map
  comp_mem_gaugeGroup_iff (g : Y → ℂ) : g ∘ F.map ∈ gaugeGroup Y' ↔ g ∈ gaugeGroup Y
  gaugeField_pair (g : Y → ℂ) (hg : g ∈ gaugeGroup Y) (x : MonopoleFloer.Field Y) :
    gaugeField he' u' (g ∘ F.map) (F.pair x) = F.pair (gaugeField he u g x)

namespace CarriesGradient

variable {F F'}

variable (h : F.CarriesGradient he u q he' u' q') {x : MonopoleFloer.Field Y}
include h

/-- **Smooth variations** correspond to each other. -/
theorem isSmoothField_variation_iff {v : MonopoleFloer.Field Y} :
    IsSmoothField (F.variation v) ↔ IsSmoothField v := by
  have h0 := (h.isSmoothField_pair_iff 0).2 ⟨contMDiff_const, contMDiff_const⟩
  rw [← h.isSmoothField_pair_iff v, ← zero_add v, pair_add, zero_add]
  refine ⟨fun h1 => ⟨h0.1.add h1.1, h0.2.add h1.2⟩, fun h1 => ?_⟩
  simpa using isSmoothField_add_smul h1 h0 (-1)

omit h in
/-- The gradients correspond to each other for the composite of two bijections. -/
theorem trans (h : F.CarriesGradient he u q he' u' q')
    (h' : F'.CarriesGradient he' u' q' he'' u'' q'') :
    (F.trans F').CarriesGradient he u q he'' u'' q'' where
  isSmoothField_pair_iff x := by
    rw [pair_trans, h'.isSmoothField_pair_iff, h.isSmoothField_pair_iff]
  gradient_pair x hx := by
    rw [pair_trans, h'.gradient_pair _ ((h.isSmoothField_pair_iff x).2 hx), h.gradient_pair x hx,
      variation_trans]
  orbitAdjoint_variation x v hv := by
    rw [pair_trans, variation_trans, h'.orbitAdjoint_variation, h.orbitAdjoint_variation x v hv]
    · rfl
    · exact h.isSmoothField_variation_iff.2 hv
  comp_mem_gaugeGroup_iff g := (h'.comp_mem_gaugeGroup_iff _).trans (h.comp_mem_gaugeGroup_iff g)
  gaugeField_pair g hg x := by
    rw [pair_trans, pair_trans, ← h.gaugeField_pair g hg,
      ← h'.gaugeField_pair _ ((h.comp_mem_gaugeGroup_iff g).2 hg)]
    rfl

/-- **Stationary pairs** correspond to each other. -/
theorem isStationary_pair_iff : IsStationary he' u' q' (F.pair x) ↔ IsStationary he u q x := by
  refine ⟨fun h1 => ?_, fun h1 => ⟨(h.isSmoothField_pair_iff x).2 h1.smooth,
    (h.gradient_pair x h1.smooth).trans (F.variation_eq_zero_iff.2 h1.gradient_eq_zero)⟩⟩
  have hx := (h.isSmoothField_pair_iff x).1 h1.smooth
  exact ⟨hx, F.variation_eq_zero_iff.1 ((h.gradient_pair x hx).symm.trans h1.gradient_eq_zero)⟩

/-- **Monopoles** correspond to each other. -/
theorem isMonopole_pair_iff : IsMonopole he' u' q' (F.pair x) ↔ IsMonopole he u q x := by
  have h1 : (F.pair x).2 = 0 ↔ x.2 = 0 := by
    have h2 : (F.pair x).2 = (F.variation (0, x.2)).2 := add_zero _
    have h3 : F.variation (0, x.2) = 0 ↔ (F.variation (0, x.2)).2 = 0 :=
      ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext (funext fun y => (F.form y).map_zero) h⟩
    rw [h2, ← h3, variation_eq_zero_iff]
    exact ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩
  exact ⟨fun h2 => ⟨h.isStationary_pair_iff.1 h2.toIsStationary, mt h1.2 h2.spinor_ne_zero⟩,
    fun h2 => ⟨h.isStationary_pair_iff.2 h2.toIsStationary, mt h1.1 h2.spinor_ne_zero⟩⟩

/-- **The functionals are Morse** at pairs which correspond to each other. -/
theorem isMorseAt_pair_iff : IsMorseAt he' u' q' (F.pair x) ↔ IsMorseAt he u q x := by
  have h1 {v : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hv : IsSmoothField v) :
      fieldDerivative (gradient he' u' q') ![F.variation v] (F.pair x) =
        F.variation (fieldDerivative (gradient he u q) ![v] x) :=
    F.fieldDerivative_variation fun s => h.gradient_pair _ (isSmoothField_add_smul hx hv s)
  refine ⟨fun h2 => ?_, fun h2 => ⟨h.isStationary_pair_iff.2 h2.toIsStationary,
    fun v' hv' h3 h4 => ?_⟩⟩
  · have hx := h.isStationary_pair_iff.1 h2.toIsStationary
    refine ⟨hx, fun v hv h3 h4 => F.variation_eq_zero_iff.1 (h2.eq_zero _
      (h.isSmoothField_variation_iff.2 hv) ?_ ?_)⟩
    · rw [h.orbitAdjoint_variation x v hv, h3]
      rfl
    · rw [h1 hx.smooth hv, h4, variation_eq_zero_iff]
  · obtain ⟨v, rfl⟩ := F.surjective_variation v'
    have hv := h.isSmoothField_variation_iff.1 hv'
    rw [h.orbitAdjoint_variation x v hv] at h3
    rw [h1 h2.smooth hv, variation_eq_zero_iff] at h4
    rw [h2.eq_zero v hv (funext fun y => ?_) h4, variation_eq_zero_iff]
    have := congrFun h3 (F.map.symm y)
    simpa using this

end CarriesGradient

end PairIso

/-- **Non-degenerate monopoles** correspond to each other. -/
theorem PairIso.CarriesGradient.isNondegenerate_pair_iff {D D' : SliceDatum}
    {F : PairIso D.Slice D'.Slice} {x : MonopoleFloer.Field D.Slice}
    (h : F.CarriesGradient D.isLocalFrameOn D.field D.perturbation D'.isLocalFrameOn D'.field
      D'.perturbation) :
    D'.IsNondegenerate (F.pair x) ↔ D.IsNondegenerate x := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h2 := h.isMonopole_pair_iff.1 h1.1
    exact ⟨h2, h2.isNondegenerate_of_isMorseAt D.contMDiff_field D.field_ne_zero D.isTame
      (h.isMorseAt_pair_iff.1 h1.isMorseAt)⟩
  · have h2 := h.isMonopole_pair_iff.2 h1.1
    exact ⟨h2, h2.isNondegenerate_of_isMorseAt D'.contMDiff_field D'.field_ne_zero D'.isTame
      (h.isMorseAt_pair_iff.2 h1.isMorseAt)⟩

end FurtherProofs.MonopoleKnot
