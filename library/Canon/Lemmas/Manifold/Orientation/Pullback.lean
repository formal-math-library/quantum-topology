/-
Lemmas on the pull-back of an orientation.
-/
import Canon.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Lemmas on `Manifold.Orientation.comap`

The map along which an orientation is pulled back preserves orientation, and the pull-back is the
only orientation with this property.  Consequences: pull-back commutes with reversal, pull-back
along the identity does nothing, pull-back along a composite is the iterated pull-back, and the
pull-back along the inclusion of an open subset is the restriction.
-/

open scoped Manifold Topology
open Module

noncomputable section

namespace Manifold

universe u v u' v' u''

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type v'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

namespace Orientation

/-- The value of a pulled-back orientation at a point. -/
theorem comap_toFun (o' : Orientation I' M') (f : M → M') (hf : ContMDiff I I' 1 f)
    (hf' : ∀ x, Function.Bijective (mfderiv I I' f x)) (x : M) :
    (o'.comap f hf hf').toFun x =
      (_root_.Orientation.congr
        (LinearEquiv.ofBijective (mfderiv I I' f x).toLinearMap (hf' x))).symm (o'.toFun (f x)) :=
  rfl

/-- A map preserves orientation from the pulled-back orientation to the given one. -/
theorem preserves_comap (o' : Orientation I' M') (f : M → M') (hf : ContMDiff I I' 1 f)
    (hf' : ∀ x, Function.Bijective (mfderiv I I' f x)) :
    (o'.comap f hf hf').Preserves o' f := fun x =>
  ⟨LinearEquiv.ofBijective (mfderiv I I' f x).toLinearMap (hf' x), fun _ => rfl,
    (_root_.Orientation.congr
      (LinearEquiv.ofBijective (mfderiv I I' f x).toLinearMap (hf' x))).apply_symm_apply _⟩

/-- The pulled-back orientation is the only orientation of the source for which the map
preserves orientation. -/
theorem eq_comap_of_preserves {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'}
    (hf : ContMDiff I I' 1 f) (hf' : ∀ x, Function.Bijective (mfderiv I I' f x))
    (h : o.Preserves o' f) : o = o'.comap f hf hf' :=
  h.eq_left (preserves_comap o' f hf hf')

/-- A map of class `C¹` with bijective differentials preserves orientation exactly when the
orientation of the source is the pull-back of that of the target. -/
theorem preserves_iff_eq_comap {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'}
    (hf : ContMDiff I I' 1 f) (hf' : ∀ x, Function.Bijective (mfderiv I I' f x)) :
    o.Preserves o' f ↔ o = o'.comap f hf hf' :=
  ⟨eq_comap_of_preserves hf hf', fun h => h ▸ preserves_comap o' f hf hf'⟩

/-- Along a map of class `C¹` with bijective differentials, every orientation of the target has
exactly one orientation of the source that the map carries to it. -/
theorem existsUnique_preserves (o' : Orientation I' M') {f : M → M'} (hf : ContMDiff I I' 1 f)
    (hf' : ∀ x, Function.Bijective (mfderiv I I' f x)) :
    ∃! o : Orientation I M, o.Preserves o' f :=
  ⟨o'.comap f hf hf', preserves_comap o' f hf hf', fun _ h => eq_comap_of_preserves hf hf' h⟩

/-- Pulling back the reversed orientation gives the reversed pull-back. -/
theorem comap_neg (o' : Orientation I' M') (f : M → M') (hf : ContMDiff I I' 1 f)
    (hf' : ∀ x, Function.Bijective (mfderiv I I' f x)) :
    (-o').comap f hf hf' = -(o'.comap f hf hf') :=
  Orientation.ext fun x =>
    _root_.Orientation.congr_symm_neg
      (LinearEquiv.ofBijective (mfderiv I I' f x).toLinearMap (hf' x)) (o'.toFun (f x))

/-- Pulling back along the identity does nothing. -/
theorem comap_id (o : Orientation I M) (hf : ContMDiff I I 1 (id : M → M))
    (hf' : ∀ x, Function.Bijective (mfderiv I I (id : M → M) x)) : o.comap id hf hf' = o :=
  (eq_comap_of_preserves hf hf' fun x => preservesAt_id o x).symm

/-- Pulling back along a composite is pulling back twice. -/
theorem comap_comp {E'' H'' : Type u''} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']
    [FiniteDimensional ℝ E'] (o'' : Orientation I'' M'') (g : M' → M'') (f : M → M')
    (hg : ContMDiff I' I'' 1 g) (hg' : ∀ y, Function.Bijective (mfderiv I' I'' g y))
    (hf : ContMDiff I I' 1 f) (hf' : ∀ x, Function.Bijective (mfderiv I I' f x))
    (hgf : ContMDiff I I'' 1 (g ∘ f))
    (hgf' : ∀ x, Function.Bijective (mfderiv I I'' (g ∘ f) x)) :
    (o''.comap g hg hg').comap f hf hf' = o''.comap (g ∘ f) hgf hgf' :=
  eq_comap_of_preserves hgf hgf' fun x =>
    (preserves_comap o'' g hg hg' (f x)).comp (preserves_comap _ f hf hf' x)
      ((hg (f x)).mdifferentiableAt one_ne_zero) ((hf x).mdifferentiableAt one_ne_zero)

/-- The pull-back of an orientation along the inclusion of an open subset is its restriction. -/
theorem comap_subtype_val (o : Orientation I M) (U : TopologicalSpace.Opens M)
    (hf : ContMDiff I I 1 (Subtype.val : U → M))
    (hf' : ∀ x, Function.Bijective (mfderiv I I (Subtype.val : U → M) x)) :
    o.comap Subtype.val hf hf' = o.restrictOpens U :=
  (eq_comap_of_preserves hf hf' (o.restrictOpens_preserves U)).symm

/-- A manifold that maps to an orientable manifold by a map of class `C¹` with bijective
differentials is orientable. -/
theorem _root_.Manifold.IsOrientableB.of_bijective_mfderiv [FiniteDimensional ℝ E']
    (h : IsOrientableB I' M') {f : M → M'}
    (hf : ContMDiff I I' 1 f) (hf' : ∀ x, Function.Bijective (mfderiv I I' f x)) :
    IsOrientableB I M := by
  obtain ⟨o'⟩ := h
  exact ⟨o'.comap f hf hf'⟩

end Orientation

end Manifold
