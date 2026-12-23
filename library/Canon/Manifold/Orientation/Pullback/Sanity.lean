/-
Tests for the pull-back of an orientation.
-/
import Canon.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Surface.Torus
import Canon.Lemmas.Manifold.Orientation.Circle

/-!
# Tests for `Manifold.Orientation.comap`

The defining property of the pull-back and its uniqueness, the pull-back along the identity,
along the inclusion of an open subset and along a linear isomorphism of a vector space, the
reflection of the line as an example in which the pull-back is the reversed orientation, the
point reflection of the plane, which preserves orientation, the covering of the circle by the
line, and the behaviour under reversal and composition.
-/

namespace Manifold

namespace Orientation

open scoped Manifold Topology
open Module

section General

universe u v u' v' u''

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type v'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Property. The map along which an orientation is pulled back preserves orientation, from the
pull-back to the given orientation. -/
theorem comap_preserves (o' : Orientation I' M') (f : M → M') (hf : ContMDiff I I' 1 f)
    (hf' : ∀ x, Function.Bijective (mfderiv I I' f x)) :
    (o'.comap f hf hf').Preserves o' f :=
  preserves_comap o' f hf hf'

/-- Property. The pull-back is the only orientation of the source that the map carries to the
given orientation of the target. -/
theorem comap_unique (o : Orientation I M) (o' : Orientation I' M') (f : M → M')
    (hf : ContMDiff I I' 1 f) (hf' : ∀ x, Function.Bijective (mfderiv I I' f x))
    (h : o.Preserves o' f) : o = o'.comap f hf hf' :=
  eq_comap_of_preserves hf hf' h

/-- Non-example. On a non-empty manifold the reverse of the pull-back is not carried to the
given orientation. -/
theorem not_preserves_neg_comap [Nonempty M] (o' : Orientation I' M') (f : M → M')
    (hf : ContMDiff I I' 1 f) (hf' : ∀ x, Function.Bijective (mfderiv I I' f x)) :
    ¬ (-(o'.comap f hf hf')).Preserves o' f := by
  intro h
  have h1 := eq_comap_of_preserves hf hf' h
  obtain ⟨x⟩ := ‹Nonempty M›
  have h2 : (-(o'.comap f hf hf')).toFun x = (o'.comap f hf hf').toFun x :=
    congrArg (fun o => o.toFun x) h1
  exact Module.Ray.ne_neg_self _ h2.symm

/-- Property. The pull-back of the reversed orientation is the reversed pull-back. -/
theorem comap_reverse (o' : Orientation I' M') (f : M → M') (hf : ContMDiff I I' 1 f)
    (hf' : ∀ x, Function.Bijective (mfderiv I I' f x)) :
    (-o').comap f hf hf' = -(o'.comap f hf hf') :=
  comap_neg o' f hf hf'

/-- Value. The identity can be pulled back along, and the pull-back along it is the orientation
itself. -/
theorem comap_identity (o : Orientation I M) :
    ∃ (hf : ContMDiff I I 1 (id : M → M))
      (hf' : ∀ x, Function.Bijective (mfderiv I I (id : M → M) x)), o.comap id hf hf' = o := by
  have hf' : ∀ x, Function.Bijective (mfderiv I I (id : M → M) x) := fun x => by
    rw [mfderiv_id]
    exact Function.bijective_id
  exact ⟨contMDiff_id, hf', comap_id o contMDiff_id hf'⟩

/-- Example. The inclusion of an open subset can be pulled back along, and the pull-back of an
orientation along it has at each point of the subset the value of the orientation at that
point. -/
theorem comap_inclusion_toFun (o : Orientation I M) (U : TopologicalSpace.Opens M) :
    ∃ (hf : ContMDiff I I 1 (Subtype.val : U → M))
      (hf' : ∀ x, Function.Bijective (mfderiv I I (Subtype.val : U → M) x)),
      ∀ x : U, (o.comap Subtype.val hf hf').toFun x = o.toFun (x : M) := by
  have hf' : ∀ x, Function.Bijective (mfderiv I I (Subtype.val : U → M) x) := fun x => by
    obtain ⟨A, hA, -⟩ := o.restrictOpens_preserves U x
    have h : ⇑(mfderiv I I (Subtype.val : U → M) x) = A := funext fun v => (hA v).symm
    rw [h]
    exact A.bijective
  refine ⟨contMDiff_subtype_val, hf', fun x => ?_⟩
  rw [comap_subtype_val]
  rfl

/-- Property. Pulling back along a composite is pulling back twice. -/
theorem comap_composite {E'' H'' : Type u''} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']
    [FiniteDimensional ℝ E'] (o'' : Orientation I'' M'') (g : M' → M'') (f : M → M')
    (hg : ContMDiff I' I'' 1 g) (hg' : ∀ y, Function.Bijective (mfderiv I' I'' g y))
    (hf : ContMDiff I I' 1 f) (hf' : ∀ x, Function.Bijective (mfderiv I I' f x))
    (hgf : ContMDiff I I'' 1 (g ∘ f))
    (hgf' : ∀ x, Function.Bijective (mfderiv I I'' (g ∘ f) x)) :
    (o''.comap g hg hg').comap f hf hf' = o''.comap (g ∘ f) hgf hgf' :=
  comap_comp o'' g f hg hg' hf hf' hgf hgf'

/-- Property. If the target is orientable, so is the source. -/
theorem isOrientable_of_comap [FiniteDimensional ℝ E'] (h : IsOrientableB I' M') (f : M → M')
    (hf : ContMDiff I I' 1 f) (hf' : ∀ x, Function.Bijective (mfderiv I I' f x)) :
    IsOrientableB I M :=
  h.of_bijective_mfderiv hf hf'

end General

section Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Example. A linear isomorphism `A` of a vector space can be pulled back along, and the
pull-back of a constant orientation `w` along `A` is the constant orientation that `A` carries
to `w`. -/
theorem comap_continuousLinearEquiv (A : E ≃L[ℝ] E)
    (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 A)
      (hf' : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) A x)),
      (ofModel 𝓘(ℝ, E) w).comap A hf hf' =
        ofModel 𝓘(ℝ, E) (_root_.Orientation.map (Fin (finrank ℝ E)) A.symm.toLinearEquiv w) := by
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 A := A.contDiff.contMDiff
  have hf' : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) A x) := fun x => by
    rw [mfderiv_eq_fderiv, A.fderiv]
    exact A.bijective
  refine ⟨hf, hf', (eq_comap_of_preserves hf hf' ?_).symm⟩
  have h := preserves_ofModel_continuousLinearEquiv A
    (_root_.Orientation.map (Fin (finrank ℝ E)) A.symm.toLinearEquiv w)
  have hw : _root_.Orientation.map (Fin (finrank ℝ E)) A.toLinearEquiv
      (_root_.Orientation.map (Fin (finrank ℝ E)) A.symm.toLinearEquiv w) = w :=
    (_root_.Orientation.map (Fin (finrank ℝ E)) A.toLinearEquiv).apply_symm_apply w
  rwa [hw] at h

end Linear

section Line

/-- Example. The reflection `x ↦ -x` of the line `ℝ` can be pulled back along, and the
pull-back of a constant orientation along it is the reversed orientation. -/
theorem comap_neg_real (w : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ∃ (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun x : ℝ => -x))
      (hf' : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => -x) x)),
      (ofModel 𝓘(ℝ, ℝ) w).comap (fun x : ℝ => -x) hf hf' = -(ofModel 𝓘(ℝ, ℝ) w) := by
  obtain ⟨hf, hf', h⟩ := comap_continuousLinearEquiv (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ) w
  refine ⟨hf, hf', ?_⟩
  have hdet : LinearMap.det ((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).symm.toLinearEquiv :
      ℝ →ₗ[ℝ] ℝ) < 0 := by
    have : ((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).symm.toLinearEquiv : ℝ →ₗ[ℝ] ℝ) =
        (-1 : ℝ) • LinearMap.id := by
      ext
      simp
    rw [this, LinearMap.det_smul]
    simp
  have hw : _root_.Orientation.map (Fin (finrank ℝ ℝ))
      (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).symm.toLinearEquiv w = -w :=
    (_root_.Orientation.map_eq_neg_iff_det_neg w _ (by simp)).2 hdet
  rw [hw] at h
  exact h

end Line

section Plane

/-- Example. The point reflection `p ↦ -p` of the plane `ℝ × ℝ` can be pulled back along, and the
pull-back of a constant orientation along it is that orientation itself: in dimension two the
point reflection is a half turn, and it preserves orientation, unlike the reflection of the
line. -/
theorem comap_neg_plane (w : _root_.Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ)))) :
    ∃ (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 1 (fun p : ℝ × ℝ => -p))
      (hf' : ∀ x, Function.Bijective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => -p) x)),
      (ofModel 𝓘(ℝ, ℝ × ℝ) w).comap (fun p : ℝ × ℝ => -p) hf hf' =
        ofModel 𝓘(ℝ, ℝ × ℝ) w := by
  obtain ⟨hf, hf', h⟩ :=
    comap_continuousLinearEquiv (ContinuousLinearEquiv.neg ℝ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) w
  refine ⟨hf, hf', ?_⟩
  have hdet : 0 < LinearMap.det
      ((ContinuousLinearEquiv.neg ℝ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)).symm.toLinearEquiv :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := by
    have : ((ContinuousLinearEquiv.neg ℝ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)).symm.toLinearEquiv :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = (-1 : ℝ) • LinearMap.id := by
      ext <;> simp
    rw [this, LinearMap.det_smul]
    simp
  have hw : _root_.Orientation.map (Fin (finrank ℝ (ℝ × ℝ)))
      (ContinuousLinearEquiv.neg ℝ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)).symm.toLinearEquiv w = w :=
    (_root_.Orientation.map_eq_iff_det_pos w _ (by simp)).2 hdet
  rw [hw] at h
  exact h

end Plane

section Circle

/-- Example. The covering `t ↦ exp (i t)` of the circle by the line can be pulled back along,
and the pull-back of the counterclockwise orientation of the circle along it is the orientation
of the line in which `1` is positive. -/
theorem comap_circleExp :
    ∃ (hf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 Circle.exp)
      (hf' : ∀ t, Function.Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t)),
      Surface.circleOrientation.comap Circle.exp hf hf' =
        ofModel 𝓘(ℝ, ℝ)
          ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation := by
  have hexp : (ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).Preserves Surface.circleOrientation
      Circle.exp := fun s =>
    preservesAt_circleExp_of_pos rfl (Surface.circleFrame (Circle.exp s)) rfl
      ((Surface.circleFrame_apply _ 0).trans (Surface.circleTangent_exp s)) one_pos
  have hf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 Circle.exp := contMDiff_circleExp
  have hf' : ∀ t, Function.Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) := fun t => by
    obtain ⟨A, hA, -⟩ := hexp t
    have h : ⇑(mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) = A := funext fun v => (hA v).symm
    rw [h]
    exact A.bijective
  exact ⟨hf, hf', (eq_comap_of_preserves hf hf' hexp).symm⟩

/-- Non-example. The pull-back of the clockwise orientation of the circle along the covering
`t ↦ exp (i t)` is not the orientation of the line in which `1` is positive. -/
theorem comap_neg_circleExp_ne (hf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 Circle.exp)
    (hf' : ∀ t, Function.Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t)) :
    (-Surface.circleOrientation).comap Circle.exp hf hf' ≠
      ofModel 𝓘(ℝ, ℝ)
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation := by
  obtain ⟨_, _, h⟩ := comap_circleExp
  have h' : Surface.circleOrientation.comap Circle.exp hf hf' =
      ofModel 𝓘(ℝ, ℝ)
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation := h
  intro hne
  rw [comap_neg, h'] at hne
  have h0 := congrArg (fun o => o.toFun (0 : ℝ)) hne
  exact Module.Ray.ne_neg_self _ h0.symm

end Circle

end Orientation

end Manifold
