/-
Tests for orientation-preserving diffeomorphism of oriented manifolds.
-/
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Lemmas.Manifold.KinkedOrigin
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Sphere
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Tests for `Manifold.Orientation.Diffeomorphic`

* The relation is reflexive, symmetric and transitive, and is compatible with reversing both
  orientations, with disjoint unions and with products.
* Oriented manifolds related by it are homeomorphic and have the same dimension.
* A diffeomorphism of class `C^1` is not enough: there are two smooth lines with a doubled origin
  between which one preserves orientation, and which are not related.
* A real vector space of positive dimension with one orientation is related to the same space
  with any other orientation; in particular Euclidean 3-space is related to its mirror image.
* The sphere `Sⁿ` with its standard orientation is related to the sphere with the opposite
  orientation, by a reflection; spheres of different dimensions are not related.
* In dimension zero orientations are signs and the relation sees them: a point with a sign is not
  related to the point with the other sign, and two points with equal signs are not related to two
  points with different signs, while the two ways of giving different signs to two points are
  related.
* In positive dimension the relation sees orientations as well: the half-line `[0, ∞)` is not related
  to the half-line with the opposite orientation.
-/

namespace Manifold

namespace Orientation

open scoped Manifold ContDiff
open Module

universe u v w

section Relation

variable {E E' E'' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H H' H'' : Type v} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
  {M M' M'' : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' ∞ M'']

/-- Every oriented manifold is related to itself, by the identity. -/
theorem Diffeomorphic.refl (o : Orientation I M) : o.Diffeomorphic o :=
  ⟨Diffeomorph.refl I M ∞, o.preserves_diffeomorph_refl⟩

/-- The relation is symmetric: the inverse diffeomorphism preserves orientation. -/
theorem Diffeomorphic.symm {o : Orientation I M} {o' : Orientation I' M'}
    (h : o.Diffeomorphic o') : o'.Diffeomorphic o :=
  h.elim fun f hf => ⟨f.symm, hf.diffeomorph_symm⟩

/-- The relation is transitive: a composite of orientation-preserving diffeomorphisms preserves
orientation. -/
theorem Diffeomorphic.trans {o : Orientation I M} {o' : Orientation I' M'}
    {o'' : Orientation I'' M''} (h : o.Diffeomorphic o') (h' : o'.Diffeomorphic o'') :
    o.Diffeomorphic o'' :=
  h.elim fun f hf => h'.elim fun g hg => ⟨f.trans g, hf.diffeomorph_trans hg⟩

/-- Reversing both orientations does not change whether two oriented manifolds are related. -/
theorem diffeomorphic_neg_neg_iff {o : Orientation I M} {o' : Orientation I' M'} :
    (-o).Diffeomorphic (-o') ↔ o.Diffeomorphic o' :=
  exists_congr fun _ => Orientation.preserves_neg_neg_iff

/-- An oriented manifold is related to another one with its orientation reversed exactly when
there is an orientation-reversing diffeomorphism between them. -/
theorem diffeomorphic_neg_iff_exists_reverses {o : Orientation I M} {o' : Orientation I' M'} :
    o.Diffeomorphic (-o') ↔ ∃ f : M ≃ₘ^∞⟮I, I'⟯ M', o.Reverses o' f :=
  Iff.rfl

/-- Related oriented manifolds are homeomorphic. -/
theorem Diffeomorphic.nonempty_homeomorph {o : Orientation I M} {o' : Orientation I' M'}
    (h : o.Diffeomorphic o') : Nonempty (M ≃ₜ M') :=
  h.elim fun f _ => ⟨f.toHomeomorph⟩

/-- Related nonempty oriented manifolds have the same dimension. -/
theorem Diffeomorphic.finrank_eq [Nonempty M] {o : Orientation I M} {o' : Orientation I' M'}
    (h : o.Diffeomorphic o') : finrank ℝ E = finrank ℝ E' :=
  h.elim fun _ hf => (hf (Classical.arbitrary M)).elim fun A _ => A.finrank_eq

/-- The diffeomorphism has to be smooth: there are oriented smooth manifolds between which a
diffeomorphism of class `C^1`, so a homeomorphism with an invertible differential, preserves
orientation, and which are not related.  They are two lines with a doubled origin. -/
theorem exists_preserves_not_diffeomorphic : ∃ (M M' : Type) (_ : TopologicalSpace M)
    (_ : ChartedSpace ℝ M) (_ : IsManifold 𝓘(ℝ, ℝ) ∞ M) (_ : TopologicalSpace M')
    (_ : ChartedSpace ℝ M') (_ : IsManifold 𝓘(ℝ, ℝ) ∞ M') (o : Orientation 𝓘(ℝ, ℝ) M)
    (o' : Orientation 𝓘(ℝ, ℝ) M'),
    (∃ f : M ≃ₘ^1⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ M', o.Preserves o' f) ∧ ¬ o.Diffeomorphic o' := by
  obtain ⟨M, M', _, _, _, _, _, _, o, o', hf, h⟩ := exists_preserves_isEmpty_diffeomorph
  exact ⟨M, M', _, _, inferInstance, _, _, inferInstance, o, o', hf, fun ⟨f, _⟩ => h.false f⟩

end Relation

section Sum

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M M' N N' : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [TopologicalSpace N'] [ChartedSpace H N'] [IsManifold I ∞ N']

/-- A disjoint union of oriented manifolds does not depend on the order of the summands. -/
theorem diffeomorphic_sum_comm (o : Orientation I M) (o' : Orientation I M') :
    (o.sum o').Diffeomorphic (o'.sum o) :=
  ⟨Diffeomorph.sumComm I M ∞ M', preserves_sumSwap o o'⟩

/-- Disjoint unions of related oriented manifolds are related. -/
theorem Diffeomorphic.sum {o : Orientation I M} {o' : Orientation I M'} {o₂ : Orientation I N}
    {o₂' : Orientation I N'} (h : o.Diffeomorphic o₂) (h' : o'.Diffeomorphic o₂') :
    (o.sum o').Diffeomorphic (o₂.sum o₂') :=
  h.elim fun f hf => h'.elim fun g hg => ⟨Diffeomorph.sumCongr f g, Preserves.sumMap hf hg⟩

end Sum

section Prod

variable {E F E' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H G H' G' : Type v} [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace H']
  [TopologicalSpace G'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {I' : ModelWithCorners ℝ E' H'} {J' : ModelWithCorners ℝ F G'}
  {M N M' N' : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [TopologicalSpace N'] [ChartedSpace G' N'] [IsManifold J' ∞ N']

/-- Products of related oriented manifolds are related, for the product orientations. -/
theorem Diffeomorphic.prod {o₁ : Orientation I M} {o₂ : Orientation J N}
    {o₁' : Orientation I' M'} {o₂' : Orientation J' N'} (h : o₁.Diffeomorphic o₁')
    (h' : o₂.Diffeomorphic o₂') : (o₁.prod o₂).Diffeomorphic (o₁'.prod o₂') :=
  h.elim fun f hf => h'.elim fun g hg => ⟨Diffeomorph.prodCongr f g,
    Preserves.prodMap hf hg (f.mdifferentiable (by simp)) (g.mdifferentiable (by simp))⟩

end Prod

section Model

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A real vector space of positive dimension, with any orientation, is related to the same
space with any other orientation: an invertible linear map exchanges the two. -/
theorem diffeomorphic_ofModel_of_finrank_pos (h0 : 0 < finrank ℝ E)
    (w w' : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (ofModel 𝓘(ℝ, E) w).Diffeomorphic (ofModel 𝓘(ℝ, E) w') :=
  (exists_linearEquiv_map_eq h0 w w').elim fun A hA =>
    ⟨A.toContinuousLinearEquiv.toDiffeomorph,
      hA ▸ preserves_ofModel_continuousLinearEquiv A.toContinuousLinearEquiv w⟩

end Model

section ModelZero

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the zero vector space, the two orientations are not related: a constant orientation is
related to another one only if they are equal. -/
theorem diffeomorphic_ofModel_iff_of_finrank_eq_zero (h0 : finrank ℝ E = 0)
    (w w' : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (ofModel 𝓘(ℝ, E) w).Diffeomorphic (ofModel 𝓘(ℝ, E) w') ↔ w = w' :=
  ⟨fun h => h.elim fun _ hf => eq_of_preservesAt_ofModel_of_finrank_eq_zero h0 (hf 0),
    fun h => h ▸ Diffeomorphic.refl _⟩

end ModelZero

/-- Euclidean 3-space with an orientation is related to Euclidean 3-space with the opposite
orientation, for instance by a reflection. -/
theorem diffeomorphic_neg_euclidean_three
    (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
    (ofModel (𝓡 3) w).Diffeomorphic (ofModel (𝓡 3) (-w)) :=
  diffeomorphic_ofModel_of_finrank_pos (by simp) w (-w)

/-- The sphere `Sⁿ` with its standard orientation is related to the same sphere with the opposite
orientation: the reflection in a coordinate hyperplane is a diffeomorphism of the sphere which
reverses orientation.  For `n = 3` this is the 3-sphere and its mirror image. -/
theorem diffeomorphic_neg_sphereOrientation (n : ℕ) :
    (sphereOrientation n).Diffeomorphic (-sphereOrientation n) := by
  have hv : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by simp
  have hdet : LinearMap.det ((Submodule.span ℝ
      {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ.reflection.toLinearEquiv :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) < 0 := by
    have h1 := (Submodule.span ℝ
      {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ.det_reflection
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
    exact h1.trans_lt (by norm_num)
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hc : ∀ B : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      ContMDiff (𝓡 n) (𝓡 n) ∞ (sphereEquiv B) := fun B =>
    (contMDiff_sphereEquiv (n := n) B).of_le le_top
  exact ⟨⟨sphereEquiv (Submodule.span ℝ
      {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ.reflection,
    hc _, hc (LinearIsometryEquiv.symm _)⟩, (reverses_sphereEquiv_iff n _).2 hdet⟩

/-- Spheres of different dimensions, with their standard orientations, are not related. -/
theorem not_diffeomorphic_sphereOrientation_of_ne {m n : ℕ} (h : m ≠ n) :
    ¬ (sphereOrientation m).Diffeomorphic (sphereOrientation n) := fun hd => by
  have hne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have h1 := hd.finrank_eq
  simp only [finrank_euclideanSpace_fin] at h1
  exact h h1

/-- The oriented point is not related to the point with the opposite sign. -/
theorem not_diffeomorphic_neg_point
    (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0))))) :
    ¬ (ofModel (𝓡 0) w).Diffeomorphic (ofModel (𝓡 0) (-w)) := fun h =>
  Module.Ray.ne_neg_self w ((diffeomorphic_ofModel_iff_of_finrank_eq_zero (by simp) w (-w)).1 h)

/-- The half-line `[0, ∞)` is not related to the half-line with the opposite orientation: a
diffeomorphism of the half-line fixes its end point, so it is increasing.  So the relation sees
orientations also on connected manifolds of positive dimension. -/
theorem not_diffeomorphic_neg_halfLine
    (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))) :
    ¬ (ofModel (𝓡∂ 1) w).Diffeomorphic (ofModel (𝓡∂ 1) (-w)) := by
  rintro ⟨f, hf⟩
  obtain ⟨x, hx⟩ := f.surjective ⟨0, le_rfl⟩
  obtain ⟨A, hA, h⟩ := hf x
  let B : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := A
  have hd : HasFDerivWithinAt (fun y => (𝓡∂ 1) (f ((𝓡∂ 1).symm y)))
      (B : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)).toContinuousLinearMap
      (Set.range (𝓡∂ 1)) ((𝓡∂ 1) x) := by
    have h1 : (B : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)).toContinuousLinearMap =
      mfderiv (𝓡∂ 1) (𝓡∂ 1) f x := ContinuousLinearMap.ext hA
    exact h1 ▸ (f.mdifferentiable (by simp) x).hasMFDerivAt.2
  have h0 : 0 ≤ B (EuclideanSpace.single 0 1) 0 := by
    refine IsLocalMinOn.hasFDerivWithinAt_nonneg (IsMinOn.localize fun y _ => ?_)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp_hasFDerivWithinAt _ hd)
      (mem_posTangentConeAt_of_segment_subset
        ((𝓡∂ 1).convex_range.segment_subset (Set.mem_range_self x) ?_))
    · have h1 : (f ((𝓡∂ 1).symm ((𝓡∂ 1) x))).1 0 = 0 := by
        rw [(𝓡∂ 1).left_inv]
        exact congrArg (fun z : EuclideanHalfSpace 1 => z.1 0) hx
      exact h1.trans_le (f ((𝓡∂ 1).symm y)).2
    · rw [range_modelWithCornersEuclideanHalfSpace]
      exact add_nonneg x.2 (by simp)
  have hdet : LinearMap.det (B : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
      B (EuclideanSpace.single 0 1) 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis, Matrix.det_fin_one,
      LinearMap.toMatrix_apply]
    simp
  have hpos := lt_of_le_of_ne (h0.trans_eq hdet.symm) (LinearEquiv.isUnit_det' B).ne_zero.symm
  have h1 := (_root_.Orientation.map_eq_iff_det_pos w B (Fintype.card_fin _)).2 hpos
  exact Module.Ray.ne_neg_self w (h1.symm.trans ((reindex_finCongr_self _ _).symm.trans h))

/-- The oriented line is not related to an oriented point. -/
theorem not_diffeomorphic_line_point
    (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))))
    (w' : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0))))) :
    ¬ (ofModel (𝓡 1) w).Diffeomorphic (ofModel (𝓡 0) w') := fun h => by
  have h1 := h.finrank_eq
  simp at h1

/-- Two points with different signs: the two ways of distributing the signs are related, by the
exchange of the points. -/
theorem diffeomorphic_two_points_swap
    (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0))))) :
    ((ofModel (𝓡 0) w).sum (ofModel (𝓡 0) (-w))).Diffeomorphic
      ((ofModel (𝓡 0) (-w)).sum (ofModel (𝓡 0) w)) :=
  diffeomorphic_sum_comm _ _

/-- Two points with equal signs are not related to two points with different signs. -/
theorem not_diffeomorphic_two_points
    (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0))))) :
    ¬ ((ofModel (𝓡 0) w).sum (ofModel (𝓡 0) w)).Diffeomorphic
      ((ofModel (𝓡 0) w).sum (ofModel (𝓡 0) (-w))) := by
  rintro ⟨f, hf⟩
  obtain ⟨p, hp⟩ := f.toEquiv.surjective (Sum.inr 0)
  have h1 := toFun_eq_of_preservesAt_of_finrank_eq_zero (by simp) (hf p)
  have h2 : f p = Sum.inr 0 := hp
  rw [h2] at h1
  rcases p with x | x
  · exact Module.Ray.ne_neg_self w h1
  · exact Module.Ray.ne_neg_self w h1

end Orientation

end Manifold
