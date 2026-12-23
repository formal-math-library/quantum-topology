/-
Tests for orientation-preserving homeomorphisms of oriented manifolds.
-/
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Topology.LocalDegreeNormed
import Canon.Topology.OrientationPreserving
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for `Manifold.Orientation.HomeomorphPreserves`

* The identity preserves every orientation and carries an orientation to no other one; composites
  and inverses of orientation-preserving homeomorphisms preserve orientation; reversing both
  orientations changes nothing; no homeomorphism both preserves and reverses orientation.
* A homeomorphism that is differentiable, with a differential carrying the one orientation to the
  other, preserves orientation, and conversely: where an orientation-preserving homeomorphism is
  differentiable with injective differential, the differential carries the one orientation to the
  other.  So for diffeomorphisms of manifolds without boundary the notion is
  `Manifold.Orientation.Preserves`.
* The notion is invariant under orientation-preserving diffeomorphisms of the source and of the
  target, so it does not depend on the charts.
* A linear isometry restricted to the sphere `Sⁿ` preserves the standard orientation exactly when
  its determinant is positive: rotations do, and a reflection does not, but carries the standard
  orientation to its opposite.
* On a finite-dimensional normed space with a constant orientation the notion agrees with the
  local degree of `IsOrientationPreservingAt`; an invertible linear map preserves orientation
  exactly when its determinant is positive, one that fixes a hyperplane pointwise exactly when it
  multiplies the transverse direction by a positive factor, and `x ↦ -x` exactly in even
  dimension.
* On the real line the orientation-preserving homeomorphisms are exactly the strictly increasing
  ones, and those carrying an orientation to the opposite one are exactly the strictly decreasing
  ones.  So `x ↦ x ^ 3` preserves orientation although its differential vanishes at `0`, and
  `x ↦ -x` does not preserve orientation.
* In dimension zero orientations are signs: a homeomorphism of the point preserves a pair of signs
  exactly when they are equal.
-/

namespace Manifold

namespace Orientation

open scoped Manifold Topology ContDiff
open Module Set

universe u

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']

/-- The identity homeomorphism preserves every orientation. -/
theorem homeomorphPreserves_refl (o : Orientation I M) :
    o.HomeomorphPreserves o (Homeomorph.refl M) :=
  homeomorphPreserves_id o

/-- A homeomorphism that preserves a pair of orientations preserves the pair of reversed
orientations. -/
theorem HomeomorphPreserves.neg {o : Orientation I M} {o' : Orientation I' M'} {h : M ≃ₜ M'}
    (hh : o.HomeomorphPreserves o' h) : (-o).HomeomorphPreserves (-o') h := by
  refine homeomorphPreserves_iff_forall_exists_chart.2 fun x hx => ?_
  obtain ⟨A, U, G, hA, hU, hG, hv⟩ := homeomorphPreserves_iff_forall_exists_chart.1 hh x hx
  refine ⟨A, U, G, ?_, hU, hG, hv⟩
  exact (Orientation.reindex_map_neg A.finrank_eq A (o.toFun x)).trans (congrArg Neg.neg hA)

/-- A composite of orientation-preserving homeomorphisms preserves orientation, the middle
manifold having no boundary: the two deformations are carried out one after the other. -/
theorem HomeomorphPreserves.trans [FiniteDimensional ℝ E'] [BoundarylessManifold I' M']
    {o : Orientation I M} {o' : Orientation I' M'} {o'' : Orientation I'' M''} {h : M ≃ₜ M'}
    {h' : M' ≃ₜ M''}
    (hh : o.HomeomorphPreserves o' h) (hh' : o'.HomeomorphPreserves o'' h') :
    o.HomeomorphPreserves o'' (h.trans h') :=
  hh.trans_of_isInteriorPoint hh' fun _ _ => BoundarylessManifold.isInteriorPoint

/-- A homeomorphism of finite-dimensional manifolds which is differentiable at every interior
point, with a differential there that carries the one orientation to the other, preserves
orientation: near the point it is deformed to its differential along straight lines. -/
theorem homeomorphPreserves_of_preservesAt
    {o : Orientation I M} {o' : Orientation I' M'} {h : M ≃ₜ M'}
    (hd : ∀ x, I.IsInteriorPoint x → MDifferentiableAt I I' h x)
    (hp : ∀ x, I.IsInteriorPoint x → o.PreservesAt o' h x) :
    o.HomeomorphPreserves o' h :=
  homeomorphPreserves_of_forall_preservesAt hd hp

/-- Conversely, where an orientation-preserving homeomorphism of finite-dimensional manifolds is
differentiable with an injective differential, the differential carries the one orientation to
the other: the local degree of a differentiable map is the sign of its Jacobian determinant. -/
theorem HomeomorphPreserves.preservesAt
    {o : Orientation I M} {o' : Orientation I' M'} {h : M ≃ₜ M'}
    (hh : o.HomeomorphPreserves o' h) {x : M} (hx : I.IsInteriorPoint x)
    (hd : MDifferentiableAt I I' h x) (hinj : Function.Injective (mfderiv I I' h x)) :
    o.PreservesAt o' h x := by
  obtain ⟨A, U, G, hAo, hU, hG, hv⟩ := homeomorphPreserves_iff_forall_exists_chart.1 hh x hx
  let D : E →L[ℝ] E' := mfderiv I I' h x
  let A' : E ≃ₗ[ℝ] E' := A
  set p : E := extChartAt I x x with hp_def
  set q : E' := extChartAt I' (h x) (h x) with hq_def
  set F : E → E' := writtenInExtChartAt I I' x h with hF_def
  have hF : HasFDerivAt F D p :=
    hd.hasMFDerivAt.2.hasFDerivAt (range_mem_nhds_isInteriorPoint hx)
  have hFp : F p = q := by
    simp [hF_def, writtenInExtChartAt, hp_def, hq_def]
  have : FiniteDimensional ℝ E' := A'.finiteDimensional
  let B : E' →L[ℝ] E := LinearMap.toContinuousLinearMap (A'.symm : E' →ₗ[ℝ] E)
  have hBA : ∀ w : E, B (A' w) = w := fun w => A'.symm_apply_apply w
  have hAB : ∀ w : E', A' (B w) = w := fun w => A'.apply_symm_apply w
  have hk : HasFDerivAt (B ∘ F) (B.comp D) p := B.hasFDerivAt.comp p hF
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  -- the homeomorphism, read in the charts and followed by the inverse of `A`, has local degree one
  have hop : IsOrientationPreservingAt (B ∘ F) p := by
    refine isOrientationPreservingAt_of_homotopy hk.continuousAt hε
      (fun t y => B (G (y, t) - q)) ?_ ?_ ?_ ?_
    · have h1 : ContinuousOn (fun z : ℝ × E => G (z.2, z.1))
          (Icc (0 : ℝ) 1 ×ˢ (Metric.ball p ε \ {p})) :=
        hG.comp (by fun_prop : Continuous fun z : ℝ × E => (z.2, z.1)).continuousOn
          (fun z hz => ⟨hball hz.2.1, hz.1⟩)
      exact B.continuous.comp_continuousOn (h1.sub continuousOn_const)
    · intro y hy
      show B (G (y, 0) - q) = B (F y) - B (F p)
      rw [(hv y (hball hy.1)).1, hFp, map_sub]
      rfl
    · intro y hy
      show B (G (y, 1) - q) = y - p
      rw [(hv y (hball hy.1)).2.1]
      exact hBA _
    · intro t ht y hy h0
      have h1 : G (y, t) - q = 0 := by
        have h2 := congrArg A' h0
        rwa [hAB, map_zero] at h2
      exact hy.2 (((hv y (hball hy.1)).2.2 t ht).1 (sub_eq_zero.1 h1))
  have hne : (B.comp D).det ≠ 0 := by
    intro h0
    have h1 := LinearMap.bot_lt_ker_of_det_eq_zero
      (f := ((B.comp D : E →L[ℝ] E) : E →ₗ[ℝ] E)) h0
    have h2 : LinearMap.ker ((B.comp D : E →L[ℝ] E) : E →ₗ[ℝ] E) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro a b hab
      have h3 : A' (B (D a)) = A' (B (D b)) := congrArg A' hab
      rw [hAB, hAB] at h3
      exact hinj h3
    rw [h2] at h1
    exact lt_irrefl _ h1
  have hdet : 0 < (B.comp D).det := by
    by_contra hneg
    exact not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg hk
      (lt_of_le_of_ne (not_lt.1 hneg) hne) hop
  let C : E ≃ₗ[ℝ] E := ((B.comp D).toContinuousLinearEquivOfDetNeZero hne).toLinearEquiv
  have hC : ∀ w : E, C w = B (D w) := fun w => rfl
  let ox : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun x
  have hCo : _root_.Orientation.map (Fin (finrank ℝ E)) C ox = ox :=
    (_root_.Orientation.map_eq_iff_det_pos ox C (Fintype.card_fin _)).2 hdet
  have hCA : ∀ w : E, A' (C w) = D w := fun w => (congrArg A' (hC w)).trans (hAB (D w))
  refine ⟨C.trans A', hCA, ?_⟩
  refine (Orientation.PreservesAt.reindex_map_trans C A' rfl A'.finrank_eq
    (C.trans A').finrank_eq ox).trans ?_
  rw [Orientation.reindex_finCongr_self, hCo]
  exact hAo

/-- The inverse of an orientation-preserving homeomorphism preserves orientation, the source
manifold having no boundary: the deformation is run backwards and read through the inverse. -/
theorem HomeomorphPreserves.symm [FiniteDimensional ℝ E'] [BoundarylessManifold I M]
    {o : Orientation I M} {o' : Orientation I' M'} {h : M ≃ₜ M'}
    (hh : o.HomeomorphPreserves o' h) : o'.HomeomorphPreserves o h.symm :=
  hh.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint

/-- The identity carries one orientation to another only if they are equal, on a manifold
without boundary. -/
theorem homeomorphPreserves_refl_iff [BoundarylessManifold I M] {o o' : Orientation I M} :
    o.HomeomorphPreserves o' (Homeomorph.refl M) ↔ o = o' := by
  constructor
  · intro hh
    refine Orientation.ext fun x => ?_
    have hinj : Function.Injective (mfderiv I I (Homeomorph.refl M) x) := by
      have h1 : mfderiv I I (Homeomorph.refl M) x = ContinuousLinearMap.id ℝ (TangentSpace I x) :=
        mfderiv_id
      rw [h1]
      exact Function.injective_id
    obtain ⟨A, hA, hAo⟩ := hh.preservesAt BoundarylessManifold.isInteriorPoint
      mdifferentiableAt_id hinj
    have hA' : A = LinearEquiv.refl ℝ (TangentSpace I x) := by
      ext v
      rw [hA v]
      have h1 : mfderiv I I (Homeomorph.refl M) x = ContinuousLinearMap.id ℝ (TangentSpace I x) :=
        mfderiv_id
      rw [h1]
      rfl
    subst hA'
    refine Eq.trans ?_ hAo
    refine ((Orientation.reindex_finCongr_self _ _).trans ?_).symm
    exact DFunLike.congr_fun
      (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E))) _
  · rintro rfl
    exact homeomorphPreserves_refl o

/-- No homeomorphism of nonempty manifolds without boundary both preserves and reverses
orientation, in any dimension. -/
theorem HomeomorphPreserves.not_neg [FiniteDimensional ℝ E'] [BoundarylessManifold I M]
    [BoundarylessManifold I' M'] [Nonempty M] {o : Orientation I M} {o' : Orientation I' M'}
    {h : M ≃ₜ M'} (hh : o.HomeomorphPreserves o' h) : ¬ o.HomeomorphPreserves (-o') h := by
  intro hn
  have h1 : (-o).HomeomorphPreserves o (h.trans h.symm) := hh.neg.trans hn.symm
  rw [Homeomorph.self_trans_symm, homeomorphPreserves_refl_iff] at h1
  obtain ⟨x⟩ := ‹Nonempty M›
  have h2 : -o.toFun x = o.toFun x := congrArg (fun u : Orientation I M => u.toFun x) h1
  exact Module.Ray.ne_neg_self (o.toFun x) h2.symm

end General

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- A diffeomorphism whose differential carries the one orientation to the other is an
orientation-preserving homeomorphism. -/
theorem Preserves.homeomorphPreserves {o : Orientation I M} {o' : Orientation I' M'}
    {f : M ≃ₘ^∞⟮I, I'⟯ M'} (hf : o.Preserves o' f) :
    o.HomeomorphPreserves o' f.toHomeomorph :=
  homeomorphPreserves_of_forall_preservesAt (fun x _ => f.mdifferentiable (by simp) x) (fun x _ => hf x)

/-- Oriented manifolds related by an orientation-preserving diffeomorphism are related by an
orientation-preserving homeomorphism. -/
theorem Diffeomorphic.exists_homeomorphPreserves {o : Orientation I M} {o' : Orientation I' M'}
    (hd : o.Diffeomorphic o') : ∃ h : M ≃ₜ M', o.HomeomorphPreserves o' h :=
  hd.elim fun f hf => ⟨f.toHomeomorph, hf.homeomorphPreserves⟩

/-- For a diffeomorphism of manifolds without boundary, preserving orientation as a homeomorphism
is the same as preserving orientation through the differential: on diffeomorphisms the notion
gives back `Manifold.Orientation.Preserves`. -/
theorem homeomorphPreserves_toHomeomorph_iff [BoundarylessManifold I M] {o : Orientation I M}
    {o' : Orientation I' M'} (f : M ≃ₘ^∞⟮I, I'⟯ M') :
    o.HomeomorphPreserves o' f.toHomeomorph ↔ o.Preserves o' f := by
  refine ⟨fun hh x => ?_, Preserves.homeomorphPreserves⟩
  have hinj : Function.Injective (mfderiv I I' f x) :=
    (f.mfderivToContinuousLinearEquiv (by simp) x).injective
  exact hh.preservesAt BoundarylessManifold.isInteriorPoint (f.mdifferentiable (by simp) x) hinj

end Smooth

section Natural

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {K' : Type*} [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace K' N'] [IsManifold J' ∞ N']

/-- The notion does not depend on the coordinates: for manifolds without boundary, if `φ` and `ψ`
are orientation-preserving diffeomorphisms of the source and of the target onto further oriented
manifolds, a homeomorphism `h` preserves orientation exactly when `ψ ∘ h ∘ φ⁻¹` does.  So the
preferred charts of the definition may be replaced by any smooth coordinates that respect the
orientations. -/
theorem homeomorphPreserves_conj_iff [BoundarylessManifold I M] [BoundarylessManifold I' M']
    [BoundarylessManifold J N] [BoundarylessManifold J' N']
    {o : Orientation I M} {o' : Orientation I' M'} {u : Orientation J N} {u' : Orientation J' N'}
    {φ : M ≃ₘ^∞⟮I, J⟯ N} {ψ : M' ≃ₘ^∞⟮I', J'⟯ N'} (hφ : o.Preserves u φ) (hψ : o'.Preserves u' ψ)
    (h : M ≃ₜ M') :
    u.HomeomorphPreserves u' ((φ.toHomeomorph.symm.trans h).trans ψ.toHomeomorph) ↔
      o.HomeomorphPreserves o' h := by
  constructor
  · intro hh
    have h1 : o.HomeomorphPreserves o' ((φ.toHomeomorph.trans
        ((φ.toHomeomorph.symm.trans h).trans ψ.toHomeomorph)).trans ψ.symm.toHomeomorph) :=
      (hφ.homeomorphPreserves.trans hh).trans hψ.diffeomorph_symm.homeomorphPreserves
    have e : (φ.toHomeomorph.trans
        ((φ.toHomeomorph.symm.trans h).trans ψ.toHomeomorph)).trans ψ.symm.toHomeomorph = h := by
      ext x
      simp
    rwa [e] at h1
  · intro hh
    exact (hφ.diffeomorph_symm.homeomorphPreserves.trans hh).trans hψ.homeomorphPreserves

end Natural

/-- The restriction to the sphere `Sⁿ` of a linear isometry of `ℝⁿ⁺¹` with positive determinant,
for instance a rotation of the 3-sphere, is an orientation-preserving homeomorphism for the
standard orientation. -/
theorem exists_homeomorphPreserves_sphereOrientation (n : ℕ)
    (A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hA : 0 < LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))) :
    ∃ h : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (∀ x, (h x : EuclideanSpace ℝ (Fin (n + 1))) = A x) ∧
        (sphereOrientation n).HomeomorphPreserves (sphereOrientation n) h := by
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hc : ∀ B : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      ContMDiff (𝓡 n) (𝓡 n) ∞ (sphereEquiv B) := fun B =>
    (contMDiff_sphereEquiv (n := n) B).of_le le_top
  exact ⟨(⟨sphereEquiv A, hc _, hc (LinearIsometryEquiv.symm _)⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).toHomeomorph, fun _ => rfl,
    Preserves.homeomorphPreserves ((preserves_sphereEquiv_iff n A).2 hA)⟩

/-- The sphere `Sⁿ` has a homeomorphism that carries its standard orientation to the opposite
one: the reflection in a coordinate hyperplane.  For `n = 3` this is the mirror image of the
3-sphere. -/
theorem exists_homeomorphPreserves_neg_sphereOrientation (n : ℕ) :
    ∃ h : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (sphereOrientation n).HomeomorphPreserves (-sphereOrientation n) h := by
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
  exact ⟨(⟨sphereEquiv (Submodule.span ℝ
      {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ.reflection,
    hc _, hc (LinearIsometryEquiv.symm _)⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).toHomeomorph,
    Preserves.homeomorphPreserves ((reverses_sphereEquiv_iff n _).2 hdet)⟩

/-- A homeomorphism of the sphere `Sⁿ` which is the restriction of a linear isometry of `ℝⁿ⁺¹`
preserves the standard orientation exactly when the isometry has positive determinant. -/
theorem homeomorphPreserves_sphereOrientation_iff (n : ℕ)
    (A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hA : ∀ x, (h x : EuclideanSpace ℝ (Fin (n + 1))) = A x) :
    (sphereOrientation n).HomeomorphPreserves (sphereOrientation n) h ↔
      0 < LinearMap.det (A.toLinearEquiv :
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) := by
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hc : ∀ B : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      ContMDiff (𝓡 n) (𝓡 n) ∞ (sphereEquiv B) := fun B =>
    (contMDiff_sphereEquiv (n := n) B).of_le le_top
  have hf : h = (⟨sphereEquiv A, hc _, hc (LinearIsometryEquiv.symm _)⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).toHomeomorph :=
    Homeomorph.ext fun x => Subtype.ext (hA x)
  rw [hf, homeomorphPreserves_toHomeomorph_iff]
  exact preserves_sphereEquiv_iff n A

/-- The mirror image of the sphere `Sⁿ`, its reflection in a hyperplane, does not preserve the
standard orientation, in any dimension: for `n = 3` no reflection of the 3-sphere is an
orientation-preserving homeomorphism. -/
theorem not_homeomorphPreserves_sphereOrientation_reflection (n : ℕ)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0)
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hh : ∀ x, (h x : EuclideanSpace ℝ (Fin (n + 1))) = (Submodule.span ℝ {v})ᗮ.reflection x) :
    ¬ (sphereOrientation n).HomeomorphPreserves (sphereOrientation n) h := by
  rw [homeomorphPreserves_sphereOrientation_iff n _ h hh]
  have h1 := (Submodule.span ℝ {v})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
  exact not_lt.2 (h1.le.trans (by norm_num))

section Line

/-- The criterion behind the two tests on the real line: if `c ≠ 0` is such that a linear
automorphism `A` of the line carries the orientation `s` to `s'` exactly when `c * A 1` is
positive, then a homeomorphism `h` of the line carries `s` to `s'` in the sense of
`HomeomorphPreserves` exactly when `c * (h v - h u)` is positive for all `u < v`. -/
theorem homeomorphPreserves_real_iff_aux (s s' : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (c : ℝ) (hc : c ≠ 0)
    (hcs : ∀ A : ℝ ≃ₗ[ℝ] ℝ, _root_.Orientation.map (Fin (finrank ℝ ℝ)) A s = s' ↔ 0 < c * A 1)
    (h : ℝ ≃ₜ ℝ) :
    (ofModel 𝓘(ℝ, ℝ) s).HomeomorphPreserves (ofModel 𝓘(ℝ, ℝ) s') h ↔
      ∀ u v : ℝ, u < v → 0 < c * (h v - h u) := by
  constructor
  · intro hh
    by_contra hcon
    -- in the bad case the sign is wrong for every pair
    have hbad : ∀ v : ℝ, 0 < v → c * (h v - h 0) < 0 := by
      rcases h.continuous.strictMono_of_inj h.injective with hm | ha
      · rcases lt_or_gt_of_ne hc with hneg | hpos
        · intro v hv
          exact mul_neg_of_neg_of_pos hneg (sub_pos.2 (hm hv))
        · exact absurd (fun u v huv => mul_pos hpos (sub_pos.2 (hm huv))) hcon
      · rcases lt_or_gt_of_ne hc with hneg | hpos
        · exact absurd (fun u v huv => mul_pos_of_neg_of_neg hneg (sub_neg.2 (ha huv))) hcon
        · intro v hv
          exact mul_neg_of_pos_of_neg hpos (sub_neg.2 (ha hv))
    obtain ⟨A, U, G, hA, hU, hG, hv⟩ :=
      homeomorphPreserves_iff_forall_exists_chart.1 hh 0 BoundarylessManifold.isInteriorPoint
    have hA' : 0 < c * (show ℝ ≃ₗ[ℝ] ℝ from A) 1 :=
      (hcs _).1 ((Orientation.reindex_finCongr_self _ _).symm.trans hA)
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
      PartialEquiv.refl_symm] at hU hv
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    have hvU : ε / 2 ∈ U := hεU (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith)
    obtain ⟨h0, h1, h2⟩ := hv (ε / 2) hvU
    have hcont : ContinuousOn (fun t : ℝ => c * (G (ε / 2, t) - h 0)) (Icc 0 1) := by
      have : ContinuousOn (fun t : ℝ => G (ε / 2, t)) (Icc 0 1) :=
        hG.comp (Continuous.continuousOn (by fun_prop)) (fun t ht => ⟨hvU, ht⟩)
      exact continuousOn_const.mul (this.sub continuousOn_const)
    have hlin : (show ℝ ≃ₗ[ℝ] ℝ from A) (ε / 2 - 0) = (ε / 2) * (show ℝ ≃ₗ[ℝ] ℝ from A) 1 := by
      have := (show ℝ ≃ₗ[ℝ] ℝ from A).map_smul (ε / 2) 1
      simpa using this
    have hmem : (0 : ℝ) ∈ Icc (c * (G (ε / 2, 0) - h 0)) (c * (G (ε / 2, 1) - h 0)) := by
      constructor
      · rw [h0]
        exact (hbad _ (by positivity)).le
      · have h1' : G (ε / 2, 1) - h 0 = (ε / 2) * (show ℝ ≃ₗ[ℝ] ℝ from A) 1 := h1.trans hlin
        rw [h1']
        have : 0 < ε / 2 * (c * (show ℝ ≃ₗ[ℝ] ℝ from A) 1) := by positivity
        nlinarith
    obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont hmem
    have hGt : G (ε / 2, t) = h 0 := by
      have := (mul_eq_zero.1 hzero).resolve_left hc
      exact sub_eq_zero.1 this
    have : ε / 2 = 0 := (h2 t ht).1 hGt
    linarith
  · refine fun hmono => homeomorphPreserves_iff_forall_exists_chart.2 fun x _ => ?_
    have hcc : 0 < c * c := mul_self_pos.2 hc
    refine ⟨LinearEquiv.smulOfNeZero ℝ ℝ c hc, univ,
      fun z => (1 - z.2) * h z.1 + z.2 * (h x + c * (z.1 - x)), ?_, Filter.univ_mem, ?_, ?_⟩
    · refine (Orientation.reindex_finCongr_self _ _).trans ((hcs _).2 ?_)
      simpa using hcc
    · exact Continuous.continuousOn (by fun_prop)
    · intro v _
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
        PartialEquiv.refl_symm]
      refine ⟨by ring, ?_, ?_⟩
      · change (1 - (1 : ℝ)) * h v + 1 * (h x + c * (v - x)) - h x = c • (v - x)
        rw [smul_eq_mul]
        ring
      · intro t ht
        constructor
        · intro hG
          by_contra hne
          have key : c * ((1 - t) * h v + t * (h x + c * (v - x)) - h x) =
              (1 - t) * (c * (h v - h x)) + t * (c * c * (v - x)) := by ring
          have hz : (1 - t) * (c * (h v - h x)) + t * (c * c * (v - x)) = 0 := by
            rw [← key, hG, sub_self, mul_zero]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : c * (h v - h x) < 0 := by
              have := hmono v x hlt
              linarith
            have h2 : c * c * (v - x) < 0 := mul_neg_of_pos_of_neg hcc (sub_neg.2 hlt)
            rcases eq_or_lt_of_le ht.1 with h0 | h0
            · rw [← h0] at hz
              linarith
            · nlinarith [ht.2]
          · have h1 : 0 < c * (h v - h x) := hmono x v hgt
            have h2 : 0 < c * c * (v - x) := mul_pos hcc (sub_pos.2 hgt)
            rcases eq_or_lt_of_le ht.1 with h0 | h0
            · rw [← h0] at hz
              linarith
            · nlinarith [ht.2]
        · intro hv'
          subst hv'
          ring

/-- On the real line with either of its orientations, the orientation-preserving homeomorphisms
are exactly the strictly increasing ones.  So `x ↦ x ^ 3`, which is not a diffeomorphism, preserves
orientation, and `x ↦ -x` does not. -/
theorem homeomorphPreserves_real_iff_strictMono
    (s : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) (h : ℝ ≃ₜ ℝ) :
    (ofModel 𝓘(ℝ, ℝ) s).HomeomorphPreserves (ofModel 𝓘(ℝ, ℝ) s) h ↔ StrictMono h := by
  rw [homeomorphPreserves_real_iff_aux s s 1 one_ne_zero (fun A => by
    rw [_root_.Orientation.map_eq_iff_det_pos s A (by simp), LinearMap.det_ring, one_mul]
    rfl)]
  constructor
  · intro hh u v huv
    have := hh u v huv
    linarith
  · intro hh u v huv
    have := hh huv
    linarith

/-- On the real line, the homeomorphisms that carry an orientation to the opposite one are exactly
the strictly decreasing ones. -/
theorem homeomorphPreserves_real_neg_iff_strictAnti
    (s : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) (h : ℝ ≃ₜ ℝ) :
    (ofModel 𝓘(ℝ, ℝ) s).HomeomorphPreserves (ofModel 𝓘(ℝ, ℝ) (-s)) h ↔ StrictAnti h := by
  rw [homeomorphPreserves_real_iff_aux s (-s) (-1) (by norm_num) (fun A => by
    rw [_root_.Orientation.map_eq_neg_iff_det_neg s A (by simp), LinearMap.det_ring]
    constructor
    · intro h1
      have : (A : ℝ →ₗ[ℝ] ℝ) 1 = A 1 := rfl
      linarith
    · intro h1
      have : (A : ℝ →ₗ[ℝ] ℝ) 1 = A 1 := rfl
      linarith)]
  constructor
  · intro hh u v huv
    have := hh u v huv
    linarith
  · intro hh u v huv
    have := hh huv
    linarith

/-- The homeomorphism `x ↦ x ^ 3` of the real line. -/
noncomputable def cubeHomeomorph : ℝ ≃ₜ ℝ :=
  ((Odd.strictMono_pow (R := ℝ) (n := 3) ⟨1, rfl⟩).orderIsoOfSurjective _
    ((continuous_pow 3).surjective (Filter.tendsto_pow_atTop (by norm_num))
      (by
        have h1 : Filter.Tendsto (fun x : ℝ => -((-x) ^ 3)) Filter.atBot Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp
            ((Filter.tendsto_pow_atTop (by norm_num)).comp Filter.tendsto_neg_atBot_atTop)
        refine h1.congr fun x => ?_
        ring))).toHomeomorph

/-- The value of the homeomorphism `cubeHomeomorph` at `x` is `x ^ 3`. -/
theorem cubeHomeomorph_apply (x : ℝ) : cubeHomeomorph x = x ^ 3 := rfl

/-- The homeomorphism `x ↦ x ^ 3` of the real line preserves orientation, although it is not a
diffeomorphism: its differential at `0` vanishes, so it does not preserve orientation there in
the differentiable sense. -/
theorem homeomorphPreserves_cubeHomeomorph (s : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    (ofModel 𝓘(ℝ, ℝ) s).HomeomorphPreserves (ofModel 𝓘(ℝ, ℝ) s) cubeHomeomorph ∧
      ¬ (ofModel 𝓘(ℝ, ℝ) s).PreservesAt (ofModel 𝓘(ℝ, ℝ) s) cubeHomeomorph 0 := by
  refine ⟨(homeomorphPreserves_real_iff_strictMono s _).2
    (Odd.strictMono_pow (R := ℝ) (n := 3) ⟨1, rfl⟩), ?_⟩
  rintro ⟨A, hA, -⟩
  have hD : fderiv ℝ (cubeHomeomorph : ℝ → ℝ) 0 = 0 := by
    have h2 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * (0 : ℝ) ^ 2) 0 := by
      simpa using hasDerivAt_pow 3 (0 : ℝ)
    have h3 : HasFDerivAt (cubeHomeomorph : ℝ → ℝ)
        (ContinuousLinearMap.toSpanSingleton ℝ (3 * (0 : ℝ) ^ 2)) 0 := h2.hasFDerivAt
    rw [h3.fderiv]
    ext
    simp
  have h4 : (show ℝ ≃ₗ[ℝ] ℝ from A) 1 = 0 := by
    have h5 := hA (1 : ℝ)
    rw [mfderiv_eq_fderiv, hD] at h5
    exact h5
  have h6 : (1 : ℝ) = 0 :=
    (show ℝ ≃ₗ[ℝ] ℝ from A).injective (h4.trans (map_zero (show ℝ ≃ₗ[ℝ] ℝ from A)).symm)
  exact one_ne_zero h6

/-- The homeomorphism `x ↦ -x` of the real line does not preserve orientation. -/
theorem not_homeomorphPreserves_neg (s : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ¬ (ofModel 𝓘(ℝ, ℝ) s).HomeomorphPreserves (ofModel 𝓘(ℝ, ℝ) s) (Homeomorph.neg ℝ) := by
  rw [homeomorphPreserves_real_iff_strictMono]
  intro hm
  have := hm (zero_lt_one' ℝ)
  simp only [Homeomorph.coe_neg] at this
  linarith

end Line

section Link

open Metric Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional normed space with a constant orientation, a homeomorphism preserves
orientation exactly when it has local degree one at every point in the sense of
`IsOrientationPreservingAt`: the two notions of the library agree where both apply. -/
theorem homeomorphPreserves_ofModel_iff_isOrientationPreservingAt
    (s : _root_.Orientation ℝ E (Fin (finrank ℝ E))) (h : E ≃ₜ E) :
    (ofModel 𝓘(ℝ, E) s).HomeomorphPreserves (ofModel 𝓘(ℝ, E) s) h ↔
      ∀ x, IsOrientationPreservingAt h x := by
  constructor
  · exact fun hh x => hh.isOrientationPreservingAt x
  · refine fun hop => homeomorphPreserves_iff_forall_exists_chart.2 fun x _ => ?_
    obtain ⟨-, ε, hε, φ, ψ, hφ, hψ, hhom⟩ := hop x
    obtain ⟨H, hHc, hH0, hH1, hHne, hHz⟩ :=
      NonvanishingHomotopy.exists_continuousOn_of_homotopic hhom
    have hS : IsOpen (ball x ε \ {x}) := isOpen_ball.sdiff isClosed_singleton
    have hunit : ∀ w : E, ‖‖w‖⁻¹ • w‖ ≤ 1 := by
      intro w
      by_cases hw : w = 0
      · simp [hw]
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
    have hsmul : ∀ w : E, w ≠ 0 → ‖w‖ • (‖w‖⁻¹ • w) = w := by
      intro w hw
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]
    set G : E × ℝ → E := fun z => h x +
      ((1 - z.2) * ‖h z.1 - h x‖ + z.2 * ‖z.1 - x‖) • (‖H (z.2, z.1)‖⁻¹ • H (z.2, z.1))
      with hG_def
    have hGx : ∀ t : ℝ, G (x, t) = h x := by
      intro t
      have h0 : H (t, x) = 0 := hHz t x (fun hx => hx.2 rfl)
      simp [hG_def, h0]
    refine ⟨LinearEquiv.refl ℝ E, ball x ε, G, ?_, ?_, ?_, ?_⟩
    · refine (Orientation.reindex_finCongr_self _ _).trans ?_
      exact DFunLike.congr_fun
        (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E))) _
    · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      exact ball_mem_nhds x hε
    · rintro ⟨v, t⟩ ⟨hv, ht⟩
      by_cases hvx : v = x
      · subst hvx
        -- at the centre the deformation is squeezed to the image point
        have hbound : ∀ z ∈ ball v ε ×ˢ Icc (0 : ℝ) 1,
            ‖G z - h v‖ ≤ ‖h z.1 - h v‖ + ‖z.1 - v‖ := by
          rintro ⟨w, r⟩ ⟨-, hr⟩
          have hr0 : (0 : ℝ) ≤ r := hr.1
          have hr1 : r ≤ 1 := hr.2
          have hc0 : 0 ≤ (1 - r) * ‖h w - h v‖ + r * ‖w - v‖ :=
            add_nonneg (mul_nonneg (sub_nonneg.2 hr1) (norm_nonneg _))
              (mul_nonneg hr0 (norm_nonneg _))
          have hc1 : (1 - r) * ‖h w - h v‖ + r * ‖w - v‖ ≤ ‖h w - h v‖ + ‖w - v‖ := by
            have h1 : (1 - r) * ‖h w - h v‖ ≤ 1 * ‖h w - h v‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            have h2 : r * ‖w - v‖ ≤ 1 * ‖w - v‖ :=
              mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)
            linarith
          show ‖h v + ((1 - r) * ‖h w - h v‖ + r * ‖w - v‖) • (‖H (r, w)‖⁻¹ • H (r, w)) - h v‖
            ≤ ‖h w - h v‖ + ‖w - v‖
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
          calc ((1 - r) * ‖h w - h v‖ + r * ‖w - v‖) * ‖‖H (r, w)‖⁻¹ • H (r, w)‖
              ≤ ((1 - r) * ‖h w - h v‖ + r * ‖w - v‖) * 1 :=
                mul_le_mul_of_nonneg_left (hunit _) hc0
            _ ≤ ‖h w - h v‖ + ‖w - v‖ := by rw [mul_one]; exact hc1
        have hlim : Tendsto (fun z : E × ℝ => ‖h z.1 - h v‖ + ‖z.1 - v‖)
            (𝓝[ball v ε ×ˢ Icc (0 : ℝ) 1] (v, t)) (𝓝 0) := by
          have hc : Continuous fun z : E × ℝ => ‖h z.1 - h v‖ + ‖z.1 - v‖ := by
            have := h.continuous
            fun_prop
          have h1 := hc.tendsto (v, t)
          simp only [sub_self, norm_zero, add_zero] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        show Tendsto G (𝓝[ball v ε ×ˢ Icc (0 : ℝ) 1] (v, t)) (𝓝 (G (v, t)))
        rw [hGx t, tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero' (Filter.Eventually.of_forall fun z => norm_nonneg _)
          (eventually_nhdsWithin_of_forall hbound) hlim
      · have hmem : (univ : Set ℝ) ×ˢ (ball x ε \ {x}) ∈ 𝓝 (t, v) :=
          (isOpen_univ.prod hS).mem_nhds ⟨mem_univ _, hv, hvx⟩
        have hH : ContinuousAt (fun z : E × ℝ => H (z.2, z.1)) (v, t) :=
          ContinuousAt.comp (f := fun z : E × ℝ => (z.2, z.1)) (x := (v, t))
            (hHc.continuousAt hmem)
            (by fun_prop : Continuous fun z : E × ℝ => (z.2, z.1)).continuousAt
        have hne : H (t, v) ≠ 0 := hHne t v ⟨hv, hvx⟩
        have hinv : ContinuousAt (fun z : E × ℝ => ‖H (z.2, z.1)‖⁻¹) (v, t) :=
          hH.norm.inv₀ (norm_ne_zero_iff.2 hne)
        have hsc : Continuous fun z : E × ℝ => (1 - z.2) * ‖h z.1 - h x‖ + z.2 * ‖z.1 - x‖ := by
          have := h.continuous
          fun_prop
        exact (continuousAt_const.add (hsc.continuousAt.smul (hinv.smul hH))).continuousWithinAt
    · intro v hv
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
        PartialEquiv.refl_symm]
      by_cases hvx : v = x
      · subst hvx
        refine ⟨hGx 0, ?_, fun t _ => ⟨fun _ => rfl, fun _ => hGx t⟩⟩
        rw [hGx 1, sub_self, sub_self]
        rfl
      · have hvS : v ∈ ball x ε \ {x} := ⟨hv, hvx⟩
        have hhv : h v - h x ≠ 0 := sub_ne_zero.2 (h.injective.ne hvx)
        have hvx' : v - x ≠ 0 := sub_ne_zero.2 hvx
        refine ⟨?_, ?_, fun t ht => ⟨fun hG => ?_, fun hx => absurd hx hvx⟩⟩
        · have h0 : H (0, v) = h v - h x := (hH0 ⟨v, hvS⟩).trans (hφ ⟨v, hvS⟩)
          show h x + ((1 - 0) * ‖h v - h x‖ + 0 * ‖v - x‖) • (‖H (0, v)‖⁻¹ • H (0, v)) = h v
          rw [h0, sub_zero, one_mul, zero_mul, add_zero, hsmul _ hhv]
          abel
        · have h1 : H (1, v) = v - x := (hH1 ⟨v, hvS⟩).trans (hψ ⟨v, hvS⟩)
          show h x + ((1 - 1) * ‖h v - h x‖ + 1 * ‖v - x‖) • (‖H (1, v)‖⁻¹ • H (1, v)) - h x
            = (LinearEquiv.refl ℝ E) (v - x)
          rw [h1, sub_self, zero_mul, one_mul, zero_add, hsmul _ hvx', add_sub_cancel_left]
          rfl
        · exfalso
          have hne : H (t, v) ≠ 0 := hHne t v hvS
          have hc : 0 < (1 - t) * ‖h v - h x‖ + t * ‖v - x‖ := by
            have ha : 0 < ‖h v - h x‖ := norm_pos_iff.2 hhv
            have hb : 0 < ‖v - x‖ := norm_pos_iff.2 hvx'
            rcases eq_or_lt_of_le ht.1 with h0 | h0
            · rw [← h0]
              simpa using ha
            · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) ha.le)
                (mul_pos h0 hb)
          have h2 : ((1 - t) * ‖h v - h x‖ + t * ‖v - x‖) • (‖H (t, v)‖⁻¹ • H (t, v)) = 0 := by
            have h3 : G (v, t) - h x = 0 := sub_eq_zero.2 hG
            rwa [hG_def, add_sub_cancel_left] at h3
          rcases smul_eq_zero.1 h2 with h4 | h4
          · exact hc.ne' h4
          · rcases smul_eq_zero.1 h4 with h5 | h5
            · exact norm_ne_zero_iff.2 hne (inv_eq_zero.1 h5)
            · exact hne h5


/-- An invertible continuous linear map of a finite-dimensional normed space preserves a constant
orientation, as a homeomorphism, exactly when its determinant is positive. -/
theorem homeomorphPreserves_ofModel_continuousLinearEquiv_iff
    (s : _root_.Orientation ℝ E (Fin (finrank ℝ E))) (L : E ≃L[ℝ] E) :
    (ofModel 𝓘(ℝ, E) s).HomeomorphPreserves (ofModel 𝓘(ℝ, E) s) L.toHomeomorph ↔
      0 < LinearMap.det (L : E →ₗ[ℝ] E) := by
  rw [homeomorphPreserves_ofModel_iff_isOrientationPreservingAt]
  constructor
  · intro hop
    by_contra hneg
    have hne : LinearMap.det (L : E →ₗ[ℝ] E) ≠ 0 :=
      (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
    have hd : HasFDerivAt (L.toHomeomorph : E → E) (L : E →L[ℝ] E) 0 :=
      (L : E →L[ℝ] E).hasFDerivAt
    exact not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg hd
      (lt_of_le_of_ne (not_lt.1 hneg) hne) (hop 0)
  · intro hdet x
    exact (L : E →L[ℝ] E).isOrientationPreservingAt_of_det_pos hdet x

/-- An invertible linear map `L` that fixes the hyperplane `φ = 0` pointwise preserves
orientation exactly when it multiplies the transverse direction by a positive factor: if
`φ e = 1`, the matrix of `L` in a basis of the hyperplane followed by `e` has the blocks `1`, `V`
over `0`, `r` with `r = φ (L e)`, and `L` preserves orientation if and only if `r > 0`. -/
theorem homeomorphPreserves_fixing_hyperplane_iff
    (s : _root_.Orientation ℝ E (Fin (finrank ℝ E))) (L : E ≃L[ℝ] E) (φ : E →L[ℝ] ℝ) {e : E}
    (he : φ e = 1) (hfix : ∀ w, φ w = 0 → L w = w) :
    (ofModel 𝓘(ℝ, E) s).HomeomorphPreserves (ofModel 𝓘(ℝ, E) s) L.toHomeomorph ↔
      0 < φ (L e) := by
  have hL : ((L : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.transvection (φ : E →ₗ[ℝ] ℝ) (L e - e) := by
    ext w
    have h0 : φ (w - φ w • e) = 0 := by
      rw [map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self]
    have h1 := hfix _ h0
    rw [map_sub, map_smul] at h1
    rw [LinearMap.transvection.apply]
    show L w = w + φ w • (L e - e)
    rw [eq_add_of_sub_eq h1, smul_sub]
    abel
  have hdet : LinearMap.det ((L : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) = φ (L e) := by
    rw [hL, LinearMap.transvection.det]
    show 1 + φ (L e - e) = _
    rw [map_sub, he]
    ring
  rw [homeomorphPreserves_ofModel_continuousLinearEquiv_iff]
  show 0 < LinearMap.det ((L : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) ↔ _
  rw [hdet]

/-- The map `x ↦ -x` of a finite-dimensional normed space preserves a constant orientation
exactly when the dimension is even: it does on the plane and does not on the line or in `ℝ³`. -/
theorem homeomorphPreserves_neg_iff (s : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (ofModel 𝓘(ℝ, E) s).HomeomorphPreserves (ofModel 𝓘(ℝ, E) s) (Homeomorph.neg E) ↔
      Even (finrank ℝ E) := by
  have e : Homeomorph.neg E = (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E).toHomeomorph :=
    Homeomorph.ext fun x => rfl
  have hdet : LinearMap.det (((ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E) : E ≃ₗ[ℝ] E) :
      E →ₗ[ℝ] E) = (-1 : ℝ) ^ finrank ℝ E := by
    have h1 : (((ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E) : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) =
        (-1 : ℝ) • LinearMap.id := by
      ext x
      simp
    rw [h1, LinearMap.det_smul, LinearMap.det_id, mul_one]
  rw [e, homeomorphPreserves_ofModel_continuousLinearEquiv_iff]
  show 0 < LinearMap.det (((ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E) : E ≃ₗ[ℝ] E) :
      E →ₗ[ℝ] E) ↔ _
  rw [hdet]
  constructor
  · intro hpos
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at hpos
    norm_num at hpos
  · intro heven
    rw [heven.neg_one_pow]
    exact one_pos

end Link

section ModelZero

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On the zero vector space a homeomorphism carries a constant orientation to a constant
orientation exactly when the two signs are equal. -/
theorem homeomorphPreserves_ofModel_iff_of_finrank_eq_zero (h0 : finrank ℝ E = 0)
    (w w' : _root_.Orientation ℝ E (Fin (finrank ℝ E))) (h : E ≃ₜ E) :
    (ofModel 𝓘(ℝ, E) w).HomeomorphPreserves (ofModel 𝓘(ℝ, E) w') h ↔ w = w' := by
  have hE : IsEmpty (Fin (finrank ℝ E)) := by
    rw [h0]
    infer_instance
  have hsub : Subsingleton E := Module.finrank_zero_iff.1 h0
  constructor
  · intro hh
    obtain ⟨A, -, -, hA, -⟩ :=
      homeomorphPreserves_iff_forall_exists_chart.1 hh 0 BoundarylessManifold.isInteriorPoint
    have h1 : _root_.Orientation.map (Fin (finrank ℝ E)) (show E ≃ₗ[ℝ] E from A) w = w' :=
      (Orientation.reindex_finCongr_self _ _).symm.trans hA
    exact (_root_.Orientation.map_of_isEmpty _ _ (show E ≃ₗ[ℝ] E from A)).symm.trans h1
  · rintro rfl
    refine homeomorphPreserves_iff_forall_exists_chart.2 fun x _ => ?_
    refine ⟨LinearEquiv.refl ℝ E, univ, fun _ => extChartAt 𝓘(ℝ, E) (h x) (h x), ?_,
      Filter.univ_mem, continuousOn_const, fun v _ => ⟨?_, ?_, fun t _ => ?_⟩⟩
    · refine (Orientation.reindex_finCongr_self _ _).trans ?_
      exact DFunLike.congr_fun
        (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E))) _
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
    · exact ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩

end ModelZero

/-- No homeomorphism of the point carries a sign to the other sign. -/
theorem not_homeomorphPreserves_neg_point
    (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))))
    (h : EuclideanSpace ℝ (Fin 0) ≃ₜ EuclideanSpace ℝ (Fin 0)) :
    ¬ (ofModel (𝓡 0) w).HomeomorphPreserves (ofModel (𝓡 0) (-w)) h := fun hh =>
  Module.Ray.ne_neg_self w
    ((homeomorphPreserves_ofModel_iff_of_finrank_eq_zero (by simp) w (-w) h).1 hh)

end Orientation

end Manifold
