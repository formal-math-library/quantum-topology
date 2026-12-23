/-
The connection of a frame under a local isometry.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.ChernSimons.Variation
import Canon.Lemmas.LinearAlgebra.Orientation.Congr
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.Manifold.FrameMetric
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Related frames

A local diffeomorphism that carries one frame to another pulls back the connection vector of the
second frame to that of the first.  An orthonormal framing of the target pulls back to one of the
source, and so do the framings that differ from it by rotations.

## Main results

* `StatementNotions.AxelrodSinger.frameConnectionVector_related`.
* `StatementNotions.AxelrodSinger.exists_metric_isOrthonormalFraming`.
* `StatementNotions.AxelrodSinger.exists_isOrthonormalFraming_related`.
-/

open Set Module Filter Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {e' : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {φ : N → M} (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
  (hinv : ∀ y, (mfderiv (𝓡 3) (𝓡 3) φ y).IsInvertible)
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
  (h : ∀ i y, mfderiv (𝓡 3) (𝓡 3) φ y (e' i y) = e i (φ y))

include h in
/-- The coframes of related frames correspond. -/
theorem coeff_related (k : Fin 3) (y : N) (v : TangentSpace (𝓡 3) y) :
    he'.coeff k y v = he.coeff k (φ y) (mfderiv (𝓡 3) (𝓡 3) φ y v) := by
  have h1 : v = ∑ i, he'.coeff i y v • e' i y :=
    he'.coeff_sum_eq (fun z => (show TangentSpace (𝓡 3) z from v)) (mem_univ y)
  have h2 : mfderiv (𝓡 3) (𝓡 3) φ y v = ∑ i, he'.coeff i y v • e i (φ y) := by
    conv_lhs => rw [h1]
    rw [map_sum]
    simp only [map_smul, h]
  rw [h2]
  exact (he.coeff_sum_smul (mem_univ (φ y)) (fun i => he'.coeff i y v) k).symm

include hφ hinv h in
/-- The structure functions of related frames correspond. -/
theorem structureFunction_related (i j k : Fin 3) (y : N) :
    Manifold.structureFunction he' i j k y = Manifold.structureFunction he i j k (φ y) := by
  have hd : ∀ l, MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun y => (⟨y, e l y⟩ : TangentBundle (𝓡 3) M)) (φ y) := fun l =>
    ((contMDiffOn_univ.1 (he.contMDiffOn l)) (φ y)).mdifferentiableAt (by simp)
  have : IsManifold (𝓡 3) (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) ENat.LEInfty.out
  have : IsManifold (𝓡 3) (minSmoothness ℝ 2) N := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) ENat.LEInfty.out
  have hp : ∀ l, e' l = VectorField.mpullback (𝓡 3) (𝓡 3) φ (e l) := fun l => funext fun z => by
    rw [VectorField.mpullback_apply, ← h]
    exact ((hinv z).inverse_apply_self _).symm
  unfold Manifold.structureFunction
  rw [coeff_related he he' h, hp i, hp j, ← VectorField.mpullback_mlieBracket (n := ∞) (hd i) (hd j)
    (hφ y) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out),
    VectorField.mpullback_apply]
  exact congrArg (he.coeff k (φ y)) ((hinv y).self_apply_inverse _)

include hφ hinv h in
/-- **The connection vectors of related frames correspond.** -/
theorem frameConnectionVector_related (y : N) (v : TangentSpace (𝓡 3) y) :
    frameConnectionVector he' y v =
      frameConnectionVector he (φ y) (mfderiv (𝓡 3) (𝓡 3) φ y v) := by
  have hent : ∀ k j : Fin 3, Manifold.frameConnectionEntry he' k j y ![v] =
      Manifold.frameConnectionEntry he k j (φ y) ![mfderiv (𝓡 3) (𝓡 3) φ y v] := by
    intro k j
    show (∑ i, Manifold.frameLeviCivitaCoeff he' i j k y • he'.coeff i y) v =
      (∑ i, Manifold.frameLeviCivitaCoeff he i j k (φ y) • he.coeff i (φ y))
        (mfderiv (𝓡 3) (𝓡 3) φ y v)
    refine (LinearMap.sum_apply _ _ _).trans
      ((Finset.sum_congr rfl fun i _ => ?_).trans (LinearMap.sum_apply _ _ _).symm)
    show Manifold.frameLeviCivitaCoeff he' i j k y * he'.coeff i y v =
      Manifold.frameLeviCivitaCoeff he i j k (φ y) *
        he.coeff i (φ y) (mfderiv (𝓡 3) (𝓡 3) φ y v)
    rw [coeff_related he he' h]
    simp only [Manifold.frameLeviCivitaCoeff, structureFunction_related hφ hinv he he' h]
  refine PiLp.ext fun i => ?_
  rw [frameConnectionVector_apply, frameConnectionVector_apply, hent]

/-- Transport of an orientation of three-space to a tangent space. -/
theorem congr_eq_map {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {q : X}
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) q)
    (x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
    _root_.Orientation.congr T x =
      _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) T x :=
  _root_.Orientation.reindex_finCongr_rfl (R := ℝ) (V := EuclideanSpace ℝ (Fin 3)) rfl _

/-- **A smooth positive framing is orthonormal for a metric.** -/
theorem exists_metric_isOrthonormalFraming {o : Manifold.Orientation (𝓡 3) M}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ p (EuclideanSpace.single i 1)) univ)
    (hpos : ∀ p, _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (τ p)
      ((Manifold.Orientation.euclidean 3).toFun 0) = o.toFun p) :
    ∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x), IsOrthonormalFraming g o τ := by
  obtain ⟨g, hg⟩ := Manifold.exists_metric_orthonormal hsmooth
  refine ⟨g, hsmooth, fun p v w => ?_, hpos⟩
  have hsum : ∀ v : EuclideanSpace ℝ (Fin 3),
      τ p v = ∑ i, v i • τ p (EuclideanSpace.single i 1) := fun v => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr v, map_sum]
    simp
  rw [hsum v, hsum w]
  simp only [map_sum, map_smul, sum_apply, smul_apply, hg, smul_eq_mul]
  simp [PiLp.inner_apply, Fin.sum_univ_three]

include hφ hinv in
/-- **Orthonormal framings pull back.**  If a framing of the source is carried to an orthonormal
framing of the target up to rotations, then it is orthonormal together with the pulled back one. -/
theorem exists_isOrthonormalFraming_related
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    {o : Manifold.Orientation (𝓡 3) M}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hτ : IsOrthonormalFraming g o τ)
    {ε : (p : N) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hε : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => ε p (EuclideanSpace.single i 1)) univ)
    {R : N → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : ∀ y, 0 < LinearMap.det ((R y).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _))
    (hrel : ∀ y a, mfderiv (𝓡 3) (𝓡 3) φ y (ε y a) = τ (φ y) (R y a)) :
    ∃ (g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : N => TangentSpace (𝓡 3) x))
      (o' : Manifold.Orientation (𝓡 3) N)
      (τ' : (p : N) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p),
      IsOrthonormalFraming g' o' τ' ∧ IsOrthonormalFraming g' o' ε ∧
        ∀ y a, mfderiv (𝓡 3) (𝓡 3) φ y (τ' y a) = τ (φ y) a := by
  have hb : ∀ y, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) φ y) := fun y => by
    obtain ⟨A, hA⟩ := hinv y
    rw [← hA]
    exact A.bijective
  let A : (y : N) → TangentSpace (𝓡 3) y ≃ₗ[ℝ] TangentSpace (𝓡 3) (φ y) := fun y =>
    LinearEquiv.ofBijective (mfderiv (𝓡 3) (𝓡 3) φ y).toLinearMap (hb y)
  let τ' : (p : N) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun y =>
    (τ (φ y)).trans (A y).symm
  have hτ' : ∀ y a, mfderiv (𝓡 3) (𝓡 3) φ y (τ' y a) = τ (φ y) a := fun y a =>
    (A y).apply_symm_apply _
  have hετ : ∀ y a, ε y a = τ' y (R y a) := fun y a =>
    (hb y).1 ((hrel y a).trans (hτ' y _).symm)
  -- the pulled back framing is smooth
  have hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ' p (EuclideanSpace.single i 1)) univ := by
    refine ⟨fun {x} _ => ?_, fun {x} _ => ?_, fun i => ?_⟩
    · simpa [Function.comp_def] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent.map' (τ' x).toLinearMap
          (τ' x).ker
    · have h := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (τ' x)).span_eq
      refine (h.ge).trans_eq (congrArg (fun f => Submodule.span ℝ (range f)) (funext fun i => ?_))
      simp
    · rw [contMDiffOn_univ]
      have h := ContMDiff.mpullback_vectorField (contMDiffOn_univ.1 (hτ.smooth.contMDiffOn i)) hφ
        hinv le_rfl
      refine h.congr fun y => ?_
      refine congrArg (Bundle.TotalSpace.mk y) ((hb y).1 ?_)
      rw [hτ', VectorField.mpullback_apply]
      exact ((hinv y).self_apply_inverse _).symm
  let o' := o.comap φ (hφ.of_le (by simp)) hb
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      x₀ = (Manifold.Orientation.euclidean 3).toFun 0 := ⟨_, rfl⟩
  have hpos : ∀ p, _root_.Orientation.congr (τ' p) x₀ = o'.toFun p := by
    intro p
    have h1 : _root_.Orientation.congr (τ (φ p)) x₀ = o.toFun (φ p) :=
      (congr_eq_map _ _).trans (by rw [hx₀]; exact hτ.positive (φ p))
    refine (_root_.Orientation.congr_trans_apply (τ (φ p)) (A p).symm x₀).trans ?_
    rw [h1, ← _root_.Orientation.congr_symm]
    rfl
  obtain ⟨g', hg'⟩ := exists_metric_isOrthonormalFraming hsmooth fun p => by
    rw [← hpos, congr_eq_map, hx₀]
  refine ⟨g', o', τ', hg', ⟨hε, fun p v w => ?_, fun p => ?_⟩, hτ'⟩
  · rw [hετ, hετ, hg'.inner]
    exact (R p).inner_map_map v w
  · have h3 : _root_.Orientation.congr (R p).toLinearEquiv x₀ = x₀ := by
      rw [_root_.Orientation.congr_self]
      exact (_root_.Orientation.map_eq_iff_det_pos _ _ (by simp)).2 (hR p)
    have h2 : ε p = (R p).toLinearEquiv.trans (τ' p) := LinearEquiv.ext fun a => hετ p a
    rw [← hx₀, ← congr_eq_map, h2, _root_.Orientation.congr_trans_apply, h3, hpos]

end StatementNotions.AxelrodSinger

end
