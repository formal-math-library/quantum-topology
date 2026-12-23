/-
The tangent bundle and the oriented frame bundle of the closed unit ball are trivial.
-/
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Manifold.FrameBundle
import Canon.Lemmas.Manifold.Orientation.OfForm
import Canon.Lemmas.Manifold.PositiveFrames
import Canon.Lemmas.Manifold.SpinHalfPlane
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Frames of the closed ball

The differential of the inclusion of the closed unit ball `Manifold.ClosedBall n` into `ℝⁿ` is
bijective at every point, so a tangent vector of the ball is the same as a point of the ball
and a vector of `ℝⁿ`, and a positively oriented frame of the ball is the same as a point of
the ball and `n` vectors of `ℝⁿ` with positive determinant.  Both identifications are
homeomorphisms.

## Main definitions

* `Manifold.ClosedBall.tangentHomeomorph n`: the tangent bundle of the ball is the product of
  the ball and `ℝⁿ`.
* `Manifold.ClosedBall.frameHomeomorph n`: the oriented frame bundle of the ball, for its
  standard orientation, is the product of the ball and `Manifold.ClosedBall.PositiveFrames n`,
  the tuples of `n` vectors of `ℝⁿ` with positive determinant.

## Main results

* `Manifold.continuous_mvfderiv_apply`: the differential of a continuously differentiable map
  from a manifold into a normed space is continuous on the tangent bundle.
* `Manifold.continuous_totalSpaceMk_symm_mvfderiv`: if the differential is invertible at every
  point, the tangent vector with a given image depends continuously on the point and the image.
* `Manifold.ClosedBall.orientation_eq_iff_det_pos`: a basis of a tangent space of the ball has
  the standard orientation exactly when its image in `ℝⁿ` has positive determinant.
-/

open scoped Manifold ContDiff Topology
open Module

noncomputable section

namespace Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The differential of a continuously differentiable map into a normed space, as a function of
the tangent vector with values in the normed space, is continuous on the tangent bundle. -/
theorem continuous_mvfderiv_apply {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f) :
    Continuous fun v : TangentBundle I M => mvfderiv I f v.proj v.2 := by
  have h1 : Continuous (tangentMap I 𝓘(ℝ, F) f) := hf.continuous_tangentMap le_rfl
  have h2 : Continuous fun q : TangentBundle 𝓘(ℝ, F) F => (q.2 : F) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous
  exact h2.comp h1

/-- Let `f` be a continuously differentiable map from a manifold into a normed space whose
differential at every point `x` is the linear isomorphism `e x`.  The tangent vector at `x`
with image `u` under the differential depends continuously on `x` and `u`. -/
theorem continuous_totalSpaceMk_symm_mvfderiv [CompleteSpace E] {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) 1 f) (e : M → E ≃L[ℝ] F)
    (he : ∀ (x : M) (v : E), e x v = mvfderiv I f x v) :
    Continuous fun p : M × F => (⟨p.1, (e p.1).symm p.2⟩ : TangentBundle I M) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_fst, ?_⟩
  -- the differential read in the chart at the base point
  obtain ⟨A, hAdef, hA⟩ : ∃ A : M → E →L[ℝ] F,
      (∀ x v, A x v = mvfderiv I f x (tangentCoordChange I p₀.1 x x v)) ∧
        ContinuousAt A p₀.1 :=
    ⟨_, fun x v => rfl, continuousAt_mvfderiv_comp_tangentCoordChange (hf p₀.1)⟩
  -- it is invertible near the base point, the inverse being the coordinate change back
  -- followed by the inverse of the differential
  have hB : ∀ x ∈ (chartAt H p₀.1).source, ∃ B : E ≃L[ℝ] E,
      A x = ((B.trans (e x) : E ≃L[ℝ] F) : E →L[ℝ] F) ∧
        ∀ v, B.symm v = tangentCoordChange I x p₀.1 x v := by
    intro x hx
    have hx0 : x ∈ (extChartAt I p₀.1).source := by rwa [extChartAt_source]
    have hxx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
    refine ⟨ContinuousLinearEquiv.equivOfInverse (tangentCoordChange I p₀.1 x x)
      (tangentCoordChange I x p₀.1 x)
      (fun v => (tangentCoordChange_comp ⟨⟨hx0, hxx⟩, hx0⟩).trans (tangentCoordChange_self hx0))
      (fun v => (tangentCoordChange_comp ⟨⟨hxx, hx0⟩, hxx⟩).trans (tangentCoordChange_self hxx)),
      ?_, fun v => rfl⟩
    ext v
    rw [hAdef]
    exact (he x _).symm
  have hev : ∀ᶠ p : M × F in 𝓝 p₀,
      ((trivializationAt E (TangentSpace I) p₀.1)
        (⟨p.1, (e p.1).symm p.2⟩ : TangentBundle I M)).2 =
      ContinuousLinearMap.inverse (A p.1) p.2 := by
    have hopen : (Prod.fst ⁻¹' (chartAt H p₀.1).source : Set (M × F)) ∈ 𝓝 p₀ :=
      continuousAt_fst.preimage_mem_nhds (chart_source_mem_nhds H p₀.1)
    filter_upwards [hopen] with p hp
    obtain ⟨B, hB1, hB2⟩ := hB p.1 hp
    rw [hB1, ContinuousLinearMap.inverse_equiv]
    change tangentCoordChange I p.1 p₀.1 p.1 ((e p.1).symm p.2) = _
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_trans_apply]
    rw [hB2]
  refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hev)
  obtain ⟨B, hB1, -⟩ := hB p₀.1 (mem_chart_source H p₀.1)
  have hinv : ContinuousAt (ContinuousLinearMap.inverse : (E →L[ℝ] F) → F →L[ℝ] E)
      (A p₀.1) := by
    rw [hB1]
    exact (contDiffAt_map_inverse (n := 0) (B.trans (e p₀.1))).continuousAt
  have h1 : ContinuousAt (fun p : M × F => A p.1) p₀ :=
    ContinuousAt.comp (g := A) (f := Prod.fst) hA continuousAt_fst
  have h2 : ContinuousAt (fun p : M × F => ContinuousLinearMap.inverse (A p.1)) p₀ :=
    ContinuousAt.comp (g := ContinuousLinearMap.inverse) (f := fun p : M × F => A p.1) hinv h1
  exact h2.clm_apply continuousAt_snd

end General

namespace ClosedBall

variable {n : ℕ} [NeZero n]

/-- The differential of the inclusion of the closed ball, with values in `ℝⁿ`, is bijective. -/
theorem bijective_mvfderiv_val (p : ClosedBall n) :
    Function.Bijective (mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) p) :=
  bijective_mfderiv_val p

/-- The differential of the inclusion of the closed ball at a point, as a continuous linear
equivalence of `ℝⁿ`, the tangent space of the ball being `ℝⁿ` read in the chart at the point. -/
def derivEquiv (p : ClosedBall n) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective
      (show EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) from
        (mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) p).toLinearMap)
      (bijective_mvfderiv_val p))

/-- The equivalence `derivEquiv p` is the differential of the inclusion at `p`. -/
theorem derivEquiv_apply (p : ClosedBall n) (v : EuclideanSpace ℝ (Fin n)) :
    derivEquiv p v = mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) p v :=
  rfl

variable (n) in
/-- The tangent bundle of the closed ball is the product of the ball and `ℝⁿ`: a tangent vector
`v` at `p` goes to `p` and the image of `v` under the differential of the inclusion. -/
def tangentHomeomorph :
    TangentBundle (𝓡∂ n) (ClosedBall n) ≃ₜ ClosedBall n × EuclideanSpace ℝ (Fin n) where
  toFun v := (v.proj, mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) v.proj v.2)
  invFun p := ⟨p.1, (derivEquiv p.1).symm p.2⟩
  left_inv v := by
    obtain ⟨x, w⟩ := v
    exact congrArg (Bundle.TotalSpace.mk x) ((derivEquiv x).symm_apply_apply w)
  right_inv p := by
    obtain ⟨x, u⟩ := p
    change (x, derivEquiv x ((derivEquiv x).symm u)) = _
    rw [(derivEquiv x).apply_symm_apply]
  continuous_toFun :=
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡∂ n))).prodMk
      (continuous_mvfderiv_apply (contMDiff_val.of_le (by simp)))
  continuous_invFun :=
    continuous_totalSpaceMk_symm_mvfderiv (contMDiff_val.of_le (by simp)) derivEquiv
      fun _ _ => rfl

/-- The trivialisation of the tangent bundle of the ball sends a tangent vector to its base
point and its image under the differential of the inclusion. -/
theorem tangentHomeomorph_apply (v : TangentBundle (𝓡∂ n) (ClosedBall n)) :
    tangentHomeomorph n v =
      (v.proj, mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) v.proj v.2) :=
  rfl

/-- The inverse of the trivialisation of the tangent bundle of the ball sends a point `p` and a
vector `u` of `ℝⁿ` to the tangent vector at `p` with image `u`. -/
theorem tangentHomeomorph_symm_apply (p : ClosedBall n) (u : EuclideanSpace ℝ (Fin n)) :
    (tangentHomeomorph n).symm (p, u) = ⟨p, (derivEquiv p).symm u⟩ :=
  rfl

/-- A basis of the tangent space of the closed ball at a point has the standard orientation
exactly when the images of its vectors under the differential of the inclusion have positive
determinant in the standard basis of `ℝⁿ`. -/
theorem orientation_eq_iff_det_pos (x : ClosedBall n)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡∂ n) x)) :
    b.orientation = (orientation n).toFun x ↔
      0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det fun i =>
        mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) x
          (b (finCongr finrank_euclideanSpace_fin.symm i)) := by
  obtain ⟨A, hA, hAo'⟩ := preserves_val (n := n) x
  have hAo : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
      ((orientation n).toFun x) = (Orientation.euclidean n).toFun x.val :=
    (Orientation.reindex_finCongr_self _ _).symm.trans hAo'
  obtain ⟨bE, hbE1, hbE2⟩ : ∃ bE : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
      (EuclideanSpace ℝ (Fin n)), (∀ k, bE k = A (b k)) ∧
        bE.orientation =
          _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A b.orientation :=
    ⟨b.map A, fun k => Basis.map_apply _ _ _, Basis.orientation_map _ _⟩
  have hdet : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det (fun i =>
      mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) x
        (b (finCongr finrank_euclideanSpace_fin.symm i))) =
      (Matrix.of fun a c : Fin n =>
        bE (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm c) a).det := by
    rw [Basis.det_apply]
    congr 1
    ext a c
    rw [Basis.toMatrix_apply, Matrix.of_apply, hbE1, hA]
    rfl
  rw [hdet, ← orientation_eq_euclidean_iff bE x.val]
  constructor
  · intro hb
    exact hbE2.trans ((congrArg _ hb).trans hAo)
  · intro h
    exact (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A).injective
      ((hbE2.symm.trans h).trans hAo.symm)

/-- The `k`-th element of a frame of the ball, as a point of the tangent bundle, is its `k`-th
vector at its base point. -/
theorem frame_apply_eq (p : OrientedFrameBundle (orientation n))
    (k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    p.1.2 k = (⟨p.1.1, OrientedFrameBundle.vec p k⟩ : TangentBundle (𝓡∂ n) (ClosedBall n)) := by
  obtain ⟨b, -, hv⟩ := p.2
  change p.1.2 k = ⟨p.1.1, (p.1.2 k).2⟩
  rw [hv k]

/-- The images of the vectors of a positively oriented frame of the ball under the differential
of the inclusion have positive determinant. -/
theorem mvfderiv_val_vec_mem_positiveFrames (p : OrientedFrameBundle (orientation n)) :
    (fun i : Fin n => mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) p.1.1
      (OrientedFrameBundle.vec p (finCongr finrank_euclideanSpace_fin.symm i))) ∈
      PositiveFrames n := by
  obtain ⟨b, hb, hv⟩ := p.2
  have h := (orientation_eq_iff_det_pos p.1.1 b).1 hb
  have hvec : ∀ k, OrientedFrameBundle.vec p k = b k := by
    intro k
    change (p.1.2 k).2 = b k
    rw [hv k]
  rw [PositiveFrames, Set.mem_ofPred_eq]
  simp only [hvec]
  exact h

/-- The tangent vectors at a point of the ball whose images under the differential of the
inclusion are `n` given vectors with positive determinant form a positively oriented frame. -/
theorem isOrientedFrame_tangentHomeomorph_symm (x : ClosedBall n)
    {w : Fin n → EuclideanSpace ℝ (Fin n)} (hw : w ∈ PositiveFrames n) :
    IsOrientedFrame (orientation n) (x, fun k => (tangentHomeomorph n).symm
      (x, w ((finCongr finrank_euclideanSpace_fin.symm).symm k))) := by
  -- the given vectors form a basis of `ℝⁿ`
  have hunit : IsUnit ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det w) :=
    isUnit_iff_ne_zero.2 (ne_of_gt hw)
  obtain ⟨hli, hsp⟩ := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.is_basis_iff_det).2 hunit
  obtain ⟨bE, hbE⟩ : ∃ bE : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
      (EuclideanSpace ℝ (Fin n)),
      ∀ k, bE k = w ((finCongr finrank_euclideanSpace_fin.symm).symm k) :=
    ⟨(Basis.mk hli hsp.ge).reindex (finCongr finrank_euclideanSpace_fin.symm), fun k => by
      rw [Basis.reindex_apply, Basis.mk_apply]⟩
  -- its preimage under the differential of the inclusion
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
      (TangentSpace (𝓡∂ n) x), ∀ k, b k = (derivEquiv x).symm (bE k) :=
    ⟨bE.map (derivEquiv x).symm.toLinearEquiv, fun k => Basis.map_apply _ _ _⟩
  refine ⟨b, (orientation_eq_iff_det_pos x b).2 ?_, fun k => ?_⟩
  · have h : (fun i : Fin n => mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) x
        (b (finCongr finrank_euclideanSpace_fin.symm i))) = w := by
      funext i
      rw [hb, hbE, Equiv.symm_apply_apply]
      exact (derivEquiv x).apply_symm_apply (w i)
    rw [h]
    exact hw
  · change (tangentHomeomorph n).symm
      (x, w ((finCongr finrank_euclideanSpace_fin.symm).symm k)) = ⟨x, b k⟩
    rw [tangentHomeomorph_symm_apply, hb, hbE]

variable (n) in
/-- The oriented frame bundle of the closed ball, for its standard orientation, is the product
of the ball and the tuples of `n` vectors of `ℝⁿ` with positive determinant: a frame at `p`
goes to `p` and the images of its vectors under the differential of the inclusion. -/
def frameHomeomorph :
    OrientedFrameBundle (orientation n) ≃ₜ ClosedBall n × PositiveFrames n where
  toFun p := (p.1.1, ⟨fun i => mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n))
    p.1.1 (OrientedFrameBundle.vec p (finCongr finrank_euclideanSpace_fin.symm i)),
    mvfderiv_val_vec_mem_positiveFrames p⟩)
  invFun q := ⟨(q.1, fun k => (tangentHomeomorph n).symm
    (q.1, q.2.1 ((finCongr finrank_euclideanSpace_fin.symm).symm k))),
    isOrientedFrame_tangentHomeomorph_symm q.1 q.2.2⟩
  left_inv p := by
    refine Subtype.ext (Prod.ext rfl (funext fun k => ?_))
    change (tangentHomeomorph n).symm (p.1.1,
      mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) p.1.1
        (OrientedFrameBundle.vec p (finCongr finrank_euclideanSpace_fin.symm
          ((finCongr finrank_euclideanSpace_fin.symm).symm k)))) = p.1.2 k
    rw [Equiv.apply_symm_apply, frame_apply_eq p k]
    exact (tangentHomeomorph n).symm_apply_apply ⟨p.1.1, OrientedFrameBundle.vec p k⟩
  right_inv q := by
    refine Prod.ext rfl (Subtype.ext (funext fun i => ?_))
    change mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) q.1
      ((derivEquiv q.1).symm (q.2.1 ((finCongr finrank_euclideanSpace_fin.symm).symm
        (finCongr finrank_euclideanSpace_fin.symm i)))) = q.2.1 i
    rw [Equiv.symm_apply_apply]
    exact (derivEquiv q.1).apply_symm_apply (q.2.1 i)
  continuous_toFun := by
    refine (continuous_fst.comp continuous_subtype_val).prodMk
      (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
    have h1 : Continuous fun p : OrientedFrameBundle (orientation n) =>
        p.1.2 (finCongr finrank_euclideanSpace_fin.symm i) :=
      (continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)
    have h2 := (continuous_mvfderiv_apply (I := 𝓡∂ n)
      (f := (val : ClosedBall n → EuclideanSpace ℝ (Fin n)))
      (contMDiff_val.of_le (by simp))).comp h1
    refine h2.congr fun p => ?_
    change mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n))
      (p.1.2 (finCongr finrank_euclideanSpace_fin.symm i)).proj
      (p.1.2 (finCongr finrank_euclideanSpace_fin.symm i)).2 = _
    rw [frame_apply_eq p]
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_fst.prodMk (continuous_pi fun k => ?_)) _
    exact (tangentHomeomorph n).symm.continuous.comp
      (continuous_fst.prodMk ((continuous_apply _).comp
        (continuous_subtype_val.comp continuous_snd)))

/-- The trivialisation of the frame bundle of the ball keeps the base point of a frame. -/
theorem frameHomeomorph_apply_fst (p : OrientedFrameBundle (orientation n)) :
    (frameHomeomorph n p).1 = p.1.1 :=
  rfl

/-- The trivialisation of the frame bundle of the ball sends the vectors of a frame to their
images under the differential of the inclusion. -/
theorem frameHomeomorph_apply_snd (p : OrientedFrameBundle (orientation n)) (i : Fin n) :
    (frameHomeomorph n p).2.1 i =
      mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) p.1.1
        (OrientedFrameBundle.vec p (finCongr finrank_euclideanSpace_fin.symm i)) :=
  rfl

end ClosedBall

end Manifold
