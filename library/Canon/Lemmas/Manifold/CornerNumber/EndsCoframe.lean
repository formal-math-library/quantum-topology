/-
The coframe of a cobordism near its boundary.
-/
import Canon.Lemmas.Manifold.CornerNumber.SumFraming
import Canon.Lemmas.Manifold.Pontryagin.CollarCoframe

/-!
# The coframe of a cobordism near its boundary

In the collar of a cobordism from `S` to `M`, framings of `S` and of `M` and the direction from `S`
to `M` form a coframe: at `S` this direction points into the cobordism, at `M` out of it.

## Main definitions

* `Manifold.endsCoframe`.

## Main results

* `Manifold.isParallelNearBoundary_of_endsCoframe`.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  (σ : (p : S) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
  (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)

/-- The coframe of the half line times `S ⊕ M` given by the direction from `S` to `M` and the
framings. -/
def endsCoframe (p : EuclideanHalfSpace 1 × (S ⊕ M)) :
    BoundingModel →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  (Sum.elim (fun _ => -1) (fun _ => 1) p.2 : ℝ) •
    collarCoframe (sumFraming (fun q => (LinearEquiv.neg ℝ).trans (σ q)) τ) (fun _ => 1) p

/-- The coframe at a point over `S`. -/
theorem endsCoframe_inl (t : EuclideanHalfSpace 1) (q : S) (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    endsCoframe σ τ (t, Sum.inl q)
      (EuclideanSpace.single 0 a, show EuclideanSpace ℝ (Fin 3) from σ q v) = (a, v) := by
  refine Prod.ext ?_ ?_
  · simp [endsCoframe, collarCoframe, prodCoframe]
  · show (-1 : ℝ) • framingCoframe _ (Sum.inl q : S ⊕ M)
      (show EuclideanSpace ℝ (Fin 3) from σ q v) = v
    rw [show (show EuclideanSpace ℝ (Fin 3) from σ q v) =
        sumFraming (fun q => (LinearEquiv.neg ℝ).trans (σ q)) τ (Sum.inl q) (-v) from
      congrArg (σ q) (neg_neg v).symm, framingCoframe_apply, neg_smul, one_smul, neg_neg]

/-- The coframe at a point over `M`. -/
theorem endsCoframe_inr (t : EuclideanHalfSpace 1) (q : M) (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    endsCoframe σ τ (t, Sum.inr q)
      (EuclideanSpace.single 0 (-a), show EuclideanSpace ℝ (Fin 3) from τ q v) = (a, v) := by
  refine Prod.ext ?_ ?_
  · simp [endsCoframe, collarCoframe, prodCoframe]
  · show (1 : ℝ) • framingCoframe _ (Sum.inr q : S ⊕ M)
      (show EuclideanSpace ℝ (Fin 3) from τ q v) = v
    rw [one_smul]
    exact framingCoframe_apply (sumFraming (fun q => (LinearEquiv.neg ℝ).trans (σ q)) τ)
      (Sum.inr q) v

/-- The coframe is invertible. -/
theorem isInvertible_endsCoframe (p : EuclideanHalfSpace 1 × (S ⊕ M)) :
    (endsCoframe σ τ p).IsInvertible := by
  obtain ⟨A, hA⟩ := isInvertible_collarCoframe
    (sumFraming (fun q => (LinearEquiv.neg ℝ).trans (σ q)) τ) (w := fun _ => 1) (p := p) one_ne_zero
  obtain ⟨t, q | q⟩ := p
  · refine ⟨A.trans (ContinuousLinearEquiv.neg ℝ), ?_⟩
    rw [endsCoframe, ← hA]
    exact ContinuousLinearMap.ext fun v => (neg_one_smul ℝ (A v)).symm
  · refine ⟨A, ?_⟩
    rw [endsCoframe, ← hA]
    exact (one_smul ℝ _).symm

variable [IsManifold (𝓡 3) ∞ S] [IsManifold (𝓡 3) ∞ M] {σ τ}

/-- The coframe of smooth framings is smooth. -/
theorem isSmoothCoframeAt_endsCoframe
    (hσ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => σ q (EuclideanSpace.single i 1)) univ)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) (p : EuclideanHalfSpace 1 × (S ⊕ M)) :
    IsSmoothCoframeAt boundingCorners (endsCoframe σ τ) p := by
  have h := isSmoothCoframeAt_collarCoframe (isLocalFrameOn_neg_sum hσ hτ) (w := fun _ => 1)
    contDiff_const p
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (Sum.elim (fun _ => -1) (fun _ => 1) : S ⊕ M → ℝ) :=
    ContMDiff.sumElim contMDiff_const contMDiff_const
  exact (hs.comp contMDiff_snd).contMDiffAt.smul h

/-- A connection that makes the fields with constant components in the coframe of the collar
parallel makes the framings of the ends parallel near the boundary. -/
theorem isParallelNearBoundary_of_endsCoframe
    {o : Orientation (𝓡 3) (S ⊕ M)} (V : BordismB.Bounding (𝓡 3) (S ⊕ M) o)
    {Φ : V.carrier → BoundingModel →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}
    (hΦ : ∀ p, (Φ (V.collar p)).comp (show BoundingModel →L[ℝ] BoundingModel from
      mfderiv boundingCorners boundingCorners V.collar p) = endsCoframe σ τ p)
    {cov : CovariantDerivative boundingCorners BoundingModel
      (fun x : V.carrier => TangentSpace boundingCorners x)} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ p, p.1.1 0 < ε → ∀ (c : ℝ × EuclideanSpace ℝ (Fin 3))
      (s : (x : V.carrier) → TangentSpace boundingCorners x),
      (∀ᶠ y in 𝓝 (V.collar p), Φ y (s y) = c) → cov s (V.collar p) = 0) :
    IsParallelNearBoundary V (sumFraming (fun p => (LinearEquiv.neg ℝ).trans (σ p)) τ) cov := by
  refine ⟨ε, hε, fun i s hs p hp => h p hp
    ((Sum.elim (fun _ => -1) (fun _ => 1) p.2 : ℝ) • collarFrameCoordinates i) s ?_⟩
  have hc (c : ℝ) : IsOpen {z : S ⊕ M | (Sum.elim (fun _ => -1) (fun _ => 1) z : ℝ) = c} :=
    isOpen_sum_iff.2 ⟨(isOpen_const : IsOpen {_x : S | (-1 : ℝ) = c}),
      (isOpen_const : IsOpen {_x : M | (1 : ℝ) = c})⟩
  have hside : IsOpen {q : EuclideanHalfSpace 1 × (S ⊕ M) | q.1.1 0 < ε ∧
      (Sum.elim (fun _ => -1) (fun _ => 1) q.2 : ℝ) = Sum.elim (fun _ => -1) (fun _ => 1) p.2} :=
    (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).inter
      ((hc _).preimage continuous_snd)
  filter_upwards [(V.isLocalDiffeomorph_collar.isOpenMap _ hside).mem_nhds ⟨p, ⟨hp, rfl⟩, rfl⟩]
    with y hy
  obtain ⟨q, ⟨hq, hqp⟩, rfl⟩ := hy
  rw [hs q hq, ← hqp, ← collarCoframe_collarFrame
    (sumFraming (fun p => (LinearEquiv.neg ℝ).trans (σ p)) τ) (w := fun _ => 1) (p := q) rfl i]
  exact DFunLike.congr_fun (hΦ q) _

end Manifold

end
