/-
The coframes of a framing on a collar, and the connections of data constant in them.
-/
import Canon.Lemmas.Bordism.BoundingFundamentalCycle
import Canon.Lemmas.Bordism.BoundingRestrict
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.Pontryagin.CollarField
import Canon.Lemmas.Manifold.Pontryagin.Coframe
import Canon.Lemmas.Manifold.Pontryagin.DataConnection

/-!
# Collar coframes of a framing

A smooth framing `τ` of a three-manifold gives on `[0, ∞) × M` the coframe dual to the weighted
outward normal and the fields of `τ`, and on `ℝ × M` that dual to `∂_t` and the fields.  Data on a
bounding manifold which are constant in the first, with weight one near the boundary, have a
connection for which the trivialisation is parallel near the boundary; so every bounding manifold
has such a connection.

## Main definitions

* `Manifold.framingCoframe`, `Manifold.prodCoframe`, `Manifold.collarCoframe`,
  `Manifold.neckCoframe`.

## Main results

* `Manifold.TangentData.IsConstantIn.isParallelNearBoundary`.
* `Manifold.exists_connection_isParallelNearBoundary`.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Module

noncomputable section

namespace Manifold

section Product

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N] [IsManifold I₂ ∞ N]
  {P₁ : Type*} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁]
  {P₂ : Type*} [NormedAddCommGroup P₂] [NormedSpace ℝ P₂]

/-- The coframe of a product given by coframes of the factors. -/
def prodCoframe (Φ₁ : L → E₁ →L[ℝ] P₁) (Φ₂ : N → E₂ →L[ℝ] P₂) (p : L × N) :
    E₁ × E₂ →L[ℝ] P₁ × P₂ :=
  (Φ₁ p.1).prodMap (Φ₂ p.2)

/-- The coframe of a product of smooth coframes is smooth. -/
theorem isSmoothCoframeAt_prodCoframe {Φ₁ : L → E₁ →L[ℝ] P₁} {Φ₂ : N → E₂ →L[ℝ] P₂}
    (h₁ : ∀ l, IsSmoothCoframeAt I₁ Φ₁ l) (h₂ : ∀ m, IsSmoothCoframeAt I₂ Φ₂ m) (p : L × N) :
    IsSmoothCoframeAt (I₁.prod I₂) (prodCoframe Φ₁ Φ₂) p := by
  have hf := (h₁ p.1).comp_mfderiv (I := I₁.prod I₂) (g := Prod.fst) (x := p) contMDiffAt_fst
  have hs := (h₂ p.2).comp_mfderiv (I := I₁.prod I₂) (g := Prod.snd) (x := p) contMDiffAt_snd
  have h := (hf.clm_comp (ContinuousLinearMap.inl ℝ P₁ P₂))
  have h' := (hs.clm_comp (ContinuousLinearMap.inr ℝ P₁ P₂))
  unfold IsSmoothCoframeAt at h h' ⊢
  refine (h.add h').congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  simp only [Pi.add_apply]
  erw [mfderiv_fst, mfderiv_snd]
  refine ContinuousLinearMap.ext fun v => ?_
  simp [prodCoframe]
  rfl

omit [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [TopologicalSpace N]
  [ChartedSpace H₂ N] [IsManifold I₂ ∞ N] in
/-- The coframe of a product of invertible coframes is invertible. -/
theorem isInvertible_prodCoframe {Φ₁ : L → E₁ →L[ℝ] P₁} {Φ₂ : N → E₂ →L[ℝ] P₂} {p : L × N}
    (h₁ : (Φ₁ p.1).IsInvertible) (h₂ : (Φ₂ p.2).IsInvertible) :
    (prodCoframe Φ₁ Φ₂ p).IsInvertible := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  refine ⟨e₁.prodCongr e₂, ?_⟩
  rw [prodCoframe, ← he₁, ← he₂]
  rfl

/-- A coframe of a vector space, or of its half-spaces, which depends smoothly on the point. -/
theorem isSmoothCoframeAt_model {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {Φ : H → E →L[ℝ] P} {x : H}
    (h : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] P) ∞ Φ x) : IsSmoothCoframeAt I Φ x := by
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ContinuousLinearMap.ext fun v => ?_)
  exact congrArg (Φ y) (DFunLike.congr_fun (tangentBundleCore_coordChange_model_space _ _ _) v)

end Product

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)

/-- The coframe of a framing. -/
def framingCoframe (q : M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((show EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from
    τ q).symm.toLinearMap).toContinuousLinearMap

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coframe inverts the framing. -/
theorem framingCoframe_apply (q : M) (v : EuclideanSpace ℝ (Fin 3)) :
    framingCoframe τ q (τ q v) = v :=
  (τ q).symm_apply_apply v

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coframe of a framing is invertible. -/
theorem isInvertible_framingCoframe (q : M) : (framingCoframe τ q).IsInvertible :=
  ⟨(show EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from
    τ q).symm.toContinuousLinearEquiv, rfl⟩

variable {τ}

/-- The coframe of a smooth framing is smooth. -/
theorem isSmoothCoframeAt_framingCoframe
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) (x : M) :
    IsSmoothCoframeAt (𝓡 3) (framingCoframe τ) x := by
  let G : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun q =>
    (show EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from
      (τ q).toLinearMap).toContinuousLinearMap
  have hG : IsSmoothFrameAt (𝓡 3) G x := by
    have hi : ∀ i : Fin 3, ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun q => tangentCoordChange (𝓡 3) q x q (τ q (EuclideanSpace.single i 1))) x := fun i => by
      have h := contMDiffOn_univ.1 (hτ.contMDiffOn i) x
      rw [Bundle.contMDiffAt_section] at h
      exact h
    have hsum := ContMDiffAt.sum (t := Finset.univ) fun (i : Fin 3) _ =>
      (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace.proj i)).contMDiff.contMDiffAt.comp x (hi i)
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    refine ContinuousLinearMap.ext fun b => ?_
    simp only [sum_apply, Function.comp_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr b]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    rfl
  have h := hG.inverse (Eventually.of_forall fun q =>
    ⟨(show EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from
      τ q).toContinuousLinearEquiv, rfl⟩)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  have hG' : G q = ((show EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from
      τ q).toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := rfl
  simp only [hG', ContinuousLinearMap.inverse_equiv]
  rfl

variable (τ)

/-- The coframe on `[0, ∞) × M` dual to the outward normal divided by `w` and the framing. -/
def collarCoframe (w : ℝ → ℝ) (p : EuclideanHalfSpace 1 × M) :
    BoundingModel →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  prodCoframe (fun s : EuclideanHalfSpace 1 =>
    -(w (s.1 0) • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)))
    (framingCoframe τ) p

/-- The coframe on `ℝ × M` dual to `∂_t` and the framing. -/
def neckCoframe (p : ℝ × M) :
    ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  prodCoframe (fun _ : ℝ => ContinuousLinearMap.id ℝ ℝ) (framingCoframe τ) p

omit [IsManifold (𝓡 3) ∞ M] in
/-- The collar coframe is invertible where the weight is not zero. -/
theorem isInvertible_collarCoframe {w : ℝ → ℝ} {p : EuclideanHalfSpace 1 × M}
    (hw : w (p.1.1 0) ≠ 0) : (collarCoframe τ w p).IsInvertible := by
  refine isInvertible_prodCoframe ?_ (isInvertible_framingCoframe τ p.2)
  refine ⟨ContinuousLinearEquiv.equivOfInverse
    (-(w (p.1.1 0) • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)))
    (-((w (p.1.1 0))⁻¹ • (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1)
      (1 : ℝ))))
    (fun v => ?_) (fun a => ?_), rfl⟩
  · ext i
    rw [Subsingleton.elim i 0]
    simp [hw]
  · simp [hw]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The neck coframe is invertible. -/
theorem isInvertible_neckCoframe (p : ℝ × M) : (neckCoframe τ p).IsInvertible :=
  isInvertible_prodCoframe ⟨.refl ℝ ℝ, rfl⟩ (isInvertible_framingCoframe τ p.2)

/-- The components of the trivialisation in the collar coframe of weight one. -/
def collarFrameCoordinates : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3) :=
  Fin.cases (1, 0) fun i => (0, EuclideanSpace.single i 1)

omit [IsManifold (𝓡 3) ∞ M] in
/-- In the coframe of weight one the fields of the trivialisation are constant. -/
theorem collarCoframe_collarFrame {w : ℝ → ℝ} {p : EuclideanHalfSpace 1 × M}
    (hw : w (p.1.1 0) = 1) (i : Fin 4) :
    collarCoframe τ w p (collarFrame τ p i) = collarFrameCoordinates i := by
  induction i using Fin.cases with
  | zero =>
    show collarCoframe τ w p (-EuclideanSpace.single 0 1, 0) = (1, 0)
    simp [collarCoframe, prodCoframe, hw]
  | succ k =>
    show collarCoframe τ w p ((0 : EuclideanSpace ℝ (Fin 1)),
      (show EuclideanSpace ℝ (Fin 3) from τ p.2 (EuclideanSpace.single k 1))) =
      (0, EuclideanSpace.single k 1)
    refine Prod.ext ?_ (framingCoframe_apply τ p.2 _)
    simp [collarCoframe, prodCoframe]

variable {τ}

/-- The collar coframe of a smooth framing and a smooth weight is smooth. -/
theorem isSmoothCoframeAt_collarCoframe
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (p : EuclideanHalfSpace 1 × M) :
    IsSmoothCoframeAt boundingCorners (collarCoframe τ w) p := by
  refine isSmoothCoframeAt_prodCoframe (fun s => isSmoothCoframeAt_model ?_)
    (isSmoothCoframeAt_framingCoframe hτ) p
  exact ((hw.contMDiff.comp contMDiff_halfLineCoord).contMDiffAt.smul contMDiffAt_const).neg

/-- The neck coframe of a smooth framing is smooth. -/
theorem isSmoothCoframeAt_neckCoframe
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) (p : ℝ × M) :
    IsSmoothCoframeAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (neckCoframe τ) p :=
  isSmoothCoframeAt_prodCoframe (fun _ => isSmoothCoframeAt_model contMDiffAt_const)
    (isSmoothCoframeAt_framingCoframe hτ) p

variable (W : BordismB.Bounding (𝓡 3) M o) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Data constant in the collar coframe of weight one near the boundary make the trivialisation
parallel there.** -/
theorem TangentData.IsConstantIn.isParallelNearBoundary
    {D : TangentData boundingCorners W.carrier F} {w : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hD : D.IsConstantIn (J := boundingCorners) W.collar (collarCoframe τ w) {p | p.1.1 0 < ε})
    (hw : ∀ t < ε, w t = 1) : IsParallelNearBoundary W τ D.connection := by
  obtain ⟨A, B, hAB⟩ := hD
  refine ⟨ε, hε, fun i s hs p hp => D.connection_eq_zero ?_⟩
  have himage : ∀ q : EuclideanHalfSpace 1 × M, q.1.1 0 < ε →
      D.image s (W.collar q) = A (collarFrameCoordinates i) := fun q hq => by
    show D.incl (W.collar q) (show BoundingModel from s (W.collar q)) = _
    rw [hs q hq, ← collarCoframe_collarFrame τ (hw _ hq) i]
    exact DFunLike.congr_fun (hAB q hq).1 (collarFrame τ q i)
  filter_upwards [(isOpen_collarNhd W ε).mem_nhds ⟨p, hp, rfl⟩] with y hy
  obtain ⟨q, hq, rfl⟩ := hy
  rw [himage q hq, himage p hp]

/-- Data constant in the collar coframe of weight one near the boundary. -/
theorem exists_tangentData_isConstantIn_collar
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) :
    ∃ (n : ℕ) (D : TangentData boundingCorners W.carrier
        ((ℝ × EuclideanSpace ℝ (Fin 3)) × (Fin n → BoundingModel))),
      D.IsConstantIn (J := boundingCorners) W.collar (collarCoframe τ fun _ => 1)
        {p | p.1.1 0 < 1} := by
  have := W.compactSpace_boundary
  have hC : IsClosed (W.collar '' {q | halfLineCoord q.1 ≤ 1}) :=
    isClosed_image_halfLineCoord_le W.isOpenEmbedding_collar.continuous _
  obtain ⟨n, D, U, -, hCU, hD⟩ := exists_tangentData_isConstantIn (J := boundingCorners)
    W.isLocalDiffeomorph_collar W.injective_collar
    (isSmoothCoframeAt_collarCoframe hτ contDiff_const)
    (fun p => isInvertible_collarCoframe τ one_ne_zero) hC (image_subset_range _ _)
  exact ⟨n, D, hD.mono fun p (hp : p.1.1 0 < 1) => hCU ⟨p, le_of_lt hp, rfl⟩⟩

/-- **Every bounding manifold has a smooth connection for which the trivialisation of a smooth
framing is parallel near the boundary.** -/
theorem exists_connection_isParallelNearBoundary
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) :
    ∃ cov : CovariantDerivative boundingCorners BoundingModel
        (fun x : W.carrier => TangentSpace boundingCorners x),
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
      IsParallelNearBoundary W τ cov := by
  obtain ⟨n, D, hD⟩ := exists_tangentData_isConstantIn_collar W hτ
  exact ⟨D.connection, D.contMDiffCovariantDerivative_connection,
    TangentData.IsConstantIn.isParallelNearBoundary W one_pos hD fun _ _ => rfl⟩

end Manifold

end
