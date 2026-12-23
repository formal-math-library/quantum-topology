/-
A connection adapted to a change of frame.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Algebra
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Collar

/-!
# A connection adapted to a change of frame

Let the outward normal and the frame `τ` be parallel near the boundary for a connection, and let
`g` be a smooth map into the invertible endomorphisms of three-space.  Cutting off the difference
to the flat connection of the frame `τ g` along the collar gives a connection for which the
outward normal and `τ g` are parallel near the boundary.  Along the collar its form in the frame
`τ g` is a function times the Maurer–Cartan form of `g`.

* `Manifold3.KKT.frameMul`: the frame `τ g`.
* `Manifold3.KKT.changedConnection`: the connection.
* `Manifold3.KKT.changedConnection_gauge`: its form in the frame.
* `Manifold3.KKT.isParallelNearBoundary_changedConnection`: it is adapted to `τ g`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

/-- An endomorphism of three-space acting on the second factor of the model, zero on the
first. -/
def blockMap : (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) →L[ℝ]
    (BoundingModel →L[ℝ] BoundingModel) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X =>
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))).comp
          (X.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))))
      map_add' := fun X Y => by
        ext <;> simp
      map_smul' := fun r X => by
        ext <;> simp }

/-- The value of the action. -/
theorem blockMap_apply (X : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : BoundingModel) : blockMap X v = (0, X v.2) := rfl

/-- The projection of the model to its first factor. -/
def normalProj : BoundingModel →L[ℝ] BoundingModel :=
  (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)))

/-- An endomorphism of three-space continued by the identity on the first factor. -/
def blockExtend (X : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    BoundingModel →L[ℝ] BoundingModel :=
  normalProj + blockMap X

/-- The value of the continuation. -/
theorem blockExtend_apply (X : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : BoundingModel) : blockExtend X v = (v.1, X v.2) := by
  simp [blockExtend, normalProj, blockMap_apply]

/-- The continuation of an invertible endomorphism is invertible. -/
theorem bijective_blockExtend {X : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h : Function.Bijective X) : Function.Bijective (blockExtend X) := by
  rw [show ⇑(blockExtend X) = Prod.map id X from funext (blockExtend_apply X)]
  exact Function.bijective_id.prodMap h

/-- A continuous endomorphism of a finite-dimensional space is a unit when it is bijective. -/
theorem isUnit_of_bijective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : E →L[ℝ] E} (h : Function.Bijective X) : IsUnit X := by
  let e := (LinearEquiv.ofBijective (X : E →ₗ[ℝ] E) h).toContinuousLinearEquiv
  exact ⟨⟨X, (e.symm : E →L[ℝ] E), ContinuousLinearMap.ext fun v => e.apply_symm_apply v,
    ContinuousLinearMap.ext fun v => e.symm_apply_apply v⟩, rfl⟩

/-- The inverse of an invertible endomorphism undoes it. -/
theorem ringInverse_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E →L[ℝ] E} (h : IsUnit X) (v : E) : Ring.inverse X (X v) = v :=
  (DFunLike.congr_fun (Ring.inverse_mul_cancel X h) v :)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

open Classical in
/-- The frame `τ g`, equal to `τ` where `g` is not invertible. -/
def frameMul (τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x)
    (g : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (x : M) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x :=
  if h : Function.Bijective (g x) then
    (LinearEquiv.ofBijective (g x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      h).trans (τ x)
  else τ x

variable (W : BordismB.Bounding (𝓡 3) M o)
  (τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x)
  (g : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The value of the frame `τ g`. -/
theorem frameMul_apply {x : M} (h : Function.Bijective (g x)) (v : EuclideanSpace ℝ (Fin 3)) :
    frameMul τ g x v = τ x (g x v) := by
  rw [frameMul, dif_pos h]
  rfl

/-- The change of frame as a function on the bounding manifold. -/
def collarChange : W.carrier → BoundingModel →L[ℝ] BoundingModel :=
  collarLift W fun p => blockExtend (g p.2)

variable {g}

/-- The change of frame is smooth on the collar. -/
theorem contMDiffAt_collarChange
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∞ g)
    (p : EuclideanHalfSpace 1 × M) :
    ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] BoundingModel) ∞ (collarChange W g)
      (W.collar p) := by
  refine contMDiffAt_collarLift W ?_
  exact ((contDiff_const.add blockMap.contDiff).comp_contMDiff (hg.comp contMDiff_snd)) p

/-- On the collar the new frame is the old one composed with the change. -/
theorem collarFrameMap_frameMul (hgb : ∀ x, Function.Bijective (g x))
    (p : EuclideanHalfSpace 1 × M) :
    collarFrameMap W (frameMul τ g) (W.collar p) =
      (collarFrameMap W τ (W.collar p)).comp (collarChange W g (W.collar p)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply, collarFrameMap_collar, collarFrameMap_collar, collarChange,
    collarLift_collar, blockExtend_apply, productFrameMap_apply, productFrameMap_apply,
    frameMul_apply τ g (hgb p.2)]

/-- The fields of the new frame are smooth. -/
theorem isLocalFrameOn_frameMul {u : Set M}
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) u)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∞ g)
    (hgb : ∀ x, Function.Bijective (g x)) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => frameMul τ g x (EuclideanSpace.single i 1)) u where
  linearIndependent {x} _ := by
    have hb := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (frameMul τ g x)).linearIndependent
    convert! hb using 2 with i
    simp
  generating {x} _ := by
    have hb := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (frameMul τ g x)).span_eq
    refine le_of_eq (hb.symm.trans ?_)
    congr 1
    ext v
    simp
  contMDiffOn i := by
    have hsum : ∀ x, frameMul τ g x (EuclideanSpace.single i 1) =
        ∑ j, g x (EuclideanSpace.single i 1) j • τ x (EuclideanSpace.single j 1) := fun x => by
      rw [frameMul_apply τ g (hgb x)]
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (g x _)]
      simp [map_sum]
    refine (ContMDiffOn.sum_section (s := Finset.univ)
      (t := fun j x => g x (EuclideanSpace.single i 1) j • τ x (EuclideanSpace.single j 1))
      fun j _ => ?_).congr fun x _ => by rw [hsum x]
    refine ContMDiffOn.smul_section ?_ (hτ.contMDiffOn j)
    exact ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contMDiff
      (hg.clm_apply contMDiff_const)).contMDiffOn

/-- The points of the collar of coordinate less than `ε` form a neighbourhood of each of them. -/
theorem collar_lt_mem_nhds {ε : ℝ} {p : EuclideanHalfSpace 1 × M} (hp : p.1.1 0 < ε) :
    W.collar '' {p | p.1.1 0 < ε} ∈ 𝓝 (W.collar p) :=
  W.isLocalDiffeomorph_collar.isOpenMap.image_mem_nhds
    ((isOpen_Iio.preimage contMDiff_collarTime.continuous).mem_nhds hp)

/-- Outside the collar the cutoff vanishes near each point. -/
theorem collarCut_eventually_eq_zero [CompactSpace M] {ε : ℝ} (hε : 0 < ε) {q : W.carrier}
    (hq : q ∉ range W.collar) : ∀ᶠ y in 𝓝 q, collarCut W ε y = 0 := by
  filter_upwards [(isCompact_collar_le W (2 * ε / 3)).isClosed.isOpen_compl.mem_nhds
    (fun h => hq (image_subset_range _ _ h))] with y hy
  by_cases hy' : y ∈ range W.collar
  · obtain ⟨p, rfl⟩ := hy'
    rw [collarCut, collarLift_collar, collarStep_eq_one hε, sub_self]
    exact le_of_not_ge fun h => hy ⟨p, h, rfl⟩
  · exact collarLift_of_notMem W _ hy'

/-- A field of the frame, as a vector field. -/
def frameField (v : BoundingModel) (q : W.carrier) : TangentSpace boundingCorners q :=
  collarFrameMap W τ q v

variable {τ}

/-- In any chart a field of the frame has the coordinates of the frame. -/
theorem frameField_eq_coord {c q : W.carrier}
    (hc : q ∈ (extChartAt boundingCorners c).source) (v : BoundingModel) :
    frameField W τ v q = coordField c (frameCoord W τ c q v) q :=
  ((tangentCoordChange_comp ⟨⟨mem_extChartAt_source q, hc⟩, mem_extChartAt_source q⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source q))).symm

/-- The fields of the frame are smooth on the collar. -/
theorem contMDiffAt_frameField
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    (v : BoundingModel) (p : EuclideanHalfSpace 1 × M) :
    ContMDiffAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel)) ∞
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (frameField W τ v q)) (W.collar p) := by
  refine (contMDiffAt_coordinates (mem_extChartAt_source (W.collar p))
    ((contMDiffAt_frameCoord W hτ (mem_extChartAt_source _)).clm_apply
      (contMDiffAt_const (c := v)))).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := boundingCorners) (W.collar p)] with q hq
  exact congrArg (Bundle.TotalSpace.mk' BoundingModel q) (frameField_eq_coord W hq v)

variable (τ)

/-- A field of the frame cut off along the collar. -/
def cutField (ε : ℝ) (v : BoundingModel) (q : W.carrier) : TangentSpace boundingCorners q :=
  collarCut W (3 * ε) q • frameField W τ v q

variable {τ}

/-- The cut-off fields are smooth everywhere. -/
theorem contMDiff_cutField [CompactSpace M]
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    {ε : ℝ} (hε : 0 < ε) (v : BoundingModel) :
    ContMDiff boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel)) ∞
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (cutField W τ ε v q)) := by
  intro q
  by_cases hq : q ∈ range W.collar
  · obtain ⟨p, rfl⟩ := hq
    exact (contMDiff_collarCut (W := W) (by linarith) _).smul_section
      (contMDiffAt_frameField W hτ v p)
  · refine (Bundle.contMDiff_zeroSection ℝ (TangentSpace boundingCorners (M := W.carrier))
      q).congr_of_eventuallyEq ?_
    filter_upwards [collarCut_eventually_eq_zero W (ε := 3 * ε) (by linarith) hq] with y hy
    show Bundle.TotalSpace.mk' BoundingModel y (cutField W τ ε v y) = Bundle.zeroSection _ _ y
    simp only [cutField, hy, zero_smul]
    rfl

/-- Below the width the cut-off fields are the fields of the frame. -/
theorem cutField_eventually_eq {ε : ℝ} (hε : 0 < ε) (v : BoundingModel)
    {p : EuclideanHalfSpace 1 × M} (hp : p.1.1 0 < ε) :
    ∀ᶠ q in 𝓝 (W.collar p), cutField W τ ε v q = frameField W τ v q := by
  filter_upwards [collar_lt_mem_nhds W hp] with q hq
  obtain ⟨p', hp', rfl⟩ := hq
  rw [cutField, collarCut, collarLift_collar, collarStep_eq_zero (by linarith)
    (by linarith [show p'.1.1 0 < ε from hp']), sub_zero, one_smul]

variable (τ) (cov : CovariantDerivative boundingCorners BoundingModel
  (fun x : W.carrier => TangentSpace boundingCorners x))

/-- The weight of a vector along a field of the frame, times minus the cutoff. -/
def correctionWeight (ε : ℝ) (j : Fin 4) (q : W.carrier) : BoundingModel →L[ℝ] ℝ :=
  (-collarCut W ε q) •
    ((boundingBasis.coord j).toContinuousLinearMap.comp (Ring.inverse (collarFrameMap W τ q)))

/-- The connection with the difference to the flat connection of the frame `τ` cut off. -/
def changedConnection (ε : ℝ) :
    CovariantDerivative boundingCorners BoundingModel
      (fun x : W.carrier => TangentSpace boundingCorners x) :=
  cov.addOneForm fun q => ∑ j, (correctionWeight W τ ε j q).smulRight
    (cov (cutField W τ ε (boundingBasis j)) q)

/-- The changed connection as a sum. -/
theorem changedConnection_apply (ε : ℝ) (σ : (x : W.carrier) → TangentSpace boundingCorners x)
    (q : W.carrier) :
    changedConnection W τ cov ε σ q = cov σ q + ∑ j, correctionWeight W τ ε j q (σ q) •
      cov (cutField W τ ε (boundingBasis j)) q := by
  refine congrArg (cov σ q + ·) ?_
  exact sum_apply _ _ _

variable {τ cov}

/-- On a field of the frame the correction is minus the cutoff times the derivative. -/
theorem changedConnection_frameField [CompactSpace M]
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    {ε : ℝ} (hε : 0 < ε) (i : Fin 4) {p : EuclideanHalfSpace 1 × M} (hp : p.1.1 0 < ε) :
    changedConnection W τ cov ε (frameField W τ (boundingBasis i)) (W.collar p) =
      (1 - collarCut W ε (W.collar p)) • cov (frameField W τ (boundingBasis i)) (W.collar p) := by
  have hw : ∀ j, correctionWeight W τ ε j (W.collar p)
      (frameField W τ (boundingBasis i) (W.collar p)) =
        -collarCut W ε (W.collar p) * (boundingBasis.coord j (boundingBasis i)) := fun j => by
    show (-collarCut W ε (W.collar p)) • boundingBasis.coord j
      (Ring.inverse (collarFrameMap W τ (W.collar p))
      (collarFrameMap W τ (W.collar p) (boundingBasis i))) = _
    rw [ringInverse_apply (isUnit_of_bijective (bijective_collarFrameMap W τ (mem_range_self p))),
      smul_eq_mul]
  rw [changedConnection_apply, Finset.sum_eq_single i]
  · rw [hw, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, mul_one,
      cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((contMDiff_cutField W hτ hε _ _).mdifferentiableAt (by simp))
        ((contMDiffAt_frameField W hτ _ p).mdifferentiableAt (by simp)) Filter.univ_mem
        (cutField_eventually_eq W hε _ hp), sub_smul, one_smul, neg_smul, ← sub_eq_add_neg]
  · intro j _ hj
    rw [hw, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hj, mul_zero, zero_smul]
  · simp

/-- Where the cutoff vanishes the connection is unchanged. -/
theorem changedConnection_eq_of_cut {ε : ℝ} {q : W.carrier} (h : collarCut W ε q = 0)
    (σ : (x : W.carrier) → TangentSpace boundingCorners x) :
    changedConnection W τ cov ε σ q = cov σ q := by
  rw [changedConnection_apply, Finset.sum_eq_zero, add_zero]
  intro j _
  rw [correctionWeight, h, neg_zero, zero_smul]
  exact zero_smul ℝ _

/-- The changed connection is smooth. -/
theorem contMDiff_changedConnection [CompactSpace M]
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    {ε : ℝ} (hε : 0 < ε) (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) :
    CovariantDerivative.ContMDiffCovariantDerivative (changedConnection W τ cov ε) ∞ := by
  refine ⟨⟨fun {σ} hσ => ?_⟩⟩
  have hweight : ∀ j, ContMDiff boundingCorners 𝓘(ℝ) ∞
      fun q => correctionWeight W τ ε j q (σ q) := by
    intro j q
    by_cases hq : q ∈ range W.collar
    · obtain ⟨p, rfl⟩ := hq
      set q₀ := W.collar p
      have hS : ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] BoundingModel) ∞
          (fun y => Ring.inverse (frameCoord W τ q₀ y)) q₀ := by
        obtain ⟨u, hu⟩ := isUnit_of_bijective
          (bijective_frameCoord W τ (mem_extChartAt_source q₀) (mem_range_self p))
        exact (hu ▸ contDiffAt_ringInverse ℝ u :
          ContDiffAt ℝ ∞ Ring.inverse (frameCoord W τ q₀ q₀)).comp_contMDiffAt
          (contMDiffAt_frameCoord W hτ (mem_extChartAt_source q₀))
      have hσ₀ : ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel) ∞
          (fun y => tangentCoordChange boundingCorners y q₀ y (σ y)) q₀ :=
        (Bundle.contMDiffAt_section q₀).1 ((hσ.contMDiffAt univ_mem).of_le (by simp))
      refine (((contMDiff_collarCut (W := W) hε) q₀).neg.smul
        ((boundingBasis.coord j).toContinuousLinearMap.contDiff.comp_contMDiffAt
          (hS.clm_apply hσ₀))).congr_of_eventuallyEq ?_
      filter_upwards [extChartAt_source_mem_nhds (I := boundingCorners) q₀,
        (isOpen_range_collar W).mem_nhds (mem_range_self p)] with y hy hy'
      obtain ⟨u, hu⟩ := (bijective_collarFrameMap W τ hy').2 (σ y)
      show (-collarCut W ε y) • boundingBasis.coord j (Ring.inverse (collarFrameMap W τ y) (σ y)) =
        (-collarCut W ε y) •
        boundingBasis.coord j (Ring.inverse (frameCoord W τ q₀ y)
          (tangentCoordChange boundingCorners y q₀ y (σ y)))
      rw [← hu, ringInverse_apply (isUnit_of_bijective (bijective_collarFrameMap W τ hy'))]
      exact congrArg (fun z : BoundingModel => (-collarCut W ε y) • boundingBasis.coord j z)
        (ringInverse_apply (isUnit_of_bijective (bijective_frameCoord W τ hy hy')) u).symm
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [collarCut_eventually_eq_zero W hε hq] with y hy
      show (-collarCut W ε y) • _ = (0 : ℝ)
      rw [hy, neg_zero, zero_smul]
  have hsum := ContMDiffOn.sum_section (s := (Finset.univ : Finset (Fin 4)))
    (t := fun j q => correctionWeight W τ ε j q (σ q) •
      cov (cutField W τ ε (boundingBasis j)) q)
    fun j _ => (hweight j).contMDiffOn.smul_section (hcov.contMDiff.contMDiff
      (contMDiffOn_univ.2 ((contMDiff_cutField W hτ hε (boundingBasis j)).of_le (by simp))))
  exact ((hcov.contMDiff.contMDiff hσ).add_section hsum).congr fun q _ =>
    congrArg (Bundle.TotalSpace.mk' _ q) (changedConnection_apply W τ cov ε σ q)

/-- A parallel frame is killed by `d + A`. -/
theorem frameCoord_parallel
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    {δ : ℝ} (hpar : ∀ (i : Fin 4) (s : (x : W.carrier) → TangentSpace boundingCorners x),
      (∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ →
        s (W.collar p) =
          mfderiv boundingCorners boundingCorners W.collar p (collarFrame τ p i)) →
      ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ → cov s (W.collar p) = 0)
    {c : W.carrier} {p : EuclideanHalfSpace 1 × M} (hp : p.1.1 0 < δ)
    (hc : W.collar p ∈ (extChartAt boundingCorners c).source) (w : BoundingModel) :
    fderivWithin ℝ (frameCoord W τ c ∘ (extChartAt boundingCorners c).symm)
        (range boundingCorners) (extChartAt boundingCorners c (W.collar p)) w +
      connectionForm cov c (extChartAt boundingCorners c (W.collar p)) w *
        frameCoord W τ c (W.collar p) = 0 := by
  have hmem := (extChartAt boundingCorners c).map_source hc
  refine ContinuousLinearMap.coe_injective (boundingBasis.ext fun i => ?_)
  have hz : cov (frameField W τ (boundingBasis i)) (W.collar p) = 0 := hpar i _ (fun a _ => by
    show collarFrameMap W τ (W.collar a) (boundingBasis i) = _
    rw [collarFrameMap_collar, productFrameMap_boundingBasis]) p hp
  have h := cov_apply_coordinates cov hc
    (f := fun q => frameCoord W τ c q (boundingBasis i))
    (((contMDiffAt_frameCoord W hτ hc).clm_apply contMDiffAt_const).mdifferentiableAt (by simp))
    (s := frameField W τ (boundingBasis i))
    ((eventually_mem_set.2 (extChartAt_source_mem_nhds' hc)).mono fun q hq =>
      frameField_eq_coord W hq _)
    ((contMDiffAt_frameField W hτ _ p).mdifferentiableAt (by simp)) w
  rw [hz] at h
  erw [map_zero] at h
  have hd : DifferentiableWithinAt ℝ (frameCoord W τ c ∘ (extChartAt boundingCorners c).symm)
      (range boundingCorners) (extChartAt boundingCorners c (W.collar p)) := by
    refine (MDifferentiableAt.comp_mdifferentiableWithinAt
      (extChartAt boundingCorners c (W.collar p)) ?_
      (mdifferentiableWithinAt_extChartAt_symm hmem)).differentiableWithinAt
    rw [(extChartAt boundingCorners c).left_inv hc]
    exact (contMDiffAt_frameCoord W hτ hc).mdifferentiableAt (by simp)
  have e := (hd.hasFDerivWithinAt.clm_apply
    (hasFDerivWithinAt_const (boundingBasis i) _ _)).fderivWithin
      (boundingCorners.uniqueDiffOn _ (extChartAt_target_subset_range c hmem))
  rw [show ((fun q => frameCoord W τ c q (boundingBasis i)) ∘
      (extChartAt boundingCorners c).symm) = fun y =>
      (frameCoord W τ c ∘ (extChartAt boundingCorners c).symm) y (boundingBasis i) from rfl, e] at h
  simpa using h.symm

variable (τ cov g)

/-- The Maurer–Cartan form of the change of frame in the chart at `c`. -/
def chartMaurerCartan (c : W.carrier) (y : BoundingModel) :
    BoundingModel →L[ℝ] BoundingModel →L[ℝ] BoundingModel :=
  (ContinuousLinearMap.compL ℝ BoundingModel BoundingModel BoundingModel
    (Ring.inverse (collarChange W g ((extChartAt boundingCorners c).symm y)))).comp
    (fderivWithin ℝ (collarChange W g ∘ (extChartAt boundingCorners c).symm)
      (range boundingCorners) y)

variable {τ cov g}

/-- **The connection in the frame `τ g`.**  Along the collar, in the chart at `c`, the form of the
changed connection in the frame `τ g` is the step times the Maurer–Cartan form. -/
theorem changedConnection_gauge [CompactSpace M]
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∞ g)
    (hgb : ∀ x, Function.Bijective (g x))
    {δ : ℝ} (hδ : 0 < δ)
    (hpar : ∀ (i : Fin 4) (s : (x : W.carrier) → TangentSpace boundingCorners x),
      (∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ →
        s (W.collar p) =
          mfderiv boundingCorners boundingCorners W.collar p (collarFrame τ p i)) →
      ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ → cov s (W.collar p) = 0)
    {c : W.carrier} {p : EuclideanHalfSpace 1 × M} (hp : p.1.1 0 < δ)
    (hc : W.collar p ∈ (extChartAt boundingCorners c).source) (w : BoundingModel) :
    fderivWithin ℝ (frameCoord W (frameMul τ g) c ∘ (extChartAt boundingCorners c).symm)
        (range boundingCorners) (extChartAt boundingCorners c (W.collar p)) w +
      connectionForm (changedConnection W (frameMul τ g) cov δ) c
          (extChartAt boundingCorners c (W.collar p)) w *
        frameCoord W (frameMul τ g) c (W.collar p) =
      frameCoord W (frameMul τ g) c (W.collar p) *
        ((1 - collarCut W δ (W.collar p)) •
          chartMaurerCartan W g c (extChartAt boundingCorners c (W.collar p)) w) := by
  set τ' := frameMul τ g
  have hτ' := isLocalFrameOn_frameMul τ hτ hg hgb
  set e := extChartAt boundingCorners c
  set q := W.collar p
  have hmem := e.map_source hc
  have hu := boundingCorners.uniqueDiffOn _ (extChartAt_target_subset_range c hmem)
  have hdiff : ∀ {f : W.carrier → BoundingModel →L[ℝ] BoundingModel},
      ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] BoundingModel) ∞ f q →
      DifferentiableWithinAt ℝ (f ∘ e.symm) (range boundingCorners) (e q) := fun {f} hf => by
    refine (MDifferentiableAt.comp_mdifferentiableWithinAt (e q) ?_
      (mdifferentiableWithinAt_extChartAt_symm hmem)).differentiableWithinAt
    rw [e.left_inv hc]
    exact hf.mdifferentiableAt (by simp)
  have hG := hdiff (contMDiffAt_collarChange W hg p)
  have hS := hdiff (contMDiffAt_frameCoord W hτ hc)
  have hev : frameCoord W τ' c ∘ e.symm =ᶠ[𝓝[range boundingCorners] (e q)]
      fun y => (frameCoord W τ c ∘ e.symm) y * (collarChange W g ∘ e.symm) y := by
    have ht : Tendsto e.symm (𝓝[range boundingCorners] (e q)) (𝓝 q) := by
      have h := continuousAt_extChartAt_symm' (I := boundingCorners) hc
      rw [ContinuousAt, e.left_inv hc] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually ((isOpen_range_collar W).mem_nhds (mem_range_self p))]
      with y ⟨a, ha⟩
    show frameCoord W τ' c (e.symm y) = frameCoord W τ c (e.symm y) * collarChange W g (e.symm y)
    rw [← ha]
    show (tangentCoordChange boundingCorners (W.collar a) c (W.collar a)).comp
      (collarFrameMap W (frameMul τ g) (W.collar a)) = _
    rw [collarFrameMap_frameMul W τ hgb a]
    rfl
  have hq' : frameCoord W τ' c q = frameCoord W τ c q * collarChange W g q := by
    have h := hev.eq_of_nhdsWithin (extChartAt_target_subset_range c hmem)
    simpa only [Function.comp_apply, e.left_inv hc] using h
  have hprod := (hS.hasFDerivWithinAt.mul' hG.hasFDerivWithinAt).fderivWithin hu
  have hDS' := congrArg (fun L => L w) ((hev.fderivWithin_eq_of_mem
    (extChartAt_target_subset_range c hmem)).trans hprod)
  simp only [add_apply, smul_apply, Function.comp_apply, e.left_inv hc,
    smul_eq_mul, op_smul_eq_mul] at hDS'
  have hflat := frameCoord_parallel W hτ hpar hp hc w
  have hold : fderivWithin ℝ (frameCoord W τ' c ∘ e.symm) (range boundingCorners) (e q) w +
      connectionForm cov c (e q) w * frameCoord W τ' c q =
      frameCoord W τ' c q * chartMaurerCartan W g c (e q) w := by
    have hcancel : frameCoord W τ c q * collarChange W g q * Ring.inverse (collarChange W g q) =
        frameCoord W τ c q := by
      rw [mul_assoc, Ring.mul_inverse_cancel _ (isUnit_of_bijective ?_), mul_one]
      rw [collarChange, collarLift_collar]
      exact bijective_blockExtend (hgb p.2)
    rw [chartMaurerCartan, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ← ContinuousLinearMap.mul_def,
      e.left_inv hc, ← mul_assoc, hq', hcancel, hDS', ← mul_assoc, add_assoc, ← add_mul, hflat,
      zero_mul, add_zero]
  refine ContinuousLinearMap.coe_injective (boundingBasis.ext fun i => ?_)
  have hfield := ((eventually_mem_set.2 (extChartAt_source_mem_nhds' hc)).mono fun y hy =>
    frameField_eq_coord W (τ := τ') hy (boundingBasis i) :
      ∀ᶠ y in 𝓝 q, frameField W τ' (boundingBasis i) y =
        tangentCoordChange boundingCorners c y y (frameCoord W τ' c y (boundingBasis i)))
  have hf : MDifferentiableAt boundingCorners 𝓘(ℝ, BoundingModel)
      (fun y => frameCoord W τ' c y (boundingBasis i)) q :=
    ((contMDiffAt_frameCoord W hτ' hc).clm_apply contMDiffAt_const).mdifferentiableAt (by simp)
  have hsd := (contMDiffAt_frameField W hτ' (boundingBasis i) p).mdifferentiableAt (by simp)
  have h1 := cov_apply_coordinates (changedConnection W τ' cov δ) hc hf hfield hsd w
  have h0 := cov_apply_coordinates cov hc hf hfield hsd w
  rw [changedConnection_frameField W hτ' hδ i hp] at h1
  have hfd := ((hdiff (contMDiffAt_frameCoord W hτ' hc)).hasFDerivWithinAt.clm_apply
    (hasFDerivWithinAt_const (boundingBasis i) _ _)).fderivWithin hu
  rw [show ((fun y => frameCoord W τ' c y (boundingBasis i)) ∘ e.symm) =
    fun y => (frameCoord W τ' c ∘ e.symm) y (boundingBasis i) from rfl, hfd] at h0 h1
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add] at h0 h1
  have hs : tangentCoordChange boundingCorners q c q
      (((1 - collarCut W δ q) • cov (frameField W τ' (boundingBasis i)) q)
        (tangentCoordChange boundingCorners c q q w)) =
      (1 - collarCut W δ q) • tangentCoordChange boundingCorners q c q
        (cov (frameField W τ' (boundingBasis i)) q (tangentCoordChange boundingCorners c q q w)) :=
    map_smul (tangentCoordChange boundingCorners q c q) (1 - collarCut W δ q) _
  erw [hs, h0] at h1
  have h2 := congrArg (fun L : BoundingModel →L[ℝ] BoundingModel => L (boundingBasis i)) hold
  simp only [add_apply, mul_apply_eq_comp] at h2
  rw [h2] at h1
  simp only [ContinuousLinearMap.coe_coe, add_apply, mul_apply_eq_comp, smul_apply, map_smul]
  exact h1.symm

/-- **The changed connection is adapted to the new frame.** -/
theorem isParallelNearBoundary_changedConnection [CompactSpace M]
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    {δ : ℝ} (hδ : 0 < δ) :
    IsParallelNearBoundary W τ (changedConnection W τ cov δ) := by
  refine ⟨δ / 3, by linarith, fun i s hs p hp => ?_⟩
  have heq : ∀ᶠ q in 𝓝 (W.collar p), s q = frameField W τ (boundingBasis i) q := by
    filter_upwards [collar_lt_mem_nhds W hp] with q hq
    obtain ⟨a, ha, rfl⟩ := hq
    rw [hs a ha]
    show _ = collarFrameMap W τ (W.collar a) (boundingBasis i)
    rw [collarFrameMap_collar, productFrameMap_boundingBasis]
  have hd := (contMDiffAt_frameField W hτ (boundingBasis i) p).mdifferentiableAt (by simp)
  have hsd : MDifferentiableAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel))
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (s q)) (W.collar p) :=
    hd.congr_of_eventuallyEq (heq.mono fun q hq => congrArg (Bundle.TotalSpace.mk' _ q) hq)
  have hcut : collarCut W δ (W.collar p) = 1 := by
    rw [collarCut, collarLift_collar, collarStep_eq_zero hδ hp.le, sub_zero]
  rw [(changedConnection W τ cov δ).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hsd hd
    Filter.univ_mem heq, changedConnection_frameField W hτ hδ i (by linarith), hcut, sub_self,
    zero_smul]

end Manifold3.KKT

end
