/-
Connections that make a trivialisation parallel near the boundary agree there.
-/
import Canon.Lemmas.Manifold.Pontryagin.ChartForm

/-!
# Connections parallel near the boundary agree near the boundary

Let `W` bound a three-manifold with a smooth framing `τ`.  The outward normal and the fields of
`τ`, carried by the collar, are smooth fields on the collar, and two connections for which they
are parallel near the boundary have the same connection forms there.

* `Manifold.connectionForm_eq_of_isParallelNearBoundary`.
-/

open Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)

/-- A field of the trivialisation on the half-line times `M` as a tangent vector there. -/
def collarFrameVec (i : Fin 4) (p : EuclideanHalfSpace 1 × M) :
    TangentSpace boundingCorners p :=
  collarFrame τ p i

/-- The fields of the trivialisation on the half-line times `M` are smooth. -/
theorem contMDiff_collarFrameVec
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) (i : Fin 4) :
    ContMDiff boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel)) ∞
      (fun p => Bundle.TotalSpace.mk' BoundingModel p (collarFrameVec τ i p)) := by
  have hpair : ∀ (a : EuclideanSpace ℝ (Fin 1)) (b : (m : M) → TangentSpace (𝓡 3) m),
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun m => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) m (b m)) →
      (∀ p, collarFrameVec τ i p =
        ((a, b p.2) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))) →
      ContMDiff boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel)) ∞
        (fun p => Bundle.TotalSpace.mk' BoundingModel p (collarFrameVec τ i p)) := by
    intro a b hb h
    have h1 : ContMDiff boundingCorners (𝓡∂ 1).tangent ∞ fun p : EuclideanHalfSpace 1 × M =>
        ((tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).symm (p.1, a) :
          TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1)) :=
      contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp (by
        convert! (contMDiff_fst.prodMk (contMDiff_const (c := a)) :
          ContMDiff boundingCorners ((𝓡∂ 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) ∞
            fun p : EuclideanHalfSpace 1 × M => (p.1, a)) using 1
        exact chartedSpaceSelf_prod.symm)
    refine (((contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 1) (I' := 𝓡 3)
      (M := EuclideanHalfSpace 1) (M' := M) (n := ∞)).comp
        (h1.prodMk (hb.comp contMDiff_snd)))).congr fun p => ?_
    rw [h p]
    rfl
  induction i using Fin.cases with
  | zero =>
    exact hpair (-EuclideanSpace.single 0 1) (fun _ => 0)
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) (M := M))) fun _ => rfl
  | succ k =>
    exact hpair 0 (fun m => τ m (EuclideanSpace.single k 1))
      (contMDiffOn_univ.1 (hτ.contMDiffOn k)) fun _ => rfl

variable (W : BordismB.Bounding (𝓡 3) M o)

/-- A field of the trivialisation carried by the collar, continued by zero. -/
def collarVectorField (i : Fin 4) (x : W.carrier) : TangentSpace boundingCorners x :=
  Function.extend W.collar
    (fun p => (mfderiv boundingCorners boundingCorners W.collar p (collarFrame τ p i) :
      BoundingModel))
    (fun _ => (0 : BoundingModel)) x

/-- On the collar the field is the image of the field of the trivialisation. -/
theorem collarVectorField_collar (i : Fin 4) (p : EuclideanHalfSpace 1 × M) :
    collarVectorField τ W i (W.collar p) =
      mfderiv boundingCorners boundingCorners W.collar p (collarFrame τ p i) :=
  W.injective_collar.extend_apply
    (fun p => (mfderiv boundingCorners boundingCorners W.collar p (collarFrame τ p i) :
      BoundingModel))
    (fun _ => (0 : BoundingModel)) p

/-- The carried fields are smooth on the collar. -/
theorem contMDiffAt_collarVectorField
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) (i : Fin 4)
    (p : EuclideanHalfSpace 1 × M) :
    ContMDiffAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel)) ∞
      (fun x => Bundle.TotalSpace.mk' BoundingModel x (collarVectorField τ W i x))
      (W.collar p) := by
  have hφ := W.isLocalDiffeomorph_collar p
  have hmem : hφ.localInverse.source ∈ 𝓝 (W.collar p) :=
    hφ.localInverse_open_source.mem_nhds hφ.localInverse_mem_source
  have hinv : ContMDiffAt boundingCorners boundingCorners ∞ hφ.localInverse (W.collar p) :=
    hφ.contmdiffOn_localInverse.contMDiffAt hmem
  refine (((W.isLocalDiffeomorph_collar.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
    (contMDiff_collarFrameVec τ hτ i)).contMDiffAt.comp (W.collar p) hinv).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with x hx
  show Bundle.TotalSpace.mk' BoundingModel x (collarVectorField τ W i x) =
    tangentMap boundingCorners boundingCorners W.collar
      ⟨hφ.localInverse x, collarFrameVec τ i (hφ.localInverse x)⟩
  have h := collarVectorField_collar τ W i (hφ.localInverse x)
  have hr := hφ.localInverse_right_inv hx
  exact (congrArg (fun y => (⟨y, collarVectorField τ W i y⟩ :
    TangentBundle boundingCorners W.carrier)) hr).symm.trans
      (congrArg (fun v => (⟨W.collar (hφ.localInverse x), v⟩ :
        TangentBundle boundingCorners W.carrier)) h)

/-- The points of the collar of coordinate less than `ε`. -/
def collarNhd (ε : ℝ) : Set W.carrier :=
  W.collar '' {p | p.1.1 0 < ε}

/-- The points of small coordinate form an open set. -/
theorem isOpen_collarNhd (ε : ℝ) : IsOpen (collarNhd W ε) :=
  W.isLocalDiffeomorph_collar.isOpenMap _
    (isOpen_Iio.preimage (((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
      continuous_subtype_val).comp continuous_fst))

/-- The boundary consists of points of small coordinate. -/
theorem boundary_subset_collarNhd {ε : ℝ} (hε : 0 < ε) :
    boundingCorners.boundary W.carrier ⊆ collarNhd W ε := by
  rw [W.boundary_eq]
  exact image_mono fun p hp => lt_of_le_of_lt (le_of_eq hp) hε

variable {τ}

/-- **Two connections which make the trivialisation parallel near the boundary have the same
connection forms near the boundary.** -/
theorem connectionForm_eq_of_isParallelNearBoundary
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ)
    {cov cov' : CovariantDerivative boundingCorners BoundingModel
      (fun x : W.carrier => TangentSpace boundingCorners x)}
    (h : IsParallelNearBoundary W τ cov) (h' : IsParallelNearBoundary W τ cov') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c x : W.carrier, x ∈ (extChartAt boundingCorners c).source →
      x ∈ collarNhd W ε → connectionForm cov' c (extChartAt boundingCorners c x) =
        connectionForm cov c (extChartAt boundingCorners c x) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := h
  obtain ⟨ε₂, hε₂, h₂⟩ := h'
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  rintro c _ hx ⟨p, hp, rfl⟩
  set x := W.collar p
  let N : BoundingModel ≃ₗ[ℝ] BoundingModel := (LinearEquiv.neg ℝ).prodCongr (τ p.2)
  let D : BoundingModel ≃ₗ[ℝ] BoundingModel :=
    ((W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  let T : BoundingModel ≃ₗ[ℝ] BoundingModel :=
    (ContinuousLinearEquiv.equivOfInverse (tangentCoordChange boundingCorners x c x)
      (tangentCoordChange boundingCorners c x x)
      (fun v => (tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx⟩,
        mem_extChartAt_source x⟩).trans (tangentCoordChange_self (mem_extChartAt_source x)))
      (fun v => (tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩).trans
        (tangentCoordChange_self hx))).toLinearEquiv
  refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.coe_injective
    (Basis.ext (boundingBasis.map ((N.trans D).trans T)) fun i => ?_)
  have hN : N (boundingBasis i) = collarFrame τ p i := by
    induction i using Fin.cases with
    | zero =>
      have hb : boundingBasis (0 : Fin 4) = (EuclideanSpace.single 0 1, 0) := by
        have h : (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm 0 = Sum.inl 0 :=
          (Equiv.symm_apply_eq _).2 rfl
        exact (Basis.reindex_apply _ _ _).trans (by rw [h]; simp)
      rw [hb]
      exact Prod.ext rfl (map_zero (τ p.2))
    | succ k =>
      have hb : boundingBasis k.succ = (0, EuclideanSpace.single k 1) := by
        have h : (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm k.succ = Sum.inr k :=
          (Equiv.symm_apply_eq _).2 (Fin.ext (Nat.add_comm k.val 1))
        exact (Basis.reindex_apply _ _ _).trans (by rw [h]; simp)
      rw [hb]
      exact Prod.ext neg_zero rfl
  set s := collarVectorField τ W i
  have hb : (boundingBasis.map ((N.trans D).trans T)) i =
      tangentCoordChange boundingCorners x c x (s x) := by
    rw [Basis.map_apply]
    show tangentCoordChange boundingCorners x c x (D (N (boundingBasis i))) = _
    rw [hN]
    exact congrArg _ ((DFunLike.congr_fun
      ((W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv_coe (by simp)) _).trans
        (collarVectorField_collar τ W i p).symm)
  rw [hb]
  have hs : ContMDiffAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel)) ∞
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (s q)) x :=
    contMDiffAt_collarVectorField τ W hτ i p
  set f : W.carrier → BoundingModel := fun q => tangentCoordChange boundingCorners q c q (s q)
  have hf : MDifferentiableAt boundingCorners 𝓘(ℝ, BoundingModel) f x := by
    have hs' := (Bundle.Trivialization.contMDiffAt_section_iff
      (IB := boundingCorners) (n := ∞) (s := s)
      (trivializationAt BoundingModel (TangentSpace boundingCorners) c)
      (x₀ := x) (by rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source boundingCorners]
                    exact hx)).1 hs
    refine (hs'.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)).mdifferentiableAt (by
        simp)
    rfl
  have hsf : ∀ᶠ q in 𝓝 x, s q = tangentCoordChange boundingCorners c q q (f q) := by
    filter_upwards [extChartAt_source_mem_nhds' hx] with q hq
    exact ((tangentCoordChange_comp ⟨⟨mem_extChartAt_source q, hq⟩, mem_extChartAt_source q⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source q))).symm
  have e1 := cov_apply_coordinates cov hx hf hsf (hs.mdifferentiableAt (by simp)) w
  have e2 := cov_apply_coordinates cov' hx hf hsf (hs.mdifferentiableAt (by simp)) w
  have hz : ∀ ε' : ℝ, ∀ p' : EuclideanHalfSpace 1 × M, p'.1.1 0 < ε' →
      s (W.collar p') = mfderiv boundingCorners boundingCorners W.collar p' (collarFrame τ p' i) :=
    fun _ p' _ => collarVectorField_collar τ W i p'
  have z1 : cov s x = 0 := h₁ i s (hz ε₁) p (lt_of_lt_of_le hp (min_le_left _ _))
  have z2 : cov' s x = 0 := h₂ i s (hz ε₂) p (lt_of_lt_of_le hp (min_le_right _ _))
  rw [z1] at e1
  rw [z2] at e2
  exact add_left_cancel (e2.symm.trans e1)

end Manifold

end
