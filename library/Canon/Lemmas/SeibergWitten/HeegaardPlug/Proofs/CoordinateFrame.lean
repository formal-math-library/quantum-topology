/-
A frame of a closed three-manifold that belongs to given coordinates at some points.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxDeriv
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.RealFrames
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Rotations

/-!
# Frames that belong to coordinates

Positive coordinates at finitely many points of a closed oriented three-manifold belong, near these
points, to one positive frame of the manifold.  The coordinates of a Heegaard plug at the points at
which lines begin or end are positive, because the differential of the time times that of the
one-form is.

## Main results

* `SeibergWitten.HeegaardPlug.Plug.exists_isCoordinateFrame`: the frame for a Heegaard plug.
-/

open Complex Filter HeegaardFloer Manifold Matrix Metric Module Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A field of matrices of positive determinant near a point is one on the whole space that is
constant off a small neighbourhood. -/
private theorem exists_matrixField {A : ℂ × ℝ → Matrix (Fin 3) (Fin 3) ℝ} {U : Set (ℂ × ℝ)}
    (hU : U ∈ 𝓝 0) (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) U) (hd : 0 < (A 0).det) :
    ∃ C : ℂ × ℝ → Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, ContDiff ℝ ∞ fun p => C p i j) ∧
      (∀ p, 0 < (C p).det) ∧ (∀ᶠ p in 𝓝 0, C p = A p) ∧
        ∃ K ⊆ U, IsCompact K ∧ ∀ p ∉ K, C p = 1 := by
  obtain ⟨γ, hγ, hγ0, hγ1, hγd⟩ := FloerAnalysis.Orientation.exists_smoothPath_of_det_pos hd
  have hγp (t : ℝ) : 0 < (γ t).det := by
    by_contra h
    have h1 : Continuous fun t => (γ t).det :=
      (continuous_matrix fun i j => (hγ i j).continuous).matrix_det
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge h1 ⟨t, not_lt.1 h⟩ ⟨0, by simp [hγ0]⟩
    exact hγd s hs
  have hAc : ContinuousAt (fun p => (A p).det) 0 := by
    have h1 : ContinuousAt A 0 := continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      (hA i j).continuousOn.continuousAt hU
    exact (continuous_id.matrix_det.continuousAt (x := A 0)).comp h1
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.eventually_iff.1
    ((show ∀ᶠ p in 𝓝 0, p ∈ U from hU).and (hAc.eventually_const_lt hd))
  let φ : ContDiffBump (0 : ℂ × ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hφ0 (p : ℂ × ℝ) (hp : p ∉ ball (0 : ℂ × ℝ) r) : φ p = 0 :=
    φ.zero_of_le_dist (not_lt.1 hp)
  have hφ (p : ℂ × ℝ) : φ p • p ∈ closedBall (0 : ℂ × ℝ) r := by
    by_cases hp : p ∈ ball (0 : ℂ × ℝ) r
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg φ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg p) φ.le_one).trans (mem_ball_zero_iff.1 hp).le
    · rw [hφ0 p hp, zero_smul]
      exact mem_closedBall_self hr.le
  refine ⟨fun p => A (φ p • p) * (A 0)⁻¹ * γ (φ p), FloerAnalysis.Orientation.contDiff_mul_entries
    (FloerAnalysis.Orientation.contDiff_mul_entries (fun i j => (hA i j).comp_contDiff
      (φ.contDiff.smul contDiff_id) fun p => (hrU (hφ p)).1) fun i j => contDiff_const)
    fun i j => (hγ i j).comp φ.contDiff, fun p => ?_, ?_, closedBall 0 r, fun p hp => (hrU hp).1,
    isCompact_closedBall _ _, fun p hp => ?_⟩
  · rw [det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_pos (mul_pos (hrU (hφ p)).2 (inv_pos.2 hd)) (hγp _)
  · filter_upwards [closedBall_mem_nhds (0 : ℂ × ℝ) (half_pos hr)] with p hp
    rw [φ.one_of_mem_closedBall hp, one_smul, hγ1]
    exact nonsing_inv_mul_cancel_right _ _ hd.ne'.isUnit
  · beta_reduce
    rw [hφ0 p fun h => hp (ball_subset_closedBall h), zero_smul, hγ0, Matrix.mul_one]
    exact mul_nonsing_inv _ hd.ne'.isUnit

section Coordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {f : OpenPartialHomeomorph (ℂ × ℝ) M}

/-- The vectors of the coordinates `f` at `f p` are a positive basis. -/
private def IsPositiveAt (o : Manifold.Orientation (𝓡 3) M) (f : OpenPartialHomeomorph (ℂ × ℝ) M)
    (p : ℂ × ℝ) : Prop :=
  ∃ v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (f p)),
    (∀ k, v k = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (![(1, 0), (I, 0), (0, 1)] k)) ∧
      (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (f p)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The vectors of coordinates are a basis. -/
private theorem exists_basis (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f) {p : ℂ × ℝ}
    (hp : p ∈ f.source) : ∃ v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (f p)),
      ∀ k, v k = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (![(1, 0), (I, 0), (0, 1)] k) := by
  have h1 : LinearIndependent ℝ ![((1 : ℂ), (0 : ℝ)), (I, 0), (0, 1)] := by
    refine Fintype.linearIndependent_iff.2 fun a ha k => ?_
    simp [Fin.sum_univ_three, Prod.ext_iff, Complex.ext_iff] at ha
    fin_cases k
    exacts [ha.1.1, ha.1.2, ha.2]
  have h2 : Fintype.card (Fin 3) = finrank ℝ (ℂ × ℝ) := by simp
  let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (hf.isLocalDiffeomorphAt hp).mfderivToContinuousLinearEquiv (by simp)
  exact ⟨(basisOfLinearIndependentOfCardEqFinrank h1 h2).map L.toLinearEquiv, fun k =>
    congrArg L (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank h1 h2) k)⟩

/-- The matrix of coordinates in a positive frame. -/
private theorem IsPositiveFrame.exists_matrix (he : IsPositiveFrame o e)
    (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f) (h0 : 0 ∈ f.source)
    (ho : ∃ᶠ p in 𝓝 0, IsPositiveAt o f p) : ∃ A : ℂ × ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) f.source) ∧ 0 < (A 0).det ∧
        ∀ p k, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (![(1, 0), (I, 0), (0, 1)] k) =
          ∑ j, A p k j • e j (f p) := by
  let u : Fin 3 → ℂ × ℝ := ![(1, 0), (I, 0), (0, 1)]
  let A (p : ℂ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ := of fun k =>
    (he.isFrame.toBasisAt (mem_univ (f p))).equivFun (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (u k))
  have hAs (k j : Fin 3) : ContDiffOn ℝ ∞ (fun p => A p k j) f.source :=
    contDiffOn_pi.1 (EmbeddedContact.contDiffOn_frame_coeff he.isFrame f.open_source
      hf.contMDiffOn (u k)) j
  have hAd (p : ℂ × ℝ) (v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (f p)))
      (hv : ∀ k, v k = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (u k)) :
      (he.isFrame.toBasisAt (mem_univ (f p))).det v = (A p).det := by
    rw [Basis.det_apply, ← det_transpose]
    refine congrArg det (Matrix.ext fun j k => ?_)
    rw [transpose_apply, Basis.toMatrix_apply, hv]
    rfl
  refine ⟨A, hAs, ?_, fun p k => ?_⟩
  · obtain ⟨v, hv⟩ := exists_basis hf h0
    have h1 : ContinuousAt A 0 := continuousAt_pi.2 fun k => continuousAt_pi.2 fun j =>
      (hAs k j).continuousOn.continuousAt (f.open_source.mem_nhds h0)
    have h2 : ContinuousAt (fun p => (A p).det) 0 :=
      (continuous_id.matrix_det.continuousAt (x := A 0)).comp h1
    refine lt_of_le_of_ne (ge_of_tendsto_of_frequently h2 (ho.mono fun p hp => ?_))
      (ne_of_eq_of_ne (hAd 0 v hv).symm (Basis.isUnit_det _ _).ne_zero).symm
    obtain ⟨w, hw, hwo⟩ := hp
    have h3 := (Basis.orientation_eq_iff_det_pos _ _).1 ((he.orientation (f p)).trans hwo.symm)
    rw [Basis.det_reindex] at h3
    refine (h3.trans_eq ((congrArg _ (funext fun k => ?_)).trans (hAd p w hw))).le
    simp
  · have h1 := (he.isFrame.toBasisAt (mem_univ (f p))).sum_equivFun
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (u k))
    simp only [IsLocalFrameOn.toBasisAt_coe] at h1
    exact h1.symm

/-- A positive frame may be changed near a point until it belongs to positive coordinates there. -/
private theorem IsPositiveFrame.exists_isCoordinateFrame [T2Space M] (he : IsPositiveFrame o e)
    (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f) (h0 : 0 ∈ f.source)
    (ho : ∃ᶠ p in 𝓝 0, IsPositiveAt o f p) {W : Set M} (hW : W ∈ 𝓝 (f 0)) :
    ∃ e', IsPositiveFrame o e' ∧ IsCoordinateFrame f e' ∧
      ∃ K ⊆ W, IsClosed K ∧ ∀ x ∉ K, ∀ k, e' k x = e k x := by
  obtain ⟨A, hAs, hA0, hA⟩ := he.exists_matrix hf h0 ho
  obtain ⟨C, hCs, hCd, hCA, K, hKU, hK, hC1⟩ := exists_matrixField
    (inter_mem (f.open_source.mem_nhds h0) ((f.continuousAt h0).preimage_mem_nhds hW))
    (fun i j => (hAs i j).mono inter_subset_left) hA0
  have hKs : K ⊆ f.source := hKU.trans inter_subset_left
  obtain ⟨F, hF, hFf, hF0⟩ := hf.exists_contMDiff (g := fun p => of.symm (C p - 1))
    (contMDiffOn_iff_contDiffOn.2 (contDiff_pi.2 fun i => contDiff_pi.2 fun j =>
      (hCs i j).sub contDiff_const).contDiffOn) hK hKs fun p hp => sub_eq_zero.2 (hC1 p hp.2)
  let R (x : M) : Matrix (Fin 3) (Fin 3) ℝ := 1 + of (F x)
  have hRs (i j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => R x i j :=
    contMDiff_const.add (contMDiff_pi_space.1 (contMDiff_pi_space.1 hF i) j)
  have hRf (p : ℂ × ℝ) (hp : p ∈ f.source) : R (f p) = C p :=
    (congrArg (fun B => 1 + of B) (hFf p hp)).trans (add_sub_cancel 1 (C p))
  have hR0 (x : M) (hx : x ∉ f '' K) : R x = 1 :=
    (congrArg (fun B => 1 + of B) (hF0 x hx)).trans (add_zero 1)
  have hRd (x : M) : 0 < (R x).det := by
    by_cases hx : x ∈ f '' K
    · obtain ⟨p, hp, rfl⟩ := hx
      exact (hRf p (hKs hp)).symm ▸ hCd p
    · rw [hR0 x hx, det_one]
      exact one_pos
  have he' := isLocalFrameOn_sum_smul he.isFrame hRs fun x => (hRd x).ne'.isUnit
  refine ⟨_, ⟨he', fun x => ?_⟩, ?_, f '' K, image_subset_iff.2 (hKU.trans inter_subset_right),
    (hK.image_of_continuousOn (f.continuousOn.mono hKs)).isClosed, fun x hx k => ?_⟩
  · refine (orientation_eq_of_det_frameMatrix_pos _ he.isFrame he' ?_).trans (he.orientation x)
    rw [frameMatrix_eq_of_forall_eq_sum_smul he.isFrame fun i => rfl]
    exact hRd x
  · filter_upwards [hCA, f.open_source.mem_nhds h0] with p hp hps k
    rw [hRf p hps, hp]
    exact hA p k
  · simp [hR0 x hx, Matrix.one_apply]

/-- Positive coordinates at finitely many points belong to one positive frame. -/
private theorem exists_forall_isCoordinateFrame [T2Space M] {κ : Type*} [Finite κ]
    (he : IsPositiveFrame o e) {f : κ → OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : ∀ i, IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f i)) (h0 : ∀ i, 0 ∈ (f i).source)
    (hinj : Function.Injective fun i => f i 0) (ho : ∀ i, ∃ᶠ p in 𝓝 0, IsPositiveAt o (f i) p) :
    ∃ e', IsPositiveFrame o e' ∧ ∀ i, IsCoordinateFrame (f i) e' := by
  classical
  have := Fintype.ofFinite κ
  suffices h : ∀ s : Finset κ, ∃ e', IsPositiveFrame o e' ∧ ∀ i ∈ s, IsCoordinateFrame (f i) e' by
    obtain ⟨e', he', h⟩ := h Finset.univ
    exact ⟨e', he', fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨e, he, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s hi ih =>
    obtain ⟨e₁, he₁, hs⟩ := ih
    have hW : ((fun j => f j 0) '' s)ᶜ ∈ 𝓝 (f i 0) :=
      (s.finite_toSet.image _).isClosed.isOpen_compl.mem_nhds fun ⟨j, hj, h⟩ => hi (hinj h ▸ hj)
    obtain ⟨e₂, he₂, hi₂, K, hKW, hK, h₂⟩ := he₁.exists_isCoordinateFrame (hf i) (h0 i) (ho i) hW
    refine ⟨e₂, he₂, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hi₂
    · have h1 : ∀ᶠ p in 𝓝 0, f j p ∈ Kᶜ := ((f j).continuousAt (h0 j)).eventually
        (hK.isOpen_compl.mem_nhds fun h => hKW h ⟨j, hj, rfl⟩)
      filter_upwards [hs j hj, h1] with p hp hpK k
      exact (hp k).trans (h₂ _ hpK k).symm

end Coordinates

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ}
  {β : OpenPartialHomeomorph (ℂ × ℝ) X}

/-- The exterior derivative of a saddle of a one-form. -/
private theorem extDeriv_saddle {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f)
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 3) η) {σ : ℝ}
    (h : ∀ p ∈ f.source, ∀ v : ℂ × ℝ, η (f p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p v) =
      σ * (p.2 * (conj p.1 * v.1).im)) {p : ℂ × ℝ} (hp : p ∈ f.source) (u : ℂ × ℝ) :
    extDeriv (𝓡 3) η (f p) ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p u,
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (0, 1)] = -(σ * (conj p.1 * u.1).im) := by
  set ξ : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f η
  have h1 (v : ℂ × ℝ) : (fun q => ξ q ![v]) =ᶠ[𝓝 p] fun q => σ * (q.2 * (conj q.1 * v.1).im) := by
    filter_upwards [f.open_source.mem_nhds hp] with q hq
    refine Eq.trans (congrArg (η (f q)) (funext fun i => ?_)) (h q hq v)
    rw [Subsingleton.elim i 0]
    rfl
  have h2 : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f q := by
    filter_upwards [f.open_source.mem_nhds hp] with q hq using
      hf.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hq)
  have h3 : DifferentiableAt ℝ ξ p := by
    have h := contDiffWithinAt_formInChart_pullback h2 (hη.contDiffWithinAt (f p))
    rw [formInChart_modelSpace, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ,
      extChartAt_model_space_eq_id] at h
    exact h.differentiableAt (by simp)
  refine Eq.trans ?_ (extDeriv_apply_angle h3 h1 u)
  refine Eq.trans (congrArg (extDeriv (𝓡 3) η (f p)) (funext fun i => ?_))
    (congrArg (fun ζ : (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ => ζ ![u, (0, 1)])
      (extDeriv_pullback_apply h2 (hη.differentiableWithinAt (f p)))).symm
  fin_cases i <;> rfl

/-- The coordinates at a zero of the plug are positive. -/
private theorem Plug.frequently_isPositiveAt (P : Plug o ι a b c μ β)
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f)
    (h0 : 0 ∈ f.source) (hfc : f.target ⊆ core β P.outer) {m σ : ℝ} (hm : m = 1 ∨ m = 2)
    (hσ : σ = 1 ∨ σ = -1)
    (ht : ∀ p ∈ f.source, P.time (f p) = m + σ * (‖p.1‖ ^ 2 - p.2 ^ 2))
    (hη : ∀ p ∈ f.source, ∀ v : ℂ × ℝ, P.form (f p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p v) =
      -σ * (p.2 * (conj p.1 * v.1).im)) : ∃ᶠ p in 𝓝 0, IsPositiveAt o f p := by
  let γ (ε : ℝ) : ℂ × ℝ := (ε, 0)
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous γ := by fun_prop
    exact (h1.tendsto' 0 0 (by simp [γ])).mono_left nhdsWithin_le_nhds
  refine hγ.frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos, hγ.eventually (f.open_source.mem_nhds h0)] with ε hε hs
  obtain ⟨v, hv⟩ := exists_basis hf hs
  refine ⟨v, hv, ?_⟩
  refine ((Basis.orientation_eq_or_eq_neg _ _).resolve_right fun h => ?_).symm
  -- otherwise the basis with the opposite first vector is positive
  let w : Fin 3 → ℝˣ := ![-1, 1, 1]
  have h1 : ((v.unitsSMul w).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (f (γ ε)) := by
    rw [h, Basis.orientation_reindex, Basis.orientation_reindex, Basis.orientation_unitsSMul,
      Module.Ray.units_smul_of_neg _ (by simp [w, Fin.prod_univ_three]), Orientation.reindex_neg]
  have hT (u : ℂ × ℝ) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time (f (γ ε))
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (γ ε) u) = σ * (2 * (ε * u.1.re)) := by
    have h2 : HasFDerivAt (fun q : ℂ × ℝ => m + σ * (‖q.1‖ ^ 2 - q.2 ^ 2))
        (σ • ((2 • innerSL ℝ (γ ε).1) ∘L .fst ℝ ℂ ℝ - (2 * (γ ε).2) • .snd ℝ ℂ ℝ)) (γ ε) := by
      refine (((hasStrictFDerivAt_norm_sq (γ ε).1).hasFDerivAt.comp (γ ε) hasFDerivAt_fst).sub
        ?_).const_mul σ |>.const_add m
      simpa using (hasFDerivAt_snd (p := γ ε) (𝕜 := ℝ)).pow 2
    have h3 : P.time ∘ f =ᶠ[𝓝 (γ ε)] fun q => m + σ * (‖q.1‖ ^ 2 - q.2 ^ 2) := by
      filter_upwards [f.open_source.mem_nhds hs] with q hq using ht q hq
    have h4 : fderiv ℝ (fun q : ℂ × ℝ => m + σ * (‖q.1‖ ^ 2 - q.2 ^ 2)) (γ ε) u =
        σ * (2 * (ε * u.1.re)) := by
      rw [h2.fderiv]
      simp [γ, mul_comm ε]
    exact (mfderiv_comp_apply (γ ε) (P.contMDiff_time.mdifferentiable (by simp) _)
      ((hf.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hs)).mdifferentiableAt
        (by simp)) u).symm.trans
      ((DFunLike.congr_fun (h3.mfderiv_eq.trans mfderiv_eq_fderiv) u).trans h4)
  have hx : ε ^ 2 ∈ Ioo 0 1 := ⟨pow_pos hε.1 2, pow_lt_one₀ hε.1.le hε.2 two_ne_zero⟩
  have htε : P.time (f (γ ε)) ≠ 1 ∧ P.time (f (γ ε)) ≠ 2 := by
    have h2 : P.time (f (γ ε)) = m + σ * ε ^ 2 := by
      rw [ht _ hs]
      simp [γ]
    rw [h2]
    rcases hm with rfl | rfl <;> rcases hσ with rfl | rfl <;> constructor <;> intro h <;>
      linarith [hx.1, hx.2]
  have h2 := P.pos (f (γ ε)) (hfc (f.map_source hs)) (fun i hi => htε.1 ?_)
    (fun i hi => htε.2 ?_) _ h1
  · have h3 := extDeriv_saddle hf P.isSmoothForm hη hs (I, 0)
    have h4 (k : Fin 3) : v.unitsSMul w k = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (γ ε)
        (![(-1, 0), (I, 0), (0, 1)] k) := by
      refine (v.unitsSMul_apply k).trans ((congrArg (w k • ·) (hv k)).trans ?_)
      fin_cases k
      · exact (Units.neg_smul 1 _).trans (((congrArg _ (one_smul ℝˣ _)).trans
          (map_neg _ _).symm).trans (congrArg _ (Prod.ext rfl neg_zero)))
      · exact one_smul _ _
      · exact one_smul _ _
    have h5 (k : Fin 3) := (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time (f (γ ε))) (h4 k)).trans (hT _)
    have h6 := (congrArg₂ (fun x y => extDeriv (𝓡 3) P.form (f (γ ε)) ![x, y])
      (h4 1) (h4 2)).trans h3
    have h7 := h2.trans_eq ((Fin.sum_univ_three _).trans (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· * ·) (h5 0) h6) (congrArg (· * _) (h5 1))) (congrArg (· * _) (h5 2))))
    simp [γ] at h7
    nlinarith [sq_nonneg (σ * ε)]
  · rw [hi, P.time_lower i 0 (P.lower_source i)]
    simp
  · rw [hi, P.time_upper i 0 (P.upper_source i)]
    simp

/-- **The frame of a plug.**  Some positive frame of the manifold belongs to the coordinates of the
plug at all points at which lines begin or end. -/
theorem Plug.exists_isCoordinateFrame {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} (P : Plug o ι a b c μ β)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2))
    (ha : Pairwise (Function.onFun Disjoint (range ∘ a)))
    (hb : Pairwise (Function.onFun Disjoint (range ∘ b))) : ∃ e, IsPositiveFrame o e ∧
      ∀ i, IsCoordinateFrame (P.lower i) e ∧ IsCoordinateFrame (P.upper i) e := by
  have h12 : c.symm '' closedBall 0 1 ⊆ c.symm '' closedBall 0 2 :=
    image_mono (closedBall_subset_closedBall one_le_two)
  have h0 (i j : Fin g) : P.lower i 0 ≠ P.upper j 0 := fun h => by
    have h1 := (P.time_lower i 0 (P.lower_source i)).symm.trans
      ((congrArg P.time h).trans (P.time_upper j 0 (P.upper_source j)))
    norm_num at h1
  have hinj : Function.Injective fun i => Sum.elim P.lower P.upper i 0 := fun i j h => by
    rcases i with i | i <;> rcases j with j | j
    · have h1 : a i 1 ∉ c.symm '' closedBall 0 1 := fun h =>
        (hca i).le_bot ⟨mem_range_self 1, h12 h⟩
      have h2 := (P.tendsto_lower i _ h1).2 (mem_range_self 1)
      rw [show P.lower i 0 = P.lower j 0 from h, P.tendsto_lower j _ h1] at h2
      exact congrArg Sum.inl (by_contra fun hij => (ha hij).le_bot ⟨mem_range_self 1, h2⟩)
    · exact absurd h (h0 i j)
    · exact absurd h.symm (h0 j i)
    · have h1 : b i 1 ∉ c.symm '' closedBall 0 1 := fun h =>
        (hcb i).le_bot ⟨mem_range_self 1, h12 h⟩
      have h2 := (P.tendsto_upper i _ h1).2 (mem_range_self 1)
      rw [show P.upper i 0 = P.upper j 0 from h, P.tendsto_upper j _ h1] at h2
      exact congrArg Sum.inr (by_contra fun hij => (hb hij).le_bot ⟨mem_range_self 1, h2⟩)
  obtain ⟨E⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace o
  obtain ⟨e, he, h⟩ := exists_forall_isCoordinateFrame (e := E.toFun) ⟨E.isFrame, E.positive⟩
    (f := Sum.elim P.lower P.upper) (Sum.forall.2 ⟨P.isSmoothChart_lower, P.isSmoothChart_upper⟩)
    (Sum.forall.2 ⟨P.lower_source, P.upper_source⟩) hinj (Sum.forall.2
      ⟨fun i => P.frequently_isPositiveAt (m := 1) (σ := 1) (P.isSmoothChart_lower i)
        (P.lower_source i) (P.lower_target i) (.inl rfl) (.inl rfl)
        (fun p hp => (P.time_lower i p hp).trans (by ring))
        fun p hp v => (P.form_lower i p hp v).trans (by ring),
      fun i => P.frequently_isPositiveAt (m := 2) (σ := -1) (P.isSmoothChart_upper i)
        (P.upper_source i) (P.upper_target i) (.inr rfl) (.inr rfl)
        (fun p hp => (P.time_upper i p hp).trans (by ring))
        fun p hp v => (P.form_upper i p hp v).trans (by ring)⟩)
  exact ⟨e, he, fun i => ⟨h (.inl i), h (.inr i)⟩⟩

end SeibergWitten.HeegaardPlug
