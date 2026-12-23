/-
Orientability of a smooth manifold as the reduction of the structure group of its tangent bundle
from `O(n)` to `SO(n)`.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Frames
import Canon.Lemmas.Manifold.Orientation.Sign
import Mathlib.Geometry.Manifold.VectorBundle.FiberwiseLinear

/-!
# Orientability and the structure group of the tangent bundle

A Riemannian metric reduces the structure group of the tangent bundle of a smooth manifold of
dimension `n` to `O(n)`: the local trivialisations that are isometric on the fibres have their
transition functions there.  The manifold is orientable if and only if it is covered by such
trivialisations whose transition functions lie in `SO(n)`.

## Main results

* `Manifold.isOrientable_iff_exists_specialOrthogonal`: this equivalence, for every metric.
-/

open Module Set Filter Bundle InnerProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- A local trivialisation followed by linear automorphisms of the fibre that depend continuously
on the point is a local trivialisation. -/
theorem exists_trivialization_comp {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
    (t : Trivialization F (π F V)) (φ : B → F ≃L[ℝ] F)
    (hφ : ContinuousOn (fun x => φ x : B → F →L[ℝ] F) t.baseSet)
    (hφ' : ContinuousOn (fun x => (φ x).symm : B → F →L[ℝ] F) t.baseSet) :
    ∃ e : Trivialization F (π F V), e.baseSet = t.baseSet ∧
      ∀ p : TotalSpace F V, (e p).2 = φ (t p).1 (t p).2 := by
  refine ⟨{ toOpenPartialHomeomorph := t.toOpenPartialHomeomorph.trans
              (FiberwiseLinear.openPartialHomeomorph φ t.open_baseSet hφ hφ')
            baseSet := t.baseSet
            open_baseSet := t.open_baseSet
            source_eq := ?_
            target_eq := ?_
            proj_toFun := ?_ }, rfl, fun p => rfl⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine (inter_eq_left.2 fun p hp => ?_).trans t.source_eq
    exact ⟨(t.mem_target.1 (t.map_source hp)), mem_univ _⟩
  · rw [OpenPartialHomeomorph.trans_target]
    refine inter_eq_left.2 fun p hp => ?_
    exact t.mem_target.2 hp.1
  · intro p hp
    exact t.coe_fst hp.1

variable {n : ℕ}

/-- A scalar product in the coordinates of an orthonormal basis. -/
theorem apply_eq_sum_repr_mul_repr {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (G : V →L[ℝ] V →L[ℝ] ℝ) (B : Basis (Fin n) ℝ V)
    (hB : ∀ i j, G (B i) (B j) = if i = j then 1 else 0) (v w : V) :
    G v w = ∑ i, B.repr v i * B.repr w i := by
  conv_lhs => rw [← B.sum_repr v, ← B.sum_repr w]
  simp only [map_sum, map_smul, sum_apply, smul_apply, hB, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The matrix of the change between two orthonormal bases of the same orientation lies in
`SO(n)`. -/
theorem toMatrix_mem_specialOrthogonalGroup {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (G : V →L[ℝ] V →L[ℝ] ℝ) (B B' : Basis (Fin n) ℝ V)
    (hB : ∀ i j, G (B i) (B j) = if i = j then 1 else 0)
    (hB' : ∀ i j, G (B' i) (B' j) = if i = j then 1 else 0)
    (hor : B'.orientation = B.orientation) :
    B'.toMatrix B ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have h1 : (B'.toMatrix B).transpose * B'.toMatrix B = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply, ← hB j k, apply_eq_sum_repr_mul_repr G B' hB']
    rfl
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff' _ _).2 h1, ?_⟩
  have h2 : (B'.toMatrix B).det * (B'.toMatrix B).det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det h1
  have h3 : 0 < (B'.toMatrix B).det := (Basis.orientation_eq_iff_det_pos B' B).1 hor
  nlinarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- Over the domain of a chart of an oriented Riemannian manifold there is an isometric local
trivialisation of the tangent bundle that takes the orientation to the standard one. -/
theorem Orientation.exists_isometric_trivialization [NeZero n] (o : Orientation (𝓡 n) M) (c : M) :
    ∃ e : Trivialization (EuclideanSpace ℝ (Fin n))
        (π (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _)),
      c ∈ e.baseSet ∧ ∀ x ∈ e.baseSet, ∃ B : Basis (Fin n) ℝ (TangentSpace (𝓡 n) x),
        (∀ v : TangentSpace (𝓡 n) x, ∀ i, (e ⟨x, v⟩).2 i = B.repr v i) ∧
        (∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) ∧
        (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x := by
  classical
  set t := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) c
  have hb : t.baseSet = (extChartAt (𝓡 n) c).source := by rw [extChartAt_source]; rfl
  let P : M → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun x =>
    positiveFrameInChart g o c (extChartAt (𝓡 n) c x)
  have hP : ∀ x ∈ t.baseSet, (P x).IsInvertible := fun x hx =>
    isInvertible_positiveFrameInChart ((extChartAt (𝓡 n) c).map_source (hb ▸ hx))
  have hPc : ContinuousOn P t.baseSet := by
    rw [hb]
    exact (contDiffOn_positiveFrameInChart c).continuousOn.comp (continuousOn_extChartAt c)
      (extChartAt (𝓡 n) c).mapsTo
  let φ : M → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := fun x =>
    if h : (P x).IsInvertible then h.choose.symm else ContinuousLinearEquiv.refl ℝ _
  have hφs : ∀ x ∈ t.baseSet, ((φ x).symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) = P x :=
    fun x hx => by
      simp only [φ, dif_pos (hP x hx), ContinuousLinearEquiv.symm_symm]
      exact (hP x hx).choose_spec
  have hφ : ∀ x ∈ t.baseSet, (φ x : EuclideanSpace ℝ (Fin n) →L[ℝ] _) = (P x).inverse :=
    fun x hx => by
      rw [← hφs x hx, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.symm_symm]
  have hinv : ContinuousOn (fun x => (P x).inverse) t.baseSet := fun x hx => by
    obtain ⟨A, hA⟩ := hP x hx
    have : ContinuousAt ContinuousLinearMap.inverse (P x) := by
      rw [← hA]
      exact (contDiffAt_map_inverse (n := 0) A).continuousAt
    exact this.comp_continuousWithinAt (hPc x hx)
  obtain ⟨e, he, hev⟩ := exists_trivialization_comp t φ (hinv.congr hφ) (hPc.congr hφs)
  refine ⟨e, he ▸ mem_baseSet_trivializationAt _ _ c, fun x hx => ?_⟩
  rw [he] at hx
  obtain ⟨B, hLB, hBo, hBor⟩ := isPosOrthoFrame_positiveFrameMap (g := g) (o := o) (hb ▸ hx)
  refine ⟨B, fun v i => ?_, hBo, hBor⟩
  -- the vector with the coordinates of `v` in the frame
  let w : EuclideanSpace ℝ (Fin n) := ∑ j, B.repr v j • FormCoeff.stdBasis n j
  have hw : positiveFrameMap g o c x w = v := by
    simp only [w, map_sum, map_smul, hLB]
    exact B.sum_repr v
  have h1 : (t ⟨x, v⟩).2 = P x w := by
    have h3 := positiveFrameMap_eq (g := g) (o := o) (hb ▸ hx)
    have h4 : tangentCoordChange (𝓡 n) x c x v = P x w := by
      conv_lhs => rw [← hw, h3]
      exact (tangentCoordChange_comp ⟨⟨hb ▸ hx, mem_extChartAt_source x⟩, hb ▸ hx⟩).trans
        (tangentCoordChange_self (hb ▸ hx))
    exact h4
  have h2 : (t ⟨x, v⟩).1 = x := t.coe_fst' hx
  rw [hev, h1, h2, ← hφs x hx]
  refine (congrArg (fun u : EuclideanSpace ℝ (Fin n) => u i)
    ((φ x).apply_symm_apply w)).trans ?_
  have h5 := (FormCoeff.stdBasis n).repr_sum_self (B.repr v)
  exact congrFun h5 i

/-- A local trivialisation of the tangent bundle that is linear on the fibres, at a point. -/
theorem exists_continuousLinearEquiv_of_isLinear
    (e : Trivialization (EuclideanSpace ℝ (Fin n))
      (π (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _)))
    (he : e.IsLinear ℝ) {x : M} (hx : x ∈ e.baseSet) :
    ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ v : TangentSpace (𝓡 n) x, L v = (e ⟨x, v⟩).2 := by
  let L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := e.linearEquivAt ℝ x hx
  exact ⟨L.toContinuousLinearEquiv, fun v => rfl⟩

/-- The determinants of a local trivialisation of the tangent bundle, read in the preferred charts
at the points, change their signs like the charts. -/
theorem eventually_det_trivialization_mul_pos
    (e : Trivialization (EuclideanSpace ℝ (Fin n))
      (π (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _)))
    {x₀ : M} (hx₀ : x₀ ∈ e.baseSet)
    (L : M → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : ∀ x ∈ e.baseSet, ∀ v : TangentSpace (𝓡 n) x, L x v = (e ⟨x, v⟩).2) :
    ∀ᶠ x in 𝓝 x₀, 0 < (L x : EuclideanSpace ℝ (Fin n) →L[ℝ] _).det *
      (L x₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] _).det * (tangentCoordChange (𝓡 n) x x₀ x).det := by
  set t := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) x₀
  have ht : t.baseSet = (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source := rfl
  have hU : e.baseSet ∩ t.baseSet ∈ 𝓝 x₀ := (e.open_baseSet.inter t.open_baseSet).mem_nhds
    ⟨hx₀, mem_baseSet_trivializationAt _ _ x₀⟩
  -- the trivialisation in the coordinates of the chart at `x₀`
  let C : M → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun x =>
    (L x : EuclideanSpace ℝ (Fin n) →L[ℝ] _).comp (tangentCoordChange (𝓡 n) x₀ x x)
  have hC : ContinuousOn C (e.baseSet ∩ t.baseSet) := by
    refine continuousOn_clm_apply.2 fun v => ?_
    have h1 : ContinuousOn (fun x => (e (t.toOpenPartialHomeomorph.symm (x, v))).2)
        (e.baseSet ∩ t.baseSet) :=
      continuous_snd.comp_continuousOn (e.continuousOn.comp
        (t.toOpenPartialHomeomorph.continuousOn_symm.comp
          (continuous_id.prodMk continuous_const).continuousOn
          fun x hx => t.mem_target.2 hx.2)
        fun x hx => e.mem_source.2 (by
          rw [t.proj_symm_apply (t.mem_target.2 hx.2)]
          exact hx.1))
    exact h1.congr fun x hx => hL x hx.1 (tangentCoordChange (𝓡 n) x₀ x x v)
  have hCdet : ∀ x, (C x).det = (L x : EuclideanSpace ℝ (Fin n) →L[ℝ] _).det *
      (tangentCoordChange (𝓡 n) x₀ x x).det := fun x => LinearMap.det_comp _ _
  have hself : (tangentCoordChange (𝓡 n) x₀ x₀ x₀).det = 1 := by
    have h : tangentCoordChange (𝓡 n) x₀ x₀ x₀ =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
      ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source x₀)
    rw [h]
    exact LinearMap.det_id
  have h0 : (C x₀).det ≠ 0 := by
    rw [hCdet, hself, mul_one]
    exact (LinearEquiv.isUnit_det' (L x₀).toLinearEquiv).ne_zero
  have hcont : ContinuousAt (fun x => (C x).det * (C x₀).det) x₀ :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp (hC.continuousAt hU)).mul
      continuousAt_const
  filter_upwards [hcont.eventually (lt_mem_nhds (mul_self_pos.2 h0)), hU] with x hx hxU
  have h1 : (tangentCoordChange (𝓡 n) x₀ x x).det * (tangentCoordChange (𝓡 n) x x₀ x).det = 1 :=
    det_tangentCoordChange_mul_det (mem_chart_source _ x) (ht ▸ hxU.2)
  rw [hCdet, hCdet x₀, hself, mul_one] at hx
  have h2 : 0 < ((tangentCoordChange (𝓡 n) x x₀ x).det) ^ 2 :=
    sq_pos_of_ne_zero (right_ne_zero_of_mul_eq_one h1)
  have h3 := mul_pos hx h2
  calc (0 : ℝ) < _ := h3
    _ = _ := by linear_combination ((L x : EuclideanSpace ℝ (Fin n) →L[ℝ] _).det *
        (L x₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] _).det *
          (tangentCoordChange (𝓡 n) x x₀ x).det) * h1

/-- **Orientability is the reduction of the structure group from `O(n)` to `SO(n)`.**  Let `M` be a
smooth manifold of dimension `n` with a Riemannian metric `g`.  Then `M` is orientable if and only
if there are local trivialisations of its tangent bundle over a cover of `M` that are isometric on
the fibres and whose transition functions have their values in `SO(n)`. -/
theorem isOrientable_iff_exists_specialOrthogonal :
    IsOrientableB (𝓡 n) M ↔
      ∃ A : Set (Trivialization (EuclideanSpace ℝ (Fin n))
          (π (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _))),
        (∀ x, ∃ e ∈ A, x ∈ e.baseSet) ∧
        (∀ e ∈ A, e.IsLinear ℝ ∧ ∀ x ∈ e.baseSet, ∀ v w : TangentSpace (𝓡 n) x,
          ⟪(e ⟨x, v⟩).2, (e ⟨x, w⟩).2⟫_ℝ = g.inner x v w) ∧
        ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.baseSet ∩ e'.baseSet,
          ∃ Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ v : TangentSpace (𝓡 n) x,
            (e' ⟨x, v⟩).2.ofLp = Q.mulVec (e ⟨x, v⟩).2.ofLp := by
  constructor
  · rintro ⟨o⟩
    rcases eq_or_ne n 0 with rfl | hn
    · -- in dimension zero every local trivialisation will do
      refine ⟨range fun c => trivializationAt (EuclideanSpace ℝ (Fin 0))
        (TangentSpace (𝓡 0) : M → Type _) c, fun x => ⟨_, ⟨x, rfl⟩,
          mem_baseSet_trivializationAt _ _ x⟩, ?_, ?_⟩
      · rintro _ ⟨c, rfl⟩
        refine ⟨inferInstance, fun x _ v w => ?_⟩
        have hv : v = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v 0
        rw [hv, map_zero]
        exact (PiLp.inner_apply _ _).trans (Finset.sum_empty)
      · exact fun e _ e' _ x _ => ⟨1, one_mem _, fun v => Subsingleton.elim _ _⟩
    have : NeZero n := ⟨hn⟩
    refine ⟨{e | ∀ x ∈ e.baseSet, ∃ B : Basis (Fin n) ℝ (TangentSpace (𝓡 n) x),
        (∀ v : TangentSpace (𝓡 n) x, ∀ i, (e ⟨x, v⟩).2 i = B.repr v i) ∧
        (∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) ∧
        (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x},
      fun c => ?_, fun e he => ⟨⟨fun x hx => ?_⟩, fun x hx v w => ?_⟩,
      fun e he e' he' x hx => ?_⟩
    · obtain ⟨e, hc, he⟩ := o.exists_isometric_trivialization g c
      exact ⟨e, he, hc⟩
    · obtain ⟨B, hB, -, -⟩ := he x hx
      exact ⟨fun v w => PiLp.ext fun i => by
          rw [PiLp.add_apply, hB, hB, hB, map_add, Finsupp.add_apply],
        fun c v => PiLp.ext fun i => by
          rw [PiLp.smul_apply, hB, hB, map_smul, Finsupp.smul_apply]⟩
    · obtain ⟨B, hB, hBo, -⟩ := he x hx
      refine Eq.trans ?_ (apply_eq_sum_repr_mul_repr (g.inner x) B hBo v w).symm
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hB, hB, mul_comm]
      rfl
    · obtain ⟨B, hB, hBo, hBor⟩ := he x hx.1
      obtain ⟨B', hB', hBo', hBor'⟩ := he' x hx.2
      refine ⟨B'.toMatrix B, toMatrix_mem_specialOrthogonalGroup (g.inner x) B B' hBo hBo' ?_,
        fun v => ?_⟩
      · have h := hBor'.trans hBor.symm
        rw [Basis.orientation_reindex, Basis.orientation_reindex] at h
        exact (_root_.Orientation.reindex ℝ _ _).injective h
      · rw [funext (hB v), funext (hB' v)]
        exact (Basis.toMatrix_mulVec_repr B B' v).symm
  · rintro ⟨A, hA, hAg, hAQ⟩
    have hL : ∀ e ∈ A, ∀ x : M, ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        x ∈ e.baseSet → ∀ v : TangentSpace (𝓡 n) x, L v = (e ⟨x, v⟩).2 := fun e he x => by
      by_cases hx : x ∈ e.baseSet
      · exact (exists_continuousLinearEquiv_of_isLinear e (hAg e he).1 hx).imp fun L h _ => h
      · exact ⟨ContinuousLinearEquiv.refl ℝ _, fun h => (hx h).elim⟩
    choose e heA hex using hA
    choose L hL using hL
    have key : ∀ x₀ : M, ∀ᶠ x in 𝓝 x₀,
        0 < (L (e x) (heA x) x : EuclideanSpace ℝ (Fin n) →L[ℝ] _).det *
          (L (e x₀) (heA x₀) x₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] _).det *
          (tangentCoordChange (𝓡 n) x x₀ x).det := fun x₀ => by
      filter_upwards [eventually_det_trivialization_mul_pos (e x₀) (hex x₀) (L (e x₀) (heA x₀))
        (hL (e x₀) (heA x₀)), (e x₀).open_baseSet.mem_nhds (hex x₀)] with x hx hxe
      obtain ⟨Q, hQ, hQv⟩ := hAQ (e x) (heA x) (e x₀) (heA x₀) x ⟨hex x, hxe⟩
      have h1 : (L (e x₀) (heA x₀) x : EuclideanSpace ℝ (Fin n) →L[ℝ] _).det =
          (L (e x) (heA x) x : EuclideanSpace ℝ (Fin n) →L[ℝ] _).det := by
        have h2 : (L (e x₀) (heA x₀) x).toLinearMap =
            (Matrix.toLpLin 2 2 Q).comp (L (e x) (heA x) x).toLinearMap :=
          LinearMap.ext fun v => WithLp.ofLp_injective 2 <|
            (congrArg WithLp.ofLp (hL (e x₀) (heA x₀) x hxe v)).trans <| (hQv v).trans <|
              congrArg (fun w => Q.mulVec (WithLp.ofLp w)) (hL (e x) (heA x) x (hex x) v).symm
        have h3 := congrArg LinearMap.det h2
        rwa [LinearMap.det_comp, LinearMap.det_toLpLin,
          (Matrix.mem_specialOrthogonalGroup_iff.1 hQ).2, one_mul] at h3
      rwa [h1] at hx
    obtain ⟨o, -⟩ := Orientation.exists_of_sign (I := 𝓡 n)
      (finBasis ℝ (EuclideanSpace ℝ (Fin n))).orientation _ key
    exact ⟨o⟩

end Manifold
