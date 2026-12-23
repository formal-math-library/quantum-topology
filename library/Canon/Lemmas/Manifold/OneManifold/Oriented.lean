import Canon.Lemmas.Manifold.IntegralCurve.Compact
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Orientation.Circle
import Canon.Surface.Torus
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Compact connected oriented one-dimensional manifolds are circles

Every compact connected Hausdorff oriented smooth manifold of dimension one, without boundary, is
diffeomorphic to the unit circle by a diffeomorphism which carries the counterclockwise
orientation of the circle to the given orientation.

The proof integrates a positive vector field, in three steps.

**Vector fields.**  Let `v` be a smooth vector field that vanishes nowhere on a compact connected
Hausdorff manifold `M` of dimension one.  The flow of `v` wraps the line around `M`: an integral
curve `γ` of `v` is an open map, hence onto, and cannot be injective because the line is not
compact.  So `γ` has a least period `T`, and `γ` induces a diffeomorphism from the circle
`ℝ / T ℤ` onto `M`.

**Positive vector fields.**  An oriented manifold of dimension one carries a smooth vector field
which is positive at every point: at each point `x` the vector `v x` is a basis of the tangent
line whose orientation is the given one.  The field is obtained by gluing, with a partition of
unity, the coordinate vector fields of the preferred charts (with the sign for which they are
positive); this works because the positive vectors of an oriented line form a convex set.

**Orientation.**  The diffeomorphism from the circle induced by the flow of a positive vector
field sends the counterclockwise velocity to a positive multiple of the field.

## Main results

* `Manifold.isOpenMap_of_isMIntegralCurve`, `Manifold.surjective_of_isMIntegralCurve`,
  `Manifold.not_injective_of_isMIntegralCurve`: the three properties of `γ` above;
* `Manifold.exists_diffeomorph_circle_of_vectorField`: there are a diffeomorphism `φ` from the
  unit circle onto `M` and a speed `c > 0` such that `t ↦ φ (exp (i c t))` is an integral curve
  of `v`;
* `Manifold.exists_basis_orientation_eq`: every orientation of a line is the orientation of a
  basis vector;
* `Manifold.convex_setOf_basis_orientation_eq`: the positive vectors of an oriented line form a
  convex set;
* `Manifold.Orientation.exists_contMDiff_positive_vectorField`: existence of a smooth positive
  vector field;
* `Manifold.mfderiv_circleExpVelocity_of_isMIntegralCurve`: if `t ↦ φ (exp (i c t))` is an
  integral curve of `v`, the differential of `φ` sends the velocity of `t ↦ exp (i t)` to
  `c⁻¹ • v`;
* `Manifold.exists_diffeomorph_circle_preserves`: the classification.
-/

open scoped Manifold Topology ContDiff Real
open Module Set Function Bundle

noncomputable section

namespace Manifold

section VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {γ : ℝ → M} {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- An injective linear map between real vector spaces of the same finite dimension is
bijective. -/
theorem bijective_of_injective_of_finrank_eq {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (h : finrank ℝ V = finrank ℝ W) {A : V →L[ℝ] W}
    (hA : Injective A) : Bijective A :=
  ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) h).1 hA⟩

/-- A linear map from the line to a one-dimensional space which does not vanish at `1` is
bijective. -/
theorem bijective_of_apply_one_ne_zero (hE : finrank ℝ E = 1) (A : ℝ →L[ℝ] E) (hA : A 1 ≠ 0) :
    Bijective A := by
  refine bijective_of_injective_of_finrank_eq (by rw [hE, finrank_self]) ?_
  rw [injective_iff_map_eq_zero]
  intro s hs
  have h : A s = s • A 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [h, smul_eq_zero] at hs
  exact hs.resolve_right hA

/-- On a one-dimensional manifold, an integral curve of a nowhere vanishing `C¹` vector field is
an open map. -/
theorem isOpenMap_of_isMIntegralCurve (hE : finrank ℝ E = 1) (hγ : IsMIntegralCurve γ v)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hv0 : ∀ x, v x ≠ 0) : IsOpenMap γ := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ := by
    have h := contMDiff_of_isMIntegralCurve (n := 1) hγ (by exact_mod_cast hv)
    exact_mod_cast h
  refine isOpenMap_of_bijective_mfderiv hsm fun t => ?_
  have h1 := mfderiv_apply_one_of_isMIntegralCurve hγ t
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0 := fun h => hv0 (γ t) (h1.symm.trans h)
  exact bijective_of_apply_one_ne_zero hE (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) h2

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- On a compact connected one-dimensional manifold, an integral curve of a nowhere vanishing
`C¹` vector field is onto. -/
theorem surjective_of_isMIntegralCurve (hE : finrank ℝ E = 1) (hγ : IsMIntegralCurve γ v)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hv0 : ∀ x, v x ≠ 0) : Surjective γ := by
  have hopen := isOpenMap_of_isMIntegralCurve hE hγ hv hv0
  have hclosed : IsClosed (range γ) := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    obtain ⟨β, hβ0, hβ⟩ := exists_isMIntegralCurve_of_compactSpace hv y
    have hβopen := isOpenMap_of_isMIntegralCurve hE hβ hv hv0
    have hU : range β ∈ 𝓝 y := by
      rw [← hβ0]
      exact hβopen.range_mem_nhds 0
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 hy _ hU
    obtain ⟨s, rfl⟩ := hz1
    obtain ⟨t, ht⟩ := hz2
    have heq : β ∘ (· + s) = γ ∘ (· + t) :=
      isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv (hβ.comp_add s)
        (hγ.comp_add t) (by simp [ht])
    have h := congrFun heq (-s)
    simp only [comp_apply, neg_add_cancel] at h
    exact ⟨-s + t, by rw [← h, hβ0]⟩
  have hclopen : IsClopen (range γ) := ⟨hclosed, hopen.isOpen_range⟩
  exact range_eq_univ.1 (hclopen.eq_univ (range_nonempty γ))

/-- On a compact connected one-dimensional manifold, an integral curve of a nowhere vanishing
`C¹` vector field is not injective. -/
theorem not_injective_of_isMIntegralCurve (hE : finrank ℝ E = 1) (hγ : IsMIntegralCurve γ v)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hv0 : ∀ x, v x ≠ 0) : ¬ Injective γ := by
  intro hinj
  have hsurj := surjective_of_isMIntegralCurve hE hγ hv hv0
  have hopen := isOpenMap_of_isMIntegralCurve hE hγ hv hv0
  let e : ℝ ≃ₜ M :=
    (Equiv.ofBijective γ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hγ.continuous hopen
  have hc : CompactSpace ℝ := e.symm.compactSpace
  exact not_compactSpace_iff.2 inferInstance hc

/-- **Compact connected one-dimensional manifolds with a nowhere vanishing vector field are
circles.**  For a smooth nowhere vanishing vector field `v` on a compact connected Hausdorff
manifold `M` of dimension one, there are a diffeomorphism `φ` from the unit circle onto `M` and a
speed `c > 0` such that the curve `t ↦ φ (exp (i c t))` is an integral curve of `v`. -/
theorem exists_diffeomorph_circle_of_vectorField [IsManifold 𝓘(ℝ, E) ∞ M]
    (hE : finrank ℝ E = 1)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hv0 : ∀ x, v x ≠ 0) :
    ∃ (φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓘(ℝ, E)⟯ M) (c : ℝ), 0 < c ∧
      IsMIntegralCurve (fun t => φ (Circle.exp (c * t))) v := by
  have hv1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)) := hv.of_le (by simp)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨γ, -, hγ⟩ := exists_isMIntegralCurve_of_compactSpace hv1 x₀
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ := contMDiff_of_isMIntegralCurve (n := ⊤) hγ hv
  have hsurj := surjective_of_isMIntegralCurve hE hγ hv1 hv0
  have hninj := not_injective_of_isMIntegralCurve hE hγ hv1 hv0
  obtain ⟨T, hT, hper⟩ := exists_pos_forall_eq_iff_of_isMIntegralCurve hγ hv1 (hv0 _) hninj
  -- the curve run at the speed for which the period is `2π`
  set a : ℝ := T / (2 * π) with ha
  have ha0 : 0 < a := by positivity
  have hT' : T = a * (2 * π) := by
    rw [ha]
    field_simp
  set γ' : ℝ → M := γ ∘ (· * a) with hγ'
  have hγ'int : IsMIntegralCurve γ' (a • v) := hγ.comp_mul a
  have hγ'sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ' :=
    hsm.comp (contDiff_id.mul contDiff_const).contMDiff
  have hγ'per : Periodic γ' (2 * π) := by
    intro t
    rw [hγ', comp_apply, comp_apply, hper]
    exact ⟨1, by rw [hT']; push_cast; ring⟩
  have hγ'inj : ∀ s t, γ' s = γ' t → ∃ k : ℤ, s - t = k * (2 * π) := by
    intro s t h
    obtain ⟨k, hk⟩ := (hper _ _).1 h
    refine ⟨k, ?_⟩
    have h1 : (s - t) * a = (k * (2 * π)) * a := by
      rw [hT'] at hk
      linarith
    exact mul_right_cancel₀ ha0.ne' h1
  have hγ'd : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ' t ≠ 0 := by
    intro t h0
    have h1 := mfderiv_apply_one_of_isMIntegralCurve hγ'int t
    rw [h0] at h1
    exact smul_ne_zero ha0.ne' (hv0 (γ' t)) h1.symm
  -- the induced map of the circle
  set φ := circleDescent γ' with hφ
  have hφsm : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ φ := contMDiff_circleDescent hγ'sm hγ'per
  have hφexp : φ ∘ Circle.exp = γ' := funext (circleDescent_exp hγ'per)
  have hφinj : Injective φ := injective_circleDescent hγ'inj
  have hφsurj : Surjective φ := by
    intro x
    obtain ⟨t, rfl⟩ := hsurj x
    exact ⟨Circle.exp (t / a), by
      rw [hφ, circleDescent_exp hγ'per, hγ', comp_apply, div_mul_cancel₀ _ ha0.ne']⟩
  have hφd : ∀ z, Bijective (mfderiv (𝓡 1) 𝓘(ℝ, E) φ z) := by
    intro z
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨Complex.arg z, Circle.exp_arg z⟩
    have hmd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E) φ (Circle.exp t) :=
      (hφsm _).mdifferentiableAt (by simp)
    have hi := injective_mfderiv_of_comp_circleExp hmd (by rw [hφexp]; exact hγ'd t)
    have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = finrank ℝ E := by
      rw [hE, finrank_euclideanSpace_fin]
    exact bijective_of_injective_of_finrank_eq (V := EuclideanSpace ℝ (Fin 1)) (W := E) hfin hi
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_bijective_mfderiv (by simp) hφsm ⟨hφinj, hφsurj⟩ hφd
  refine ⟨Φ, 1 / a, by positivity, ?_⟩
  have hcurve : (fun t => Φ (Circle.exp (1 / a * t))) = γ := by
    funext t
    rw [hΦ, hφ, circleDescent_exp hγ'per, hγ', comp_apply]
    congr 1
    field_simp
  rw [hcurve]
  exact hγ

end VectorField

section PositiveField

section Line

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every orientation of a real line is the orientation of a basis vector.  The index type of
the orientation is `Fin m` with `m = 1`. -/
theorem exists_basis_orientation_eq {m : ℕ} (hm : m = 1) (hV : finrank ℝ V = 1)
    (x : _root_.Orientation ℝ V (Fin m)) :
    ∃ b : Basis (Fin 1) ℝ V, x = (b.reindex (finCongr hm.symm)).orientation := by
  subst hm
  have hfin : Module.Finite ℝ V := Module.finite_of_finrank_pos (by rw [hV]; exact one_pos)
  refine ⟨(finBasisOfFinrankEq ℝ V hV).adjustToOrientation x, ?_⟩
  simp

/-- The positive vectors of an oriented real line form a convex set: a vector is positive when
it is a basis of the line with the given orientation. -/
theorem convex_setOf_basis_orientation_eq {m : ℕ} (hm : m = 1)
    (x : _root_.Orientation ℝ V (Fin m)) :
    Convex ℝ {w : V | ∃ b : Basis (Fin 1) ℝ V, b 0 = w ∧
      x = (b.reindex (finCongr hm.symm)).orientation} := by
  subst hm
  rintro w₁ ⟨b₁, rfl, h₁⟩ w₂ ⟨b₂, rfl, h₂⟩ α β hα hβ hαβ
  simp only [finCongr_refl, Basis.reindex_refl] at h₁ h₂
  simp only [finCongr_refl, Basis.reindex_refl, mem_ofPred_eq]
  have hdet : 0 < b₁.det b₂ := (b₁.orientation_eq_iff_det_pos b₂).1 (h₁.symm.trans h₂)
  set c := b₁.repr (b₂ 0) 0 with hc
  have hb₂ : b₂ 0 = c • b₁ 0 := by
    have h := b₁.sum_repr (b₂ 0)
    rw [Fin.sum_univ_one] at h
    exact h.symm
  have hcdet : b₁.det b₂ = c := basis_det_fin_one b₁ c _ hb₂
  have hcpos : 0 < c := hcdet ▸ hdet
  have hpos : 0 < α + β * c := by
    rcases hα.eq_or_lt with h | h
    · have hβ1 : β = 1 := by linarith
      rw [← h, hβ1]
      linarith
    · have := mul_nonneg hβ hcpos.le
      linarith
  have hw : α • b₁ 0 + β • b₂ 0 = (α + β * c) • b₁ 0 := by
    rw [hb₂, smul_smul, add_smul]
  have hb' : (b₁.unitsSMul fun _ => Units.mk0 (α + β * c) hpos.ne') 0 = (α + β * c) • b₁ 0 := by
    rw [Basis.unitsSMul_apply]
    rfl
  refine ⟨b₁.unitsSMul fun _ => Units.mk0 (α + β * c) hpos.ne', hb'.trans hw.symm, ?_⟩
  rw [h₁]
  refine (b₁.orientation_eq_iff_det_pos _).2 ?_
  rw [basis_det_fin_one b₁ (α + β * c) _ hb']
  exact hpos

end Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Near a point `x₀` of an oriented one-dimensional manifold, the coordinate vector field of
the preferred chart at `x₀` which is positive at `x₀` is smooth and positive. -/
theorem Orientation.exists_local_positive_vectorField (hE : finrank ℝ E = 1)
    (o : Orientation I M) (x₀ : M) :
    ∃ U ∈ 𝓝 x₀, ∃ s : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle I M)) U ∧
      ∀ y ∈ U, ∃ b : Basis (Fin 1) ℝ (TangentSpace I y), b 0 = s y ∧
        o.toFun y = (b.reindex (finCongr hE.symm)).orientation := by
  have hV : finrank ℝ (TangentSpace I x₀) = 1 := hE
  obtain ⟨b₀, hb₀⟩ := exists_basis_orientation_eq hE hV (o.toFun x₀)
  set e := trivializationAt E (TangentSpace I) x₀ with he
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : E, w₀ = b₀ 0 := ⟨b₀ 0, rfl⟩
  let s : (y : M) → TangentSpace I y := fun y => tangentCoordChange I x₀ y y w₀
  have hinv : ∀ y ∈ (chartAt H x₀).source,
      tangentCoordChange I y x₀ y (tangentCoordChange I x₀ y y w₀) = w₀ := by
    intro y hy
    have h : y ∈ (extChartAt I x₀).source ∩ (extChartAt I y).source ∩
        (extChartAt I x₀).source := by
      simp only [extChartAt_source]
      exact ⟨⟨hy, mem_chart_source H y⟩, hy⟩
    exact (tangentCoordChange_comp (I := I) (v := w₀) h).trans
      (tangentCoordChange_self (by rwa [extChartAt_source]))
  have hsm : ContMDiffOn I I.tangent ∞ (fun y => (⟨y, s y⟩ : TangentBundle I M)) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff]
    have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ (fun _ : M => w₀) e.baseSet := contMDiffOn_const
    exact hc.congr fun y hy => hinv y hy
  have hN := o.locally_const x₀
  refine ⟨e.baseSet ∩ {y | ∃ A : TangentSpace I y ≃ₗ[ℝ] TangentSpace I x₀,
      (∀ v, A v = tangentCoordChange I y x₀ y v) ∧
        _root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun y) = o.toFun x₀},
    Filter.inter_mem (e.open_baseSet.mem_nhds (mem_chart_source H x₀)) hN, s,
    hsm.mono inter_subset_left, ?_⟩
  rintro y ⟨hy, A, hA, hAo⟩
  refine ⟨b₀.map A.symm, ?_, ?_⟩
  · rw [Basis.map_apply, LinearEquiv.symm_apply_eq, hA, ← hw₀]
    exact (hinv y hy).symm
  · have h1 : o.toFun y = _root_.Orientation.map (Fin (finrank ℝ E)) A.symm (o.toFun x₀) := by
      rw [← hAo, ← _root_.Orientation.map_symm]
      exact ((_root_.Orientation.map (Fin (finrank ℝ E)) A).symm_apply_apply _).symm
    rw [h1, hb₀, ← Basis.orientation_map]
    congr 1

/-- **Positive vector fields.**  An oriented manifold of dimension one (Hausdorff and
`σ`-compact) carries a smooth vector field which at every point is a basis of the tangent line
with the given orientation. -/
theorem Orientation.exists_contMDiff_positive_vectorField [FiniteDimensional ℝ E]
    [SigmaCompactSpace M] [T2Space M]
    (hE : finrank ℝ E = 1) (o : Orientation I M) :
    ∃ v : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)) ∧
      ∀ x, ∃ b : Basis (Fin 1) ℝ (TangentSpace I x), b 0 = v x ∧
        o.toFun x = (b.reindex (finCongr hE.symm)).orientation := by
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (n := ⊤)
    (TangentSpace I (M := M))
    (fun x => {w : TangentSpace I x | ∃ b : Basis (Fin 1) ℝ (TangentSpace I x), b 0 = w ∧
      o.toFun x = (b.reindex (finCongr hE.symm)).orientation})
    (fun x => convex_setOf_basis_orientation_eq hE (o.toFun x))
    (fun x₀ => o.exists_local_positive_vectorField hE x₀)
  exact ⟨s, s.contMDiff, hs⟩

end PositiveField

section Oriented

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- If `t ↦ φ (exp (i c t))` is an integral curve of the vector field `v`, for a differentiable
map `φ` of the circle and a speed `c ≠ 0`, then the differential of `φ` sends the velocity of
`t ↦ exp (i t)` to `c⁻¹ • v`.  The vectors are read in the model vector spaces. -/
theorem mfderiv_circleExpVelocity_of_isMIntegralCurve {φ : Circle → M} {c : ℝ} (hc : c ≠ 0)
    (hφ : MDifferentiable (𝓡 1) 𝓘(ℝ, E) φ)
    (hint : IsMIntegralCurve (fun t => φ (Circle.exp (c * t))) v) (t : ℝ) :
    (mfderiv (𝓡 1) 𝓘(ℝ, E) φ (Circle.exp (c * t)) (circleExpVelocity (c * t)) : E) =
      c⁻¹ • (v (φ (Circle.exp (c * t))) : E) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => c * u) t
      (ContinuousLinearMap.toSpanSingleton ℝ c) := by
    have h : HasDerivAt (fun u : ℝ => c * u) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact h.hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (c * t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (c * t)) :=
    (mdifferentiableAt_circleExp _).hasMFDerivAt
  have h3 : HasMFDerivAt (𝓡 1) 𝓘(ℝ, E) φ (Circle.exp (c * t))
      (mfderiv (𝓡 1) 𝓘(ℝ, E) φ (Circle.exp (c * t))) := (hφ _).hasMFDerivAt
  have h4 := (h3.comp t (h2.comp t h1)).mfderiv
  have h5 := mfderiv_apply_one_of_isMIntegralCurve hint t
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin 1) →L[ℝ] E,
      A = mfderiv (𝓡 1) 𝓘(ℝ, E) φ (Circle.exp (c * t)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1),
      B = mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (c * t) := ⟨_, rfl⟩
  have h6 : A (B (ContinuousLinearMap.toSpanSingleton ℝ c (1 : ℝ))) =
      (v (φ (Circle.exp (c * t))) : E) := by
    rw [hA, hB]
    have h7 : (fun t => φ (Circle.exp (c * t))) = φ ∘ Circle.exp ∘ fun u : ℝ => c * u := rfl
    rw [h7, h4] at h5
    exact h5
  have h8 : B (ContinuousLinearMap.toSpanSingleton ℝ c (1 : ℝ)) =
      c • circleExpVelocity (c * t) := by
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, hB]
    exact mfderiv_circleExp_apply (c * t) c
  rw [h8, map_smul] at h6
  have h9 : (c⁻¹ : ℝ) • (c • A (circleExpVelocity (c * t))) = A (circleExpVelocity (c * t)) := by
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h10 : A (circleExpVelocity (c * t)) = c⁻¹ • (v (φ (Circle.exp (c * t))) : E) := by
    rw [← h9]
    exact congrArg (fun w : E => c⁻¹ • w) h6
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] E => L (circleExpVelocity (c * t)))
    hA.symm).trans h10

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M]

/-- **Classification of compact connected oriented one-dimensional manifolds.**  A compact
connected Hausdorff oriented smooth manifold of dimension one, without boundary, is diffeomorphic
to the unit circle by a diffeomorphism which carries the counterclockwise orientation of the
circle to the given orientation. -/
theorem exists_diffeomorph_circle_preserves (hE : finrank ℝ E = 1)
    (o : Orientation 𝓘(ℝ, E) M) :
    ∃ φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓘(ℝ, E)⟯ M, Surface.circleOrientation.Preserves o φ := by
  obtain ⟨v, hv, hpos⟩ := o.exists_contMDiff_positive_vectorField hE
  have hv0 : ∀ x, v x ≠ 0 := by
    intro x
    obtain ⟨b, hb, -⟩ := hpos x
    rw [← hb]
    exact b.ne_zero 0
  obtain ⟨φ, c, hc, hint⟩ := exists_diffeomorph_circle_of_vectorField hE hv hv0
  refine ⟨φ, fun z => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp (c * t) = z := by
    obtain ⟨s, hs⟩ := Circle.exp_surjective z
    exact ⟨s / c, by rw [mul_div_cancel₀ _ hc.ne', hs]⟩
  obtain ⟨b, hb, hbo⟩ := hpos (φ (Circle.exp (c * t)))
  have hφ : MDifferentiable (𝓡 1) 𝓘(ℝ, E) φ := φ.contMDiff.mdifferentiable (by simp)
  have hK := mfderiv_circleExpVelocity_of_isMIntegralCurve hc.ne' hφ hint t
  refine Orientation.preservesAt_of_basis_det_pos
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) hE
    (Surface.circleFrame (Circle.exp (c * t))) b rfl hbo ?_
  have hdet : (b.det fun i => mfderiv (𝓡 1) 𝓘(ℝ, E) φ (Circle.exp (c * t))
      (Surface.circleFrame (Circle.exp (c * t)) i)) = c⁻¹ := by
    refine basis_det_fin_one b c⁻¹ _ ?_
    have h1 : (Surface.circleFrame (Circle.exp (c * t)) 0 : EuclideanSpace ℝ (Fin 1)) =
        circleExpVelocity (c * t) :=
      (Surface.circleFrame_apply _ 0).trans
        ((Surface.circleTangent_exp (c * t)).trans (one_smul ℝ _))
    have h2 : (mfderiv (𝓡 1) 𝓘(ℝ, E) φ (Circle.exp (c * t))
        (Surface.circleFrame (Circle.exp (c * t)) 0) : E) =
        mfderiv (𝓡 1) 𝓘(ℝ, E) φ (Circle.exp (c * t)) (circleExpVelocity (c * t)) :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 1) =>
        (mfderiv (𝓡 1) 𝓘(ℝ, E) φ (Circle.exp (c * t)) w : E)) h1
    exact h2.trans (hK.trans (congrArg (fun w : E => c⁻¹ • w) hb.symm))
  rw [hdet]
  exact inv_pos.2 hc

end Oriented

end Manifold
