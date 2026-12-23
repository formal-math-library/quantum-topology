/-
The sign of a homeomorphism between open sets of Euclidean space.
-/
import Canon.Lemmas.OrientedStratified.Isotopy
import Canon.Lemmas.Topology.LocalDegreeFibred

/-!
# The sign of a local homeomorphism

An injective continuous map of an open set of `ℝ^j` has at every point a sign as its local degree,
in every dimension, also for `j ≤ 1`, and this sign is determined by the signs at the points of a
dense set.  The changes between charts with signs are such maps.

## Main results

* `SignedModel.exists_hasLocalDegree`: an injective continuous map has a local degree.
* `SignedModel.HasLocalDegree.of_frequently`: it is that of points nearby.
* `SignedModel.exists_injOn_change`: changes of charts at interior points.
* `SignedModel.mem_degreeGroupoid`: changes of charts of oriented topological manifolds.
-/

open Set Filter Topology

namespace SignedModel

variable {j : ℕ} {σ τ : ℤˣ} {g : (Fin j → ℝ) → Fin j → ℝ} {U : Set (Fin j → ℝ)} {x : Fin j → ℝ}

theorem sign_eq_one_or (σ : ℤˣ) : sign σ = 1 ∨ sign σ = -1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [sign]

/-- A linear isomorphism whose determinant has a given sign, in positive dimension. -/
theorem exists_equiv_det (hj : j ≠ 0) (σ : ℤˣ) :
    ∃ A : (Fin j → ℝ) ≃L[ℝ] (Fin j → ℝ), (A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det = sign σ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  let M : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ :=
    Matrix.diagonal fun i => if i = 0 then sign σ else 1
  have hM : LinearMap.det (Matrix.toLin' M) = sign σ := by
    rw [LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_succ]
    simp
  have h0 : (Matrix.toLin' M).toContinuousLinearMap.det ≠ 0 := by
    rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, hM]
    rcases sign_eq_one_or σ with h | h <;> simp [h]
  exact ⟨(Matrix.toLin' M).toContinuousLinearMap.toContinuousLinearEquivOfDetNeZero h0, hM⟩

/-- An injective continuous map of an open set has a local degree at every point. -/
theorem exists_hasLocalDegree (hU : IsOpen U) (hc : ContinuousOn g U) (hi : InjOn g U)
    (hx : x ∈ U) : ∃ σ, HasLocalDegree σ g x := by
  obtain rfl | rfl | hj : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
  · refine ⟨1, (hasLocalDegree_id x).congr ?_⟩
    exact Eventually.of_forall fun y => Subsingleton.elim _ _
  · -- on the line an injective map increases or decreases
    let L : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
    have hV : IsOpen (L '' U) := L.toHomeomorph.isOpenMap U hU
    have hmaps : MapsTo L.symm (L '' U) U := by rintro _ ⟨y, hy, rfl⟩; simpa using hy
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV (L x) (mem_image_of_mem L hx)
    rw [Real.ball_eq_Ioo] at hb
    let f : ℝ → ℝ := L ∘ g ∘ L.symm
    have hfc : ContinuousOn f (Ioo (L x - ε) (L x + ε)) := L.continuous.comp_continuousOn
      (hc.comp L.symm.continuous.continuousOn fun y hy => hmaps (hb hy))
    have hfi : InjOn f (Ioo (L x - ε) (L x + ε)) := fun a ha b hb' e =>
      L.symm.injective (hi (hmaps (hb ha)) (hmaps (hb hb')) (L.injective e))
    have hn : Ioo (L x - ε) (L x + ε) ∈ 𝓝 (L x) := Ioo_mem_nhds (by linarith) (by linarith)
    rcases hfc.strictMonoOn_of_injOn_Ioo (by linarith) hfi with h | h
    · exact ⟨1, ContinuousLinearEquiv.refl ℝ _, by simp [sign_one, ContinuousLinearMap.det],
        (isOrientationPreservingAt_conj_iff L).1 (h.isOrientationPreservingAt hfc hn)⟩
    · refine ⟨-1, ContinuousLinearEquiv.neg ℝ, ?_, (isOrientationPreservingAt_conj_iff L).1
        ((h.neg.isOrientationPreservingAt hfc.neg hn).congr (Eventually.of_forall fun y => ?_))⟩
      · have h1 : ((ContinuousLinearEquiv.neg ℝ : (Fin 1 → ℝ) ≃L[ℝ] _) :
            (Fin 1 → ℝ) →L[ℝ] Fin 1 → ℝ).det = -1 := by
          rw [ContinuousLinearMap.det, show (((ContinuousLinearEquiv.neg ℝ :
            (Fin 1 → ℝ) ≃L[ℝ] _) : (Fin 1 → ℝ) →L[ℝ] Fin 1 → ℝ) : (Fin 1 → ℝ) →ₗ[ℝ] Fin 1 → ℝ) =
            (-1 : ℝ) • LinearMap.id from LinearMap.ext fun v => by simp, LinearMap.det_smul]
          simp
        simp [h1, sign]
      · simp [f]
  · obtain ⟨A, hA⟩ := exists_equiv_det (show j ≠ 0 by omega) (-1)
    have hs : sign (-1) = -1 := by simp [sign]
    have hA' : LinearMap.det (A.symm.toLinearEquiv : (Fin j → ℝ) →ₗ[ℝ] Fin j → ℝ) < 0 := by
      have h1 := A.toLinearEquiv.det_symm_mul_det
      have h2 : LinearMap.det (A.toLinearEquiv : (Fin j → ℝ) →ₗ[ℝ] Fin j → ℝ) = -1 := hA.trans hs
      rw [h2] at h1
      change LinearMap.det (A.toLinearEquiv.symm : (Fin j → ℝ) →ₗ[ℝ] Fin j → ℝ) < 0
      linarith
    rcases LocalDegree.isOrientationPreservingAt_or_comp_of_det_neg (by simpa using hj) hU hc hi hx
        A.symm hA' with h | h
    · exact ⟨1, ContinuousLinearEquiv.refl ℝ _, by simp [sign_one, ContinuousLinearMap.det], h⟩
    · exact ⟨-1, A, by rw [hA, hs]; norm_num, h⟩

/-- The local degree at a point is that of points arbitrarily close to it. -/
theorem HasLocalDegree.of_frequently (hU : IsOpen U) (hc : ContinuousOn g U) (hi : InjOn g U)
    (hx : x ∈ U) (h : ∃ᶠ y in 𝓝 x, HasLocalDegree σ g y) : HasLocalDegree σ g x := by
  obtain ⟨τ, hτ⟩ := exists_hasLocalDegree hU hc hi hx
  obtain ⟨y, hy, hy', hyU⟩ := (h.and_eventually
    ((hτ.eventually hU hc hi hx).and (hU.mem_nhds hx))).exists
  rwa [hy.unique hy']

section Groupoid

variable {C : Set (Fin j → ℝ)} {T : OpenPartialHomeomorph (SignedModel C) (SignedModel C)}
  {p : SignedModel C}

/-- The points of the model with the sign of `p`, as a map on the interior of `C`. -/
theorem exists_constSign (p : SignedModel C) : ∃ ι : (Fin j → ℝ) → SignedModel C,
    ContinuousOn ι (interior C) ∧ (∀ v ∈ interior C, ((ι v).2 : Fin j → ℝ) = v) ∧
      ∀ q : SignedModel C, q.1 = p.1 → ι q.2 = q := by
  classical
  refine ⟨fun v => if h : v ∈ C then (p.1, ⟨v, h⟩) else p, ?_, fun v hv => ?_, fun q hq => ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have e : (interior C).domRestrict (fun v => if h : v ∈ C then (p.1, ⟨v, h⟩) else p) =
        fun v : interior C => ((p.1, ⟨v, interior_subset v.2⟩) : SignedModel C) :=
      funext fun v => dif_pos (interior_subset v.2)
    rw [e]
    fun_prop
  · simp only [dif_pos (interior_subset hv)]
  · simp only [dif_pos q.2.2, ← hq]

/-- Near an interior point a chart has a continuous inverse on an open set of `ℝ^j`. -/
theorem exists_localInverse {Z : Type*} [TopologicalSpace Z]
    {e : OpenPartialHomeomorph Z (SignedModel C)} {z : Z} (hz : z ∈ e.source)
    (hi : ((e z).2 : Fin j → ℝ) ∈ interior C) : ∃ (U : Set (Fin j → ℝ)) (γ : (Fin j → ℝ) → Z),
      IsOpen U ∧ ((e z).2 : Fin j → ℝ) ∈ U ∧ ContinuousOn γ U ∧
      (∀ v ∈ U, γ v ∈ e.source ∧ ((e (γ v)).2 : Fin j → ℝ) = v) ∧
      ∀ y ∈ e.source, (e y).1 = (e z).1 → γ (e y).2 = y := by
  obtain ⟨ι, hι, hιv, hιq⟩ := exists_constSign (e z)
  refine ⟨interior C ∩ ι ⁻¹' e.target, e.symm ∘ ι, hι.isOpen_inter_preimage isOpen_interior
    e.open_target, ⟨hi, ?_⟩, e.continuousOn_symm.comp (hι.mono inter_subset_left) fun v hv => hv.2,
    fun v hv => ⟨e.map_target hv.2, ?_⟩, fun y hy hyz => ?_⟩
  · rw [mem_preimage, hιq _ rfl]
    exact e.map_source hz
  · rw [Function.comp_apply, e.right_inv hv.2, hιv v hv.1]
  · rw [Function.comp_apply, hιq _ hyz, e.left_inv hy]

theorem eventually_fst_eq {Z : Type*} [TopologicalSpace Z]
    {e : OpenPartialHomeomorph Z (SignedModel C)} {z : Z} (hz : z ∈ e.source) :
    ∀ᶠ y in 𝓝 z, y ∈ e.source ∧ (e y).1 = (e z).1 :=
  (e.open_source.eventually_mem hz).and ((e.continuousAt hz).eventually
    (continuous_fst.continuousAt.eventually ((isOpen_discrete {(e z).1}).eventually_mem rfl)))

/-- Functions on the model that agree near a point of a space agree near its image in a chart. -/
theorem eventuallyEq_of_chart {Z : Type*} [TopologicalSpace Z]
    {e : OpenPartialHomeomorph Z (SignedModel C)} {z : Z} (hz : z ∈ e.source)
    (hi : ((e z).2 : Fin j → ℝ) ∈ interior C) {Y : Type*} {g g' : (Fin j → ℝ) → Y}
    (h : ∀ᶠ y in 𝓝 z, g (e y).2 = g' (e y).2) : g =ᶠ[𝓝 ((e z).2 : Fin j → ℝ)] g' := by
  obtain ⟨U, γ, hU, hzU, hc, hγ, hγe⟩ := exists_localInverse hz hi
  have ht := hc.continuousAt (hU.mem_nhds hzU)
  rw [ContinuousAt, hγe z hz rfl] at ht
  filter_upwards [ht.eventually h, hU.mem_nhds hzU] with v hv hvU
  rwa [(hγ v hvU).2] at hv

/-- Near an interior point the change from one chart to another is an injective continuous map. -/
theorem exists_injOn_change {Z : Type*} [TopologicalSpace Z] {C' : Set (Fin j → ℝ)}
    {e : OpenPartialHomeomorph Z (SignedModel C)} {e' : OpenPartialHomeomorph Z (SignedModel C')}
    {z : Z} (hz : z ∈ e.source) (hz' : z ∈ e'.source) (hi : ((e z).2 : Fin j → ℝ) ∈ interior C) :
    ∃ (U : Set (Fin j → ℝ)) (g : (Fin j → ℝ) → Fin j → ℝ), IsOpen U ∧
      ((e z).2 : Fin j → ℝ) ∈ U ∧ ContinuousOn g U ∧ InjOn g U ∧
      ∀ᶠ y in 𝓝 z, ((e' y).2 : Fin j → ℝ) = g (e y).2 := by
  obtain ⟨U, γ, hU, hzU, hc, hγ, hγe⟩ := exists_localInverse hz hi
  obtain ⟨V, hVe, hV, hzV⟩ := eventually_nhds_iff.1 (eventually_fst_eq hz')
  refine ⟨U ∩ γ ⁻¹' V, fun v => (e' (γ v)).2, hc.isOpen_inter_preimage hU hV, ⟨hzU, ?_⟩, ?_,
    fun v hv w hw h => ?_, ?_⟩
  · rwa [mem_preimage, hγe z hz rfl]
  · exact continuous_subtype_val.comp_continuousOn (continuous_snd.comp_continuousOn
      (e'.continuousOn.comp (hc.mono inter_subset_left) fun v hv => (hVe _ hv.2).1))
  · rw [← (hγ v hv.1).2, ← (hγ w hw.1).2, e'.injOn (hVe _ hv.2).1 (hVe _ hw.2).1
      (Prod.ext ((hVe _ hv.2).2.trans (hVe _ hw.2).2.symm) (Subtype.ext h))]
  · filter_upwards [eventually_fst_eq hz] with y hy
    rw [hγe y hy.1 hy.2]

theorem exists_isExtendedBy (hp : p ∈ T.source) (hi : (p.2 : Fin j → ℝ) ∈ interior C) :
    ∃ (U : Set (Fin j → ℝ)) (g : (Fin j → ℝ) → Fin j → ℝ), IsOpen U ∧ (p.2 : Fin j → ℝ) ∈ U ∧
      ContinuousOn g U ∧ InjOn g U ∧ IsExtendedBy T p g := by
  obtain ⟨U, g, hU, hpU, hc, hg, h⟩ :=
    exists_injOn_change (e := OpenPartialHomeomorph.refl _) (mem_univ p) hp hi
  refine ⟨U, g, hU, hpU, hc, hg, ?_⟩
  filter_upwards [h, eventually_fst_eq hp] with q hq hq'
  exact ⟨hq'.2, hq⟩

/-- At an interior point the extension of a change of signed coordinates is unique near it. -/
theorem IsExtendedBy.eventuallyEq {g g' : (Fin j → ℝ) → Fin j → ℝ}
    {f : SignedModel C → SignedModel C} (hi : (p.2 : Fin j → ℝ) ∈ interior C)
    (h : IsExtendedBy f p g) (h' : IsExtendedBy f p g') : g =ᶠ[𝓝 (p.2 : Fin j → ℝ)] g' :=
  eventuallyEq_of_chart (e := OpenPartialHomeomorph.refl _) (mem_univ p) hi (by
    filter_upwards [h, h'] with q hq hq'
    exact hq.2.symm.trans hq'.2)

/-- The inverse of a change of signed coordinates. -/
theorem IsDegreeChangeAt.symm (hp : p ∈ T.source) (h : IsDegreeChangeAt σ T p) :
    IsDegreeChangeAt σ T.symm (T p) := by
  have hs : T.symm (T p) = p := T.left_inv hp
  refine ⟨by rw [KeepsInterior, hs]; exact h.1.symm, fun hi => ?_⟩
  obtain ⟨g, hg, hd⟩ := h.2 (h.1.2 hi)
  obtain ⟨U, g', hU, hpU, hc, hinj, hg'⟩ := exists_isExtendedBy (T := T.symm) (T.map_source hp) hi
  obtain ⟨τ, hτ⟩ := exists_hasLocalDegree hU hc hinj hpU
  refine ⟨g', hg', ?_⟩
  rw [hg.apply_eq] at hτ ⊢
  have h1 : HasLocalDegree (σ * (p.1 * (T p).1) * τ) _root_.id (p.2 : Fin j → ℝ) := by
    refine (hd.comp hτ).congr (((hg.comp hg' hd.eventually_continuousAt.self_of_nhds).congr
      (f' := _root_.id) ?_).eventuallyEq (h.1.2 hi) (isExtendedBy_id p))
    filter_upwards [T.open_source.mem_nhds hp] with q hq
    exact (T.left_inv hq).symm
  have h2 := h1.unique (hasLocalDegree_id _)
  convert hτ using 1
  rw [hs, mul_comm (T p).1]
  exact (Int.units_inv_eq_self _).symm.trans (inv_eq_of_mul_eq_one_right h2)

/-- A homeomorphism that has the right signs everywhere is a change of charts. -/
theorem mem_degreeGroupoid (h : ∀ p ∈ T.source, IsDegreeChangeAt 1 T p) :
    T ∈ degreeGroupoid C := by
  refine ⟨h, fun q hq => ?_⟩
  rw [← T.right_inv hq]
  exact (h _ (T.map_target hq)).symm (T.map_target hq)

end Groupoid

end SignedModel
