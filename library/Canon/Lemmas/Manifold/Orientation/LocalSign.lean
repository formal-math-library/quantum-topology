/-
The local sign of an injective continuous map into an oriented manifold is locally constant.
-/
import Canon.Manifold.Orientation.LocalSign
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Topology.LocalDegreeTransport

/-!
# Properties of the local sign

Let `f` be continuous and injective on an open set `U` of `ℝⁿ`, `n ≥ 2`, with values in an
oriented `n`-manifold `M`, with or without boundary. At each point of `U` the map has exactly
one local sign, `1` or `-1` (invariance of domain), and this sign is constant on preconnected
subsets of `U`. An affine change of the variable multiplies it by the sign of its determinant.

## Main results

* `Manifold.Orientation.HasLocalSign.unique`, `Manifold.Orientation.exists_hasLocalSign`.
* `Manifold.Orientation.HasLocalSign.eventually`,
  `Manifold.Orientation.HasLocalSign.of_isPreconnected`.
* `Manifold.Orientation.HasLocalSign.comp_linear_add`.
-/

open scoped Manifold Topology
open Module Filter Set

noncomputable section

namespace Manifold.Orientation

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}
  {f g : EuclideanSpace ℝ (Fin n) → M} {y : EuclideanSpace ℝ (Fin n)} {s s' : ℤ}
  {U : Set (EuclideanSpace ℝ (Fin n))}

/-- A local sign is `1` or `-1`. -/
theorem HasLocalSign.eq_one_or_neg_one (h : o.HasLocalSign f y s) : s = 1 ∨ s = -1 :=
  let ⟨_, hA, _⟩ := h
  hA.imp And.left And.left

/-- The local sign depends only on the germ of the map. -/
theorem HasLocalSign.congr (h : o.HasLocalSign f y s) (e : f =ᶠ[𝓝 y] g) :
    o.HasLocalSign g y s := by
  have e0 := e.eq_of_nhds
  obtain ⟨A, hA, hop⟩ := h
  refine ⟨A, by rwa [← e0], hop.congr ?_⟩
  filter_upwards [e] with z hz
  rw [hz, e0]

/-- The number of indices of an orientation of `ℝⁿ`. -/
private theorem card_index :
    Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) =
      finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
  Fintype.card_fin _

omit [IsManifold I 1 M] in
/-- The map read in the preferred chart at `x₀`, near a point it sends into the chart. -/
private theorem exists_chart_domain (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U)
    (hy : y ∈ U) (x₀ : M) (hx₀ : f y ∈ (extChartAt I x₀).source) :
    ∃ W, IsOpen W ∧ y ∈ W ∧ W ⊆ U ∧ MapsTo f W (extChartAt I x₀).source ∧
      ContinuousOn (extChartAt I x₀ ∘ f) W ∧ InjOn (extChartAt I x₀ ∘ f) W :=
  ⟨U ∩ f ⁻¹' (extChartAt I x₀).source,
    hc.isOpen_inter_preimage hU (isOpen_extChartAt_source x₀), ⟨hy, hx₀⟩, inter_subset_left,
    fun _ hz => hz.2,
    (continuousOn_extChartAt x₀).comp (hc.mono inter_subset_left) fun _ hz => hz.2,
    fun _ ha _ hb e => hi ha.1 hb.1 ((extChartAt I x₀).injOn ha.2 hb.2 e)⟩

/-- An automorphism of negative determinant reverses orientations. -/
private theorem map_trans_eq_neg {w u : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))}
    (A R : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hR : LinearMap.det R.toLinearMap < 0) (hA : _root_.Orientation.map _ A w = u) :
    _root_.Orientation.map _ (R.trans A) w = -u := by
  rw [Orientation.map_trans_apply, (_root_.Orientation.map_eq_neg_iff_det_neg _ _ card_index).2 hR,
    _root_.Orientation.map_neg, hA]

/-- An automorphism of positive determinant keeps orientations. -/
private theorem map_trans_eq {w u : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))}
    (A R : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hR : 0 < LinearMap.det R.toLinearMap) (hA : _root_.Orientation.map _ A w = u) :
    _root_.Orientation.map _ (R.trans A) w = u := by
  rw [Orientation.map_trans_apply, (_root_.Orientation.map_eq_iff_det_pos _ _ card_index).2 hR, hA]

/-- Every orientation is the image of every other. -/
private theorem exists_map_eq (R : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hR : LinearMap.det R.toLinearMap < 0) (w u : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      _root_.Orientation.map _ A w = u := by
  rcases _root_.Orientation.eq_or_eq_neg w u card_index with h | h
  · exact ⟨LinearEquiv.refl ℝ _, by rw [_root_.Orientation.map_refl]; exact h⟩
  · refine ⟨R, ?_⟩
    rw [(_root_.Orientation.map_eq_neg_iff_det_neg _ _ card_index).2 hR, h]
    exact _root_.neg_neg u

/-- Two automorphisms whose comparison has positive determinant give one sign. -/
private theorem sign_eq {w u : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))}
    (A A' : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : 0 < LinearMap.det (A.trans A'.symm).toLinearMap)
    (hA : s = 1 ∧ _root_.Orientation.map _ A w = u ∨ s = -1 ∧ _root_.Orientation.map _ A w = -u)
    (hA' : s' = 1 ∧ _root_.Orientation.map _ A' w = u ∨
      s' = -1 ∧ _root_.Orientation.map _ A' w = -u) : s = s' := by
  have h := (_root_.Orientation.map_eq_iff_det_pos w (A.trans A'.symm) card_index).2 hdet
  rw [Orientation.map_trans_apply, ← _root_.Orientation.map_symm, Equiv.symm_apply_eq] at h
  rcases hA with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rcases hA' with ⟨rfl, e'⟩ | ⟨rfl, e'⟩
  · rfl
  · exact absurd (e.symm.trans (h.trans e')) (Module.Ray.ne_neg_self _)
  · exact absurd (e'.symm.trans (h.symm.trans e)) (Module.Ray.ne_neg_self _)
  · rfl

/-- A sign relation is carried along a linear automorphism. -/
private theorem sign_transfer {w u v : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))}
    (A B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : s = 1 ∧ _root_.Orientation.map _ A w = u ∨ s = -1 ∧ _root_.Orientation.map _ A w = -u)
    (hB : _root_.Orientation.map _ B v = u) :
    s = 1 ∧ _root_.Orientation.map _ (A.trans B.symm) w = v ∨
      s = -1 ∧ _root_.Orientation.map _ (A.trans B.symm) w = -v := by
  rcases hA with ⟨h₁, e⟩ | ⟨h₁, e⟩
  · refine Or.inl ⟨h₁, ?_⟩
    rw [Orientation.map_trans_apply, e, ← hB, ← _root_.Orientation.map_symm, Equiv.symm_apply_apply]
  · refine Or.inr ⟨h₁, ?_⟩
    rw [Orientation.map_trans_apply, e, ← hB, _root_.Orientation.map_neg,
      ← _root_.Orientation.map_symm, Equiv.symm_apply_apply]

/-- The sign at a point is the sign at all nearby points. -/
theorem HasLocalSign.eventually (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U)
    (hy : y ∈ U) (h : o.HasLocalSign f y s) : ∀ᶠ z in 𝓝 y, o.HasLocalSign f z s := by
  obtain ⟨A, hA, hop⟩ := h
  obtain ⟨W, hW, hyW, hWU, hmaps, hGc, hGi⟩ :=
    exists_chart_domain (I := I) hU hc hi hy (f y) (mem_extChartAt_source (f y))
  let Λ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A.symm.toContinuousLinearEquiv
  have hop' : IsOrientationPreservingAt (Λ ∘ (extChartAt I (f y) ∘ f)) y := hop
  have h2 := LocalDegree.eventually_isOrientationPreservingAt' hW
    (Λ.continuous.comp_continuousOn hGc) (fun a ha b hb e => hGi ha hb (Λ.injective e)) hyW hop'
  have h3 : ∀ᶠ z in 𝓝 y, _ :=
    (hc.continuousAt (hU.mem_nhds hy)).eventually (o.locally_const (f y))
  filter_upwards [hW.mem_nhds hyW, h2, h3] with z hz hopz hB
  obtain ⟨B, hB, hBo⟩ := hB
  let Bl : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := B
  refine ⟨A.trans Bl.symm, ?_, ?_⟩
  · exact sign_transfer A Bl hA hBo
  · -- the change of charts followed by the comparison has derivative the identity
    set x₀ := f y with hx₀
    set x' := f z with hx'
    let B' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := Bl.toContinuousLinearEquiv
    let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun w => extChartAt I x' ((extChartAt I x₀).symm w)
    have hx'₀ : x' ∈ (extChartAt I x₀).source := hmaps hz
    have hx'' : x' ∈ (extChartAt I x').source := mem_extChartAt_source x'
    have hopen : IsOpen ((extChartAt I x₀ ∘ f) '' W) :=
      Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hW hGc hGi
    have hsub : (extChartAt I x₀ ∘ f) '' W ⊆ range I := by
      rintro _ ⟨w, hw, rfl⟩
      exact extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source (hmaps hw))
    have hrange : range I ∈ 𝓝 (extChartAt I x₀ x') :=
      mem_of_superset (hopen.mem_nhds (mem_image_of_mem _ hz)) hsub
    have hT : HasFDerivAt T (tangentCoordChange I x₀ x' x') (extChartAt I x₀ x') :=
      (hasFDerivWithinAt_tangentCoordChange (I := I) ⟨hx'₀, hx''⟩).hasFDerivAt hrange
    have hd : HasFDerivAt (B' ∘ T) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (extChartAt I x₀ x') := by
      have h5 := (B' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt.comp
        (extChartAt I x₀ x') hT
      refine h5.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      exact (hB _).trans ((tangentCoordChange_comp (I := I) ⟨⟨hx'₀, hx''⟩, hx'₀⟩).trans
        (tangentCoordChange_self hx'₀))
    have hTc : ∀ᶠ w in 𝓝 (extChartAt I x₀ x'), ContinuousAt (B' ∘ T) w := by
      obtain ⟨k, hk, hkc, hGk, -⟩ := LocalDegree.exists_local_inverse hW hGc hGi hz
      have hkW : ∀ᶠ w in 𝓝 (extChartAt I x₀ x'), k w ∈ W ∧ f (k w) ∈ (extChartAt I x').source := by
        have hkz : Tendsto k (𝓝 (extChartAt I x₀ x')) (𝓝 z) := by
          have hk' : k (extChartAt I x₀ x') = z := hk
          have h4 : ContinuousAt k (extChartAt I x₀ x') := hkc.self_of_nhds
          rwa [ContinuousAt, hk'] at h4
        refine hkz.eventually (p := fun u => u ∈ W ∧ f u ∈ (extChartAt I x').source) ?_
        filter_upwards [hW.mem_nhds hz, ((hc.continuousAt (hU.mem_nhds (hWU hz))).eventually
          ((isOpen_extChartAt_source (I := I) x').mem_nhds hx''))] with w h1 h2
        exact ⟨h1, h2⟩
      filter_upwards [hkc.eventually_nhds, hGk.eventually_nhds, hkW.eventually_nhds] with w h1 h2 h3
      refine B'.continuous.continuousAt.comp ?_
      have hfk : ContinuousAt (fun w => extChartAt I x' (f (k w))) w :=
        ContinuousAt.comp (g := extChartAt I x') (f := f ∘ k)
          ((continuousOn_extChartAt x').continuousAt
            ((isOpen_extChartAt_source (I := I) x').mem_nhds h3.self_of_nhds.2))
          ((hc.continuousAt (hU.mem_nhds (hWU h3.self_of_nhds.1))).comp h1.self_of_nhds)
      refine hfk.congr ?_
      filter_upwards [h2, h3] with u hu hu'
      show _ = extChartAt I x' ((extChartAt I x₀).symm u)
      conv_rhs => rw [← hu]
      exact congrArg _ ((extChartAt I x₀).left_inv (hmaps hu'.1)).symm
    have h6 := (isOrientationPreservingAt_of_hasFDerivAt_id hd hTc).conj Λ
    refine (IsOrientationPreservingAt.comp (g := Λ ∘ (extChartAt I x₀ ∘ f)) h6 hopz).congr ?_
    filter_upwards [hW.mem_nhds hz] with w hw
    simp only [Function.comp_apply, Λ, B', T, LinearEquiv.coe_toContinuousLinearEquiv',
      LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm]
    simp only [LinearEquiv.coe_toContinuousLinearEquiv_symm', LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply, (extChartAt I x₀).left_inv (hmaps hw), hx']

/-- An injective continuous map of an open set has a sign at each point. -/
theorem exists_hasLocalSign (hn : 2 ≤ n) (o : Orientation I M) (hU : IsOpen U)
    (hc : ContinuousOn f U) (hi : InjOn f U) (hy : y ∈ U) :
    ∃ s, o.HasLocalSign f y s := by
  obtain ⟨W, hW, hyW, -, -, hGc, hGi⟩ :=
    exists_chart_domain (I := I) hU hc hi hy (f y) (mem_extChartAt_source (f y))
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp only [finrank_euclideanSpace_fin]; omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  let R := (ℝ ∙ v)ᗮ.reflection
  have hR : LinearMap.det
      (R.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = -1 :=
    SphereDegree.det_reflection_orthogonal_singleton hv
  obtain ⟨A, hA⟩ := exists_map_eq R.toLinearEquiv (by rw [hR]; norm_num)
    ((Orientation.euclidean n).toFun y) (o.toFun (f y))
  let Λ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A.symm.toContinuousLinearEquiv
  rcases LocalDegree.isOrientationPreservingAt_or_comp_of_det_neg
      (g := Λ ∘ (extChartAt I (f y) ∘ f))
      (by simpa using hn) hW (Λ.continuous.comp_continuousOn hGc)
      (fun a ha b hb e => hGi ha hb (Λ.injective e)) hyW R.toContinuousLinearEquiv
      (by rw [show (R.toContinuousLinearEquiv.toLinearEquiv :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = R.toLinearEquiv from rfl, hR]
          norm_num) with h | h
  · exact ⟨1, A, Or.inl ⟨rfl, hA⟩, h⟩
  · refine ⟨-1, R.toLinearEquiv.symm.trans A, Or.inr ⟨rfl, map_trans_eq_neg A _ ?_ hA⟩, h⟩
    rw [LinearEquiv.det_coe_symm, hR]
    norm_num

/-- An injective continuous map of an open set has only one sign at each point. -/
theorem HasLocalSign.unique (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U) (hy : y ∈ U)
    (h : o.HasLocalSign f y s) (h' : o.HasLocalSign f y s') : s = s' := by
  obtain ⟨W, hW, hyW, -, -, hGc, hGi⟩ :=
    exists_chart_domain (I := I) hU hc hi hy (f y) (mem_extChartAt_source (f y))
  obtain ⟨A, hA, hop⟩ := h
  obtain ⟨A', hA', hop'⟩ := h'
  let Λ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A.symm.toContinuousLinearEquiv
  have hpos : ¬ LinearMap.det (A.trans A'.symm).toLinearMap < 0 := fun hneg => by
    refine LocalDegree.not_isOrientationPreservingAt_comp_of_det_neg hW
      (Λ.continuous.comp_continuousOn hGc) (fun a ha b hb e => hGi ha hb (Λ.injective e)) hyW
      (A.trans A'.symm).toContinuousLinearEquiv hneg hop (hop'.congr ?_)
    exact Eventually.of_forall fun w => by simp [Λ]
  have hdet : 0 < LinearMap.det (A.trans A'.symm).toLinearMap :=
    (not_lt.1 hpos).lt_of_ne' (A.trans A'.symm).isUnit_det'.ne_zero
  exact sign_eq A A' hdet hA hA'

/-- The sign is constant on preconnected subsets of the open set. -/
theorem HasLocalSign.of_isPreconnected (hn : 2 ≤ n) (hU : IsOpen U) (hc : ContinuousOn f U)
    (hi : InjOn f U) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsPreconnected S) (hSU : S ⊆ U)
    (hy : y ∈ S) (h : o.HasLocalSign f y s) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ S) :
    o.HasLocalSign f z s := by
  have hA : IsOpen {p | p ∈ U ∧ o.HasLocalSign f p s} :=
    isOpen_iff_mem_nhds.2 fun p hp => Filter.inter_mem (hU.mem_nhds hp.1)
      (hp.2.eventually hU hc hi hp.1)
  have hB : IsOpen {p | p ∈ U ∧ ∃ s', s' ≠ s ∧ o.HasLocalSign f p s'} := by
    refine isOpen_iff_mem_nhds.2 fun p ⟨hp, s', hs', hp'⟩ => ?_
    filter_upwards [hU.mem_nhds hp, hp'.eventually hU hc hi hp] with q hq hq'
    exact ⟨hq, s', hs', hq'⟩
  refine (hS.subset_left_of_subset_union hA hB ?_ ?_ ⟨y, hy, hSU hy, h⟩ hz).2
  · rw [Set.disjoint_left]
    exact fun p hp ⟨_, s', hs', hp'⟩ => hs' (hp'.unique hU hc hi hp.1 hp.2)
  · intro p hp
    obtain ⟨s', hs'⟩ := exists_hasLocalSign hn o hU hc hi (hSU hp)
    rcases eq_or_ne s' s with rfl | hne
    · exact Or.inl ⟨hSU hp, hs'⟩
    · exact Or.inr ⟨hSU hp, s', hne, hs'⟩

/-- An affine change of the variable multiplies the sign by the sign of its determinant. -/
theorem HasLocalSign.comp_linear_add
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n))
    {d : ℤ} (hd : d = 1 ∧ 0 < LinearMap.det L.toLinearEquiv.toLinearMap ∨
      d = -1 ∧ LinearMap.det L.toLinearEquiv.toLinearMap < 0)
    (h : o.HasLocalSign f (L y + c) s) : o.HasLocalSign (fun w => f (L w + c)) y (d * s) := by
  obtain ⟨A, hA, hop⟩ := h
  refine ⟨L.toLinearEquiv.trans A, ?_, ?_⟩
  · have hnn : ∀ v : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))), - -v = v := fun v => _root_.neg_neg v
    rcases hA with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rcases hd with ⟨rfl, e'⟩ | ⟨rfl, e'⟩
    · exact Or.inl ⟨rfl, map_trans_eq A _ e' e⟩
    · exact Or.inr ⟨rfl, map_trans_eq_neg A _ e' e⟩
    · exact Or.inr ⟨rfl, map_trans_eq A _ e' e⟩
    · exact Or.inl ⟨rfl, (map_trans_eq_neg A _ e' e).trans (hnn _)⟩
  · have h1 : IsOrientationPreservingAt (fun w => w + c) (L y) :=
      isOrientationPreservingAt_add_right c (L y)
    have h2 := (IsOrientationPreservingAt.comp (g := fun w => w + c) (x := L y) hop h1).conj L.symm
    rw [L.symm_apply_apply] at h2
    exact h2

end Manifold.Orientation

end
