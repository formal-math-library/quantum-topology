import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.SurfaceChart
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SplittingGroup
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Maps of the splitting surface that preserve its sense

A self-map of the splitting surface preserves its sense when it does so in the charts cut out by
side charts. One pair of charts at a point decides, the condition does not change along an
isotopy, and a map with it preserves the orientation in every chart at a fixed point.

## Main definitions

* `Canon.CassonHeegaard.PreservesSense`

## Main results

* `Canon.CassonHeegaard.isClosedTopologicalManifold_inter`
* `Canon.CassonHeegaard.isOrientableManifold_inter`
* `Canon.CassonHeegaard.PreservesSense.comp`
* `Canon.CassonHeegaard.PreservesSense.of_isotopy`
* `Canon.CassonHeegaard.PreservesSense.isOrientationPreservingAt_conj`
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Manifold ContDiff unitInterval

namespace Canon

/-- A map with local degree one followed by a local homeomorphism with local degree one has local
degree one. -/
theorem IsOrientationPreservingAt.oph_comp {n : ℕ}
    {k : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    (hk : IsOrientationPreservingAt k (r v)) (hv : r v ∈ k.source)
    (hr : IsOrientationPreservingAt r v) (hc : ContinuousAt r v) :
    IsOrientationPreservingAt (k ∘ r) v :=
  hk.comp hr hc (OpenPartialHomeomorph.eventually_continuousAt k hv) (by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (k.open_source.mem_nhds hv), self_mem_nhdsWithin]
      with y hy hne h using hne (k.injOn hy hv h))

/-- A map with local degree one keeps it when read in another chart at its fixed point. -/
theorem IsOrientationPreservingAt.oph_conj {n : ℕ}
    {τ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ τ.source) (hk : IsOrientationPreservingAt k v) (hkv : k v = v)
    (hc : ∀ᶠ w in 𝓝 v, ContinuousAt k w) (hne : ∀ᶠ w in 𝓝[≠] v, k w ≠ k v) :
    IsOrientationPreservingAt (τ ∘ k ∘ τ.symm) (τ v) := by
  have hv' := τ.map_source hv
  have hl := τ.left_inv hv
  obtain ⟨T, hT⟩ := exists_hasLocalClass τ.continuousOn τ.injOn (τ.open_source.mem_nhds hv)
  obtain ⟨T', hT'⟩ := exists_hasLocalClass τ.symm.continuousOn τ.symm.injOn
    (τ.symm.open_source.mem_nhds hv')
  have hTT : (sphereClassComp T T').Homotopic (sphereToPunctured n) := by
    refine HasLocalClass.homotopic ?_ (hasLocalClass_id (τ v))
    refine (HasLocalClass.comp (hl.symm ▸ hT) hT' (τ.continuousAt_symm hv') ?_ ?_).congr ?_
    · rw [hl]; exact OpenPartialHomeomorph.eventually_continuousAt τ hv
    · rw [hl]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (τ.open_source.mem_nhds hv), self_mem_nhdsWithin]
        with y hy hne h using hne (τ.injOn hy hv h)
    · filter_upwards [τ.open_target.mem_nhds hv'] with y hy using τ.right_inv hy
  have hin : HasLocalClass (k ∘ τ.symm) (τ v) (sphereClassComp (sphereToPunctured n) T') :=
    HasLocalClass.comp (hl.symm ▸ isOrientationPreservingAt_iff.1 hk) hT'
      (τ.continuousAt_symm hv') (hl.symm ▸ hc) (hl.symm ▸ hne)
  have hkτ : (k ∘ τ.symm) (τ v) = v := by simp [hl, hkv]
  refine isOrientationPreservingAt_iff.2 ((HasLocalClass.comp (g := τ) (f := k ∘ τ.symm)
    (hkτ.symm ▸ hT) hin ?_ ?_ ?_).of_homotopic
      ((sphereClassComp_homotopic (.refl T) (sphereClassComp_left_homotopic T')).trans hTT))
  · exact (hl.symm ▸ hc.self_of_nhds).comp (τ.continuousAt_symm hv')
  · rw [hkτ]; exact OpenPartialHomeomorph.eventually_continuousAt τ hv
  · rw [hkτ]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (τ.open_source.mem_nhds hv), self_mem_nhdsWithin]
      with y hy hne h using hne (τ.injOn hy hv h)

namespace CassonHeegaard

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : ManifoldOrientation (𝓡 3) M} {U V : Set M}
  {φ φ' χ χ' : EuclideanSpace ℝ (Fin 3) → M}

/-- The inverse chart of the surface cut out by a side chart. -/
def IsSideChart.surfaceChart (h : IsSideChart o U V φ) :
    OpenPartialHomeomorph EuclideanPlane ↥(U ∩ V) :=
  h.isOpenEmbedding_planeChart.toOpenPartialHomeomorph _

theorem IsSideChart.surfaceChart_apply (h : IsSideChart o U V φ) (v : EuclideanPlane) :
    h.surfaceChart v = h.planeChart v := rfl

theorem IsSideChart.mem_target_surfaceChart (h : IsSideChart o U V φ) (v : EuclideanPlane) :
    h.planeChart v ∈ h.surfaceChart.target :=
  h.surfaceChart.map_source (mem_univ v)

theorem IsSideChart.symm_planeChart (h : IsSideChart o U V φ) (v : EuclideanPlane) :
    h.surfaceChart.symm (h.planeChart v) = v :=
  h.surfaceChart.left_inv (mem_univ v)

/-- A self-map of the surface preserves the sense when it preserves the orientation of the plane
read in the charts of side charts. -/
def PreservesSense (o : ManifoldOrientation (𝓡 3) M) (U V : Set M)
    (f : ↥(U ∩ V) → ↥(U ∩ V)) : Prop :=
  ∀ ⦃φ φ' : EuclideanSpace ℝ (Fin 3) → M⦄ (h : IsSideChart o U V φ) (h' : IsSideChart o U V φ')
    ⦃v v' : EuclideanPlane⦄, f (h.planeChart v) = h'.planeChart v' →
      IsOrientationPreservingAt (fun w => h'.surfaceChart.symm (f (h.planeChart w))) v

/-- In the charts at a point a continuous injective map is continuous and injective nearby. -/
theorem eventually_reading {f : ↥(U ∩ V) → ↥(U ∩ V)} (hf : Continuous f) (hi : Injective f)
    (h : IsSideChart o U V φ) (h' : IsSideChart o U V φ') {v v' : EuclideanPlane}
    (e : f (h.planeChart v) = h'.planeChart v') :
    (∀ᶠ w in 𝓝 v, ContinuousAt (fun w => h'.surfaceChart.symm (f (h.planeChart w))) w) ∧
    (∀ᶠ w in 𝓝 v, f (h.planeChart w) ∈ h'.surfaceChart.target) ∧
    ∀ᶠ w in 𝓝[≠] v, h'.surfaceChart.symm (f (h.planeChart w)) ≠
      h'.surfaceChart.symm (f (h.planeChart v)) := by
  have hc : Continuous fun w => f (h.planeChart w) :=
    hf.comp h.isOpenEmbedding_planeChart.continuous
  have hmem : ∀ᶠ w in 𝓝 v, f (h.planeChart w) ∈ h'.surfaceChart.target :=
    hc.continuousAt.preimage_mem_nhds
      (h'.surfaceChart.open_target.mem_nhds (e ▸ h'.mem_target_surfaceChart v'))
  refine ⟨hmem.mono fun w hw =>
    ContinuousAt.comp (g := h'.surfaceChart.symm) (f := fun w => f (h.planeChart w))
      (h'.surfaceChart.continuousAt_symm hw) hc.continuousAt,
    hmem, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hmem, self_mem_nhdsWithin] with w hw hne hw'
  exact hne (h.isOpenEmbedding_planeChart.injective
    (hi (h'.surfaceChart.symm.injOn hw hmem.self_of_nhds hw')))

/-- One pair of charts at a point decides whether the sense is preserved there. -/
theorem isOrientationPreservingAt_reading {f : ↥(U ∩ V) → ↥(U ∩ V)} (hf : Continuous f)
    (hi : Injective f) (h : IsSideChart o U V φ) (h' : IsSideChart o U V φ')
    (k : IsSideChart o U V χ) (k' : IsSideChart o U V χ') {v v' w w' : EuclideanPlane}
    (e : f (h.planeChart v) = h'.planeChart v') (ek : f (k.planeChart w) = k'.planeChart w')
    (evw : h.planeChart v = k.planeChart w)
    (hop : IsOrientationPreservingAt (fun z => h'.surfaceChart.symm (f (h.planeChart z))) v) :
    IsOrientationPreservingAt (fun z => k'.surfaceChart.symm (f (k.planeChart z))) w := by
  obtain ⟨hc, hmem, hne⟩ := eventually_reading hf hi h h' e
  set τ := k.surfaceChart.trans h.surfaceChart.symm
  set τ' := h'.surfaceChart.trans k'.surfaceChart.symm
  have hτ : IsOrientationPreservingAt τ w := k.isOrientationPreservingAt_change h evw.symm
  have hτw : τ w = v := by
    show h.surfaceChart.symm (k.planeChart w) = v
    rw [← evw, h.symm_planeChart]
  have e' : h'.planeChart v' = k'.planeChart w' := e.symm.trans (evw ▸ ek)
  have hrv : h'.surfaceChart.symm (f (h.planeChart v)) = v' := by rw [e, h'.symm_planeChart]
  have hτc : ContinuousAt τ w := τ.continuousAt ⟨mem_univ _, by
    show k.planeChart w ∈ h.surfaceChart.target
    exact evw ▸ h.mem_target_surfaceChart v⟩
  have h1 : IsOrientationPreservingAt
      ((fun z => h'.surfaceChart.symm (f (h.planeChart z))) ∘ τ) w :=
    (hτw ▸ hop : IsOrientationPreservingAt _ (τ w)).comp hτ hτc (hτw.symm ▸ hc) (hτw.symm ▸ hne)
  have h2 := IsOrientationPreservingAt.oph_comp (k := τ')
    (r := (fun z => h'.surfaceChart.symm (f (h.planeChart z))) ∘ τ) (v := w)
    (by rw [comp_apply, hτw, hrv]; exact h'.isOrientationPreservingAt_change k' e')
    ⟨mem_univ _, by
      rw [comp_apply, hτw, hrv]
      show h'.planeChart v' ∈ k'.surfaceChart.target
      exact e' ▸ k'.mem_target_surfaceChart w'⟩ h1
    ((hτw.symm ▸ hc.self_of_nhds).comp hτc)
  refine isOrientationPreservingAt_iff.2 ((isOrientationPreservingAt_iff.1 h2).congr ?_)
  have hk : ∀ᶠ z in 𝓝 w, k.planeChart z ∈ h.surfaceChart.target :=
    k.isOpenEmbedding_planeChart.continuous.continuousAt.preimage_mem_nhds
      (h.surfaceChart.open_target.mem_nhds (evw ▸ h.mem_target_surfaceChart v))
  filter_upwards [hk, hτc.preimage_mem_nhds (hτw.symm ▸ hmem)] with z hz hz'
  show k'.surfaceChart.symm (h'.planeChart (h'.surfaceChart.symm (f (h.planeChart (τ z))))) = _
  rw [← h'.surfaceChart_apply, h'.surfaceChart.right_inv hz']
  show k'.surfaceChart.symm (f (h.surfaceChart (h.surfaceChart.symm (k.planeChart z)))) = _
  rw [h.surfaceChart.right_inv hz]

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] {g : ℕ}
  {f f' : ↥(U ∩ V) → ↥(U ∩ V)}

/-- Every point of the surface is the centre of such a chart. -/
theorem exists_planeChart (o : ManifoldOrientation (𝓡 3) M) (hs : IsHeegaardSplitting g U V)
    (x : ↥(U ∩ V)) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (h : IsSideChart o U V φ), h.planeChart 0 = x := by
  obtain ⟨φ, h, h0⟩ := exists_isSideChart o hs x.2
  exact ⟨φ, h, Subtype.ext (by rw [h.coe_planeChart, planePoint_zero, h0])⟩

/-- The surface is a closed surface. -/
theorem isClosedTopologicalManifold_inter (o : ManifoldOrientation (𝓡 3) M)
    (hs : IsHeegaardSplitting g U V) : IsClosedTopologicalManifold 2 ↥(U ∩ V) := by
  have hM := hs.isClosedTopologicalManifold
  have := hM.compactSpace
  have := hM.secondCountable
  refine ⟨isCompact_iff_compactSpace.1 (hs.isClosed_left.inter hs.isClosed_right).isCompact,
    inferInstance, inferInstance, eq_univ_of_forall fun x => ?_⟩
  obtain ⟨φ, h, rfl⟩ := exists_planeChart o hs x
  exact ⟨h.surfaceChart.symm, h.mem_target_surfaceChart 0⟩

/-- The surface is orientable. -/
theorem isOrientableManifold_inter (o : ManifoldOrientation (𝓡 3) M)
    (hs : IsHeegaardSplitting g U V) : IsOrientableManifold 2 ↥(U ∩ V) := by
  have hS := isClosedTopologicalManifold_inter o hs
  have := hS.t2Space
  have := hS.secondCountable
  refine ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hS.interior_eq_univ,
    {c | ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (h : IsSideChart o U V φ),
      c = h.surfaceChart.symm}, fun x _ => ?_, ?_⟩
  · obtain ⟨φ, h, rfl⟩ := exists_planeChart o hs x
    exact ⟨_, ⟨φ, h, rfl⟩, h.mem_target_surfaceChart 0⟩
  · rintro _ ⟨φ, h, rfl⟩ _ ⟨φ', h', rfl⟩ x ⟨hx, hx'⟩
    exact h.isOrientationPreservingAt_change h' (v' := h'.surfaceChart.symm x)
      ((h.surfaceChart.right_inv hx).trans (h'.surfaceChart.right_inv hx').symm)

/-- Composites of maps that preserve the sense preserve it. -/
theorem PreservesSense.comp (hs : IsHeegaardSplitting g U V) (hf : Continuous f) (hi : Injective f)
    (hf' : Continuous f') (hi' : Injective f') (h₁ : PreservesSense o U V f)
    (h₂ : PreservesSense o U V f') : PreservesSense o U V (f' ∘ f) := by
  intro φ φ' h h' v v' e
  obtain ⟨χ, k, hk⟩ := exists_planeChart o hs (f (h.planeChart v))
  have e₁ : f (h.planeChart v) = k.planeChart 0 := hk.symm
  have e₂ : f' (k.planeChart 0) = h'.planeChart v' := by rw [hk]; exact e
  obtain ⟨hc, hmem, -⟩ := eventually_reading hf hi h k e₁
  obtain ⟨hc', -, hne'⟩ := eventually_reading hf' hi' k h' e₂
  have h0 : k.surfaceChart.symm (f (h.planeChart v)) = 0 := by rw [e₁, k.symm_planeChart]
  refine isOrientationPreservingAt_iff.2 ((isOrientationPreservingAt_iff.1
    (IsOrientationPreservingAt.comp (g := fun z => h'.surfaceChart.symm (f' (k.planeChart z)))
      (f := fun z => k.surfaceChart.symm (f (h.planeChart z))) (p := v)
      (h0.symm ▸ h₂ k h' e₂) (h₁ h k e₁) hc.self_of_nhds (h0.symm ▸ hc')
      (h0.symm ▸ hne'))).congr ?_)
  filter_upwards [hmem] with z hz
  simp only [comp_apply]
  rw [← k.surfaceChart_apply, k.surfaceChart.right_inv hz]

/-- The end of an isotopy from the identity preserves the sense. -/
theorem PreservesSense.of_isotopy (hs : IsHeegaardSplitting g U V)
    (H : C(I × ↥(U ∩ V), ↥(U ∩ V))) (hinj : ∀ t, Injective fun x => H (t, x))
    (h0 : ∀ x, H (0, x) = x) : PreservesSense o U V fun x => H (1, x) := by
  intro φ φ' h h' v v' e
  set x := h.planeChart v
  have hc : ∀ t, Continuous fun y => H (t, y) := fun t =>
    H.continuous.comp (Continuous.prodMk_right t)
  let P : I → Prop := fun t => ∀ ⦃χ : EuclideanSpace ℝ (Fin 3) → M⦄ (k : IsSideChart o U V χ)
    ⦃w : EuclideanPlane⦄, H (t, x) = k.planeChart w →
      IsOrientationPreservingAt (fun z => k.surfaceChart.symm (H (t, h.planeChart z))) v
  have hP0 : P 0 := fun χ k w hw => by
    refine isOrientationPreservingAt_iff.2 ((isOrientationPreservingAt_iff.1
      (h.isOrientationPreservingAt_change k (v' := w) ((h0 x).symm.trans hw))).congr ?_)
    exact Eventually.of_forall fun z => by simp [h0]; rfl
  -- the property is locally constant in the time
  have hloc : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => by
    obtain ⟨χ, k, hk⟩ := exists_planeChart o hs (H (t₀, x))
    have hO : (fun a : I × EuclideanPlane => H (a.1, h.planeChart a.2)) ⁻¹' k.surfaceChart.target ∈
        𝓝 (t₀, v) :=
      (H.continuous.comp (continuous_fst.prodMk
        (h.isOpenEmbedding_planeChart.continuous.comp
          continuous_snd))).continuousAt.preimage_mem_nhds
        (k.surfaceChart.open_target.mem_nhds
          (show H (t₀, x) ∈ _ from hk ▸ k.mem_target_surfaceChart 0))
    rw [nhds_prod_eq] at hO
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hO
    obtain ⟨R, hR, hRB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hB
    obtain ⟨a, b, hab, hn, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hA
    filter_upwards [hn] with t ht
    have key : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, P s₁ → P s₂ := by
      intro s₁ hs₁ s₂ hs₂ hP χ' k' w hw
      have hR' : ∀ s ∈ Icc a b, ∀ z ∈ closedBall v R,
          H (s, h.planeChart z) ∈ k.surfaceChart.target :=
        fun s hs z hz => by
          have := hAB (mk_mem_prod (hsub hs) (hRB hz))
          rwa [mem_preimage] at this
      have hw₁ : H (s₁, x) = k.planeChart (k.surfaceChart.symm (H (s₁, x))) :=
        (k.surfaceChart.right_inv (hR' s₁ hs₁ v (mem_closedBall_self hR.le))).symm
      have hw₂ : H (s₂, x) = k.planeChart (k.surfaceChart.symm (H (s₂, x))) :=
        (k.surfaceChart.right_inv (hR' s₂ hs₂ v (mem_closedBall_self hR.le))).symm
      let K : I → EuclideanPlane → EuclideanPlane := fun s z =>
        k.surfaceChart.symm (H (s, h.planeChart z))
      have hKc : ∀ s ∈ Icc a b, ContinuousOn (K s) (closedBall v R) := fun s hs =>
        k.surfaceChart.symm.continuousOn.comp ((hc s).comp
          h.isOpenEmbedding_planeChart.continuous).continuousOn fun z hz => hR' s hs z hz
      have hKi : ∀ s ∈ Icc a b, InjOn (K s) (closedBall v R) := fun s hs z hz z' hz' heq =>
        h.isOpenEmbedding_planeChart.injective (hinj s
          (k.surfaceChart.symm.injOn (hR' s hs z hz) (hR' s hs z' hz') heq))
      obtain ⟨G₁, hG₁⟩ := exists_sphereMap (hKc s₁ hs₁) (hKi s₁ hs₁) (r := R) ⟨hR, le_rfl⟩
      obtain ⟨G₂, hG₂⟩ := exists_sphereMap (hKc s₂ hs₂) (hKi s₂ hs₂) (r := R) ⟨hR, le_rfl⟩
      refine isOrientationPreservingAt_reading (hc s₂) (hinj s₂) h k h k' hw₂ hw rfl ?_
      refine isOrientationPreservingAt_iff.2 ((hasLocalClass_of_injOn hR (hKc s₂ hs₂)
        (hKi s₂ hs₂) hG₂).of_homotopic (ContinuousMap.Homotopic.trans (g := G₁) ?_
          ((hasLocalClass_of_injOn hR (hKc s₁ hs₁) (hKi s₁ hs₁) hG₁).homotopic
            (isOrientationPreservingAt_iff.1 (hP k hw₁)))))
      -- along the interval of times
      let τ : ℝ → I := fun u =>
        projIcc 0 1 zero_le_one ((1 - (projIcc 0 1 zero_le_one u : ℝ)) * s₂ +
          (projIcc 0 1 zero_le_one u : ℝ) * s₁)
      have hτm : ∀ u, τ u ∈ Icc a b := fun u => by
        set c := projIcc (0 : ℝ) 1 zero_le_one u
        have hm : (1 - (c : ℝ)) * s₂ + c * s₁ ∈ Icc (a : ℝ) b :=
          convex_Icc (a : ℝ) b hs₂ hs₁ (by linarith [c.2.2]) c.2.1 (sub_add_cancel 1 _)
        have hm01 : (1 - (c : ℝ)) * s₂ + c * s₁ ∈ Icc (0 : ℝ) 1 :=
          ⟨a.2.1.trans hm.1, hm.2.trans b.2.2⟩
        have e' : (τ u : ℝ) = (1 - (c : ℝ)) * s₂ + c * s₁ :=
          congrArg Subtype.val (projIcc_of_mem zero_le_one hm01)
        exact ⟨Subtype.coe_le_coe.1 (e' ▸ hm.1), Subtype.coe_le_coe.1 (e' ▸ hm.2)⟩
      have hτc : Continuous τ := by fun_prop
      have hmem : ∀ u : sphere (0 : EuclideanPlane) 1, v + R • u.1 ∈ closedBall v R := fun u =>
        add_smul_mem_closedBall u hR.le le_rfl
      refine homotopic_of_family (fun u z => K (τ u) (v + R • z.1) - K (τ u) v) ?_
        (fun u z hz => add_smul_ne z hR v (hKi _ (hτm u) (hmem z) (mem_closedBall_self hR.le)
          (sub_eq_zero.1 hz))) (fun z => ?_) fun z => ?_
      · have hcomp : ∀ g : I × sphere (0 : EuclideanPlane) 1 → EuclideanPlane, Continuous g →
            (∀ z, g z ∈ closedBall v R) → Continuous fun z => K (τ z.1) (g z) := fun g hg hg' =>
          k.surfaceChart.symm.continuousOn.comp_continuous (H.continuous.comp
            ((hτc.comp (continuous_subtype_val.comp continuous_fst)).prodMk
              (h.isOpenEmbedding_planeChart.continuous.comp hg)))
            fun z => hR' _ (hτm _) _ (hg' z)
        exact (hcomp _ (by fun_prop) fun z => hmem z.2).sub
          (hcomp _ continuous_const fun _ => mem_closedBall_self hR.le)
      · simp [τ, hG₂]
      · simp [τ, hG₁]
    exact propext ⟨key t ht t₀ (mem_of_mem_nhds hn), key t₀ (mem_of_mem_nhds hn) t ht⟩
  exact (hloc.apply_eq_of_preconnectedSpace 0 1).mp hP0 h' e

/-- At a fixed point a homeomorphism that preserves the sense preserves orientation in every
chart. -/
theorem PreservesSense.isOrientationPreservingAt_conj (hs : IsHeegaardSplitting g U V)
    (hf : Continuous f) (hi : Injective f) (h : PreservesSense o U V f)
    {e : EuclideanPlane → ↥(U ∩ V)} (he : IsOpenEmbedding e) {v : EuclideanPlane}
    (hv : f (e v) = e v) :
    IsOrientationPreservingAt (fun w => (he.toOpenPartialHomeomorph e).symm (f (e w))) v := by
  obtain ⟨φ, k, hk⟩ := exists_planeChart o hs (e v)
  set E := he.toOpenPartialHomeomorph e
  set τ := k.surfaceChart.trans E.symm
  have e0 : f (k.planeChart 0) = k.planeChart 0 := by rw [hk, hv]
  have hsrc : (0 : EuclideanPlane) ∈ τ.source := ⟨mem_univ _, by
    show k.planeChart 0 ∈ E.target
    rw [hk]
    exact E.map_source (mem_univ v)⟩
  have hτ0 : τ 0 = v := by
    show E.symm (k.planeChart 0) = v
    rw [hk]
    exact E.left_inv (mem_univ v)
  obtain ⟨hc, hmem, hne⟩ := eventually_reading hf hi k k e0
  have hconj := (h k k e0).oph_conj hsrc
    (show k.surfaceChart.symm (f (k.planeChart 0)) = 0 by rw [e0, k.symm_planeChart]) hc hne
  rw [hτ0] at hconj
  refine isOrientationPreservingAt_iff.2 ((isOrientationPreservingAt_iff.1 hconj).congr ?_)
  have hev : e v ∈ k.surfaceChart.target := hk ▸ k.mem_target_surfaceChart 0
  have hk' : ∀ᶠ w in 𝓝 v, e w ∈ k.surfaceChart.target :=
    he.continuous.continuousAt.preimage_mem_nhds (k.surfaceChart.open_target.mem_nhds hev)
  have hf' : ∀ᶠ w in 𝓝 v, f (e w) ∈ k.surfaceChart.target :=
    (hf.comp he.continuous).continuousAt.preimage_mem_nhds
      (k.surfaceChart.open_target.mem_nhds (show f (e v) ∈ _ by rw [hv]; exact hev))
  filter_upwards [hk', hf'] with w hw hfw
  have e1 : τ.symm w = k.surfaceChart.symm (e w) := rfl
  show E.symm (k.planeChart (k.surfaceChart.symm (f (k.planeChart (τ.symm w))))) = _
  rw [e1, ← k.surfaceChart_apply, ← k.surfaceChart_apply, k.surfaceChart.right_inv hw,
    k.surfaceChart.right_inv hfw]

end CassonHeegaard

end Canon
