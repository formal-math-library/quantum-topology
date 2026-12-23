/-
Manifolds whose boundary is a smooth manifold are modelled on the half space.
-/
import Canon.Lemmas.Manifold.SubmersionChart
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Half-space structures on manifolds with smooth boundary

A closed convex body whose frontier is near a point the image of an immersion is near that point
a half space, in smooth coordinates.  Hence a manifold, for any model of dimension `m + 1`, whose
boundary is the image of a smooth embedding of an `m`-manifold has a smooth structure modelled on
the half space for which the identity is smooth both ways.

## Main results

* `Convex.exists_openPartialHomeomorph_halfSpace`
* `Manifold.exists_halfSpaceStructure`
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
  {K : Set E}

/-- **Straightening the frontier of a convex body**: near a point where the frontier is the image
of an immersion there are smooth coordinates in which the body is a half space. -/
theorem Convex.exists_openPartialHomeomorph_halfSpace (hm : finrank ℝ E = m + 1)
    (hK : Convex ℝ K) (hKc : IsClosed K) (hKi : (interior K).Nonempty)
    {γ : EuclideanSpace ℝ (Fin m) → E} {a : EuclideanSpace ℝ (Fin m)}
    {V : Set (EuclideanSpace ℝ (Fin m))} (hV : IsOpen V) (ha : a ∈ V)
    (hγ : ContDiffOn ℝ ∞ γ V) (hd : Injective (fderiv ℝ γ a)) (hmaps : MapsTo γ V (frontier K))
    (hnhds : ∀ W ∈ 𝓝 a, γ '' W ∈ 𝓝[frontier K] γ a) :
    ∃ Φ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin (m + 1))), γ a ∈ Φ.source ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      ∀ y ∈ Φ.source, (y ∈ K ↔ 0 ≤ Φ y 0) := by
  have hfK : frontier K ⊆ K := hKc.frontier_subset
  have hx : γ a ∉ interior K := fun h => Set.disjoint_left.1 disjoint_interior_frontier h (hmaps ha)
  -- a supporting functional
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK.interior isOpen_interior hx
  have hle : ∀ y ∈ K, f y ≤ f (γ a) := fun y hy => by
    have hy' : y ∈ closure (interior K) := by
      rw [hK.closure_interior_eq_closure_of_nonempty_interior hKi]
      exact subset_closure hy
    exact closure_minimal (fun z hz => (hf z hz).le)
      (isClosed_le f.continuous continuous_const) hy'
  obtain ⟨a₀, ha₀⟩ := hKi
  obtain ⟨b, hb⟩ : ∃ b : E, f b = -1 :=
    ⟨(f (γ a) - f a₀)⁻¹ • (a₀ - γ a), by
      have h := (sub_pos.2 (hf a₀ ha₀)).ne'
      rw [map_smul, map_sub, smul_eq_mul, ← neg_sub (f (γ a)), mul_neg, inv_mul_cancel₀ h]⟩
  have hγd : HasFDerivAt γ (fderiv ℝ γ a) a :=
    ((hγ.contDiffAt (hV.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  have hfP : f.comp (fderiv ℝ γ a) = 0 := by
    refine IsLocalMax.hasFDerivAt_eq_zero (f := fun s => f (γ s)) ?_
      (f.hasFDerivAt.comp a hγd)
    filter_upwards [hV.mem_nhds ha] with s hs
    exact hle _ (hfK (hmaps hs))
  -- the coordinates
  let tail : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ((EuclideanSpace.equiv (Fin m) ℝ).symm : (Fin m → ℝ) →L[ℝ] _).comp
      (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (𝕜 := ℝ) i.succ)
  let Γ : EuclideanSpace ℝ (Fin (m + 1)) → E := fun z => γ (a + tail z) + z 0 • b
  set U : Set (EuclideanSpace ℝ (Fin (m + 1))) := (fun z => a + tail z) ⁻¹' V
  have hU : IsOpen U := hV.preimage (continuous_const.add tail.continuous)
  have h0U : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ U := by simpa [U] using ha
  have hlin : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin (m + 1)) => z 0 • b :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).smulRight b).contDiff
  have hΓ : ContDiffOn ℝ ∞ Γ U :=
    (hγ.comp (contDiff_const.add tail.contDiff).contDiffOn fun z hz => hz).add hlin.contDiffOn
  have hΓd : HasFDerivAt Γ ((fderiv ℝ γ a).comp tail +
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).smulRight b) 0 := by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (m + 1)) => a + tail z) tail 0 :=
      tail.hasFDerivAt.const_add a
    have h2 : HasFDerivAt γ (fderiv ℝ γ a) (a + tail 0) := by simpa using hγd
    exact (h2.comp (f := fun z => a + tail z) 0 h1).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).smulRight b).hasFDerivAt
  have hbij : Bijective (fderiv ℝ Γ 0) := by
    rw [hΓd.fderiv]
    have hinj : Injective ((fderiv ℝ γ a).comp tail +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).smulRight b) := by
      refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
      have hz' : fderiv ℝ γ a (tail z) + z 0 • b = 0 := hz
      have h0 : z 0 = 0 := by
        have h := congrArg f hz'
        rwa [map_add, map_smul, map_zero, hb, ← ContinuousLinearMap.comp_apply, hfP,
          zero_apply, zero_add, smul_eq_mul, mul_neg_one, neg_eq_zero] at h
      rw [h0, zero_smul, add_zero] at hz'
      have ht : tail z = 0 := hd (hz'.trans (map_zero _).symm)
      ext i
      refine Fin.cases h0 (fun i => ?_) i
      exact congrArg (fun s : EuclideanSpace ℝ (Fin m) => s i) ht
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_euclideanSpace_fin, hm])).1 hinj⟩
  obtain ⟨e, he0, hes, heΓ, he, he'⟩ :=
    Manifold.exists_openPartialHomeomorph_of_bijective_fderiv (J := 𝓡 (m + 1)) (p := 0) hU h0U
      hΓ.contMDiffOn (by simpa [chartAt_self_eq] using hbij)
  have hex : e 0 = γ a := by simp [heΓ 0 he0, Γ]
  -- a ball in which only the hyperplane goes to the frontier
  let ins : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) := fun s =>
    WithLp.toLp 2 (Fin.cons 0 fun i => s i - a i)
  have hins : Continuous ins := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using continuous_const
    · simpa [Pi.sub_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub (continuous_const (y := a i))
  have hins0 : ins a = 0 := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [ins]
  obtain ⟨O, hO, hxO, hOW⟩ := mem_nhdsWithin.1 (hnhds _
    ((e.open_source.preimage hins).mem_nhds (show ins a ∈ e.source by rwa [hins0])))
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage hO) 0
    ⟨he0, show e 0 ∈ O by rwa [hex]⟩
  set B : Set (EuclideanSpace ℝ (Fin (m + 1))) := Metric.ball 0 r
  have hplane : ∀ z ∈ B, e z ∈ frontier K ↔ z 0 = 0 := fun z hz => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨s, hs, hse⟩ := hOW ⟨(hB hz).2, h⟩
      have hts : a + tail (ins s) = s := by
        ext i
        simp [tail, ins]
      have : z = ins s := e.injOn (hB hz).1 hs (by
        rw [heΓ _ hs, ← hse]
        simp [Γ, hts, ins])
      simp [this, ins]
    · rw [heΓ z (hB hz).1]
      simpa [Γ, h] using hmaps (hes (hB hz).1).1
  have hhalf : ∀ s : Set ℝ, Convex ℝ s → (0 : ℝ) ∉ s →
      e '' (B ∩ {z | z 0 ∈ s}) ⊆ interior K ∨ e '' (B ∩ {z | z 0 ∈ s}) ⊆ Kᶜ := fun s hs hs0 => by
    refine IsPreconnected.subset_or_subset isOpen_interior hKc.isOpen_compl
      (Set.disjoint_left.2 fun y hy hy' => hy' (interior_subset hy)) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      by_cases hzK : e z ∈ K
      · refine .inl (by_contra fun hzi => hs0 ?_)
        rw [← (hplane z hz.1).1 ⟨subset_closure hzK, hzi⟩]
        exact hz.2
      · exact .inr hzK
    · exact ((convex_ball _ _).inter (hs.linear_preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).toLinearMap)).isPreconnected.image e
          (e.continuousOn.mono fun z hz => (hB hz.1).1)
  have hneg : e '' (B ∩ {z | z 0 ∈ Iio (0 : ℝ)}) ⊆ Kᶜ := by
    refine (hhalf _ (convex_Iio 0) (by simp)).resolve_left fun h => ?_
    set z₀ := -(r / 2) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) with hz₀
    have hz₀B : z₀ ∈ B := by
      simp [B, hz₀, norm_smul, abs_of_pos hr, hr]
    have hz₀0 : z₀ 0 = -(r / 2) := by simp [hz₀]
    have hmem := interior_subset (h ⟨z₀, ⟨hz₀B, by simp [hz₀0, hr]⟩, rfl⟩)
    have ht : tail z₀ = 0 := by
      ext i
      simp [tail, hz₀, Fin.succ_ne_zero]
    have := hle _ hmem
    rw [heΓ _ (hB hz₀B).1] at this
    simp only [Γ, ht, add_zero, map_add, map_smul, hb, hz₀0, smul_eq_mul] at this
    linarith
  have hpos : e '' (B ∩ {z | z 0 ∈ Ioi (0 : ℝ)}) ⊆ interior K := by
    refine (hhalf _ (convex_Ioi 0) (by simp)).resolve_right fun h => ?_
    have hcl : γ a ∈ closure (interior K) := by
      rw [hK.closure_interior_eq_closure_of_nonempty_interior ⟨a₀, ha₀⟩]
      exact subset_closure (hfK (hmaps ha))
    obtain ⟨_, ⟨z, hz, rfl⟩, hzi⟩ := mem_closure_iff.1 hcl (e '' B)
      (e.isOpen_image_of_subset_source Metric.isOpen_ball fun z hz => (hB hz).1)
      ⟨0, Metric.mem_ball_self hr, hex⟩
    rcases lt_trichotomy (z 0) 0 with hlt | heq | hgt
    · exact hneg ⟨z, ⟨hz, hlt⟩, rfl⟩ (interior_subset hzi)
    · exact Set.disjoint_left.1 disjoint_interior_frontier hzi ((hplane z hz).2 heq)
    · exact h ⟨z, ⟨hz, hgt⟩, rfl⟩ (interior_subset hzi)
  refine ⟨(e.restrOpen B Metric.isOpen_ball).symm,
    hex ▸ (e.restrOpen B Metric.isOpen_ball).map_source ⟨he0, Metric.mem_ball_self hr⟩,
    he'.contDiffOn.mono inter_subset_left, he.contDiffOn.mono inter_subset_left, fun y hy => ?_⟩
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ e.source ∩ B, e z = y :=
    ⟨_, (e.restrOpen B Metric.isOpen_ball).map_target hy,
      (e.restrOpen B Metric.isOpen_ball).right_inv hy⟩
  show e z ∈ K ↔ 0 ≤ e.symm (e z) 0
  rw [e.left_inv hz.1]
  rcases lt_trichotomy (z 0) 0 with hlt | heq | hgt
  · exact iff_of_false (hneg ⟨z, ⟨hz.2, hlt⟩, rfl⟩) (not_le.2 hlt)
  · exact iff_of_true (hfK ((hplane z hz.2).2 heq)) heq.ge
  · exact iff_of_true (interior_subset (hpos ⟨z, ⟨hz.2, hgt⟩, rfl⟩)) hgt.le

/-- Near an interior point of a set a translation carries the set into a half space. -/
theorem exists_openPartialHomeomorph_halfSpace_of_interior (hm : finrank ℝ E = m + 1) {x : E}
    (hx : x ∈ interior K) :
    ∃ Φ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin (m + 1))), x ∈ Φ.source ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      ∀ y ∈ Φ.source, (y ∈ K ↔ 0 ≤ Φ y 0) := by
  obtain ⟨L⟩ : Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [hm])
  set c : EuclideanSpace ℝ (Fin (m + 1)) := (1 - L x 0) • EuclideanSpace.single 0 1 with hc
  set h := L.toHomeomorph.trans (Homeomorph.addRight c)
  have hS : IsOpen (interior K ∩ {y | 0 < (L y + c) 0}) :=
    isOpen_interior.inter (isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.comp
        (L.continuous.add continuous_const)))
  refine ⟨h.toOpenPartialHomeomorph.restrOpen _ hS, ⟨trivial, hx, ?_⟩,
    (L.contDiff.add contDiff_const).contDiffOn,
    ((L.symm.contDiff.comp (contDiff_id.add contDiff_const)).contDiffOn).congr
      fun y _ => rfl, fun y hy => ?_⟩
  · simp [hc]
  · exact iff_of_true (interior_subset hy.2.1) (show 0 < (L y + c) 0 from hy.2.2).le

end Convex

namespace Manifold

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

omit [FiniteDimensional ℝ E] in
/-- Coordinates of the model domain as a half space give a chart of the manifold with values in
the half space, smooth both ways. -/
theorem exists_halfSpace_chart {p : Y}
    {Φ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin (m + 1)))}
    (hp : extChartAt I p p ∈ Φ.source) (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦ' : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (hK : ∀ y ∈ Φ.source, (y ∈ range I ↔ 0 ≤ Φ y 0)) :
    ∃ c : OpenPartialHomeomorph Y (EuclideanHalfSpace (m + 1)), p ∈ c.source ∧
      ContMDiffOn I (𝓡∂ (m + 1)) ∞ c c.source ∧
      ContMDiffOn (𝓡∂ (m + 1)) I ∞ c.symm c.target := by
  set J := 𝓡∂ (m + 1)
  set e := extChartAt I p
  have hK' : ∀ w : EuclideanHalfSpace (m + 1), J w ∈ Φ.target → Φ.symm (J w) ∈ range I :=
    fun w hw => (hK _ (Φ.map_target hw)).2 (by rw [Φ.right_inv hw]; exact w.2)
  have hJ : ∀ q ∈ e.source ∩ e ⁻¹' Φ.source, Φ (e q) ∈ range J := fun q hq =>
    ⟨⟨Φ (e q), (hK _ hq.2).1 (mem_range_self _)⟩, rfl⟩
  have htgt : ∀ w : EuclideanHalfSpace (m + 1), J w ∈ Φ.target →
      (Φ.symm (J w) ∈ e.target ↔ I.symm (Φ.symm (J w)) ∈ (chartAt H p).target) := fun w hw => by
    simp [e, hK' w hw]
  set s := e.source ∩ e ⁻¹' Φ.source
  set t := {w | J w ∈ Φ.target} ∩ {w | I.symm (Φ.symm (J w)) ∈ (chartAt H p).target}
  have hto : ContMDiffOn I J ∞ (fun q => J.symm (Φ (e q))) s := by
    refine J.contMDiffOn_symm.comp ?_ hJ
    refine hΦ.contMDiffOn.comp ?_ inter_subset_right
    exact contMDiffOn_extChartAt.mono (by rw [← extChartAt_source I]; exact inter_subset_left)
  have hinv : ContMDiffOn J I ∞ (fun w => e.symm (Φ.symm (J w))) t := by
    refine (contMDiffOn_extChartAt_symm p).comp ?_ fun w hw => (htgt w hw.1).2 hw.2
    exact hΦ'.contMDiffOn.comp J.contMDiff.contMDiffOn fun w hw => hw.1
  refine ⟨
    { toFun := fun q => J.symm (Φ (e q))
      invFun := fun w => e.symm (Φ.symm (J w))
      source := s
      target := t
      map_source' := fun q hq => by
        have h1 : J (J.symm (Φ (e q))) = Φ (e q) := J.right_inv (hJ q hq)
        refine ⟨?_, ?_⟩
        · show J (J.symm (Φ (e q))) ∈ Φ.target
          rw [h1]
          exact Φ.map_source hq.2
        · refine (htgt _ ?_).1 ?_ <;> rw [h1]
          · exact Φ.map_source hq.2
          · rw [Φ.left_inv hq.2]
            exact e.map_source hq.1
      map_target' := fun w hw => by
        have h1 := (htgt w hw.1).2 hw.2
        refine ⟨e.map_target h1, ?_⟩
        show e (e.symm (Φ.symm (J w))) ∈ Φ.source
        rw [e.right_inv h1]
        exact Φ.map_target hw.1
      left_inv' := fun q hq => by
        simp only [J.right_inv (hJ q hq), Φ.left_inv hq.2, e.left_inv hq.1]
      right_inv' := fun w hw => by
        simp only [e.right_inv ((htgt w hw.1).2 hw.2), Φ.right_inv hw.1, J.left_inv]
      open_source := (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
        Φ.open_source
      open_target := ContinuousOn.isOpen_inter_preimage
        (I.continuous_symm.comp_continuousOn (hΦ'.continuousOn.comp J.continuous.continuousOn
          fun w hw => hw)) (Φ.open_target.preimage J.continuous) (chartAt H p).open_target
      continuousOn_toFun := hto.continuousOn
      continuousOn_invFun := hinv.continuousOn },
    ⟨mem_extChartAt_source p, hp⟩, hto, hinv⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin m)) S]
  [IsManifold (𝓡 m) ∞ S] {j : S → Y}

/-- About each point of a manifold whose boundary is the image of a smooth embedding of a
manifold of one dimension less, the model domain is a half space in smooth coordinates. -/
theorem exists_halfSpace_coordinates (hm : finrank ℝ E = m + 1) (hj : ContMDiff (𝓡 m) I ∞ j)
    (hje : Topology.IsEmbedding j) (hjr : range j = I.boundary Y)
    (hjd : ∀ x, Injective (mfderiv (𝓡 m) I j x)) (p : Y) :
    ∃ Φ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin (m + 1))), extChartAt I p p ∈ Φ.source ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      ∀ y ∈ Φ.source, (y ∈ range I ↔ 0 ≤ Φ y 0) := by
  rcases I.isInteriorPoint_or_isBoundaryPoint p with hp | hp
  · exact exists_openPartialHomeomorph_halfSpace_of_interior hm hp
  obtain ⟨x, rfl⟩ : p ∈ range j := by
    rw [hjr]
    exact hp
  set e := extChartAt I (j x)
  set c := extChartAt (𝓡 m) x
  set γ := writtenInExtChartAt (𝓡 m) I x j with hγdef
  set V := c.target ∩ c.symm ⁻¹' (j ⁻¹' e.source)
  have hV : IsOpen V := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) ((isOpen_extChartAt_source _).preimage hj.continuous)
  have hcx : c.symm (c x) = x := extChartAt_to_inv x
  have haV : c x ∈ V := ⟨mem_extChartAt_target x, by
    show j (c.symm (c x)) ∈ e.source
    rw [hcx]; exact mem_extChartAt_source (j x)⟩
  have hγa : γ (c x) = e (j x) := by simp [hγdef, writtenInExtChartAt, c, e]
  have hγ : ContDiffOn ℝ ∞ γ V := by
    refine ((contMDiffOn_extChartAt (x := j x)).comp (hj.comp_contMDiffOn
      ((contMDiffOn_extChartAt_symm x).mono inter_subset_left)) fun z hz => ?_).contDiffOn
    rw [← extChartAt_source I]
    exact hz.2
  have hd : Injective (fderiv ℝ γ (c x)) := by
    have h := hjd x
    rw [((hj x).mdifferentiableAt (by simp)).mfderiv] at h
    simp [hγdef, c, writtenInExtChartAt, fderivWithin_univ] at h ⊢
    exact h
  have hbd : ∀ q ∈ e.source, (e q ∈ frontier (range I) ↔ q ∈ I.boundary Y) := fun q hq => by
    rw [extChartAt_source] at hq
    rw [show q ∈ I.boundary Y ↔ I.IsBoundaryPoint q from Iff.rfl,
      I.isBoundaryPoint_iff_not_isInteriorPoint,
      I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H (j x)) hq]
    refine ⟨fun h hi => Set.disjoint_left.1 disjoint_interior_frontier
      ((chartAt H (j x)).interior_extend_target_subset_interior_range hi) h,
      fun h => ⟨subset_closure (mem_range_self _), fun hi => h ?_⟩⟩
    exact (chartAt H (j x)).mem_interior_extend_target ((chartAt H (j x)).map_source hq) hi
  have hnhds : ∀ W ∈ 𝓝 (c x), γ '' W ∈ 𝓝[frontier (range I)] γ (c x) := fun W hW => by
    have h1 : c.source ∩ c ⁻¹' W ∈ 𝓝 x := Filter.inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds hW)
    rw [hje.nhds_eq_comap, Filter.mem_comap] at h1
    obtain ⟨N, hN, hNs⟩ := h1
    have h2 : e.target ∩ e.symm ⁻¹' N ∈ 𝓝[range I] e (j x) := by
      refine Filter.inter_mem (extChartAt_target_mem_nhdsWithin (j x))
        (mem_nhdsWithin_of_mem_nhds ?_)
      refine (continuousAt_extChartAt_symm (j x)).preimage_mem_nhds ?_
      rwa [extChartAt_to_inv]
    rw [hγa]
    refine Filter.mem_of_superset (Filter.inter_mem
      (nhdsWithin_mono _ I.isClosed_range.frontier_subset h2) self_mem_nhdsWithin) ?_
    rintro y ⟨⟨hyt, hyN⟩, hyf⟩
    obtain ⟨s, hs⟩ : e.symm y ∈ range j := by
      rw [hjr, ← hbd _ (e.map_target hyt), e.right_inv hyt]
      exact hyf
    obtain ⟨hsc, hsW⟩ := hNs (show j s ∈ N by rw [hs]; exact hyN)
    refine ⟨c s, hsW, ?_⟩
    show e (j (c.symm (c s))) = y
    rw [c.left_inv hsc, hs, e.right_inv hyt]
  obtain ⟨Φ, hΦ⟩ := I.convex_range.exists_openPartialHomeomorph_halfSpace hm I.isClosed_range
    I.nonempty_interior hV haV hγ hd
    (fun z hz => (hbd _ hz.2).2 (hjr ▸ mem_range_self _)) hnhds
  exact ⟨Φ, hγa ▸ hΦ⟩

/-- **The half-space structure of a manifold with smooth boundary**: a manifold of dimension
`m + 1`, for any model, whose boundary is the image of a smooth embedding of an `m`-manifold has a
smooth structure modelled on the half space for which the identity is smooth both ways. -/
theorem exists_halfSpaceStructure (hm : finrank ℝ E = m + 1) (hj : ContMDiff (𝓡 m) I ∞ j)
    (hje : Topology.IsEmbedding j) (hjr : range j = I.boundary Y)
    (hjd : ∀ x, Injective (mfderiv (𝓡 m) I j x)) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace (m + 1)) Y,
      letI := cs
      IsManifold (𝓡∂ (m + 1)) ∞ Y ∧ ContMDiff (𝓡∂ (m + 1)) I ∞ (id : Y → Y) ∧
        ContMDiff I (𝓡∂ (m + 1)) ∞ (id : Y → Y) := by
  have hex : ∀ p : Y, ∃ c : OpenPartialHomeomorph Y (EuclideanHalfSpace (m + 1)), p ∈ c.source ∧
      ContMDiffOn I (𝓡∂ (m + 1)) ∞ c c.source ∧
      ContMDiffOn (𝓡∂ (m + 1)) I ∞ c.symm c.target := fun p => by
    obtain ⟨Φ, h1, h2, h3, h4⟩ := exists_halfSpace_coordinates hm hj hje hjr hjd p
    exact exists_halfSpace_chart h1 h2 h3 h4
  choose c hpc hc hc' using hex
  let cs : ChartedSpace (EuclideanHalfSpace (m + 1)) Y :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hpc
      chart_mem_atlas := fun p => mem_range_self p }
  refine ⟨cs, ?_⟩
  let _ := cs
  set J := 𝓡∂ (m + 1)
  have hman : IsManifold J ∞ Y := by
    refine isManifold_of_contDiffOn J ∞ Y ?_
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ContMDiffOn.contDiffOn (J.contMDiff.comp_contMDiffOn ?_)
    exact ((hc b).comp ((hc' a).mono inter_subset_left) fun w hw => hw.2).comp
      (J.contMDiffOn_symm.mono inter_subset_right) fun z hz => hz.1
  refine ⟨hman, fun p => ?_, fun p => ?_⟩
  · have h : ContMDiffAt J I ∞ ((c p).symm ∘ c p) p :=
      ((hc' p).contMDiffAt ((c p).open_target.mem_nhds ((c p).map_source (hpc p)))).comp p
        ((contMDiffOn_chart (I := J) (x := p)).contMDiffAt ((c p).open_source.mem_nhds (hpc p)))
    exact h.congr_of_eventuallyEq
      (((c p).eventually_left_inverse (hpc p)).mono fun q hq => hq.symm)
  · have h : ContMDiffAt I J ∞ ((c p).symm ∘ c p) p :=
      ((contMDiffOn_chart_symm (I := J) (x := p)).contMDiffAt
        ((c p).open_target.mem_nhds ((c p).map_source (hpc p)))).comp p
        ((hc p).contMDiffAt ((c p).open_source.mem_nhds (hpc p)))
    exact h.congr_of_eventuallyEq
      (((c p).eventually_left_inverse (hpc p)).mono fun q hq => hq.symm)

end Manifold

end
