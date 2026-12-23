/-
Local pushes: near every interior point of a manifold there is a smooth family of
orientation-preserving diffeomorphisms that moves the point to any nearby point.
-/
import Canon.Surface.MappingClassGroup
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.ChartExtension
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Analysis.BumpTranslation

/-!
# Local pushes

Let `S` be a finite-dimensional Hausdorff smooth manifold, possibly with boundary, with an
orientation `o`.

* `Manifold.Orientation.preserves_of_eq_off_chartBall`: a diffeomorphism of `S` that is the
  identity off the chart preimage of a closed ball, the ball of a larger radius still lying in
  the chart, preserves every orientation.
* `Surface.exists_localPush`: for every interior point `a` there are `ε > 0` and a family `τ v`,
  `v` in the model vector space, of members of `Surface.diffeoGroup o ∅`, smooth in `v` and the
  point together and with smooth family of inverses, such that for `‖v‖ ≤ ε` the map `τ v` moves
  `a` to the point with chart coordinate `v` relative to `a`; moreover `τ 0` is the identity.
  The maps `τ v` are the identity off a compact set of interior points, so they fix the boundary.
-/

open scoped Manifold ContDiff Topology
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A diffeomorphism that is the identity off the chart preimage of a closed ball of radius `ρ`,
where the closed ball of a larger radius `R` still lies in the chart, preserves orientation: the
chart preimage of the open ball of radius `R` is connected and contains points near which the
map is the identity. -/
theorem Manifold.Orientation.preserves_of_eq_off_chartBall (o : Manifold.Orientation I S) {a : S}
    {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (hR : closedBall (extChartAt I a a) R ⊆ (extChartAt I a).target)
    {f : S ≃ₜ S} (hf : ContMDiff I I ∞ f) (hf' : ContMDiff I I ∞ f.symm)
    (hid : ∀ x, x ∉ (extChartAt I a).symm '' closedBall (extChartAt I a a) ρ → f x = x) :
    o.Preserves o f := by
  classical
  set φ := extChartAt I a with hφ
  set c := φ a with hc
  have hKt : closedBall c ρ ⊆ φ.target := (closedBall_subset_closedBall hρR.le).trans hR
  have hKclosed : IsClosed (φ.symm '' closedBall c ρ) :=
    ((isCompact_closedBall c ρ).image_of_continuousOn
      ((continuousOn_extChartAt_symm a).mono hKt)).isClosed
  have hmd : MDifferentiable I I f := hf.mdifferentiable (by simp)
  have hmd' : MDifferentiable I I f.symm := hf'.mdifferentiable (by simp)
  have hloc : ∀ x, x ∉ φ.symm '' closedBall c ρ →
      Manifold.CarriesOrientation (E := E) (E' := E) (o.toFun x) (o.toFun (f x))
        (mfderiv I I f x) := by
    intro x hx
    have hev : (f : S → S) =ᶠ[𝓝 x] id := by
      filter_upwards [hKclosed.isOpen_compl.mem_nhds hx] with z hz using hid z hz
    apply Manifold.Orientation.carriesOrientation_mfderiv_of_eq_id o (hid x hx)
    intro v
    rw [hev.mfderiv_eq, mfderiv_id]
    rfl
  rw [Manifold.Orientation.preserves_iff_carriesOrientation]
  intro x
  by_cases hxK : x ∈ φ.symm '' closedBall c ρ
  · rcases subsingleton_or_nontrivial E with hE | hE
    · have hKa : ∀ z, z ∈ φ.symm '' closedBall c ρ → z = a := by
        rintro z ⟨y, -, rfl⟩
        rw [Subsingleton.elim y c, hc, hφ]
        exact extChartAt_to_inv a
      have hfa : f a = a := by
        by_contra hne
        have h1 : f a ∉ φ.symm '' closedBall c ρ := fun h => hne (hKa _ h)
        exact hne (f.injective (hid _ h1))
      have hxa : x = a := hKa x hxK
      subst hxa
      apply Manifold.Orientation.carriesOrientation_mfderiv_of_eq_id o hfa
      intro v
      exact Subsingleton.elim (α := E) _ _
    · obtain ⟨e, he⟩ := exists_ne (0 : E)
      have hne : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
      have hpos : 0 < (ρ + R) / 2 := by linarith
      set y₁ : E := c + (((ρ + R) / 2) / ‖e‖) • e with hy₁def
      have hy₁ : dist y₁ c = (ρ + R) / 2 := by
        rw [hy₁def, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hpos (norm_pos_iff.2 he)), div_mul_cancel₀ _ hne]
      have hballt : ball c R ⊆ φ.target := ball_subset_closedBall.trans hR
      set U := φ.source ∩ φ ⁻¹' ball c R with hUdef
      have hUopen : IsOpen U := isOpen_extChartAt_preimage' a isOpen_ball
      have hUeq : U = φ.symm '' ball c R :=
        (PartialEquiv.symm_image_eq_source_inter_preimage _ hballt).symm
      have hUconn : IsPreconnected U := by
        rw [hUeq]
        exact (convex_ball c R).isPreconnected.image _
          ((continuousOn_extChartAt_symm a).mono hballt)
      have hy₁ball : y₁ ∈ ball c R := by
        rw [mem_ball, hy₁]
        linarith
      have hx₁U : φ.symm y₁ ∈ U := by
        rw [hUeq]
        exact ⟨y₁, hy₁ball, rfl⟩
      have hx₁K : φ.symm y₁ ∉ φ.symm '' closedBall c ρ := by
        rintro ⟨y, hy, hyy⟩
        have h1 : y = y₁ := φ.symm.injOn (hKt hy) (hballt hy₁ball) hyy
        rw [h1, mem_closedBall, hy₁] at hy
        linarith
      have hxU : x ∈ U := by
        rw [hUeq]
        obtain ⟨y, hy, rfl⟩ := hxK
        exact ⟨y, closedBall_subset_ball hρR hy, rfl⟩
      exact Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected hUopen hUconn
        ((hf.of_le (by simp)).contMDiffOn)
        (fun z _ => Manifold.bijective_mfderiv_of_inverse (hmd z) (hmd' (f z))
          (Filter.Eventually.of_forall f.symm_apply_apply)
          (Filter.Eventually.of_forall f.apply_symm_apply))
        hx₁U (hloc _ hx₁K) hxU
  · exact hloc x hxK

namespace Surface

/-- Local pushes.  Near an interior point `a` of a finite-dimensional Hausdorff manifold there
is a family `τ v` of orientation-preserving diffeomorphisms fixing the boundary, indexed by the
vectors `v` of the model space, smooth in `v` and the point together and with smooth family of
inverses, such that for `‖v‖ ≤ ε` the diffeomorphism `τ v` moves `a` to the point whose
coordinate in the chart at `a` is that of `a` plus `v`; and `τ 0` is the identity. -/
theorem exists_localPush (o : Manifold.Orientation I S) {a : S} (ha : I.IsInteriorPoint a) :
    ∃ (ε : ℝ) (τ : E → S ≃ₜ S), 0 < ε ∧
      closedBall (extChartAt I a a) ε ⊆ (extChartAt I a).target ∧
      (∀ v, τ v ∈ diffeoGroup o ∅) ∧
      ContMDiff (𝓘(ℝ, E).prod I) I ∞ (fun p : E × S => τ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, E).prod I) I ∞ (fun p : E × S => (τ p.1).symm p.2) ∧
      (∀ v, ‖v‖ ≤ ε → τ v a = (extChartAt I a).symm (extChartAt I a a + v)) ∧
      (∀ x, τ 0 x = x) := by
  classical
  set φ := extChartAt I a with hφ
  set c := φ a with hc
  have hnhds : φ.target ∈ 𝓝 c := by
    have h1 : φ.target ∈ 𝓝[range I] c := extChartAt_target_mem_nhdsWithin a
    have h2 : range I ∈ 𝓝 c := range_mem_nhds_isInteriorPoint ha
    rwa [nhdsWithin_eq_nhds.2 h2] at h1
  obtain ⟨R₀, hR₀, hR₀t⟩ := Metric.mem_nhds_iff.1 hnhds
  set R : ℝ := R₀ / 2 with hRdef
  have hR : 0 < R := by positivity
  have hRt : closedBall c R ⊆ φ.target :=
    (closedBall_subset_ball (by rw [hRdef]; linarith)).trans hR₀t
  obtain ⟨ε, T, hε, hTs, hTs', hTid, hTtr, hT0⟩ :=
    BumpTranslation.exists_family c (r := R / 4) (by positivity)
  set K : Set E := closedBall c (R / 2) with hKdef
  have hKR : K ⊆ closedBall c R := closedBall_subset_closedBall (by linarith)
  have hKt : K ⊆ φ.target := hKR.trans hRt
  have hidK : ∀ v y, y ∉ K → T v y = y := by
    intro v y hy
    apply hTid v y
    intro h
    apply hy
    have h2 : (2 : ℝ) * (R / 4) = R / 2 := by ring
    rw [h2] at h
    exact ball_subset_closedBall h
  have hidK' : ∀ v y, y ∉ K → (T v).symm y = y := by
    intro v y hy
    rw [Homeomorph.symm_apply_eq]
    exact (hidK v y hy).symm
  have hmapK : ∀ v y, y ∈ K → T v y ∈ K := by
    intro v y hy
    by_contra h
    have h1 := hidK v _ h
    have h2 := (T v).injective h1
    rw [h2] at h
    exact h hy
  have hmapK' : ∀ v y, y ∈ K → (T v).symm y ∈ K := by
    intro v y hy
    by_contra h
    have h1 := hidK v _ h
    rw [Homeomorph.apply_symm_apply] at h1
    rw [← h1] at h
    exact h hy
  have hG : ContMDiff (𝓘(ℝ, E).prod I) I ∞
      (fun p : E × S => Manifold.chartExtend I a K (fun y => T p.1 y) p.2) :=
    Manifold.contMDiff_chartExtend (isCompact_closedBall _ _) hKt hTs hidK hmapK
  have hG' : ContMDiff (𝓘(ℝ, E).prod I) I ∞
      (fun p : E × S => Manifold.chartExtend I a K (fun y => (T p.1).symm y) p.2) :=
    Manifold.contMDiff_chartExtend (isCompact_closedBall _ _) hKt hTs' hidK' hmapK'
  have hGv : ∀ v, ContMDiff I I ∞ (Manifold.chartExtend I a K (fun y => T v y)) := fun v =>
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have hGv' : ∀ v, ContMDiff I I ∞ (Manifold.chartExtend I a K (fun y => (T v).symm y)) := fun v =>
    hG'.comp (contMDiff_const.prodMk contMDiff_id)
  let τ : E → S ≃ₜ S := fun v =>
    { toFun := Manifold.chartExtend I a K (fun y => T v y)
      invFun := Manifold.chartExtend I a K (fun y => (T v).symm y)
      left_inv := Manifold.chartExtend_chartExtend hKt (hmapK v)
        (fun y => (T v).symm_apply_apply y)
      right_inv := Manifold.chartExtend_chartExtend hKt (hmapK' v)
        (fun y => (T v).apply_symm_apply y)
      continuous_toFun := (hGv v).continuous
      continuous_invFun := (hGv' v).continuous }
  have hτ : ∀ v x, τ v x = Manifold.chartExtend I a K (fun y => T v y) x := fun v x => rfl
  refine ⟨min ε (R / 4), τ, lt_min hε (by positivity), ?_, ?_, hG, hG', ?_, ?_⟩
  · exact (closedBall_subset_closedBall ((min_le_right _ _).trans (by linarith))).trans hRt
  · intro v
    refine ⟨⟨⟨hGv v, hGv' v, ?_⟩, ?_⟩, ?_⟩
    · refine Manifold.Orientation.preserves_of_eq_off_chartBall o (ρ := R / 2) (R := R)
        (by positivity) (by linarith) hRt (hGv v) (hGv' v) ?_
      intro x hx
      exact Manifold.chartExtend_of_notMem hx
    · intro x hx
      apply Manifold.chartExtend_of_notMem
      rintro ⟨y, hy, rfl⟩
      have hyt : y ∈ φ.target := hKt hy
      have hint : y ∈ interior φ.target :=
        interior_maximal (ball_subset_closedBall.trans hRt) isOpen_ball
          (closedBall_subset_ball (by linarith) hy : y ∈ ball c R)
      have hyi : I.IsInteriorPoint (φ.symm y) := by
        rw [I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H a)
          (by rw [← extChartAt_source I]; exact φ.map_target hyt)]
        have e : (chartAt H a).extend I (φ.symm y) = y := φ.right_inv hyt
        rw [e]
        exact hint
      exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 hyi hx
    · exact Set.image_empty _
  · intro v hv
    rw [hτ, Manifold.chartExtend_of_mem_source (hidK v) (mem_extChartAt_source a)]
    rw [hTtr v (hv.trans (min_le_left _ _)) (extChartAt I a a)
      (mem_closedBall_self (by positivity))]
  · intro x
    rw [hτ]
    unfold Manifold.chartExtend
    split_ifs with h
    · show (extChartAt I a).symm (T 0 (extChartAt I a x)) = x
      rw [hT0]
      exact (extChartAt I a).left_inv h.1
    · rfl

end Surface
