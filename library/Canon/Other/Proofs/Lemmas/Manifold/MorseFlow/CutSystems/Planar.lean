import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.Skeleton
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Regions
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleBands.Foot
import Canon.Other.Proofs.Manifold.SphereOrientation

/-!
# The part of the middle surface over the source is planar

The orbits leaving the source cross a small sphere round it once, so their feet form a copy of
this sphere without the finitely many points on branches into saddles.

## Main results

* `HeegaardFlow.MiddleSurface.exists_isEmbedding_sphere`: an embedding of that part of the middle
  surface into the two-sphere with finite complement.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)
  {p : M.carrier} {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))} {r : ℝ}

/-- The points of the middle surface whose orbits come from `p`. -/
def comingFrom (p : M.carrier) : Set m.surface.carrier :=
  {z | Tendsto (fun t => m.collar (z, t)) atBot (𝓝 p)}

/-- The line of the collar over a point is its orbit. -/
theorem collar_eq_flow (z : m.surface.carrier) (t : ℝ) :
    m.collar (z, t) = H.flow t (m.collar (z, 0)) := by
  rw [m.flow_collar, add_zero]

/-- The orbit of the foot of a point is the orbit of the point. -/
theorem foot_mem_comingFrom_iff {x : M.carrier} (hx : x ∈ range m.collar) :
    m.foot x ∈ m.comingFrom p ↔ Tendsto (fun t => H.flow t x) atBot (𝓝 p) := by
  change Tendsto (fun t => m.collar (m.foot x, t)) atBot (𝓝 p) ↔ _
  rw [funext (m.collar_eq_flow (m.foot x)), ← m.flow_eq_collar_foot hx,
    H.toLinearZeroFlow.tendsto_atBot_flow_iff]

/-- The foot in a chart is open off the graphs. -/
theorem isOpen_image_chartFoot {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V)
    (hsub : V ⊆ m.chartDomain φ) : IsOpen (m.chartFoot φ '' V) := by
  have h : m.chartFoot φ '' V = Prod.fst '' (m.collar ⁻¹' (φ.symm '' V)) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨m.coords (φ.symm y), ⟨y, hy, (m.collar_coords (hsub hy).2).symm⟩, rfl⟩
    · rintro ⟨w, ⟨y, hy, e⟩, rfl⟩
      exact ⟨y, hy, by simp only [chartFoot, foot, e, coords_collar]⟩
  rw [h]
  exact isOpenMap_fst _ ((φ.symm.isOpen_image_of_subset_source hV (hsub.trans inter_subset_left)
    ).preimage m.isLocalDiffeomorph.contMDiff.continuous)

omit m in
/-- The flow of a field linear with no negative rate scales. -/
theorem linFlow_zero_index (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    linFlow 0 t y = exp t • y := by
  ext l; simp [morseSign]

omit m in
/-- A vector lies in the cube of radius its norm bound. -/
theorem mem_coordBox_of_norm_le {y : EuclideanSpace ℝ (Fin 3)} (h : ‖y‖ ≤ r) : y ∈ coordBox r :=
  fun l => (PiLp.norm_apply_le y l).trans h

omit m in
/-- The points of a small ball come from the source. -/
theorem tendsto_atBot_symm_of_norm_le (hc : IsLinearChart H.field p 0 φ) (hr : 0 < r)
    (hsub : coordBox r ⊆ φ.target) {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ r) :
    Tendsto (fun t => H.flow t (φ.symm y)) atBot (𝓝 p) := by
  have hb := mem_coordBox_of_norm_le hy
  refine (hc.tendsto_atBot_iff H.isFlow H.contMDiff_field hr hsub).2 ⟨0, ?_⟩
  simp only [H.isFlow.map_zero, φ.right_inv (hsub hb)]
  exact ⟨φ.map_target (hsub hb), hb, fun l hl => absurd (morseSign_eq_neg_one_iff.1 hl) (by omega)⟩

/-- Along a ray in a small ball the orbit does not change. -/
theorem flow_symm_smul (hc : IsLinearChart H.field p 0 φ) (hsub : coordBox r ⊆ φ.target)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ r) {c : ℝ} (hc0 : 0 < c) (hcy : ‖c • y‖ ≤ r) :
    H.flow (log c) (φ.symm y) = φ.symm (c • y) := by
  have e : linFlow 0 (log c) y = c • y := by rw [linFlow_zero_index, exp_log hc0]
  rw [hc.flow_symm H.isFlow H.contMDiff_field hsub (mem_coordBox_of_norm_le hy)
    (e ▸ mem_coordBox_of_norm_le hcy), e]

omit m in
/-- Each orbit meets a small sphere round the source once. -/
theorem eq_of_flow_symm_eq (hc : IsLinearChart H.field p 0 φ) (hsub : coordBox r ⊆ φ.target)
    {y y' : EuclideanSpace ℝ (Fin 3)} (hr : 0 < r) (hy : ‖y‖ = r / 2) (hy' : ‖y'‖ = r / 2) {t : ℝ}
    (h : H.flow t (φ.symm y) = φ.symm y') : y = y' := by
  have key : ∀ {y y'}, ‖y‖ = r / 2 → ‖y'‖ = r / 2 → ∀ t ≤ 0,
      H.flow t (φ.symm y) = φ.symm y' → y = y' := fun {y y'} hy hy' t ht he => by
    have hle : ‖linFlow 0 t y‖ ≤ r := by
      rw [linFlow_zero_index, norm_smul, norm_eq_abs, abs_exp, hy]
      nlinarith [exp_le_one_iff.2 ht]
    rw [hc.flow_symm H.isFlow H.contMDiff_field hsub (mem_coordBox_of_norm_le (by linarith))
      (mem_coordBox_of_norm_le hle)] at he
    have he' := φ.symm.injOn (hsub (mem_coordBox_of_norm_le hle))
      (hsub (mem_coordBox_of_norm_le (show ‖y'‖ ≤ r by linarith))) he
    rw [linFlow_zero_index] at he'
    have hn := congrArg norm he'
    rw [norm_smul, norm_eq_abs, abs_exp, hy, hy', mul_eq_right₀ (by positivity)] at hn
    rw [← he', hn, one_smul]
  rcases le_total t 0 with ht | ht
  · exact key hy hy' t ht h
  · exact (key hy' hy (-t) (neg_nonpos.2 ht) (h ▸ H.isFlow.neg_apply _ _)).symm

/-- The part of the middle surface over the source embeds into the two-sphere with finitely many
points left out. -/
theorem exists_isEmbedding_sphere (hp : p ∈ H.zeros 0) :
    ∃ e : m.comingFrom p → UnitSphere 2, Topology.IsEmbedding e ∧ (range e)ᶜ.Finite := by
  obtain ⟨φ, hc, r, hr, hsub⟩ := H.toLinearZeroFlow.exists_chart_box hp
  set S : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 (r / 2) ∩ m.chartDomain φ
  have hS : ∀ y ∈ S, ‖y‖ = r / 2 := fun y hy => mem_sphere_zero_iff_norm.1 hy.1
  let g : S → m.comingFrom p := fun y => ⟨m.chartFoot φ y, (m.foot_mem_comingFrom_iff y.2.2.2).2
    (tendsto_atBot_symm_of_norm_le hc hr hsub (by linarith [hS _ y.2]))⟩
  have hgc : Continuous g := by
    have hf : ContinuousOn (m.chartFoot φ) (m.chartDomain φ) := fun y hy =>
      (m.contMDiffAt_chartFoot hc.mem_atlas hy).continuousAt.continuousWithinAt
    exact (hf.comp_continuous (f := fun y : S => (y : EuclideanSpace ℝ (Fin 3)))
      continuous_subtype_val fun y => y.2.2).subtype_mk _
  have hgi : Injective g := fun y y' he => Subtype.ext <| by
    obtain ⟨t, ht⟩ := (m.foot_eq_iff y.2.2.2 y'.2.2.2).1 (congrArg Subtype.val he)
    exact eq_of_flow_symm_eq hc hsub hr (hS _ y.2) (hS _ y'.2) ht
  have hgs : Surjective g := by
    rintro ⟨z, hz⟩
    have hz' : Tendsto (fun t => H.flow t (m.collar (z, 0))) atBot (𝓝 p) := by
      rw [← funext (m.collar_eq_flow z)]; exact hz
    obtain ⟨t, h1, h2, -⟩ :=
      (hc.tendsto_atBot_iff H.isFlow H.contMDiff_field (half_pos (half_pos hr))
        (fun y hy => hsub fun l => (hy l).trans (by linarith))).1 hz'
    set y := φ (H.flow t (m.collar (z, 0)))
    have hx : H.flow t (m.collar (z, 0)) ∈ range m.collar := m.flow_mem_range (mem_range_self _) t
    have hy0 : y ≠ 0 := fun e => by
      have : H.flow t (m.collar (z, 0)) = p := φ.injOn h1 hc.mem_source (e.trans hc.map_center.symm)
      exact (m.mem_range_iff.1 (this ▸ hx)).1 (.inl hp)
    have hyn : ‖y‖ ≤ r := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, sqrt_le_left hr.le]
      simp only [norm_eq_abs]
      have := fun l => pow_le_pow_left₀ (abs_nonneg _) (h2 l) 2
      nlinarith [this 0, this 1, this 2]
    set c := r / 2 / ‖y‖
    have hc0 : 0 < c := div_pos (by positivity) (norm_pos_iff.2 hy0)
    have hn : ‖c • y‖ = r / 2 := by
      rw [norm_smul, norm_eq_abs, abs_of_pos hc0, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy0)]
    have hfl := flow_symm_smul hc hsub hyn hc0 (by linarith)
    rw [φ.left_inv h1] at hfl
    refine ⟨⟨c • y, mem_sphere_zero_iff_norm.2 hn, hsub (mem_coordBox_of_norm_le (by linarith)),
      show φ.symm (c • y) ∈ _ from hfl ▸ m.flow_mem_range hx _⟩, Subtype.ext ?_⟩
    change m.foot (φ.symm (c • y)) = z
    rw [← hfl, m.foot_flow hx, m.foot_flow (mem_range_self _), foot, coords_collar]
  have hgo : IsOpenMap g := by
    intro U hU
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
    set V : Set (EuclideanSpace ℝ (Fin 3)) := m.chartDomain φ ∩
      ((Metric.ball 0 r \ {0}) ∩ (fun y => (r / 2 / ‖y‖) • y) ⁻¹' O)
    have hV : IsOpen V := m.isOpen_chartDomain.inter <| ContinuousOn.isOpen_inter_preimage
      (fun y hy => ((continuousAt_const.div continuous_norm.continuousAt
        (norm_ne_zero_iff.2 hy.2)).smul continuousAt_id).continuousWithinAt)
      (Metric.isOpen_ball.sdiff isClosed_singleton) hO
    refine isOpen_induced_iff.2 ⟨_, m.isOpen_image_chartFoot hV inter_subset_left,
      Subset.antisymm ?_ ?_⟩
    · rintro z ⟨y, ⟨hyd, ⟨hyb, hy0⟩, hyO⟩, e⟩
      have hyb' := (mem_ball_zero_iff.1 hyb).le
      set c := r / 2 / ‖y‖
      have hc0 : 0 < c := div_pos (by positivity) (norm_pos_iff.2 hy0)
      have hn : ‖c • y‖ = r / 2 := by
        rw [norm_smul, norm_eq_abs, abs_of_pos hc0, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy0)]
      have hfl := flow_symm_smul hc hsub hyb' hc0 (by linarith)
      refine ⟨⟨c • y, mem_sphere_zero_iff_norm.2 hn, hsub (mem_coordBox_of_norm_le (by linarith)),
        show φ.symm (c • y) ∈ _ from hfl ▸ m.flow_mem_range hyd.2 _⟩, hyO, Subtype.ext ?_⟩
      change m.foot (φ.symm (c • y)) = z.1
      rw [← hfl, m.foot_flow hyd.2]
      exact e
    · rintro _ ⟨⟨y, hy⟩, hyO, rfl⟩
      refine ⟨y, ⟨hy.2, ⟨mem_ball_zero_iff.2 (by linarith [hS _ hy]), fun e => ?_⟩, ?_⟩, rfl⟩
      · have := hS _ hy
        rw [mem_singleton_iff.1 e, norm_zero] at this
        linarith
      · change (r / 2 / ‖y‖) • y ∈ O
        rwa [hS _ hy, div_self (by positivity), one_smul]
  let G : S ≃ₜ m.comingFrom p :=
    (Equiv.ofBijective g ⟨hgi, hgs⟩).toHomeomorphOfContinuousOpen hgc hgo
  let s : S → UnitSphere 2 := fun y => ⟨(2 / r) • (y : EuclideanSpace ℝ (Fin 3)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_abs, abs_of_pos (by positivity), hS _ y.2]
    field_simp⟩
  have hs : Topology.IsEmbedding s :=
    ((Homeomorph.smulOfNeZero (2 / r) (by positivity)).isEmbedding.comp
      Topology.IsEmbedding.subtypeVal).codRestrict _ _
  refine ⟨s ∘ G.symm, hs.comp G.symm.isEmbedding, ?_⟩
  rw [range_comp, G.symm.surjective.range_eq, image_univ]
  -- The missing points lie on the finitely many branches into saddles.
  have hex : ∀ q : H.zeros 1, ∃ ψ : Set M.carrier, ψ.Finite ∧ ∀ x ≠ q.1,
      Tendsto (fun t => H.flow t x) atTop (𝓝 q.1) → ∃ y ∈ ψ, ∃ t, H.flow t y = x := fun q => by
    obtain ⟨ψ⟩ := LinearZeroFlow.exists_linearRestPoint (H := H.toLinearZeroFlow)
      (d := -1) (.inr rfl) q.2
    refine ⟨(fun a => ψ.toFun (a, 0)) '' Metric.sphere 0 ψ.radius,
      (LinearZeroFlow.finite_sphere_expanded fun l l' hl hl' => ?_).image _, fun x hne hx => ?_⟩
    · rw [morseSign_eq_neg_one_iff] at hl hl'
      exact Fin.ext (by omega)
    · obtain ⟨t, a, ha, e⟩ := ψ.exists_sphere_eq_of_tendsto_atBot hne
        (by simpa [Function.comp_def] using hx.comp tendsto_neg_atBot_atTop)
      exact ⟨_, ⟨a, mem_sphere_zero_iff_norm.2 ha, rfl⟩, -1 * t, e⟩
  choose ψ hψf hψ using hex
  set N : Set M.carrier := ⋃ q, ψ q
  set T : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y | ‖y‖ = r / 2 ∧ ∃ x ∈ N, ∃ t, H.flow t x = φ.symm y}
  have hT : T.Finite := by
    have h : T = ⋃ x ∈ N, {y | ‖y‖ = r / 2 ∧ ∃ t, H.flow t x = φ.symm y} := by
      ext y; simp [T]
    rw [h]
    refine (finite_iUnion hψf).biUnion fun x _ => Set.Subsingleton.finite ?_
    rintro y ⟨hy, t, ht⟩ y' ⟨hy', t', ht'⟩
    exact eq_of_flow_symm_eq hc hsub hr hy hy' (t := t' - t)
      (by rw [← ht, ← H.isFlow.map_add, sub_add_cancel, ht'])
  refine (hT.preimage (f := fun u : UnitSphere 2 => (r / 2) • (u : EuclideanSpace ℝ (Fin 3)))
    (Injective.injOn ((smul_right_injective _ (by positivity)).comp Subtype.val_injective))).subset
      fun u hu => ?_
  have hn : ‖(r / 2) • (u : EuclideanSpace ℝ (Fin 3))‖ = r / 2 := by
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, norm_eq_abs, abs_of_pos (by positivity)]
  set y := (r / 2) • (u : EuclideanSpace ℝ (Fin 3))
  have hlim := tendsto_atBot_symm_of_norm_le hc hr hsub (y := y) (by linarith)
  have hyt := hsub (mem_coordBox_of_norm_le (show ‖y‖ ≤ r by linarith))
  have hne : φ.symm y ≠ p := fun e => by
    have h := congrArg φ e
    rw [φ.right_inv hyt, hc.map_center] at h
    rw [h, norm_zero] at hn
    linarith
  have hfix : ∀ i, φ.symm y ∉ H.zeros i := fun i hi => hne <| tendsto_nhds_unique
    (tendsto_const_nhds.congr fun t => (H.toLinearZeroFlow.flow_zero_eq hi t).symm) hlim
  have hlow : φ.symm y ∈ H.lowGraph := by
    by_contra hl
    refine hu ⟨⟨y, mem_sphere_zero_iff_norm.2 hn, hyt, m.mem_range_iff.2 ⟨hl, ?_⟩⟩,
      Subtype.ext ?_⟩
    · rintro (h | ⟨q, hq, h⟩)
      · exact hfix 3 h
      · exact LinearZeroFlow.notMem_zeros_of_le_one zero_le_one le_rfl hp
          (tendsto_nhds_unique h hlim ▸ hq)
    · change (2 / r) • ((r / 2) • (u : EuclideanSpace ℝ (Fin 3))) = u
      rw [smul_smul, show 2 / r * (r / 2) = 1 by field_simp, one_smul]
  rcases hlow with h | ⟨q, hq, h⟩
  · exact absurd h (hfix 0)
  · obtain ⟨x, hx, t, ht⟩ := hψ ⟨q, hq⟩ _ (fun e => hfix 1 (by rw [e]; exact hq)) h
    exact ⟨hn, x, mem_iUnion_of_mem _ hx, t, ht⟩

end Canon.HeegaardFlow.MiddleSurface
