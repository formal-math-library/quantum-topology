/-
The surface up to the zeros of the field comes to rest.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.SteadySections
import Canon.Lemmas.SeibergWitten.VortexEnd.ContinuedSection
import Canon.Lemmas.SeibergWitten.VortexEnd.LateSection
import Canon.Lemmas.SeibergWitten.VortexEnd.MovingSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.StaticSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.StillPieces
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatLineSection
import Canon.Lemmas.SeibergWitten.ZeroLine.StartTurn

/-!
# The surface up to the zeros of the field

A surface may end on the zeros of a field. Near these zeros nothing moves, and it consists of the
lines on which the field has the direction of the line; elsewhere it is the set of zeros of a
section. Off the zeros of the field this surface comes to rest at both ends, if the section does.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.isSteadySurface`.
-/

open Complex Filter Function Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.MovingPath SeibergWitten.VortexLine
open SeibergWitten.VortexSurface SeibergWitten.ZeroLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*} {N : StillSet he u J}

/-- The field of a still set is smooth near its domain. -/
theorem StillSet.eventually_contMDiffAt {y : Y} (hy : y ∈ N.domain) :
    ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ N.field z := by
  rcases hy with hy | hy
  · exact (eventually_nhdsSet_iff_forall.1 N.eventually_vacuum y hy).mono fun z hz => hz.1
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hy
    have hZ := (N.chart j).isFlatLine
    have hf := hZ.isFlatRegion
    have hpD := (N.chart j).closure_subset hp
    filter_upwards [(hf.isOpen_image he hf.isOpen subset_rfl).mem_nhds ⟨p, hpD, rfl⟩]
    rintro _ ⟨q, hq, rfl⟩
    refine ((contDiff_field hZ.contDiff (N.chart j).line (N.chart j).side
      (N.chart j).rate).contDiffAt.comp_contMDiffAt
      (hf.contMDiffAt_invFunOn he hZ.injOn hq)).congr_of_eventuallyEq ?_
    filter_upwards [(hf.isOpen_image he hf.isOpen subset_rfl).mem_nhds ⟨q, hq, rfl⟩]
    rintro _ ⟨q, hq, rfl⟩
    rw [comp_apply, hZ.injOn.leftInvOn_invFunOn hq, hZ.field_apply q hq]

variable (N) in
/-- The parts of the lines on which the field has the direction of the line. -/
private def rays : Set Y :=
  {y | ∃ j t, (t, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length t ∧
    (N.chart j).toFun (t, 0) = y}

/-- The field on a line. -/
private theorem field_line {F : Y → Fin 3 → ℝ} (Z : FlatChart he u F) {t : ℝ}
    (ht : (t, 0) ∈ Z.source) : F (Z.toFun (t, 0)) = Z.length t • Z.line := by
  rw [Z.isFlatLine.field_apply _ ht]
  simp [acrossField]

/-- The normal section of a line is zero on the line. -/
private theorem alphaPart_line {F : Y → Fin 3 → ℝ} (Z : FlatChart he u F) :
    alphaPart Z.line Z.spin Z.spinor = 0 := by
  rw [alphaPart, Z.imQ_line_mul_spinor, neg_mul, mul_assoc, imQ_mul_self_of_dotProduct_self
    Z.isFlatLine.isFlatFrame.spinorDirection]
  simp

/-- Points of the coordinates on the lines. -/
private theorem snd_eq_zero_of_mem_rays {j : J} {p : ℝ × ℂ} (hp : p ∈ (N.chart j).source)
    (h : (N.chart j).toFun p ∈ rays N) : p.2 = 0 ∧ 0 < (N.chart j).length p.1 := by
  obtain ⟨i, t, ht, hl, h1⟩ := h
  have ht' := (N.chart i).closure_subset (subset_closure ht)
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (N.disjoint hij) ⟨_, ht', h1⟩ ⟨p, hp, rfl⟩
  obtain rfl := (N.chart i).isFlatLine.injOn ht' hp h1
  exact ⟨rfl, hl⟩

/-- Unit vectors with positive multiples that are equal. -/
private theorem eq_of_smul_eq {a b : ℝ} {x y : Fin 3 → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (h : a • x = b • y) : x = y := by
  have h1 := congrArg (fun x => x ⬝ᵥ x) h
  simp only [smul_dotProduct, dotProduct_smul, hx, hy, smul_eq_mul, mul_one] at h1
  obtain rfl := (mul_self_inj_of_nonneg ha.le hb.le).1 h1
  exact smul_right_injective _ ha.ne' h

/-- The continuations of the lines do not meet the core. -/
theorem StillSet.notMem_core_of_mem_source {j : J} {t : ℝ} (ht : (t, 0) ∈ (N.chart j).source)
    (hl : 0 < (N.chart j).length t) : (N.chart j).toFun (t, 0) ∉ N.core := by
  intro hy
  have hZ := (N.chart j).isFlatLine
  obtain ⟨v, l, r, hl', -, hv, h1, h2⟩ :=
    (N.eventually_eq_smul j).self_of_nhdsSet _ hy ⟨_, ht, rfl⟩
  rw [field_line _ ht] at h1
  rw [← eq_of_smul_eq hl hl' hZ.isFlatRegion.dotProduct_line hv h1, hZ.direction_eq _ ht,
    alphaPart_line, smul_zero] at h2
  exact (N.eventually_vacuum.self_of_nhdsSet _ hy).2.2.1 h2

/-- The lines do not meet the core. -/
theorem StillSet.notMem_core {j : J} {t : ℝ} (ht : (t, 0) ∈ (N.chart j).region)
    (hl : 0 < (N.chart j).length t) : (N.chart j).toFun (t, 0) ∉ N.core :=
  N.notMem_core_of_mem_source ((N.chart j).closure_subset (subset_closure ht)) hl

/-- The direction of a positive multiple of a unit vector. -/
private theorem inv_sqrt_smul_eq {x w : Fin 3 → ℝ} {l : ℝ} (hl : 0 < l) (hw : w ⬝ᵥ w = 1)
    (h : x = l • w) : (√(x ⬝ᵥ x))⁻¹ • x = w := by
  rw [h, smul_dotProduct, dotProduct_smul, hw, smul_eq_mul, smul_eq_mul, mul_one,
    Real.sqrt_mul_self hl.le, inv_smul_smul₀ hl.ne']

variable {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {V : Set Y} {σ : ℝ → Y → ℍ[ℝ]}

section Continued

variable (h : N.IsContinued V v μ σ) (hμ : ∀ t y, 0 < μ t y)
  (hσ : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))

include h hμ hσ

/-- Off `V` the field of a still set is a multiple of the moving field. -/
theorem StillSet.IsContinued.field_eq {y : Y} (hy : y ∈ N.domain) (hV : y ∉ V) (t : ℝ) :
    N.field y = μ t y • v t y := by
  rcases hy with hy | hy
  · obtain ⟨c, hc, h1⟩ := h.exists_vacuum_eq
    obtain ⟨h2, h3⟩ := h1.self_of_nhdsSet y ⟨hy, hV⟩ t
    obtain ⟨-, -, -, h4⟩ := N.eventually_vacuum.self_of_nhdsSet y hy
    have h5 : ‖σ t y‖ ≠ 0 := (hc.trans_le h2).ne'
    have h6 : imQ (N.field y) = imQ (μ t y • v t y) := by
      rw [← h4, h3, Quaternion.star_smul, smul_mul_assoc, smul_mul_smul_comm, ← hσ, mul_assoc,
        Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, Quaternion.mul_coe_eq_smul,
        smul_smul, div_mul_div_comm, Real.mul_self_sqrt (hμ t y).le,
        div_mul_cancel₀ _ (mul_ne_zero h5 h5)]
      exact (map_smul imQCLM _ _).symm
    ext i
    fin_cases i
    exacts [congrArg QuaternionAlgebra.imI h6, congrArg QuaternionAlgebra.imJ h6,
      congrArg QuaternionAlgebra.imK h6]
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hy
    exact ((h.eventually_eq j p hp hV).self_of_nhds t).1

variable (hv : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hv

/-- Off `V` the direction of the field is the moving field. -/
theorem StillSet.IsContinued.unitField_eq {y : Y} (hV : y ∉ V) (t : ℝ) :
    N.unitField v t y = v t y := by
  rw [StillSet.unitField]
  split_ifs with hy
  · exact inv_sqrt_smul_eq (hμ t y) (hv t y) (h.field_eq hμ hσ hy hV t)
  · rfl

omit hσ in
/-- On the closed lines the section is zero. -/
theorem StillSet.IsContinued.eq_zero_of_mem_closure {j : J} {s : ℝ}
    (hs : (s, 0) ∈ closure (N.chart j).region) (hl : 0 < (N.chart j).length s)
    (hV : (N.chart j).toFun (s, 0) ∉ V) (t : ℝ) : σ t ((N.chart j).toFun (s, 0)) = 0 := by
  have hs' := (N.chart j).closure_subset hs
  have hZ := (N.chart j).isFlatLine
  obtain ⟨h1, h2⟩ := (h.eventually_eq j (s, 0) hs hV).self_of_nhds t
  rw [field_line _ hs'] at h1
  rw [h2, ← eq_of_smul_eq hl (hμ _ _) hZ.isFlatRegion.dotProduct_line (hv _ _) h1,
    hZ.direction_eq _ hs', alphaPart_line, smul_zero]

omit hσ in
/-- On the lines the section is zero. -/
theorem StillSet.IsContinued.eq_zero_of_length_pos {j : J} {s : ℝ}
    (hs : (s, 0) ∈ (N.chart j).region) (hl : 0 < (N.chart j).length s)
    (hV : (N.chart j).toFun (s, 0) ∉ V) (t : ℝ) : σ t ((N.chart j).toFun (s, 0)) = 0 :=
  h.eq_zero_of_mem_closure hμ hv (subset_closure hs) hl hV t

omit hσ in
/-- In the interior of the domain the surface consists of the lines. -/
private theorem mem_surface_iff (hN : N.IsSlow 1) {Z : Set (ℝ × Y)} {t : ℝ} {y : Y}
    (hy : y ∈ interior N.core ∪ ⋃ j, (N.chart j).toFun '' (N.chart j).region)
    (hZ : (t, y) ∈ Z → y ∉ V → ∀ c > 0, ∃ s, ‖σ s y‖ < c) :
    (t, y) ∈ N.surface V Z ↔ y ∈ rays N := by
  refine ⟨fun h1 => h1.elim (fun ⟨h2, hV⟩ => ?_) id, .inr⟩
  rcases hy with hy | hy
  · obtain ⟨c, hc, h3⟩ := h.exists_vacuum_eq
    obtain ⟨s, hs⟩ := hZ h2 hV c hc
    exact absurd (h3.self_of_nhdsSet y ⟨interior_subset hy, hV⟩ s).1 hs.not_ge
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hy
    have hp' := (N.chart j).closure_subset (subset_closure hp)
    have h3 : σ 0 ((N.chart j).toFun p) = 0 := by
      by_contra h3
      obtain ⟨s, hs⟩ := hZ h2 hV _ (norm_pos_iff.2 h3)
      rw [h.apply_eq hv hμ (subset_closure hp) hV] at hs
      exact lt_irrefl _ hs
    obtain ⟨h4, h5⟩ := (h.eventually_eq j p (subset_closure hp) hV).self_of_nhds 0
    rw [h3, (N.chart j).isFlatLine.direction_eq p hp', eq_comm, smul_eq_zero_iff_right (inv_ne_zero
      (norm_ne_zero_iff.2 (N.chart j).isFlatLine.rate_ne_zero))] at h5
    rw [(N.chart j).eq_line_of_alphaPart_eq_zero (hv _ _) h5] at h4
    have h6 := (N.chart j).snd_eq_zero hp' h4 (by simpa using (hN j).1 p.1)
    obtain ⟨s, z⟩ := p
    obtain rfl : z = 0 := h6
    refine ⟨j, s, hp, ?_, rfl⟩
    have h7 := (N.chart j).dotProduct_line hp'
    rw [h4, smul_dotProduct, (N.chart j).isFlatLine.isFlatRegion.dotProduct_line, smul_eq_mul,
      mul_one] at h7
    exact h7 ▸ hμ _ _

end Continued

section Static

variable [T2Space Y] [CompactSpace Y] {ι : Type*} [Finite ι] (T : ι → LinearTube e)
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

/-- The direction of a field is smooth where the field is not zero. -/
private theorem exists_direction {y : Y} (hy : y ∈ N.domain) (h0 : N.field y ≠ 0) :
    ∃ f : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f ∧ ∀ᶠ z in 𝓝 y,
      f z = (√(N.field z ⬝ᵥ N.field z))⁻¹ • N.field z ∧ f z ⬝ᵥ f z = 1 := by
  have h1 := N.eventually_contMDiffAt hy
  have h2 := h1.self_of_nhds.continuousAt.eventually_ne h0
  have h3 {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)).lt_of_ne' fun h =>
      hx (dotProduct_self_eq_zero.1 h)
  have h4 : ContDiff ℝ ∞ fun x : Fin 3 → ℝ => x ⬝ᵥ x := by
    simp only [dotProduct]
    fun_prop
  have h5 : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun z => (√(N.field z ⬝ᵥ N.field z))⁻¹ • N.field z) z := by
    filter_upwards [h1, h2] with z hz hz0
    exact (((h4.contDiffAt.sqrt (h3 hz0).ne').inv (Real.sqrt_ne_zero'.2 (h3 hz0))).smul
      contDiffAt_id).comp_contMDiffAt hz
  obtain ⟨f, hf, hf'⟩ := exists_contMDiff_eventuallyEq h5
  refine ⟨f, hf, ?_⟩
  filter_upwards [hf', h2] with z hz hz0
  refine ⟨hz, ?_⟩
  rw [hz, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt (h3 hz0).le, inv_mul_cancel₀ (h3 hz0).ne']

omit [T2Space Y] [CompactSpace Y] in
/-- Neighbourhoods in the coordinates. -/
private theorem eventually_chart {j : J} {p : ℝ × ℂ} (hp : p ∈ (N.chart j).source) {P : Y → Prop} :
    (∀ᶠ z in 𝓝 ((N.chart j).toFun p), P z) ↔ ∀ᶠ q in 𝓝 p, P ((N.chart j).toFun q) := by
  rw [← ((N.chart j).isFlatLine.isFlatRegion.isLocalDiffeomorphAt (he := he) hp).map_nhds_eq',
    eventually_map]

omit [T2Space Y] [CompactSpace Y] in
/-- Points off the lines where the field is not zero are away from the lines. -/
private theorem eventually_notMem_rays {y : Y}
    (hy : y ∈ interior N.core ∪ ⋃ j, (N.chart j).toFun '' (N.chart j).region)
    (h0 : N.field y ≠ 0) (hy0 : y ∉ rays N) : ∀ᶠ z in 𝓝 y, z ∉ rays N := by
  rcases hy with hy | hy
  · filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    rintro ⟨j, t, ht, hl, rfl⟩
    exact N.notMem_core ht hl (interior_subset hz)
  obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hy
  have hp' := (N.chart j).closure_subset (subset_closure hp)
  have hZ := (N.chart j).isFlatLine
  rw [eventually_chart hp']
  by_cases h1 : p.2 = 0
  · obtain ⟨t, z⟩ := p
    obtain rfl : z = 0 := h1
    have h2 : (N.chart j).length t < 0 := by
      refine lt_of_le_of_ne (not_lt.1 fun h2 => hy0 ⟨j, t, hp, h2, rfl⟩) fun h2 => h0 ?_
      rw [field_line _ hp', h2, zero_smul]
    filter_upwards [hZ.isFlatRegion.isOpen.mem_nhds hp', (hZ.contDiff.continuous.comp
      continuous_fst).continuousAt.eventually (gt_mem_nhds h2)] with q hq hq' h3
    exact lt_asymm hq' (snd_eq_zero_of_mem_rays hq h3).2
  · filter_upwards [hZ.isFlatRegion.isOpen.mem_nhds hp', continuousAt_snd.eventually_ne h1]
      with q hq hq' h3
    exact hq' (snd_eq_zero_of_mem_rays hq h3).1

include hdir hn

/-- Near points where the field is not zero the lines are the zeros of a section that does not
move. -/
private theorem exists_section {y : Y}
    (hy : y ∈ interior N.core ∪ ⋃ j, (N.chart j).toFun '' (N.chart j).region)
    (h0 : N.field y ≠ 0) {f : Y → Fin 3 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f)
    (hfN : ∀ᶠ z in 𝓝 y, f z = (√(N.field z ⬝ᵥ N.field z))⁻¹ • N.field z ∧ f z ⬝ᵥ f z = 1) :
    ∃ s : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s ∧ ∀ᶠ z in 𝓝 y, (s z = 0 ↔ z ∈ rays N) ∧
      IsSectionAt he u f T 0 (univ ×ˢ {z | s z = 0}) (fun _ => s) (0, z) := by
  by_cases hy0 : y ∈ rays N
  · obtain ⟨j, t, ht, hl, rfl⟩ := hy0
    have ht' := (N.chart j).closure_subset (subset_closure ht)
    have hZ := (N.chart j).isFlatLine
    have hl' : ∀ᶠ p : ℝ × ℂ in 𝓝 (t, 0), 0 < (N.chart j).length p.1 :=
      (hZ.contDiff.continuous.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hl)
    obtain ⟨s, hs, h1⟩ := hZ.isFlatRegion.exists_isSectionAt (he := he) hZ.injOn hdir
      hZ.isFlatFrame.spinorDirection hZ.direction_eq hf ht' (T := T) (by
        filter_upwards [(eventually_chart ht').1 hfN, hl', hZ.isFlatRegion.isOpen.mem_nhds ht']
          with p h1 h2 h3
        refine ⟨h1.2, fun h4 => ?_⟩
        obtain ⟨r, z⟩ := p
        obtain rfl : z = 0 := h4
        rw [h1.1, inv_sqrt_smul_eq h2 hZ.isFlatRegion.dotProduct_line (field_line _ h3)])
    refine ⟨s, hs, (eventually_chart ht').2 ?_⟩
    filter_upwards [h1, hl', (N.chart j).isOpen_region.mem_nhds ht] with p h2 h3 h4
    refine ⟨h2.1.trans ⟨fun h5 => ?_, fun h5 => (snd_eq_zero_of_mem_rays ((N.chart j).closure_subset
      (subset_closure h4)) h5).1⟩, h2.2⟩
    obtain ⟨r, z⟩ := p
    obtain rfl : z = 0 := h5
    exact ⟨j, r, h4, h3, rfl⟩
  · obtain ⟨a, ha⟩ := LargeField.exists_alphaPart_ne_zero (f y) (direction he u y)
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z => alphaPart (f z) (direction he u z) a := by
      have h2 := (contDiff_alphaCLM.comp_contMDiff (hf.prodMk_space hdir)).clm_apply
        (contMDiff_const (c := a))
      exact h2.congr fun z => (alphaCLM_apply _ _ _).symm
    refine ⟨_, h1, ?_⟩
    have h2 := h1.continuous.continuousAt.eventually_ne ha
    filter_upwards [h2.eventually_nhds, hfN.eventually_nhds, eventually_notMem_rays hy h0 hy0]
      with z b1 b2 b3
    have b4 : Tendsto (fun q : ℝ × Y => q.2) (𝓝 (0, z)) (𝓝 z) := continuousAt_snd
    refine ⟨iff_of_false b1.self_of_nhds b3, isMovingSectionAt_of_ne_zero ?_ b1.self_of_nhds
      fun i t hk => absurd rfl hk⟩
    filter_upwards [b4.eventually b1, b4.eventually b2] with q c1 c2
    exact ⟨h1.comp contMDiff_snd q, imQ_mul_alphaPart c2.2 (hn _), fun h3 => c1 h3.2⟩

end Static

section Surface

variable [T2Space Y] [CompactSpace Y] {ι : Type*} [Finite ι] {T : ι → LinearTube e} {k : ι → ℕ}
  {Z : Set (ℝ × Y)} {p : ℝ × Y}

omit [CompactSpace Y] in
/-- The domain of a still set is closed. -/
private theorem isClosed_domain [Finite J] : IsClosed N.domain :=
  N.isCompact_core.isClosed.union (isClosed_iUnion_of_finite fun j =>
    ((N.chart j).isCompact_closure.image_of_continuousOn
      ((N.chart j).isFlatLine.isFlatRegion.contMDiffOn.continuousOn.mono
        (N.chart j).closure_subset)).isClosed)

omit [T2Space Y] [CompactSpace Y] [Finite ι] in
/-- Off the cores of the tubes the multiplicities do not matter. -/
theorem _root_.SeibergWitten.VortexSurface.IsMovingSectionAt.of_notMem_core
    (h : IsMovingSectionAt he u T k Z v σ p) (hp : ∀ᶠ q in 𝓝 p, ∀ i t, q.2 ≠ T i (t, 0))
    (k' : ι → ℕ) : IsMovingSectionAt he u T k' Z v σ p := by
  refine ⟨h.eventually_contMDiffAt, h.eventually_imQ_mul, ?_, h.eventually_defect, h.exists_ne_zero,
    fun i t _ ht => absurd ht (hp.self_of_nhds i t)⟩
  filter_upwards [h.eventually_eq_zero_iff, hp] with q hq hq'
  rw [hq]
  exact or_congr Iff.rfl
    (iff_of_false (fun ⟨i, t, _, h⟩ => hq' i t h) fun ⟨i, t, _, h⟩ => hq' i t h)

omit [CompactSpace Y] in
/-- The points where the field is not zero, off the cores, are an open set. -/
theorem StillSet.isOpen_offZeros [Finite J] : IsOpen (N.offZeros T) := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  have h1 : ∀ᶠ z in 𝓝 y, ∀ i t, T i (t, 0) ≠ z := by
    have h2 : Tendsto (fun z : Y => ((0 : ℝ), z)) (𝓝 y) (𝓝 (0, y)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [h2.eventually (eventually_notMem_core (T := T) (k := fun _ => 1) (p := (0, y))
      fun i t _ ht => hy.2 i t ht.symm)] with z hz i t ht
    exact hz i t one_ne_zero ht.symm
  by_cases hyN : y ∈ N.domain
  · filter_upwards [h1, (N.eventually_contMDiffAt hyN).self_of_nhds.continuousAt.eventually_ne
      (hy.1 hyN)] with z hz hz' using ⟨fun _ => hz', hz⟩
  · filter_upwards [h1, isClosed_domain.isOpen_compl.mem_nhds hyN] with z hz hz'
      using ⟨fun h => absurd h hz', hz⟩

omit [T2Space Y] [CompactSpace Y] [Finite ι] [IsManifold (𝓡 3) ∞ Y] in
/-- **In the tubes the limit of the section** is a power of the coordinate, up to phases. -/
theorem IsSheetedEnd.exists_tendsto {ν : ι → ℝ} {ς : ℝ} {m : ι → ℕ}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} (h : IsSheetedEnd T ν ς a σ) :
    ∃ d : ι → ℤ, ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 2 →
      Tendsto (fun s => σ (ς * s) (T i p)) atTop (𝓝 (orbitSpinor
        (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * p.2 ^ m i))) := by
  obtain ⟨c, d, S, hS⟩ := h
  refine ⟨d, fun i p hp => ?_⟩
  obtain ⟨hc, -, h1⟩ := hS i
  have h2 : Tendsto (fun s => endPolynomial (T i) (c i) s p) atTop (𝓝 (p.2 ^ m i)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (g := fun s => ‖∑ j, c i j (s, p.1) * p.2 ^ (j : ℕ)‖) (fun s => ?_)
        (Metric.tendsto_nhds.2 fun ε hε => ?_))
    · rw [endPolynomial, add_sub_cancel_left, norm_smul, LinearTube.cutoff,
        Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    · filter_upwards [eventually_norm_sum_le hc ((T i).radius / 2) (half_pos hε)] with s hs
      rw [dist_zero_right, norm_norm]
      exact (hs p hp).trans_lt (half_lt_self hε)
  refine Tendsto.congr' ?_ ((contDiff_orbitSpinor.continuous.tendsto _).comp (h2.const_mul
    (exp (2 * Real.pi * I * d i * p.1 / (T i).period))))
  filter_upwards [eventually_gt_atTop S] with s hs using (h1 s p hs hp).symm

omit [T2Space Y] [CompactSpace Y] [Finite ι] [IsManifold (𝓡 3) ∞ Y] in
/-- In the tubes the limit of the section has no zeros off the cores. -/
theorem IsSheetedEnd.ne_zero {ν : ι → ℝ} {ς : ℝ} {m : ι → ℕ}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} (h : IsSheetedEnd T ν ς a σ) {i : ι} {p : ℝ × ℂ}
    (hp : ‖p.2‖ < (T i).radius / 2) (hp0 : p.2 ≠ 0) {x : ℍ[ℝ]}
    (hx : Tendsto (fun t => σ (ς * t) (T i p)) atTop (𝓝 x)) : x ≠ 0 := by
  obtain ⟨d, hd⟩ := h.exists_tendsto
  rw [tendsto_nhds_unique hx (hd i p hp), ← norm_ne_zero_iff, norm_orbitSpinor, norm_ne_zero_iff]
  exact mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ hp0)

omit [Finite ι] in
/-- The limit of a uniformly transverse section is transverse. -/
theorem isTransverseAt_limit (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsSteady e σ) {c : ℝ} (hc : 0 < c) {y : Y}
    (hle : ∀ t, ‖σ t y‖ < c → ∀ w : ℍ[ℝ], imQ (v t y) * w = w * imQ (direction he u y) →
      c * ‖w‖ ≤ ‖normalVector e σ t y w‖) {ς : ℤˣ} {v' : Y → Fin 3 → ℝ} {σ' : Y → ℍ[ℝ]}
    (hv' : Tendsto (fun t => v ((ς : ℤ) * t) y) atTop (𝓝 (v' y)))
    (hσ' : ∀ y, Tendsto (fun t => σ ((ς : ℤ) * t) y) atTop (𝓝 (σ' y))) (h0 : σ' y = 0) :
    IsTransverseAt he u v' (fun _ => σ') (0, y) := by
  intro w hw hw0
  dsimp only at hw hw0
  have h1 : Tendsto (fun t => alphaCLM (v ((ς : ℤ) * t) y) (direction he u y) w) atTop (𝓝 w) := by
    have h2 : Tendsto (fun t => imQ (v ((ς : ℤ) * t) y)) atTop (𝓝 (imQ (v' y))) :=
      (imQCLM.continuous.tendsto _).comp hv'
    have h3 := (((h2.mul_const w).mul_const (imQ (direction he u y))).const_sub w).const_smul
      (1 / 2 : ℝ)
    have h4 := alphaCLM_eq_self (hn y) hw
    rw [alphaCLM_apply, alphaPart] at h4
    rw [h4] at h3
    exact h3.congr fun t => (alphaCLM_apply _ _ _).symm
  have h2 : Tendsto (fun t => normalVector e σ ((ς : ℤ) * t) y
      (alphaCLM (v ((ς : ℤ) * t) y) (direction he u y) w)) atTop (𝓝 0) := by
    rw [← hw0]
    refine tendsto_finsetSum _ fun k _ => Tendsto.smul_const (.inner ?_ h1) (unit k)
    have h3 := hσ.tendsto_pathDeriv (he := he) (ς := ς) (y := y) (σ' := σ') (.of_forall hσ')
      (tendsto_const_nhds (x := unit k))
    have h4 : Tendsto (fun t : ℝ => (t, y)) atTop (atTop ×ˢ 𝓝 y) :=
      tendsto_id.prodMk tendsto_const_nhds
    have h5 := h3.comp h4
    exact h5
  have h3 := hσ' y
  rw [h0] at h3
  have h4 := le_of_tendsto_of_tendsto (h1.norm.const_mul c) h2.norm (by
    filter_upwards [h3.norm.eventually_lt_const (by rwa [norm_zero])] with t ht
    exact hle _ ht _ (imQ_mul_alphaCLM (hv _ _) (hn y) w))
  rw [norm_zero] at h4
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h4 hc)

/-- Near the still set the surface is the zeros of a section that does not move. -/
private theorem hasSteadySectionAt_of_mem
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (h : N.IsContinued V v μ σ)
    (hμ : ∀ t y, 0 < μ t y) (hv : ∀ t y, v t y ⬝ᵥ v t y = 1) (hN : N.IsSlow 1)
    (hZ : ∀ p ∈ Z, p.2 ∉ V → σ p.1 p.2 = 0) (v' : ℤˣ → Y → Fin 3 → ℝ) {σ' : ℤˣ → Y → ℍ[ℝ]}
    (hσ' : ∀ (ς : ℤˣ) y, Tendsto (fun t => σ ((ς : ℤ) * t) y) atTop (𝓝 (σ' ς y))) {y : Y}
    (hy : y ∈ interior N.core ∪ ⋃ j, (N.chart j).toFun '' (N.chart j).region)
    (h0 : N.field y ≠ 0) : HasSteadySectionAt he u T (N.unitField v) (N.surface V Z)
      (fun ς => N.unitField (fun _ => v' ς) 0)
      (fun ς => {y | (0, y) ∈ N.surface V (univ ×ˢ {y | σ' ς y = 0})}) y := by
  have hO : IsOpen (interior N.core ∪ ⋃ j, (N.chart j).toFun '' (N.chart j).region) :=
    isOpen_interior.union (isOpen_iUnion fun j =>
      (N.chart j).isFlatLine.isFlatRegion.isOpen_image he (N.chart j).isOpen_region
        (subset_closure.trans (N.chart j).closure_subset))
  have hON : interior N.core ∪ ⋃ j, (N.chart j).toFun '' (N.chart j).region ⊆ N.domain :=
    union_subset_union interior_subset (iUnion_mono fun _ => image_mono subset_closure)
  obtain ⟨f, hf, hfN⟩ := exists_direction (hON hy) h0
  obtain ⟨s, hs, hsN⟩ := exists_section T hdir hn hy h0 hf hfN
  have h1 : ∀ᶠ z in 𝓝 y, (∀ w t, N.unitField w t z = f z) ∧
      (∀ t, (t, z) ∈ N.surface V Z ↔ s z = 0) ∧
        ∀ ς, (0, z) ∈ N.surface V (univ ×ˢ {y | σ' ς y = 0}) ↔ s z = 0 := by
    filter_upwards [hO.mem_nhds hy, hfN, hsN] with z a1 a2 a3
    refine ⟨fun w t => (if_pos (hON a1)).trans a2.1.symm, fun t => ?_, fun ς => ?_⟩
    · refine (mem_surface_iff h hμ hv hN a1 fun b1 b2 c hc => ⟨t, ?_⟩).trans a3.1.symm
      rwa [hZ _ b1 b2, norm_zero]
    · refine (mem_surface_iff h hμ hv hN a1 fun b1 b2 c hc => ?_).trans a3.1.symm
      have b3 := (hσ' ς z).norm
      rw [show σ' ς z = 0 from b1.2, norm_zero] at b3
      exact (b3.eventually_lt_const hc).exists.imp' _ fun t ht => ht
  have h2 (t : ℝ) (z : Y) : Tendsto (fun q : ℝ × Y => q.2) (𝓝 (t, z)) (𝓝 z) := continuousAt_snd
  refine ⟨fun _ => f, fun _ => s, fun _ => s, .const he hf, .const he hs, ?_, fun ς => ⟨?_, ?_⟩⟩
  · filter_upwards [h1.eventually_nhds, hfN, hsN] with z a1 a2 a3 t
    refine ⟨a2.2, a1.self_of_nhds.1 v t, (isSectionAt_const a3.2 t).congr_field ?_⟩
    filter_upwards [(h2 t z).eventually a1] with q hq
    exact ⟨rfl, (hq.2.1 q.1).trans (by simp)⟩
  · filter_upwards [h1] with z a1
    exact ⟨(a1.1 _ _).symm ▸ tendsto_const_nhds, tendsto_const_nhds⟩
  · refine hsN.self_of_nhds.2.congr_field ?_
    filter_upwards [(h2 0 y).eventually h1] with q hq
    exact ⟨hq.1 _ _, by simpa using hq.2.2 ς⟩

variable {m m' : ι → ℕ} {ν : ι → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {v' : ℤˣ → Y → Fin 3 → ℝ} {σ' : ℤˣ → Y → ℍ[ℝ]}

/-- Off `V` the surface is the zeros of the section. -/
private theorem hasSteadySectionAt_of_notMem
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ)
    (hv : ∀ (ς : ℤˣ) y, Tendsto (fun t => v ((ς : ℤ) * t) y) atTop (𝓝 (v' ς y)))
    (hσ : ∀ (ς : ℤˣ) y, Tendsto (fun t => σ ((ς : ℤ) * t) y) atTop (𝓝 (σ' ς y))) {y : Y}
    (hV : y ∉ V) (hT : ∀ i t, T i (t, 0) ≠ y) :
    HasSteadySectionAt he u T (N.unitField v) (N.surface V Z)
      (fun ς => N.unitField (fun _ => v' ς) 0)
      (fun ς => {y | (0, y) ∈ N.surface V (univ ×ˢ {y | σ' ς y = 0})}) y := by
  obtain ⟨c₀, hc₀, hμ₀⟩ := h.exists_pos
  have hμ (t : ℝ) (y : Y) := hc₀.trans_le (hμ₀ t y)
  have hc := h.toIsContinued
  have h2 (t : ℝ) (z : Y) : Tendsto (fun q : ℝ × Y => q.2) (𝓝 (t, z)) (𝓝 z) := continuousAt_snd
  have h1 : ∀ᶠ z in 𝓝 y, z ∉ V ∧ ∀ i t, z ≠ T i (t, 0) := by
    have h3 : Tendsto (fun z : Y => ((0 : ℝ), z)) (𝓝 y) (𝓝 (0, y)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [h.isClosed.isOpen_compl.mem_nhds hV, h3.eventually (eventually_notMem_core
      (T := T) (k := fun _ => 1) (p := (0, y)) fun i t _ ht => hT i t ht.symm)] with z hz hz'
    exact ⟨hz, fun i t => hz' i t one_ne_zero⟩
  -- the section at finite times
  have h3 : ∀ᶠ z in 𝓝 y, ∀ t, v t z ⬝ᵥ v t z = 1 ∧
      IsMovingSectionAt he u T 0 (N.surface V Z) v σ (t, z) := by
    filter_upwards [h1.eventually_nhds] with z hz t
    refine ⟨h.dotProduct_self t z, ((h.isMovingSectionAt (t, z) hz.self_of_nhds.1).of_notMem_core
      (((h2 t z).eventually hz).mono fun q hq => hq.2) 0).congr_field ?_⟩
    filter_upwards [(h2 t z).eventually hz] with q hq
    refine ⟨rfl, fun hqS => hqS.elim And.left fun hq' => ?_, fun hqZ => .inl ⟨hqZ, hq.1⟩⟩
    obtain ⟨j, s, hs, hl, hsq⟩ := hq'
    exact ((h.isMovingSectionAt q hq.1).eventually_eq_zero_iff.self_of_nhds.1 (hsq ▸
      hc.eq_zero_of_length_pos hμ h.dotProduct_self hs hl (hsq ▸ hq.1) q.1)).resolve_right
        fun ⟨i, t, _, ht⟩ => hq.2 i t ht
  -- the limits
  have h4 (ς : ℤˣ) : ∀ᶠ z in 𝓝 y, σ' ς z = 0 →
      IsTransverseAt he u (v' ς) (fun _ => σ' ς) (0, z) := by
    filter_upwards [h1] with z hz h0
    by_cases hzT : ∃ i, z ∈ (T i).image ((T i).radius / 3)
    · obtain ⟨i, p, hp, rfl⟩ := hzT
      have hp' : ‖p.2‖ < (T i).radius / 2 := hp.trans (by linarith [(T i).radius_pos])
      have hp0 : p.2 ≠ 0 := fun h3 => hz.2 i p.1 (congrArg (T i) (Prod.ext rfl h3))
      rcases Int.units_eq_one_or ς with rfl | rfl
      · exact absurd h0 (h.isSheetedEnd_right.ne_zero hp' hp0
          (by simpa using hσ 1 _))
      · exact absurd h0 (h.isSheetedEnd_left.ne_zero hp' hp0
          (by simpa using hσ (-1) _))
    · obtain ⟨c, hc, hle⟩ := h.exists_le
      exact isTransverseAt_limit hn h.dotProduct_self h.isSteady hc
        (fun t => hle t z fun i hi => hzT ⟨i, hi⟩) (hv ς z) (hσ ς) h0
  have h5 (ς : ℤˣ) (z : Y) (hz : z ∉ V) : N.unitField (fun _ => v' ς) 0 z = v' ς z := by
    by_cases hzN : z ∈ N.domain
    · refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) (hv ς z)
      rw [← hc.unitField_eq hμ h.imQ_mul h.dotProduct_self hz, StillSet.unitField,
        StillSet.unitField, if_pos hzN, if_pos hzN]
    · exact if_neg hzN
  refine ⟨v, σ, σ', h.isSteady_field, h.isSteady, ?_, fun ς => ⟨?_, ?_⟩⟩
  · filter_upwards [h1, h3] with z hz hz' t
    exact ⟨(hz' t).1, hc.unitField_eq hμ h.imQ_mul h.dotProduct_self hz.1 t, (hz' t).2⟩
  · filter_upwards [h1] with z hz
    rw [h5 ς z hz.1]
    exact ⟨hv ς z, hσ ς z⟩
  · refine (isMovingSectionAt_limit hdir hn h.isSteady_field h.isSteady h3
      (.of_forall fun z => ⟨hv ς z, hσ ς z⟩) (h4 ς)).congr_field ?_
    filter_upwards [(h2 0 y).eventually h1] with q hq
    refine ⟨h5 ς _ hq.1, and_congr_right fun _ => ⟨fun h6 => h6.elim (fun h7 => h7.1.2)
      fun ⟨j, s, hs, hl, hsq⟩ => ?_, fun h6 => .inl ⟨⟨trivial, h6⟩, hq.1⟩⟩⟩
    exact tendsto_nhds_unique (hσ ς q.2) (tendsto_const_nhds.congr fun t => (hsq ▸
      hc.eq_zero_of_length_pos hμ h.dotProduct_self hs hl (hsq ▸ hq.1) _).symm)

/-- **The surface up to the zeros of the field** comes to rest at the ends, with the field, over
each open set `O` off the zeros and the orbits. There its limits `L` are the zeros of the limits of
the section. -/
theorem StillSet.HasSurface.isSteadySurface
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ) (hN : N.IsSlow 1)
    (hv : ∀ (ς : ℤˣ) y, Tendsto (fun t => v ((ς : ℤ) * t) y) atTop (𝓝 (v' ς y)))
    (hσ : ∀ (ς : ℤˣ) y, Tendsto (fun t => σ ((ς : ℤ) * t) y) atTop (𝓝 (σ' ς y))) {O : Set Y}
    (hO : IsOpen O) (hOT : O ⊆ N.offZeros T) {L : ℤˣ → Set Y}
    (hL : ∀ ς, ∀ y ∈ O, y ∈ L ς ↔ (0, y) ∈ N.surface V (univ ×ˢ {y | σ' ς y = 0})) :
    IsSteadySurface he (N.unitField v) (N.surface V Z) O
      (fun ς => N.unitField (fun _ => v' ς) 0) L := by
  obtain ⟨c, hc, hμ⟩ := h.exists_pos
  refine isSteadySurface_of_forall hdir hn (T := T) hO fun y hyO => ?_
  have hy := hOT hyO
  have h1 : HasSteadySectionAt he u T (N.unitField v) (N.surface V Z)
      (fun ς => N.unitField (fun _ => v' ς) 0)
      (fun ς => {y | (0, y) ∈ N.surface V (univ ×ˢ {y | σ' ς y = 0})}) y := by
    by_cases hV : y ∈ V
    · have h1 := interior_subset (h.subset_interior hV)
      exact hasSteadySectionAt_of_mem hdir hn h.toIsContinued (fun t y => hc.trans_le (hμ t y))
        h.dotProduct_self hN (fun p hp hpV => (h.isMovingSectionAt p
          hpV).eventually_eq_zero_iff.self_of_nhds.2 (.inl hp)) v' hσ (N.carrier_subset h1)
            (hy.1 (StillSet.carrier_subset_domain h1))
    · exact hasSteadySectionAt_of_notMem hdir hn h hv hσ hV hy.2
  obtain ⟨v₁, σ₁, σ₁', h2, h3, h4, h5⟩ := h1
  refine ⟨v₁, σ₁, σ₁', h2, h3, h4, fun ς => ⟨(h5 ς).1, (h5 ς).2.congr_field ?_⟩⟩
  filter_upwards [continuousAt_snd.eventually (hO.mem_nhds hyO)] with q hq
  exact ⟨rfl, and_congr_right fun _ => hL ς q.2 hq⟩

end Surface

end SeibergWitten.VortexEnd
