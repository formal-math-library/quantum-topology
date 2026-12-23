import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Conjugate
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.SaddleArc
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Twist
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Reverse

/-!
# Straightening the branches at sources and sinks

The branches at a source are finitely many rays of the linear chart there. A bend supported near
the source turns them into one plane through the origin without disturbing the flow at the zeros,
so every flow with branches to extrema can be bent until both graphs are flat at all extrema.

## Main definitions

* `IsStraightAt`, `IsStraight`: the lower graph is flat in a linear chart at the sources.

## Main results

* `exists_isStraight`: a bent flow whose two graphs are straight.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon.GraphSplitting

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}

/-- Near the source `q` the lower graph lies in the plane of the first two chart coordinates. -/
def IsStraightAt (H : LinearZeroFlow M) (q : M.carrier) : Prop :=
  ∃ φ r, IsLinearChart H.field q 0 φ ∧ 0 < r ∧ coordBox r ⊆ φ.target ∧
    ∀ y ∈ coordBox r, φ.symm y ∈ H.lowGraph → y 2 = 0

/-- The lower graph is straight at every source. -/
def IsStraight (H : LinearZeroFlow M) : Prop := ∀ q ∈ H.zeros 0, IsStraightAt H q

/-- Straightness at a point depends only on the field and the lower graph near it. -/
theorem IsStraightAt.congr {H' : LinearZeroFlow M} {q : M.carrier} (h : IsStraightAt H q)
    (hf : ∀ᶠ x in 𝓝 q, H'.field x = H.field x)
    (hg : ∀ᶠ x in 𝓝 q, x ∈ H'.lowGraph → x ∈ H.lowGraph) : IsStraightAt H' q := by
  obtain ⟨φ, r, hc, hr, hsub, hflat⟩ := h
  obtain ⟨V, hV, hVo, hqV⟩ := eventually_nhds_iff.1 (hf.and hg)
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (φ.restr V).target :=
    hc.map_center ▸ (φ.restr V).map_source ⟨hc.mem_source, hVo.interior_eq.symm ▸ hqV⟩
  obtain ⟨ρ, hρ, hρsub⟩ := exists_coordBox_subset ((φ.restr V).open_target.mem_nhds h0)
  refine ⟨φ.restr V, min r ρ, ⟨restr_mem_maximalAtlas _ hc.mem_atlas hVo,
    ⟨hc.mem_source, hVo.interior_eq.symm ▸ hqV⟩, hc.map_center, fun x hx l => ?_⟩,
    lt_min hr hρ, fun y hy => hρsub fun l => (hy l).trans (min_le_right _ _), fun y hy hmem => ?_⟩
  · obtain ⟨hx1, hx2⟩ := hx
    have e : differential (𝓡 3) (𝓡 3) (φ.restr V) x = differential (𝓡 3) (𝓡 3) φ x := rfl
    rw [e, (hV x (interior_subset hx2)).1]
    exact hc.differential_apply x hx1 l
  · have hy' : y ∈ (φ.restr V).target := hρsub fun l => (hy l).trans (min_le_right _ _)
    exact hflat y (fun l => (hy l).trans (min_le_left _ _))
      ((hV _ (interior_subset ((φ.restr V).map_target hy').2)).2 hmem)

/-- The points of the lower graph in the chart box of a source have finitely many directions. -/
theorem finite_directions (hH : H.HasBranchesToExtrema) {q : M.carrier} (hq : q ∈ H.zeros 0)
    {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (hc : IsLinearChart H.field q 0 φ) {r : ℝ} (hr0 : 0 < r) (hr : coordBox r ⊆ φ.target) :
    {v : EuclideanSpace ℝ (Fin 3) | ∃ y ∈ coordBox r, y ≠ 0 ∧ φ.symm y ∈ H.lowGraph ∧
      ‖y‖⁻¹ • y = v}.Finite := by
  classical
  have hch : ∀ x, ∃ χ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3)), ∃ ρ : ℝ,
      x ∈ H.zeros 0 → IsLinearChart H.field x 0 χ ∧ 0 < ρ ∧ coordBox ρ ⊆ χ.target ∧
        (x = q → χ = φ ∧ ρ = r) := fun x => by
    by_cases hx : x = q
    · exact ⟨φ, r, fun _ => ⟨hx ▸ hc, hr0, hr, fun _ => ⟨rfl, rfl⟩⟩⟩
    by_cases hx0 : x ∈ H.zeros 0
    · obtain ⟨χ, hχ, ρ, hρ, hsub⟩ := H.exists_chart_box hx0
      exact ⟨χ, ρ, fun _ => ⟨hχ, hρ, hsub, fun h => absurd h hx⟩⟩
    · exact ⟨φ, r, fun h => absurd h hx0⟩
  choose χ ρ hχ using hch
  have hsad : ∀ x, ∃ ψ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3)), ∃ a : ℝ,
      x ∈ H.zeros 1 → IsSaddleChart H M.orientation x ψ a := fun x => by
    by_cases hx : x ∈ H.zeros 1
    · obtain ⟨ψ, a, h⟩ := exists_isSaddleChart H M.orientation hx
      exact ⟨ψ, a, fun _ => h⟩
    · exact ⟨φ, r, fun h => absurd h hx⟩
  choose ψ a hψ using hsad
  refine ((H.zeros 1).finite_toSet.biUnion fun p hp => (Set.toFinite ({1, -1} : Set ℝ)).biUnion
    (t := fun ε => {v : EuclideanSpace ℝ (Fin 3) | ε ≠ 0 ∧ ∃ s > 0, ∃ y ∈ coordBox r,
      φ.symm y = arcMap H (ψ p) (a p) (axisPoint (s * ε)) ∧ ‖y‖⁻¹ • y = v}) fun ε _ => ?_).subset ?_
  · refine Set.Subsingleton.finite fun v hv v' hv' => ?_
    obtain ⟨hε, s, hs, y, hy, hys, rfl⟩ := hv
    obtain ⟨-, s', hs', y', hy', hys', rfl⟩ := hv'
    obtain ⟨q₁, hq₁, W, hW, hray, hmeet⟩ := exists_branchVector hH hp (hψ p hp) (φ := χ) (r := ρ)
      (fun x hx => ⟨(hχ x hx).1, (hχ x hx).2.1, (hχ x hx).2.2.1⟩) hε
    obtain ⟨eχ, eρ⟩ := (hχ q hq).2.2.2 rfl
    have key : ∀ t > 0, ∀ z ∈ coordBox r,
        φ.symm z = arcMap H (ψ p) (a p) (axisPoint (t * ε)) → z = t⁻¹ • W := by
      intro t ht z hz he
      obtain ⟨rfl, hb⟩ := hmeet q hq t ht (by rw [eχ, eρ, ← he]; exact mem_image_of_mem _ hz)
      have := hray t ht hb
      rw [eχ] at this
      rw [eρ] at hb
      exact φ.symm.injOn (hr hz) (hr hb) (he.trans this)
    rw [key s hs y hy hys, key s' hs' y' hy' hys', norm_smul, norm_smul, smul_smul, smul_smul,
      norm_inv, norm_inv, norm_eq_abs, norm_eq_abs, abs_of_pos hs, abs_of_pos hs']
    congr 1
    field_simp
  · rintro v ⟨y, hy, hy0, hmem, rfl⟩
    rw [lowGraph_eq fun p hp => hψ p hp] at hmem
    have hlim := tendsto_atBot_of_mem_box hc hr0 hr (mem_image_of_mem _ hy)
    rcases hmem with hmem | hmem
    · refine absurd ?_ hy0
      have hconst : Tendsto (fun t => H.flow t (φ.symm y)) atBot (𝓝 (φ.symm y)) := by
        simp only [H.flow_zero_eq (Finset.mem_coe.1 hmem)]; exact tendsto_const_nhds
      rw [← φ.right_inv (hr hy), tendsto_nhds_unique hconst hlim, hc.map_center]
    · simp only [mem_iUnion, mem_range] at hmem
      obtain ⟨p, hp, σ, hσ⟩ := hmem
      have hσ0 : σ ≠ 0 := by
        rintro rfl
        rw [(hψ p hp).arcMap_zero] at hσ
        have hconst : Tendsto (fun t => H.flow t (φ.symm y)) atBot (𝓝 p) := by
          rw [← hσ]; simp only [H.flow_zero_eq hp]; exact tendsto_const_nhds
        exact LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one
          (tendsto_nhds_unique hconst hlim ▸ hp) hq
      refine mem_biUnion hp ?_
      rcases lt_or_gt_of_ne hσ0 with h | h
      · exact mem_biUnion (by simp : (-1 : ℝ) ∈ ({1, -1} : Set ℝ))
          ⟨by norm_num, -σ, by linarith, y, hy, by simpa using hσ.symm, rfl⟩
      · exact mem_biUnion (by simp : (1 : ℝ) ∈ ({1, -1} : Set ℝ))
          ⟨one_ne_zero, σ, h, y, hy, by simpa using hσ.symm, rfl⟩

open scoped Classical in
/-- A map of space read in a chart, the identity outside it. -/
def chartFun (φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3)))
    (τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : M.carrier) : M.carrier :=
  if x ∈ φ.source then φ.symm (τ (φ x)) else x

/-- **One source.** A bend supported in a given neighbourhood of a source makes the lower graph
straight there. -/
theorem exists_isBend_straightAt (hH : H.HasBranchesToExtrema) {q : M.carrier}
    (hq : q ∈ H.zeros 0) {U : Set M.carrier} (hU : IsOpen U) (hqU : q ∈ U) :
    ∃ b, ∃ hb : IsBend H b, (∀ x ∉ U, b x = x) ∧ IsStraightAt hb.conj q := by
  classical
  obtain ⟨φ₀, hc₀, r₀, hr₀, hr₀sub⟩ := H.exists_chart_box hq
  obtain ⟨O, hO⟩ := exists_isometry_injOn (finite_directions hH hq hc₀ hr₀ hr₀sub)
  set L := O.toContinuousLinearEquiv
  set φ := φ₀.transHomeomorph L.toHomeomorph with hφdef
  have hrate : ∀ y, L (rateMap 0 y) = rateMap 0 (L y) := fun y => by
    have e : ∀ z : EuclideanSpace ℝ (Fin 3), rateMap 0 z = z := fun z => by
      ext l; simp [rateMap, morseSign]
    rw [e, e]
  have hc : IsLinearChart H.field q 0 φ := isLinearChart_transHomeomorph hc₀ hrate
  have hφq : φ.symm 0 = q := by rw [← hc.map_center, φ.left_inv hc.mem_source]
  have hsrc0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ φ.target :=
    hc.map_center ▸ φ.map_source hc.mem_source
  obtain ⟨T, hT, hTU⟩ : ∃ T ∈ 𝓝 q, ∀ x ∈ T, x ∈ U ∧ ∀ i, ∀ p ∈ H.zeros i, p = x → p = q := by
    have hfin : IsClosed {x : M.carrier | ∃ i ≤ 3, x ∈ H.zeros i ∧ x ≠ q} := by
      refine (Set.Finite.subset
        (Finset.finite_toSet ((Finset.range 4).biUnion H.zeros)) ?_).isClosed
      rintro x ⟨i, hi, hx, -⟩
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega), hx⟩)
    refine ⟨U ∩ {x | ∃ i ≤ 3, x ∈ H.zeros i ∧ x ≠ q}ᶜ, (hU.inter hfin.isOpen_compl).mem_nhds
      ⟨hqU, fun ⟨_, _, _, h⟩ => h rfl⟩, fun x hx => ⟨hx.1, fun i p hp e => ?_⟩⟩
    by_contra hne
    exact hx.2 ⟨i, (H.isLinearZero i p hp).1, e ▸ hp, e ▸ hne⟩
  have hpre : φ.symm ⁻¹' T ∩ φ.target ∩ L '' coordBox r₀ ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) := by
    refine inter_mem (inter_mem ((φ.continuousAt_symm hsrc0).preimage_mem_nhds (hφq.symm ▸ hT))
      (φ.open_target.mem_nhds hsrc0)) ?_
    rw [← map_zero L]
    exact (L.toHomeomorph.isOpenMap.image_mem_nhds (coordBox_mem_nhds hr₀))
  obtain ⟨R, hR, hRsub⟩ := (Metric.nhds_basis_closedBall.mem_iff).1 hpre
  set D : Set (EuclideanSpace ℝ (Fin 3)) := {v | ∃ y ∈ Metric.closedBall 0 R, y ≠ 0 ∧
    φ.symm y ∈ H.lowGraph ∧ ‖y‖⁻¹ • y = v}
  have hDsub : D ⊆ O '' {v | ∃ y ∈ coordBox r₀, y ≠ 0 ∧ φ₀.symm y ∈ H.lowGraph ∧
      ‖y‖⁻¹ • y = v} := by
    rintro v ⟨y, hy, hy0, hmem, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (hRsub hy).2
    refine ⟨‖z‖⁻¹ • z, ⟨z, hz, fun e => hy0 (by simp [e]), ?_, rfl⟩, ?_⟩
    · simpa [hφdef] using hmem
    · simp [L, map_smul]
  have hDinj : InjOn (fun v => v 0) D := by
    intro v hv w hw e
    obtain ⟨v₀, hv₀, rfl⟩ := hDsub hv
    obtain ⟨w₀, hw₀, rfl⟩ := hDsub hw
    rw [hO hv₀ hw₀ e]
  obtain ⟨Θ, hΘ, hflat⟩ := exists_twist_angle
    (((finite_directions hH hq hc₀ hr₀ hr₀sub).image O).subset hDsub) hDinj
  set K := φ.symm '' Metric.closedBall 0 R
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (φ.continuousOn_symm.mono fun y hy => (hRsub hy).1.2)).isClosed
  -- facts about the twists read in the chart
  have hmaps : ∀ Θ' : ℝ → ℝ, ∀ y ∈ φ.target, twist R Θ' y ∈ φ.target := fun Θ' y hy => by
    by_cases h : ‖y‖ ≤ R
    · exact (hRsub (by simpa [norm_twist] using h)).1.2
    · rwa [twist_of_le hR (by linarith [not_le.1 h])]
  have hoff : ∀ Θ' : ℝ → ℝ, ∀ x ∉ K, chartFun φ (twist R Θ') x = x := fun Θ' x hx => by
    rw [chartFun]
    split_ifs with h
    · have : ¬ ‖φ x‖ ≤ R := fun hle => hx ⟨φ x, by simpa using hle, φ.left_inv h⟩
      rw [twist_of_le hR (by linarith [not_le.1 this]), φ.left_inv h]
    · rfl
  have hcont : ∀ Θ', ContDiff ℝ ∞ Θ' → Continuous (chartFun φ (twist R Θ')) := fun Θ' hΘ' => by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases h : x ∈ φ.source
    · have ha : ContinuousAt (twist R Θ' ∘ φ) x :=
        (continuous_twist hΘ').continuousAt.comp (φ.continuousAt h)
      have h1 : ContinuousAt (fun z => φ.symm (twist R Θ' (φ z))) x :=
        ContinuousAt.comp (f := twist R Θ' ∘ φ)
          (φ.continuousAt_symm (hmaps Θ' _ (φ.map_source h))) ha
      refine h1.congr ?_
      filter_upwards [φ.open_source.mem_nhds h] with z hz
      simp [chartFun, hz]
    · refine continuousAt_id.congr ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds fun hK => h (by
        obtain ⟨y, hy, rfl⟩ := hK; exact φ.map_target (hRsub hy).1.2)] with z hz
      exact (hoff Θ' z hz).symm
  have hinv : ∀ Θ' : ℝ → ℝ, ∀ x,
      chartFun φ (twist R fun t => -Θ' t) (chartFun φ (twist R Θ') x) = x := fun Θ' x => by
    by_cases h : x ∈ φ.source
    · have hm := hmaps Θ' _ (φ.map_source h)
      simp [chartFun, h, φ.map_target hm, φ.right_inv hm, twist_neg_twist]
    · simp [chartFun, h]
  let b : M.carrier ≃ₜ M.carrier :=
    { toFun := chartFun φ (twist R Θ)
      invFun := chartFun φ (twist R fun t => -Θ t)
      left_inv := hinv Θ
      right_inv := fun x => by simpa using hinv (fun t => -Θ t) x
      continuous_toFun := hcont Θ hΘ
      continuous_invFun := hcont _ hΘ.neg }
  have hzero : ∀ x, H.field x = 0 → x ≠ q → x ∉ K := fun x hx hne hK => by
    obtain ⟨y, hy, rfl⟩ := hK
    obtain ⟨i, hi⟩ := H.exists_mem_zeros _ hx
    exact hne ((hTU _ (hRsub hy).1.1).2 i _ hi rfl)
  have hfix : ∀ Θ' : ℝ → ℝ, ∀ x, H.field x = 0 → chartFun φ (twist R Θ') x = x := fun Θ' x hx => by
    by_cases hne : x = q
    · subst hne
      simp [chartFun, hc.mem_source, hc.map_center, twist_zero, hφq]
    · exact hoff Θ' x (hzero x hx hne)
  have hsm : ∀ Θ', ContDiff ℝ ∞ Θ' → ∀ x, H.field x ≠ 0 →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (chartFun φ (twist R Θ')) x := fun Θ' hΘ' x hx => by
    by_cases h : x ∈ φ.source
    · have hy : φ x ≠ 0 := fun e => hx (by
        rw [← φ.left_inv h, e, hφq]; exact LinearZeroFlow.field_eq_zero hq)
      have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (φ.symm ∘ (twist R Θ' ∘ φ)) x :=
        ((contMDiffOn_symm_of_mem_maximalAtlas hc.mem_atlas).contMDiffAt
          (φ.open_target.mem_nhds (hmaps Θ' _ (φ.map_source h)))).comp x
          ((contDiffAt_twist hΘ' hy).contMDiffAt.comp x
            (contMDiffAt_of_mem_maximalAtlas hc.mem_atlas h))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [φ.open_source.mem_nhds h] with z hz
      simp [chartFun, hz]
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds fun hK => h (by
        obtain ⟨y, hy, rfl⟩ := hK; exact φ.map_target (hRsub hy).1.2)] with z hz
      exact hoff Θ' z hz
  have hb : IsBend H b := by
    refine ⟨hfix Θ, fun p hp => ?_, hsm Θ hΘ, hsm _ hΘ.neg⟩
    by_cases hne : p = q
    · subst hne
      have h1 : ∀ᶠ w in 𝓝 ((0 : ℝ), p), exp w.1 < 4 / 3 ∧ w.2 ∈ φ.source ∧ ‖φ w.2‖ < R / 4 := by
        refine (((continuous_exp.comp continuous_fst).tendsto _).eventually
          (gt_mem_nhds (by simp; norm_num))).and ((continuous_snd.continuousAt.eventually
          (φ.open_source.eventually_mem hc.mem_source)).and ?_)
        have : ContinuousAt (fun w : ℝ × M.carrier => ‖φ w.2‖) ((0 : ℝ), p) :=
          ((φ.continuousAt hc.mem_source).comp continuous_snd.continuousAt).norm
        exact this.eventually (gt_mem_nhds (by simp [hc.map_center]; linarith))
      filter_upwards [h1] with w hw
      obtain ⟨t, x⟩ := w
      obtain ⟨ht, hx, hxn⟩ := hw
      simp only at ht hxn hx ⊢
      set y := φ x
      set z := twist R (fun t => -Θ t) y
      have hz : ‖z‖ = ‖y‖ := norm_twist y
      have hez : exp t * ‖y‖ ≤ R / 3 :=
        (mul_le_mul ht.le hxn.le (norm_nonneg _) (by norm_num)).trans (by linarith)
      have hn : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ≤ R → v ∈ φ.target := fun v hv =>
        (hRsub (by simpa using hv)).1.2
      have hbox : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ≤ R / 3 → v ∈ coordBox (R / 3) :=
        fun v hv l => (PiLp.norm_apply_le v l).trans hv
      have hsub : coordBox (R / 3) ⊆ φ.target := fun v hv => hn v <| by
        rw [EuclideanSpace.norm_eq, Real.sqrt_le_left hR.le, Fin.sum_univ_three]
        simp only [norm_eq_abs, sq_abs]
        have hsq := fun l => sq_le_sq' (abs_le.1 (hv l)).1 (abs_le.1 (hv l)).2
        nlinarith [hsq 0, hsq 1, hsq 2]
      have e1 : b.symm x = φ.symm z := by
        show chartFun φ _ x = _
        simp [chartFun, hx, z, y]
      have hznorm : ‖exp t • z‖ = exp t * ‖y‖ := by
        rw [norm_smul, norm_eq_abs, abs_exp, hz]
      have hzt : z ∈ φ.target := hn z (by linarith)
      have e2 : H.flow t (φ.symm z) = φ.symm (exp t • z) := by
        have := flow_eq_ray hc hsub (φ.map_target hzt)
          (by rw [φ.right_inv hzt]; exact hbox z (by linarith)) (t := t)
          (by rw [φ.right_inv hzt]; exact hbox _ (hznorm.le.trans hez))
        rwa [φ.right_inv hzt] at this
      have hm : exp t • z ∈ φ.target := hn _ (by linarith)
      have e3 : H.flow t x = φ.symm (exp t • y) := flow_eq_ray hc hsub hx (hbox y (by linarith))
        (hbox _ (by rw [norm_smul, norm_eq_abs, abs_exp]; exact hez))
      show chartFun φ (twist R Θ) (H.flow t (b.symm x)) = _
      rw [e1, e2, e3, chartFun, if_pos (φ.map_target hm), φ.right_inv hm,
        twist_smul hR (exp_pos t) (by linarith) (hz ▸ hez)]
      congr 2
      simpa [z] using twist_neg_twist (R := R) (Θ := fun t => -Θ t) y
    · have hnK := hzero p hp hne
      have h1 : ∀ᶠ w in 𝓝 ((0 : ℝ), p), w.2 ∉ K :=
        ((continuous_snd.tendsto ((0 : ℝ), p))).eventually (hKc.isOpen_compl.eventually_mem hnK)
      have h2 : ∀ᶠ w in 𝓝 ((0 : ℝ), p), H.flow w.1 w.2 ∉ K :=
        (H.isFlow.contMDiff.continuous.tendsto ((0 : ℝ), p)).eventually
          (hKc.isOpen_compl.eventually_mem (by simpa [H.isFlow.map_zero] using hnK))
      filter_upwards [h1, h2] with w hw1 hw2
      show chartFun φ (twist R Θ) (H.flow w.1 (chartFun φ (twist R fun t => -Θ t) w.2)) = _
      rw [hoff _ _ hw1, hoff _ _ hw2]
  refine ⟨b, hb, fun x hx => hoff Θ x fun hK => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hK
    exact hx (hTU _ (hRsub hy).1.1).1
  obtain ⟨V, hV, hVo, hqV⟩ :=
    eventually_nhds_iff.1 (hb.eventually_field_conj (LinearZeroFlow.field_eq_zero hq))
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (φ.restr V).target :=
    hc.map_center ▸ (φ.restr V).map_source ⟨hc.mem_source, hVo.interior_eq.symm ▸ hqV⟩
  obtain ⟨ρ, hρ, hρsub⟩ := exists_coordBox_subset (inter_mem ((φ.restr V).open_target.mem_nhds h0)
    (Metric.closedBall_mem_nhds _ (show (0 : ℝ) < R / 3 by positivity)))
  refine ⟨φ.restr V, ρ, ⟨restr_mem_maximalAtlas _ hc.mem_atlas hVo,
    ⟨hc.mem_source, hVo.interior_eq.symm ▸ hqV⟩, hc.map_center, fun x hx l => ?_⟩, hρ,
    fun y hy => (hρsub hy).1, fun y hy hmem => ?_⟩
  · obtain ⟨hx1, hx2⟩ := hx
    have e : differential (𝓡 3) (𝓡 3) (φ.restr V) x = differential (𝓡 3) (𝓡 3) φ x := rfl
    rw [e, hV x (interior_subset hx2)]
    exact hc.differential_apply x hx1 l
  · rcases eq_or_ne y 0 with rfl | hy0
    · simp
    have hyn : ‖y‖ ≤ R / 3 := by simpa using (hρsub hy).2
    rw [hb.lowGraph_conj] at hmem
    obtain ⟨x, hxlow, hbx⟩ := hmem
    set z := twist R (fun t => -Θ t) y with hzdef
    have hyt : y ∈ φ.target := (hRsub (by simp; linarith)).1.2
    have hxz : x = φ.symm z := by
      rw [← b.symm_apply_apply x, hbx]
      show chartFun φ _ (φ.symm y) = _
      simp [chartFun, φ.map_target hyt, φ.right_inv hyt, hzdef]
    have hz : ‖z‖ = ‖y‖ := norm_twist y
    have hy' : (0 : ℝ) < ‖y‖ := norm_pos_iff.2 hy0
    have hv : ‖z‖⁻¹ • z ∈ D :=
      ⟨z, by simp; linarith, norm_ne_zero_iff.1 (hz ▸ hy'.ne'), hxz ▸ hxlow, rfl⟩
    have hyz : y = rotAxis (Θ ((‖z‖⁻¹ • z) 0)) z := by
      have h1 := twist_neg_twist (R := R) (Θ := fun t => -Θ t) y
      simp only [neg_neg] at h1
      rw [← hzdef] at h1
      have hμ : twistCutoff R z = 1 := smoothTransition.one_of_one_le (by
        have : 3 * ‖z‖ / R ≤ 1 := by rw [div_le_one hR]; linarith
        linarith)
      conv_lhs => rw [← h1]
      simp [twist, hμ, div_eq_inv_mul]
    have := hflat _ hv
    rw [rotAxis_smul, PiLp.smul_apply, smul_eq_mul, ← hyz] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (hz ▸ hy'.ne'))

/-- A bend straightening the lower graph at all sources, fixed on a given closed set off them. -/
theorem exists_isBend_isStraight (hH : H.HasBranchesToExtrema) {K : Set M.carrier}
    (hK : IsClosed K) (hKq : ∀ q ∈ H.zeros 0, q ∉ K) :
    ∃ b, ∃ hb : IsBend H b, (∀ x ∈ K, b x = x) ∧ IsStraight hb.conj := by
  classical
  suffices ∀ S, S ⊆ H.zeros 0 → ∃ b, ∃ hb : IsBend H b, (∀ x ∈ K, b x = x) ∧
      ∀ q ∈ S, IsStraightAt hb.conj q by
    obtain ⟨b, hb, h1, h2⟩ := this _ subset_rfl
    exact ⟨b, hb, h1, h2⟩
  intro S
  induction S using Finset.induction with
  | empty => exact fun _ => ⟨Homeomorph.refl _, isBend_refl H, fun _ _ => rfl, by simp⟩
  | @insert q S hqS ih =>
    intro hsub
    rw [Finset.insert_subset_iff] at hsub
    obtain ⟨b, hb, hbK, hbS⟩ := ih hsub.2
    obtain ⟨V, hqV, hV, hVS⟩ : ∃ V : Set M.carrier, q ∈ V ∧ IsOpen V ∧
        ∀ q' ∈ S, q' ∉ closure V := by
      have hq0 : (↑S : Set M.carrier)ᶜ ∈ 𝓝 q :=
        S.finite_toSet.isClosed.isOpen_compl.mem_nhds hqS
      obtain ⟨C, hC, hCc, hCsub⟩ := exists_mem_nhds_isClosed_subset hq0
      exact ⟨interior C, mem_interior_iff_mem_nhds.2 hC, isOpen_interior, fun q' hq' h =>
        hCsub (hCc.closure_subset (closure_mono interior_subset h)) hq'⟩
    obtain ⟨c, hc, hcV, hcq⟩ := exists_isBend_straightAt (hb.hasBranchesToExtrema_conj hH)
      (q := q) hsub.1 (hV.inter hK.isOpen_compl) ⟨hqV, hKq q hsub.1⟩
    refine ⟨b.trans c, hb.trans hc, fun x hx => ?_, fun q' hq' => ?_⟩
    · show c (b x) = x
      rw [hbK x hx]
      exact hcV x fun h => h.2 hx
    have hfl : ∀ t x, (hb.trans hc).conj.flow t x = hc.conj.flow t x := fun _ _ => rfl
    have hsame : ∀ x, (hb.trans hc).conj.field x = hc.conj.field x := fun x => rfl
    have hlow : (hb.trans hc).conj.lowGraph = hc.conj.lowGraph := by
      rw [IsBend.lowGraph_conj, IsBend.lowGraph_conj, IsBend.lowGraph_conj, image_image]
      rfl
    rcases Finset.mem_insert.1 hq' with rfl | hq'
    · exact hcq.congr (.of_forall hsame) (.of_forall fun x hx => hlow ▸ hx)
    · have hz : hb.conj.field q' = 0 :=
        hb.field_conj_eq_zero_iff.2 (LinearZeroFlow.field_eq_zero (hsub.2 hq'))
      refine (hbS q' hq').congr ?_ ?_
      · filter_upwards [hc.eventually_field_conj hz] with x hx using (hsame x).trans hx
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (hVS q' hq')] with x hx hmem
        rw [hlow, hc.lowGraph_conj] at hmem
        obtain ⟨y, hy, rfl⟩ := hmem
        have : c (c y) = c y := hcV _ fun h => hx (subset_closure h.1)
        rwa [c.injective this]

/-- **Straightening.** A flow with branches to extrema can be replaced by one with the same zeros
whose two graphs are straight at the extrema they reach. -/
theorem exists_isStraight (hH : H.HasBranchesToExtrema) :
    ∃ H' : LinearZeroFlow M, H'.zeros = H.zeros ∧ H'.HasBranchesToExtrema ∧
      IsStraight H' ∧ IsStraight H'.reverse := by
  obtain ⟨b, hb, -, hlow⟩ := exists_isBend_isStraight hH (K := ∅) isClosed_empty
    fun _ _ => notMem_empty _
  set H₁ := hb.conj
  have hH₁ := hb.hasBranchesToExtrema_conj hH
  have hz0 : H₁.reverse.zeros 0 = H₁.zeros 3 := H₁.reverse_zeros (by omega)
  obtain ⟨c, hc, hcK, hhigh⟩ := exists_isBend_isStraight hH₁.reverse
    (K := H₁.lowGraph) (LinearZeroFlow.isCompact_lowGraph hH₁).isClosed
    fun q hq => by
      rw [hz0] at hq
      exact disjoint_right.1 (LinearZeroFlow.disjoint_lowGraph_highGraph hH₁) (Or.inl hq)
  have hzero : ∀ x : M.carrier, H₁.field x = 0 ↔ H₁.reverse.field x = 0 := fun x =>
    ⟨fun h => by show -H₁.field x = 0; simp [h],
      fun h => by simpa [LinearZeroFlow.reverse] using h⟩
  have hc₁ : IsBend H₁ c := by
    refine ⟨fun x hx => hc.fix x ((hzero x).1 hx), fun p hp => ?_,
      fun x hx => hc.contMDiffAt x fun h => hx ((hzero x).2 h),
      fun x hx => hc.contMDiffAt_symm x fun h => hx ((hzero x).2 h)⟩
    have hneg : Tendsto (fun w : ℝ × M.carrier => (-w.1, w.2)) (𝓝 ((0 : ℝ), p))
      (𝓝 ((0 : ℝ), p)) := by
      have := ((continuous_fst.neg).prodMk continuous_snd).tendsto ((0 : ℝ), p)
      simpa using this
    filter_upwards [hneg.eventually (hc.commute p ((hzero p).1 hp))] with w hw
    simpa [LinearZeroFlow.reverse_flow] using hw
  have hlow₂ : hc₁.conj.lowGraph = H₁.lowGraph := by
    rw [hc₁.lowGraph_conj]
    exact (image_congr hcK).trans (image_id' _)
  refine ⟨hc₁.conj, rfl, hc₁.hasBranchesToExtrema_conj hH₁, fun q hq => ?_, fun q hq => ?_⟩
  · exact (hlow q hq).congr (hc₁.eventually_field_conj (LinearZeroFlow.field_eq_zero (H := H₁) hq))
      (.of_forall fun x hx => hlow₂ ▸ hx)
  · rw [LinearZeroFlow.reverse_zeros _ (by omega)] at hq
    have hq' : q ∈ H₁.reverse.zeros 0 := hz0 ▸ hq
    refine (hhigh q hq').congr ?_ (.of_forall fun x hx => ?_)
    · have hzq : H₁.field q = 0 := LinearZeroFlow.field_eq_zero hq
      filter_upwards [hc₁.eventually_field_conj hzq, hc.eventually_field_conj ((hzero q).1 hzq)]
        with x h1 h2
      rw [h2]
      show -hc₁.conj.field x = -H₁.field x
      rw [h1]
    · rw [hc.lowGraph_conj, LinearZeroFlow.lowGraph_reverse]
      rwa [LinearZeroFlow.lowGraph_reverse, hc₁.highGraph_conj] at hx

end Canon.GraphSplitting
