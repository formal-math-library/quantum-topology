import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.EdgeProfile
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.EdgeTop
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SpherePatch

/-!
# Exchanging the ends of an edge of one colour

When the height rises towards one side of the sphere at both ends of an edge of a zigzag, the
columns over its upper end are compressed below its lower end. The cap that was above the split
is then, with what is left of the edge, a leaf at the join, and no puncture reaches it.

## Main results

* `Canon.BridgeSphere.IsZigzag.exists_exchange`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M : Knot} {φ Ψ : AmbientIsotopy}

/-- At a critical point the height rises outwards when the function of the placed sphere rises
along the position vector, and that rate is not zero. -/
lemma risesOutward_iff_fderiv_insideFun {x : E} (hne : φ.toFun 1 x ≠ 0)
    (hc : x ∈ sphereCritical (radialHeight φ)) :
    (RisesOutward φ x ↔ 0 < fderiv ℝ (insideFun φ) (φ.toFun 1 x) (φ.toFun 1 x)) ∧
      fderiv ℝ (insideFun φ) (φ.toFun 1 x) (φ.toFun 1 x) ≠ 0 := by
  set w := φ.toFun 1 x
  set v := fderiv ℝ (φ.toFun 1) x x
  have h1 : fderiv ℝ (insideFun φ) w v = 2 := by
    rw [fderiv_insideFun_apply, real_inner_self_eq_norm_sq, norm_of_mem_sphereCritical hc]
    norm_num
  have h2 := fderiv_insideFun_perp_of_critical hne hc (v := ‖w‖ ^ 2 • v - ⟪w, v⟫ • w)
    (by simp [w, inner_sub_right, real_inner_smul_right]; ring)
  simp only [map_sub, map_smul, smul_eq_mul] at h2
  rw [h1] at h2
  have hpos : 0 < ⟪w, v⟫ * fderiv ℝ (insideFun φ) w w := by
    have : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 hne) 2
    linarith
  refine ⟨?_, fun h0 => by rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos⟩
  rw [RisesOutward, fderiv_radialHeight_apply]
  change 0 < 2 * ⟪w, v⟫ ↔ _
  rcases mul_pos_iff.1 hpos with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;> intro <;> linarith

/-- A point whose column the placed sphere holds about its radius is not critical. -/
lemma notMem_sphereCritical_of_column (hΨ : ∀ y, ‖Ψ.toFun 1 y‖ = ‖y‖) {x d : E} (hd : ‖d‖ = 1)
    (hne : φ.toFun 1 x ≠ 0) (hx : φ.toFun 1 x = Ψ.toFun 1 (‖φ.toFun 1 x‖ • d)) {J : Set ℝ}
    (hJ : J ∈ 𝓝 ‖φ.toFun 1 x‖)
    (hcol : ∀ r ∈ J, Ψ.toFun 1 (r • d) ∈ φ.toFun 1 '' Metric.sphere (0 : E) 1) :
    x ∉ sphereCritical (radialHeight φ) := by
  set γ : ℝ → E := fun r => φ.invFun 1 (Ψ.toFun 1 (r • d))
  refine IsRegularAt.notMem_sphereCritical (contDiff_radialHeight φ)
    ⟨γ, ‖φ.toFun 1 x‖, ?_, ?_, ?_, ?_⟩
  · simp only [γ]
    rw [← hx, φ.left_inv]
  · exact ((φ.smooth_inv_at 1).comp ((Ψ.smooth_at 1).comp
      (contDiff_id.smul contDiff_const))).differentiable (by simp) _
  · filter_upwards [hJ] with r hr
    obtain ⟨y, hy, hyr⟩ := hcol r hr
    show ‖φ.invFun 1 _‖ = 1
    rw [← hyr, φ.left_inv, mem_sphere_zero_iff_norm.1 hy]
  · have : radialHeight φ ∘ γ =ᶠ[𝓝 ‖φ.toFun 1 x‖] fun r => r ^ 2 := by
      filter_upwards [Ioi_mem_nhds (norm_pos_iff.2 hne)] with r hr
      simp [radialHeight, γ, φ.right_inv, hΨ, norm_smul, hd, abs_of_pos (show 0 < r from hr)]
    rw [this.deriv_eq]
    simp [hne]

/-- An edge of a zigzag whose ends have one colour gives, without more critical points or maxima,
a leaf that no puncture reaches. -/
theorem IsZigzag.exists_exchange (h : IsPosition M φ) (hz : IsZigzag M φ)
    (hP : {x ∈ range M.curve | ‖x‖ = 1}.Finite) {σ τ : E} {A : Set E}
    (he : IsEdge (radialHeight φ) σ τ A) (hc : RisesOutward φ σ ↔ RisesOutward φ τ) :
    ∃ φ' σ' m' D', IsPosition M φ' ∧
      (sphereCritical (radialHeight φ')).ncard = (sphereCritical (radialHeight φ)).ncard ∧
      maxima φ' M ≤ maxima φ M ∧ IsLeaf (radialHeight φ') σ' m' D' ∧
      ∀ t, M.curve t ∉ closure D' := by
  set g := radialHeight φ
  have hgc := (contDiff_radialHeight φ).continuous
  have hρ : Continuous fun x => ‖φ.toFun 1 x‖ := (φ.smooth_at 1).continuous.norm
  have hjσ := hz.join σ τ A he
  have hjτ := hz.split σ τ A he
  have hfree := hz.free σ τ A he
  obtain ⟨m, D, hD, hDm, hτD, hDfree⟩ := hz.cap σ τ A he
  have hτnj : ¬ IsJoin g τ := fun hj =>
    hj.not_isJoin_neg (contDiff_radialHeight φ) h.morse h.injOn hjτ
  have hσc : σ ∈ sphereCritical g := hjσ.1
  have hτc : τ ∈ sphereCritical g := by
    simpa [sphereCritical, Function.comp_def, fderiv_fun_neg] using hjτ.1
  have hσ1 : ‖σ‖ = 1 := norm_of_mem_sphereCritical hσc
  have hτ1 : ‖τ‖ = 1 := norm_of_mem_sphereCritical hτc
  set s := ‖φ.toFun 1 σ‖
  set t := ‖φ.toFun 1 τ‖
  have hst : s < t := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) he.lt
  -- the side into which the height rises at both ends
  obtain ⟨o, ho, hoσ, hoτ⟩ : ∃ o : ℝ, o ≠ 0 ∧
      0 < fderiv ℝ (fun z => o * insideFun φ z) (φ.toFun 1 σ) (φ.toFun 1 σ) ∧
      0 < fderiv ℝ (fun z => o * insideFun φ z) (φ.toFun 1 τ) (φ.toFun 1 τ) := by
    obtain ⟨hσs, hσ0⟩ := risesOutward_iff_fderiv_insideFun (h.ne_zero σ hσ1) hσc
    obtain ⟨hτs, hτ0⟩ := risesOutward_iff_fderiv_insideFun (h.ne_zero τ hτ1) hτc
    have hmul : ∀ (o : ℝ) (y : E), fderiv ℝ (fun z => o * insideFun φ z) y y =
        o * fderiv ℝ (insideFun φ) y y := fun o y => by
      rw [fderiv_const_mul ((contDiff_insideFun φ).differentiable (by simp) _)]
      simp
    simp only [hmul]
    rcases hσ0.lt_or_gt with hs | hs
    · refine ⟨-1, by norm_num, by linarith, ?_⟩
      rcases hτ0.lt_or_gt with ht | ht
      · linarith
      · exact absurd (hσs.1 (hc.2 (hτs.2 ht))) hs.not_gt
    · exact ⟨1, one_ne_zero, by linarith, by linarith [hτs.1 (hc.1 (hσs.2 hs))]⟩
  set a := (s + t) / 2 with ha
  have ha1 : s < a := by linarith
  have ha2 : a < t := by linarith
  obtain ⟨Ψ, l, u, T, Nl, Nu, hk⟩ :=
    exists_isEdgeCoordinates h he hjσ hjτ hfree ho hoσ hoτ ha1 ha2
  obtain ⟨α, hα⟩ := hk.exists_isEdgeProfile h he ho
  obtain ⟨hl, hls, -, -, htu⟩ := hk.bounds
  obtain ⟨φ', h', hcrit, hmax, hle, hzero, hone⟩ :=
    hα.toIsColumnProfile.exists_compression h hP hl (hls : l < s) hst (htu : t < u)
  set g' := radialHeight φ'
  have hg'c := (contDiff_radialHeight φ').continuous
  obtain ⟨xa, hxa, hxaa⟩ := he.exists_norm_eq ha1 ha2
  have hA1 : A ⊆ Metric.sphere (0 : E) 1 := fun x hx =>
    mem_sphere_zero_iff_norm.2 (he.of_mem hx).1
  have hband : ∀ {x}, x ∈ closure A → s ≤ ‖φ.toFun 1 x‖ ∧ ‖φ.toFun 1 x‖ ≤ t := fun {x} hx =>
    ⟨le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (he.of_mem_closure hgc hx).2.1,
      le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (he.of_mem_closure hgc hx).2.2⟩
  -- the join stays, the split comes below it
  have hσ0 : ∀ᶠ z in 𝓝 σ, g' z = g z := by
    set B := {x ∈ A | ‖φ.toFun 1 x‖ ∈ Iic a}
    have hσB : σ ∈ closure B := closure_mono
      (show {x | ‖φ.toFun 1 x‖ < a} ∩ A ⊆ B from fun v hv =>
        ⟨hv.2, show ‖φ.toFun 1 v‖ ≤ a from le_of_lt hv.1⟩)
      ((isOpen_lt hρ continuous_const).inter_closure
        (show σ ∈ {x | ‖φ.toFun 1 x‖ < a} ∩ closure A from ⟨ha1, he.mem_lower⟩))
    have hσv := hα.below (closure B)
      (closure_minimal (fun v hv => hA1 hv.1) Metric.isClosed_sphere)
      (he.isPreconnected_band h.ne_zero ordConnected_Iic).closure
      (fun x hx => ⟨hls.le.trans (hband (closure_mono (fun v hv => hv.1) hx)).1,
        closure_minimal (fun v hv => show ‖φ.toFun 1 v‖ ≤ a from hv.2)
          (isClosed_le hρ continuous_const) hx⟩)
      ⟨xa, subset_closure ⟨hxa, hxaa.le⟩, hxa, hxaa⟩ σ hσB
    have h0 : columnValue φ Ψ α σ = 0 := hσv.resolve_right fun ⟨d, hd, hx, hcol⟩ =>
      notMem_sphereCritical_of_column hk.norm hd.1 (h.ne_zero σ hσ1) hx
        (Icc_mem_nhds hls ha1) hcol hσc
    rcases hα.sphere σ hσ1 ⟨hls, hst.trans htu⟩ with h0' | h1' | hcol
    · exact h0'.mono fun z hz0 => hzero z hz0
    · exact absurd (h0.symm.trans h1'.self_of_nhds) zero_ne_one
    · refine absurd hσc (notMem_sphereCritical_of_column (Ψ := Ψ) hk.norm ?_ (h.ne_zero σ hσ1)
        ?_ (Ioo_mem_nhds hls (hst.trans htu)) hcol)
      · rw [norm_smul, ← hk.norm (Ψ.invFun 1 (φ.toFun 1 σ)), Ψ.right_inv, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (h.ne_zero σ hσ1))]
      · rw [smul_inv_smul₀ (norm_ne_zero_iff.2 (h.ne_zero σ hσ1)), Ψ.right_inv]
  have hσg : g' σ = g σ := hσ0.self_of_nhds
  set B := {x ∈ A | ‖φ.toFun 1 x‖ ∈ Ici a}
  have hτB : τ ∈ closure B := closure_mono
    (show {x | a < ‖φ.toFun 1 x‖} ∩ A ⊆ B from fun v hv =>
      ⟨hv.2, show a ≤ ‖φ.toFun 1 v‖ from le_of_lt hv.1⟩)
    ((isOpen_lt continuous_const hρ).inter_closure
      (show τ ∈ {x | a < ‖φ.toFun 1 x‖} ∩ closure A from ⟨ha2, he.mem_upper⟩))
  -- the rim of the cap with the upper band
  set R := closure B ∪ {x ∈ closure D | g x = g τ}
  have hDs : D ⊆ {v : E | ‖v‖ = 1 ∧ g τ < g v} := hD ▸ connectedComponentIn_subset _ _
  have hRp : IsPreconnected R := IsPreconnected.union τ hτB ⟨hτD, rfl⟩
    (he.isPreconnected_band h.ne_zero ordConnected_Ici).closure (h.isPreconnected_rim hD hDm)
  have habove := hα.above R
    (union_subset (closure_minimal (fun v hv => hA1 hv.1) Metric.isClosed_sphere)
      fun v hv => closure_minimal (fun w hw => mem_sphere_zero_iff_norm.2 (hDs hw).1)
        Metric.isClosed_sphere hv.1) hRp
    (fun x hx => by
      rcases hx with hx | ⟨-, hxt⟩
      · exact ⟨closure_minimal (fun v hv => show a ≤ ‖φ.toFun 1 v‖ from hv.2)
          (isClosed_le continuous_const hρ) hx,
          (hband (closure_mono (fun v hv => hv.1) hx)).2.trans htu.le⟩
      · rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hxt]
        exact ⟨ha2.le, htu.le⟩)
    ⟨xa, Or.inl (subset_closure ⟨hxa, hxaa.ge⟩), hxa, hxaa⟩
  have hτg : g' τ < g σ := by
    refine hone τ ((habove τ (Or.inl hτB)).resolve_right fun ⟨d, hd, hx, hcol⟩ => ?_) rfl
    exact notMem_sphereCritical_of_column hk.norm hd.1 (h.ne_zero τ hτ1) hx
      (Icc_mem_nhds ha2 htu) hcol hτc
  -- a point of the rim still above the join is on the closure of the edge
  have hrim : ∀ z, z ∈ closure D → g z = g τ → g σ < g' z → z ∈ closure A := fun z hzD hzτ hzs => by
    have hzt : ‖φ.toFun 1 z‖ = t := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hzτ
    rcases habove z (Or.inr ⟨hzD, hzτ⟩) with h1 | ⟨d, ⟨hd1, z₀, hz₀, hzd⟩, hx, hcol⟩
    · exact absurd (hone z h1 hzt) hzs.not_gt
    set γ : ℝ → E := fun r => φ.invFun 1 (Ψ.toFun 1 (r • d))
    have hγc : Continuous γ := (φ.smooth_inv_at 1).continuous.comp
      ((Ψ.smooth_at 1).continuous.comp (continuous_id.smul continuous_const))
    have hγa : γ a = z₀ := by
      simp only [γ]
      rw [hk.anchor _ (by rw [norm_smul, hd1, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith [norm_nonneg (φ.toFun 1 σ)] : (0:ℝ) < a)]), ← hzd, φ.left_inv]
    obtain ⟨y, -, hy⟩ := he.component
    have hsub : γ '' Ico a t ⊆ A := by
      rw [hy, connectedComponentIn_eq (hy ▸ hz₀ :)]
      refine (isPreconnected_Ico.image _ hγc.continuousOn).subset_connectedComponentIn
        ⟨a, left_mem_Ico.2 ha2, hγa⟩ ?_
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨v, hv, hvr⟩ := hcol r ⟨hr.1, hr.2.le.trans htu.le⟩
      have hr0 : 0 < r := by linarith [hr.1, norm_nonneg (φ.toFun 1 σ)]
      have hρr : ‖φ.toFun 1 (γ r)‖ = r := by
        simp [γ, φ.right_inv, hk.norm, norm_smul, hd1, abs_of_pos hr0]
      refine ⟨?_, pow_lt_pow_left₀ (hρr.symm ▸ ha1.trans_le hr.1) (norm_nonneg _) two_ne_zero,
        pow_lt_pow_left₀ (hρr.symm ▸ hr.2) (norm_nonneg _) two_ne_zero⟩
      show ‖φ.invFun 1 _‖ = 1
      rw [← hvr, φ.left_inv, mem_sphere_zero_iff_norm.1 hv]
    have hγt : γ t = z := by
      simp only [γ]
      rw [← hzt, ← hx, φ.left_inv]
    refine closure_mono hsub (hγt ▸ hγc.continuousWithinAt.mem_closure_image ?_)
    rw [closure_Ico ha2.ne]
    exact right_mem_Icc.2 ha2.le
  set Q := closure A ∪ closure D
  have hcap : ∀ z ∈ closure D, z ∈ D ∨ g z = g τ := fun z hz1 => by
    have hn : ‖z‖ = 1 :=
      closure_minimal (fun v hv => (hDs hv).1) (isClosed_eq continuous_norm continuous_const) hz1
    have hle' : g τ ≤ g z :=
      closure_minimal (fun v hv => (hDs hv).2.le) (isClosed_le continuous_const hgc) hz1
    rcases lt_or_eq_of_le hle' with hlt | heq
    · exact Or.inl (hD ▸ mem_component_of_mem_closure (hD ▸ hz1) hn hlt)
    · exact Or.inr heq.symm
  have hQopen : ∀ z ∈ Q, g σ < g' z → ∀ᶠ v in 𝓝 z, ‖v‖ = 1 → v ∈ Q := by
    intro z hz hzs
    have hgz : g σ < g z := hzs.trans_le (hle z)
    have hzτ : z ≠ τ := fun e => (e ▸ hzs).not_gt hτg
    have hlev : z ∈ closure A → g z = g τ → ∀ᶠ v in 𝓝 z, ‖v‖ = 1 → v ∈ Q := fun hzA hze =>
      (he.eventually_mem_top hD (fun hzc => hzτ (h.injOn hzc hτc hze)) hzA
        (he.top_subset_closure_cap h hτc hτnj hD hτD ⟨hzA, hze⟩) hze).mono
        fun v hv hv1 => (hv hv1).1
    rcases hz with hzA | hzD
    · rcases (he.of_mem_closure hgc hzA).2.2.lt_or_eq with hlt | heq
      · exact (he.eventually_mem hgc (he.mem_of_mem_closure hzA hgz hlt)).mono
          fun v hv hv1 => Or.inl (subset_closure (hv hv1))
      · exact hlev hzA heq
    · rcases hcap z hzD with hzD' | heq
      · exact (eventually_mem_connectedComponentIn hgc (hD ▸ hzD')).mono
          fun v hv hv1 => Or.inr (subset_closure (hD.symm ▸ hv hv1))
      · exact hlev (hrim z hzD heq hzs) heq
  -- the new leaf
  have hcl' : σ ∈ closure {v : E | ‖v‖ = 1 ∧ g' σ < g' v} :=
    mem_closure_iff_nhds.2 fun U hU => by
      obtain ⟨v, ⟨hvU, hv0⟩, hvA⟩ := mem_closure_iff_nhds.1 he.mem_lower _ (inter_mem hU hσ0)
      exact ⟨v, hvU, (he.of_mem hvA).1, by rw [hσg, show g' v = g v from hv0]; exact (he.of_mem hvA).2.1⟩
  obtain ⟨O, hO, hOs⟩ := h'.exists_nhds_above hσ1 hcl'
  obtain ⟨y₁, ⟨hy₁O, hy₁g⟩, hy₁A⟩ := mem_closure_iff_nhds.1 he.mem_lower _ (inter_mem hO hσ0)
  have hy₁up : g' σ < g' y₁ := by
    rw [hσg, show g' y₁ = g y₁ from hy₁g]; exact (he.of_mem hy₁A).2.1
  set D' := connectedComponentIn {v : E | ‖v‖ = 1 ∧ g' σ < g' v} y₁
  have hy₁D : y₁ ∈ D' := mem_connectedComponentIn (show y₁ ∈ {v : E | ‖v‖ = 1 ∧ g' σ < g' v} from
    ⟨(he.of_mem hy₁A).1, hy₁up⟩)
  have hD's : D' ⊆ {v : E | ‖v‖ = 1 ∧ g' σ < g' v} := connectedComponentIn_subset _ _
  have hD'Q : D' ⊆ Q := by
    have : PreconnectedSpace D' :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
    have huniv : {v : D' | (v : E) ∈ Q} = univ :=
      IsClopen.eq_univ ⟨(isClosed_closure.union isClosed_closure).preimage continuous_subtype_val,
        isOpen_iff_eventually.2 fun v hv => by
          filter_upwards [continuous_subtype_val.continuousAt.eventually
            (hQopen v hv (hσg ▸ (hD's v.2).2))] with w hw
          exact hw (hD's w.2).1⟩ ⟨⟨y₁, hy₁D⟩, Or.inl (subset_closure hy₁A)⟩
    exact fun v hv => eq_univ_iff_forall.1 huniv ⟨v, hv⟩
  have hcritD : ∀ v ∈ sphereCritical g, v ∈ D' → v = m := fun v hvc hvD => by
    have hvs : g σ < g' v := hσg ▸ (hD's hvD).2
    have hvσ : v ≠ σ := fun e => (hσg ▸ e ▸ hvs).false
    have hvτ : v ≠ τ := fun e => (e ▸ hvs).not_gt hτg
    rcases hD'Q hvD with hvA | hvC
    · exact absurd (he.critical_closure hgc h.injOn hvA hvc) (by tauto)
    · rcases hcap v hvC with hvC' | heq
      exacts [(Set.ext_iff.1 hDm v).1 ⟨hvc, hvC'⟩, absurd (h.injOn hvc hτc heq) hvτ]
  obtain ⟨m', hm'c, hm'D⟩ := exists_sphereCritical_connectedComponentIn
    (contDiff_radialHeight φ') (he.of_mem hy₁A).1 hy₁up
  rw [show sphereCritical g' = sphereCritical g from hcrit] at hm'c
  replace hm'D : m ∈ D' := hcritD m' hm'c hm'D ▸ hm'D
  replace hm'c : m ∈ sphereCritical g := ((Set.ext_iff.1 hDm m).2 rfl).1
  -- the twin
  set W := connectedComponentIn {v : E | ‖v‖ = 1 ∧ g σ < g v} y₁
  have hAW : A ∪ {τ} ∪ D ⊆ W := by
    refine IsPreconnected.subset_connectedComponentIn ?_ (Or.inl (Or.inl hy₁A)) ?_
    · rw [union_assoc, show A ∪ ({τ} ∪ D) = (A ∪ {τ}) ∪ ({τ} ∪ D) by
        rw [union_assoc, ← union_assoc {τ} {τ} D, union_self]]
      exact IsPreconnected.union τ (Or.inr rfl) (Or.inl rfl)
        (he.isPreconnected.subset_closure subset_union_left
          (union_subset subset_closure (singleton_subset_iff.2 he.mem_upper)))
        ((hD ▸ isPreconnected_connectedComponentIn : IsPreconnected D).subset_closure
          subset_union_right (union_subset (singleton_subset_iff.2 hτD) subset_closure))
    · rintro v ((hv | rfl) | hv)
      exacts [⟨(he.of_mem hv).1, (he.of_mem hv).2.1⟩, ⟨hτ1, he.lt⟩,
        ⟨(hDs hv).1, he.lt.trans (hDs hv).2⟩]
  obtain ⟨-, z₁, z₂, hne12, hz₁, hz₂⟩ := hjσ
  obtain ⟨z, hzne, hzσ⟩ : ∃ z, z ∉ W ∧
      σ ∈ closure (connectedComponentIn {v : E | ‖v‖ = 1 ∧ g σ < g v} z) := by
    by_cases h₁ : z₁ ∈ W
    · exact ⟨z₂, fun h₂ => hne12 (connectedComponentIn_eq h₁ ▸ h₂), hz₂⟩
    · exact ⟨z₁, h₁, hz₁⟩
  obtain ⟨y, ⟨hyO, hy0⟩, hyz⟩ := mem_closure_iff_nhds.1 hzσ _ (inter_mem hO hσ0)
  obtain ⟨hy1, hylt⟩ : y ∈ {v : E | ‖v‖ = 1 ∧ g σ < g v} :=
    connectedComponentIn_subset _ _ hyz
  have hyW : y ∉ W := fun hW => hzne (by
    show z ∈ connectedComponentIn {v : E | ‖v‖ = 1 ∧ g σ < g v} y₁
    rw [connectedComponentIn_eq hW, ← connectedComponentIn_eq hyz]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hyz⟩))
  have hyup : g' σ < g' y := by rw [hσg, show g' y = g y from hy0]; exact hylt
  refine ⟨φ', σ, m, D', h', by rw [show sphereCritical g' = sphereCritical g from hcrit], hmax,
    ⟨hcrit.symm ▸ hσc, connectedComponentIn_eq hm'D, ?_, (hOs y₁ hy₁O (he.of_mem hy₁A).1).1 hy₁up,
      y, fun hyD => hyW ?_, hy1, hyup, (hOs y hyO hy1).1 hyup⟩, fun c hc' => ?_⟩
  · rw [show sphereCritical g' = sphereCritical g from hcrit]
    exact subset_antisymm (fun v hv => hcritD v hv.1 hv.2) (singleton_subset_iff.2 ⟨hm'c, hm'D⟩)
  · refine mem_component_of_mem_closure ?_ hy1 hylt
    refine closure_mono hAW ?_
    rw [closure_union, closure_union]
    exact (hD'Q hyD).imp Or.inl id
  · rcases closure_minimal hD'Q (isClosed_closure.union isClosed_closure) hc' with hA' | hD''
    exacts [hfree c hA', hDfree c hD'']

end Canon.BridgeSphere

end
