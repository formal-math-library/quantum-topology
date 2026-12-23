/-
The embedding of the ellipsoid extends along the lines of a Heegaard plug.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineFlow

/-!
# The embedding extends along the lines

An ellipsoid without the middle of a flow box is embedded in a manifold with a Heegaard plug.  No
line of the plug begins or ends near the bottom or the top, so the embedding extends along the
lines, and only a shorter part of the box is left.

## Main definition

* `SeibergWitten.HeegaardPlug.ContinuesLinesAt`: maps of the box to the plug along the lines.

## Main results

* `SeibergWitten.HeegaardPlug.IsLineFlow.mem_core`: the lines stay in the plug.
* `SeibergWitten.HeegaardPlug.IsPlugPair.exists_extension`: the extension.
-/

open Filter Manifold Metric Module Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T s : ℝ} {E : Ellipsoid o' T} {P : Plug o ι a b c μ β}
  {α η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {χ : ℝ → ℝ} {Φ : ℝ → M → M}

omit [IsManifold (𝓡 3) ∞ X] in
/-- The lines stay in the plug. -/
theorem IsLineFlow.mem_core [T2Space M] [CompactSpace X] [T2Space X] (hΦ : IsLineFlow P α χ Φ)
    (hβs : cylinder 1 0 3 ⊆ β.source) {r r' t₀ : ℝ} (hr : 0 ≤ r) (hr' : r' ≤ 3)
    (hχ : ∀ t ∈ Ioo r r', χ t = 1) (ht₀ : t₀ ∈ Ioo r r') (h0 : t₀ ∉ Icc (1 / 2) (5 / 2)) {z : ℂ}
    (hz : ‖z‖ < 1) {t : ℝ} (ht : t ∈ Ioo r r') :
    Φ (t - t₀) (P.outer (β (z, t₀))) ∈ interior (core β P.outer) ∧
      P.time (Φ (t - t₀) (P.outer (β (z, t₀)))) = t := by
  set γ : ℝ → M := fun t => Φ (t - t₀) (P.outer (β (z, t₀)))
  have hγ : Continuous γ := hΦ.contMDiff.continuous.comp
    ((continuous_id.sub continuous_const).prodMk continuous_const)
  let A : Set ℝ := {t | γ t ∈ interior (core β P.outer) ∧ P.time (γ t) = t}
  have hA (t : ℝ) (ht : t ∈ Ioo r r') (h : t ∈ A) : t ∈ interior A := by
    have h1 : ∀ᶠ t' in 𝓝 t, γ t' ∈ interior (core β P.outer) ∧ P.time (γ t') ∈ Ioo r r' :=
      (hγ.continuousAt.eventually_mem (isOpen_interior.mem_nhds h.1)).and
        ((P.contMDiff_time.continuous.comp hγ).continuousAt.eventually_mem
          (isOpen_Ioo.mem_nhds (show P.time (γ t) ∈ Ioo r r' by rwa [h.2])))
    obtain ⟨ε, hε, h2⟩ := eventually_nhds_iff_ball.1 h1
    have h3 (t' : ℝ) (ht' : t' ∈ ball t ε) : HasDerivAt (fun t => P.time (γ t) - t) 0 t' := by
      have h4 := (hΦ.hasDerivAt_time _ _ (interior_subset (h2 t' ht').1)).comp_sub_const t' t₀
      rw [hχ _ (h2 t' ht').2] at h4
      exact (h4.fun_sub (hasDerivAt_id t')).congr_deriv (sub_self 1)
    refine mem_interior.2 ⟨ball t ε, fun t' ht' => ⟨(h2 t' ht').1, ?_⟩, isOpen_ball,
      mem_ball_self hε⟩
    have h4 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected
      (fun t' ht' => (h3 t' ht').differentiableAt.differentiableWithinAt)
      (fun t' ht' => (h3 t' ht').deriv) ht' (mem_ball_self hε)
    rw [h.2, sub_self] at h4
    exact sub_eq_zero.1 h4
  have hp₀ : (z, t₀) ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2) :=
    ⟨⟨mem_closedBall_zero_iff.2 hz.le, (hr.trans_lt ht₀.1).le, (ht₀.2.trans_le hr').le⟩,
      fun h => h0 h.2⟩
  refine interior_subset (s := A) (isPreconnected_Ioo.subset_of_closure_inter_subset isOpen_interior
    ⟨t₀, ht₀, hA t₀ ht₀ ?_⟩ (fun t ht => hA t ht.2 ?_) ht)
  · have h1 : γ t₀ = P.outer (β (z, t₀)) := by
      simp only [γ, sub_self, hΦ.map_zero]
    refine ⟨?_, h1 ▸ P.time_outer _ hp₀⟩
    by_contra h
    obtain ⟨x', hx', hx'', hxx⟩ := P.exists_of_notMem_interior_core hβs h
    exact hx'' (P.outer.injOn hx' (P.outer_mem_source hβs hp₀) (hxx.trans h1) ▸
      ⟨_, ⟨mem_ball_zero_iff.2 hz, hr.trans_lt ht₀.1, ht₀.2.trans_le hr'⟩, rfl⟩)
  · have h1 : P.time (γ t) = t := closure_minimal (interior_subset.trans fun s hs => hs.2)
      (isClosed_eq (P.contMDiff_time.continuous.comp hγ) continuous_id) ht.1
    have h2 : γ t ∈ core β P.outer := closure_minimal (t := γ ⁻¹' core β P.outer)
      (interior_subset.trans fun s hs => interior_subset (s := core β P.outer) hs.1)
      ((P.isClosed_core hβs).preimage hγ) ht.1
    refine ⟨?_, h1⟩
    by_contra h
    obtain ⟨x', hx', hx'', hxx⟩ := P.exists_of_notMem_interior_core hβs h
    obtain ⟨p, hp, rfl⟩ := P.exists_of_mem_core hx' (hxx ▸ h2)
    have h3 : p.2 = t := (P.time_outer p hp).symm.trans ((congrArg P.time hxx).trans h1)
    have h4 : ‖p.1‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 hp.1.1)
        (not_lt.1 fun h4 => hx'' ⟨p, ⟨mem_ball_zero_iff.2 h4, ?_⟩, rfl⟩)
      rw [h3]
      exact ⟨hr.trans_lt ht.2.1, ht.2.2.trans_le hr'⟩
    have h5 (q : ℝ) (hq : q ∈ Ioo r r') :
        (p.1, q) ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2) ∧ χ q = 1 := by
      refine ⟨⟨⟨hp.1.1, (hr.trans_lt hq.1).le, (hq.2.trans_le hr').le⟩, fun h => ?_⟩, hχ q hq⟩
      have h6 := mem_closedBall_zero_iff.1 h.1
      rw [h4] at h6
      norm_num at h6
    have h6 := hΦ.apply_outer p.1 r r' h5 t t₀ ht.2 ht₀
    have h7 : Φ (t₀ - t) (γ t) = P.outer (β (z, t₀)) := by
      rw [← hΦ.map_add, sub_add_sub_cancel', sub_self, hΦ.map_zero]
    rw [← hxx, ← h3] at h7
    rw [← h3] at h6
    have h8 := β.injOn (hβs (h5 t₀ ht₀).1.1) (hβs hp₀.1) (P.outer.injOn
      (P.outer_mem_source hβs (h5 t₀ ht₀).1) (P.outer_mem_source hβs hp₀) (h6.symm.trans h7))
    exact hz.ne ((congrArg (fun p : ℂ × ℝ => ‖p.1‖) h8).symm.trans h4)

omit [IsManifold (𝓡 3) ∞ X] in
/-- The flow consists of diffeomorphisms. -/
theorem IsLineFlow.isLocalDiffeomorph (hΦ : IsLineFlow P α χ Φ) (t : ℝ) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Φ t) := by
  have h1 (t : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (Φ t) :=
    hΦ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  exact Diffeomorph.isLocalDiffeomorph
    { toFun := Φ t
      invFun := Φ (-t)
      left_inv := fun x => by rw [← hΦ.map_add, neg_add_cancel, hΦ.map_zero]
      right_inv := fun x => by rw [← hΦ.map_add, add_neg_cancel, hΦ.map_zero]
      contMDiff_toFun := h1 t
      contMDiff_invFun := h1 (-t) }

/-- The map `Γ` continues the lines of the box into the plug, at the times near `t`. -/
structure ContinuesLinesAt (E : Ellipsoid o' T) (P : Plug o ι a b c μ β)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (Γ : ℂ × ℝ → M) (t : ℝ) : Prop where
  eq_outer (z : ℂ) (hz : (z, t) ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2)) :
    Γ (z, t) = P.outer (β (z, t))
  injOn : InjOn (fun z => Γ (z, t)) (closedBall 0 1)
  mem_core (z : ℂ) (hz : ‖z‖ < 1) : Γ (z, t) ∈ interior (core β P.outer)
  time_eq (z : ℂ) (hz : ‖z‖ < 1) : P.time (Γ (z, t)) = t
  isLocalDiffeomorphAt (z : ℂ) (hz : ‖z‖ < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Γ (z, t)
  pullback_extDeriv (z : ℂ) (hz : ‖z‖ < 1) :
    pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Γ (extDeriv (𝓡 3) α) (z, t) =
      pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β (extDeriv (𝓡 3) E.form) (z, t)

/-- The condition depends only on the map at the times near `t`. -/
theorem ContinuesLinesAt.congr {Γ Γ' : ℂ × ℝ → M} {t : ℝ} (h : ContinuesLinesAt E P α Γ t)
    (h' : ∀ᶠ t' in 𝓝 t, ∀ z, Γ (z, t') = Γ' (z, t')) : ContinuesLinesAt E P α Γ' t := by
  have h1 (z : ℂ) : Γ =ᶠ[𝓝 (z, t)] Γ' :=
    (continuous_snd.continuousAt.eventually h').mono fun q hq => hq q.1
  have h2 (z : ℂ) := h'.self_of_nhds z
  exact ⟨fun z hz => (h2 z).symm.trans (h.eq_outer z hz), h.injOn.congr fun z _ => h2 z,
    fun z hz => h2 z ▸ h.mem_core z hz, fun z hz => h2 z ▸ h.time_eq z hz,
    fun z hz => isLocalDiffeomorphAt_congr_of_eventuallyEq (h.isLocalDiffeomorphAt z hz) (h1 z),
    fun z hz => (pullback_congr (h1 z) _).symm.trans (h.pullback_extDeriv z hz)⟩

/-- The lines continue into the plug. -/
theorem IsPlugPair.continuesLinesAt [T2Space M] [CompactSpace X] [T2Space X]
    (h : IsPlugPair E P (s ^ 2 / (4 * π)) α η) (hs : 0 < s) (hβ : E.IsBox s β)
    (hβs : cylinder 1 0 3 ⊆ β.source) (hΦ : IsLineFlow P α χ Φ) {r r' q q' t₀ : ℝ} (hr : 0 ≤ r)
    (hr' : r' ≤ 3) (hχ : ∀ t ∈ Ioo r r', χ t = 1)
    (hq : Ioo r r' \ Icc (1 / 2) (5 / 2) = Ioo q q') (ht₀ : t₀ ∈ Ioo q q') {t : ℝ}
    (ht : t ∈ Ioo r r') :
    ContinuesLinesAt E P α (fun p => Φ (p.2 - t₀) (P.outer (β (p.1, t₀)))) t := by
  have ht₁ : t₀ ∈ Ioo r r' \ Icc (1 / 2) (5 / 2) := hq ▸ ht₀
  have h1 (z : ℂ) (hz : ‖z‖ ≤ 1) (t : ℝ) (ht : t ∈ Ioo q q') :
      (z, t) ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2) ∧ χ t = 1 := by
    rw [← hq] at ht
    exact ⟨⟨⟨mem_closedBall_zero_iff.2 hz, (hr.trans_lt ht.1.1).le, (ht.1.2.trans_le hr').le⟩,
      fun h => ht.2 h.2⟩, hχ t ht.1⟩
  have h2 (p : ℂ × ℝ) (hp : p ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2))
      (hJ : p.2 ∈ Ioo r r') : Φ (p.2 - t₀) (P.outer (β (p.1, t₀))) = P.outer (β p) := by
    by_cases hp2 : p.2 ∈ Icc (1 / 2) (5 / 2)
    · refine hΦ.apply_outer p.1 r r' (fun t ht => ⟨⟨⟨hp.1.1, (hr.trans_lt ht.1).le,
        (ht.2.trans_le hr').le⟩, fun h => hp.2 ⟨h.1, hp2⟩⟩, hχ t ht⟩) t₀ p.2 ht₁.1 hJ
    · exact hΦ.apply_outer p.1 q q' (h1 p.1 (mem_closedBall_zero_iff.1 hp.1.1)) t₀ p.2 ht₀
        (hq ▸ ⟨hJ, hp2⟩)
  let σ : (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) :=
    { toFun := fun p => (p.1, p.2 - (t - t₀))
      invFun := fun p => (p.1, p.2 + (t - t₀))
      left_inv := fun p => Prod.ext rfl (sub_add_cancel _ _)
      right_inv := fun p => Prod.ext rfl (add_sub_cancel_right _ _)
      contMDiff_toFun := ContDiff.contMDiff
        (show ContDiff ℝ ∞ fun p : ℂ × ℝ => (p.1, p.2 - (t - t₀)) by fun_prop)
      contMDiff_invFun := ContDiff.contMDiff
        (show ContDiff ℝ ∞ fun p : ℂ × ℝ => (p.1, p.2 + (t - t₀)) by fun_prop) }
  have hσ (z : ℂ) : σ (z, t) = (z, t₀) := Prod.ext rfl (sub_sub_cancel _ _)
  have h3 (z : ℂ) (hz : ‖z‖ < 1) : Φ (t - t₀) ∘ (P.outer ∘ β) ∘ σ =ᶠ[𝓝 (z, t)]
      fun p => Φ (p.2 - t₀) (P.outer (β (p.1, t₀))) := by
    filter_upwards [σ.continuous.continuousAt.eventually_mem ((isOpen_ball.prod isOpen_Ioo).mem_nhds
      (hσ z ▸ ⟨mem_ball_zero_iff.2 hz, ht₀⟩ : σ (z, t) ∈ ball (0 : ℂ) 1 ×ˢ Ioo q q'))] with y hy
    have h5 := h2 (σ y) (h1 y.1 (mem_ball_zero_iff.1 hy.1).le _ hy.2).1 (hq ▸ hy.2).1
    refine (congrArg (Φ (t - t₀)) h5.symm).trans ((hΦ.map_add _ _ _).symm.trans ?_)
    exact congrArg (fun t => Φ t (P.outer (β (y.1, t₀)))) (by change _ + (y.2 - _ - t₀) = _; ring)
  have h4 (z : ℂ) (hz : ‖z‖ < 1) :
      σ (z, t) ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2) := hσ z ▸ (h1 z hz.le t₀ ht₀).1
  have h5 (z : ℂ) (hz : ‖z‖ < 1) := (hβ.isSmoothChart.isLocalDiffeomorphAt (hβs (h4 z hz).1)).comp
    (𝓡 3) M (P.isSmoothChart_outer.isLocalDiffeomorphAt (P.outer_mem_source hβs (h4 z hz)))
  have h6 (z : ℂ) (hz : ‖z‖ < 1) := (σ.isLocalDiffeomorph (z, t)).comp (𝓡 3) M (h5 z hz)
  refine ⟨fun z hz => h2 _ hz ht, fun z hz z' hz' hzz => ?_,
    fun z hz => (hΦ.mem_core hβs hr hr' hχ ht₁.1 ht₁.2 hz ht).1,
    fun z hz => (hΦ.mem_core hβs hr hr' hχ ht₁.1 ht₁.2 hz ht).2,
    fun z hz => isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((h6 z hz).comp (𝓡 3) M (hΦ.isLocalDiffeomorph _ _)) (h3 z hz), fun z hz => ?_⟩
  · have h7 := congrArg (Φ (t₀ - t)) hzz
    simp only [← hΦ.map_add, sub_add_sub_cancel', sub_self, hΦ.map_zero] at h7
    have hz₁ := (h1 z (mem_closedBall_zero_iff.1 hz) t₀ ht₀).1
    have hz₂ := (h1 z' (mem_closedBall_zero_iff.1 hz') t₀ ht₀).1
    exact congrArg Prod.fst (β.injOn (hβs hz₁.1) (hβs hz₂.1)
      (P.outer.injOn (P.outer_mem_source hβs hz₁) (P.outer_mem_source hβs hz₂) h7))
  · rw [← pullback_congr (h3 z hz), ← pullback_pullback_apply
      ((h6 z hz).mdifferentiableAt (by simp))
      ((hΦ.isLocalDiffeomorph _ _).mdifferentiableAt (by simp)), hΦ.pullback_extDeriv,
      ← pullback_pullback_apply ((σ.isLocalDiffeomorph (z, t)).mdifferentiableAt (by simp))
        ((h5 z hz).mdifferentiableAt (by simp))]
    refine ContinuousAlternatingMap.ext fun v : Fin 2 → ℂ × ℝ => ?_
    have h7 : HasFDerivAt σ (.id ℝ (ℂ × ℝ)) (z, t) :=
      (show HasFDerivAt (fun q : ℂ × ℝ => (q.1, q.2 - (t - t₀))) _ (z, t) from
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub_const _)).congr_fderiv
          (ContinuousLinearMap.ext fun _ => rfl)
    have h8 : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
    have h9 : (z, t) ∈ β.source :=
      hβs ⟨mem_closedBall_zero_iff.2 hz.le, (hr.trans_lt ht.1).le, (ht.2.trans_le hr').le⟩
    rw [h8]
    refine Eq.trans ?_ ((h.extDeriv_shell hs hβ hβs (h4 z hz) (v 0) (v 1)).trans
      (hβ.extDeriv_apply hs h9 (v 0) (v 1)).symm)
    refine (pullback_apply σ _ (z, t) ![v 0, v 1]).trans ?_
    rw [h7.hasMFDerivAt.mfderiv]
    rfl

/-- There are such maps below the time `3 / 4` and above `9 / 4`. -/
theorem IsPlugPair.exists_continuesLinesAt [T2Space M] [CompactSpace M] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] (h : IsPlugPair E P (s ^ 2 / (4 * π)) α η) (hs : 0 < s) (hβ : E.IsBox s β)
    (hβs : cylinder 1 0 3 ⊆ β.source) :
    ∃ Γ, ∀ t ∈ Ioo (0 : ℝ) (3 / 4) ∪ Ioo (9 / 4) 3, ContinuesLinesAt E P α Γ t := by
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, ℝ)
    (s := Icc (7 / 8 : ℝ) (17 / 8)) (t := Iic (3 / 4) ∪ Ici (9 / 4)) isClosed_Icc
    (isClosed_Iic.union isClosed_Ici) (disjoint_left.2 fun t ht ht' => by
      obtain ht' | ht' := ht'
      · linarith [ht.1, mem_Iic.1 ht']
      · linarith [ht.2, mem_Ici.1 ht'])
  have h0 (t : ℝ) (ht : t ∈ Ioo (7 / 8) (17 / 8)) : t ∉ tsupport χ :=
    notMem_tsupport_iff_eventuallyEq.2 (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun t ht =>
      hχ0 (Ioo_subset_Icc_self ht))
  obtain ⟨Φ, hΦ⟩ := h.exists_isLineFlow hs hβ hβs χ.contMDiff.contDiff (h0 1 (by norm_num))
    (h0 2 (by norm_num))
  refine ⟨fun p => if p.2 < 1 then Φ (p.2 - 1 / 4) (P.outer (β (p.1, 1 / 4)))
    else Φ (p.2 - 11 / 4) (P.outer (β (p.1, 11 / 4))), fun t ht => ?_⟩
  obtain ht | ht := ht
  · refine (h.continuesLinesAt hs hβ hβs hΦ (r := 0) (r' := 3 / 4) (q := 0) (q' := 1 / 2)
      (t₀ := 1 / 4) le_rfl (by norm_num) (fun t ht => hχ1 (.inl ht.2.le)) ?_ (by norm_num)
      ht).congr ?_
    · refine Subset.antisymm (fun t ht => ⟨ht.1.1, not_le.1 fun h => ht.2 ⟨h, ?_⟩⟩)
        fun t ht => ⟨⟨ht.1, ht.2.trans (by norm_num)⟩, fun h => ht.2.not_ge h.1⟩
      linarith [ht.1.2]
    · filter_upwards [isOpen_Iio.mem_nhds (ht.2.trans (by norm_num) : t < 1)] with t' ht' z using
        (if_pos ht').symm
  · refine (h.continuesLinesAt hs hβ hβs hΦ (r := 9 / 4) (r' := 3) (q := 5 / 2) (q' := 3)
      (t₀ := 11 / 4) (by norm_num) le_rfl (fun t ht => hχ1 (.inr ht.1.le)) ?_ (by norm_num)
      ht).congr ?_
    · refine Subset.antisymm (fun t ht => ⟨not_le.1 fun h => ht.2 ⟨?_, h⟩, ht.1.2⟩)
        fun t ht => ⟨⟨lt_trans (by norm_num) ht.1, ht.2⟩, fun h => ht.1.not_ge h.2⟩
      linarith [ht.1.1]
    · filter_upwards [isOpen_Ioi.mem_nhds (lt_trans (by norm_num) ht.1 : 1 < t)] with t' ht' z using
        (if_neg ht'.not_gt).symm

/-- **The embedding of the ellipsoid** extends along the lines of the plug, up to the times `3 / 4`
from below and `9 / 4` from above. -/
theorem IsPlugPair.exists_extension [T2Space M] [CompactSpace M] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] (h : IsPlugPair E P (s ^ 2 / (4 * π)) α η) (hs : 0 < s) (hs1 : s < 1 / 8)
    (hβ : E.IsBox s β) : ∃ f : OpenPartialHomeomorph X M, IsSmoothChart (𝓡 3) (𝓡 3) f ∧
      f.source = (β '' cylinder (1 / 2) (3 / 4) (9 / 4))ᶜ ∧
      (∀ x ∈ P.outer.source, f x = P.outer x) ∧
      (∀ p ∈ cylinder 1 0 3 \ cylinder (1 / 2) (3 / 4) (9 / 4), P.time (f (β p)) = p.2) ∧
      ∀ x ∈ f.source, pullback (𝓡 3) (𝓡 3) f η x = E.coform x ∧
        pullback (𝓡 3) (𝓡 3) f (extDeriv (𝓡 3) α) x = extDeriv (𝓡 3) E.form x := by
  classical
  have hβs := hβ.cylinder_subset hs hs1
  obtain ⟨Γ, hΓ⟩ := h.exists_continuesLinesAt hs hβ hβs
  let D : Set (ℂ × ℝ) := ball 0 1 ×ˢ (Ioo 0 (3 / 4) ∪ Ioo (9 / 4) 3)
  have hDo : IsOpen D := isOpen_ball.prod (isOpen_Ioo.union isOpen_Ioo)
  have hDc : D ⊆ cylinder 1 0 3 := prod_mono ball_subset_closedBall (union_subset
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num)))
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl)))
  obtain ⟨f, hf, hfD⟩ : ∃ f : X → M, (∀ x ∈ P.outer.source, f x = P.outer x) ∧
      ∀ p ∈ D, f (β p) = Γ p := by
    refine ⟨fun x => if x ∈ P.outer.source then P.outer x else Γ (β.symm x), fun x hx => if_pos hx,
      fun p hp => ?_⟩
    by_cases hx : β p ∈ P.outer.source
    · refine (if_pos hx).trans ((hΓ p.2 hp.2).eq_outer p.1 ⟨hDc hp, fun h => ?_⟩).symm
      rw [P.outer_source] at hx
      exact hx ⟨p, h, rfl⟩
    · exact (if_neg hx).trans (congrArg Γ (β.left_inv (hβs (hDc hp))))
  have hU : (β '' cylinder (1 / 2) (3 / 4) (9 / 4))ᶜ = P.outer.source ∪ β '' D := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset ?_ ?_)
    · by_cases hx' : x ∈ P.outer.source
      · exact .inl hx'
      · rw [P.outer_source, notMem_compl_iff] at hx'
        obtain ⟨p, hp, rfl⟩ := hx'
        refine .inr ⟨p, ⟨closedBall_subset_ball (by norm_num) hp.1, ?_⟩, rfl⟩
        by_cases h1 : p.2 < 3 / 4
        · exact .inl ⟨lt_of_lt_of_le (by norm_num) hp.2.1, h1⟩
        · refine .inr ⟨not_le.1 fun h2 => hx ⟨p, ⟨hp.1, not_lt.1 h1, h2⟩, rfl⟩, ?_⟩
          exact hp.2.2.trans_lt (by norm_num)
    · rw [P.outer_source]
      exact compl_subset_compl.2 (image_mono (prod_mono_right (Icc_subset_Icc (by norm_num)
        (by norm_num))))
    · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
      have hq' : q ∈ cylinder 1 0 3 := prod_mono (closedBall_subset_closedBall (by norm_num))
        (Icc_subset_Icc (by norm_num) (by norm_num)) hq
      obtain rfl := β.injOn (hβs hq') (hβs (hDc hp)) hqp
      exact hp.2.elim (fun h => h.2.not_ge hq.2.1) fun h => h.1.not_ge hq.2.2
  have heq (p : ℂ × ℝ) (hp : p ∈ D) (x : X) (hx : x ∈ P.outer.source ∪ β '' D)
      (hxp : f x = f (β p)) : x = β p := by
    have hp1 := mem_ball_zero_iff.1 hp.1
    have h1 : f x = Γ p := hxp.trans (hfD p hp)
    have h2 (q : ℂ × ℝ) (hq : q.1 ∈ closedBall 0 1) (h2 : q.2 = p.2) (h3 : Γ q = Γ p) : q = p := by
      obtain ⟨z, t⟩ := q
      obtain rfl : t = p.2 := h2
      exact Prod.ext ((hΓ p.2 hp.2).injOn hq (ball_subset_closedBall hp.1) h3) rfl
    obtain hx | ⟨q, hq, rfl⟩ := hx
    · rw [hf x hx] at h1
      obtain ⟨q, hq, rfl⟩ := P.exists_of_mem_core hx
        (h1 ▸ interior_subset ((hΓ p.2 hp.2).mem_core p.1 hp1))
      have h3 : q.2 = p.2 := (P.time_outer q hq).symm.trans
        ((congrArg P.time h1).trans ((hΓ p.2 hp.2).time_eq p.1 hp1))
      rw [h2 q hq.1.1 h3 (((hΓ q.2 (h3 ▸ hp.2)).eq_outer q.1 hq).trans h1)]
    · rw [hfD q hq] at h1
      rw [h2 q (ball_subset_closedBall hq.1) (((hΓ q.2 hq.2).time_eq q.1
        (mem_ball_zero_iff.1 hq.1)).symm.trans ((congrArg P.time h1).trans
          ((hΓ p.2 hp.2).time_eq p.1 hp1))) h1]
  have hloc : ∀ x ∈ P.outer.source ∪ β '' D, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := by
    rintro x (hx | ⟨p, hp, rfl⟩)
    · exact isLocalDiffeomorphAt_congr_of_eventuallyEq
        (P.isSmoothChart_outer.isLocalDiffeomorphAt hx)
        (eventually_of_mem (P.outer.open_source.mem_nhds hx) fun y hy => (hf y hy).symm)
    · have hps := hβs (hDc hp)
      have h1 : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ β.symm (β p) :=
        IsSmoothChart.isLocalDiffeomorphAt (f := β.symm)
          ⟨hβ.isSmoothChart.contMDiffOn_symm, hβ.isSmoothChart.contMDiffOn⟩ (β.map_source hps)
      have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Γ (β.symm (β p)) := by
        rw [β.left_inv hps]
        exact (hΓ p.2 hp.2).isLocalDiffeomorphAt p.1 (mem_ball_zero_iff.1 hp.1)
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq (h1.comp (𝓡 3) M h2) ?_
      filter_upwards [(β.isOpen_image_of_subset_source hDo (hDc.trans hβs)).mem_nhds ⟨p, hp, rfl⟩]
      rintro _ ⟨q, hq, rfl⟩
      exact (congrArg Γ (β.left_inv (hβs (hDc hq)))).trans (hfD q hq).symm
  have hinj : InjOn f (P.outer.source ∪ β '' D) := by
    intro x hx y hy hxy
    obtain hx' | ⟨p, hp, rfl⟩ := hx
    · obtain hy' | ⟨p, hp, rfl⟩ := hy
      · exact P.outer.injOn hx' hy' (by rwa [hf x hx', hf y hy'] at hxy)
      · exact heq p hp x (.inl hx') hxy
    · exact (heq p hp y hy hxy.symm).symm
  have : Nonempty X := ⟨β 0⟩
  obtain ⟨f, hfs, hfU, rfl⟩ := exists_isSmoothChart (P.outer.open_source.union
    (β.isOpen_image_of_subset_source hDo (hDc.trans hβs))) hinj hloc
  refine ⟨f, hfs, hfU.trans hU.symm, hf, fun p hp => ?_, fun x hx => ?_⟩
  · by_cases hx : β p ∈ P.outer.source
    · rw [hf _ hx]
      rw [P.outer_source] at hx
      exact P.time_outer p ⟨hp.1, fun h => hx ⟨p, h, rfl⟩⟩
    · have h1 : β p ∈ (β '' cylinder (1 / 2) (3 / 4) (9 / 4))ᶜ := by
        rintro ⟨q, hq, hqp⟩
        have hq' : q ∈ cylinder 1 0 3 := prod_mono (closedBall_subset_closedBall (by norm_num))
          (Icc_subset_Icc (by norm_num) (by norm_num)) hq
        exact hp.2 (β.injOn (hβs hq') (hβs hp.1) hqp ▸ hq)
      obtain ⟨q, hq, hqp⟩ := (hU ▸ h1).resolve_left hx
      obtain rfl := β.injOn (hβs (hDc hq)) (hβs hp.1) hqp
      rw [hfD q hq]
      exact (hΓ q.2 hq.2).time_eq q.1 (mem_ball_zero_iff.1 hq.1)
  · obtain hx' | ⟨p, hp, rfl⟩ := hfU ▸ hx
    · have h1 : f =ᶠ[𝓝 x] P.outer := eventually_of_mem (P.outer.open_source.mem_nhds hx') hf
      exact ⟨(pullback_congr h1 _).trans (h.coform_outer x hx'),
        (pullback_congr h1 _).trans (h.extDeriv_outer hx')⟩
    · have hps := hβs (hDc hp)
      have hp1 := mem_ball_zero_iff.1 hp.1
      have h1 : f ∘ β =ᶠ[𝓝 p] Γ := eventually_of_mem (hDo.mem_nhds hp) hfD
      have h2 {k : ℕ} {σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ}
          {τ : (x : X) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ}
          (h : pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Γ σ p = pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β τ p) :
          pullback (𝓡 3) (𝓡 3) f σ (β p) = τ (β p) :=
        eq_of_pullback_eq (hβ.isSmoothChart.mdifferentiable.mfderiv_surjective hps)
          (σ := pullback (𝓡 3) (𝓡 3) f σ) ((pullback_pullback_apply
            (hβ.isSmoothChart.mdifferentiable.mdifferentiableAt hps)
            (hfs.mdifferentiable.mdifferentiableAt hx) σ).trans ((pullback_congr h1 σ).trans h))
      refine ⟨h2 (ContinuousAlternatingMap.ext_fin_one fun v : ℂ × ℝ => ?_),
        h2 ((hΓ p.2 hp.2).pullback_extDeriv p.1 hp1)⟩
      refine (pullback_apply_one Γ p η v).trans (Eq.trans ?_
        ((pullback_apply_one β p _ v).trans (hβ.coform_apply hs hps v)).symm)
      have ht := P.contMDiff_time.mdifferentiableAt (by simp) (x := Γ p)
      have h3 : P.time ∘ Γ =ᶠ[𝓝 p] Prod.snd := eventually_of_mem (hDo.mem_nhds hp) fun q hq =>
        (hΓ q.2 hq.2).time_eq q.1 (mem_ball_zero_iff.1 hq.1)
      have h4 := mfderiv_comp p ht
        (((hΓ p.2 hp.2).isLocalDiffeomorphAt p.1 hp1).mdifferentiableAt (by simp))
      rw [h3.mfderiv_eq, (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).hasMFDerivAt.mfderiv] at h4
      rw [h.coform_core _ (interior_subset ((hΓ p.2 hp.2).mem_core p.1 hp1))]
      exact (differential_apply ht _).trans (congrArg (fun A => A v) h4).symm

end SeibergWitten.HeegaardPlug
