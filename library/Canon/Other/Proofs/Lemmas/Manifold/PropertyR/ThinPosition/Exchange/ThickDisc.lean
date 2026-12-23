import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscExtension
import Canon.Other.Proofs.Lemmas.Topology.Plane.EmbeddingExtension
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Thick discs from surfaces in space

A Jordan curve in the domain of a smoothly immersed plane region in space, with its inside in the
domain, bounds a disc of the surface, and the disc is the middle of an open thickened plane of the
three-sphere, along the cross product of the partial derivatives. The curve may be given on the
frontier of any plane convex body, such as the half disc with its two corners.

## Main results

* `Canon.exists_thickDisc_of_immersion`
* `Canon.ThinPosition.exists_thick_halfDisc`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The plane embeds into any neighbourhood of a compact convex body, fixing the body. -/
theorem exists_squeeze_to_convex {C U : Set ℂ} (hC : Convex ℝ C) (hCc : IsCompact C)
    (hne : (interior C).Nonempty) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ σ : ℂ → ℂ, IsOpenEmbedding σ ∧ range σ ⊆ U ∧ EqOn σ id C := by
  obtain ⟨φ, -, hφ, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hC hne hCc.isBounded
  rw [hCc.isClosed.closure_eq] at hφ
  obtain ⟨ε, hε, hεU⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (φ.isOpenMap U hU) (hφ ▸ image_mono hCU)
  set s : ℂ → ℂ := fun z =>
    ((1 + ε * (max 0 (‖z‖ - 1) / (1 + max 0 (‖z‖ - 1)))) / (1 + max 0 (‖z‖ - 1))) • z
  have hs : Continuous s := by
    have hpos : ∀ z : ℂ, 1 + max 0 (‖z‖ - 1) ≠ 0 := fun z => by positivity
    fun_prop (disch := exact hpos)
  have hin : ∀ z : ℂ, ‖z‖ ≤ 1 → s z = z := fun z hz => by
    simp [s, max_eq_left (sub_nonpos.2 hz)]
  have hout : ∀ z : ℂ, 1 < ‖z‖ → ‖s z‖ = 1 + ε * ((‖z‖ - 1) / ‖z‖) := fun z hz => by
    have h0 : 0 ≤ ‖z‖ - 1 := by linarith
    simp only [s, max_eq_right h0, norm_smul, show 1 + (‖z‖ - 1) = ‖z‖ by ring]
    rw [Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]
  have hinj : Injective s := by
    intro z w h
    have hn : ∀ u v : ℂ, 1 < ‖u‖ → ‖v‖ ≤ 1 → s u ≠ s v := fun u v hu hv e => by
      have h1 := hout u hu
      rw [e, hin v hv] at h1
      have : 0 < ε * ((‖u‖ - 1) / ‖u‖) := mul_pos hε (div_pos (by linarith) (by linarith))
      linarith
    rcases le_or_gt ‖z‖ 1 with hz | hz <;> rcases le_or_gt ‖w‖ 1 with hw | hw
    · rwa [hin z hz, hin w hw] at h
    · exact absurd h.symm (hn w z hw hz)
    · exact absurd h (hn z w hz hw)
    · have h1 := congrArg norm h
      rw [hout z hz, hout w hw, add_right_inj, mul_right_inj' hε.ne',
        div_eq_div_iff (by linarith) (by linarith)] at h1
      have hzw : ‖z‖ = ‖w‖ := by nlinarith
      simp only [s, hzw] at h
      refine smul_right_injective ℂ ?_ h
      have : 0 ≤ max 0 (‖w‖ - 1) := le_max_left _ _
      positivity
  refine ⟨φ.symm ∘ s ∘ φ, φ.symm.isOpenEmbedding.comp
    ((isOpenEmbedding_plane hs hinj).comp φ.isOpenEmbedding), ?_, fun x hx => ?_⟩
  · rintro - ⟨x, rfl⟩
    suffices s (φ x) ∈ φ '' U by
      obtain ⟨y, hy, he⟩ := this
      simpa [← he] using hy
    refine hεU ?_
    rcases le_or_gt ‖φ x‖ 1 with h | h
    · rw [hin _ h]
      exact self_subset_cthickening _ (mem_closedBall_zero_iff.2 h)
    · rw [cthickening_closedBall hε.le zero_le_one, mem_closedBall_zero_iff, hout _ h]
      have : (‖φ x‖ - 1) / ‖φ x‖ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      nlinarith
  · have : φ x ∈ closedBall (0 : ℂ) 1 := hφ ▸ mem_image_of_mem φ hx
    simp [hin _ (mem_closedBall_zero_iff.1 this)]

/-- The derivative of the thickening along the normal is injective. -/
theorem injective_thicken {A : ℂ →L[ℝ] E} (hA : Injective A) {v : ℂ} {t : ℝ}
    (h : A v + t • normalVector (A 1) (A Complex.I) = 0) : v = 0 ∧ t = 0 := by
  have hne : ∀ c : ℝ, A Complex.I ≠ c • A 1 := fun c e => by
    have := congrArg Complex.im (hA (e.trans (map_smul A c 1).symm))
    simp at this
  have h1 : A 1 ≠ 0 := fun e => one_ne_zero (hA (e.trans (map_zero A).symm))
  have hv : A v = v.re • A 1 + v.im • A Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.real_smul]
  rw [hv] at h
  obtain ⟨ha, hb, hc⟩ := frame_independent h1 hne h
  exact ⟨Complex.ext ha hb, hc⟩

/-- Near a compact set an immersed plane region of space is the middle of a thickened one. -/
theorem exists_thicken {U K : Set ℂ} (hU : IsOpen U) (hKc : IsCompact K) (hKU : K ⊆ U)
    {g : ℂ → E} (hg : ContDiffOn ℝ ∞ g U) (hgi : InjOn g K)
    (hd : ∀ z ∈ U, Injective (fderiv ℝ g z)) :
    ∃ W δ, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ 0 < δ ∧ ∃ e : ℂ × ℝ → E,
      ContinuousOn e (W ×ˢ Ioo (-δ) δ) ∧ InjOn e (W ×ˢ Ioo (-δ) δ) ∧
      (∀ p ∈ W ×ˢ Ioo (-δ) δ, map e (𝓝 p) = 𝓝 (e p)) ∧ ∀ z, e (z, 0) = g z := by
  set ν : ℂ → E := fun z => normalVector (fderiv ℝ g z 1) (fderiv ℝ g z Complex.I)
  set e : ℂ × ℝ → E := fun p => g p.1 + p.2 • ν p.1
  have hU' : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hν : ContDiffOn ℝ ∞ ν U := by
    have hd' := hg.fderiv_of_isOpen (m := ∞) hU le_rfl
    have h1 : ∀ v, ContDiffOn ℝ ∞ (fun z => (fderiv ℝ g z v).ofLp) U := fun v =>
      (PiLp.contDiff_ofLp (p := 2)).comp_contDiffOn (hd'.clm_apply contDiffOn_const)
    refine (PiLp.contDiff_toLp (p := 2)).comp_contDiffOn (contDiffOn_pi.2 fun i => ?_)
    have hc : ∀ v j, ContDiffOn ℝ ∞ (fun z => fderiv ℝ g z v j) U := fun v j =>
      contDiffOn_pi.1 (h1 v) j
    fin_cases i <;>
      · simp [cross_apply]
        exact ((hc _ _).mul (hc _ _)).sub ((hc _ _).mul (hc _ _))
  have he : ContDiffOn ℝ ∞ e (U ×ˢ univ) :=
    (hg.comp contDiffOn_fst fun p hp => hp.1).add
      (contDiffOn_snd.smul (hν.comp contDiffOn_fst fun p hp => hp.1))
  have heq : ∀ z, e (z, 0) = g z := fun z => by simp [e]
  have hstrict : ∀ z ∈ U, ∃ A : (ℂ × ℝ) ≃L[ℝ] E,
      HasStrictFDerivAt e (A : ℂ × ℝ →L[ℝ] E) (z, 0) := by
    intro z hz
    have hga := hg.contDiffAt (hU.mem_nhds hz)
    have hgν : DifferentiableAt ℝ ν z :=
      (hν.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hfd : HasFDerivAt e ((fderiv ℝ g z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
        (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (ν z)) (z, 0) := by
      have h1 : HasFDerivAt (fun p : ℂ × ℝ => g p.1)
          ((fderiv ℝ g z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (z, 0) :=
        (hga.differentiableAt (by simp)).hasFDerivAt.comp (z, (0 : ℝ)) hasFDerivAt_fst
      have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (z, (0 : ℝ)))).fun_smul
        (hgν.hasFDerivAt.comp (z, (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (p := (z, (0 : ℝ)))))
      refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
      simp
    set B := (fderiv ℝ g z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
      (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (ν z)
    have hB : Injective B := (injective_iff_map_eq_zero _).2 fun q hq => by
      obtain ⟨h1, h2⟩ := injective_thicken (v := q.1) (t := q.2) (hd z hz)
        (by simpa [B, ν] using hq)
      exact Prod.ext h1 h2
    let A : (ℂ × ℝ) ≃L[ℝ] E := (LinearEquiv.ofBijective (B : ℂ × ℝ →ₗ[ℝ] E)
      ⟨hB, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hB⟩
      ).toContinuousLinearEquiv
    exact ⟨A, ((he.contDiffAt (hU'.mem_nhds ⟨hz, trivial⟩)).hasStrictFDerivAt' hfd
      (by simp)).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)⟩
  choose A hA using hstrict
  obtain ⟨T, hT, hTi⟩ := InjOn.exists_mem_nhdsSet (f := e) (s := K ×ˢ {(0 : ℝ)})
    (fun p hp q hq h => Prod.ext (hgi hp.1 hq.1 (by
      simpa [e, mem_singleton_iff.1 hp.2, mem_singleton_iff.1 hq.2] using h))
      ((hp.2 : p.2 = 0).trans (hq.2 : q.2 = 0).symm))
    (hKc.prod isCompact_singleton)
    (fun p hp => (he.continuousOn.continuousAt (hU'.mem_nhds ⟨hKU hp.1, trivial⟩)))
    fun p hp => by
      obtain ⟨z, hz, rfl⟩ : ∃ z ∈ K, (z, (0 : ℝ)) = p :=
        ⟨p.1, hp.1, Prod.ext rfl (hp.2 : p.2 = 0).symm⟩
      exact ⟨_, ((hA z (hKU hz)).toOpenPartialHomeomorph e).open_source.mem_nhds
        (hA z (hKU hz)).mem_toOpenPartialHomeomorph_source,
        fun a ha b hb h => ((hA z (hKU hz)).toOpenPartialHomeomorph e).injOn ha hb
          (by simpa using h)⟩
  have hG : IsOpen {p | p ∈ U ×ˢ (univ : Set ℝ) ∧ Injective (fderiv ℝ e p)} := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    filter_upwards [hU'.mem_nhds hp.1, ((he.continuousOn_fderiv_of_isOpen hU'
      (by simp)).continuousAt (hU'.mem_nhds hp.1)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds hp.2)] with q h1 h2 using ⟨h1, h2⟩
  obtain ⟨T', hT'o, hKT', hT'⟩ := mem_nhdsSet_iff_exists.1 (inter_mem hT
    (hG.mem_nhdsSet.2 fun p hp => ⟨⟨hKU hp.1, trivial⟩, by
      obtain ⟨z, hz, rfl⟩ : ∃ z ∈ K, (z, (0 : ℝ)) = p :=
        ⟨p.1, hp.1, Prod.ext rfl (hp.2 : p.2 = 0).symm⟩
      rw [(hA z (hKU hz)).hasFDerivAt.fderiv]
      exact (A z (hKU hz)).injective⟩))
  obtain ⟨W, V, hW, hV, hKW, hV0, hWV⟩ :=
    generalized_tube_lemma hKc isCompact_singleton hT'o hKT'
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV 0 (hV0 rfl)
  have hsub : W ×ˢ Ioo (-δ) δ ⊆ T' := fun p hp => hWV ⟨hp.1, hδV (by
    simpa [Real.dist_eq, abs_lt] using hp.2)⟩
  refine ⟨W ∩ U, δ, hW.inter hU, subset_inter hKW hKU, inter_subset_right, hδ, e,
    he.continuousOn.mono fun p hp => ⟨hp.1.2, trivial⟩,
    hTi.mono fun p hp => (hT' (hsub ⟨hp.1.1, hp.2⟩)).1, fun p hp => ?_, heq⟩
  obtain ⟨hpU, hinj⟩ := (hT' (hsub ⟨hp.1.1, hp.2⟩)).2
  exact ((he.contDiffAt (hU'.mem_nhds hpU)).hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ e p : ℂ × ℝ →ₗ[ℝ] E)) (by simp)).1 hinj))

open scoped Classical in
/-- A Jordan curve in an immersed plane region, given on the frontier of a convex body, with its
inside in the region, is the rim of a thick disc of the three-sphere in the surface. -/
theorem exists_thickDisc_of_immersion {U : Set ℂ} (hU : IsOpen U) {g : ℂ → E}
    (hg : ContDiffOn ℝ ∞ g U) (hgi : InjOn g U) (hd : ∀ z ∈ U, Injective (fderiv ℝ g z))
    {C : Set ℂ} (hC : Convex ℝ C) (hCc : IsCompact C) (hne : (interior C).Nonempty) {b : ℂ → ℂ}
    (hb : ContinuousOn b (frontier C)) (hbi : InjOn b (frontier C))
    (hin : ∀ z, Bornology.IsBounded (connectedComponentIn (b '' frontier C)ᶜ z) → z ∈ U) :
    ∃ Ψ : ℂ → ℂ, IsOpenEmbedding Ψ ∧ range Ψ ⊆ U ∧ EqOn Ψ b (frontier C) ∧
      Ψ '' interior C ⊆ (b '' frontier C)ᶜ ∧
      ∃ e : ℂ × ℝ → SphereThree, IsOpenEmbedding e ∧
        ∀ z, e (z, 0) = toSphereThree (g (Ψ z)) := by
  obtain ⟨G, hGc, hGi, hGb, hGo, -, hGbd, -, hGfr⟩ := exists_extension_of_frontier hC hCc hne hb hbi
  have hGint : G '' interior C ⊆ (b '' frontier C)ᶜ := fun x hx hxb => by
    have := (hGfr.symm ▸ hxb : x ∈ frontier (G '' interior C))
    rw [hGo.frontier_eq] at this
    exact this.2 hx
  have hGU : MapsTo G C U := by
    intro x hx
    refine hin _ ?_
    by_cases h : x ∈ frontier C
    · rw [connectedComponentIn_eq_empty (notMem_compl_iff.2
        (show G x ∈ b '' frontier C from ⟨x, h, (hGb h).symm⟩))]
      exact Bornology.isBounded_empty
    · have hxi : G x ∈ G '' interior C := mem_image_of_mem G (by
        by_contra hn
        exact h ⟨subset_closure hx, hn⟩)
      refine hGbd.subset (isPreconnected_connectedComponentIn.subset_left_of_subset_union hGo
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
        (fun y hy => ?_) ⟨G x, mem_connectedComponentIn (hGint hxi), hxi⟩)
      by_contra hn
      rw [mem_union, mem_compl_iff, not_or, not_not] at hn
      refine connectedComponentIn_subset _ _ hy (hGfr ▸ ?_)
      rw [hGo.frontier_eq]
      exact ⟨hn.2, hn.1⟩
  obtain ⟨Ψ₀, hΨ₀, hΨ₀G⟩ := exists_isOpenEmbedding_eqOn_convex hC hCc hne hGc hGi
  obtain ⟨W, δ, hW, hKW, hWU, hδ, e₀, he₀, he₀i, he₀n, he₀0⟩ := exists_thicken hU
    (hCc.image_of_continuousOn hGc) (image_subset_iff.2 hGU) hg
    (hgi.mono (image_subset_iff.2 hGU)) hd
  obtain ⟨σ, hσ, hσW, hσC⟩ := exists_squeeze_to_convex hC hCc hne (hW.preimage hΨ₀.continuous)
    fun x hx => show Ψ₀ x ∈ W from (hΨ₀G hx).symm ▸ hKW (mem_image_of_mem G hx)
  set Ψ := Ψ₀ ∘ σ
  have hΨW : ∀ z, Ψ z ∈ W := fun z => hσW (mem_range_self z)
  have heqC : ∀ x ∈ C, Ψ x = G x := fun x hx => by
    simp only [Ψ, comp_apply, hσC hx, id_eq, hΨ₀G hx]
  let τ : ℝ → ℝ := fun t => δ * (t / (1 + |t|))
  have hτ : IsOpenEmbedding τ := by
    have hc : Continuous τ :=
      continuous_const.mul (continuous_id.div (by fun_prop) fun t => by positivity)
    have hm : StrictMono τ := fun s t hst => by
      refine mul_lt_mul_of_pos_left ?_ hδ
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      rcases le_or_gt 0 s with hs | hs <;> rcases le_or_gt 0 t with ht | ht <;>
        simp only [abs_of_nonneg, abs_of_neg, *] <;> nlinarith
    exact ⟨hm.isEmbedding_of_ordConnected (isPreconnected_range hc).ordConnected,
      isOpen_iff_mem_nhds.2 (forall_mem_range.2 fun t =>
        mem_of_superset (Ioo_mem_nhds (hm (sub_one_lt t)) (hm (lt_add_one t))) fun y hy =>
          let ⟨x, _, hx⟩ := intermediate_value_Ioo (by linarith) hc.continuousOn hy
          ⟨x, hx⟩)⟩
  have hτI : ∀ t, τ t ∈ Ioo (-δ) δ := fun t => by
    have h1 : |t / (1 + |t|)| < 1 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 1 + |t| by positivity), div_lt_one (by positivity)]
      linarith
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    exact ⟨by nlinarith, by nlinarith⟩
  set Φ : ℂ × ℝ → ℂ × ℝ := Prod.map Ψ τ
  have hΦm : ∀ p, Φ p ∈ W ×ˢ Ioo (-δ) δ := fun p => ⟨hΨW p.1, hτI p.2⟩
  have hΦ : IsOpenEmbedding Φ := (hΨ₀.comp hσ).prodMap hτ
  refine ⟨Ψ, hΨ₀.comp hσ, range_subset_iff.2 fun z => hWU (hΨW z),
    fun x hx => (heqC x (hCc.isClosed.frontier_subset hx)).trans (hGb hx), ?_,
    toSphereThree ∘ e₀ ∘ Φ, isOpenEmbedding_toSphereThree.comp ?_, fun z => ?_⟩
  · rintro - ⟨x, hx, rfl⟩
    rw [heqC x (interior_subset hx)]
    exact hGint (mem_image_of_mem G hx)
  · refine .of_continuous_injective_isOpenMap (he₀.comp_continuous hΦ.continuous hΦm)
      (fun p q h => hΦ.injective (he₀i (hΦm p) (hΦm q) h)) (IsOpenMap.of_nhds_le fun p => ?_)
    exact le_of_eq (by rw [← Filter.map_map, hΦ.map_nhds_eq, he₀n _ (hΦm p)]; rfl)
  · simp [Φ, τ, he₀0]

namespace ThinPosition

/-- The half disc is a convex body with the half circle and the diameter as frontier. -/
theorem halfDisc_spec :
    Convex ℝ halfDisc ∧ IsCompact halfDisc ∧ (interior halfDisc).Nonempty ∧
      frontier halfDisc = halfCircle ∪ (fun x : ℝ => (x : ℂ)) '' Icc (-1) 1 := by
  have hclosed : IsClosed halfDisc :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)
  have hc : Convex ℝ halfDisc := by
    have : halfDisc = closedBall (0 : ℂ) 1 ∩ {z | 0 ≤ Complex.imLm z} := by ext z; simp [halfDisc]
    rw [this]
    exact (convex_closedBall _ _).inter (convex_halfSpace_ge Complex.imLm.isLinear 0)
  have hint : interior halfDisc = {z | ‖z‖ < 1 ∧ 0 < z.im} := by
    have : halfDisc = closedBall (0 : ℂ) 1 ∩ {z | 0 ≤ z.im} := by ext z; simp [halfDisc]
    rw [this, interior_inter, interior_closedBall _ one_ne_zero, Complex.interior_setOfPred_le_im]
    ext z
    simp
  refine ⟨hc, IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 1) hclosed
    fun z hz => mem_closedBall_zero_iff.2 hz.1, ⟨(1 / 2 : ℝ) • Complex.I, ?_⟩, ?_⟩
  · rw [hint]
    norm_num [norm_smul]
  · rw [hclosed.frontier_eq, hint]
    ext z
    simp only [halfDisc, halfCircle, Set.mem_sdiff, mem_ofPred_eq, mem_union, mem_image, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      rcases h2.eq_or_lt with h0 | h0
      · refine .inr ⟨z.re, abs_le.1 ((Complex.abs_re_le_norm z).trans h1), Complex.ext rfl ?_⟩
        simpa using h0
      · exact .inl ⟨h1.eq_or_lt.resolve_right fun hlt => h ⟨hlt, h0⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨⟨h1.le, h2⟩, fun h => h.1.ne h1⟩
      · exact ⟨⟨by simpa [abs_le] using hx, by simp⟩, fun h => by simp at h⟩

open scoped Classical in
/-- Two arcs of an immersed plane region with common ends and their inside in the region give a
thick half disc in the surface inside their curve, the upper arc over the half circle by its
abscissa, the other over the diameter. -/
theorem exists_thick_halfDisc {U : Set ℂ} (hU : IsOpen U) {g : ℂ → E} (hg : ContDiffOn ℝ ∞ g U)
    (hgi : InjOn g U) (hd : ∀ z ∈ U, Injective (fderiv ℝ g z)) {α β : ℝ → ℂ}
    (hα : ContinuousOn α (Icc (-1) 1)) (hαi : InjOn α (Icc (-1) 1))
    (hβ : ContinuousOn β (Icc (-1) 1)) (hβi : InjOn β (Icc (-1) 1)) (h₀ : α (-1) = β (-1))
    (h₁ : α 1 = β 1) (hαβ : ∀ x ∈ Ioo (-1 : ℝ) 1, α x ∉ β '' Icc (-1) 1)
    (hin : ∀ z, Bornology.IsBounded
      (connectedComponentIn (α '' Icc (-1) 1 ∪ β '' Icc (-1) 1)ᶜ z) → z ∈ U) :
    ∃ e : ℂ × ℝ → SphereThree, IsOpenEmbedding e ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, e ((x : ℂ), 0) = toSphereThree (g (α x))) ∧
      (∀ z ∈ halfCircle, e (z, 0) = toSphereThree (g (β z.re))) ∧
      ∀ z ∈ halfDisc, ∃ w, Bornology.IsBounded
          (connectedComponentIn (α '' Icc (-1) 1 ∪ β '' Icc (-1) 1)ᶜ w) ∧
        e (z, 0) = toSphereThree (g w) ∧ (z ∉ halfCircle → w ∉ β '' Icc (-1) 1) := by
  obtain ⟨hconv, hcpt, hne, hfr⟩ := halfDisc_spec
  set b : ℂ → ℂ := fun z => if z.im = 0 then α z.re else β z.re
  have hre : ∀ z ∈ halfCircle, z.re ∈ Icc (-1 : ℝ) 1 := fun z hz =>
    abs_le.1 ((Complex.abs_re_le_norm z).trans hz.1.le)
  have hbβ : ∀ z ∈ halfCircle, b z = β z.re := fun z hz => by
    by_cases h : z.im = 0
    · have : |z.re| = 1 := by
        have hn := hz.1
        rw [show z = (z.re : ℂ) from Complex.ext rfl (by simpa using h), Complex.norm_real] at hn
        exact hn
      rcases (abs_eq zero_le_one).1 this with h' | h' <;> simp [b, h, h', h₀, h₁]
    · simp [b, h]
  have hbα : ∀ x : ℝ, b x = α x := fun x => by simp [b]
  have himg : b '' frontier halfDisc = α '' Icc (-1) 1 ∪ β '' Icc (-1) 1 := by
    rw [hfr, image_union, union_comm, image_image]
    congr 1
    · exact image_congr fun x _ => hbα x
    · refine subset_antisymm (fun _ ⟨z, hz, he⟩ => he ▸ ⟨z.re, hre z hz, (hbβ z hz).symm⟩) ?_
      rintro - ⟨x, hx, rfl⟩
      have hz : (⟨x, √(1 - x ^ 2)⟩ : ℂ) ∈ halfCircle := by
        refine ⟨?_, Real.sqrt_nonneg _⟩
        rw [Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt (by nlinarith [hx.1, hx.2])]
        rw [show x * x + (1 - x ^ 2) = 1 by ring, Real.sqrt_one]
      exact ⟨_, hz, hbβ _ hz⟩
  have hb : ContinuousOn b (frontier halfDisc) := by
    rw [hfr]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im))
      (isCompact_Icc.image Complex.continuous_ofReal).isClosed
    · exact (hβ.comp Complex.continuous_re.continuousOn hre).congr hbβ
    · refine ((hα.comp Complex.continuous_re.continuousOn ?_)).congr ?_
      · rintro - ⟨x, hx, rfl⟩
        simpa using hx
      · rintro - ⟨x, -, rfl⟩
        simp [hbα]
  have hbi : InjOn b (frontier halfDisc) := by
    rw [hfr]
    have hcross : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ z ∈ halfCircle, α x = β z.re → (x : ℂ) = z := by
      intro x hx z hz he
      have hend : x = -1 ∨ x = 1 := by
        by_contra hn
        exact hαβ x ⟨hx.1.lt_of_ne fun h => hn (.inl h.symm), hx.2.lt_of_ne fun h => hn (.inr h)⟩
          ⟨z.re, hre z hz, he.symm⟩
      have hxz : z.re = x :=
        hβi (hre z hz) hx (by rcases hend with rfl | rfl <;> simp [← he, h₀, h₁])
      have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
        have := Complex.sq_norm z
        rw [hz.1, Complex.normSq_apply] at this
        linarith [this]
      refine Complex.ext (by simp [hxz]) ?_
      rcases hend with rfl | rfl <;> · rw [hxz] at hn; simp; nlinarith
    rintro z (hz | ⟨x, hx, rfl⟩) w (hw | ⟨y, hy, rfl⟩) he
    · rw [hbβ z hz, hbβ w hw] at he
      have h := hβi (hre z hz) (hre w hw) he
      refine Complex.ext h ((pow_left_inj₀ hz.2 hw.2 two_ne_zero).1 ?_)
      have h1 := Complex.sq_norm z
      have h2 := Complex.sq_norm w
      rw [hz.1, Complex.normSq_apply] at h1
      rw [hw.1, Complex.normSq_apply, ← h] at h2
      linarith
    · rw [hbβ z hz, hbα] at he
      exact (hcross y hy z hz he.symm).symm
    · rw [hbα, hbβ w hw] at he
      exact hcross x hx w hw he
    · rw [hbα, hbα] at he
      rw [hαi hx hy he]
  obtain ⟨Ψ, hΨ, -, hΨb, hΨint, e, he, he0⟩ :=
    exists_thickDisc_of_immersion hU hg hgi hd hconv hcpt hne hb hbi (by rwa [himg])
  -- the disc lies inside the curve
  have hbdd : ∀ z ∈ halfDisc,
      Bornology.IsBounded (connectedComponentIn (b '' frontier halfDisc)ᶜ (Ψ z)) := by
    intro z hz
    by_cases hzf : z ∈ frontier halfDisc
    · rw [connectedComponentIn_eq_empty (notMem_compl_iff.2
        (show Ψ z ∈ b '' frontier halfDisc from ⟨z, hzf, (hΨb hzf).symm⟩))]
      exact Bornology.isBounded_empty
    have hzi : Ψ z ∈ Ψ '' interior halfDisc :=
      mem_image_of_mem Ψ (by_contra fun hn => hzf ⟨subset_closure hz, hn⟩)
    have hcl : IsCompact (Ψ '' halfDisc) := hcpt.image hΨ.continuous
    refine hcl.isBounded.subset ((isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (hΨ.isOpenMap _ isOpen_interior) hcl.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono interior_subset)) (fun y hy => ?_)
      ⟨Ψ z, mem_connectedComponentIn (hΨint hzi), hzi⟩).trans (image_mono interior_subset))
    by_contra hn
    rw [mem_union, mem_compl_iff, not_or, not_not] at hn
    obtain ⟨x, hx, rfl⟩ := hn.2
    have hxf : x ∈ frontier halfDisc :=
      ⟨subset_closure hx, fun h => hn.1 (mem_image_of_mem Ψ h)⟩
    exact connectedComponentIn_subset _ _ hy ⟨x, hxf, (hΨb hxf).symm⟩
  refine ⟨e, he, fun x hx => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [he0, hΨb (hfr ▸ .inr ⟨x, hx, rfl⟩), hbα]
  · rw [he0, hΨb (hfr ▸ .inl hz), hbβ z hz]
  refine ⟨Ψ z, himg ▸ hbdd z hz, he0 z, fun hzc hzβ => ?_⟩
  by_cases hzf : z ∈ frontier halfDisc
  · obtain ⟨y, hy, hye⟩ := hzβ
    have hw : (⟨y, √(1 - y ^ 2)⟩ : ℂ) ∈ halfCircle := by
      refine ⟨?_, Real.sqrt_nonneg _⟩
      rw [Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt (by nlinarith [hy.1, hy.2])]
      rw [show y * y + (1 - y ^ 2) = 1 by ring, Real.sqrt_one]
    have hwf : (⟨y, √(1 - y ^ 2)⟩ : ℂ) ∈ frontier halfDisc := by
      rw [hfr]
      exact .inl hw
    refine hzc (hbi hzf hwf ?_ ▸ hw)
    rw [hbβ _ hw, ← hΨb hzf]
    exact hye.symm
  · have hzi : z ∈ interior halfDisc := by
      by_contra hn
      exact hzf ⟨subset_closure hz, hn⟩
    exact hΨint ⟨z, hzi, rfl⟩ (himg ▸ .inr hzβ)

end ThinPosition

end Canon

end
