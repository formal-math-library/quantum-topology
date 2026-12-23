import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Feet

/-!
# Parts made by one source and saddles of index one

In every dimension at least three, two flows with a linear source and equally many saddles of
index one fed by it have the same low part: the points coming from the source or from a saddle are
identified by an orientation-preserving diffeomorphism, which may be taken to commute with the
flows outside a prescribed neighbourhood of the source.

## Main results

* `Canon.IsLowSystem.exists_diffeo`
-/

noncomputable section

open Set Function Filter Metric Module Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
  [IsManifold (𝓡 (m + 1)) ∞ M] [T2Space M]

namespace IsLowSystem

variable {o : ManifoldOrientation (𝓡 (m + 1)) M} {X : M → EuclideanSpace ℝ (Fin (m + 1))}
  {φ : ℝ → M → M} {p : M} {κ : Type*} {v : κ → M}
  {E : EuclideanSpace ℝ (Fin (m + 1)) → M}

/-- The punctured basin of the source and the orbits of small boxes about the saddles make up the
punctured low part, an open set in which the punctured basin is dense. -/
theorem extensionDomain_eq (h : IsLowSystem X φ p v) (hE : IsPositiveBasinMap o φ p E)
    {c : κ → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1)))}
    (hc : ∀ u, IsLinearChart X (v u) 1 (c u))
    {U : κ → Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : ∀ u, IsOpen (U u)) (hU0 : ∀ u, 0 ∈ U u)
    (hUc : ∀ u, U u ⊆ (c u).target)
    (hon : ∀ u, ∀ y ∈ U u, y 0 = 0 → Tendsto (fun t => φ t ((c u).symm y)) atBot (𝓝 (v u)))
    (hoff : ∀ u, ∀ y ∈ U u, y 0 ≠ 0 → (c u).symm y ∈ range E \ {p}) :
    extensionDomain φ (range E \ {p}) c U = lowBasin φ p v \ {p} ∧
      IsOpen (lowBasin φ p v \ {p}) ∧
      lowBasin φ p v \ {p} ⊆ closure (range E \ {p}) := by
  set W := range E \ {p}
  have hflowp : ∀ x t, φ t x = p → x = p := fun x t e => by
    rw [← h.isFlow.neg_apply t x, e, h.flow_source]
  have hinv : ∀ x t, x ∈ W → φ t x ∈ W := fun x t hx =>
    ⟨hE.flow_mem_range hx.1 t, fun e => hx.2 (hflowp x t e)⟩
  have hL : ∀ x t, φ t x ∈ lowBasin φ p v \ {p} → x ∈ lowBasin φ p v \ {p} := fun x t hx => by
    have hlim : ∀ z, Tendsto (fun s => φ s (φ t x)) atBot (𝓝 z) →
        Tendsto (fun s => φ s x) atBot (𝓝 z) := fun z H => by
      refine (H.comp (tendsto_atBot_add_const_right atBot (-t) tendsto_id)).congr fun s => ?_
      change φ (s + -t) (φ t x) = φ s x
      rw [← h.isFlow.map_add, add_assoc, neg_add_cancel, add_zero]
    exact ⟨hx.1.imp (hlim p) (Exists.imp fun u => hlim (v u)), fun e => hx.2 (by
      rw [mem_singleton_iff] at e ⊢; rw [e, h.flow_source])⟩
  have hWsub : W ⊆ lowBasin φ p v \ {p} := fun z hz =>
    ⟨.inl (hE.mem_range_iff.1 hz.1), hz.2⟩
  have hne : ∀ u x, Tendsto (fun t => φ t x) atBot (𝓝 (v u)) → x ≠ p := fun u x hx e =>
    h.saddle_ne_source u (tendsto_nhds_unique hx (e ▸ h.tendsto_source))
  have heq : extensionDomain φ W c U = lowBasin φ p v \ {p} := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hWsub hx
      obtain ⟨u, t, ht, hty⟩ := mem_iUnion.1 hx
      refine hL x t ?_
      rw [← (c u).left_inv ht]
      by_cases h0 : c u (φ t x) 0 = 0
      · exact ⟨.inr ⟨u, hon u _ hty h0⟩, hne u _ (hon u _ hty h0)⟩
      · exact hWsub (hoff u _ hty h0)
    · rintro ⟨hx | ⟨u, hlim⟩, hxs⟩
      · exact .inl ⟨hE.mem_range_iff.2 hx, hxs⟩
      · exact .inr (mem_iUnion.2 ⟨u, ((hlim.eventually
          ((c u).open_source.eventually_mem (hc u).mem_source)).and (hlim.eventually
            (((c u).continuousAt (hc u).mem_source).preimage_mem_nhds (by
              rw [(hc u).map_center]; exact (hU u).mem_nhds (hU0 u))))).exists⟩)
  refine ⟨heq, ?_, fun x hx => ?_⟩
  · rw [← heq]
    refine (hE.isLocalDiffeomorph.isOpen_range.sdiff isClosed_singleton).union
      (isOpen_iUnion fun u => ?_)
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun t => ((c u).isOpen_inter_preimage (hU u)).preimage
      (h.isFlow.contMDiff_time t).continuous
  rcases heq.symm ▸ hx with hx | hx
  · exact subset_closure hx
  obtain ⟨u, t, ht, hty⟩ := mem_iUnion.1 hx
  have hdense : c u (φ t x) ∈ closure (U u ∩ {y | y 0 ≠ 0}) := by
    set y := c u (φ t x)
    have hlim : Tendsto (fun s : ℝ => y + s • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))
        (𝓝[≠] 0) (𝓝 y) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have hf : Continuous fun s : ℝ =>
          y + s • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using hf.tendsto 0
    by_cases h0 : y 0 = 0
    · refine mem_closure_of_tendsto hlim ?_
      filter_upwards [hlim.eventually ((hU u).mem_nhds hty), self_mem_nhdsWithin] with s hs hs0
      exact ⟨hs, by simpa [h0] using hs0⟩
    · exact subset_closure ⟨hty, h0⟩
  have hcc : (c u).symm (c u (φ t x)) ∈ closure W := by
    refine closure_mono ?_ (((c u).continuousAt_symm
      (hUc u hty)).continuousWithinAt.mem_closure_image hdense)
    rintro _ ⟨y, ⟨hy, hy0⟩, rfl⟩
    exact hoff u y hy hy0
  rw [(c u).left_inv ht] at hcc
  have := (h.isFlow.contMDiff_time (-t)).continuous.continuousWithinAt.mem_closure_image hcc
  rw [h.isFlow.neg_apply] at this
  exact closure_mono (image_subset_iff.2 fun z hz => hinv z (-t) hz) this

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M']
  [IsManifold (𝓡 (m + 1)) ∞ M'] [T2Space M'] {o' : ManifoldOrientation (𝓡 (m + 1)) M'}
  {X' : M' → EuclideanSpace ℝ (Fin (m + 1))} {φ' : ℝ → M' → M'} {p' : M'} {v' : κ → M'}

/-- Two low systems with the same saddles have diffeomorphic low parts, by a map that preserves
orientations, takes source to source and saddles to saddles, and commutes with the flows in
positive time outside a small backward-invariant compact neighbourhood of the source. -/
theorem exists_diffeo [Finite κ] (hm : 2 ≤ m) (h : IsLowSystem X φ p v)
    (h' : IsLowSystem X' φ' p' v') (o : ManifoldOrientation (𝓡 (m + 1)) M)
    (o' : ManifoldOrientation (𝓡 (m + 1)) M') {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ (e : M → M') (e' : M' → M) (K : Set M),
      (MapsTo e (lowBasin φ p v) (lowBasin φ' p' v') ∧
        MapsTo e' (lowBasin φ' p' v') (lowBasin φ p v) ∧
        LeftInvOn e' e (lowBasin φ p v) ∧ LeftInvOn e e' (lowBasin φ' p' v')) ∧
      IsOpen (lowBasin φ p v) ∧
      (∀ x ∈ lowBasin φ p v, IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e x ∧
        PreservesOrientationAt o o' e x) ∧
      (∀ x ∈ lowBasin φ' p' v', IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e' x) ∧
      e p = p' ∧ (∀ u, e (v u) = v' u) ∧
      (IsCompact K ∧ K ∈ 𝓝 p ∧ K ⊆ N ∧ ∀ x ∈ K, ∀ t ≤ 0, φ t x ∈ K) ∧
      (∀ x ∈ lowBasin φ p v, x ∉ K → ∀ t, 0 ≤ t → e (φ t x) = φ' t (e x)) ∧
      ∀ y ∈ e '' K, y ≠ p' → ∃ t, 0 ≤ t ∧ φ' t y ∉ e '' K := by
  classical
  have hm1 : 1 ≤ m := le_of_lt hm
  choose c hc hcpos r hr hsub using fun u =>
    exists_positive_linearChart o (h.saddle u) m.succ_pos
  choose c' hc' hcpos' r' hr' hsub' using fun u =>
    exists_positive_linearChart o' (h'.saddle u) m.succ_pos
  set η : κ → ℝ := fun u => min (r u) (r' u) / 2
  have hη : ∀ u, 0 < η u ∧ η u < r u ∧ η u < r' u := fun u => by
    have h1 : 0 < min (r u) (r' u) := lt_min (hr u) (hr' u)
    exact ⟨by simp only [η]; linarith, by simp only [η]; linarith [min_le_left (r u) (r' u)],
      by simp only [η]; linarith [min_le_right (r u) (r' u)]⟩
  set σ : κ × Bool → ℝ := fun i => cond i.2 (η i.1) (-η i.1)
  have hσ : ∀ i, |σ i| = η i.1 := fun i => by
    rcases i with ⟨u, _ | _⟩ <;> simp [σ, abs_of_pos (hη u).1]
  have hσ0 : ∀ i, σ i ≠ 0 := fun i => by rw [← abs_pos, hσ]; exact (hη i.1).1
  have hσr : ∀ i, |σ i| < r i.1 ∧ |σ i| < r' i.1 := fun i => by rw [hσ]; exact (hη i.1).2
  obtain ⟨E, hE⟩ := h.exists_isPositiveBasinMap o m.succ_pos
  obtain ⟨E', hE'⟩ := h'.exists_isPositiveBasinMap o' m.succ_pos
  -- the map of punctured space
  set P := fun i => footGerm E (c i.1) (σ i)
  set Q := fun i => footGerm E' (c' i.1) (σ i)
  have hP : ∀ i, IsRadialGerm (P i) := fun i =>
    h.isRadialGerm_footGerm (hc _) (hr _) (hsub _) hm1 hE (hcpos _) (hσr i).1 (hσ0 i)
  have hQ : ∀ i, IsRadialGerm (Q i) := fun i =>
    h'.isRadialGerm_footGerm (hc' _) (hr' _) (hsub' _) hm1 hE' (hcpos' _) (hσr i).2 (hσ0 i)
  obtain ⟨g, f, hg, hf, hgerm⟩ := exists_dilationExtend_germs hm hP hQ
    (h.injective_footDir hE hc hsub (fun u => (hη u).1) fun u => (hη u).2.1.le)
    (h'.injective_footDir hE' hc' hsub' (fun u => (hη u).1) fun u => (hη u).2.2.le)
  obtain ⟨δ, hδ, hδN⟩ : ∃ δ, 0 < δ ∧ E '' closedBall 0 δ ⊆ N := by
    obtain ⟨δ, hδ, hsubN⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((hE.isLocalDiffeomorph 0).contMDiffAt.continuousAt.preimage_mem_nhds
        (by rw [hE.map_zero]; exact hN))
    exact ⟨δ, hδ, image_subset_iff.2 hsubN⟩
  obtain ⟨G, hG0, hG⟩ := exists_diffeomorph_taper hg hf hδ
  obtain ⟨Φ, hΦ, hΦ', -, rfl, -⟩ := hg
  set D := dilationExtend (fun u => Φ 1 u) f
  set D' := dilationExtend (fun u => (Φ 1).symm u) fun u => -f ((Φ 1).symm u)
  have hDD' : ∀ y, D' (D y) = y := fun y => dilationExtend_dilationExtend
    (fun u => (Φ 1).symm_apply_apply u) (fun u => by simp) y
  have hD'D : ∀ y, D (D' y) = y := fun y => dilationExtend_dilationExtend
    (fun u => (Φ 1).apply_symm_apply u) (fun u => by simp) y
  have hDne : ∀ {y}, y ≠ 0 → D y ≠ 0 := fun hy => dilationExtend_ne_zero _ _ hy
  have hD'ne : ∀ {y}, y ≠ 0 → D' y ≠ 0 := fun hy => dilationExtend_ne_zero _ _ hy
  let Ψ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) (EuclideanSpace ℝ (Fin (m + 1)))
      (EuclideanSpace ℝ (Fin (m + 1))) ∞ :=
    { toFun := D
      invFun := D'
      source := {0}ᶜ
      target := {0}ᶜ
      map_source' := fun y hy => hDne hy
      map_target' := fun y hy => hD'ne hy
      left_inv' := fun y _ => hDD' y
      right_inv' := fun y _ => hD'D y
      open_source := isOpen_compl_singleton
      open_target := isOpen_compl_singleton
      contMDiffOn_toFun := fun y hy => (contDiffAt_dilationExtend (Φ 1).contMDiff hf
        hy).contMDiffAt.contMDiffWithinAt
      contMDiffOn_invFun := fun y hy => (contDiffAt_dilationExtend (Φ 1).symm.contMDiff
        (hf.comp (Φ 1).symm.contMDiff).neg hy).contMDiffAt.contMDiffWithinAt }
  have hDd : ∀ y, y ≠ 0 → IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ D y :=
    fun y hy => ⟨Ψ, hy, fun _ _ => rfl⟩
  have hDd' : ∀ y, y ≠ 0 → IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ D' y :=
    fun y hy => ⟨Ψ.symm, hy, fun _ _ => rfl⟩
  have hGpos : ∀ y, PreservesOrientationAt (standardOrientation (m + 1))
      (standardOrientation (m + 1)) G y := fun y =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun z _ => (G.isLocalDiffeomorph z).contMDiffAt.of_le (by simp))
      (fun z _ => bijective_differential (G.isLocalDiffeomorph z) (by simp)) (mem_univ 0)
      ((preservesOrientationAt_id 0).congr hG0) (mem_univ y)
  have hDpos : ∀ y, y ≠ 0 → PreservesOrientationAt (standardOrientation (m + 1))
      (standardOrientation (m + 1)) D y := fun y hy => by
    have hcon : IsPreconnected ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
      refine (isConnected_compl_singleton_of_one_lt_rank ?_ 0).isPreconnected
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < m + 1)
    set z : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (2 * δ)
    have hz : δ < ‖z‖ := by simp [z, abs_of_pos hδ]; linarith
    refine PreservesOrientationAt.of_isPreconnected hcon
      (fun w hw => (hDd w hw).contMDiffAt.of_le (by simp))
      (fun w hw => bijective_differential (hDd w hw) (by simp))
      (show z ∈ ({0}ᶜ : Set _) from fun e => by simp [mem_singleton_iff.1 e] at hz; linarith)
      ((hGpos z).congr ?_) (show y ∈ ({0}ᶜ : Set _) from hy)
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact (hG w hw.le).symm
  -- the map on the punctured basins
  set W : Set M := range E \ {p}
  set W' : Set M' := range E' \ {p'}
  set g₀ : M → M' := fun x => E' (D (invFun E x))
  set g₀' : M' → M := fun x => E (D' (invFun E' x))
  have hne : ∀ {x}, x ∈ W → invFun E x ≠ 0 := fun {x} hx e => hx.2 (by
    rw [mem_singleton_iff, ← invFun_eq hx.1, e, hE.map_zero])
  have hne' : ∀ {x}, x ∈ W' → invFun E' x ≠ 0 := fun {x} hx e => hx.2 (by
    rw [mem_singleton_iff, ← invFun_eq hx.1, e, hE'.map_zero])
  have hW : IsOpen W := hE.isLocalDiffeomorph.isOpen_range.sdiff isClosed_singleton
  have hW' : IsOpen W' := hE'.isLocalDiffeomorph.isOpen_range.sdiff isClosed_singleton
  have hinv : ∀ x t, x ∈ W → φ t x ∈ W := fun x t hx => ⟨hE.flow_mem_range hx.1 t, fun e =>
    hx.2 (by rw [mem_singleton_iff] at e ⊢; rw [← h.isFlow.neg_apply t x, e, h.flow_source])⟩
  have hinv' : ∀ x t, x ∈ W' → φ' t x ∈ W' := fun x t hx => ⟨hE'.flow_mem_range hx.1 t, fun e =>
    hx.2 (by rw [mem_singleton_iff] at e ⊢; rw [← h'.isFlow.neg_apply t x, e, h'.flow_source])⟩
  have hgW : MapsTo g₀ W W' := fun x hx => ⟨mem_range_self _, fun e => hDne (hne hx)
    (hE'.injective (e.trans hE'.map_zero.symm))⟩
  have hgW' : MapsTo g₀' W' W := fun x hx => ⟨mem_range_self _, fun e => hD'ne (hne' hx)
    (hE.injective (e.trans hE.map_zero.symm))⟩
  have hleft : LeftInvOn g₀' g₀ W := fun x hx => by
    simp only [g₀, g₀', leftInverse_invFun hE'.injective _, hDD', invFun_eq hx.1]
  have hright : LeftInvOn g₀ g₀' W' := fun x hx => by
    simp only [g₀, g₀', leftInverse_invFun hE.injective _, hD'D, invFun_eq hx.1]
  have hgflow : ∀ x t, x ∈ W → g₀ (φ t x) = φ' t (g₀ x) := fun x t hx => by
    simp only [g₀, hE.invFun_flow hx.1, D, dilationExtend_smul _ _ (exp_pos t), hE'.map_exp_smul]
  have hgd : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ g₀ x := fun x hx =>
    ((hE.isLocalDiffeomorphAt_invFun hx.1).comp (K := 𝓡 (m + 1))
      (P := EuclideanSpace ℝ (Fin (m + 1))) (g := D) (hg := hDd _ (hne hx))).comp
      (K := 𝓡 (m + 1)) (P := M') (g := E') (hg := hE'.isLocalDiffeomorph _)
  have hgd' : ∀ x ∈ W', IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ g₀' x := fun x hx =>
    ((hE'.isLocalDiffeomorphAt_invFun hx.1).comp (K := 𝓡 (m + 1))
      (P := EuclideanSpace ℝ (Fin (m + 1))) (g := D') (hg := hDd' _ (hne' hx))).comp
      (K := 𝓡 (m + 1)) (P := M) (g := E) (hg := hE.isLocalDiffeomorph _)
  have hgo : ∀ x ∈ W, PreservesOrientationAt o o' g₀ x := fun x hx => by
    have hl := hE.isLocalDiffeomorphAt_invFun hx.1
    have hDl := hDd _ (hne hx)
    exact (hE'.positive _).comp (f := D ∘ invFun E)
      ((hDpos _ (hne hx)).comp (hE.preservesOrientationAt_invFun hx.1)
        (hDl.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp)))
      ((hE'.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((hl.comp (K := 𝓡 (m + 1)) (P := EuclideanSpace ℝ (Fin (m + 1))) (g := D)
        (hg := hDl)).mdifferentiableAt (by simp))
  -- near each foot the map is the identity of the charts
  have hev : ∀ i, ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin (m + 1))),
      (c i.1).symm (footSlab (σ i) z) ∈ W ∧ (c' i.1).symm (footSlab (σ i) z) ∈ W' ∧
        g₀ ((c i.1).symm (footSlab (σ i) z)) = (c' i.1).symm (footSlab (σ i) z) := fun i => by
    have hb := single_mem_coordBox (m := m) (hr i.1) (hσr i).1.le
    have hb' := single_mem_coordBox (m := m) (hr' i.1) (hσr i).2.le
    have hf1 := h.tendsto_atBot_single (hc i.1) (hr i.1) (hsub i.1) (hσr i).1.le (hσ0 i)
    have hf2 := h'.tendsto_atBot_single (hc' i.1) (hr' i.1) (hsub' i.1) (hσr i).2.le (hσ0 i)
    have h1 : (c i.1).symm (footSlab (σ i) 0) ∈ W := by
      rw [footSlab_zero]; exact ⟨by rw [hE.range_eq]; exact hf1.1, hf1.2⟩
    have h2 : (c' i.1).symm (footSlab (σ i) 0) ∈ W' := by
      rw [footSlab_zero]; exact ⟨by rw [hE'.range_eq]; exact hf2.1, hf2.2⟩
    have hfc := (footSlab_positive (m := m) hm1 (hσ0 i)).1.contMDiffAt.continuousAt
    have hc1 : ContinuousAt (fun z => (c i.1).symm (footSlab (σ i) z)) 0 :=
      ((c i.1).continuousAt_symm (hsub i.1 (by rw [footSlab_zero]; exact hb))).comp hfc
    have hc2 : ContinuousAt (fun z => (c' i.1).symm (footSlab (σ i) z)) 0 :=
      ((c' i.1).continuousAt_symm (hsub' i.1 (by rw [footSlab_zero]; exact hb'))).comp hfc
    filter_upwards [hc1.preimage_mem_nhds (hW.mem_nhds h1),
      hc2.preimage_mem_nhds (hW'.mem_nhds h2), hgerm i] with z hz1 hz2 hz
    refine ⟨hz1, hz2, ?_⟩
    change E' (D (footGerm E (c i.1) (σ i) z)) = _
    change D (footGerm E (c i.1) (σ i) z) = footGerm E' (c' i.1) (σ i) z at hz
    rw [hz]
    exact invFun_eq hz2.1
  choose δ₀ hδ₀ hδ₀s using fun u => exists_coordBox_subset
    (inter_mem (hev (u, true)) (hev (u, false)))
  set ε := fun u => min (δ₀ u) (η u)
  have hε : ∀ u, 0 < ε u := fun u => lt_min (hδ₀ u) (hη u).1
  set U : κ → Set (EuclideanSpace ℝ (Fin (m + 1))) := fun u => {y | ∀ l, |y l| < ε u}
  have hU : ∀ u, IsOpen (U u) := fun u => by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun l =>
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.abs continuous_const
  have hU0 : ∀ u, (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ U u := fun u l => by simpa using hε u
  have hUη : ∀ u, U u ⊆ coordBox (η u) := fun u y hy l => (hy l).le.trans (min_le_right _ _)
  have hU₁ : ∀ u, U u ⊆ coordBox (r u) := fun u y hy l => (hUη u hy l).trans (hη u).2.1.le
  have hU₂ : ∀ u, U u ⊆ coordBox (r' u) := fun u y hy l => (hUη u hy l).trans (hη u).2.2.le
  have hoff : ∀ u, ∀ y ∈ U u, y 0 ≠ 0 → (c u).symm y ∈ W ∧ (c' u).symm y ∈ W' ∧
      g₀ ((c u).symm y) = (c' u).symm y := fun u y hy h0 => by
    obtain ⟨b, s, z, hzl, hz0, -, hzy⟩ :=
      exists_slice h0 ((hy 0).le.trans (min_le_right (δ₀ u) (η u)))
    have hzδ : z ∈ coordBox (δ₀ u) := fun l =>
      (hzl l).trans ((hy l).le.trans (min_le_left _ _))
    have hze : (c u).symm (footSlab (σ (u, b)) z) ∈ W ∧
        (c' u).symm (footSlab (σ (u, b)) z) ∈ W' ∧
          g₀ ((c u).symm (footSlab (σ (u, b)) z)) = (c' u).symm (footSlab (σ (u, b)) z) := by
      cases b
      exacts [(hδ₀s u hzδ).2, (hδ₀s u hzδ).1]
    have hbox : footSlab (σ (u, b)) z ∈ coordBox (η u) := fun l => by
      refine Fin.cases ?_ (fun j => ?_) l
      · simp [hz0, hσ]
      · simpa [hz0, abs_mul, abs_footSign] using (hzl j.succ).trans (hUη u hy j.succ)
    have hzy' : linFlow 1 s (footSlab (σ (u, b)) z) = y := hzy
    have e1 := (hc u).flow_symm h.isFlow h.contMDiff_field (hsub u)
      (fun l => (hbox l).trans (hη u).2.1.le) (hzy'.symm ▸ hU₁ u hy)
    have e2 := (hc' u).flow_symm h'.isFlow h'.contMDiff_field (hsub' u)
      (fun l => (hbox l).trans (hη u).2.2.le) (hzy'.symm ▸ hU₂ u hy)
    rw [hzy'] at e1 e2
    refine ⟨e1 ▸ hinv _ s hze.1, e2 ▸ hinv' _ s hze.2.1, ?_⟩
    rw [← e1, hgflow _ s hze.1, hze.2.2, e2]
  have hon : ∀ u, ∀ y ∈ U u, y 0 = 0 →
      Tendsto (fun t => φ t ((c u).symm y)) atBot (𝓝 (v u)) ∧
        Tendsto (fun t => φ' t ((c' u).symm y)) atBot (𝓝 (v' u)) := fun u y hy h0 =>
    ⟨h.tendsto_atBot_slice (hc u) (hr u) (hsub u) (hU₁ u hy) h0,
      h'.tendsto_atBot_slice (hc' u) (hr' u) (hsub' u) (hU₂ u hy) h0⟩
  have hsign : ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
      (∀ l, morseSign 1 l = -1 → y l = 0) ↔ y 0 = 0 := fun y =>
    ⟨fun H => H 0 (morseSign_eq_neg_one_iff.2 (by simp)), fun H l hl => by
      rw [show l = 0 from Fin.ext (by simpa using morseSign_eq_neg_one_iff.1 hl)]; exact H⟩
  have hout : ∀ u, ∀ y ∈ U u, (c u).symm y ∉ W ↔ y 0 = 0 := fun u y hy =>
    ⟨fun H => by_contra fun h0 => H (hoff u y hy h0).1, fun h0 H =>
      h.saddle_ne_source u (tendsto_nhds_unique (hon u y hy h0).1
        (hE.mem_range_iff.1 H.1))⟩
  have hout' : ∀ u, ∀ y ∈ U u, (c' u).symm y ∉ W' ↔ y 0 = 0 := fun u y hy =>
    ⟨fun H => by_contra fun h0 => H (hoff u y hy h0).2.1, fun h0 H =>
      h'.saddle_ne_source u (tendsto_nhds_unique (hon u y hy h0).2
        (hE'.mem_range_iff.1 H.1))⟩
  obtain ⟨k, k', hk, hk', hkU, hto, hto', hli, hri, hkd, hkd'⟩ := exists_linear_extension_inverse
    (L := fun _ => ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (m + 1)))) (U := U)
    (g := g₀) (g' := g₀') h.isFlow h'.isFlow h.contMDiff_field h'.contMDiff_field hc hc' hr hr'
    hsub hsub' h.injective h'.injective (fun _ _ => rfl) hU hU₁ (fun u y hy => hU₂ u hy) hW hW'
    hinv hinv' hgW hgW' hleft hright hgflow hgd hgd' (d := -1) (.inr rfl)
    (fun u y hy => (hout u y hy).trans (hsign y).symm)
    (fun u y hy => (hout' u y hy).trans (hsign y).symm)
    (fun u y hy hw => (hoff u y hy fun h0 => (hout u y hy).2 h0 hw).2.2)
  obtain ⟨hdom, hop, hclos⟩ := h.extensionDomain_eq hE hc hU hU0
    (fun u y hy => hsub u (hU₁ u hy)) (fun u y hy h0 => (hon u y hy h0).1)
    (fun u y hy h0 => (hoff u y hy h0).1)
  obtain ⟨hdom', hop', -⟩ := h'.extensionDomain_eq hE' hc' hU hU0
    (fun u y hy => hsub' u (hU₂ u hy)) (fun u y hy h0 => (hon u y hy h0).2)
    (fun u y hy h0 => (hoff u y hy h0).2.1)
  rw [hdom] at hto hto' hli hkd
  simp only [ContinuousLinearEquiv.coe_refl', image_id] at hto hto' hri hkd' hkU
  rw [hdom'] at hto hto' hri hkd'
  -- tapering near the source
  set K : Set M := E '' closedBall 0 δ
  set K' : Set M' := E' '' (G '' closedBall 0 δ)
  have hEc : Continuous E := hE.isLocalDiffeomorph.contMDiff.continuous
  have hK : IsCompact K := (isCompact_closedBall _ _).image hEc
  have hK' : IsCompact K' := ((isCompact_closedBall _ _).image G.continuous).image
    hE'.isLocalDiffeomorph.contMDiff.continuous
  have hKr : K ⊆ range E := image_subset_range _ _
  have hK'r : K' ⊆ range E' := image_subset_range _ _
  have hG00 : G 0 = 0 := hG0.self_of_nhds
  set e : M → M' := fun x => if x ∈ K then E' (G (invFun E x)) else k x
  set e' : M' → M := fun x => if x ∈ K' then E (G.symm (invFun E' x)) else k' x
  have hpE : p ∈ range E := ⟨0, hE.map_zero⟩
  have hp'E : p' ∈ range E' := ⟨0, hE'.map_zero⟩
  have heE : ∀ x ∈ range E, e x = E' (G (invFun E x)) := fun x hx => by
    by_cases hxK : x ∈ K
    · simp only [e, if_pos hxK]
    have hd : δ < ‖invFun E x‖ := not_le.1 fun H =>
      hxK ⟨_, mem_closedBall_zero_iff.2 H, invFun_eq hx⟩
    have hxp : x ≠ p := fun H => hxK ⟨0, mem_closedBall_self hδ.le, H ▸ hE.map_zero⟩
    simp only [e, if_neg hxK]
    rw [hk ⟨hx, hxp⟩, hG _ hd.le]
  have heE' : ∀ x ∈ range E', e' x = E (G.symm (invFun E' x)) := fun x hx => by
    by_cases hxK : x ∈ K'
    · simp only [e', if_pos hxK]
    set y := G.symm (invFun E' x)
    have hy : G y = invFun E' x := G.apply_symm_apply _
    have hd : δ < ‖y‖ := not_le.1 fun H =>
      hxK ⟨_, ⟨y, mem_closedBall_zero_iff.2 H, hy⟩, invFun_eq hx⟩
    have hy0 : y ≠ 0 := fun H => by rw [H, norm_zero] at hd; linarith
    have hxp : x ≠ p' := fun H => hy0 (by
      simp only [y, H, ← hE'.map_zero, leftInverse_invFun hE'.injective 0]
      conv_lhs => rw [← hG00]
      exact G.symm_apply_apply 0)
    simp only [e', if_neg hxK]
    rw [hk' ⟨hx, hxp⟩]
    simp only [g₀', ← hy, hG _ hd.le]
    exact congrArg E (hDD' y)
  have heK : ∀ x ∉ K, e x = k x := fun x hx => if_neg hx
  have heK' : ∀ x ∉ K', e' x = k' x := fun x hx => if_neg hx
  have hout₁ : ∀ x ∈ lowBasin φ p v, x ∉ range E → x ∈ lowBasin φ p v \ {p} ∧ x ∉ K :=
    fun x hx hr => ⟨⟨hx, fun H => hr (H ▸ hpE)⟩, fun H => hr (hKr H)⟩
  have hout₂ : ∀ x ∈ lowBasin φ' p' v', x ∉ range E' →
      x ∈ lowBasin φ' p' v' \ {p'} ∧ x ∉ K' :=
    fun x hx hr => ⟨⟨hx, fun H => hr (H ▸ hp'E)⟩, fun H => hr (hK'r H)⟩
  have hrL : range E ⊆ lowBasin φ p v := fun x hx =>
    .inl (hE.mem_range_iff.1 hx)
  have hrL' : range E' ⊆ lowBasin φ' p' v' := fun x hx =>
    .inl (hE'.mem_range_iff.1 hx)
  have hkr : ∀ x ∈ lowBasin φ p v, x ∉ range E → k x ∉ range E' := fun x hx hr H => by
    have hxd := (hout₁ x hx hr).1
    have hkx : k x ∈ W' := ⟨H, (hto hxd).2⟩
    have := hgW' hkx
    rw [← hk' hkx, hli hxd] at this
    exact hr this.1
  have hkr' : ∀ x ∈ lowBasin φ' p' v', x ∉ range E' → k' x ∉ range E := fun x hx hr H => by
    have hxd := (hout₂ x hx hr).1
    have hkx : k' x ∈ W := ⟨H, (hto' hxd).2⟩
    have := hgW hkx
    rw [← hk hkx, hri hxd] at this
    exact hr this.1
  have hloc : ∀ x ∈ lowBasin φ p v, IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e x ∧
      PreservesOrientationAt o o' e x := fun x hx => by
    by_cases hr : x ∈ range E
    · have he : e =ᶠ[𝓝 x] E' ∘ G ∘ invFun E :=
        eventually_of_mem (hE.isLocalDiffeomorph.isOpen_range.mem_nhds hr) heE
      have hl := hE.isLocalDiffeomorphAt_invFun hr
      have hlG := hl.comp (K := 𝓡 (m + 1)) (P := EuclideanSpace ℝ (Fin (m + 1))) (g := G)
        (hg := G.isLocalDiffeomorph _)
      refine ⟨(hlG.comp (K := 𝓡 (m + 1)) (P := M') (g := E')
        (hg := hE'.isLocalDiffeomorph _)).congr_of_eventuallyEq he,
        PreservesOrientationAt.congr ?_ he⟩
      exact (hE'.positive _).comp (f := G ∘ invFun E)
        ((hGpos _).comp (hE.preservesOrientationAt_invFun hr)
          ((G.isLocalDiffeomorph _).mdifferentiableAt (by simp))
          (hl.mdifferentiableAt (by simp)))
        ((hE'.isLocalDiffeomorph _).mdifferentiableAt (by simp))
        (hlG.mdifferentiableAt (by simp))
    · obtain ⟨hxd, hxK⟩ := hout₁ x hx hr
      have he : e =ᶠ[𝓝 x] k := eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hxK) heK
      refine ⟨(hkd x hxd).1.congr_of_eventuallyEq he, PreservesOrientationAt.congr ?_ he⟩
      refine PreservesOrientationAt.of_frequently ((hkd x hxd).1.contMDiffAt.of_le (by simp))
        (bijective_differential (hkd x hxd).1 (by simp)) ?_
      exact (mem_closure_iff_frequently.1 (hclos hxd)).mono fun y hy =>
        (hgo y hy).congr (eventually_of_mem (hW.mem_nhds hy) hk)
  have hloc' : ∀ x ∈ lowBasin φ' p' v', IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e' x :=
    fun x hx => by
    by_cases hr : x ∈ range E'
    · exact (((hE'.isLocalDiffeomorphAt_invFun hr).comp (K := 𝓡 (m + 1))
        (P := EuclideanSpace ℝ (Fin (m + 1))) (g := G.symm)
        (hg := G.symm.isLocalDiffeomorph _)).comp (K := 𝓡 (m + 1)) (P := M) (g := E)
        (hg := hE.isLocalDiffeomorph _)).congr_of_eventuallyEq
          (eventually_of_mem (hE'.isLocalDiffeomorph.isOpen_range.mem_nhds hr) heE')
    · obtain ⟨hxd, hxK⟩ := hout₂ x hx hr
      exact (hkd' x hxd).1.congr_of_eventuallyEq
        (eventually_of_mem (hK'.isClosed.isOpen_compl.mem_nhds hxK) heK')
  have hLo : IsOpen (lowBasin φ p v) := by
    have : lowBasin φ p v = lowBasin φ p v \ {p} ∪ range E := by
      ext x
      refine ⟨fun hx => ?_, fun hx => hx.elim (fun H => H.1) (fun H => hrL H)⟩
      by_cases hxp : x = p
      · exact .inr (hxp ▸ hpE)
      · exact .inl ⟨hx, hxp⟩
    rw [this]
    exact hop.union hE.isLocalDiffeomorph.isOpen_range
  refine ⟨e, e', K, ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, hLo, hloc,
    hloc', ?_, fun u => ?_, ⟨hK, ?_, hδN, ?_⟩, fun x hx hxK t ht => ?_, ?_⟩
  · by_cases hr : x ∈ range E
    · rw [heE x hr]; exact hrL' (mem_range_self _)
    · obtain ⟨hxd, hxK⟩ := hout₁ x hx hr
      rw [heK x hxK]; exact (hto hxd).1
  · by_cases hr : x ∈ range E'
    · rw [heE' x hr]; exact hrL (mem_range_self _)
    · obtain ⟨hxd, hxK⟩ := hout₂ x hx hr
      rw [heK' x hxK]; exact (hto' hxd).1
  · by_cases hr : x ∈ range E
    · rw [heE x hr, heE' _ (mem_range_self _), leftInverse_invFun hE'.injective _]
      simp [invFun_eq hr]
    · obtain ⟨hxd, hxK⟩ := hout₁ x hx hr
      rw [heK x hxK, heK' _ fun H => hkr x hx hr (hK'r H), hli hxd]
  · by_cases hr : x ∈ range E'
    · rw [heE' x hr, heE _ (mem_range_self _), leftInverse_invFun hE.injective _]
      simp [invFun_eq hr]
    · obtain ⟨hxd, hxK⟩ := hout₂ x hx hr
      rw [heK' x hxK, heK _ fun H => hkr' x hx hr (hKr H), hri hxd]
  · rw [heE p hpE, ← hE.map_zero, leftInverse_invFun hE.injective 0, hG00, hE'.map_zero]
  · have h0 := hon u 0 (hU0 u) rfl
    have hv : (c u).symm 0 = v u := by rw [← (hc u).map_center, (c u).left_inv (hc u).mem_source]
    have hv' : (c' u).symm 0 = v' u := by
      rw [← (hc' u).map_center, (c' u).left_inv (hc' u).mem_source]
    have hK0 : v u ∉ K := fun H => (hout u 0 (hU0 u)).2 rfl (hv.symm ▸
      ⟨hKr H, fun H' => h.saddle_ne_source u H'⟩)
    rw [heK _ hK0]
    have := hkU u 0 (hU0 u)
    rw [hv] at this
    exact this.trans hv'
  · refine Filter.mem_of_superset ?_ subset_rfl
    have := (hE.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap).image_mem_nhds
      (closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin (m + 1))) hδ)
    rwa [hE.map_zero] at this
  · rintro _ ⟨y, hy, rfl⟩ t ht
    refine ⟨exp t • y, ?_, hE.map_exp_smul t y⟩
    rw [mem_closedBall_zero_iff] at hy ⊢
    rw [norm_smul, norm_of_nonneg (exp_pos t).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 ht)).trans hy
  · have hxd : x ∈ lowBasin φ p v \ {p} :=
      ⟨hx, fun H => hxK ⟨0, mem_closedBall_self hδ.le, (mem_singleton_iff.1 H) ▸ hE.map_zero⟩⟩
    have hφK : φ t x ∉ K := fun H => hxK (by
      obtain ⟨y, hy, e⟩ := H
      rw [← h.isFlow.neg_apply t x, ← e, ← hE.map_exp_smul]
      refine mem_image_of_mem _ ?_
      rw [mem_closedBall_zero_iff] at hy ⊢
      rw [norm_smul, norm_of_nonneg (exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 (neg_nonpos.2 ht))).trans hy)
    rw [heK x hxK, heK _ hφK]
    exact (hkd x hxd).2 t
  · have himg : e '' K = K' := by
      simp only [K, K', image_image]
      refine image_congr fun z _ => ?_
      rw [heE _ (mem_range_self z), leftInverse_invFun hE.injective z]
    rw [himg]
    rintro _ ⟨y, hy, rfl⟩ hne
    obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) δ).image
      G.continuous).isBounded.subset_closedBall 0
    have hy0 : y ≠ 0 := fun H => hne (by rw [H, hE'.map_zero])
    refine ⟨max 0 (log ((|R| + 1) / ‖y‖)), le_max_left _ _, ?_⟩
    rintro ⟨z, hz, hzy⟩
    rw [← hE'.map_exp_smul] at hzy
    have hn := mem_closedBall_zero_iff.1 (hR hz)
    rw [hE'.injective hzy, norm_smul, norm_of_nonneg (exp_pos _).le] at hn
    have h1 : (|R| + 1) / ‖y‖ ≤ exp (max 0 (log ((|R| + 1) / ‖y‖))) :=
      ((exp_log (div_pos (by positivity) (norm_pos_iff.2 hy0))).symm.le).trans
        (exp_le_exp.2 (le_max_right _ _))
    rw [div_le_iff₀ (norm_pos_iff.2 hy0)] at h1
    linarith [le_abs_self R]

end IsLowSystem

end Canon

end
