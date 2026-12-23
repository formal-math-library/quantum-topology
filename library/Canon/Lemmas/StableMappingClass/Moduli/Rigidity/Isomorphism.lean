/-
Rigidity of limits of stable curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Isomorphism
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Glued
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Extension
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Limit

/-!
# Rigidity

Curves that approximate two stable curves by maps make these isomorphic: along a subsequence the
maps, compared, converge off the special points to the restriction of an isomorphism.  The pieces
beyond small rims show that the marks and the pairs of branches are kept.

## Main results

* `StableMappingClass.Moduli.IsApproximation.exists_subseq_tendsto_iso`
* `StableMappingClass.Moduli.IsApproximation.isomorphic`
* `StableMappingClass.Moduli.exists_forall_not_isNearlyWithin`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {α : Type*} {C C' : StableNodalCurve g n}
  {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}
  {z' : (Fin C'.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C'.carrier ℂ} {l : Filter α}
  {D : α → StableNodalCurve g n} {h : ∀ a, C.carrier → (D a).carrier}
  {h' : ∀ a, C'.carrier → (D a).carrier}

/-- The pair of branches at either end of a node is a node pair. -/
theorem specialPoint_mem_nodePairs (C : StableNodalCurve g n) (k : Fin C.nodes) (b : Bool) :
    s(specialPoint C (.inl (k, b)), specialPoint C (.inl (k, !b))) ∈ C.nodePairs := by
  cases b
  exacts [⟨k, rfl⟩, ⟨k, Sym2.eq_swap⟩]

/-- **A punctured disc inside a rim goes into the piece of the rim.** -/
theorem IsPieceSystem.mem_piece {D : StableNodalCurve g n} {h : C.carrier → D.carrier} {ρ δ : ℝ}
    {piece : (Fin C.nodes × Bool) ⊕ Fin n → Set D.carrier}
    (hP : IsPieceSystem C D z ρ h piece) (hδρ : δ < ρ) (hc : ContinuousOn h (core z δ))
    (hinj : InjOn h (core z δ)) (s : (Fin C.nodes × Bool) ⊕ Fin n) {v : ℂ} (hδv : δ ≤ ‖v‖)
    (hvρ : ‖v‖ < ρ) : h ((z s).symm v) ∈ piece s := by
  classical
  have hρ := hP.cut.radius_pos
  have hρ1 := hP.cut.radius_lt
  have hz := hP.cut.coordinates
  set S : Set ℂ := norm ⁻¹' Ico (max δ 0) ρ
  have hST : S ⊆ (z s).target := fun u hu =>
    (hz.1 s).2.2.2 (mem_closedBall_zero_iff.2 (hu.2.le.trans hρ1.le))
  have hSδ : MapsTo (z s).symm S (core z δ) := by
    rintro u hu t ⟨w, hw, hwu⟩
    obtain ⟨-, rfl⟩ := hz.eq_of_symm_eq
      ((mem_ball_zero_iff.1 hw).le.trans (hδρ.trans hρ1).le) (hu.2.le.trans hρ1.le) hwu
    exact absurd ((le_max_left δ 0).trans hu.1) (not_le.2 (mem_ball_zero_iff.1 hw))
  have hout : ∀ u ∈ S, (z s).symm u ∉ core z ρ := fun u hu hu' =>
    hu' s ⟨u, mem_ball_zero_iff.2 hu.2, rfl⟩
  have hnot : ∀ u ∈ S, h ((z s).symm u) ∉ h '' core z ρ := by
    rintro u hu ⟨y, hy, he⟩
    exact hout u hu (hinj (core_antitone hδρ.le hy) (hSδ hu) he ▸ hy)
  set u₀ : ℝ → ℂ := fun t => (t : ℂ)
  have hrim : h ((z s).symm (u₀ ρ)) ∈ h '' rim (z s) ρ := mem_image_of_mem h ⟨u₀ ρ, by
    simp [u₀, abs_of_pos hρ], rfl⟩
  have hu₀ : ∀ t ∈ Ioo (max δ 0) ρ, u₀ t ∈ S := fun t ht => by
    have : 0 ≤ t := (le_max_right δ 0).trans ht.1.le
    exact ⟨by simpa [u₀, abs_of_nonneg this] using ht.1.le,
      by simpa [u₀, abs_of_nonneg this] using ht.2⟩
  obtain ⟨t, ht, htP⟩ : ∃ t ∈ Ioo (max δ 0) ρ, h ((z s).symm (u₀ t)) ∈ piece s := by
    have hcont : ContinuousWithinAt (fun t => h ((z s).symm (u₀ t))) (Ioc (max δ 0) ρ) ρ := by
      have hρc : (z s).symm (u₀ ρ) ∈ core z δ := fun t' ⟨w, hw, hwu⟩ => by
        have hρn : ‖u₀ ρ‖ = ρ := by simp [u₀, abs_of_pos hρ]
        obtain ⟨-, rfl⟩ := hz.eq_of_symm_eq
          ((mem_ball_zero_iff.1 hw).le.trans (hδρ.trans hρ1).le) (hρn.trans_le hρ1.le) hwu
        exact absurd (mem_ball_zero_iff.1 hw) (by rw [hρn]; exact not_lt.2 hδρ.le)
      refine (hc _ hρc).comp (f := fun t => (z s).symm (u₀ t)) (((z s).continuousAt_symm
        ((hz.1 s).2.2.2 (by simp [abs_of_pos hρ, hρ1.le]))).comp
          Complex.continuous_ofReal.continuousAt).continuousWithinAt fun t ht => ?_
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      exacts [hρc, hSδ (hu₀ t ⟨ht.1, hlt⟩)]
    have hev := hcont (hP.cut.mem_nhds s _ hrim)
    have : (𝓝[Ioo (max δ 0) ρ] ρ).NeBot := right_nhdsWithin_Ioo_neBot (max_lt hδρ hρ)
    obtain ⟨t, ht, htI⟩ :=
      ((Filter.Eventually.filter_mono (nhdsWithin_mono _ Ioo_subset_Ioc_self) hev).and
        self_mem_nhdsWithin).exists
    refine ⟨t, htI, ?_⟩
    rcases ht with ⟨y, hy, he⟩ | ht
    exacts [absurd (mem_image_of_mem h hy.1) (he.symm ▸ hnot _ (hu₀ t htI)), ht]
  have hpre : IsPreconnected (h '' ((z s).symm '' S)) :=
    ((isPreconnected_norm_preimage ordConnected_Ico fun t ht => (le_max_right δ 0).trans ht.1).image
      _ ((z s).continuousOn_symm.mono hST)).image _ (hc.mono hSδ.image_subset)
  refine (hpre.subset_left_of_subset_union (v := ⋃ t ∈ {t | piece t ≠ piece s}, piece t)
    (hP.isOpen_piece s) (isOpen_biUnion fun t _ => hP.isOpen_piece t)
    (disjoint_iUnion₂_right.2 fun t' ht' => disjoint_iff_inter_eq_empty.2
      (not_nonempty_iff_eq_empty.1 fun hm => ht' (hP.eq_of_meet hm))) ?_
    ⟨_, mem_image_of_mem h (mem_image_of_mem _ (hu₀ t ht)), htP⟩)
    (mem_image_of_mem h (mem_image_of_mem _
      (show v ∈ S from ⟨max_le hδv (norm_nonneg v), hvρ⟩)))
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  obtain ⟨t', ht'⟩ := mem_iUnion.1
    ((hP.cover.symm.subset (mem_univ _)).resolve_left (hnot u hu))
  by_cases heq : piece t' = piece s
  exacts [Or.inl (heq ▸ ht'), Or.inr (mem_biUnion heq ht')]

/-- **Pieces lie in pieces**: beyond small rims of `C` lie pieces inside those of `C'` at the
special points their discs go to. -/
theorem IsPieceSystem.piece_subset {D : StableNodalCurve g n} {h : C.carrier → D.carrier}
    {h' : C'.carrier → D.carrier} {ρ ρ' : ℝ}
    {piece : (Fin C.nodes × Bool) ⊕ Fin n → Set D.carrier}
    {piece' : (Fin C'.nodes × Bool) ⊕ Fin n → Set D.carrier}
    (hP : IsPieceSystem C D z ρ h piece) (hP' : IsPieceSystem C' D z' ρ' h' piece')
    (hsub : h' '' core z' ρ' ⊆ h '' core z ρ) {s : (Fin C.nodes × Bool) ⊕ Fin n}
    {t : (Fin C'.nodes × Bool) ⊕ Fin n} (hst : (piece s ∩ piece' t).Nonempty) :
    piece s ⊆ piece' t := by
  classical
  refine (hP.cut.isPreconnected_piece s).subset_left_of_subset_union
    (v := ⋃ t' ∈ {t' | piece' t' ≠ piece' t}, piece' t')
    (hP'.isOpen_piece t) (isOpen_biUnion fun t _ => hP'.isOpen_piece t)
    (disjoint_iUnion₂_right.2 fun t' ht' => disjoint_iff_inter_eq_empty.2
      (not_nonempty_iff_eq_empty.1 fun hm => ht' (hP'.eq_of_meet hm))) ?_ hst
  intro y hy
  obtain hy' | hy' := hP'.cover.symm.subset (mem_univ y)
  · exact absurd (hsub hy') (disjoint_left.1 (hP.cut.disjoint_piece s) hy)
  · obtain ⟨t', ht'⟩ := mem_iUnion.1 hy'
    by_cases heq : piece' t' = piece' t
    exacts [Or.inl (heq ▸ ht'), Or.inr (mem_biUnion heq ht')]

/-- **Matched pieces match marks and nodes.** -/
theorem IsPieceSystem.apply_eq {D : StableNodalCurve g n} {h : C.carrier → D.carrier}
    {h' : C'.carrier → D.carrier} {ρ ρ' : ℝ}
    {piece : (Fin C.nodes × Bool) ⊕ Fin n → Set D.carrier}
    {piece' : (Fin C'.nodes × Bool) ⊕ Fin n → Set D.carrier}
    (hP : IsPieceSystem C D z ρ h piece) (hP' : IsPieceSystem C' D z' ρ' h' piece')
    {σ : (Fin C.nodes × Bool) ⊕ Fin n → (Fin C'.nodes × Bool) ⊕ Fin n} (hσ : Injective σ)
    (hne : ∀ s, (piece s).Nonempty) (hsub : ∀ s, piece s ⊆ piece' (σ s)) :
    (∀ i, σ (.inr i) = .inr i) ∧
      ∀ k b, ∃ m c, σ (.inl (k, b)) = .inl (m, c) ∧ σ (.inl (k, !b)) = .inl (m, !c) := by
  have hmark : ∀ i, σ (.inr i) = .inr i := by
    intro i
    have h1 : D.mark i ∈ piece' (σ (.inr i)) ∩ (D.branchSet ∪ range D.mark) :=
      ⟨hsub _ ((hP.mark i).superset rfl).1, Or.inr (mem_range_self i)⟩
    rcases hσi : σ (.inr i) with ⟨m, c⟩ | j <;> rw [hσi] at h1
    · rcases hP'.node m c with ⟨-, hd⟩ | ⟨p, q, hpq, hp, -⟩
      · exact absurd h1.2 (disjoint_left.1 hd h1.1)
      · obtain rfl : D.mark i = p := hp.subset h1
        exact absurd (mem_branchSet_iff.2 ⟨_, hpq, Sym2.mem_mk_left _ _⟩) fun hb => by
          obtain ⟨m', hm'⟩ | ⟨m', hm'⟩ := hb
          exacts [D.mark_ne_branch i (m', false) hm'.symm, D.mark_ne_branch i (m', true) hm'.symm]
    · rw [D.injective_mark ((hP'.mark j).subset h1)]
  refine ⟨hmark, fun k b => ?_⟩
  have hinl : ∀ b, ∃ m c, σ (.inl (k, b)) = .inl (m, c) := fun b => by
    rcases hσs : σ (.inl (k, b)) with ⟨m, c⟩ | j
    · exact ⟨m, c, rfl⟩
    · exact absurd (hσ (hσs.trans (hmark j).symm)) Sum.inl_ne_inr
  obtain ⟨m, c, hmc⟩ := hinl b
  refine ⟨m, c, hmc, ?_⟩
  have hneq : σ (.inl (k, !b)) ≠ .inl (m, c) := fun he => by
    have := hσ (he.trans hmc.symm)
    simp at this
  have hs := hsub (.inl (k, b))
  rw [hmc] at hs
  rcases hP.node k b with ⟨heq, -⟩ | ⟨p, q, hpq, hp, hq⟩
  · obtain ⟨y, hy⟩ := hne (.inl (k, b))
    rcases hP'.eq_or_eq ⟨y, hs hy, hsub _ (heq ▸ hy)⟩ with he | he
    exacts [absurd he hneq, he]
  · have hp' : p ∈ piece' (.inl (m, c)) ∩ (D.branchSet ∪ range D.mark) :=
      ⟨hs (hp.superset rfl).1, (hp.superset rfl).2⟩
    rcases hP'.node m c with ⟨-, hd⟩ | ⟨p', q', hpq', hp'', hq'⟩
    · exact absurd hp'.2 (disjoint_left.1 hd hp'.1)
    obtain rfl : p = p' := hp''.subset hp'
    obtain rfl : q = q' := Sym2.congr_right.1
      (eq_of_mem_nodePairs hpq hpq' (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))
    rcases hP'.eq_or_eq ⟨q, (hq'.superset rfl).1, hsub _ (hq.superset rfl).1⟩ with he | he
    exacts [he, absurd (he.trans (by simp [otherEnd])) hneq]

/-- A biholomorphism that matches the special points, the marks and the ends of nodes is an
isomorphism. -/
theorem isNodalIso_of_specialPoint {e : RiemannSurface.Biholomorph C.carrier C'.carrier}
    {σ : (Fin C.nodes × Bool) ⊕ Fin n → (Fin C'.nodes × Bool) ⊕ Fin n} (hσ : Surjective σ)
    (he : ∀ s, e.toEquiv (specialPoint C s) = specialPoint C' (σ s))
    (hmark : ∀ i, σ (.inr i) = .inr i)
    (hnode : ∀ k b, ∃ m c, σ (.inl (k, b)) = .inl (m, c) ∧ σ (.inl (k, !b)) = .inl (m, !c)) :
    IsNodalIso C C' e := by
  have key : ∀ k b m c, σ (.inl (k, b)) = .inl (m, c) →
      Sym2.map e.toEquiv s(specialPoint C (.inl (k, b)), specialPoint C (.inl (k, !b))) =
        s(specialPoint C' (.inl (m, c)), specialPoint C' (.inl (m, !c))) := by
    intro k b m c hmc
    obtain ⟨m', c', h1, h2⟩ := hnode k b
    obtain ⟨rfl, rfl⟩ : m' = m ∧ c' = c := by simpa using h1.symm.trans hmc
    rw [Sym2.map_mk, he, he, hmc, h2]
  refine ⟨Subset.antisymm ?_ ?_, fun i => ?_⟩
  · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    obtain ⟨m, c, hmc, -⟩ := hnode k false
    exact (key k false m c hmc).symm ▸ specialPoint_mem_nodePairs C' m c
  · rintro _ ⟨m, rfl⟩
    obtain ⟨⟨k, b⟩ | i, hs⟩ := hσ (.inl (m, false))
    · exact ⟨_, specialPoint_mem_nodePairs C k b, key k b m false hs⟩
    · exact absurd ((hmark i).symm.trans hs) Sum.inr_ne_inl
  · exact ((he (.inr i)).trans (congrArg (specialPoint C') (hmark i))).symm

namespace IsApproximation

/-- **A limit of transition maps is an isomorphism.** -/
theorem exists_isNodalIso_of_tendsToLocally [NeBot l] (H : IsApproximation C z l D h)
    (H' : IsApproximation C' z' l D h') {f : α → C.carrier → C'.carrier}
    {f' : α → C'.carrier → C.carrier} (hf : IsTransition z' l h h' f)
    (hf' : IsTransition z l h' h f') {F : C.carrier → C'.carrier} {F' : C'.carrier → C.carrier}
    (hF : TendsToLocally f l F (range (specialPoint C))ᶜ)
    (hF' : TendsToLocally f' l F' (range (specialPoint C'))ᶜ)
    (hFm : MapsTo F (range (specialPoint C))ᶜ (range (specialPoint C'))ᶜ)
    (hFm' : MapsTo F' (range (specialPoint C'))ᶜ (range (specialPoint C))ᶜ) :
    ∃ e : RiemannSurface.Biholomorph C.carrier C'.carrier,
      IsNodalIso C C' e ∧ EqOn e.toEquiv F (range (specialPoint C))ᶜ := by
  classical
  have := C.compactSpace
  have := C'.compactSpace
  obtain ⟨e, heF, heS⟩ := exists_biholomorph_extend (finite_range (specialPoint C))
    (finite_range (specialPoint C')) (fun x hx => hf.mdifferentiableAt H H' hF hFm hx)
    (fun y hy => hf'.mdifferentiableAt H' H hF' hFm' hy) hFm hFm'
    (fun x hx => hf.eq_of_tendstoLocally hf' H H' hF hF' hFm hx)
    (fun y hy => hf'.eq_of_tendstoLocally hf H' H hF' hF hFm' hy)
  have hσ' : ∀ s, ∃ t, specialPoint C' t = e.toEquiv (specialPoint C s) := fun s =>
    heS.subset (mem_image_of_mem _ (mem_range_self s))
  choose σ hσ using hσ'
  have hσi : Injective σ := fun s t hst => specialPoint_injective C
    (e.toEquiv.injective (by rw [← hσ, ← hσ, hst]))
  have hσs : Surjective σ := fun t => by
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := heS.symm.subset (mem_range_self t)
    exact ⟨s, specialPoint_injective C' ((hσ s).trans hs)⟩
  -- the core of radius one half of `C'` and a smaller radius for `C`
  have hK : IsCompact (core z' (1 / 2)) :=
    (H'.coordinates.isClosed_core (by norm_num)).isCompact
  obtain ⟨ρ, ⟨hρ, hρ1⟩, hsub⟩ := H'.exists_eventually_subset H hK
    (H'.coordinates.disjoint_core_range one_half_pos)
  -- a point in each small disc, sent into the disc of the image
  have hx : ∀ s, ∃ v : ℂ, 0 < ‖v‖ ∧ ‖v‖ < ρ ∧ ∃ w : ℂ, 0 < ‖w‖ ∧ ‖w‖ < 1 / 2 ∧
      e.toEquiv ((z s).symm v) = (z' (σ s)).symm w ∧ (z s).symm v ∉ range (specialPoint C) := by
    intro s
    have he0 : (z s).symm 0 = specialPoint C s := by
      rw [← (H.coordinates.1 s).2.2.1]
      exact (z s).left_inv (H.coordinates.1 s).2.1
    have h0T : (0 : ℂ) ∈ (z s).target :=
      (H.coordinates.1 s).2.2.2 (mem_closedBall_self zero_le_one)
    have hdisc : (z' (σ s)).symm '' ball 0 (1 / 2) ∈ 𝓝 (e.toEquiv ((z s).symm 0)) := by
      refine (H'.coordinates.isOpen_disc (by norm_num) (σ s)).mem_nhds ⟨0, mem_ball_self
        one_half_pos, ?_⟩
      rw [he0, ← hσ, ← (H'.coordinates.1 (σ s)).2.2.1]
      exact (z' (σ s)).left_inv (H'.coordinates.1 (σ s)).2.1
    obtain ⟨d, hd, hdsub⟩ := Metric.mem_nhds_iff.1
      ((e.mdifferentiable_toFun.continuous.continuousAt.comp
        ((z s).continuousAt_symm h0T)).preimage_mem_nhds hdisc)
    have hpos : 0 < min d ρ / 2 := half_pos (lt_min hd hρ)
    have hn : ‖((min d ρ / 2 : ℝ) : ℂ)‖ = min d ρ / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hvρ : min d ρ / 2 < ρ := (half_lt_self (lt_min hd hρ)).trans_le (min_le_right _ _)
    obtain ⟨w, hw, hwe⟩ := hdsub (mem_ball_zero_iff.2 (by
      rw [hn]; exact (half_lt_self (lt_min hd hρ)).trans_le (min_le_left _ _)) :
      ((min d ρ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) d)
    have hnot : (z s).symm ((min d ρ / 2 : ℝ) : ℂ) ∉ range (specialPoint C) := by
      rintro ⟨s', hs'⟩
      rw [← (z s').left_inv (H.coordinates.1 s').2.1, (H.coordinates.1 s').2.2.1] at hs'
      have h2 := (H.coordinates.eq_of_symm_eq (by simp) (hn.trans_le (hvρ.trans hρ1).le) hs').2
      rw [← h2, norm_zero] at hn
      exact hpos.ne hn
    refine ⟨_, hn.symm ▸ hpos, hn.symm ▸ hvρ, w, norm_pos_iff.2 fun hw0 => hnot ?_,
      mem_ball_zero_iff.1 hw, hwe.symm, hnot⟩
    refine ⟨s, e.toEquiv.injective ?_⟩
    rw [← hσ, ← (z' (σ s)).left_inv (H'.coordinates.1 (σ s)).2.1,
      (H'.coordinates.1 (σ s)).2.2.1]
    exact hw0 ▸ hwe
  choose v hv0 hvρ w hw0 hw1 hew hoff using hx
  have hw' : ∀ s, (z' (σ s)).symm '' {u | ‖w s‖ / 2 < ‖u‖ ∧ ‖u‖ < 1 / 2} ∈
      𝓝 (F ((z s).symm (v s))) := by
    intro s
    rw [← heF (hoff s), hew s]
    have hopen : IsOpen {u : ℂ | ‖w s‖ / 2 < ‖u‖ ∧ ‖u‖ < 1 / 2} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    exact ((z' (σ s)).symm.isOpen_image_of_subset_source hopen fun u hu =>
      (H'.coordinates.1 (σ s)).2.2.2 (mem_closedBall_zero_iff.2 (hu.2.le.trans (by norm_num)))
      ).mem_nhds (mem_image_of_mem _ ⟨half_lt_self (hw0 s), hw1 s⟩)
  have hev : ∀ s, ∀ᶠ a in l, ∀ piece piece', IsPieceSystem C (D a) z ρ (h a) piece →
      IsPieceSystem C' (D a) z' (1 / 2) (h' a) piece' →
      (piece s ∩ piece' (σ s)).Nonempty := by
    intro s
    obtain ⟨δ, -, hδev⟩ := hf {(z s).symm (v s)} isCompact_singleton
      (disjoint_singleton_left.2 (hoff s))
    filter_upwards [hδev, (hF.tendsto (hoff s)).eventually (hw' s),
      H.eventually_openCore (half_pos (half_pos (hv0 s))) (by linarith [hvρ s, hv0 s]) one_pos,
      H'.eventually_openCore (half_pos (half_pos (hw0 s))) (by linarith [hw1 s, hw0 s]) one_pos]
      with a ⟨_, heq⟩ ⟨u, hu, huf⟩ h0 h0' piece piece' hP hP'
    have hsub₁ := core_subset_openCore z (half_lt_self (half_pos (hv0 s)))
    have hsub₂ := core_subset_openCore z' (half_lt_self (half_pos (hw0 s)))
    have h1 := hP.mem_piece (show ‖v s‖ / 2 < ρ by linarith [hvρ s, hv0 s])
      (h0.1.continuousOn.mono hsub₁) (h0.2.1.mono hsub₁) s (half_le_self (hv0 s).le) (hvρ s)
    have h2 := hP'.mem_piece (show ‖w s‖ / 2 < 1 / 2 by linarith [hw1 s, hw0 s])
      (h0'.1.continuousOn.mono hsub₂) (h0'.2.1.mono hsub₂) (σ s) hu.1.le hu.2
    rw [huf, show h' a (f a ((z s).symm (v s))) = h a ((z s).symm (v s)) from heq rfl] at h2
    exact ⟨_, h1, h2⟩
  obtain ⟨a, ha, hsa, ⟨piece, hP⟩, ⟨piece', hP'⟩⟩ := ((eventually_all.2 hev).and (hsub.and
    ((H.eventually_exists_isPieceSystem hρ hρ1).and
      (H'.eventually_exists_isPieceSystem one_half_pos one_half_lt_one)))).exists
  obtain ⟨hmark, hnode⟩ := hP.apply_eq hP' hσi
    (fun s => (ha s piece piece' hP hP').mono inter_subset_left)
    fun s => hP.piece_subset hP' hsa (ha s piece piece' hP hP')
  exact ⟨e, isNodalIso_of_specialPoint hσs (fun s => (hσ s).symm) hmark hnode, heF⟩

/-- **Rigidity of limits**: if the same curves approximate `C` by `h` and `C'` by `h'`, along a
subsequence the maps compared tend off the special points to an isomorphism of `C` and `C'`. -/
theorem exists_subseq_tendsto_iso {D : ℕ → StableNodalCurve g n}
    {h : ∀ m, C.carrier → (D m).carrier} {h' : ∀ m, C'.carrier → (D m).carrier}
    (H : IsApproximation C z atTop D h) (H' : IsApproximation C' z' atTop D h') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : RiemannSurface.Biholomorph C.carrier C'.carrier,
      IsNodalIso C C' e ∧ ∀ x ∉ range (specialPoint C), ∀ V ∈ 𝓝 (e.toEquiv x),
        ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ N ∈ 𝓝 x,
          ∀ᶠ m in atTop, MapsTo (h (φ m)) N (h' (φ m) '' (V ∩ core z' δ)) := by
  obtain ⟨f, hf⟩ := exists_isTransition H H'
  obtain ⟨f', hf'⟩ := exists_isTransition H' H
  obtain ⟨φ, hφ, F, hF, hFm⟩ := hf.exists_subseq_tendstoLocally H H'
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  obtain ⟨ψ, hψ, F', hF', hFm'⟩ :=
    (hf'.comp hφt).exists_subseq_tendstoLocally (H'.comp hφt) (H.comp hφt)
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hFψ : TendsToLocally (fun m => f (φ (ψ m))) atTop F (range (specialPoint C))ᶜ :=
    fun x hx V hV => (hF x hx V hV).imp fun N hN => ⟨hN.1, hψt.eventually hN.2⟩
  obtain ⟨e, he, heF⟩ := ((H.comp hφt).comp hψt).exists_isNodalIso_of_tendsToLocally
    ((H'.comp hφt).comp hψt) ((hf.comp hφt).comp hψt) ((hf'.comp hφt).comp hψt) hFψ hF'
    hFm hFm'
  refine ⟨φ ∘ ψ, hφ.comp hψ, e, he, fun x hx V hV => ?_⟩
  rw [heF hx] at hV
  obtain ⟨N, hN, hev⟩ := hFψ x hx V hV
  obtain ⟨K, hK, hKc, hKs⟩ := exists_isCompact_nhds_off C hx
  obtain ⟨δ, hδ, hev'⟩ := ((hf.comp hφt).comp hψt) K hKc hKs
  refine ⟨δ, hδ, N ∩ K, inter_mem hN hK, ?_⟩
  filter_upwards [hev, hev'] with m hm hm' y hy
  exact ⟨_, ⟨hm hy.1, hm'.1 hy.2⟩, hm'.2 hy.2⟩

/-- **A limit is unique**: curves approximating two stable curves make them isomorphic. -/
theorem isomorphic {D : ℕ → StableNodalCurve g n}
    {h : ∀ m, C.carrier → (D m).carrier} {h' : ∀ m, C'.carrier → (D m).carrier}
    (H : IsApproximation C z atTop D h) (H' : IsApproximation C' z' atTop D h') :
    Isomorphic C C' := by
  obtain ⟨-, -, e, he, -⟩ := H.exists_subseq_tendsto_iso H'
  exact ⟨e, he⟩

end IsApproximation

/-- Curves nearly within a stable curve for radii and bounds tending to zero approximate it. -/
theorem exists_isApproximation (hz : IsCoordinateSystem (specialPoint C) z) {r ε : α → ℝ}
    (hr : Tendsto r l (𝓝[>] 0)) (hε : Tendsto ε l (𝓝 0))
    (hD : ∀ a, IsNearlyWithin z (r a) (ε a) (D a)) : ∃ h, IsApproximation C z l D h := by
  choose h hh using hD
  exact ⟨h, hz, r, ε, hr, hε, Eventually.of_forall hh⟩

/-- **Separation**: curves that are not isomorphic have small radii and bounds at which no curve is
nearly within both. -/
theorem exists_forall_not_isNearlyWithin (hz : IsCoordinateSystem (specialPoint C) z)
    (hz' : IsCoordinateSystem (specialPoint C') z') (hne : ¬ Isomorphic C C') :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ ε > 0, ∀ D : StableNodalCurve g n,
      ¬ (IsNearlyWithin z r ε D ∧ IsNearlyWithin z' r ε D) := by
  by_contra hc
  push Not at hc
  set r : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
  have hr : ∀ m, r m ∈ Ioo (0 : ℝ) 1 := fun m =>
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [m.cast_nonneg (α := ℝ)]⟩
  choose D hD hD' using fun m => hc (r m) (hr m) (r m) (hr m).1
  have hlim : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun m => (hr m).1⟩
  obtain ⟨h, H⟩ := exists_isApproximation hz hlim' hlim hD
  obtain ⟨h', H'⟩ := exists_isApproximation hz' hlim' hlim hD'
  exact hne (H.isomorphic H')

end StableMappingClass.Moduli
