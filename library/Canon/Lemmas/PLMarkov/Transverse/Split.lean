/-
The transverse Markov theorem for polygonal links: splitting a tooth.
-/
import Canon.Lemmas.PLMarkov.Transverse.EdgeChains
import Canon.Lemmas.PLMarkov.Transverse.SliverLift

/-!
# Splitting a tooth

A standard tooth of level `ℓ` and the chain of two teeth that ends its first part at a parameter
`g` beyond `ℓ`, where the rest of the cell is fine, give one class: a sliver at the end of the
tooth grows until it reaches `g`.  If that end is a blocked inner base point, it is first moved
a little.

* `PolyLink.EdgeContext.clear_chainLink`: clear base points of a chain stay clear.
* `PolyLink.EdgeContext.midRel_split_right`, `PolyLink.EdgeContext.midRel_split_left`.
-/

open Set Filter Topology Knot

namespace PolyLink

variable {n : ℕ} {E : PolyLink n → PolyLink n → Prop} {Q : PolyLink n} {i : Fin n} {A B : R3}
  {l : List R3}

/-- A good tooth over a cell is in front of the contact planes at the earlier points of the
edge. -/
theorem GoodTooth.contactIncrement_before {s t τ : ℝ} {D : R3} (h : GoodTooth Q A B s t D)
    (hI : 0 < contactIncrement A B) (hτ : τ < s) {x : R3}
    (hx : x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D) :
    0 < contactIncrement (AffineMap.lineMap A B τ) x := by
  obtain ⟨h1, h2⟩ := h.contactIncrement_start hI hx
  obtain ⟨h3, h4⟩ := h.contactIncrement_end hI hx
  have key : (t - s) * contactIncrement (AffineMap.lineMap A B τ) x =
      (t - τ) * contactIncrement (AffineMap.lineMap A B s) x -
        (s - τ) * contactIncrement (AffineMap.lineMap A B t) x := by
    simp only [contactIncrement_lineMap_left]
    ring
  by_contra hle
  have e1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h.lt.le) (not_lt.1 hle)
  have e2 := mul_nonneg (sub_nonneg.2 (hτ.trans h.lt).le) h1
  have e3 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hτ.le) h3
  have e4 : (t - τ) * contactIncrement (AffineMap.lineMap A B s) x = 0 := by linarith
  have e5 := h2 ((mul_eq_zero.1 e4).resolve_left (sub_pos.2 (hτ.trans h.lt)).ne')
  have e6 : (s - τ) * contactIncrement (AffineMap.lineMap A B t) x = 0 := by linarith
  rw [h4 ((mul_eq_zero.1 e6).resolve_left (sub_pos.2 hτ).ne')] at e5
  have e7 := contactIncrement_lineMap_lineMap A B s t
  rw [← e5, contactIncrement_self] at e7
  exact (mul_pos (sub_pos.2 h.lt) hI).ne e7

/-- Each tooth of a chain to the end of the edge stands on a cell without inner base points. -/
theorem ChainTo.exists_cell {ts : List (R3 × ℝ)} {D : R3} {s : ℝ}
    (hs : ChainTo Q A B s 1 (ts ++ [(D, 1)])) {T : R3 × R3 × R3}
    (hT : T ∈ sawTeeth A B (AffineMap.lineMap A B s) ts D) :
    ∃ v w : ℝ, GoodTooth Q A B v w T.2.1 ∧ T.1 = AffineMap.lineMap A B v ∧
      T.2.2 = AffineMap.lineMap A B w ∧ s ≤ v ∧
      ∀ a ∈ ts ++ [(D, 1)], a.2 ≤ v ∨ w ≤ a.2 := by
  induction ts generalizing s with
  | nil =>
    simp only [sawTeeth, List.mem_singleton] at hT
    subst hT
    exact ⟨s, 1, hs.1, rfl, by simp, le_rfl, by simp⟩
  | cons b ts ih =>
    obtain ⟨h1, h2⟩ := hs
    simp only [sawTeeth, List.mem_cons] at hT
    rcases hT with rfl | hT
    · refine ⟨s, b.2, h1, rfl, rfl, le_rfl, fun a ha => Or.inr ?_⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact le_rfl
      · exact (ChainTo.mem_Ioc h2 ha).1.le
    · obtain ⟨v, w, hg, e1, e2, hsv, hall⟩ := ih h2 hT
      refine ⟨v, w, hg, e1, e2, h1.lt.le.trans hsv, fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact Or.inl hsv
      · exact hall a ha

/-- A chain that is not empty ends at the parameter of one of its teeth. -/
theorem ChainTo.eq_or_exists_end {s t : ℝ} {c : List (R3 × ℝ)} (h : ChainTo Q A B s t c) :
    t = s ∨ ∃ a ∈ c, a.2 = t := by
  induction c generalizing s with
  | nil => exact Or.inl (Eq.symm h)
  | cons a c ih =>
    right
    rcases ih h.2 with ht | ⟨b, hb, ht⟩
    · exact ⟨a, List.mem_cons_self, ht.symm⟩
    · exact ⟨b, List.mem_cons_of_mem _ hb, ht⟩

/-- The needle of a point lies in its contact plane. -/
theorem contactIncrement_eq_zero_of_mem_needle {p x : R3} (hx : x ∈ needle p) :
    contactIncrement p x = 0 := by
  rw [needle, segment_eq_image_lineMap] at hx
  obtain ⟨σ, -, rfl⟩ := hx
  simp only [contactIncrement, cross2, AffineMap.lineMap_apply_module, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, axisPt_zero, axisPt_one, axisPt_two]
  ring

namespace EdgeContext

variable (h : EdgeContext E Q i A B l)
include h

/-- The direction of the edge is rising at all of its points. -/
theorem isRising (r : ℝ) : IsRising (AffineMap.lineMap A B r) (B - A) := by
  have e : cross2 (AffineMap.lineMap A B r) (B - A) = cross2 A B := by
    simp only [cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    ring
  refine ⟨e ▸ h.neg, ?_⟩
  rw [e, PiLp.sub_apply]
  exact h.increment_pos

/-- **A clear base point of a chain is clear for the link with the chain.** -/
theorem clear_chainLink {u : ℝ} {c₁ c₂ : List (R3 × ℝ)} (h1 : ChainTo Q A B 0 u c₁)
    (h2 : ChainTo Q A B u 1 c₂) (hu : Q.Clear (AffineMap.lineMap A B u)) :
    (chainLink Q i A B l (c₁ ++ c₂)).Clear (AffineMap.lineMap A B u) := by
  have hI := h.increment_pos
  have hc : ChainTo Q A B 0 1 (c₁ ++ c₂) := chainTo_append.2 ⟨u, h1, h2⟩
  obtain ⟨ts, D, he, hs⟩ := hc.exists_isTransSawtooth hI
  intro x hxn hx
  rw [he, chainLink_append_singleton] at hx
  rcases hs.isSawtooth.carrier_update_subset h.admissible.embedded h.rot h.neg hx with
    hx | ⟨T, hT, hxT⟩
  · exact hu x hxn hx
  obtain ⟨v, w, hg, e1, e2, hv, hall⟩ :=
    ChainTo.exists_cell (s := 0) (he ▸ hc) (by rwa [AffineMap.lineMap_apply_zero])
  have hxt : x ∈ triangle (AffineMap.lineMap A B v) (AffineMap.lineMap A B w) T.2.1 := by
    rcases hxT with hxT | hxT
    · rw [e1] at hxT
      exact segment_left_subset_triangle _ _ _ hxT
    · rw [e2] at hxT
      exact segment_right_subset_triangle _ _ _ hxT
  have h0 := contactIncrement_eq_zero_of_mem_needle hxn
  have hcase : w ≤ u ∨ u ≤ v := by
    rcases h1.eq_or_exists_end with hu0 | ⟨a, ha, rfl⟩
    · exact Or.inr (hu0 ▸ hv)
    · exact (hall a (he ▸ List.mem_append_left _ ha)).symm
  rcases hcase with hle | hle <;> rcases hle.lt_or_eq with hlt | rfl
  · exact absurd h0 (hg.contactIncrement_after hI hlt hxt).ne
  · exact (hg.contactIncrement_end hI hxt).2 h0
  · exact absurd h0 (hg.contactIncrement_before hI hlt hxt).ne'
  · exact (hg.contactIncrement_start hI hxt).2 h0

/-- Splitting at a clear end: the sliver grows to `g`. -/
private theorem midRel_split_right_aux {s g t η₀ ℓ : ℝ} (hη₀ : 0 < η₀)
    (hD : GoodTooth Q A B s t (apexAt η₀ (AffineMap.lineMap A B ℓ))) (hℓ : s < ℓ) (hℓg : ℓ < g)
    (hF : FineCell Q A B g t) (hcl : Q.Clear (AffineMap.lineMap A B t)) {D' : R3}
    (hD' : GoodTooth Q A B g t D') :
    h.MidRel s t [(apexAt η₀ (AffineMap.lineMap A B ℓ), t)]
      [(apexAt η₀ (AffineMap.lineMap A B ℓ), g), (D', t)] := by
  set D₀ := apexAt η₀ (AffineMap.lineMap A B ℓ) with hD₀
  intro pre post hp hq
  have hI := h.increment_pos
  have hz := height_lt_of_clockwise hI h.neg.le
  have hgt := hF.lt
  have hc : ChainTo Q A B 0 1 (pre ++ ([(D₀, t)] ++ post)) :=
    chainTo_context hp ⟨hD, rfl⟩ hq
  obtain ⟨hadm, -⟩ := h.admissible_chainLink hc
  set W := chainLink Q i A B l (pre ++ ([(D₀, t)] ++ post)) with hW
  set rest := chainVerts A B post ++ l ++ A :: chainVerts A B pre with hrest
  have hrotW : (W i).IsRotated (D₀ :: AffineMap.lineMap A B t :: rest) := by
    have e : W i = (A :: chainVerts A B pre) ++
        (D₀ :: AffineMap.lineMap A B t :: (chainVerts A B post ++ l)) := by
      simp [hW, chainLink, chainVerts_append, chainVerts_cons, List.append_assoc]
    rw [e]
    refine List.isRotated_append.trans ?_
    simp [hrest, List.append_assoc, List.IsRotated.refl]
  have hheight : D₀ 2 < (AffineMap.lineMap A B t : R3) 2 := by
    rw [hD₀, apexAt_two_apply, lineMap_height, lineMap_height]
    nlinarith
  have hclW : W.Clear (AffineMap.lineMap A B t) := by
    have := h.clear_chainLink (u := t) (c₁ := pre ++ [(D₀, t)]) (c₂ := post)
      (chainTo_append.2 ⟨s, hp, hD, rfl⟩) hq hcl
    simpa [hW, List.append_assoc] using this
  have hlift := tSameClass_sliverBefore h.rel hadm hrotW hD.pos_right hheight hclW (h.isRising t)
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < t - g :=
    (eventually_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.2 hgt)))
  obtain ⟨δ, hδ, hδ0, hδg⟩ := (hlift.and hsmall).exists
  have hgood := hF.good ((g + t) / 2) ((t - δ + t) / 2) (by linarith) (by linarith) (by linarith)
  obtain ⟨η, ⟨-, hclass⟩, hη, hη0⟩ :=
    (hδ.and (hgood.and self_mem_nhdsWithin)).exists
  set m : List ((ℝ → R3) × (ℝ → ℝ)) := [((fun _ => D₀), fun x => x),
    ((fun x => apexAt η (AffineMap.lineMap A B ((x + t) / 2))), fun _ => t)] with hm
  have hcont : Continuous fun x : ℝ => apexAt η (AffineMap.lineMap A B ((x + t) / 2)) := by
    unfold apexAt axisPt
    fun_prop
  have hval : ∀ x ∈ Icc g (t - δ), ChainTo Q A B s t (m.map fun a => (a.1 x, a.2 x)) := by
    intro x hx
    exact ⟨hD.sub hI h.neg hη₀ le_rfl hℓ (hℓg.trans_le hx.1) (by linarith [hx.2]),
      ⟨(hη _ ⟨by linarith [hx.1], by linarith [hx.2]⟩).sub hI h.neg hη0 hx.1
        (by linarith [hx.2]) (by linarith [hx.2]) le_rfl, rfl⟩⟩
  have hmc : ∀ a ∈ m, Continuous a.1 ∧ Continuous a.2 := by
    simp only [hm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨continuous_const, continuous_id⟩, hcont, continuous_const⟩
  have hl : t - δ ∈ Icc g (t - δ) := ⟨by linarith, le_rfl⟩
  have hr : g ∈ Icc g (t - δ) := ⟨le_rfl, by linarith⟩
  have hfam := h.midRel_of_family m hmc isPreconnected_Icc hval hl hr pre post hp hq
  have hfine : h.MidRel s t (m.map fun a => (a.1 g, a.2 g)) [(D₀, g), (D', t)] := by
    obtain ⟨hg1, hg2, -⟩ := hval g hr
    exact h.midRel_append (m₁ := [(D₀, g)]) (m₁' := [(D₀, g)])
      (m₂ := [(apexAt η (AffineMap.lineMap A B ((g + t) / 2)), t)]) (m₂' := [(D', t)])
      ⟨hg1, rfl⟩ ⟨hg2, rfl⟩ (h.midRel_refl ⟨hg1, rfl⟩) (h.midRel_fineCell hF hg2 hD')
  have hclass' : TSameClass E W
      (chainLink Q i A B l (pre ++ (m.map (fun a => (a.1 (t - δ), a.2 (t - δ))) ++ post))) := by
    set W' := chainLink Q i A B l
      (pre ++ (m.map (fun a => (a.1 (t - δ), a.2 (t - δ))) ++ post)) with hW'
    have hW'c := chainTo_context hp (hval _ hl) hq
    have e1 : AffineMap.lineMap A B t - δ • (B - A) = (AffineMap.lineMap A B (t - δ) : R3) := by
      simp only [AffineMap.lineMap_apply_module]
      module
    have e2 : AffineMap.lineMap A B t - (δ / 2) • (B - A) =
        (AffineMap.lineMap A B ((t - δ + t) / 2) : R3) := by
      simp only [AffineMap.lineMap_apply_module]
      module
    have hrot' : Rot W' (Function.update W i
        (D₀ :: (sliverBefore η δ (AffineMap.lineMap A B t) (B - A) ++
          AffineMap.lineMap A B t :: rest))) := by
      rw [hW', hW, chainLink, chainLink, Function.update_idem]
      refine rot_update Q i ?_
      have e : A :: (chainVerts A B (pre ++ (m.map (fun a => (a.1 (t - δ), a.2 (t - δ))) ++ post))
          ++ l) = (A :: chainVerts A B pre) ++ (D₀ :: AffineMap.lineMap A B (t - δ) ::
            apexAt η (AffineMap.lineMap A B ((t - δ + t) / 2)) :: AffineMap.lineMap A B t ::
            (chainVerts A B post ++ l)) := by
        simp [hm, chainVerts_append, chainVerts_cons, List.append_assoc]
      rw [e, sliverBefore, e1, e2]
      refine List.isRotated_append.trans ?_
      simp [hrest, List.append_assoc, List.IsRotated.refl]
    obtain ⟨R', hR'⟩ := h.exists_tResolves_chainLink hW'c
    obtain ⟨R₂, R₃, h2, h3, h23⟩ := hclass
    obtain ⟨R₃', h3', hr3⟩ := hrot'.symm.tResolves h3
    exact ⟨R₂, R₃', h2, h3', h.rel.trans h23
      (h.rel.rot (h3.braided (hrot'.admissible (h.admissible_chainLink hW'c).1)) hr3)⟩
  exact (hclass'.trans_of h.rel (h.unique_chainLink (chainTo_context hp (hval _ hl) hq))
    hfam).trans_of h.rel (h.unique_chainLink (chainTo_context hp (hval _ hr) hq))
    (hfine pre post hp hq)

/-- **Splitting a tooth beyond its level.** -/
theorem midRel_split_right {s g t η₀ ℓ : ℝ} (hη₀ : 0 < η₀)
    (hD : GoodTooth Q A B s t (apexAt η₀ (AffineMap.lineMap A B ℓ))) (hℓ : s < ℓ) (hℓg : ℓ < g)
    (hF : FineCell Q A B g t) {D' : R3} (hD' : GoodTooth Q A B g t D') :
    h.MidRel s t [(apexAt η₀ (AffineMap.lineMap A B ℓ), t)]
      [(apexAt η₀ (AffineMap.lineMap A B ℓ), g), (D', t)] := by
  set D₀ := apexAt η₀ (AffineMap.lineMap A B ℓ) with hD₀
  rcases hD.le_one.eq_or_lt with rfl | ht1
  · exact h.midRel_split_right_aux hη₀ hD hℓ hℓg hF h.clear_lineMap_zero_one.2 hD'
  have hI := h.increment_pos
  intro pre post hp hq
  obtain ⟨D₂, v, post', rfl⟩ : ∃ D₂ v post', post = (D₂, v) :: post' := by
    rcases post with - | ⟨⟨D₂, v⟩, post'⟩
    · exact absurd hq ht1.ne
    · exact ⟨D₂, v, post', rfl⟩
  obtain ⟨hD₂, hpost'⟩ := hq
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (g + t) / 2 := ⟨_, rfl⟩
  have hgt := hF.lt
  obtain ⟨η', hη', hstd⟩ := hF.exists_good (ℓ := μ) (by constructor <;> linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (GoodTooth.eventually h.admissible.embedded h.admissible.transverse h.mem_negEdges
      (s := fun x : ℝ => x) (t := fun _ => v) (D := fun _ => D₂) (x₀ := t) continuous_id
      continuous_const continuous_const hD₂)
  obtain ⟨t', ht'μ, ht't, ht'ε⟩ : ∃ t', μ < t' ∧ t' < t ∧ t - ε < t' := by
    obtain ⟨t', h1, h2⟩ := exists_between (max_lt (show μ < t by linarith) (by linarith :
      t - ε < t))
    exact ⟨t', (le_max_left _ _).trans_lt h1, h2, (le_max_right _ _).trans_lt h1⟩
  have hgood₂ : ∀ x ∈ Icc t' t, GoodTooth Q A B x v D₂ := fun x hx =>
    hball (by rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]; linarith [hx.1])
      (by linarith [hF.nonneg, hx.1]) hD₂.le_one
  have hgood₁ : ∀ x ∈ Icc t' t, GoodTooth Q A B s x D₀ := fun x hx =>
    hD.sub hI h.neg hη₀ le_rfl hℓ (by linarith [hx.1]) hx.2
  have hgood' : ∀ x ∈ Icc t' t,
      GoodTooth Q A B g x (apexAt η' (AffineMap.lineMap A B μ)) := fun x hx =>
    hstd.sub hI h.neg hη' le_rfl (by linarith) (by linarith [hx.1]) hx.2
  have hl : t ∈ Icc t' t := ⟨ht't.le, le_rfl⟩
  have hr : t' ∈ Icc t' t := ⟨le_rfl, ht't.le⟩
  -- move the end to `t'`
  have step₁ := h.midRel_of_family (s := s) (t := v)
    [((fun _ => D₀), fun x => x), ((fun _ => D₂), fun _ => v)]
    (by simp [continuous_id', continuous_const]) isPreconnected_Icc
    (fun x hx => ⟨hgood₁ x hx, hgood₂ x hx, rfl⟩) hl hr pre post' hp hpost'
  -- split there
  have step₂ := h.midRel_split_right_aux hη₀ (hgood₁ t' hr) hℓ hℓg
    (hF.sub hI h.neg le_rfl (by linarith) ht't.le) (hF.clear t' ⟨by linarith, ht't⟩)
    (hgood' t' hr) pre ((D₂, v) :: post') hp ⟨hgood₂ t' hr, hpost'⟩
  -- move the end back
  have hsg : GoodTooth Q A B s g D₀ := hD.sub hI h.neg hη₀ le_rfl hℓ hℓg hgt.le
  have step₃ := h.midRel_of_family (s := s) (t := v)
    [((fun _ => D₀), fun _ => g), ((fun _ => apexAt η' (AffineMap.lineMap A B μ)), fun x => x),
      ((fun _ => D₂), fun _ => v)]
    (by simp [continuous_id', continuous_const]) isPreconnected_Icc
    (fun x hx => ⟨hsg, hgood' x hx, hgood₂ x hx, rfl⟩) hr hl pre post' hp hpost'
  have step₄ := h.midRel_append (m₁ := [(D₀, g)]) (m₁' := [(D₀, g)])
    (m₂ := [(apexAt η' (AffineMap.lineMap A B μ), t)]) (m₂' := [(D', t)]) ⟨hsg, rfl⟩
    ⟨hstd, rfl⟩ (h.midRel_refl ⟨hsg, rfl⟩) (h.midRel_fineCell hF hstd hD') pre
    ((D₂, v) :: post') hp ⟨hD₂, hpost'⟩
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at step₁ step₂ step₃ step₄ ⊢
  have v₁ : ChainTo Q A B 0 1 (pre ++ (D₀, t') :: (D₂, v) :: post') :=
    chainTo_append.2 ⟨s, hp, hgood₁ t' hr, hgood₂ t' hr, hpost'⟩
  have v₂ : ChainTo Q A B 0 1
      (pre ++ (D₀, g) :: (apexAt η' (AffineMap.lineMap A B μ), t') :: (D₂, v) :: post') :=
    chainTo_append.2 ⟨s, hp, hsg, hgood' t' hr, hgood₂ t' hr, hpost'⟩
  have v₃ : ChainTo Q A B 0 1
      (pre ++ (D₀, g) :: (apexAt η' (AffineMap.lineMap A B μ), t) :: (D₂, v) :: post') :=
    chainTo_append.2 ⟨s, hp, hsg, hstd, hD₂, hpost'⟩
  exact ((step₁.trans_of h.rel (h.unique_chainLink v₁) step₂).trans_of h.rel
    (h.unique_chainLink v₂) step₃).trans_of h.rel (h.unique_chainLink v₃) step₄

/-- Splitting at a clear start: the sliver grows to `g`. -/
private theorem midRel_split_left_aux {s g t η₀ ℓ : ℝ} (hη₀ : 0 < η₀)
    (hD : GoodTooth Q A B s t (apexAt η₀ (AffineMap.lineMap A B ℓ))) (hℓ : ℓ < t) (hgℓ : g < ℓ)
    (hF : FineCell Q A B s g) (hcl : Q.Clear (AffineMap.lineMap A B s)) {D' : R3}
    (hD' : GoodTooth Q A B s g D') :
    h.MidRel s t [(apexAt η₀ (AffineMap.lineMap A B ℓ), t)]
      [(D', g), (apexAt η₀ (AffineMap.lineMap A B ℓ), t)] := by
  set D₀ := apexAt η₀ (AffineMap.lineMap A B ℓ) with hD₀
  intro pre post hp hq
  have hI := h.increment_pos
  have hz := height_lt_of_clockwise hI h.neg.le
  have hsg := hF.lt
  have hc : ChainTo Q A B 0 1 (pre ++ ([(D₀, t)] ++ post)) :=
    chainTo_context hp ⟨hD, rfl⟩ hq
  obtain ⟨hadm, -⟩ := h.admissible_chainLink hc
  set W := chainLink Q i A B l (pre ++ ([(D₀, t)] ++ post)) with hW
  -- the vertices from `p s` onwards
  obtain ⟨head, hhead⟩ : ∃ head, A :: chainVerts A B pre = head ++ [AffineMap.lineMap A B s] := by
    obtain hp' | ⟨a, pre', rfl⟩ : pre = [] ∨ ∃ a pre', pre = pre' ++ [a] := by
      rcases List.eq_nil_or_concat pre with h' | ⟨pre', a, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨a, pre', by simpa using h'⟩
    · subst hp'
      refine ⟨[], ?_⟩
      rw [show s = 0 from (chainTo_nil.1 hp).symm]
      simp [chainVerts]
    · obtain ⟨u, -, hu⟩ := chainTo_append.1 hp
      refine ⟨A :: chainVerts A B pre' ++ [a.1], ?_⟩
      rw [show s = a.2 from hu.2.symm]
      simp [chainVerts_append, chainVerts_cons, show chainVerts A B [] = [] from rfl]
  set rest := AffineMap.lineMap A B t :: (chainVerts A B post ++ l) ++ head with hrest
  have hrotW : (W i).IsRotated (AffineMap.lineMap A B s :: D₀ :: rest) := by
    have e : W i = head ++ (AffineMap.lineMap A B s :: D₀ :: AffineMap.lineMap A B t ::
        (chainVerts A B post ++ l)) := by
      have : W i = (A :: chainVerts A B pre) ++
          (D₀ :: AffineMap.lineMap A B t :: (chainVerts A B post ++ l)) := by
        simp [hW, chainLink, chainVerts_append, chainVerts_cons, List.append_assoc]
      rw [this, hhead, List.append_assoc, List.singleton_append]
    rw [e]
    refine List.isRotated_append.trans ?_
    simp [hrest, List.append_assoc, List.IsRotated.refl]
  have hheight : (AffineMap.lineMap A B s : R3) 2 < D₀ 2 := by
    rw [hD₀, apexAt_two_apply, lineMap_height, lineMap_height]
    nlinarith
  have hclW : W.Clear (AffineMap.lineMap A B s) :=
    h.clear_chainLink (u := s) (c₁ := pre) (c₂ := [(D₀, t)] ++ post) hp ⟨hD, hq⟩ hcl
  have hlift := tSameClass_sliverAfter h.rel hadm hrotW hD.pos_left hheight hclW (h.isRising s)
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < g - s :=
    (eventually_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.2 hsg)))
  obtain ⟨δ, hδ, hδ0, hδg⟩ := (hlift.and hsmall).exists
  have hgood := hF.good ((s + (s + δ)) / 2) ((s + g) / 2) (by linarith) (by linarith) (by linarith)
  obtain ⟨η, ⟨-, hclass⟩, hη, hη0⟩ :=
    (hδ.and (hgood.and self_mem_nhdsWithin)).exists
  set m : List ((ℝ → R3) × (ℝ → ℝ)) :=
    [((fun x => apexAt η (AffineMap.lineMap A B ((s + x) / 2))), fun x => x),
      ((fun _ => D₀), fun _ => t)] with hm
  have hcont : Continuous fun x : ℝ => apexAt η (AffineMap.lineMap A B ((s + x) / 2)) := by
    unfold apexAt axisPt
    fun_prop
  have hval : ∀ x ∈ Icc (s + δ) g, ChainTo Q A B s t (m.map fun a => (a.1 x, a.2 x)) := by
    intro x hx
    exact ⟨(hη _ ⟨by linarith [hx.1], by linarith [hx.2]⟩).sub hI h.neg hη0 le_rfl
        (by linarith [hx.1]) (by linarith [hx.1]) hx.2,
      hD.sub hI h.neg hη₀ (by linarith [hx.1]) (hx.2.trans_lt hgℓ) hℓ le_rfl, rfl⟩
  have hmc : ∀ a ∈ m, Continuous a.1 ∧ Continuous a.2 := by
    simp only [hm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨hcont, continuous_id⟩, continuous_const, continuous_const⟩
  have hl : s + δ ∈ Icc (s + δ) g := ⟨le_rfl, by linarith⟩
  have hr : g ∈ Icc (s + δ) g := ⟨by linarith, le_rfl⟩
  have hfam := h.midRel_of_family m hmc isPreconnected_Icc hval hl hr pre post hp hq
  have hfine : h.MidRel s t (m.map fun a => (a.1 g, a.2 g)) [(D', g), (D₀, t)] := by
    obtain ⟨hg1, hg2, -⟩ := hval g hr
    exact h.midRel_append (m₁ := [(apexAt η (AffineMap.lineMap A B ((s + g) / 2)), g)])
      (m₁' := [(D', g)]) (m₂ := [(D₀, t)]) (m₂' := [(D₀, t)]) ⟨hD', rfl⟩ ⟨hg2, rfl⟩
      (h.midRel_fineCell hF hg1 hD') (h.midRel_refl ⟨hg2, rfl⟩)
  have hclass' : TSameClass E W
      (chainLink Q i A B l (pre ++ (m.map (fun a => (a.1 (s + δ), a.2 (s + δ))) ++ post))) := by
    set W' := chainLink Q i A B l
      (pre ++ (m.map (fun a => (a.1 (s + δ), a.2 (s + δ))) ++ post)) with hW'
    have hW'c := chainTo_context hp (hval _ hl) hq
    have e1 : AffineMap.lineMap A B s + δ • (B - A) = (AffineMap.lineMap A B (s + δ) : R3) := by
      simp only [AffineMap.lineMap_apply_module]
      module
    have e2 : AffineMap.lineMap A B s + (δ / 2) • (B - A) =
        (AffineMap.lineMap A B ((s + (s + δ)) / 2) : R3) := by
      simp only [AffineMap.lineMap_apply_module]
      module
    have hrot' : Rot W' (Function.update W i (AffineMap.lineMap A B s ::
        (sliverAfter η δ (AffineMap.lineMap A B s) (B - A) ++ D₀ :: rest))) := by
      rw [hW', hW, chainLink, chainLink, Function.update_idem]
      refine rot_update Q i ?_
      have e : A :: (chainVerts A B (pre ++ (m.map (fun a => (a.1 (s + δ), a.2 (s + δ))) ++ post))
          ++ l) = head ++ (AffineMap.lineMap A B s ::
            apexAt η (AffineMap.lineMap A B ((s + (s + δ)) / 2)) ::
            AffineMap.lineMap A B (s + δ) :: D₀ :: AffineMap.lineMap A B t ::
            (chainVerts A B post ++ l)) := by
        have h3 : A :: (chainVerts A B
            (pre ++ (m.map (fun a => (a.1 (s + δ), a.2 (s + δ))) ++ post)) ++ l) =
            (A :: chainVerts A B pre) ++ (apexAt η (AffineMap.lineMap A B ((s + (s + δ)) / 2)) ::
              AffineMap.lineMap A B (s + δ) :: D₀ :: AffineMap.lineMap A B t ::
              (chainVerts A B post ++ l)) := by
          simp [hm, chainVerts_append, chainVerts_cons, List.append_assoc]
        rw [h3, hhead, List.append_assoc, List.singleton_append]
      rw [e, sliverAfter, e1, e2]
      refine List.isRotated_append.trans ?_
      simp [hrest, List.append_assoc, List.IsRotated.refl]
    obtain ⟨R₂, R₃, h2, h3, h23⟩ := hclass
    obtain ⟨R₃', h3', hr3⟩ := hrot'.symm.tResolves h3
    exact ⟨R₂, R₃', h2, h3', h.rel.trans h23
      (h.rel.rot (h3.braided (hrot'.admissible (h.admissible_chainLink hW'c).1)) hr3)⟩
  exact (hclass'.trans_of h.rel (h.unique_chainLink (chainTo_context hp (hval _ hl) hq))
    hfam).trans_of h.rel (h.unique_chainLink (chainTo_context hp (hval _ hr) hq))
    (hfine pre post hp hq)

/-- **Splitting a tooth before its level.** -/
theorem midRel_split_left {s g t η₀ ℓ : ℝ} (hη₀ : 0 < η₀)
    (hD : GoodTooth Q A B s t (apexAt η₀ (AffineMap.lineMap A B ℓ))) (hℓ : ℓ < t) (hgℓ : g < ℓ)
    (hF : FineCell Q A B s g) {D' : R3} (hD' : GoodTooth Q A B s g D') :
    h.MidRel s t [(apexAt η₀ (AffineMap.lineMap A B ℓ), t)]
      [(D', g), (apexAt η₀ (AffineMap.lineMap A B ℓ), t)] := by
  set D₀ := apexAt η₀ (AffineMap.lineMap A B ℓ) with hD₀
  rcases hD.nonneg.eq_or_lt with rfl | hs0
  · exact h.midRel_split_left_aux hη₀ hD hℓ hgℓ hF h.clear_lineMap_zero_one.1 hD'
  have hI := h.increment_pos
  intro pre post hp hq
  obtain ⟨a, pre', rfl⟩ : ∃ a pre', pre = pre' ++ [a] := by
    rcases List.eq_nil_or_concat pre with rfl | ⟨pre', a, h'⟩
    · exact absurd hp hs0.ne
    · exact ⟨a, pre', by simpa using h'⟩
  obtain ⟨w, hpre', hD₂, rfl⟩ := chainTo_append.1 hp
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (a.2 + g) / 2 := ⟨_, rfl⟩
  have hsg := hF.lt
  obtain ⟨η', hη', hstd⟩ := hF.exists_good (ℓ := μ) (by constructor <;> linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (GoodTooth.eventually h.admissible.embedded h.admissible.transverse h.mem_negEdges
      (s := fun _ : ℝ => w) (t := fun x => x) (D := fun _ => a.1) (x₀ := a.2) continuous_const
      continuous_id continuous_const hD₂)
  obtain ⟨s', hs's, hs'μ, hs'ε⟩ : ∃ s', a.2 < s' ∧ s' < μ ∧ s' < a.2 + ε := by
    obtain ⟨s', h1, h2⟩ := exists_between (lt_min (show a.2 < μ by linarith) (by linarith :
      a.2 < a.2 + ε))
    exact ⟨s', h1, h2.trans_le (min_le_left _ _), h2.trans_le (min_le_right _ _)⟩
  have hgood₂ : ∀ x ∈ Icc a.2 s', GoodTooth Q A B w x a.1 := fun x hx =>
    hball (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])
      hD₂.nonneg (by linarith [hF.le_one, hx.2])
  have hgood₁ : ∀ x ∈ Icc a.2 s', GoodTooth Q A B x t D₀ := fun x hx =>
    hD.sub hI h.neg hη₀ hx.1 (by linarith [hx.2]) hℓ le_rfl
  have hgood' : ∀ x ∈ Icc a.2 s',
      GoodTooth Q A B x g (apexAt η' (AffineMap.lineMap A B μ)) := fun x hx =>
    hstd.sub hI h.neg hη' hx.1 (by linarith [hx.2]) (by linarith) le_rfl
  have hl : a.2 ∈ Icc a.2 s' := ⟨le_rfl, hs's.le⟩
  have hr : s' ∈ Icc a.2 s' := ⟨hs's.le, le_rfl⟩
  have step₁ := h.midRel_of_family (s := w) (t := t)
    [((fun _ => a.1), fun x => x), ((fun _ => D₀), fun _ => t)]
    (by simp [continuous_id', continuous_const]) isPreconnected_Icc
    (fun x hx => ⟨hgood₂ x hx, hgood₁ x hx, rfl⟩) hl hr pre' post hpre' hq
  have step₂ := h.midRel_split_left_aux hη₀ (hgood₁ s' hr) hℓ hgℓ
    (hF.sub hI h.neg hs's.le (by linarith) le_rfl) (hF.clear s' ⟨hs's, by linarith⟩)
    (hgood' s' hr) (pre' ++ [(a.1, s')]) post
    (chainTo_append.2 ⟨w, hpre', hgood₂ s' hr, rfl⟩) hq
  have hgt : GoodTooth Q A B g t D₀ := hD.sub hI h.neg hη₀ hsg.le hgℓ hℓ le_rfl
  have step₃ := h.midRel_of_family (s := w) (t := t)
    [((fun _ => a.1), fun x => x), ((fun _ => apexAt η' (AffineMap.lineMap A B μ)), fun _ => g),
      ((fun _ => D₀), fun _ => t)]
    (by simp [continuous_id', continuous_const]) isPreconnected_Icc
    (fun x hx => ⟨hgood₂ x hx, hgood' x hx, hgt, rfl⟩) hr hl pre' post hpre' hq
  have step₄ := h.midRel_append (m₁ := [(apexAt η' (AffineMap.lineMap A B μ), g)])
    (m₁' := [(D', g)]) (m₂ := [(D₀, t)]) (m₂' := [(D₀, t)]) ⟨hD', rfl⟩ ⟨hgt, rfl⟩
    (h.midRel_fineCell hF hstd hD') (h.midRel_refl ⟨hgt, rfl⟩) (pre' ++ [a]) post hp hq
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_assoc, Prod.mk.eta] at step₁ step₂ step₃ step₄ ⊢
  have v₁ : ChainTo Q A B 0 1 (pre' ++ (a.1, s') :: (D₀, t) :: post) :=
    chainTo_append.2 ⟨w, hpre', hgood₂ s' hr, hgood₁ s' hr, hq⟩
  have v₂ : ChainTo Q A B 0 1
      (pre' ++ (a.1, s') :: (apexAt η' (AffineMap.lineMap A B μ), g) :: (D₀, t) :: post) :=
    chainTo_append.2 ⟨w, hpre', hgood₂ s' hr, hgood' s' hr, hgt, hq⟩
  have v₃ : ChainTo Q A B 0 1
      (pre' ++ a :: (apexAt η' (AffineMap.lineMap A B μ), g) :: (D₀, t) :: post) :=
    chainTo_append.2 ⟨w, hpre', hD₂, hstd, hgt, hq⟩
  exact ((step₁.trans_of h.rel (h.unique_chainLink v₁) step₂).trans_of h.rel
    (h.unique_chainLink v₂) step₃).trans_of h.rel (h.unique_chainLink v₃) step₄

end EdgeContext

end PolyLink
