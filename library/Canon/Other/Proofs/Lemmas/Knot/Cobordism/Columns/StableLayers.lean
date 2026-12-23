import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableMorse

/-!
# Layered Morse windows stay of their kind

Under a small shift and a small change of times the sheets of a layered window keep off the levels
between them, the pieces at the two times stay in their layers, the line between the two arcs of
a saddle still separates or is still crossed, and what projects injectively does so.

## Main statements

* `LinkCobordism.IsLayeredWindow.exists_stable`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology

namespace Canon.LinkCobordism

/-- Off the levels the layer is locally constant. -/
theorem eventually_layer_eq {ℓ : Finset ℝ} {z : ℝ} (hz : z ∉ ℓ) :
    ∀ᶠ y in 𝓝 z, layer ℓ y = layer ℓ z := by
  have key : ∀ x ∈ ℓ, ∀ᶠ y in 𝓝 z, (x < y ↔ x < z) := fun x hx => by
    rcases lt_or_gt_of_ne (show x ≠ z from fun e => hz (e ▸ hx)) with h | h
    · exact (lt_mem_nhds h).mono fun y hy => iff_of_true hy h
    · exact (gt_mem_nhds h).mono fun y hy => iff_of_false hy.not_gt h.not_gt
  exact ((eventually_all_finset ℓ).2 key).mono fun y hy =>
    congrArg Finset.card (Finset.filter_congr hy)

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b t : ℝ}
  {ℓ : Finset ℝ} {k : ℕ}

/-- Points near those of a path into an open set are in it. -/
private lemma eventually_near_mem {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContinuousOn γ (Icc 0 1)) {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, ‖y - γ s‖ ≤ μ → y ∈ U := by
  obtain ⟨μ₀, hμ₀, hsub⟩ := (isCompact_Icc.image_of_continuousOn hγ).exists_cthickening_subset_open
    hU (image_subset_iff.2 h)
  filter_upwards [Ioo_mem_nhdsGT hμ₀] with μ hμ s hs y hy
  exact hsub (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem γ hs)
    (by rw [dist_eq_norm]; linarith [hμ.2]))

/-- Points near a point off the levels are in its layer. -/
private lemma eventually_near_layer {z : EuclideanSpace ℝ (Fin 3)} (hz : z 2 ∉ ℓ) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ y, ‖y - z‖ ≤ μ → layer ℓ (y 2) = layer ℓ (z 2) := by
  obtain ⟨μ₀, hμ₀, hball⟩ := Metric.eventually_nhds_iff.1
    (((show Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 2 by fun_prop).tendsto z).eventually
      (eventually_layer_eq hz))
  filter_upwards [Ioo_mem_nhdsGT hμ₀] with μ hμ y hy
  exact hball (by rw [dist_eq_norm]; linarith [hμ.2])

/-- The first points of the pieces of a steady listing are in the piece of the window. -/
private lemma IsSteadyListing.notMem_levels {m : ℕ} {closed : Finset (Fin m)}
    {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)} (h : T.IsSteadyListing t centre radius closed γ)
    (ht : t ∈ Icc a b) (hℓ : ∀ q ∈ T.columnPiece centre radius a b, q.1 2 ∉ ℓ) (i : Fin m) :
    γ i 0 2 ∉ ℓ :=
  let ⟨h₁, h₂⟩ := h.1.cover.symm.subset (mem_iUnion.2 ⟨i, 0, left_mem_Icc.2 zero_le_one, rfl⟩)
  hℓ (γ i 0, t) ⟨h₁, h₂, ht⟩

section ends

variable (hw : T.IsWindow centre radius a b) (ht : t = a ∨ t = b)
  (hℓ : ∀ q ∈ T.columnPiece centre radius a b, q.1 2 ∉ ℓ)

include hw ht in
/-- A steady listing at an end of a window gives one near it. -/
private lemma IsSteadyListing.exists_moved {m : ℕ} {closed : Finset (Fin m)}
    {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)} (h : T.IsSteadyListing t centre radius closed γ)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ t', |t' - t| ≤ ε →
        (t ∈ ({0, 1} : Set ℝ) → t' = t) → ∃ γ', S.IsSteadyListing t' centre radius closed γ' ∧
          (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖γ' i s - γ i s‖ ≤ μ) ∧
          ∀ i, InjOn (fun s => (γ i s 0, γ i s 1)) (Icc 0 1) →
            (∀ s ∈ Icc (0 : ℝ) 1, T.HasNoVerticalTangent (γ i s, t)) →
            InjOn (fun s => (γ' i s 0, γ' i s 1)) (Icc 0 1) ∧
              ∀ s ∈ Icc (0 : ℝ) 1, S.HasNoVerticalTangent (γ' i s, t') := by
  have hmem : t ∈ Icc a b := by
    rcases ht with rfl | rfl
    exacts [left_mem_Icc.2 hw.lt.le, right_mem_Icc.2 hw.lt.le]
  refine h.exists_stable (hw.subset hmem) (fun p hp hpt => ?_)
    (fun p hp hpt hr v => hw.radialTime_eq_zero hp (hpt ▸ hmem) hr) hμ
  rcases ht with rfl | rfl
  exacts [hw.regular_start p hp hpt, hw.regular_end p hp hpt]

include hw ht hℓ in
/-- Separate layers stay. -/
private lemma HasSeparateLayers.exists_stable {n : ℕ}
    (h : T.HasSeparateLayers t centre radius n ℓ) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ t', |t' - t| ≤ ε →
        (t ∈ ({0, 1} : Set ℝ) → t' = t) → S.HasSeparateLayers t' centre radius n ℓ := by
  obtain ⟨m, closed, γ, hn, hγ, hmono⟩ := h
  have hmem : t ∈ Icc a b := by
    rcases ht with rfl | rfl
    exacts [left_mem_Icc.2 hw.lt.le, right_mem_Icc.2 hw.lt.le]
  obtain ⟨μ, hμ, hμ0⟩ := ((eventually_all.2 fun i =>
    eventually_near_layer (IsSteadyListing.notMem_levels hγ hmem hℓ i)).and
      self_mem_nhdsWithin).exists
  obtain ⟨ε, hε, h'⟩ := IsSteadyListing.exists_moved hw ht hγ hμ0
  refine ⟨ε, hε, fun w hw' S hS t' ht' hend => ?_⟩
  obtain ⟨γ', hγ', hclose, -⟩ := h' w hw' S hS t' ht' hend
  have hlayer : ∀ i, layer ℓ (γ' i 0 2) = layer ℓ (γ i 0 2) := fun i =>
    hμ i _ (hclose i 0 (left_mem_Icc.2 zero_le_one))
  exact ⟨m, closed, γ', hn, hγ', fun i j hij => by simpa [hlayer] using hmono hij⟩

include hw ht hℓ in
/-- A pair listing at an end gives one near it, moved by little. -/
private lemma IsPairListing.exists_stable {m : ℕ} {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    {i₀ i₁ : Fin m} (h : T.IsPairListing t centre radius ℓ k γ i₀ i₁) {μ : ℝ} (hμ : 0 < μ) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ t', |t' - t| ≤ ε →
        (t ∈ ({0, 1} : Set ℝ) → t' = t) →
        ∃ γ', S.IsPairListing t' centre radius ℓ k γ' i₀ i₁ ∧
          (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖γ' i s - γ i s‖ ≤ μ) ∧
          ∀ i, InjOn (fun s => (γ i s 0, γ i s 1)) (Icc 0 1) →
            (∀ s ∈ Icc (0 : ℝ) 1, T.HasNoVerticalTangent (γ i s, t)) →
            InjOn (fun s => (γ' i s 0, γ' i s 1)) (Icc 0 1) ∧
              ∀ s ∈ Icc (0 : ℝ) 1, S.HasNoVerticalTangent (γ' i s, t') := by
  have hmem : t ∈ Icc a b := by
    rcases ht with rfl | rfl
    exacts [left_mem_Icc.2 hw.lt.le, right_mem_Icc.2 hw.lt.le]
  obtain ⟨μ', hμ', hμ'0, hμ'μ⟩ := ((eventually_all.2 fun i =>
    eventually_near_layer (IsSteadyListing.notMem_levels h.steady hmem hℓ i)).and
      (Ioo_mem_nhdsGT hμ)).exists
  obtain ⟨ε, hε, h'⟩ := IsSteadyListing.exists_moved hw ht h.steady hμ'0
  refine ⟨ε, hε, fun w hw' S hS t' ht' hend => ?_⟩
  obtain ⟨γ', hγ', hclose, hinj⟩ := h' w hw' S hS t' ht' hend
  have hlayer : ∀ i, layer ℓ (γ' i 0 2) = layer ℓ (γ i 0 2) := fun i =>
    hμ' i _ (hclose i 0 (left_mem_Icc.2 zero_le_one))
  exact ⟨γ', ⟨hγ', h.ne, (hlayer i₀).trans h.layer_fst, (hlayer i₁).trans h.layer_snd,
    fun i j hij => by simpa [hlayer] using h.layer_lt i j hij⟩,
    fun i s hs => (hclose i s hs).trans hμ'μ.le, hinj⟩

end ends

/-- A layered window stays one under small shifts and small changes of its times. -/
theorem IsLayeredWindow.exists_stable (h : T.IsLayeredWindow centre radius a b) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ a' b', Icc a' b' ⊆ Icc 0 1 →
        |a' - a| ≤ ε → |b' - b| ≤ ε → (a = 0 → a' = 0) → (b = 1 → b' = 1) →
          S.IsLayeredWindow centre radius a' b' := by
  obtain ⟨ε₀, hε₀, hmorse⟩ := h.toIsMorseWindow.exists_stable_kind
  obtain ⟨ℓ, hℓ, hkind⟩ := h.exists_layers
  obtain ⟨p, hp, hnd, -, -⟩ := h.exists_critical
  have hsh : Continuous shadowPoint := by unfold shadowPoint; fun_prop
  set A : Set SpaceTime := {q | shadowPoint q ∈ roundDisc centre radius ∧ q.2 ∈ Icc a b}
  have hA : IsClosed A := (isClosed_le (by fun_prop [shadowPoint]) continuous_const).inter
    (isClosed_Icc.preimage continuous_snd)
  -- the levels stay free
  obtain ⟨ε₁, hε₁, hfree⟩ := T.exists_size_forall hA (P := fun w x => (x + w x).1 2 ∉ ℓ)
    fun δ w x q hw hδ hx hxq hq =>
      (((show Continuous fun y : SpaceTime => y.1 2 by fun_prop).tendsto q).comp
        (tendsto_add_shift hw hδ hxq)).eventually (ℓ.finite_toSet.isClosed.isOpen_compl.mem_nhds
          (hℓ q ⟨T.isCompact.isClosed.mem_of_tendsto hxq (.of_forall hx), hq⟩))
  -- carrying the facts about the points of the new window back
  have hback : ∀ {ε} {P : (SpaceTime → SpaceTime) → SpaceTime → Prop},
      (∀ w, IsSmallShift ε w → ∀ x ∈ T.carrier, (∃ y ∈ A, ‖x + w x - y‖ ≤ ε) → P w x) →
      ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ {a' b'}, |a' - a| ≤ ε → |b' - b| ≤ ε →
        ∀ q ∈ S.columnPiece centre radius a' b', ∃ x, x + w x = q ∧ P w x :=
    fun {ε P} hP w hw S hS {a' b'} ha hb q hq => by
      have hq1 := hq.1
      rw [hS] at hq1
      obtain ⟨x, hx, rfl⟩ := hq1
      obtain ⟨t, ht, hdist⟩ := exists_time h.lt.le ha hb hq.2.2
      exact ⟨x, rfl, hP w hw x hx ⟨((x + w x).1, t), ⟨hq.2.1, ht⟩, hdist⟩⟩
  have hends : ∀ {a' b' : ℝ}, (a = 0 → a' = 0) → (b = 1 → b' = 1) →
      (a ∈ ({0, 1} : Set ℝ) → a' = a) ∧ (b ∈ ({0, 1} : Set ℝ) → b' = b) := fun ha0 hb1 => by
    constructor
    · rintro (h' | h')
      · rw [h', ha0 h']
      · rw [mem_singleton_iff] at h'
        linarith [(h.subset (right_mem_Icc.2 h.lt.le)).2, h.lt]
    · rintro (h' | h')
      · linarith [(h.subset (left_mem_Icc.2 h.lt.le)).1, h.lt]
      · rw [mem_singleton_iff.1 h', hb1 h']
  -- the kind of the layers
  obtain ⟨ε₂, hε₂, hlayers⟩ : ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ a' b', |a' - a| ≤ ε → |b' - b| ≤ ε →
        (a ∈ ({0, 1} : Set ℝ) → a' = a) → (b ∈ ({0, 1} : Set ℝ) → b' = b) →
        IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
            S.HasSeparateLayers a' centre radius 0 ℓ ∧ S.HasSeparateLayers b' centre radius 1 ℓ ∨
          IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p ∧
            S.HasSeparateLayers a' centre radius 1 ℓ ∧ S.HasSeparateLayers b' centre radius 0 ℓ ∨
          ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
            ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p ∧
            S.HasPairLayers centre radius a' b' ℓ := by
    rcases hkind p hp hnd.1 with ⟨hk, da, db⟩ | ⟨hk, da, db⟩ | ⟨hk, hk', k, v, z, hrim, hpair⟩
    · obtain ⟨εa, hεa, ha⟩ := HasSeparateLayers.exists_stable h.toIsWindow (.inl rfl) hℓ da
      obtain ⟨εb, hεb, hb⟩ := HasSeparateLayers.exists_stable h.toIsWindow (.inr rfl) hℓ db
      exact ⟨min εa εb, lt_min hεa hεb, fun w hw S hS a' b' hda hdb hae hbe => .inl ⟨hk,
        ha w (hw.mono (min_le_left _ _)) S hS a' (hda.trans (min_le_left _ _)) hae,
        hb w (hw.mono (min_le_right _ _)) S hS b' (hdb.trans (min_le_right _ _)) hbe⟩⟩
    · obtain ⟨εa, hεa, ha⟩ := HasSeparateLayers.exists_stable h.toIsWindow (.inl rfl) hℓ da
      obtain ⟨εb, hεb, hb⟩ := HasSeparateLayers.exists_stable h.toIsWindow (.inr rfl) hℓ db
      exact ⟨min εa εb, lt_min hεa hεb, fun w hw S hS a' b' hda hdb hae hbe => .inr (.inl ⟨hk,
        ha w (hw.mono (min_le_left _ _)) S hS a' (hda.trans (min_le_left _ _)) hae,
        hb w (hw.mono (min_le_right _ _)) S hS b' (hdb.trans (min_le_right _ _)) hbe⟩)⟩
    obtain ⟨τ, τ', hτ, ⟨m, γ, i₀, i₁, hA₁, hpos, hneg⟩, m', γ₂, j₀, j₁, hB, hcross⟩ := hpair
    have hτe : (τ = a ∨ τ = b) ∧ (τ' = a ∨ τ' = b) := by
      rcases hτ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    -- the rim in the layer keeps off the line
    obtain ⟨εr, hεr, hoff⟩ := T.exists_size_forall hA (P := fun w x =>
      ((x + w x).1 0 - centre.1) ^ 2 + ((x + w x).1 1 - centre.2) ^ 2 = radius ^ 2 →
        layer ℓ ((x + w x).1 2) = k → v (shadowPoint (x + w x)) ≠ z)
      fun δ w x q hw hδ hx hxq hq => by
        have hqp : q ∈ T.columnPiece centre radius a b :=
          ⟨T.isCompact.isClosed.mem_of_tendsto hxq (.of_forall hx), hq⟩
        have hlim := tendsto_add_shift hw hδ hxq
        by_cases hr : (q.1 0 - centre.1) ^ 2 + (q.1 1 - centre.2) ^ 2 = radius ^ 2
        · by_cases hk : layer ℓ (q.1 2) = k
          · exact (((v.continuous.comp hsh).tendsto q).comp hlim |>.eventually
              (isOpen_ne.mem_nhds (hrim q hqp hr hk))).mono fun _ h _ _ => h
          · exact ((((show Continuous fun y : SpaceTime => y.1 2 by fun_prop).tendsto q).comp
              hlim).eventually (eventually_layer_eq (hℓ q hqp))).mono
              fun m hm _ hk' => absurd (hm.symm.trans hk') hk
        · exact ((((show Continuous fun y : SpaceTime =>
              (y.1 0 - centre.1) ^ 2 + (y.1 1 - centre.2) ^ 2 by fun_prop).tendsto q).comp
            hlim).eventually (isOpen_ne.mem_nhds hr)).mono fun _ h h' => absurd h' h
    have hv : Continuous fun y : EuclideanSpace ℝ (Fin 3) => v (y 0, y 1) :=
      v.continuous.comp (by fun_prop)
    obtain ⟨μ₁, ⟨hμpos, hμneg⟩, hμ₁⟩ := (((eventually_near_mem (hA₁.steady.1.continuousOn i₀)
      (isOpen_lt continuous_const hv) hpos).and (eventually_near_mem
        (hA₁.steady.1.continuousOn i₁) (isOpen_lt hv continuous_const) hneg)).and
      self_mem_nhdsWithin).exists
    obtain ⟨μ₂, hμsign, hμ₂⟩ := ((eventually_all.2 fun i => show ∀ᶠ μ in 𝓝[>] (0 : ℝ),
        (i = j₀ ∨ i = j₁) → ∀ y y', ‖y - γ₂ i 0‖ ≤ μ → ‖y' - γ₂ i 1‖ ≤ μ →
          (v (y 0, y 1) - z) * (v (y' 0, y' 1) - z) < 0 by
        by_cases hi : i = j₀ ∨ i = j₁
        · obtain ⟨μ₀, hμ₀, hball⟩ := Metric.eventually_nhds_iff.1 ((((hv.comp continuous_fst).sub
            continuous_const).mul ((hv.comp continuous_snd).sub continuous_const)).tendsto
              (γ₂ i 0, γ₂ i 1) |>.eventually (gt_mem_nhds (hcross i hi).2.2))
          filter_upwards [Ioo_mem_nhdsGT hμ₀] with μ hμ _ y y' hy hy'
          exact hball (y := (y, y')) (by
            rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
            exact max_lt (by linarith [hμ.2]) (by linarith [hμ.2]))
        · exact .of_forall fun _ h => absurd h hi).and self_mem_nhdsWithin).exists
    obtain ⟨εA, hεA, hA'⟩ := IsPairListing.exists_stable h.toIsWindow hτe.1 hℓ hA₁ hμ₁
    obtain ⟨εB, hεB, hB'⟩ := IsPairListing.exists_stable h.toIsWindow hτe.2 hℓ hB hμ₂
    refine ⟨min εr (min εA εB), lt_min hεr (lt_min hεA hεB),
      fun w hw S hS a' b' hda hdb hae hbe => .inr (.inr ⟨hk, hk', k, v, z, fun q hq => ?_, ?_⟩)⟩
    · obtain ⟨x, rfl, hx⟩ := hback hoff w (hw.mono (min_le_left _ _)) S hS
        (hda.trans (min_le_left _ _)) (hdb.trans (min_le_left _ _)) q hq
      exact hx
    have hwA := hw.mono ((min_le_right εr _).trans (min_le_left _ _))
    have hwB := hw.mono ((min_le_right εr _).trans (min_le_right _ _))
    obtain ⟨t, t', htt, hat, hte, hat', hte'⟩ : ∃ t t', (t = a' ∧ t' = b' ∨ t = b' ∧ t' = a') ∧
        |t - τ| ≤ min εr (min εA εB) ∧ (τ ∈ ({0, 1} : Set ℝ) → t = τ) ∧
        |t' - τ'| ≤ min εr (min εA εB) ∧ (τ' ∈ ({0, 1} : Set ℝ) → t' = τ') := by
      rcases hτ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨a', b', .inl ⟨rfl, rfl⟩, hda, hae, hdb, hbe⟩,
        ⟨b', a', .inr ⟨rfl, rfl⟩, hdb, hbe, hda, hae⟩]
    obtain ⟨δ, hδ, hδclose, -⟩ := hA' w hwA S hS t
      (hat.trans ((min_le_right _ _).trans (min_le_left _ _))) hte
    obtain ⟨δ', hδ', hδclose', hinj'⟩ := hB' w hwB S hS t'
      (hat'.trans ((min_le_right _ _).trans (min_le_right _ _))) hte'
    refine ⟨t, t', htt, ⟨m, δ, i₀, i₁, hδ, fun s hs => hμpos s hs _ (hδclose i₀ s hs),
      fun s hs => hμneg s hs _ (hδclose i₁ s hs)⟩, m', δ', j₀, j₁, hδ', fun i hi => ?_⟩
    obtain ⟨hi₁, hi₂⟩ := hinj' i (hcross i hi).1 (hcross i hi).2.1
    exact ⟨hi₁, hi₂, hμsign i hi _ _ (hδclose' i 0 (left_mem_Icc.2 zero_le_one))
      (hδclose' i 1 (right_mem_Icc.2 zero_le_one))⟩
  refine ⟨min ε₀ (min ε₁ ε₂), lt_min hε₀ (lt_min hε₁ hε₂),
    fun w hw S hS a' b' hsub ha hb ha0 hb1 => ?_⟩
  simp only [le_min_iff] at ha hb
  obtain ⟨hM, hmm⟩ := hmorse w (hw.mono (min_le_left _ _)) S hS a' b' hsub ha.1 hb.1 ha0 hb1
  refine ⟨hM, ℓ, fun q hq => ?_, fun q hq hqc => ?_⟩
  · obtain ⟨x, rfl, hx⟩ := hback hfree w (hw.mono ((min_le_right _ _).trans (min_le_left _ _)))
      S hS ha.2.1 hb.2.1 q hq
    exact hx
  · obtain ⟨hmin, hmax⟩ := hmm p hp hnd.1 q hq hqc
    rw [hmin, hmax]
    exact hlayers w (hw.mono ((min_le_right _ _).trans (min_le_right _ _))) S hS a' b'
      ha.2.2 hb.2.2 (hends ha0 hb1).1 (hends ha0 hb1).2

end Canon.LinkCobordism

end
