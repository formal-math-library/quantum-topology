import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.PieceFamily
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.RimInjective

/-!
# The sheets over the place of a special point

Over the place of a point of the surface the other points at its time, if they are finitely many
and regular, carry one short branch and one piece each, at heights apart from one another; a
sheet through the point itself that is injectively projected completes them to a steady listing
in the order of their layers between levels just above the sheets.

## Main results

* `LinkCobordism.exists_regularSheets`;
* `LinkCobordism.exists_steadyListing_of_sheet`.
-/

noncomputable section

open Set Filter Topology Function

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁) {x : ℝ × ℝ} {t : ℝ}

/-- Finitely many regular points over a place, where stopping projected slices turn back, have
neighbourhoods with a branch and, over small discs at nearby times, a piece each. -/
theorem exists_regularSheets {O : Type*} [Fintype O] (q : O → SpaceTime)
    (hq : ∀ i, q i ∈ T.fibre x t)
    (hreg : ∀ i, ¬ T.IsCriticalPoint (q i))
    (hcusp : ∀ p c, T.IsLevelCurveAt p 2 c → shadowPoint (deriv c 0) = 0 →
      shadowPoint (iteratedDeriv 2 c 0) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : O → Set SpaceTime) (B : O → T.Branch x t), (∀ i, U i ∈ 𝓝 (q i)) ∧
      (∀ i, ∀ s ∈ Icc (-(B i).width) (B i).width, |(B i).curve s 2 - (q i).1 2| < ε) ∧
      (∀ i, ∀ y ∈ U i, y ∈ T.carrier → y.2 = t →
        ∃ s ∈ Icc (-(B i).width) (B i).width, (B i).curve s = y.1) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] t, ∃ γ : O → ℝ → EuclideanSpace ℝ (Fin 3),
        (∀ i, ∀ y, (y, τ) ∈ T.carrier → (y, τ) ∈ U i → (y 0, y 1) ∈ roundDisc x r →
          y ∈ γ i '' Icc 0 1) ∧
        ∀ i, ContinuousOn (γ i) (Icc 0 1) ∧ InjOn (γ i) (Icc 0 1) ∧
          (∀ s ∈ ({0, 1} : Set ℝ), (γ i s 0 - x.1) ^ 2 + (γ i s 1 - x.2) ^ 2 = r ^ 2) ∧
          ((InjOn (fun s => (γ i s 0, γ i s 1)) (Icc 0 1) ∧
              ∀ s ∈ Icc (0 : ℝ) 1, T.HasNoVerticalTangent (γ i s, τ)) ∨
            (StrictMonoOn (fun s => γ i s 2) (Icc 0 1) ∨
                StrictAntiOn (fun s => γ i s 2) (Icc 0 1)) ∧
              ∀ s ∈ Icc (0 : ℝ) 1, T.HasNoLevelTangent (γ i s, τ)) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, (γ i s, τ) ∈ T.carrier ∧ (γ i s 0, γ i s 1) ∈ roundDisc x r ∧
            |γ i s 2 - (q i).1 2| < ε ∧ ¬ T.IsCriticalPoint (γ i s, τ) := by
  have hqt : ∀ i, (q i).2 = t := fun i => (hq i).2.1
  have hqx : ∀ i, shadowPoint (q i) = x := fun i => (hq i).2.2
  choose B hB hBcov using fun i => T.exists_branch (hq i).1 (hreg i)
    (hcusp (q i)) (hqt i) (hqx i) hε
  choose U hU hiso hpiece using fun i => T.exists_regularPiece (hq i).1
    (hreg i) (hcusp (q i)) hε
  refine ⟨fun i => U i ∩ {y | y ∈ T.carrier → y.2 = t →
      ∃ s ∈ Icc (-(B i).width) (B i).width, (B i).curve s = y.1}, B,
    fun i => inter_mem (hU i) (eventually_nhdsWithin_iff.1 (hBcov i)), hB,
    fun i y hy => hy.2, ?_⟩
  filter_upwards [eventually_all.2 hpiece] with r hr
  filter_upwards [eventually_all.2 fun i => hqt i ▸ hr i] with τ hτ
  choose γ hc hi hset hrim hself hall using hτ
  refine ⟨γ, fun i y hy hyU hd => (hset i).subset ⟨hy, hyU.1, by rw [hqx i]; exact hd⟩, fun i => ?_⟩
  obtain ⟨h₀, h₁⟩ := Prod.ext_iff.1 (hqx i)
  refine ⟨hc i, hi i, fun s hs => ?_, hself i, fun s hs => ?_⟩
  · simp only [shadowPoint] at h₀ h₁
    simpa [h₀, h₁] using hrim i s hs
  · obtain ⟨hm, -, hd⟩ := (hset i).superset (mem_image_of_mem _ hs)
    exact ⟨hm, hqx i ▸ hd, (hall i s hs).1, (hall i s hs).2.1⟩

variable {T}

/-- A sheet through a point, jointly injectively projected, and pieces of other sheets at heights
apart make a steady listing in the order of their layers between levels just above each sheet. -/
theorem exists_steadyListing_of_sheet {τ r ε z : ℝ} {ι O : Type*} [Fintype ι] [Fintype O]
    (closed : Finset ι) (γ : ι → ℝ → EuclideanSpace ℝ (Fin 3))
    (δ : O → ℝ → EuclideanSpace ℝ (Fin 3)) (level : O → ℝ)
    (hlevel : ∀ i, 2 * ε < |z - level i|) (hgap : ∀ i j, i ≠ j → 2 * ε < |level i - level j|)
    (hcover : ∀ y, (y, τ) ∈ T.carrier → (y 0, y 1) ∈ roundDisc x r →
      (∃ i, y ∈ γ i '' Icc 0 1) ∨ ∃ i, y ∈ δ i '' Icc 0 1)
    (hcont : ∀ i, ContinuousOn (γ i) (Icc 0 1))
    (hclosed : ∀ i ∈ closed, γ i 0 = γ i 1)
    (hrim : ∀ i ∉ closed, ∀ s ∈ ({0, 1} : Set ℝ),
      (γ i s 0 - x.1) ^ 2 + (γ i s 1 - x.2) ^ 2 = r ^ 2)
    (hjoint : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      (γ i s 0, γ i s 1) = (γ j u 0, γ j u 1) →
        i = j ∧ (i ∈ closed → s ∈ Ico (0 : ℝ) 1 → u ∈ Ico (0 : ℝ) 1 → s = u) ∧
          (i ∉ closed → s = u))
    (hpoint : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (γ i s, τ) ∈ T.carrier ∧
      (γ i s 0, γ i s 1) ∈ roundDisc x r ∧ |γ i s 2 - z| < ε ∧
        T.HasNoVerticalTangent (γ i s, τ))
    (hδ : ∀ i, ContinuousOn (δ i) (Icc 0 1) ∧ InjOn (δ i) (Icc 0 1) ∧
      (∀ s ∈ ({0, 1} : Set ℝ), (δ i s 0 - x.1) ^ 2 + (δ i s 1 - x.2) ^ 2 = r ^ 2) ∧
      ((InjOn (fun s => (δ i s 0, δ i s 1)) (Icc 0 1) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, T.HasNoVerticalTangent (δ i s, τ)) ∨
        (StrictMonoOn (fun s => δ i s 2) (Icc 0 1) ∨ StrictAntiOn (fun s => δ i s 2) (Icc 0 1)) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, T.HasNoLevelTangent (δ i s, τ)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (δ i s, τ) ∈ T.carrier ∧ (δ i s 0, δ i s 1) ∈ roundDisc x r ∧
        |δ i s 2 - level i| < ε ∧ ¬ T.IsCriticalPoint (δ i s, τ)) :
    let ℓ := insert (z + ε) (Finset.univ.image fun i => level i + ε)
    ∃ (m : ℕ) (closed' : Finset (Fin m)) (f : Fin m ≃ ι ⊕ O) (R : Fin m → ℝ → ℝ),
      closed'.card = closed.card ∧
      T.IsSteadyListing τ x r closed' (fun j s => Sum.elim γ δ (f j) (R j s)) ∧
      (∀ j, R j = id ∨ R j = fun s => 1 - s) ∧
      (∀ j b, f j = .inl b →
        LinkCobordism.layer ℓ (Sum.elim γ δ (f j) (R j 0) 2) = LinkCobordism.layer ℓ z) ∧
      ∀ j l, j < l → LinkCobordism.layer ℓ (Sum.elim γ δ (f j) (R j 0) 2) <
          LinkCobordism.layer ℓ (Sum.elim γ δ (f l) (R l 0) 2) ∨
        ∃ b b', f j = .inl b ∧ f l = .inl b' := by
  classical
  intro ℓ
  have key := exists_steadyListing_of_pieces (T := T) (t := τ) (centre := x)
    (radius := r) (closed.map Embedding.inl) (Sum.elim γ δ) (Sum.elim (fun _ => z) level)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨e, f, hlist, hmono, hid⟩ := key
    set lev : ι ⊕ O → ℝ := Sum.elim (fun _ => z) level with hlev
    have h0 : ∀ k, f (e k) 0 ∈ Icc (0 : ℝ) 1 := fun k => by
      rcases hid (e k) with h | h <;> rw [h] <;> constructor <;> norm_num
    have hheight : ∀ (w : ι ⊕ O), ∀ s ∈ Icc (0 : ℝ) 1, |Sum.elim γ δ w s 2 - lev w| < ε := by
      rintro (i | i) s hs
      exacts [(hpoint i s hs).2.2.1, ((hδ i).2.2.2.2 s hs).2.2.1]
    have hlevels : ∀ y ∈ ℓ, ∃ l, y = l + ε ∧ (l = z ∨ ∃ i, l = level i) := fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨z, rfl, .inl rfl⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        exact ⟨level i, rfl, .inr ⟨i, rfl⟩⟩
    -- near a level the levels below are the same
    have hlayer : ∀ (w : ι ⊕ O) (h : ℝ), |h - lev w| < ε →
        LinkCobordism.layer ℓ h = LinkCobordism.layer ℓ (lev w) := fun w h hh => by
      refine congrArg Finset.card (Finset.filter_congr fun y hy => ?_)
      obtain ⟨l, rfl, hl⟩ := hlevels y hy
      have hh' := abs_lt.1 hh
      have hε : 0 < ε := (abs_nonneg _).trans_lt hh
      have key : l = lev w ∨ 2 * ε < |lev w - l| := by
        rcases w with i | i <;> rcases hl with rfl | ⟨j, rfl⟩ <;> simp only [hlev, Sum.elim_inl,
          Sum.elim_inr, true_or]
        · exact .inr (hlevel j)
        · exact .inr (by rw [abs_sub_comm]; exact hlevel i)
        · by_cases hij : i = j
          · exact .inl (by rw [hij])
          · exact .inr (hgap i j hij)
      rcases key with rfl | hk
      · exact iff_of_false (by linarith) (by linarith)
      rcases lt_abs.1 hk with g | g
      · exact iff_of_true (by linarith) (by linarith)
      · exact iff_of_false (by linarith) (by linarith)
    have hlt : ∀ w w', lev w < lev w' →
        LinkCobordism.layer ℓ (lev w) < LinkCobordism.layer ℓ (lev w') := fun w w' h => by
      have hε : 0 < ε := (abs_nonneg _).trans_lt (hheight w 0 ⟨le_rfl, zero_le_one⟩)
      refine layer_lt_layer (y := lev w + ε) ?_ (by linarith) ?_
      · rcases w with i | i
        exacts [Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)]
      have key : 2 * ε < |lev w' - lev w| := by
        rcases w with i | i <;> rcases w' with j | j <;>
          simp only [hlev, Sum.elim_inl, Sum.elim_inr] at h ⊢
        · exact absurd h (lt_irrefl _)
        · rw [abs_sub_comm]; exact hlevel j
        · exact hlevel i
        · exact hgap j i fun e => h.ne (by rw [e])
      rw [abs_of_pos (sub_pos.2 h)] at key
      linarith
    refine ⟨_, _, e, fun j => f (e j), by simp, hlist, fun j => hid _, fun j b hb => ?_,
      fun j l hjl => ?_⟩
    · rw [hlayer (e j) _ (hheight _ _ (h0 j))]
      simp only [hb, hlev, Sum.elim_inl]
    · rw [hlayer (e j) _ (hheight _ _ (h0 j)), hlayer (e l) _ (hheight _ _ (h0 l))]
      rcases (show lev (e j) ≤ lev (e l) from hmono hjl.le).lt_or_eq with h | h
      · exact .inl (hlt _ _ h)
      refine .inr ?_
      have hne : e j ≠ e l := fun he => hjl.ne (e.injective he)
      have hε : 0 < ε := (abs_nonneg _).trans_lt (hheight (e j) 0 ⟨le_rfl, zero_le_one⟩)
      rcases hj : e j with i | i <;> rcases hl : e l with i' | i' <;>
        simp only [hj, hl, hlev, Sum.elim_inl, Sum.elim_inr] at h hne
      · exact ⟨i, i', rfl, rfl⟩
      · exact absurd (hlevel i') (by rw [h, sub_self, abs_zero]; linarith)
      · exact absurd (hlevel i) (by rw [h, sub_self, abs_zero]; linarith)
      · exact absurd (hgap i i' fun e => hne (by rw [e])) (by rw [h, sub_self, abs_zero]; linarith)
  · rintro (i | i)
    exacts [hcont i, (hδ i).1]
  · refine Set.ext fun y => ⟨fun ⟨hy, hd⟩ => ?_, fun hy => ?_⟩
    · rcases hcover y hy hd with ⟨i, hi⟩ | ⟨i, hi⟩
      exacts [mem_iUnion.2 ⟨.inl i, hi⟩, mem_iUnion.2 ⟨.inr i, hi⟩]
    · obtain ⟨i | i, s, hs, rfl⟩ := mem_iUnion.1 hy
      exacts [⟨(hpoint i s hs).1, (hpoint i s hs).2.1⟩,
        ⟨((hδ i).2.2.2.2 s hs).1, ((hδ i).2.2.2.2 s hs).2.1⟩]
  · rintro (i | i) hi
    · exact fun a ha b hb h => (hjoint i i a ha b hb (by simp only [Sum.elim_inl] at h; rw [h])).2.2
        fun hc => hi (Finset.mem_map_of_mem _ hc)
    · exact (hδ i).2.1
  · rintro (i | i) hi
    · have hc : i ∈ closed := by simpa using hi
      exact ⟨⟨hclosed i hc, fun a ha b hb h => (hjoint i i a (Ico_subset_Icc_self ha) b
        (Ico_subset_Icc_self hb) h).2.1 hc ha hb⟩, fun s hs => (hpoint i s hs).2.2.2⟩
    · simp at hi
  · rintro (i | i) hi
    exacts [hrim i fun hc => hi (Finset.mem_map_of_mem _ hc), (hδ i).2.2.1]
  · rintro (i | i) hi
    · exact .inl ⟨fun a ha b hb h => (hjoint i i a ha b hb h).2.2
        fun hc => hi (Finset.mem_map_of_mem _ hc), fun s hs => (hpoint i s hs).2.2.2⟩
    · exact (hδ i).2.2.2.1
  · rintro (i | i) (j | j) hne s hs u hu h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h ⊢
    · exact absurd (congrArg Sum.inl (hjoint i j s hs u hu h).1) hne
    · have h₁ := abs_lt.1 (hpoint i s hs).2.2.1
      have h₂ := abs_lt.1 ((hδ j).2.2.2.2 u hu).2.2.1
      rcases lt_abs.1 (hlevel j) with g | g
      exacts [.inr ⟨by linarith, by linarith⟩, .inl ⟨by linarith, by linarith⟩]
    · have h₁ := abs_lt.1 ((hδ i).2.2.2.2 s hs).2.2.1
      have h₂ := abs_lt.1 (hpoint j u hu).2.2.1
      rcases lt_abs.1 (hlevel i) with g | g
      exacts [.inl ⟨by linarith, by linarith⟩, .inr ⟨by linarith, by linarith⟩]
    · have h₁ := abs_lt.1 ((hδ i).2.2.2.2 s hs).2.2.1
      have h₂ := abs_lt.1 ((hδ j).2.2.2.2 u hu).2.2.1
      rcases lt_abs.1 (hgap i j fun e => hne (congrArg Sum.inr e)) with g | g
      exacts [.inr ⟨by linarith, by linarith⟩, .inl ⟨by linarith, by linarith⟩]

end Canon.LinkCobordism
