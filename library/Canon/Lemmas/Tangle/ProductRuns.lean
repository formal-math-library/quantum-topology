/-
Runs and closed components of the product of two tangles.
-/
import Canon.Lemmas.Tangle.Runs
import Canon.Lemmas.Tangle.ProductGeneric

/-!
# Runs of a product

The runs of the two factors of a product are runs of the product that do not meet the line along
which the factors are joined, and the closed components of the product that meet neither a
crossing nor this line are the closed components of the factors without crossings.

## Main statements

* `TangleB.IsProduct.runs_lower`, `TangleB.IsProduct.runs_upper`.
* `TangleB.IsProduct.natCard_free_circles`.
-/

open Set

namespace TangleB

variable {k l k₁ l₁ k₂ l₂ : ℕ} {T : TangleB k l} {T₁ : TangleB k₁ l₁} {T₂ : TangleB k₂ l₂}
  {p q : ℝ × ℝ × ℝ}

/-- The projection is additive. -/
theorem proj_add (u v : ℝ × ℝ × ℝ) : proj (u + v) = proj u + proj v :=
  rfl

/-- The oriented image of the lower factor lies in that of the product. -/
theorem IsProduct.orientedCarrier_lower (h : IsProduct T₂ T₁ T) :
    ∀ e ∈ T₁.orientedCarrier, (e.1 + 0, e.2) ∈ T.orientedCarrier := fun e he => by
  rw [add_zero]
  exact h.mem_orientedCarrier_iff.2 (Or.inl he)

/-- The raised oriented image of the upper factor lies in that of the product. -/
theorem IsProduct.orientedCarrier_upper (h : IsProduct T₂ T₁ T) :
    ∀ e ∈ T₂.orientedCarrier, (e.1 + (0, 0, T₁.height), e.2) ∈ T.orientedCarrier := fun e he => by
  refine h.mem_orientedCarrier_iff.2 (Or.inr ?_)
  rwa [add_sub_cancel_right]

/-- A point of the lower factor below the line of the join lies over a crossing of the product
only if it lies over one of the lower factor. -/
theorem IsProduct.proj_mem_crossings_lower (h : IsProduct T₂ T₁ T) {e : ℝ × ℝ × ℝ}
    (he : e.2.2 < T₁.height) (hc : proj e ∈ T.crossings) : proj e ∈ T₁.crossings := by
  rw [h.crossings_eq] at hc
  refine hc.resolve_right ?_
  rintro ⟨y, ⟨a, ha, b, -, -, rfl, -⟩, hy⟩
  have h1 : a.2.2 + T₁.height = e.2.2 := congrArg Prod.snd hy
  linarith [(T₂.snd_snd_mem_Icc_of_mem_carrier ha).1]

/-- A point of the upper factor above the line of the join lies over a crossing of the product
only if it lies over one of the upper factor. -/
theorem IsProduct.proj_mem_crossings_upper (h : IsProduct T₂ T₁ T) {e : ℝ × ℝ × ℝ}
    (he : 0 < e.2.2) (hc : proj (e + (0, 0, T₁.height)) ∈ T.crossings) :
    proj e ∈ T₂.crossings := by
  rw [h.crossings_eq] at hc
  rcases hc with ⟨a, ha, b, -, -, hy, -⟩ | ⟨y, hy, hye⟩
  · have h1 : a.2.2 = e.2.2 + T₁.height := congrArg Prod.snd hy
    linarith [(T₁.snd_snd_mem_Icc_of_mem_carrier ha).2]
  · rw [proj_add_height] at hye
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hye
    have e' : y = proj e := Prod.ext h1 (add_right_cancel (b := T₁.height) h2)
    rwa [e'] at hy

/-- The runs of the lower factor are runs of the product that avoid the line of the join. -/
theorem IsProduct.runs_lower (h : IsProduct T₂ T₁ T) (hr : T₁.Runs T₁.crossings p q) :
    T.Runs (T.crossings ∪ {c | c.2 = T₁.height}) p q := by
  have := hr.map (Z' := T.crossings ∪ {c : ℝ × ℝ | c.2 = T₁.height}) h.orientedCarrier_lower
    fun e _ hbox hmem => by
      rw [add_zero] at hmem
      rcases hmem with hc | hc
      · exact h.proj_mem_crossings_lower hbox.2.2.2.2.2 hc
      · exact absurd hc hbox.2.2.2.2.2.ne
  rwa [add_zero, add_zero] at this

/-- The runs of the upper factor, raised, are runs of the product that avoid the line of the
join. -/
theorem IsProduct.runs_upper (h : IsProduct T₂ T₁ T) (hr : T₂.Runs T₂.crossings p q) :
    T.Runs (T.crossings ∪ {c | c.2 = T₁.height}) (p + (0, 0, T₁.height))
      (q + (0, 0, T₁.height)) := by
  refine hr.map h.orientedCarrier_upper fun e _ hbox hmem => ?_
  rcases hmem with hc | hc
  · exact h.proj_mem_crossings_upper hbox.2.2.2.2.1 hc
  · exact absurd (show e.2.2 + T₁.height = T₁.height from hc)
      (by linarith [hbox.2.2.2.2.1])

/-- The translate of a closed component of `T₁` in `T` is a closed component of `T`, over the
same part of the plane. -/
theorem exists_circle_translate {w : ℝ × ℝ × ℝ}
    (hw : ∀ e ∈ T₁.orientedCarrier, (e.1 + w, e.2) ∈ T.orientedCarrier) (i : Fin l₁) :
    ∃ j, (∀ t, ∃ t', T.circle j t' = T₁.circle i t + w) ∧
      ∀ t', ∃ t, proj (T.circle j t') = proj (T₁.circle i t + w) := by
  have hloop : T₁.Runs (range fun t => proj (T₁.circle i t))ᶜ (T₁.circle i 0) (T₁.circle i 0) :=
    T₁.runs_circle i 0 fun θ _ h => h ⟨_, rfl⟩
  obtain ⟨j, ⟨t₀, ht₀⟩, hj⟩ :=
    (hloop.map (Z' := (range fun t => proj (T₁.circle i t + w))ᶜ) hw
      fun e _ _ hmem ⟨t, ht⟩ => hmem ⟨t, by
        show proj (T₁.circle i t + w) = proj (e + w)
        rw [proj_add, proj_add]
        exact congrArg (· + proj w) ht⟩).exists_circle
  refine ⟨j, fun t => ?_, fun t' => ?_⟩
  · rcases (Int.fract_nonneg t).eq_or_lt with h0 | h0
    · refine ⟨t₀, ht₀.trans (congrArg (· + w) ?_)⟩
      exact T₁.curve_eq_of_sameParam (x := Sum.inr i) ⟨-⌊t⌋, by
        rw [Int.fract] at h0
        push_cast
        linarith⟩
    · have hrun : T₁.Runs ∅ (T₁.circle i 0) (T₁.circle i t) :=
        ⟨Sum.inr i, 0, mem_univ _, Int.fract t, h0, mem_univ _, rfl,
          T₁.curve_eq_of_sameParam (x := Sum.inr i) ⟨-⌊t⌋, by
            rw [Int.fract]
            push_cast
            ring⟩, fun _ _ => id⟩
      exact (hrun.map (Z' := ∅) hw fun e _ _ h => h).exists_circle_eq ht₀
  · by_cases hmem : proj (T.circle j t') ∈ range fun t => proj (T₁.circle i t + w)
    · obtain ⟨t, ht⟩ := hmem
      exact ⟨t, ht.symm⟩
    · exact ⟨0, congrArg proj (hj t' hmem)⟩

/-- A closed component of `T` through a translate of a point of `T₁` contains the translate of a
closed component of `T₁`, unless it contains that of an end point. -/
theorem exists_circle_of_translate {w : ℝ × ℝ × ℝ}
    (hw : ∀ e ∈ T₁.orientedCarrier, (e.1 + w, e.2) ∈ T.orientedCarrier) {j : Fin l}
    (hend : ∀ e t, T.circle j t ≠ T₁.endPoint e + w) {e : ℝ × ℝ × ℝ} (he : e ∈ T₁.carrier) {t : ℝ}
    (ht : T.circle j t = e + w) :
    ∃ i, ∀ t₁, ∃ t', T.circle j t' = T₁.circle i t₁ + w := by
  rcases he with he | he
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 he
    rcases hs.2.eq_or_lt with rfl | hs1
    · exact absurd ht (hend (i, true) t)
    · have hrun : T₁.Runs ∅ (T₁.arc i s) (T₁.arc i 1) :=
        ⟨Sum.inl i, s, hs, 1 - s, by linarith, by
          rw [add_sub_cancel]
          exact ⟨zero_le_one, le_rfl⟩, rfl, by rw [add_sub_cancel]; rfl, fun _ _ => id⟩
      obtain ⟨t', ht'⟩ := (hrun.map (Z' := ∅) hw fun _ _ _ h => h).exists_circle_eq ht
      exact absurd ht' (hend (i, true) t')
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 he
    obtain ⟨j', hj', -⟩ := exists_circle_translate hw i
    obtain ⟨t'', ht''⟩ := hj' s
    obtain ⟨rfl, -⟩ := T.circle_eq_imp (ht''.trans ht.symm)
    exact ⟨i, hj'⟩

/-- The closed components of a product that meet neither a crossing nor the line of the join are
as many as the closed components of the two factors without crossings. -/
theorem IsProduct.natCard_free_circles (h : IsProduct T₂ T₁ T) :
    Nat.card {j : Fin l //
        ∀ t, proj (T.circle j t) ∉ T.crossings ∪ {c | c.2 = T₁.height}} =
      Nat.card {i : Fin l₂ // ∀ t, proj (T₂.circle i t) ∉ T₂.crossings} +
        Nat.card {i : Fin l₁ // ∀ t, proj (T₁.circle i t) ∉ T₁.crossings} := by
  set Z := T.crossings ∪ {c : ℝ × ℝ | c.2 = T₁.height} with hZ
  set w : ℝ × ℝ × ℝ := (0, 0, T₁.height) with hwdef
  choose F₁ hF₁ hF₁' using exists_circle_translate h.orientedCarrier_lower
  choose F₂ hF₂ hF₂' using exists_circle_translate h.orientedCarrier_upper
  have hG₁ : ∀ i, (∀ t, proj (T₁.circle i t) ∉ T₁.crossings) →
      ∀ t, proj (T.circle (F₁ i) t) ∉ Z := by
    intro i hi t
    obtain ⟨t', ht'⟩ := hF₁' i t
    rw [ht', add_zero]
    rintro (hc | hc)
    · exact hi t' (h.proj_mem_crossings_lower (T₁.circle_mem_openBox i t').2.2.2.2.2 hc)
    · exact (T₁.circle_mem_openBox i t').2.2.2.2.2.ne hc
  have hG₂ : ∀ i, (∀ t, proj (T₂.circle i t) ∉ T₂.crossings) →
      ∀ t, proj (T.circle (F₂ i) t) ∉ Z := by
    intro i hi t
    obtain ⟨t', ht'⟩ := hF₂' i t
    rw [ht']
    rintro (hc | hc)
    · exact hi t' (h.proj_mem_crossings_upper (T₂.circle_mem_openBox i t').2.2.2.2.1 hc)
    · have : (T₂.circle i t').2.2 + T₁.height = T₁.height := hc
      linarith [(T₂.circle_mem_openBox i t').2.2.2.2.1]
  let F : {i : Fin l₂ // ∀ t, proj (T₂.circle i t) ∉ T₂.crossings} ⊕
      {i : Fin l₁ // ∀ t, proj (T₁.circle i t) ∉ T₁.crossings} →
      {j : Fin l // ∀ t, proj (T.circle j t) ∉ Z} :=
    Sum.elim (fun i => ⟨F₂ i, hG₂ i i.2⟩) fun i => ⟨F₁ i, hG₁ i i.2⟩
  suffices hF : Function.Bijective F by
    rw [← Nat.card_sum, Nat.card_eq_of_bijective F hF]
  refine ⟨?_, ?_⟩
  · have hne : ∀ i₂ i₁, F₂ i₂ ≠ F₁ i₁ := by
      intro i₂ i₁ e
      obtain ⟨t, ht⟩ := hF₂ i₂ 0
      obtain ⟨t', ht'⟩ := hF₁' i₁ t
      rw [← e, ht, add_zero] at ht'
      have hz : (T₂.circle i₂ 0).2.2 + T₁.height = (T₁.circle i₁ t').2.2 :=
        congrArg Prod.snd ht'
      linarith [(T₁.circle_mem_openBox i₁ t').2.2.2.2.2,
        (T₂.circle_mem_openBox i₂ 0).2.2.2.2.1]
    have hinj : ∀ {k' l' : ℕ} (S : TangleB k' l') (v : ℝ × ℝ × ℝ) (G : Fin l' → Fin l),
        (∀ i t, ∃ t', T.circle (G i) t' = S.circle i t + v) →
        (∀ i t', ∃ t, proj (T.circle (G i) t') = proj (S.circle i t + v)) →
        ∀ i i', (∀ t, proj (S.circle i t) ∉ S.crossings) → G i = G i' → i = i' := by
      intro k' l' S v G hG hG' i i' hi e
      obtain ⟨t, ht⟩ := hG i 0
      obtain ⟨t', ht'⟩ := hG' i' t
      rw [← e, ht, proj_add, proj_add] at ht'
      have hp := add_right_cancel ht'
      have heq : S.circle i 0 = S.circle i' t' := by
        by_contra hne'
        exact hi 0 ⟨_, Or.inr (mem_iUnion.2 ⟨i, 0, rfl⟩), _, Or.inr (mem_iUnion.2 ⟨i', t', rfl⟩),
          hne', rfl, hp.symm⟩
      exact (S.circle_eq_imp heq).1
    rintro (⟨i, hi⟩ | ⟨i, hi⟩) (⟨i', hi'⟩ | ⟨i', hi'⟩) e <;>
      replace e := congrArg Subtype.val e
    · exact congrArg Sum.inl (Subtype.ext (hinj T₂ _ F₂ hF₂ hF₂' i i' hi e))
    · exact absurd e (hne i i')
    · exact absurd e.symm (hne i' i)
    · exact congrArg Sum.inr (Subtype.ext (hinj T₁ _ F₁ hF₁ hF₁' i i' hi e))
  · rintro ⟨j, hj⟩
    have hbox := T.circle_mem_openBox j
    have hc : T.circle j 0 ∈ T.carrier := Or.inr (mem_iUnion.2 ⟨j, 0, rfl⟩)
    rw [h.carrier_eq] at hc
    rcases hc with hc | ⟨e, he, hec⟩
    · have hend : ∀ e t, T.circle j t ≠ T₁.endPoint e + 0 := by
        intro e t ht
        rw [add_zero] at ht
        rcases (T₁.endPoint_mem_endLines e).2.2.2 with hz | hz
        · exact (hbox t).2.2.2.2.1.ne' (by rw [ht]; exact hz)
        · exact hj t (Or.inr (show (T.circle j t).2.2 = T₁.height by rw [ht]; exact hz))
      obtain ⟨i, hi⟩ := exists_circle_of_translate h.orientedCarrier_lower hend hc
        (add_zero _).symm
      have hfree : ∀ t, proj (T₁.circle i t) ∉ T₁.crossings := by
        intro t hcr
        obtain ⟨t', ht'⟩ := hi t
        refine hj t' (Or.inl ?_)
        rw [h.crossings_eq, ht', add_zero]
        exact Or.inl hcr
      obtain ⟨t', ht'⟩ := hi 0
      obtain ⟨t'', ht''⟩ := hF₁ i 0
      exact ⟨Sum.inr ⟨i, hfree⟩, Subtype.ext (T.circle_eq_imp (ht''.trans ht'.symm)).1⟩
    · have hend : ∀ e t, T.circle j t ≠ T₂.endPoint e + w := by
        intro e t ht
        have hz' : (T.circle j t).2.2 = (T₂.endPoint e).2.2 + T₁.height := by rw [ht]; rfl
        rcases (T₂.endPoint_mem_endLines e).2.2.2 with hz | hz
        · exact hj t (Or.inr (show (T.circle j t).2.2 = T₁.height by rw [hz', hz, zero_add]))
        · exact (hbox t).2.2.2.2.2.ne (by rw [hz', hz, h.height_eq])
      obtain ⟨i, hi⟩ := exists_circle_of_translate h.orientedCarrier_upper hend he hec.symm
      have hfree : ∀ t, proj (T₂.circle i t) ∉ T₂.crossings := by
        intro t hcr
        obtain ⟨t', ht'⟩ := hi t
        refine hj t' (Or.inl ?_)
        rw [h.crossings_eq, ht']
        exact Or.inr ⟨_, hcr, (proj_add_height _ _).symm⟩
      obtain ⟨t', ht'⟩ := hi 0
      obtain ⟨t'', ht''⟩ := hF₂ i 0
      exact ⟨Sum.inl ⟨i, hfree⟩, Subtype.ext (T.circle_eq_imp (ht''.trans ht'.symm)).1⟩

end TangleB
