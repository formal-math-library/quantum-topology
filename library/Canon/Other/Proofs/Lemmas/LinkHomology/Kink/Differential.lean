import Canon.Other.Proofs.Lemmas.LinkHomology.Kink.Generators

/-!
# The differential of a diagram with a curl

Between generators with the same smoothing of the curl the coefficients are those of the old
diagram, with the opposite sign where the curl has the `1`-smoothing, as it is numbered last. The
edge of the curl itself multiplies the small circle into the circle of the arc.
-/

namespace Canon

namespace UnorientedDiagram.IsSplitKink

open LinkHomology KhovanovGenerator

variable {R : Type*} [CommRing R] {D D' : UnorientedDiagram}
  {e : Fin D.numCrossings → Fin D'.numCrossings} {a : Fin D'.numCrossings} {s : Fin 4}
  {g₀ g₁ : KhovanovGenerator D} {g₀' g₁' : KhovanovGenerator D'}

theorem agreeAwayFrom_map_iff (h : D'.IsSplitKink D e a s) (h₀ : RestrictsTo e a s g₀' g₀)
    (h₁ : RestrictsTo e a s g₁' g₁) (ha : a ∈ g₀'.state ↔ a ∈ g₁'.state)
    (c : Fin D.numCrossings) :
    AgreeAwayFrom (e c) g₀' g₁' ↔ AgreeAwayFrom c g₀ g₁ ∧ (a ∉ g₀'.state →
      g₀'.label (D'.circleThrough g₀'.state (a, s)) =
        g₁'.label (D'.circleThrough g₁'.state (a, s))) := by
  have hB := h₀.1
  have hB₁ := h₁.1
  constructor
  · rintro ⟨hx, hi⟩
    refine ⟨⟨fun x h0 h2 => ?_, fun i => ?_⟩, fun ha0 => ?_⟩
    · rw [h₀.2.1, h₁.2.1]
      exact hx _ (fun he => h0 ((h.circleThrough_map_eq_iff hB (y := (c, 0))).1 he))
        (fun he => h2 ((h.circleThrough_map_eq_iff hB (y := (c, 2))).1 he))
    · rw [h₀.2.2, h₁.2.2]
      split_ifs with hlt
      · exact hi _
      · exact hx _ (h.arc_ne_map hB (h.loop_of_not_lt hlt).1 (c, 0))
          (h.arc_ne_map hB (h.loop_of_not_lt hlt).1 (c, 2))
    · exact hx _ (h.small_ne_map hB ha0 (c, 0)) (h.small_ne_map hB ha0 (c, 2))
  · rintro ⟨⟨hx, hi⟩, hsmall⟩
    refine ⟨fun z h0 h2 => ?_, fun i => ?_⟩
    swap
    · have hf := h.numFreeCircles_eq
      have hlt : (i : ℕ) < D.numFreeCircles := by have := i.isLt; split_ifs at hf <;> omega
      have := hi ⟨i, hlt⟩
      rwa [h₀.2.2, h₁.2.2, dif_pos i.isLt, dif_pos i.isLt] at this
    have old : ∀ x, D'.circleThrough g₀'.state (slotMap e x) = D'.circleThrough g₀'.state z →
        g₀'.label (D'.circleThrough g₀'.state (slotMap e x)) =
          g₁'.label (D'.circleThrough g₁'.state (slotMap e x)) := fun x hxz => by
      rw [← h₀.2.1, ← h₁.2.1]
      exact hx x (fun he => h0 (hxz ▸ (h.circleThrough_map_eq_iff hB).2 he))
        (fun he => h2 (hxz ▸ (h.circleThrough_map_eq_iff hB).2 he))
    by_cases hz : z.1 = a
    swap
    · obtain ⟨x, rfl⟩ := h.exists_map_eq hz
      exact old x rfl
    obtain ⟨d, u⟩ := z
    subst hz
    have arc : D'.circleThrough g₀'.state (d, u) = D'.circleThrough g₀'.state (d, s + 2) →
        g₀'.label (D'.circleThrough g₀'.state (d, s + 2)) =
          g₁'.label (D'.circleThrough g₁'.state (d, s + 2)) := by
      intro hu
      rcases h.edge_arc with hl | ⟨hP, -⟩
      · have hf := h.numFreeCircles_eq
        rw [if_pos hl] at hf
        have := hi ⟨D'.numFreeCircles, by omega⟩
        rwa [h₀.2.2, h₁.2.2, dif_neg (by simp), dif_neg (by simp)] at this
      · obtain ⟨x, hxP⟩ := h.exists_map_eq hP
        have hs : ∀ B', D'.circleThrough B' (d, s + 2) = D'.circleThrough B' (slotMap e x) :=
            fun B' =>
          (D'.circleThrough_eq_iff B').2 (.rel _ _ (Or.inl hxP.symm))
        rw [hs, hs]
        exact old x (by rw [← hs, hu])
    rcases slot_cases s u with rfl | rfl | rfl | rfl
    · by_cases hd : d ∈ g₀'.state
      · rw [h.loop_eq_arc hd, h.loop_eq_arc (ha.1 hd)]
        exact arc (h.loop_eq_arc hd)
      · exact hsmall hd
    · rw [h.circleThrough_loop', h.circleThrough_loop']
      by_cases hd : d ∈ g₀'.state
      · rw [h.loop_eq_arc hd, h.loop_eq_arc (ha.1 hd)]
        exact arc (h.circleThrough_loop'.trans (h.loop_eq_arc hd))
      · exact hsmall hd
    · exact arc rfl
    · rw [h.circleThrough_arc', h.circleThrough_arc']
      exact arc h.circleThrough_arc'

theorem edgeCoeff_map (h : D'.IsSplitKink D e a s) (h₀ : RestrictsTo e a s g₀' g₀)
    (h₁ : RestrictsTo e a s g₁' g₁) (ha : a ∈ g₀'.state ↔ a ∈ g₁'.state)
    (c : Fin D.numCrossings) (hh t : R) :
    edgeCoeff hh t (e c) g₀' g₁' =
      if a ∉ g₀'.state → g₀'.label (D'.circleThrough g₀'.state (a, s)) =
        g₁'.label (D'.circleThrough g₁'.state (a, s))
      then edgeCoeff hh t c g₀ g₁ else 0 := by
  have q : ∀ u : Fin 4, (e c, u) = (slotMap e) (c, u) := fun _ => rfl
  simp only [edgeCoeff, h.agreeAwayFrom_map_iff h₀ h₁ ha, q, ne_eq,
    h.circleThrough_map_eq_iff h₀.1, h.circleThrough_map_eq_iff h₁.1, ← h₀.2.1, ← h₁.2.1]
  split_ifs <;> simp_all

theorem univ_eq_insert_image (h : D'.IsSplitKink D e a s) :
    (Finset.univ : Finset (Fin D'.numCrossings)) = insert a (Finset.univ.image e) := by
  ext c
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
  by_cases hc : c = a
  · exact Or.inl hc
  · exact Or.inr (h.mem_range_iff.2 hc)

theorem sum_crossings {M : Type*} [AddCommMonoid M] (h : D'.IsSplitKink D e a s)
    (f : Fin D'.numCrossings → M) : ∑ c, f c = f a + ∑ c, f (e c) := by
  rw [h.univ_eq_insert_image, Finset.sum_insert (by simpa using h.e_ne),
    Finset.sum_image fun x _ y _ hxy => h.e_injective hxy]

/-- The `1`-smoothed crossings after an old one: the curl adds one, being last. -/
theorem card_later (h : D'.IsSplitKink D e a s) (h₀ : RestrictsTo e a s g₀' g₀)
    (c : Fin D.numCrossings) :
    (g₀'.state.filter fun b => e c < b).card =
      (g₀.state.filter fun b => c < b).card + if a ∈ g₀'.state then 1 else 0 := by
  classical
  have : g₀'.state.filter (fun b => e c < b) =
      (g₀.state.filter fun b => c < b).image e ∪ if a ∈ g₀'.state then {a} else ∅ := by
    ext b
    by_cases hb : b = a
    · subst hb
      have hn : ∀ x, e x ≠ b := h.e_ne
      by_cases hm : b ∈ g₀'.state <;> simp [hm, hn, h.2.2.2.2 c]
    · obtain ⟨b, rfl⟩ := h.mem_range_iff.2 hb
      have hn : e b ≠ a := h.e_ne b
      split_ifs <;> simp [h.e_injective.eq_iff, hn, h₀.1 b, h.2.2.2.1.lt_iff_lt]
  rw [this, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ h.e_injective]
  · congr 1; split_ifs <;> simp
  · split_ifs <;> simp [h.e_ne]

theorem insert_map_iff (h : D'.IsSplitKink D e a s) (h₀ : RestrictsTo e a s g₀' g₀)
    (h₁ : RestrictsTo e a s g₁' g₁) (ha : a ∈ g₀'.state ↔ a ∈ g₁'.state)
    (c : Fin D.numCrossings) :
    e c ∉ g₀'.state ∧ g₁'.state = insert (e c) g₀'.state ↔
      c ∉ g₀.state ∧ g₁.state = insert c g₀.state := by
  constructor
  · rintro ⟨hn, he⟩
    refine ⟨fun hc => hn ((h₀.1 c).1 hc), ?_⟩
    ext b
    rw [h₁.1, he, Finset.mem_insert, Finset.mem_insert, h.e_injective.eq_iff, h₀.1]
  · rintro ⟨hn, he⟩
    refine ⟨fun hc => hn ((h₀.1 c).2 hc), ?_⟩
    ext b
    by_cases hb : b = a
    · subst hb
      simp [← ha, (h.e_ne c).symm]
    · obtain ⟨b, rfl⟩ := h.mem_range_iff.2 hb
      rw [← h₁.1, he, Finset.mem_insert, Finset.mem_insert, h.e_injective.eq_iff, h₀.1]

/-- Between generators with the same smoothing of the curl the differential is that of the old
diagram tensored with the small circle, negated if the curl has the `1`-smoothing. -/
theorem differentialCoeff_map (h : D'.IsSplitKink D e a s) (h₀ : RestrictsTo e a s g₀' g₀)
    (h₁ : RestrictsTo e a s g₁' g₁) (ha : a ∈ g₀'.state ↔ a ∈ g₁'.state) (hh t : R) :
    differentialCoeff hh t g₀' g₁' =
      if a ∈ g₀'.state then -differentialCoeff hh t g₀ g₁
      else if g₀'.label (D'.circleThrough g₀'.state (a, s)) =
        g₁'.label (D'.circleThrough g₁'.state (a, s))
      then differentialCoeff hh t g₀ g₁ else 0 := by
  classical
  have hzero : ¬ (a ∉ g₀'.state ∧ g₁'.state = insert a g₀'.state) := fun ⟨hn, he⟩ =>
    hn (ha.2 (he ▸ Finset.mem_insert_self _ _))
  simp only [differentialCoeff]
  rw [h.sum_crossings, if_neg hzero, zero_add]
  simp only [h.insert_map_iff h₀ h₁ ha, h.edgeCoeff_map h₀ h₁ ha, h.card_later h₀]
  by_cases hm : a ∈ g₀'.state
  · simp only [hm, not_true, IsEmpty.forall_iff, if_true, pow_succ, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
  · simp only [hm, not_false_eq_true, forall_const, if_false, add_zero]
    split_ifs with hl
    · rfl
    · exact Finset.sum_eq_zero fun c _ => by split_ifs <;> simp

/-- No edge of the cube leads from the `1`-smoothing of the curl back to the `0`-smoothing. -/
theorem differentialCoeff_eq_zero {g g' : KhovanovGenerator D'} (hg : a ∈ g.state)
    (hg' : a ∉ g'.state) (hh t : R) : differentialCoeff hh t g g' = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg fun ⟨_, he⟩ =>
    hg' (he ▸ Finset.mem_insert_of_mem hg)

/-- From the `0`- to the `1`-smoothing of the curl only the edge of the curl leads, with sign
plus. -/
theorem differentialCoeff_curl (h : D'.IsSplitKink D e a s) {g g' : KhovanovGenerator D'}
    (hg : a ∉ g.state) (hg' : a ∈ g'.state) (hh t : R) :
    differentialCoeff hh t g g' =
      if g'.state = insert a g.state then edgeCoeff hh t a g g' else 0 := by
  classical
  simp only [differentialCoeff]
  rw [h.sum_crossings, Finset.sum_eq_zero, add_zero]
  · have : g.state.filter (fun b => a < b) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun b hb hab => ?_
      obtain ⟨c, rfl⟩ := h.mem_range_iff.2 fun hba => hg (hba ▸ hb)
      exact lt_asymm hab (h.2.2.2.2 c)
    simp [this, hg]
  · intro c _
    refine if_neg fun ⟨_, he⟩ => ?_
    rcases Finset.mem_insert.1 (he ▸ hg') with he' | he'
    exacts [h.e_ne c he'.symm, hg he']

/-- A unit on the small circle is absorbed by the merge at the curl. -/
theorem edgeCoeff_curl_one (h : D'.IsSplitKink D e a s) (h₀ : RestrictsTo e a s g₀' g₀)
    (h₁ : RestrictsTo e a s g₁' g₁) (hg : a ∉ g₀'.state)
    (hg' : g₁'.state = insert a g₀'.state)
    (hone : g₀'.label (D'.circleThrough g₀'.state (a, s)) = .one) (hh t : R) :
    edgeCoeff hh t a g₀' g₁' = if g₀ = g₁ then 1 else 0 := by
  classical
  have hs : g₀.state = g₁.state := by
    ext c
    rw [h₀.1, h₁.1, hg', Finset.mem_insert, or_iff_right (h.e_ne c)]
  have ha₁ : a ∈ g₁'.state := hg' ▸ Finset.mem_insert_self _ _
  have hne := h.small_ne_arc h₀.1 hg
  have key : (AgreeAwayFrom a g₀' g₁' ∧ g₀'.label (D'.circleThrough g₀'.state (a, s + 2)) =
      g₁'.label (D'.circleThrough g₁'.state (a, s + 2))) ↔ g₀ = g₁ := by
    constructor
    · rintro ⟨⟨hx, hi⟩, harc⟩
      have hxs : ∀ x, g₀.label (D.circleThrough g₀.state x) =
          g₁.label (D.circleThrough g₁.state x) := fun x => by
        rw [h₀.2.1, h₁.2.1]
        by_cases hxa : D'.circleThrough g₀'.state (slotMap e x) =
            D'.circleThrough g₀'.state (a, s + 2)
        · rcases h.edge_arc with hl | ⟨hP, -⟩
          · exact absurd hxa.symm (h.arc_ne_map h₀.1 hl x)
          · obtain ⟨y, hy⟩ := h.exists_map_eq hP
            have hsy : ∀ B', D'.circleThrough B' (a, s + 2) = D'.circleThrough B' (slotMap e y) :=
              fun B' => (D'.circleThrough_eq_iff B').2 (.rel _ _ (Or.inl hy.symm))
            rw [hsy] at hxa harc
            have hold := (h.circleThrough_map_eq_iff h₀.1).1 hxa
            rw [hs] at hold
            rw [hxa, (h.circleThrough_map_eq_iff h₁.1).2 hold]
            rwa [hsy] at harc
        · have hsm := (h.small_ne_map h₀.1 hg x).symm
          rcases h.2.1 with rfl | rfl
          · exact hx _ hsm hxa
          · exact hx _ hxa hsm
      have his : ∀ i, g₀.label (.inr i) = g₁.label (.inr i) := fun i => by
        rw [h₀.2.2, h₁.2.2]
        split_ifs
        exacts [hi _, harc]
      obtain ⟨B₀, l₀⟩ := g₀
      obtain ⟨B₁, l₁⟩ := g₁
      obtain rfl : B₀ = B₁ := hs
      refine congrArg (KhovanovGenerator.mk B₀) (funext fun C => ?_)
      obtain ⟨x | i, rfl⟩ := D.circleOf_surjective B₀ C
      exacts [hxs x, his i]
    · rintro rfl
      refine ⟨⟨fun z hz0 hz2 => ?_, fun i => ?_⟩, ?_⟩
      · by_cases hz : z.1 = a
        · obtain ⟨d, u⟩ := z
          subst hz
          exfalso
          have hsm := h.circleThrough_loop' (B' := g₀'.state)
          have har := h.circleThrough_arc' (B' := g₀'.state)
          rcases h.2.1 with rfl | rfl <;>
            fin_cases u <;> simp_all
        · obtain ⟨x, rfl⟩ := h.exists_map_eq hz
          rw [← h₀.2.1, ← h₁.2.1]
      · have hf := h.numFreeCircles_eq
        have hlt : (i : ℕ) < D.numFreeCircles := by have := i.isLt; split_ifs at hf <;> omega
        have e₀ := h₀.2.2 ⟨i, hlt⟩
        have e₁ := h₁.2.2 ⟨i, hlt⟩
        rw [dif_pos i.isLt] at e₀ e₁
        exact e₀.symm.trans e₁
      · rcases h.edge_arc with hl | ⟨hP, -⟩
        · have hf := h.numFreeCircles_eq
          rw [if_pos hl] at hf
          have e₀ := h₀.2.2 ⟨D'.numFreeCircles, by omega⟩
          have e₁ := h₁.2.2 ⟨D'.numFreeCircles, by omega⟩
          rw [dif_neg (by simp)] at e₀ e₁
          exact e₀.symm.trans e₁
        · obtain ⟨y, hy⟩ := h.exists_map_eq hP
          have hsy : ∀ B', D'.circleThrough B' (a, s + 2) = D'.circleThrough B' (slotMap e y) :=
            fun B' => (D'.circleThrough_eq_iff B').2 (.rel _ _ (Or.inl hy.symm))
          rw [hsy, hsy, ← h₀.2.1, ← h₁.2.1]
  have hmerge : ∀ l l', frobeniusMul hh t KhovanovLabel.one l l' = if l = l' then 1 else 0 :=
    fun l l' => by cases l <;> cases l' <;> rfl
  have hmerge' : ∀ l l', frobeniusMul hh t l KhovanovLabel.one l' = if l = l' then 1 else 0 :=
    fun l l' => by cases l <;> cases l' <;> rfl
  have hloop := h.loop_eq_arc ha₁
  simp only [edgeCoeff]
  rcases h.2.1 with rfl | rfl
  · simp only [show (0 : Fin 4) + 2 = 2 from rfl] at hne hloop key
    rw [if_pos hne]
    simp only [hone, hmerge, hloop]
    rw [← ite_and]
    exact if_congr key rfl rfl
  · simp only [show (2 : Fin 4) + 2 = 0 from rfl] at hne hloop key
    rw [if_pos hne.symm]
    simp only [hone, hmerge']
    rw [← ite_and]
    exact if_congr key rfl rfl

end UnorientedDiagram.IsSplitKink

end Canon
