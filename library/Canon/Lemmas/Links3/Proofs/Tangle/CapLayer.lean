/-
Layers with one turn as caps beside strands.
-/
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabCapLayer
import Canon.Published3.Tangle.Cap

/-!
# Layers with one turn

A layer with one turn consists of `n` strands, parametrised by the height and numbered from left to
right, and an arc in a gap between them whose ends are on the bottom plane.  If these curves are the
arcs of a tangle with the standard end points, this tangle is a cap.

## Main results

* `Published3.Links.isCapLayer_iff_isCap`
-/

noncomputable section

open Set Canon
open scoped ContDiff

namespace Published3.Links

namespace CapLayer

/-- The points of a box as points of Euclidean space. -/
def space : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![.fst ℝ ℝ (ℝ × ℝ),
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ)),
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))])

@[simp] theorem space_zero (p : ℝ × ℝ × ℝ) : space p 0 = p.1 := rfl
@[simp] theorem space_one (p : ℝ × ℝ × ℝ) : space p 1 = p.2.1 := rfl
@[simp] theorem space_two (p : ℝ × ℝ × ℝ) : space p 2 = p.2.2 := rfl

/-- An initial segment is given by its number of elements. -/
theorem forall_lt_iff {n i c : ℕ} (hi : i ≤ n) {f : Fin n → ℕ} (hf : StrictMono f) :
    (∀ j : Fin n, (j : ℕ) < i ↔ f j < c) ↔ i = (Finset.univ.filter fun j => f j < c).card := by
  constructor
  · intro h
    rw [← Finset.filter_congr fun j _ => h j]
    have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) < i).map Fin.valEmbedding =
        Finset.range i := by
      ext k
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
        Fin.valEmbedding_apply]
      exact ⟨fun ⟨j, hj, hk⟩ => hk ▸ hj, fun hk => ⟨⟨k, hk.trans_le hi⟩, hk, rfl⟩⟩
    rw [← Finset.card_map, h1, Finset.card_range]
  · rintro rfl j
    constructor
    · intro h
      by_contra hj
      refine absurd (Finset.card_le_card (fun k hk => ?_ :
        (Finset.univ.filter fun j => f j < c) ⊆ Finset.Iio j)) (by rw [Fin.card_Iio]; omega)
      rw [Finset.mem_Iio, ← hf.lt_iff_lt]
      exact (Finset.mem_filter.1 hk).2.trans_le (not_lt.1 hj)
    · intro h
      have := Finset.card_le_card (fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ k,
        (hf.monotone (Finset.mem_Iic.1 hk)).trans_lt h⟩ :
          Finset.Iic j ⊆ Finset.univ.filter fun j => f j < c)
      rw [Fin.card_Iic] at this
      omega

/-- Numbers in the gap between the places of the strands. -/
theorem places {n i a b : ℕ} (hi : i ≤ n) {f : Fin n → ℕ} (hf : StrictMono f) (hab : a < b)
    (hfa : ∀ j, f j ≠ a) (hr : ∀ k, k ∈ Icc 1 (n + 2) ↔ k = a ∨ k = b ∨ ∃ j, f j = k) :
    ((∀ j : Fin n, (j : ℕ) < i ↔ f j < a) ∧ ∀ j : Fin n, (j : ℕ) < i ↔ f j < b) ↔
      a = i + 1 ∧ b = i + 2 := by
  have ha := (hr a).2 (Or.inl rfl)
  have hb := (hr b).2 (Or.inr (Or.inl rfl))
  have h1 : (Finset.univ.filter fun j => f j < a).card = a - 1 := by
    have : (Finset.univ.filter fun j => f j < a).image f = Finset.Icc 1 (a - 1) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have := ((hr (f j)).2 (Or.inr (Or.inr ⟨j, rfl⟩))).1
        omega
      · intro hk
        obtain h | h | ⟨j, rfl⟩ := (hr k).1 ⟨hk.1, by have := ha.2; omega⟩
        · have := ha.1; omega
        · have := ha.1; omega
        · exact ⟨j, by have := ha.1; omega, rfl⟩
    rw [← Finset.card_image_of_injective _ hf.injective, this, Nat.card_Icc]
    omega
  have h2 : (Finset.univ.filter fun j => f j < b).card = b - 2 := by
    have : (Finset.univ.filter fun j => f j < b).image f = (Finset.Icc 1 (b - 1)).erase a := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.mem_Icc]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have := ((hr (f j)).2 (Or.inr (Or.inr ⟨j, rfl⟩))).1
        exact ⟨hfa j, by omega⟩
      · rintro ⟨hka, hk⟩
        obtain h | h | ⟨j, rfl⟩ := (hr k).1 ⟨hk.1, by have := hb.2; omega⟩
        · exact absurd h hka
        · have := hb.1; omega
        · exact ⟨j, by have := hb.1; omega, rfl⟩
    rw [← Finset.card_image_of_injective _ hf.injective, this, Finset.card_erase_of_mem
      (Finset.mem_Icc.2 ⟨ha.1, by omega⟩), Nat.card_Icc]
    omega
  rw [forall_lt_iff hi hf, forall_lt_iff hi hf, h1, h2]
  have := ha.1
  omega

variable {n : ℕ} {T : TangleB (n + 1) 0}

/-- The places of the ends on the bottom plane. -/
theorem exists_places
    (hr : range T.endPoint = (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 (n + 2) ∪
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 n)
    (hz : ∀ j : Fin n, ∀ z ∈ Icc (0 : ℝ) 1, (T.arc j.castSucc z).2.2 = z)
    (hx : StrictMono fun j : Fin n => (T.arc j.castSucc 0).1)
    (h0 : (T.arc (Fin.last n) 0).2.2 = 0) (h1 : (T.arc (Fin.last n) 1).2.2 = 0) :
    ∃ (f : Fin n → ℕ) (a b : ℕ), StrictMono f ∧ (∀ j, T.arc j.castSucc 0 = ((f j : ℝ), 0, 0)) ∧
      T.arc (Fin.last n) 0 = ((a : ℝ), 0, 0) ∧ T.arc (Fin.last n) 1 = ((b : ℝ), 0, 0) ∧ a ≠ b ∧
      (∀ j, f j ≠ a) ∧ (∀ j, f j ≠ b) ∧
      ∀ k, k ∈ Icc 1 (n + 2) ↔ k = a ∨ k = b ∨ ∃ j, f j = k := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have key : ∀ e, (T.endPoint e).2.2 = 0 →
      ∃ k : ℕ, k ∈ Icc 1 (n + 2) ∧ T.endPoint e = ((k : ℝ), 0, 0) := by
    intro e he
    rcases hr.subset (mem_range_self e) with ⟨k, hk, h⟩ | ⟨k, hk, h⟩
    · exact ⟨k, hk, h.symm⟩
    · rw [← h] at he
      exact absurd he one_ne_zero
  choose f hf hfe using fun j : Fin n => key (j.castSucc, false) (hz j 0 hI0)
  obtain ⟨a, ha, hae⟩ := key (Fin.last n, false) h0
  obtain ⟨b, hb, hbe⟩ := key (Fin.last n, true) h1
  change T.arc (Fin.last n) 0 = _ at hae
  change T.arc (Fin.last n) 1 = _ at hbe
  change ∀ j : Fin n, T.arc j.castSucc 0 = _ at hfe
  refine ⟨f, a, b, fun j k hjk => ?_, hfe, hae, hbe, ?_, fun j hj => ?_, fun j hj => ?_,
    fun k => ?_⟩
  · have := hx hjk
    simp only [hfe] at this
    exact_mod_cast this
  · rintro rfl
    exact zero_ne_one (T.arc_injective _ _ 0 hI0 1 hI1 (hae.trans hbe.symm)).2
  · exact (Fin.castSucc_lt_last j).ne
      (T.arc_injective _ _ 0 hI0 0 hI0 ((hfe j).trans (hj ▸ hae.symm))).1
  · exact (Fin.castSucc_lt_last j).ne
      (T.arc_injective _ _ 0 hI0 1 hI1 ((hfe j).trans (hj ▸ hbe.symm))).1
  · constructor
    · intro hk
      obtain ⟨⟨c, e⟩, he⟩ := hr.superset (Or.inl ⟨k, hk, rfl⟩)
      change T.endPoint (c, e) = ((k : ℝ), 0, 0) at he
      induction c using Fin.lastCases with
      | last =>
        cases e
        · exact Or.inl (Nat.cast_injective (Prod.mk.inj (he.symm.trans hae)).1)
        · exact Or.inr (Or.inl (Nat.cast_injective (Prod.mk.inj (he.symm.trans hbe)).1))
      | cast j =>
        cases e
        · exact Or.inr (Or.inr ⟨j, Nat.cast_injective (Prod.mk.inj ((hfe j).symm.trans he)).1⟩)
        · have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) he
          exact absurd ((hz j 1 hI1).symm.trans h2) one_ne_zero
    · rintro (rfl | rfl | ⟨j, rfl⟩)
      exacts [ha, hb, hf j]

/-- The velocity of an arc. -/
theorem derivWithin_space (c : Fin (n + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun t => space (T.arc c t)) (Icc 0 1) t = space (deriv (T.arc c) t) :=
  (space.hasFDerivAt.comp_hasDerivAt t
    ((T.arc_contDiff c).differentiable (by simp) t).hasDerivAt).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)

/-- An arc that starts and ends on the bottom plane leaves it upwards and comes back downwards,
unless it is tangent to it. -/
theorem transverse {c : Fin (n + 1)} (h0 : (T.arc c 0).2.2 = 0) (h1 : (T.arc c 1).2.2 = 0)
    {b : Fin 2} (hb : (deriv (T.arc c) ((b : ℕ) : ℝ)).2.2 ≠ 0) :
    0 < endDir b * (deriv (T.arc c) ((b : ℕ) : ℝ)).2.2 := by
  have hd : ∀ t, HasDerivAt (fun t => (T.arc c t).2.2) (deriv (T.arc c) t).2.2 t := fun t =>
    (((T.arc_contDiff c).differentiable (by simp) t).hasDerivAt.snd).snd
  have hmin : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (T.arc c t).2.2 := fun t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    exacts [h0.ge, h1.ge, (T.arc_mem_openBox c t ht').2.2.2.2.1.le]
  have key : ∀ t u : ℝ, t ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 → (T.arc c t).2.2 = 0 →
      0 ≤ (u - t) * (deriv (T.arc c) t).2.2 := fun t u ht hu h => by
    have hm : IsLocalMinOn (fun t => (T.arc c t).2.2) (Icc 0 1) t :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => by
        simpa only [h] using hmin s hs
    simpa using hm.hasFDerivWithinAt_nonneg (hd t).hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc (0 : ℝ) 1).segment_subset ht hu))
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  fin_cases b
  · refine lt_of_le_of_ne ?_ (mul_ne_zero (by norm_num [endDir]) hb).symm
    simpa [endDir] using key 0 1 hI0 hI1 h0
  · refine lt_of_le_of_ne ?_ (mul_ne_zero (by norm_num [endDir]) hb).symm
    have := key 1 0 hI1 hI0 h1
    norm_num [endDir] at this ⊢
    exact this

end CapLayer

open CapLayer

/-- **A layer with one turn is a cap.**  Let the arcs of a tangle with the standard end points, and
without closed components, be `n` arcs that are parametrised by the height and numbered from left to
right, and a last arc that is not tangent to the bottom plane at its ends.  They are a layer with a
turn in the gap `i` exactly when the tangle is a cap at the places `i + 1` and `i + 2`. -/
theorem isCapLayer_iff_isCap {n : ℕ} (i : Fin (n + 1)) (T : TangleB (n + 1) 0) (hh : T.height = 1)
    (hr : range T.endPoint = (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 (n + 2) ∪
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 n)
    (hz : ∀ j : Fin n, ∀ z ∈ Icc (0 : ℝ) 1, (T.arc j.castSucc z).2.2 = z)
    (hx : StrictMono fun j : Fin n => (T.arc j.castSucc 0).1)
    (ht : ∀ b : Fin 2, (deriv (T.arc (Fin.last n)) ((b : ℕ) : ℝ)).2.2 ≠ 0) :
    IsCapLayer i (fun j z => space (T.arc j.castSucc z)) (fun t => space (T.arc (Fin.last n) t)) ↔
      OrientedTangle.IsCap ((i : ℕ) + 1) ⟨n + 1, 0, T, hh, hr⟩ := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hmem : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, T.arc c t ∈ T.carrier := fun c t ht =>
    Or.inl (mem_iUnion.2 ⟨c, t, ht, rfl⟩)
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.1 i.2
  constructor
  · intro h
    set Q : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun j z => space (T.arc j.castSucc z)
    set g : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => space (T.arc (Fin.last n) t)
    have hpath : ∀ c, layerPath Q g (Sum.inl c) = fun t => space (T.arc c t) := fun c => by
      induction c using Fin.lastCases <;> simp [Q, g]
    have himm : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, TangleB.proj (deriv (T.arc c) t) ≠ 0 := fun c t ht => by
      have := h.front_immersed c ht
      rwa [hpath, derivWithin_space c ht] at this
    have hdisj : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, TangleB.proj p = TangleB.proj q → p = q := by
      rintro p (hp | hp) q (hq | hq) hpq
      · obtain ⟨c, s, hs, rfl⟩ := mem_iUnion.1 hp
        obtain ⟨d, t, ht, rfl⟩ := mem_iUnion.1 hq
        obtain ⟨rfl, rfl⟩ := h.front_eq_imp c d hs ht
          (by rw [hpath, hpath]; exact (Prod.ext_iff.1 hpq).1)
          (by rw [hpath, hpath]; exact (Prod.ext_iff.1 hpq).2)
        rfl
      all_goals first
        | exact (mem_iUnion.1 hp).choose.elim0
        | exact (mem_iUnion.1 hq).choose.elim0
    have hjet : ∀ j ∈ T.jets, ∃ c, ∃ t ∈ Icc (0 : ℝ) 1, j = (T.arc c t, deriv (T.arc c) t) := by
      rintro j (hj | ⟨k, -⟩)
      exacts [hj, k.elim0]
    refine ⟨⟨fun j hj => ?_, fun j hj j' hj' hne he => ?_, fun p hp q hq _ _ he _ =>
      Or.inl (hdisj p hp q hq he)⟩, ?_, rfl, Fin.last n, ?_, fun c hc t ht => ?_⟩
    · obtain ⟨c, t, ht, rfl⟩ := hjet j hj
      exact himm c t ht
    · obtain ⟨c, t, ht, rfl⟩ := hjet j hj
      obtain ⟨c', t', ht', rfl⟩ := hjet j' hj'
      exact absurd (hdisj _ (hmem c t ht) _ (hmem c' t' ht') he) hne
    · refine eq_empty_of_forall_notMem ?_
      rintro x ⟨p, hp, q, hq, hne, hpx, hqx⟩
      exact hne (hdisj p hp q hq (hpx.trans hqx.symm))
    · have h0 : (T.arc (Fin.last n) 0).2.2 = 0 := by simpa [g] using h.end_two 0
      have h1 : (T.arc (Fin.last n) 1).2.2 = 0 := by simpa [g] using h.end_two 1
      obtain ⟨f, a, b, hf, hfe, hae, hbe, hab, hfa, hfb, hk⟩ := exists_places hr hz hx h0 h1
      have ha : ∀ j : Fin n, (j : ℕ) < i ↔ f j < a := fun j => by
        have := h.gap j
        simp only [Q, g, space_zero, hfe, hae] at this
        exact this.trans Nat.cast_lt
      have hb : ∀ j : Fin n, (j : ℕ) < i ↔ f j < b := fun j => by
        have := h.gap_iff j hI1
        simp only [Q, g, space_zero, space_two, hbe, hfe] at this
        exact this.trans Nat.cast_lt
      rcases hab.lt_or_gt with hlt | hlt
      · obtain ⟨rfl, rfl⟩ := (places hi hf hlt hfa hk).1 ⟨ha, hb⟩
        change ({T.arc (Fin.last n) 0, T.arc (Fin.last n) 1} : Set (ℝ × ℝ × ℝ)) = _
        rw [hae, hbe]
        push_cast
        rw [add_assoc, one_add_one_eq_two]
      · obtain ⟨rfl, rfl⟩ := (places hi hf hlt hfb fun k => by rw [hk k]; tauto).1 ⟨hb, ha⟩
        change ({T.arc (Fin.last n) 0, T.arc (Fin.last n) 1} : Set (ℝ × ℝ × ℝ)) = _
        rw [hae, hbe, pair_comm]
        push_cast
        rw [add_assoc, one_add_one_eq_two]
    · induction c using Fin.lastCases with
      | last => exact absurd rfl hc
      | cast j =>
        have h2 := h.derivWithin_graph j ht
        rw [← h2.1, derivWithin_space _ ht] at h2
        exact ne_of_eq_of_ne h2.2 one_ne_zero
  · rintro ⟨hgen, hcr, -, c, hc, -⟩
    change ({T.arc c 0, T.arc c 1} : Set (ℝ × ℝ × ℝ)) = _ at hc
    have hbot : ∀ p ∈ ({T.arc c 0, T.arc c 1} : Set (ℝ × ℝ × ℝ)), p.2.2 = 0 := by
      rw [hc]
      rintro _ (rfl | rfl) <;> rfl
    obtain rfl : c = Fin.last n := by
      induction c using Fin.lastCases with
      | last => rfl
      | cast j =>
        exact absurd ((hz j 1 hI1).symm.trans (hbot _ (Or.inr rfl))) one_ne_zero
    have h0 : (T.arc (Fin.last n) 0).2.2 = 0 := hbot _ (Or.inl rfl)
    have h1 : (T.arc (Fin.last n) 1).2.2 = 0 := hbot _ (Or.inr rfl)
    obtain ⟨f, a, b, hf, hfe, hae, hbe, hab, hfa, hfb, hk⟩ := exists_places hr hz hx h0 h1
    have hdisj : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ d, ∀ t ∈ Icc (0 : ℝ) 1,
        (T.arc c s).1 = (T.arc d t).1 → (T.arc c s).2.2 = (T.arc d t).2.2 → c = d ∧ s = t := by
      intro c s hs d t ht e1 e2
      refine T.arc_injective c d s hs t ht (by_contra fun hne => ?_)
      exact (eq_empty_iff_forall_notMem.1 hcr) (TangleB.proj (T.arc d t))
        ⟨_, hmem c s hs, _, hmem d t ht, hne, Prod.ext e1 e2, rfl⟩
    have hcont : ∀ c, Continuous fun t => (T.arc c t).1 := fun c =>
      continuous_fst.comp (T.arc_contDiff c).continuous
    exact
    { contDiff := fun j => space.contDiff.comp (T.arc_contDiff _)
      apply_two := hz
      strictMono := fun z hz' j k hjk => by
        by_contra hle
        obtain ⟨s, hs, he⟩ := isPreconnected_Icc.intermediate_value₂ hI0 hz'
          (hcont j.castSucc).continuousOn (hcont k.castSucc).continuousOn (hx hjk).le
          (not_lt.1 hle)
        have := (hdisj _ s hs _ s hs he (by rw [hz j s hs, hz k s hs])).1
        exact hjk.ne (Fin.castSucc_injective n this)
      smooth := (space.contDiff.comp (T.arc_contDiff _)).contDiffOn
      end_two := fun b => by
        fin_cases b
        · simpa using h0
        · simpa using h1
      mem_slab := fun t ht => by
        have := T.arc_mem_openBox (Fin.last n) t ht
        exact ⟨this.2.2.2.2.1, hh ▸ this.2.2.2.2.2⟩
      transverse := fun b => by
        rw [derivWithin_space _ (by fin_cases b <;> simp)]
        exact transverse h0 h1 (ht b)
      injOn := fun s hs t ht he =>
        (hdisj _ s hs _ t ht (Prod.ext_iff.1 he).1 (Prod.ext_iff.1 he).2).2
      immersed := fun t ht => by
        rw [derivWithin_space _ ht]
        exact hgen.1 _ (Or.inl ⟨_, t, ht, rfl⟩)
      ne_graph := fun j t ht he => by
        have hI : (T.arc (Fin.last n) t).2.2 ∈ Icc (0 : ℝ) 1 := by
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
          · rw [h0]; exact hI0
          · rw [h1]; exact hI0
          · have := T.arc_mem_openBox (Fin.last n) t ht'
            exact ⟨this.2.2.2.2.1.le, hh ▸ this.2.2.2.2.2.le⟩
        exact (Fin.castSucc_lt_last j).ne' (hdisj _ t ht _ _ hI he (hz j _ hI).symm).1
      gap := fun j => by
        change _ ↔ (T.arc j.castSucc 0).1 < (T.arc (Fin.last n) 0).1
        rw [hfe, hae, Nat.cast_lt]
        rw [hae, hbe, pair_eq_pair_iff] at hc
        have hcast : ∀ {a : ℕ} {x : ℝ}, ((a : ℝ), (0 : ℝ), (0 : ℝ)) = (x, 0, 0) → (a : ℝ) = x :=
          fun h => (Prod.mk.inj h).1
        rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have ha' : a = i + 1 := by exact_mod_cast hcast ha
          have hb' : b = i + 2 := by exact_mod_cast hcast hb
          exact ((places hi hf (by omega) hfa hk).2 ⟨ha', hb'⟩).1 j
        · have ha' : a = i + 2 := by exact_mod_cast hcast ha
          have hb' : b = i + 1 := by exact_mod_cast hcast hb
          exact ((places hi hf (by omega) hfb fun k => by rw [hk k]; tauto).2 ⟨hb', ha'⟩).2 j }

end Published3.Links
