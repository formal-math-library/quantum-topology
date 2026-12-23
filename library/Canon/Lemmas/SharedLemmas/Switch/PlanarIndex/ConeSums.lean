/-
The crossing weights of the two cuts.
-/
import Canon.Lemmas.SharedLemmas.Switch.PlanarIndex.ConeGeometry

/-!
# Crossing weights of the two cuts

The pieces of the two cuts are disjoint, as are their strips, and the sums of the weights of
pairs of steps that leave a piece and then a strip are bounded.

## Main results

* `SharedLemmas.Quantum.Lattice.pairwise_disjoint_conePiece`,
  `SharedLemmas.Quantum.Lattice.pairwise_disjoint_coneStrip`.
* `SharedLemmas.Quantum.Lattice.exists_sum_weight_cuts_le`: the bound.
-/

open SharedLemmas Quantum.Lattice
open Finset

namespace SharedLemmas.Quantum.Lattice

variable {s : ℝ}

open scoped Classical in
/-- The quadrant of a site. -/
noncomputable def quadrantOf (p : Fin 2 → ℤ) : Fin 4 :=
  if p ∈ upperHalf then (if p ∈ leftHalf then 0 else 1) else if p ∈ leftHalf then 2 else 3

/-- A site lies in the quadrant of its signs alone. -/
theorem quadrantOf_eq {p : Fin 2 → ℤ} {i : Fin 4} (h : p ∈ quadrant i) : quadrantOf p = i := by
  obtain ⟨hr, hd⟩ := mem_halves p
  fin_cases i <;> simp_all [quadrant, quadrantOf]

/-- The pieces are pairwise disjoint. -/
theorem pairwise_disjoint_conePiece (hs : 0 < s) :
    Pairwise (Function.onFun Disjoint (conePiece s)) := by
  classical
  intro i j hij
  refine Set.disjoint_left.2 fun p hp hp' => hij ?_
  let f : Fin 2 ⊕ Fin 4 ⊕ Fin 2 :=
    if p ∈ slopeCone (s / 2) then .inl (if p ∈ leftHalf then 0 else 1)
    else if p ∈ slopeCone s then .inr (.inl (quadrantOf p))
    else .inr (.inr (if p ∈ upperHalf then 0 else 1))
  have key : ∀ k, p ∈ conePiece s k → f = k := fun k hk => by
    have hm : p ∈ slopeCone (s / 2) → p ∈ slopeCone s := fun h => slopeCone_mono (by linarith) h
    obtain ⟨hr, hd⟩ := mem_halves p
    rcases k with k | k | k
    · fin_cases k <;> simp_all [f, conePiece]
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hk
      simp [f, h1, h2, quadrantOf_eq h3]
    · obtain ⟨h1, h2⟩ := hk
      have h1' : p ∉ slopeCone (s / 2) := fun h => h1 (hm h)
      fin_cases k <;> simp_all [f]
  exact (key i hp).symm.trans (key j hp')

/-- The strips, without their outside. -/
def coneStrips (s : ℝ) (i : Fin 4 ⊕ Fin 4) : Set (Fin 2 → ℤ) := coneStrip s (i.map id Sum.inl)

/-- The strips are pairwise disjoint. -/
theorem pairwise_disjoint_coneStrip (hs : 0 < s) :
    Pairwise (Function.onFun Disjoint (coneStrips s)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun p hp hp' => hij ?_
  have hlt : p ∈ slopeCone (3 * s / 4) → p ∈ slopeCone (7 * s / 8) := fun h =>
    slopeCone_mono (by linarith) h
  rcases i with i | i <;> rcases j with j | j
  · exact congrArg _ ((quadrantOf_eq hp.2).symm.trans (quadrantOf_eq hp'.2))
  · exact absurd (hlt hp.1.1) hp'.1.2
  · exact absurd (hlt hp'.1.1) hp.1.2
  · exact congrArg _ ((quadrantOf_eq hp.2).symm.trans (quadrantOf_eq hp'.2))

/-- The middle of each strip. -/
def coneCore (s : ℝ) : Fin 4 ⊕ Fin 4 → Set (Fin 2 → ℤ)
  | .inl i => (slopeCone (5 * s / 8) \ slopeCone (3 * s / 8)) ∩ quadrant i
  | .inr i => (slopeCone (3 * s / 2) \ slopeCone (15 * s / 16)) ∩ quadrant i

/-- The part of a ring in a quadrant is far from the complement of that of a wider ring. -/
theorem farApart_ring_quadrant {a b a' b' : ℝ} (ha' : 0 < a') (h1 : a' < a) (h2 : a ≤ b)
    (h3 : b < b') (i : Fin 4) :
    FarApart ((slopeCone b \ slopeCone a) ∩ quadrant i)
      ((slopeCone b' \ slopeCone a') ∩ quadrant i)ᶜ := by
  have hU : FarApart (slopeCone b \ slopeCone a) (slopeCone b')ᶜ :=
    (farApart_slopeCone_compl (by linarith) h3).mono Set.sdiff_subset subset_rfl
  have hL : FarApart (slopeCone b \ slopeCone a) (slopeCone a') :=
    (farApart_slopeCone_compl ha'.le h1).symm.mono (fun _ h => h.2) subset_rfl
  obtain ⟨hl, hr⟩ := farApart_cone_halfPlane b
  obtain ⟨hd, hu⟩ := farApart_compl_cone_halfPlane (t := a) (by linarith)
  have key : ∀ {S S' : Set (Fin 2 → ℤ)},
      FarApart ((slopeCone b \ slopeCone a) ∩ quadrant i) S →
      FarApart ((slopeCone b \ slopeCone a) ∩ quadrant i) S' →
      (∀ p, p ∉ quadrant i → p ∈ S ∪ S') →
      FarApart ((slopeCone b \ slopeCone a) ∩ quadrant i)
        ((slopeCone b' \ slopeCone a') ∩ quadrant i)ᶜ :=
    fun {S S'} hS hS' hcov => by
      refine (((hU.mono Set.inter_subset_left subset_rfl).union_right
        (hL.mono Set.inter_subset_left subset_rfl)).union_right (hS.union_right hS')).mono
        subset_rfl fun p hp => ?_
      by_cases hb : p ∈ slopeCone b'
      · by_cases ha : p ∈ slopeCone a'
        · exact Or.inl (Or.inr ha)
        · exact Or.inr (hcov p fun hq => hp ⟨⟨hb, ha⟩, hq⟩)
      · exact Or.inl (Or.inl hb)
  have hm : ∀ p, p ∈ rightHalf ↔ p ∉ leftHalf := fun p => (mem_halves p).1
  have hn : ∀ p, p ∈ lowerHalf ↔ p ∉ upperHalf := fun p => (mem_halves p).2
  fin_cases i
  · exact key (hl.mono (fun p hp => ⟨hp.1.1, hp.2.2⟩) (subset_rfl : rightHalf ⊆ _))
      (hu.mono (fun p hp => ⟨hp.1.2, hp.2.1⟩) (subset_rfl : lowerHalf ⊆ _))
      fun p hp => by simp only [quadrant, Set.mem_inter_iff, Set.mem_union, hm, hn,
        Matrix.cons_val_zero, Fin.zero_eta] at hp ⊢; tauto
  · exact key (hr.mono (fun p hp => ⟨hp.1.1, hp.2.2⟩) (subset_rfl : leftHalf ⊆ _))
      (hu.mono (fun p hp => ⟨hp.1.2, hp.2.1⟩) (subset_rfl : lowerHalf ⊆ _))
      fun p hp => by simp only [quadrant, Set.mem_inter_iff, Set.mem_union, hm, hn,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one] at hp ⊢; tauto
  · exact key (hl.mono (fun p hp => ⟨hp.1.1, hp.2.2⟩) (subset_rfl : rightHalf ⊆ _))
      (hd.mono (fun p hp => ⟨hp.1.2, hp.2.1⟩) (subset_rfl : upperHalf ⊆ _))
      fun p hp => by simp only [quadrant, Set.mem_inter_iff, Set.mem_union, hm, hn,
        Matrix.cons_val, Fin.reduceFinMk] at hp ⊢; tauto
  · exact key (hr.mono (fun p hp => ⟨hp.1.1, hp.2.2⟩) (subset_rfl : leftHalf ⊆ _))
      (hd.mono (fun p hp => ⟨hp.1.2, hp.2.1⟩) (subset_rfl : upperHalf ⊆ _))
      fun p hp => by simp only [quadrant, Set.mem_inter_iff, Set.mem_union, hm, hn,
        Matrix.cons_val, Fin.reduceFinMk] at hp ⊢; tauto

/-- The middle of a strip is far from its complement. -/
theorem farApart_coneCore (hs : 0 < s) (i : Fin 4 ⊕ Fin 4) :
    FarApart (coneCore s i) (coneStrips s i)ᶜ := by
  rcases i with i | i
  · exact farApart_ring_quadrant (by linarith) (by linarith) (by linarith) (by linarith) i
  · exact farApart_ring_quadrant (by linarith) (by linarith) (by linarith) (by linarith) i

/-- Outside the middles of the strips a piece is far from the others. -/
theorem farApart_conePiece (hs : 0 < s) {i j : Fin 2 ⊕ Fin 4 ⊕ Fin 2} (hij : i ≠ j) :
    FarApart {p ∈ conePiece s j | ∀ k, p ∉ coneCore s k} (conePiece s i) := by
  obtain ⟨K₁, h₁⟩ :=
    farApart_slopeCone_compl (t := 3 * s / 8) (t' := s / 2) (by linarith) (by linarith)
  obtain ⟨K₂, h₂⟩ :=
    (farApart_slopeCone_compl (t := s / 2) (t' := 5 * s / 8) (by linarith) (by linarith)).symm
  obtain ⟨K₃, h₃⟩ :=
    farApart_slopeCone_compl (t := 15 * s / 16) (t' := s) (by linarith) (by linarith)
  obtain ⟨K₄, h₄⟩ :=
    (farApart_slopeCone_compl (t := s) (t' := 3 * s / 2) hs.le (by linarith)).symm
  obtain ⟨⟨K₅, h₅⟩, ⟨K₆, h₆⟩⟩ := farApart_cone_halfPlane s
  obtain ⟨⟨K₇, h₇⟩, ⟨K₈, h₈⟩⟩ := farApart_compl_cone_halfPlane (t := s / 2) (by linarith)
  refine ⟨|K₁| + |K₂| + |K₃| + |K₄| + |K₅| + |K₆| + |K₇| + |K₈|, fun a ha b hb => ?_⟩
  obtain ⟨haj, hcore⟩ := ha
  have hd : (0 : ℝ) ≤ 1 + dist a b := by positivity
  have fin : ∀ {K : ℝ}, ‖a‖ ≤ K * (1 + dist a b) →
      |K| ≤ |K₁| + |K₂| + |K₃| + |K₄| + |K₅| + |K₆| + |K₇| + |K₈| →
      ‖a‖ ≤ (|K₁| + |K₂| + |K₃| + |K₄| + |K₅| + |K₆| + |K₇| + |K₈|) * (1 + dist a b) :=
    fun {K} h hK => h.trans (mul_le_mul_of_nonneg_right ((le_abs_self K).trans hK) hd)
  have n1 := abs_nonneg K₁; have n2 := abs_nonneg K₂; have n3 := abs_nonneg K₃
  have n4 := abs_nonneg K₄; have n5 := abs_nonneg K₅; have n6 := abs_nonneg K₆
  have n7 := abs_nonneg K₇; have n8 := abs_nonneg K₈
  obtain ⟨q, hq⟩ := exists_mem_quadrant a
  by_cases ha₀ : a ∈ slopeCone (s / 2)
  · by_cases hb₀ : b ∈ slopeCone (s / 2)
    · -- the two halves of the inner cone
      have haS : a ∈ slopeCone s := slopeCone_mono (by linarith) ha₀
      by_cases hl : a ∈ leftHalf
      · refine fin (h₅ a ⟨haS, hl⟩ b ?_) (by linarith)
        by_contra hb'
        exact Set.disjoint_left.1 (pairwise_disjoint_conePiece hs hij) hb (by
          have hbl : b ∈ leftHalf := by simpa [leftHalf] using hb'
          rcases j with j | j | j
          · fin_cases j
            · exact ⟨hb₀, hbl⟩
            · exact absurd hl ((mem_halves a).1.1 haj.2)
          · exact absurd ha₀ haj.1.2
          · exact absurd haS haj.1)
      · refine fin (h₆ a ⟨haS, (mem_halves a).1.2 hl⟩ b ?_) (by linarith)
        by_contra hb'
        exact Set.disjoint_left.1 (pairwise_disjoint_conePiece hs hij) hb (by
          have hbl : b ∈ rightHalf := by simpa [rightHalf] using hb'
          rcases j with j | j | j
          · fin_cases j
            · exact absurd haj.2 hl
            · exact ⟨hb₀, hbl⟩
          · exact absurd ha₀ haj.1.2
          · exact absurd haS haj.1)
    · refine fin (h₁ a ?_ b hb₀) (by linarith)
      by_contra h
      exact hcore (.inl q) ⟨⟨slopeCone_mono (by linarith) ha₀, h⟩, hq⟩
  by_cases hb₀ : b ∈ slopeCone (s / 2)
  · refine fin (h₂ a ?_ b hb₀) (by linarith)
    exact fun h => hcore (.inl q) ⟨⟨h, fun h' => ha₀ (slopeCone_mono (by linarith) h')⟩, hq⟩
  by_cases ha₁ : a ∈ slopeCone s
  · by_cases hb₁ : b ∈ slopeCone s
    · -- two middle pieces
      by_cases hl : (a ∈ leftHalf ↔ b ∈ leftHalf)
      · by_cases hu : a ∈ upperHalf
        · refine fin (h₈ a ⟨ha₀, hu⟩ b ?_) (by linarith)
          by_contra hb'
          have hbu : b ∈ upperHalf := by simpa [upperHalf] using hb'
          exact Set.disjoint_left.1 (pairwise_disjoint_conePiece hs hij) hb (by
            rcases j with j | j | j
            · exact absurd haj.1 ha₀
            · refine ⟨⟨hb₁, hb₀⟩, ?_⟩
              have := haj.2
              fin_cases j <;> simp_all [quadrant, mem_halves]
            · exact absurd ha₁ haj.1)
        · refine fin (h₇ a ⟨ha₀, (mem_halves a).2.2 hu⟩ b ?_) (by linarith)
          by_contra hb'
          have hbu : b ∈ lowerHalf := by simpa [lowerHalf] using hb'
          exact Set.disjoint_left.1 (pairwise_disjoint_conePiece hs hij) hb (by
            rcases j with j | j | j
            · exact absurd haj.1 ha₀
            · refine ⟨⟨hb₁, hb₀⟩, ?_⟩
              have := haj.2
              fin_cases j <;> simp_all [quadrant, mem_halves]
            · exact absurd ha₁ haj.1)
      · by_cases hla : a ∈ leftHalf
        · exact fin (h₅ a ⟨ha₁, hla⟩ b ((mem_halves b).1.2 fun h => hl (iff_of_true hla h)))
            (by linarith)
        · exact fin (h₆ a ⟨ha₁, (mem_halves a).1.2 hla⟩ b
            (not_not.1 fun h => hl (iff_of_false hla h))) (by linarith)
    · refine fin (h₃ a ?_ b hb₁) (by linarith)
      by_contra h
      exact hcore (.inr q) ⟨⟨slopeCone_mono (by linarith) ha₁, h⟩, hq⟩
  by_cases hb₁ : b ∈ slopeCone s
  · refine fin (h₄ a ?_ b hb₁) (by linarith)
    exact fun h => hcore (.inr q) ⟨⟨h, fun h' => ha₁ (slopeCone_mono (by linarith) h')⟩, hq⟩
  -- two outer pieces
  by_cases hu : a ∈ upperHalf
  · refine fin (h₈ a ⟨ha₀, hu⟩ b ?_) (by linarith)
    by_contra hb'
    exact Set.disjoint_left.1 (pairwise_disjoint_conePiece hs hij) hb (by
      rcases j with j | j | j
      · exact absurd haj.1 ha₀
      · exact absurd haj.1.1 ha₁
      · refine ⟨hb₁, ?_⟩
        fin_cases j
        · simpa [upperHalf] using hb'
        · exact absurd hu ((mem_halves a).2.1 haj.2))
  · refine fin (h₇ a ⟨ha₀, (mem_halves a).2.2 hu⟩ b ?_) (by linarith)
    by_contra hb'
    exact Set.disjoint_left.1 (pairwise_disjoint_conePiece hs hij) hb (by
      rcases j with j | j | j
      · exact absurd haj.1 ha₀
      · exact absurd haj.1.1 ha₁
      · refine ⟨hb₁, ?_⟩
        fin_cases j
        · exact absurd haj.2 hu
        · simpa [lowerHalf] using hb')

/-- **Crossing weights of the two cuts.** -/
theorem exists_sum_weight_cuts_le (hs : 0 < s) {p : ℕ} (hp : 16 ≤ p) :
    ∃ C, ∀ T : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ)),
      (∀ x ∈ T, (∀ i, ¬(x.1 ∈ conePiece s i ∧ x.2.1 ∈ conePiece s i)) ∧
        ∀ k, ¬(x.2.1 ∈ coneStrips s k ∧ x.2.2 ∈ coneStrips s k)) →
      ∑ x ∈ T, √(((1 + dist x.1 x.2.1) ^ p)⁻¹ * ((1 + dist x.2.1 x.2.2) ^ p)⁻¹) ≤ C := by
  classical
  -- the bound of one pair of pieces and one strip, or none
  have main : ∀ t : (Fin 2 ⊕ Fin 4 ⊕ Fin 2) × (Fin 2 ⊕ Fin 4 ⊕ Fin 2) × Option (Fin 4 ⊕ Fin 4),
      ∃ C, ∀ T : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ)),
        (∀ x ∈ T, t.1 ≠ t.2.1 ∧ x.1 ∈ conePiece s t.1 ∧ x.2.1 ∈ conePiece s t.2.1 ∧
          Option.elim t.2.2 (∀ k, x.2.1 ∉ coneCore s k)
            fun k => x.2.1 ∈ coneCore s k ∧ x.2.2 ∉ coneStrips s k) →
        ∑ x ∈ T, ((1 + dist x.1 x.2.1) ^ 8)⁻¹ * ((1 + dist x.2.1 x.2.2) ^ 8)⁻¹ ≤ C := by
    rintro ⟨i, j, k⟩
    by_cases hij : i = j
    · exact ⟨0, fun T hT => le_of_eq (Finset.sum_eq_zero fun x hx => absurd hij (hT x hx).1)⟩
    rcases k with _ | k
    · obtain ⟨C, -, hC⟩ := exists_sum_weight_le le_rfl (p := 8) (S := ∅)
        (B := {p ∈ conePiece s j | ∀ k, p ∉ coneCore s k}) (V := ∅)
        (farApart_conePiece hs hij) ⟨0, fun _ h => h.elim⟩ Set.subset_union_left
      exact ⟨C, fun T hT => hC T fun x hx =>
        ⟨(hT x hx).2.1, ⟨(hT x hx).2.2.1, (hT x hx).2.2.2⟩, Set.notMem_empty _⟩⟩
    · obtain ⟨C, -, hC⟩ := exists_sum_weight_le le_rfl (p := 8) (A := conePiece s i) (U := ∅)
        ⟨0, fun _ h => h.elim⟩ (farApart_coneCore hs k) Set.subset_union_right
      exact ⟨C, fun T hT => hC T fun x hx =>
        ⟨(hT x hx).2.1, (hT x hx).2.2.2.1, (hT x hx).2.2.2.2⟩⟩
  choose C hC using main
  refine ⟨∑ t, C t, fun T hT => ?_⟩
  have hle : ∀ x ∈ T, √(((1 + dist x.1 x.2.1) ^ p)⁻¹ * ((1 + dist x.2.1 x.2.2) ^ p)⁻¹) ≤
      ((1 + dist x.1 x.2.1) ^ 8)⁻¹ * ((1 + dist x.2.1 x.2.2) ^ 8)⁻¹ := fun x _ => by
    rw [Real.sqrt_le_left (by positivity), mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
    gcongr <;> linarith [dist_nonneg (x := x.1) (y := x.2.1), dist_nonneg (x := x.2.1) (y := x.2.2)]
  refine (Finset.sum_le_sum hle).trans ?_
  have hclass : ∀ x ∈ T, ∃ t : (Fin 2 ⊕ Fin 4 ⊕ Fin 2) × (Fin 2 ⊕ Fin 4 ⊕ Fin 2) ×
      Option (Fin 4 ⊕ Fin 4), t.1 ≠ t.2.1 ∧ x.1 ∈ conePiece s t.1 ∧ x.2.1 ∈ conePiece s t.2.1 ∧
        Option.elim t.2.2 (∀ k, x.2.1 ∉ coneCore s k)
          fun k => x.2.1 ∈ coneCore s k ∧ x.2.2 ∉ coneStrips s k := fun x hx => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (iUnion_conePiece (s := s) ▸ Set.mem_univ x.1 :
      x.1 ∈ ⋃ i, conePiece s i)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (iUnion_conePiece (s := s) ▸ Set.mem_univ x.2.1 :
      x.2.1 ∈ ⋃ i, conePiece s i)
    have hij : i ≠ j := fun h => (hT x hx).1 i ⟨hi, h ▸ hj⟩
    by_cases hk : ∃ k, x.2.1 ∈ coneCore s k
    · obtain ⟨k, hk⟩ := hk
      have hsub : x.2.1 ∈ coneStrips s k := by
        rcases k with k | k
        · exact ⟨⟨slopeCone_mono (by linarith) hk.1.1,
            fun h => hk.1.2 (slopeCone_mono (by linarith) h)⟩, hk.2⟩
        · exact ⟨⟨slopeCone_mono (by linarith) hk.1.1,
            fun h => hk.1.2 (slopeCone_mono (by linarith) h)⟩, hk.2⟩
      exact ⟨(i, j, some k), hij, hi, hj, hk, fun h => (hT x hx).2 k ⟨hsub, h⟩⟩
    · exact ⟨(i, j, none), hij, hi, hj, fun k h => hk ⟨k, h⟩⟩
  choose! f hf using hclass
  rw [← Finset.sum_fiberwise T f]
  exact Finset.sum_le_sum fun t _ => hC t _ fun x hx => by
    obtain ⟨hx', rfl⟩ := Finset.mem_filter.1 hx
    exact hf x hx'

end SharedLemmas.Quantum.Lattice
