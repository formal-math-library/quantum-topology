/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.NormalCurve.Flip.Square

/-!
# The points of a closed curve on the two diagonals of a square

Two faces of an ideal triangulation with a common edge form a square, and a diagonal exchange
replaces this edge by the other diagonal of the square. Homotopic curves without returning pieces,
one for each of the two triangulations, have the same number of points on every edge except the
diagonals. The total number of their points on the two diagonals is the number of points on two
opposite sides of the square, plus twice the number of passages from one to the other of the
remaining two sides.

## Main statements

* `Surface.IdealTriangulation.IsDiagonalExchange.exists_ncard_eq`: the number of points of homotopic
  curves on the two diagonals.
* `Surface.IdealTriangulation.IsNormalSystem.ncard_add_ncard_le`: disjoint curves do not run through
  a square in both directions.
-/

open scoped Manifold ContDiff
open Set

/-- The sum of a periodic function over a period does not depend on the place of the period. -/
theorem Function.Periodic.sum_Ico_int {A : Type*} [AddCommMonoid A] {G : ℤ → A} {M : ℕ}
    (hG : Function.Periodic G (M : ℤ)) (s : ℤ) :
    ∑ i ∈ Finset.Ico s (s + M), G i = ∑ i ∈ Finset.Ico (0 : ℤ) M, G i := by
  rw [← Int.image_Ico_emod s M (Int.natCast_nonneg M), Finset.sum_image]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.emod_def, mul_comm]
    exact (hG.sub_int_mul_eq (i / M)).symm
  · intro i hi j hj hij
    simp only [Finset.coe_Ico, mem_Ico] at hi hj
    refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (Int.ModEq.dvd hij.symm) ?_)
    rw [abs_lt]
    constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]

/-- The sum of a periodic function over a period does not change under a shift. -/
theorem Function.Periodic.sum_Ico_int_add {A : Type*} [AddCommMonoid A] {G : ℤ → A} {M : ℕ}
    (hG : Function.Periodic G (M : ℤ)) (s : ℤ) :
    ∑ i ∈ Finset.Ico (0 : ℤ) M, G (i + s) = ∑ i ∈ Finset.Ico (0 : ℤ) M, G i := by
  rw [Finset.sum_Ico_add', zero_add, add_comm, hG.sum_Ico_int]

/-- The number of elements of a period with a property as a sum. -/
theorem Int.ncard_setOf_eq_sum (M : ℕ) (p : ℤ → Prop) [DecidablePred p] :
    {i : ℤ | 0 ≤ i ∧ i < M ∧ p i}.ncard = ∑ i ∈ Finset.Ico (0 : ℤ) M, if p i then 1 else 0 := by
  rw [← Finset.card_filter, ← ncard_coe_finset]
  congr 1
  ext i
  simp [and_assoc]

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {γ : ℝ → S} {m M : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
  {C : Set E} {u : ℤ → ℤ}

namespace IsPassage

/-- The number of points on an edge in `C` is the number of the ends of the passages on one of its
sides. -/
theorem ncard_eq_sum [DecidableEq F] (hu : IsPassage lam f a C m M u)
    (h : lam.IsCutStructure γ m t f a b y) (hper : Function.Periodic γ 1)
    (hinj : ∀ s s', γ s = γ s' → ∃ K : ℤ, s' = s + K) {q : F × Fin 3}
    (hq : lam.side q.1 q.2 ∈ C) :
    (range γ ∩ lam.edgeSet (lam.side q.1 q.2)).ncard = ∑ i ∈ Finset.Ico (0 : ℤ) M,
      ((if (f (u i), a (u i)) = q then 1 else 0) +
        if (f (u (i + 1) - 1), b (u (i + 1) - 1)) = q then 1 else 0) := by
  classical
  have hY : Function.Periodic (fun i =>
      if (f (u (i + 1) - 1), b (u (i + 1) - 1)) = q then 1 else 0) (M : ℤ) := by
    intro i
    simp only [add_right_comm i (M : ℤ) 1, hu.add, add_sub_right_comm _ (m : ℤ) 1, h.f_add, h.b_add]
  rw [hu.ncard_inter_edgeSet h hper hinj hq, Int.ncard_setOf_eq_sum, Finset.sum_add_distrib,
    ← hY.sum_Ico_int_add (-1), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := isMate u h (i - 1)
  rw [sub_add_cancel] at h1
  rw [← sub_eq_add_neg, sub_add_cancel]
  by_cases h2 : (f (u i), a (u i)) = q
  · have h3 : (f (u i - 1), b (u i - 1)) ≠ q := h2 ▸ h1.1
    rw [if_pos h2, if_neg h3, if_pos (h2 ▸ rfl)]
  · by_cases h3 : (f (u i - 1), b (u i - 1)) = q
    · rw [if_neg h2, if_pos h3, if_pos (h3 ▸ h1.2.symm)]
    · rw [if_neg h2, if_neg h3, if_neg fun h4 => h3 (h1.symm.unique ⟨h2, h4⟩)]

end IsPassage

/-- No face has two sides on the common edge of two different faces. -/
theorem eq_of_side_eq_side {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hf : f₁ ≠ f₂)
    (hd : lam.side f₁ k₁ = lam.side f₂ k₂) (g : F) (l l' : Fin 3)
    (hl : lam.side g l = lam.side f₁ k₁) (hl' : lam.side g l' = lam.side f₁ k₁) : l = l' := by
  by_contra hne
  have h0 : lam.IsMate (f₁, k₁) (f₂, k₂) := ⟨fun e => hf (congrArg Prod.fst e), hd⟩
  have h1 : lam.IsMate (g, l) (g, l') := ⟨fun e => hne (congrArg Prod.snd e), hl.trans hl'.symm⟩
  by_cases h2 : (f₁, k₁) = (g, l)
  · rw [← h2] at h1
    exact hf ((congrArg Prod.fst h2).trans (congrArg Prod.fst (h0.unique h1)).symm)
  · have h3 := h0.unique ⟨h2, hl.symm⟩
    rw [← h3] at h1
    exact hf ((congrArg Prod.fst (h0.symm.unique h1)).trans (congrArg Prod.fst h3).symm)

section Forced

variable {n : ℕ} {γ : Fin n → ℝ → S} {m : Fin n → ℕ} {t : Fin n → ℤ → ℝ} {f : Fin n → ℤ → F}
  {a b : Fin n → ℤ → Fin 3} {y : Fin n → ℤ → ℝ → Fin 3 → ℝ}

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **Disjoint curves do not run through a square in both directions.** Two faces form a square. If
a curve of a normal curve system runs from one side of the square across the common edge to the
opposite side, then these two sides have at least as many points as the other two. -/
theorem IsNormalSystem.ncard_add_ncard_le (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i)) {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (hf : f₁ ≠ f₂) (hd : lam.side f₁ k₁ = lam.side f₂ k₂) {i : Fin n} {j : ℤ}
    (hj : lam.side (f i j) (b i j) = lam.side f₁ k₁) :
    ((f i j, a i j) = (f₁, k₁ + 2) ∧ (f i (j + 1), b i (j + 1)) = (f₂, k₂ + 2) →
      ((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side f₁ (k₁ + 1))).ncard +
          ((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side f₂ (k₂ + 1))).ncard ≤
        ((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side f₁ (k₁ + 2))).ncard +
          ((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side f₂ (k₂ + 2))).ncard) ∧
    ((f i j, a i j) = (f₁, k₁ + 1) ∧ (f i (j + 1), b i (j + 1)) = (f₂, k₂ + 1) →
      ((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side f₁ (k₁ + 2))).ncard +
          ((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side f₂ (k₂ + 2))).ncard <
        ((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side f₁ (k₁ + 1))).ncard +
          ((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side f₂ (k₂ + 1))).ncard) := by
  have h0 : (lam.sideParams (⋃ i, range (γ i)) (f i j) (b i j)).ncard =
      (lam.sideParams (⋃ i, range (γ i)) (f i (j + 1)) (a i (j + 1))).ncard := by
    rw [ncard_sideParams, ncard_sideParams, (hcs i).side_eq]
  have h3 := (hcs i).sideRank_start_succ (subset_iUnion (fun i => range (γ i)) i)
    (IsNormalSystem.finite_sideParams hcs) j
  have h4 := (hn.isForcedPair hcs i j).2
  have h5 := (hn.isForcedPair hcs i (j + 1)).1
  have h6 (k : Fin 3) : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  have hb (e₁ : f i j = f₁) : b i j = k₁ := eq_of_side_eq_side hf hd f₁ _ _ (e₁ ▸ hj) rfl
  have ha (e₂ : f i (j + 1) = f₂) : a i (j + 1) = k₂ :=
    eq_of_side_eq_side hf hd f₂ _ _ (e₂ ▸ (hcs i).side_eq j ▸ hj) hd.symm
  simp only [← ncard_sideParams, Prod.ext_iff]
  refine ⟨fun ⟨⟨e₁, h1⟩, e₂, h2⟩ => ?_, fun ⟨⟨e₁, h1⟩, e₂, h2⟩ => ?_⟩ <;>
    rw [hb e₁, e₁] at h0 h3 h4 <;> rw [ha e₂, e₂] at h0 h3 h5
  · have h7 := (h4.resolve_left fun h => h6 _ (h.1.symm.trans h1)).2.2
    have h8 := (h5.resolve_left fun h => h6 _ (h.1.symm.trans h2)).2.2
    beta_reduce at h7 h8
    omega
  · have h7 := (h4.resolve_right fun h => h6 _ (h1.symm.trans h.1)).2.2
    have h8 := (h5.resolve_right fun h => h6 _ (h2.symm.trans h.1)).2.2
    beta_reduce at h7 h8
    omega

end Forced

section Exchange

variable [DecidableEq F] {T T' : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- Every face before and after a diagonal exchange has at most one side on the diagonal. -/
theorem IsDiagonalExchange.eq_of_side_notMem (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (hf : f₁ ≠ f₂) :
    (∀ g l l', T.side g l ∉ {e | e ≠ T.side f₁ k₁} → T.side g l' ∉ {e | e ≠ T.side f₁ k₁} →
      l = l') ∧
    ∀ g l l', T'.side g l ∉ {e | e ≠ T.side f₁ k₁} → T'.side g l' ∉ {e | e ≠ T.side f₁ k₁} →
      l = l' := by
  have h1 := (h.inSquare hf).2
  refine ⟨fun g l l' hl hl' => eq_of_side_eq_side hf h.2.1 g l l' (not_not.1 hl) (not_not.1 hl'),
    fun g l l' hl hl' => eq_of_side_eq_side hf h1.1 g l l' ?_ ?_⟩ <;> rw [h1.2.1]
  exacts [not_not.1 hl, not_not.1 hl']

/-- The numbers of crossings of the two diagonals on a passage through the square from the side `p`
to the side `q`. -/
private theorem crossings_eq {F : Type*} [DecidableEq F] {f₁ f₂ g₁ g₂ : F} {k₁ k₂ : Fin 3}
    (hf : f₁ ≠ f₂) (hg : g₁ = f₁ ∧ g₂ = f₂ ∨ g₁ = f₂ ∧ g₂ = f₁) {p q p' q' : F × Fin 3}
    {c c' : Prop} [Decidable c] [Decidable c']
    (hp : (p = (f₁, k₁ + 1) ∨ p = (f₂, k₂ + 2)) ∧ p'.1 = g₁ ∨
      (p = (f₁, k₁ + 2) ∨ p = (f₂, k₂ + 1)) ∧ p'.1 = g₂ ∨
        p.1 ≠ f₁ ∧ p.1 ≠ f₂ ∧ p'.1 ≠ f₁ ∧ p'.1 ≠ f₂)
    (hq : (q = (f₁, k₁ + 1) ∨ q = (f₂, k₂ + 2)) ∧ q'.1 = g₁ ∨
      (q = (f₁, k₁ + 2) ∨ q = (f₂, k₂ + 1)) ∧ q'.1 = g₂ ∨
        q.1 ≠ f₁ ∧ q.1 ≠ f₂ ∧ q'.1 ≠ f₁ ∧ q'.1 ≠ f₂)
    (h : p.1 = q.1 ∧ p.2 ≠ q.2 ∧ ¬ c ∨ p.1 ≠ q.1 ∧ c ∧ (p.1 = f₁ ∨ p.1 = f₂) ∧
      (q.1 = f₁ ∨ q.1 = f₂))
    (h' : p'.1 = q'.1 ∧ ¬ c' ∨ p'.1 ≠ q'.1 ∧ c' ∧ (p'.1 = f₁ ∨ p'.1 = f₂)) :
    ((if c then 1 else 0) + if c' then 1 else 0) =
      ((if p = (f₁, k₁ + 1) then 1 else 0) + if q = (f₁, k₁ + 1) then 1 else 0) +
        ((if p = (f₂, k₂ + 1) then 1 else 0) + if q = (f₂, k₂ + 1) then 1 else 0) +
        2 * (if p = (f₁, k₁ + 2) ∧ q = (f₂, k₂ + 2) ∨ p = (f₂, k₂ + 2) ∧ q = (f₁, k₁ + 2) then 1
          else 0) ∧
      ((if c then 1 else 0) + if c' then 1 else 0) =
      ((if p = (f₁, k₁ + 2) then 1 else 0) + if q = (f₁, k₁ + 2) then 1 else 0) +
        ((if p = (f₂, k₂ + 2) then 1 else 0) + if q = (f₂, k₂ + 2) then 1 else 0) +
        2 * (if p = (f₁, k₁ + 1) ∧ q = (f₂, k₂ + 1) ∨ p = (f₂, k₂ + 1) ∧ q = (f₁, k₁ + 1) then 1
          else 0) := by
  have h12 (k : Fin 3) : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  have hf' := hf.symm
  have h12' := fun k => (h12 k).symm
  rcases hp with ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨h1, h2, h3, h4⟩ <;>
    rcases hq with ⟨rfl | rfl, h5⟩ | ⟨rfl | rfl, h5⟩ | ⟨h5, h6, h7, h8⟩ <;>
    rcases h with ⟨h9, h10, h11⟩ | ⟨h9, h10, h11, h12⟩ <;>
    rcases h' with ⟨h13, h14⟩ | ⟨h13, h14, h15⟩ <;>
    rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp_all [Prod.ext_iff]

/-- **Homotopic curves before and after a diagonal exchange.** Together the two curves have as many
points on the two diagonals as the first one has on two opposite sides of the square, plus twice the
number of passages between the other two sides. -/
theorem IsDiagonalExchange.exists_ncard_eq (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hf : f₁ ≠ f₂)
    (hm : ∀ p : F × Fin 3, T.side p.1 p.2 ≠ T.side f₁ k₁ → ∃ q, T.IsMate p q)
    (hc : T.IsCutStructure γ m t f a b y) (hab : ∀ j, a j ≠ b j) (hγ : Continuous γ)
    (hper : Function.Periodic γ 1) (hinj : ∀ s s', γ s = γ s' → ∃ K : ℤ, s' = s + K)
    {γ' : ℝ → S} {m' : ℕ} {t' : ℤ → ℝ} {f' : ℤ → F} {a' b' : ℤ → Fin 3} {y' : ℤ → ℝ → Fin 3 → ℝ}
    (hc' : T'.IsCutStructure γ' m' t' f' a' b' y') (hab' : ∀ j, a' j ≠ b' j) (hγ' : Continuous γ')
    (hper' : Function.Periodic γ' 1) (hinj' : ∀ s s', γ' s = γ' s' → ∃ K : ℤ, s' = s + K)
    (hH : LoopHomotopic γ γ') :
    ∃ A B : ℕ, (range γ ∩ T.edgeSet (T.side f₁ k₁)).ncard +
        (range γ' ∩ T'.edgeSet (T.side f₁ k₁)).ncard =
      (range γ ∩ T.edgeSet (T.side f₁ (k₁ + 1))).ncard +
        (range γ ∩ T.edgeSet (T.side f₂ (k₂ + 1))).ncard + 2 * A ∧
      (range γ ∩ T.edgeSet (T.side f₁ k₁)).ncard +
        (range γ' ∩ T'.edgeSet (T.side f₁ k₁)).ncard =
      (range γ ∩ T.edgeSet (T.side f₁ (k₁ + 2))).ncard +
        (range γ ∩ T.edgeSet (T.side f₂ (k₂ + 2))).ncard + 2 * B ∧
      (A ≠ 0 → ∃ j, T.side (f j) (b j) = T.side f₁ k₁ ∧
        ((f j, a j) = (f₁, k₁ + 2) ∧ (f (j + 1), b (j + 1)) = (f₂, k₂ + 2) ∨
          (f j, a j) = (f₂, k₂ + 2) ∧ (f (j + 1), b (j + 1)) = (f₁, k₁ + 2))) ∧
      (B ≠ 0 → ∃ j, T.side (f j) (b j) = T.side f₁ k₁ ∧
        ((f j, a j) = (f₁, k₁ + 1) ∧ (f (j + 1), b (j + 1)) = (f₂, k₂ + 1) ∨
          (f j, a j) = (f₂, k₂ + 1) ∧ (f (j + 1), b (j + 1)) = (f₁, k₁ + 1))) := by
  classical
  have hd := h.2.1
  have hd' := (h.inSquare hf).2.1
  have hk : T'.side f₁ k₁ = T.side f₁ k₁ := (h.inSquare hf).2.2.1
  obtain ⟨hC, hC'⟩ := h.eq_of_side_notMem hf
  set C : Set E := {e | e ≠ T.side f₁ k₁}
  obtain ⟨τ, hτ⟩ := exists_readsCrossings T C
  have hτ' := hτ.of_edgeSet_eq hm h.2.2.2.1
  obtain ⟨M, u, hu⟩ := hc.exists_isPassage hab hC
  obtain ⟨M', u', hu'⟩ := hc'.exists_isPassage hab' hC'
  obtain ⟨rfl, s, hs⟩ := hu.exists_shift hτ hc hab hC hγ hper hu' hτ' hc' hab' hC' hγ' hper' hH
  obtain ⟨v, hv, hs⟩ : ∃ v, IsPassage T f a C m M' v ∧ ∀ i,
      T'.sideLetter τ (f' (u' i), a' (u' i)) = T.sideLetter τ (f (v i), a (v i)) :=
    ⟨_, hu.shift s, hs⟩
  have hY (i : ℤ) : T'.sideLetter τ (f' (u' (i + 1) - 1), b' (u' (i + 1) - 1)) =
      T.sideLetter τ (f (v (i + 1) - 1), b (v (i + 1) - 1)) := by
    rw [hτ'.sideLetter_eq (IsPassage.isMate u' hc' i).symm (hu'.side_mem (i + 1)),
      hτ.sideLetter_eq (IsPassage.isMate v hc i).symm (hv.side_mem (i + 1)), hs]
  obtain ⟨g₁, g₂, hg, hsq⟩ := h.exists_fst_eq hf hτ hτ'
  have hfst {g : F} {l : Fin 3} (hgl : T.side g l = T.side f₁ k₁) : g = f₁ ∨ g = f₂ := by
    by_contra hcon
    exact SquareChart.side_ne hf hd (fun e => hcon (.inl (congrArg Prod.fst e)))
      (fun e => hcon (.inr (congrArg Prod.fst e))) hgl
  have hfst' {g : F} {l : Fin 3} (hgl : T'.side g l = T.side f₁ k₁) : g = f₁ ∨ g = f₂ := by
    by_contra hcon
    exact SquareChart.side_ne hf hd' (fun e => hcon (.inl (congrArg Prod.fst e)))
      (fun e => hcon (.inr (congrArg Prod.fst e))) (hgl.trans hk.symm)
  -- the number of crossings of the two diagonals on a passage
  have key (i : ℤ) (p q : F × Fin 3) (hp : p = (f (v i), a (v i)))
      (hq : q = (f (v (i + 1) - 1), b (v (i + 1) - 1))) :
      ((if T.side (f (v i)) (b (v i)) = T.side f₁ k₁ then 1 else 0) +
        if T'.side (f' (u' i)) (b' (u' i)) = T.side f₁ k₁ then 1 else 0) =
      ((if p = (f₁, k₁ + 1) then 1 else 0) + if q = (f₁, k₁ + 1) then 1 else 0) +
        ((if p = (f₂, k₂ + 1) then 1 else 0) + if q = (f₂, k₂ + 1) then 1 else 0) +
        2 * (if p = (f₁, k₁ + 2) ∧ q = (f₂, k₂ + 2) ∨ p = (f₂, k₂ + 2) ∧ q = (f₁, k₁ + 2) then 1
          else 0) ∧
      ((if T.side (f (v i)) (b (v i)) = T.side f₁ k₁ then 1 else 0) +
        if T'.side (f' (u' i)) (b' (u' i)) = T.side f₁ k₁ then 1 else 0) =
      ((if p = (f₁, k₁ + 2) then 1 else 0) + if q = (f₁, k₁ + 2) then 1 else 0) +
        ((if p = (f₂, k₂ + 2) then 1 else 0) + if q = (f₂, k₂ + 2) then 1 else 0) +
        2 * (if p = (f₁, k₁ + 1) ∧ q = (f₂, k₂ + 1) ∨ p = (f₂, k₂ + 1) ∧ q = (f₁, k₁ + 1) then 1
          else 0) := by
    refine crossings_eq hf hg (hp ▸ hsq (f (v i), a (v i)) _ (hv.side_mem i) (hs i))
      (hq ▸ hsq (f (v (i + 1) - 1), b (v (i + 1) - 1)) _
        ((IsPassage.isMate v hc i).2 ▸ hv.side_mem (i + 1)) (hY i)) ?_ ?_
    · rw [hp, hq]
      refine (hv.fst_eq_or hc hab hC i).imp (fun h3 => ⟨h3.1, h3.2.1, h3.2.2⟩) fun h3 => ?_
      have h4 := not_not.1 h3.2.1
      refine ⟨h3.1, h4, hfst h4, ?_⟩
      rw [h3.2.2]
      exact hfst ((hc.side_eq (v i)).symm.trans h4)
    · exact (hu'.fst_eq_or hc' hab' hC' i).imp (fun h3 => ⟨h3.1, h3.2.2⟩) fun h3 =>
        ⟨h3.1, not_not.1 h3.2.1, hfst' (not_not.1 h3.2.1)⟩
  have hcross (l₁ l₂ : Fin 3) (h0 : ∑ i ∈ Finset.Ico (0 : ℤ) M', (if (f (v i), a (v i)) = (f₁, l₁) ∧
      (f (v (i + 1) - 1), b (v (i + 1) - 1)) = (f₂, l₂) ∨ (f (v i), a (v i)) = (f₂, l₂) ∧
        (f (v (i + 1) - 1), b (v (i + 1) - 1)) = (f₁, l₁) then 1 else 0) ≠ 0) :
      ∃ j, T.side (f j) (b j) = T.side f₁ k₁ ∧
        ((f j, a j) = (f₁, l₁) ∧ (f (j + 1), b (j + 1)) = (f₂, l₂) ∨
          (f j, a j) = (f₂, l₂) ∧ (f (j + 1), b (j + 1)) = (f₁, l₁)) := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    have h1 := (ite_ne_right_iff.1 hi).1
    rcases hv.fst_eq_or hc hab hC i with ⟨h2, -⟩ | ⟨-, h2, h3⟩
    · rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact absurd ((congrArg Prod.fst h3).symm.trans (h2.trans (congrArg Prod.fst h4))) hf
      · exact absurd ((congrArg Prod.fst h3).symm.trans (h2.trans (congrArg Prod.fst h4))) hf.symm
    · rw [h3] at h1
      exact ⟨v i, not_not.1 h2, h1⟩
  have hn₁ (l : Fin 3) (hl : k₁ + l ≠ k₁) := hv.ncard_eq_sum hc hper hinj (q := (f₁, k₁ + l)) <|
    SquareChart.side_ne hf hd (fun e => hl (congrArg Prod.snd e)) fun e => hf (congrArg Prod.fst e)
  have hn₂ (l : Fin 3) (hl : k₂ + l ≠ k₂) := hv.ncard_eq_sum hc hper hinj (q := (f₂, k₂ + l)) <|
    SquareChart.side_ne hf hd (fun e => hf (congrArg Prod.fst e).symm) fun e =>
      hl (congrArg Prod.snd e)
  rw [hv.ncard_inter_edgeSet_of_notMem hc hab hC hper hinj (not_not.2 rfl),
    hu'.ncard_inter_edgeSet_of_notMem hc' hab' hC' hper' hinj' (not_not.2 rfl),
    Int.ncard_setOf_eq_sum, Int.ncard_setOf_eq_sum, hn₁ 1 (by simp), hn₁ 2 (by simp),
    hn₂ 1 (by simp), hn₂ 2 (by simp)]
  refine ⟨_, _, ?_, ?_, hcross (k₁ + 2) (k₂ + 2), hcross (k₁ + 1) (k₂ + 1)⟩
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (key i _ _ rfl rfl).1
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (key i _ _ rfl rfl).2

end Exchange

end IdealTriangulation

end Surface
