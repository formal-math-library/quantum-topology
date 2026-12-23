/-
Truncated realisations of simplicial complexes.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Truncation

/-!
# Truncations at marked vertices

Let `A` be a set of vertices of a complex of dimension at most three, at most one in each face.
The truncation at `b` is where no vertex of `A` weighs more than `b`.  With the other vertices in
their order, the band between two levels of a vertex `a` of `A` is a prism with staircase pieces.
In the tail sums of the other weights these pieces are closed formulas: the map to the lower level
is `P ↦ min (s P) (P + D)` on tails, and the weights of the upper end have tails
`min (P / (1 - b)) q`, which also shows that the staircase is a triangulation.

## Main definitions and results

* `LowDimensionalTopology.Tower.exists_complex_truncation`: a triangulation of the truncation with boundedly
  many simplices.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {A : Finset (Fin n)} {b c : ℝ}
  {x : Fin n → ℝ}

section staircase

/-- A vertex of the staircase: the bottom or the top end over the second component. -/
def stairPoint (b : ℝ) (p : Option (Fin n) × Fin n) : Fin n → ℝ :=
  p.1.elim (Pi.single p.2 1) fun a => (1 - b) • Pi.single p.2 1 + b • Pi.single a 1

/-- The vertices of a simplex of the staircase: they lie over one face and no bottom vertex is
higher in the order than a top one. -/
structure IsStair (K : AbstractSimplicialComplex (Fin n)) (A : Finset (Fin n))
    (σ : Finset (Option (Fin n) × Fin n)) : Prop where
  notMem : ∀ p ∈ σ, p.2 ∉ A
  mem : ∀ p ∈ σ, ∀ a ∈ p.1, a ∈ A
  mono : ∀ p ∈ σ, ∀ q ∈ σ, p.1 = none → q.1 ≠ none → p.2 ≤ q.2
  face : ∃ F ∈ K.faces, ∀ p ∈ σ, p.2 ∈ F ∧ ∀ a ∈ p.1, a ∈ F

theorem IsStair.subset {σ τ : Finset (Option (Fin n) × Fin n)} (h : IsStair K A σ) (hτ : τ ⊆ σ) :
    IsStair K A τ :=
  ⟨fun p hp => h.notMem p (hτ hp), fun p hp => h.mem p (hτ hp),
    fun p hp q hq => h.mono p (hτ hp) q (hτ hq),
    let ⟨F, hF, hp⟩ := h.face; ⟨F, hF, fun p hpσ => hp p (hτ hpσ)⟩⟩

theorem IsStair.card_le (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1)
    (hK : ∀ s ∈ K.faces, s.card ≤ 4) {σ : Finset (Option (Fin n) × Fin n)} (h : IsStair K A σ) :
    σ.card ≤ 4 := by
  classical
  obtain ⟨F, hF, hp⟩ := h.face
  -- a vertex with both ends stands for itself and for the vertex of `A`
  let f : Option (Fin n) × Fin n → Fin n := fun p =>
    if (none, p.2) ∈ σ then p.1.getD p.2 else p.2
  refine (Finset.card_le_card_of_injOn f (fun p hpσ => ?_) fun p hpσ q hqσ hpq => ?_).trans
    (hK F hF)
  · rcases p with ⟨_ | a, v⟩ <;> simp only [f] <;> split_ifs
    exacts [(hp _ hpσ).1, (hp _ hpσ).1, (hp _ hpσ).2 a rfl, (hp _ hpσ).1]
  · rcases p with ⟨_ | a, v⟩ <;> rcases q with ⟨_ | a', v'⟩ <;> simp only [f] at hpq
    · simp only [Option.getD_none, ite_self] at hpq
      exact Prod.ext rfl hpq
    · simp only [Option.getD_none, ite_self, Option.getD_some] at hpq
      split_ifs at hpq with h'
      · exact absurd (h.mem _ hqσ a' rfl) (hpq ▸ h.notMem _ hpσ)
      · exact absurd (hpq ▸ hpσ) h'
    · simp only [Option.getD_none, ite_self, Option.getD_some] at hpq
      split_ifs at hpq with h'
      · exact absurd (h.mem _ hpσ a rfl) (hpq.symm ▸ h.notMem _ hqσ)
      · exact absurd (hpq.symm ▸ hqσ) h'
    · obtain rfl : a = a' := Finset.card_le_one.1 (hA F hF) a
        (Finset.mem_inter.2 ⟨(hp _ hpσ).2 a rfl, h.mem _ hpσ a rfl⟩) a'
        (Finset.mem_inter.2 ⟨(hp _ hqσ).2 a' rfl, h.mem _ hqσ a' rfl⟩)
      simp only [Option.getD_some] at hpq
      split_ifs at hpq with h₁ h₂
      · exact Prod.ext rfl (le_antisymm (h.mono (none, v) h₁ (some a, v') hqσ rfl (by simp))
          (h.mono (none, v') h₂ (some a, v) hpσ rfl (by simp)))
      · exact absurd (h.mem _ hpσ a rfl) (hpq.symm ▸ h.notMem _ hqσ)
      · exact absurd (h.mem _ hpσ a rfl) (hpq ▸ h.notMem _ hpσ)
      · exact Prod.ext rfl hpq

/-- Weights on a stair. -/
structure IsStairWeight (σ : Finset (Option (Fin n) × Fin n))
    (w : Option (Fin n) × Fin n → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ w p
  zero : ∀ p ∉ σ, w p = 0
  sum : ∑ p, w p = 1

variable {σ τ : Finset (Option (Fin n) × Fin n)} {w w' : Option (Fin n) × Fin n → ℝ}

/-- The weights of the top ends over a vertex. -/
def topWeight (w : Option (Fin n) × Fin n → ℝ) (v : Fin n) : ℝ := ∑ a, w (some a, v)

theorem IsStair.weight_zero_of_mem (h : IsStair K A σ) (hw : IsStairWeight σ w) {v : Fin n}
    (hv : v ∈ A) (o : Option (Fin n)) : w (o, v) = 0 :=
  hw.zero _ fun hp => h.notMem _ hp hv

theorem IsStair.weight_zero_of_notMem (h : IsStair K A σ) (hw : IsStairWeight σ w) {a : Fin n}
    (ha : a ∉ A) (v : Fin n) : w (some a, v) = 0 :=
  hw.zero _ fun hp => ha (h.mem _ hp a rfl)

theorem IsStair.apply_of_notMem (h : IsStair K A σ) (hw : IsStairWeight σ w) {v : Fin n}
    (hv : v ∉ A) :
    (∑ p, w p • stairPoint b p) v = w (none, v) + (1 - b) * topWeight w v := by
  rw [Finset.sum_apply, Fintype.sum_prod_type, Fintype.sum_option, topWeight, Finset.mul_sum]
  congr 1
  · simp [stairPoint, Pi.single_apply]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rcases eq_or_ne v a with rfl | hne
    · simp [h.weight_zero_of_notMem hw hv]
    · rw [Finset.sum_eq_single v (fun u _ hu => by simp [stairPoint, hu.symm, hne])
        (by simp)]
      simp [stairPoint, hne, mul_comm]

theorem IsStair.apply_of_mem (h : IsStair K A σ) (hw : IsStairWeight σ w) {a : Fin n}
    (ha : a ∈ A) : (∑ p, w p • stairPoint b p) a = b * ∑ v, w (some a, v) := by
  rw [Finset.sum_apply, Fintype.sum_prod_type, Fintype.sum_option,
    Finset.sum_eq_zero fun u _ => ?_, zero_add, Finset.sum_eq_single a (fun a' _ hne => ?_)
      (by simp),
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rcases eq_or_ne a u with rfl | hne
    · simp [h.weight_zero_of_mem hw ha]
    · simp [stairPoint, hne, mul_comm]
  · refine Finset.sum_eq_zero fun u _ => ?_
    rcases eq_or_ne a u with rfl | hne'
    · simp [h.weight_zero_of_mem hw ha]
    · simp [stairPoint, hne', Ne.symm hne]
  · rcases eq_or_ne a u with rfl | hne
    · simp [h.weight_zero_of_mem hw ha]
    · simp [stairPoint, hne]

theorem IsStair.mem_truncation (h : IsStair K A σ) (hw : IsStairWeight σ w) (hb : 0 < b)
    (hb1 : b < 1) : ∑ p, w p • stairPoint b p ∈ truncation K A b := by
  obtain ⟨F, hF, hp⟩ := h.face
  have hpt : ∀ (p : Option (Fin n) × Fin n) (i : Fin n), 0 ≤ stairPoint b p i := fun p i => by
    rcases p with ⟨_ | a, v⟩ <;> simp [stairPoint, Pi.single_apply] <;> split_ifs <;>
      linarith
  refine ⟨mem_stdRealization_iff.2 ⟨F, hF, fun i => ?_, ?_, fun i hi => ?_⟩, fun a ha => ?_⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hw.nonneg p) (hpt p i)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, ← hw.sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum]
    rcases p with ⟨_ | a, v⟩ <;> simp [stairPoint, Finset.sum_add_distrib, ← Finset.mul_sum]
  · rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hpσ : p ∈ σ
    · obtain ⟨h1, h2⟩ := hp p hpσ
      have hiv : i ≠ p.2 := fun e => hi (e ▸ h1)
      rcases p with ⟨_ | a, v⟩
      · simp [stairPoint, hiv]
      · have hia : i ≠ a := fun e => hi (e ▸ h2 a rfl)
        simp [stairPoint, hiv, hia]
    · simp [hw.zero p hpσ]
  · rw [h.apply_of_mem hw ha]
    refine mul_le_of_le_one_right hb.le ?_
    rw [← hw.sum, Fintype.sum_prod_type, Fintype.sum_option]
    exact (Finset.single_le_sum (f := fun a => ∑ v, w (some a, v))
      (fun a _ => Finset.sum_nonneg fun v _ => hw.nonneg _) (Finset.mem_univ a)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun v _ => hw.nonneg _))

theorem IsStair.tail_topWeight (h : IsStair K A σ) (hw : IsStairWeight σ w) (hb : 0 < b)
    (hb1 : b < 1) (k : ℕ) :
    tailWeight A k (topWeight w) = min (tailWeight A k (∑ p, w p • stairPoint b p) / (1 - b))
      ((∑ a ∈ A, (∑ p, w p • stairPoint b p) a) / b) := by
  set x := ∑ p, w p • stairPoint b p
  have htop : ∀ v, 0 ≤ topWeight w v := fun v => Finset.sum_nonneg fun a _ => hw.nonneg _
  have hP : tailWeight A k x = tailWeight A k (fun v => w (none, v)) +
      (1 - b) * tailWeight A k (topWeight w) := by
    simp only [tailWeight_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v hv => h.apply_of_notMem hw (Finset.mem_filter.1 hv).2.1
  have hQ : (∑ a ∈ A, x a) / b = tailWeight A 0 (topWeight w) := by
    rw [Finset.sum_congr rfl fun a ha => h.apply_of_mem hw ha, ← Finset.mul_sum,
      mul_div_cancel_left₀ _ hb.ne', Finset.sum_comm, tailWeight_apply]
    refine (Finset.sum_congr rfl fun v _ => Finset.sum_subset (Finset.subset_univ A)
      fun a _ ha => h.weight_zero_of_notMem hw ha v).trans ?_
    refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, zero_le, not_true,
      imp_false, not_not] at hv
    exact Finset.sum_eq_zero fun a _ => h.weight_zero_of_mem hw hv _
  rw [hP, hQ]
  have hα : 0 ≤ tailWeight A k fun v => w (none, v) := tailWeight_nonneg (fun v => hw.nonneg _) k
  have h1 : tailWeight A k (topWeight w) ≤
      (tailWeight A k (fun v => w (none, v)) + (1 - b) * tailWeight A k (topWeight w)) / (1 - b) :=
          by
    rw [le_div_iff₀ (by linarith)]; linarith
  by_cases hex : ∃ v : Fin n, k ≤ v.val ∧ w (none, v) ≠ 0
  · obtain ⟨v, hkv, hv⟩ := hex
    have e : tailWeight A 0 (topWeight w) = tailWeight A k (topWeight w) := by
      simp only [tailWeight_apply]
      refine (Finset.sum_subset (fun u hu => by
        simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, hu.2.1, by omega⟩) fun u hu hu' => ?_).symm
      refine Finset.sum_eq_zero fun a _ => hw.zero _ fun hp => ?_
      have h2 := h.mono (none, v) (not_not.1 fun hn => hv (hw.zero _ hn)) (some a, u) hp rfl
        (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hu hu'
      exact absurd (hu' hu.1) (not_lt.2 (hkv.trans h2))
    rw [e, min_eq_right h1]
  · push Not at hex
    have e : (tailWeight A k fun v => w (none, v)) = 0 := by
      rw [tailWeight_apply]
      exact Finset.sum_eq_zero fun v hv => hex v (Finset.mem_filter.1 hv).2.2
    rw [e, zero_add, mul_div_cancel_left₀ _ (by linarith : (1 : ℝ) - b ≠ 0)]
    exact (min_eq_left (tailWeight_anti htop (Nat.zero_le k))).symm

/-- A point has one system of weights. -/
theorem IsStair.weight_unique (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1) (hb : 0 < b) (hb1 : b < 1)
    (h : IsStair K A σ) (hw : IsStairWeight σ w) (h' : IsStair K A τ) (hw' : IsStairWeight τ w')
    (e : ∑ p, w p • stairPoint b p = ∑ p, w' p • stairPoint b p) : w = w' := by
  set x := ∑ p, w p • stairPoint b p with hx
  have htop : ∀ v, topWeight w v = topWeight w' v := fun v => by
    by_cases hv : v ∈ A
    · simp [topWeight, h.weight_zero_of_mem hw hv, h'.weight_zero_of_mem hw' hv]
    · have e1 : ∀ k, tailWeight A k (topWeight w) = tailWeight A k (topWeight w') := fun k => by
        rw [h.tail_topWeight hw hb hb1, h'.tail_topWeight hw' hb hb1, ← hx, e]
      have := e1 v
      rw [tailWeight_succ, tailWeight_succ, e1 (v + 1), if_neg hv, if_neg hv] at this
      linarith
  have hxK := (h.mem_truncation hw hb hb1).1
  have hpos : ∀ {σ w}, IsStair K A σ → IsStairWeight σ w → x = ∑ p, w p • stairPoint b p →
      ∀ a v, w (some a, v) ≠ 0 → a ∈ A ∧ x a ≠ 0 ∧ topWeight w v = w (some a, v) := by
    intro σ w h hw ex a v hne
    have hsupp : ∀ a v, w (some a, v) ≠ 0 → a ∈ A ∧ x a ≠ 0 := fun a v hne => by
      have ha : a ∈ A := not_not.1 fun ha => hne (h.weight_zero_of_notMem hw ha v)
      refine ⟨ha, ?_⟩
      rw [ex, h.apply_of_mem hw ha]
      refine mul_ne_zero hb.ne' fun h0 => hne ?_
      exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hw.nonneg _).1 h0 v (Finset.mem_univ v)
    refine ⟨(hsupp a v hne).1, (hsupp a v hne).2, Finset.sum_eq_single a (fun a' _ ha' => ?_)
      (by simp)⟩
    by_contra h0
    exact ha' (eq_of_weight_ne_zero hA hxK (hsupp a' v h0).1 (hsupp a v hne).1 (hsupp a' v h0).2
      (hsupp a v hne).2)
  funext ⟨o, v⟩
  rcases o with _ | a
  · by_cases hv : v ∈ A
    · rw [h.weight_zero_of_mem hw hv, h'.weight_zero_of_mem hw' hv]
    · have e1 := congrFun e v
      rw [hx, h.apply_of_notMem hw hv, h'.apply_of_notMem hw' hv, htop v] at e1
      linarith
  · by_contra hne
    rcases eq_or_ne (w (some a, v)) 0 with h0 | h0
    · have h0' : w' (some a, v) ≠ 0 := fun h' => hne (h0.trans h'.symm)
      obtain ⟨ha, hxa, ht⟩ := hpos h' hw' e a v h0'
      have hz : topWeight w v = 0 := Finset.sum_eq_zero fun a' _ => by
        by_contra h1
        obtain ⟨ha', hxa', -⟩ := hpos h hw hx a' v h1
        obtain rfl := eq_of_weight_ne_zero hA hxK ha' ha hxa' hxa
        exact h1 h0
      rw [htop v, ht] at hz
      exact h0' hz
    · obtain ⟨ha, hxa, ht⟩ := hpos h hw hx a v h0
      have h1 : topWeight w' v = w' (some a, v) := Finset.sum_eq_single a (fun a' _ ha' => by
        by_contra h1
        obtain ⟨ha'', hxa', -⟩ := hpos h' hw' e a' v h1
        exact ha' (eq_of_weight_ne_zero hA hxK ha'' ha hxa' hxa)) (by simp)
      exact hne (by rw [← h1, ← htop v, ht])

theorem IsStair.injOn_stairPoint (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1) (hb : 0 < b)
    (hb1 : b < 1) (h : IsStair K A σ) (h' : IsStair K A τ) {p q : Option (Fin n) × Fin n}
    (hp : p ∈ σ) (hq : q ∈ τ) (e : stairPoint b p = stairPoint b q) : p = q := by
  classical
  have hw : ∀ r : Option (Fin n) × Fin n, IsStairWeight {r} fun s => if s = r then 1 else 0 :=
    fun r => ⟨fun s => by split_ifs <;> norm_num, fun s hs => if_neg (by simpa using hs),
      by simp⟩
  have := congrFun (IsStair.weight_unique hA hb hb1 (h.subset (Finset.singleton_subset_iff.2 hp))
    (hw p) (h'.subset (Finset.singleton_subset_iff.2 hq)) (hw q) (by simpa [ite_smul] using e)) p
  by_contra hne
  simp [hne] at this

open scoped Classical in
/-- The points of the simplex of a stair have weights on it. -/
theorem IsStair.exists_weight (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1) (hb : 0 < b) (hb1 : b < 1)
    (h : IsStair K A σ)
    (hx : x ∈ convexHull ℝ (↑(σ.image (stairPoint b)) : Set (Fin n → ℝ))) :
    ∃ w, IsStairWeight σ w ∧ ∑ p, w p • stairPoint b p = x := by
  obtain ⟨W, hW, hsum, hval⟩ := Finset.mem_convexHull'.1 hx
  have hinj : Set.InjOn (stairPoint b) σ := fun p hp q hq => h.injOn_stairPoint hA hb hb1 h hp hq
  rw [Finset.sum_image hinj] at hsum hval
  refine ⟨fun p => if p ∈ σ then W (stairPoint b p) else 0, ⟨fun p => ?_, fun p hp => if_neg hp,
    by rwa [Finset.sum_ite_mem, Finset.univ_inter]⟩, ?_⟩
  · split_ifs with hp
    · exact hW _ (Finset.mem_image_of_mem _ hp)
    · exact le_rfl
  · simp only [ite_smul, zero_smul]
    rwa [Finset.sum_ite_mem, Finset.univ_inter]

theorem sum_mem_convexHull (hw : IsStairWeight σ w) {u : Set (Fin n → ℝ)}
    (hu : ∀ p, w p ≠ 0 → stairPoint b p ∈ u) :
    ∑ p, w p • stairPoint b p ∈ convexHull ℝ u := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun p => w p ≠ 0)
    fun p _ hp h0 => hp (by rw [h0, zero_smul])]
  exact (convex_convexHull ℝ u).sum_mem (fun p _ => hw.nonneg p)
    (by rw [Finset.sum_filter_ne_zero]; exact hw.sum)
    fun p hp => subset_convexHull ℝ u (hu p (Finset.mem_filter.1 hp).2)

/-- A point of the truncation has weights on the stair of their support. -/
theorem exists_stair (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1) (hb : 0 < b) (hb1 : b < 1)
    (hx : x ∈ truncation K A b) :
    ∃ σ w, IsStair K A σ ∧ IsStairWeight σ w ∧ ∑ p, w p • stairPoint b p = x ∧
      ∀ a ∈ A, x a = b → ∀ p ∈ σ, p.1 = some a := by
  classical
  obtain ⟨F, hF, hnn, hsum, hz⟩ := mem_stdRealization_iff.1 hx.1
  set q := (∑ a ∈ A, x a) / b with hq
  have hq0 : 0 ≤ q := div_nonneg (Finset.sum_nonneg fun a _ => hnn a) hb.le
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one hb]
    by_cases he : ∃ a ∈ A, x a ≠ 0
    · obtain ⟨a, ha, hne⟩ := he
      rw [Finset.sum_eq_single_of_mem a ha fun a' ha' hne' => not_not.1 fun h' =>
        hne' (eq_of_weight_ne_zero hA hx.1 ha' ha h' hne)]
      exact hx.2 a ha
    · push Not at he
      rw [Finset.sum_eq_zero he]; exact hb.le
  set G : ℕ → ℝ := fun k => min (tailWeight A k x / (1 - b)) q with hG
  set β : Fin n → ℝ := fun v => G v - G (v + 1) with hβ
  have h1b : (0 : ℝ) < 1 - b := by linarith
  have hβ0 : ∀ v, 0 ≤ β v := fun v => sub_nonneg.2 (min_le_min
    (div_le_div_of_nonneg_right (tailWeight_anti hnn (Nat.le_succ v.val)) h1b.le) le_rfl)
  have hβA : ∀ v ∈ A, β v = 0 := fun v hv => by simp [hβ, hG, tailWeight_succ v x, hv]
  have hβle : ∀ v, v ∉ A → (1 - b) * β v ≤ x v ∧ ((1 - b) * β v ≠ x v → G v = q) := fun v hv => by
    have h1 := tailWeight_succ (A := A) v x
    rw [if_neg hv] at h1
    simp only [hβ, hG, h1]
    rcases le_total ((x v + tailWeight A (v + 1) x) / (1 - b)) q with h2 | h2
    · have h3 : tailWeight A (v + 1) x / (1 - b) ≤ q := le_trans
        (div_le_div_of_nonneg_right (by linarith [hnn v]) h1b.le) h2
      rw [min_eq_left h2, min_eq_left h3, ← sub_div, mul_div_cancel₀ _ h1b.ne']
      simp
    · rw [min_eq_right h2]
      refine ⟨?_, fun _ => rfl⟩
      rcases le_total (tailWeight A (v + 1) x / (1 - b)) q with h3 | h3
      · rw [min_eq_left h3]
        rw [le_div_iff₀ h1b] at h2
        rw [mul_sub, mul_div_cancel₀ _ h1b.ne']
        linarith
      · rw [min_eq_right h3]; simp [hnn v]
  have hsumβ : ∑ v, β v = q := by
    rw [sum_sub_succ G]
    simp only [hG, tailWeight_of_le le_rfl, zero_div, min_eq_left hq0, sub_zero]
    refine min_eq_right ((le_div_iff₀ h1b).2 ?_)
    have h2 := tailWeight_zero_add (A := A) x
    rw [show ∑ a ∈ A, x a = q * b by rw [hq, div_mul_cancel₀ _ hb.ne'], hsum] at h2
    linarith
  let w : Option (Fin n) × Fin n → ℝ := fun p => p.1.elim
    (if p.2 ∈ A then 0 else x p.2 - (1 - b) * β p.2)
    fun a => if a ∈ A ∧ x a ≠ 0 then β p.2 else 0
  have htop : ∀ v, topWeight w v = β v := fun v => by
    by_cases he : ∃ a ∈ A, x a ≠ 0
    · obtain ⟨a, ha, hne⟩ := he
      refine (Finset.sum_eq_single a (fun a' _ hne' => ?_) (by simp)).trans (if_pos ⟨ha, hne⟩)
      exact if_neg fun h' => hne' (eq_of_weight_ne_zero hA hx.1 h'.1 ha h'.2 hne)
    · push Not at he
      have : q = 0 := by rw [hq, Finset.sum_eq_zero he, zero_div]
      refine (Finset.sum_eq_zero (s := Finset.univ) (f := fun a => w (some a, v))
        fun a _ => if_neg fun h' => h'.2 (he a h'.1)).trans ?_
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun u _ => hβ0 u).1 (hsumβ.trans this) v
        (Finset.mem_univ v)).symm
  set σ := Finset.univ.filter fun p => w p ≠ 0 with hσ
  have hpσ : ∀ {p}, p ∈ σ ↔ w p ≠ 0 := by simp [hσ]
  have hnot : ∀ o v, w (o, v) ≠ 0 → v ∉ A := fun o v h hv => h (by
    rcases o with _ | a
    · simp [w, hv]
    · simp [w, hβA v hv])
  have hstair : IsStair K A σ := by
    refine ⟨fun p hp => hnot p.1 p.2 (hpσ.1 hp), fun p hp a ha => ?_,
      fun p hp p' hp' h0 h1 => ?_, F, hF, fun p hp => ⟨?_, fun a ha => ?_⟩⟩
    · rcases p with ⟨o, v⟩
      obtain rfl : o = some a := ha
      exact (not_not.1 fun h => hpσ.1 hp (if_neg fun h' => h h'.1))
    · rcases p with ⟨o, v⟩; rcases p' with ⟨_ | a, u⟩
      · exact absurd rfl h1
      obtain rfl : o = none := h0
      by_contra hlt
      have hv := hnot none v (hpσ.1 hp)
      have hGv := (hβle v hv).2 fun e => hpσ.1 hp (by simp [w, hv, e])
      refine hpσ.1 hp' ?_
      have hu : β u = 0 := by
        have hanti : ∀ {i j : ℕ}, i ≤ j → G j ≤ G i := fun hij => min_le_min
          (div_le_div_of_nonneg_right (tailWeight_anti hnn hij) h1b.le) le_rfl
        have e1 : G u = q := le_antisymm (min_le_right _ _) (hGv ▸ hanti (le_of_not_ge hlt))
        have e2 : G (u + 1) = q :=
          le_antisymm (min_le_right _ _) (hGv ▸ hanti (Fin.lt_def.1 (not_le.1 hlt)))
        simp [hβ, e1, e2]
      simp [w, hu]
    · rcases p with ⟨o, v⟩
      refine not_not.1 fun hvF => hpσ.1 hp ?_
      have hv := hnot o v (hpσ.1 hp)
      have hx0 := hz v hvF
      have hβv : β v = 0 := by nlinarith [(hβle v hv).1, hβ0 v]
      rcases o with _ | a <;> simp [w, hx0, hβv]
    · rcases p with ⟨o, v⟩
      obtain rfl : o = some a := ha
      exact not_not.1 fun haF => hpσ.1 hp (if_neg fun h' => h'.2 (hz a haF))
  have hw : IsStairWeight σ w := by
    refine ⟨fun p => ?_, fun p hp => not_not.1 fun h => hp (hpσ.2 h), ?_⟩
    · rcases p with ⟨_ | a, v⟩ <;> simp only [w, Option.elim] <;> split_ifs with h
      exacts [le_rfl, by linarith [(hβle v h).1], hβ0 v, le_rfl]
    · rw [Fintype.sum_prod_type, Fintype.sum_option, Finset.sum_comm (s := Finset.univ)]
      simp only [show ∀ v, ∑ a, w (some a, v) = β v from htop]
      rw [hsumβ, show (∑ v, w (none, v)) = tailWeight A 0 x - (1 - b) * ∑ v, β v by
        rw [tailWeight_apply, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v ∈ A <;> simp [w, hv, hβA], hsumβ]
      have h2 := tailWeight_zero_add (A := A) x
      rw [show ∑ a ∈ A, x a = q * b by rw [hq, div_mul_cancel₀ _ hb.ne'], hsum] at h2
      linarith
  refine ⟨σ, w, hstair, hw, funext fun i => ?_, fun a ha hab p hp => ?_⟩
  · by_cases hi : i ∈ A
    · rw [hstair.apply_of_mem hw hi]
      by_cases h0 : x i = 0
      · simp [w, h0]
      · simp only [w, Option.elim, if_pos (show i ∈ A ∧ x i ≠ 0 from ⟨hi, h0⟩)]
        rw [hsumβ, hq, Finset.sum_eq_single_of_mem i hi fun a' ha' hne' => not_not.1 fun h' =>
          hne' (eq_of_weight_ne_zero hA hx.1 ha' hi h' h0), mul_div_cancel₀ _ hb.ne']
    · rw [hstair.apply_of_notMem hw hi, htop]
      simp [w, hi]
  · have hxa : x a ≠ 0 := hab ▸ hb.ne'
    rcases p with ⟨_ | a', v⟩
    · exfalso
      have hsum' := hw.sum
      rw [Fintype.sum_prod_type, Fintype.sum_option, Finset.sum_comm (s := Finset.univ)] at hsum'
      simp only [show ∀ v, ∑ a, w (some a, v) = β v from htop] at hsum'
      have hq' : q = 1 := by
        rw [hq, Finset.sum_eq_single_of_mem a ha fun a' ha' hne' => not_not.1 fun h' =>
          hne' (eq_of_weight_ne_zero hA hx.1 ha' ha h' hxa), hab, div_self hb.ne']
      rw [hsumβ, hq', add_eq_right] at hsum'
      exact hpσ.1 hp ((Finset.sum_eq_zero_iff_of_nonneg fun u _ => hw.nonneg _).1 hsum' v
        (Finset.mem_univ v))
    · have h' : a' ∈ A ∧ x a' ≠ 0 := not_not.1 fun h' => hpσ.1 hp (if_neg h')
      exact congrArg some (eq_of_weight_ne_zero hA hx.1 h'.1 ha h'.2 hxa)

open scoped Classical in
/-- **The triangulated truncation.**  The truncation is a union of boundedly many simplices that
form a complex, and its top level is the union of those which lie in it. -/
theorem exists_complex_truncation (K : AbstractSimplicialComplex (Fin n)) (A : Finset (Fin n))
    (hK : ∀ s ∈ K.faces, s.card ≤ 4) (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1) {b : ℝ}
    (hb : 0 < b) (hb1 : b < 1) :
    ∃ T : Finset (Finset (Fin n → ℝ)), T.card ≤ 100 * (n + 1) ^ 8 ∧
      (∀ s ∈ T, s.Nonempty ∧ s.card ≤ 4 ∧ AffineIndependent ℝ ((↑) : s → Fin n → ℝ) ∧
        ∀ u ⊆ s, u.Nonempty → u ∈ T) ∧
      (∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set (Fin n → ℝ)) ∩ convexHull ℝ (u : Set _) ⊆
        convexHull ℝ ((s : Set (Fin n → ℝ)) ∩ u)) ∧
      truncation K A b = ⋃ s ∈ T, convexHull ℝ (s : Set (Fin n → ℝ)) ∧
      truncation K A b ∩ {x | ∃ a ∈ A, x a = b} =
        ⋃ s ∈ T.filter (fun s => ∃ a ∈ A, ∀ x ∈ s, x a = b),
          convexHull ℝ (s : Set (Fin n → ℝ)) := by
  set S := Finset.univ.filter fun σ : Finset (Option (Fin n) × Fin n) =>
    σ.Nonempty ∧ IsStair K A σ
  set T := S.image fun σ => σ.image (stairPoint b)
  have hT : ∀ {s}, s ∈ T ↔ ∃ σ, σ.Nonempty ∧ IsStair K A σ ∧ σ.image (stairPoint b) = s := by
    simp [T, S, and_assoc]
  have hback : ∀ σ w, IsStair K A σ → IsStairWeight σ w →
      σ.image (stairPoint b) ∈ T ∧ ∑ p, w p • stairPoint b p ∈
        convexHull ℝ (↑(σ.image (stairPoint b)) : Set (Fin n → ℝ)) := fun σ w h hw => by
    refine ⟨hT.2 ⟨σ, Finset.nonempty_of_ne_empty fun he => ?_, h, rfl⟩,
      sum_mem_convexHull hw fun p hp => Finset.mem_image_of_mem _ (not_not.1 fun hn => hp (hw.zero
          p hn))⟩
    have := hw.sum
    rw [Finset.sum_eq_zero fun p _ => hw.zero p (by simp [he])] at this
    exact zero_ne_one this
  have hsub : ∀ s ∈ T, convexHull ℝ (s : Set (Fin n → ℝ)) ⊆ truncation K A b := fun s hs y hy => by
    obtain ⟨σ, -, h, rfl⟩ := hT.1 hs
    obtain ⟨w, hw, rfl⟩ := h.exists_weight hA hb hb1 hy
    exact h.mem_truncation hw hb hb1
  refine ⟨T, ?_, fun s hs => ?_, fun s hs u hu => ?_, ?_, ?_⟩
  · refine (Finset.card_image_le.trans (Finset.card_le_card (t := (Finset.range 5).biUnion fun k =>
      Finset.univ.powersetCard k) fun σ hσ => ?_)).trans (Finset.card_biUnion_le.trans ?_)
    · simp only [S, Finset.mem_filter] at hσ
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨σ.card, Nat.lt_succ_of_le (hσ.2.2.card_le hA hK), Finset.subset_univ _, rfl⟩
    · refine (Finset.sum_le_card_nsmul (Finset.range 5) _ ((n + 1) ^ 8) fun k hk => ?_).trans ?_
      · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_option,
          Fintype.card_fin]
        refine (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (show (n + 1) * n ≤ (n + 1) ^ 2
            by
          nlinarith) k).trans ?_)
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by simp at hk; omega)
      · simp only [Finset.card_range, smul_eq_mul]
        omega
  · obtain ⟨σ, hne, h, rfl⟩ := hT.1 hs
    refine ⟨hne.image _, Finset.card_image_le.trans (h.card_le hA hK), ?_, fun u hu hune => ?_⟩
    · have hind : AffineIndependent ℝ fun p : σ => stairPoint b (p : Option (Fin n) × Fin n) := by
        rw [affineIndependent_iff_of_fintype]
        intro w hw0 hw i
        rw [Finset.weightedVSub_eq_linear_combination _ hw0] at hw
        set m : ℝ := (σ.card : ℝ)
        have hm : 0 < m := Nat.cast_pos.2 hne.card_pos
        set t := 1 / (m * (1 + ∑ j, |w j|)) with ht
        have hpos : 0 < 1 + ∑ j, |w j| :=
          add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => abs_nonneg _)
        have ht0 : 0 < t := div_pos one_pos (mul_pos hm hpos)
        let W : Option (Fin n) × Fin n → ℝ := fun p => if hp : p ∈ σ then 1 / m + t * w ⟨p, hp⟩
            else 0
        let W₀ : Option (Fin n) × Fin n → ℝ := fun p => if p ∈ σ then 1 / m else 0
        have hext : ∀ (F : Option (Fin n) × Fin n → ℝ → Fin n → ℝ), (∀ p, F p 0 = 0) →
            ∑ p, F p (W p) = ∑ j : σ, F j (1 / m + t * w j) := fun F hF => by
          rw [← Finset.sum_subset (Finset.subset_univ σ) fun p _ hp => by simp [W, hp, hF],
            ← Finset.sum_coe_sort σ]
          exact Finset.sum_congr rfl fun j _ => by simp [W]
        have h1 : IsStairWeight σ W₀ := ⟨fun p => by dsimp only [W₀]; split_ifs <;> positivity,
          fun p hp => if_neg hp, by simp [W₀, Finset.sum_ite_mem, m, hm.ne']⟩
        have h2 : IsStairWeight σ W := by
          refine ⟨fun p => ?_, fun p hp => dif_neg hp, ?_⟩
          · dsimp only [W]
            split_ifs with hp
            · have h3 : |w ⟨p, hp⟩| ≤ ∑ j, |w j| :=
                Finset.single_le_sum (f := fun j => |w j|) (fun j _ => abs_nonneg _)
                    (Finset.mem_univ _)
              have h4 : t * |w ⟨p, hp⟩| ≤ 1 / m := by
                rw [ht, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hm]
                nlinarith
              nlinarith [neg_abs_le (w ⟨p, hp⟩)]
            · exact le_rfl
          · rw [← Finset.sum_subset (Finset.subset_univ σ) fun p _ hp => by simp [W, hp],
              ← Finset.sum_coe_sort σ]
            simp only [W, Finset.coe_mem, dif_pos, Subtype.coe_eta]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw0, mul_zero, add_zero]
            simp [m, hm.ne']
        have e : ∑ p, W p • stairPoint b p = ∑ p, W₀ p • stairPoint b p := by
          rw [hext (fun p r => r • stairPoint b p) (fun p => zero_smul _ _)]
          simp only [add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum, hw,
              smul_zero,
            add_zero, W₀, ite_smul, zero_smul]
          rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.smul_sum, Finset.sum_coe_sort σ]
        have := congrFun (IsStair.weight_unique hA hb hb1 h h2 h h1 e) i
        simpa [W, W₀, ht0.ne'] using this
      have := hind.range
      rw [show Set.range (fun p : σ => stairPoint b p) =
        (↑(σ.image (stairPoint b)) : Set (Fin n → ℝ)) by ext; simp] at this
      exact this
    · refine hT.2 ⟨σ.filter fun p => stairPoint b p ∈ u, ?_, h.subset (Finset.filter_subset _ _),
          ?_⟩
      · obtain ⟨y, hy⟩ := hune
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (hu hy)
        exact ⟨p, Finset.mem_filter.2 ⟨hp, hy⟩⟩
      · ext y
        simp only [Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨p, ⟨_, hp⟩, e⟩ => e ▸ hp, fun hy =>
          let ⟨p, hp, e⟩ := Finset.mem_image.1 (hu hy); ⟨p, ⟨hp, e.symm ▸ hy⟩, e⟩⟩
  · rintro y ⟨hys, hyu⟩
    obtain ⟨σ, -, h, rfl⟩ := hT.1 hs
    obtain ⟨τ, -, h', rfl⟩ := hT.1 hu
    obtain ⟨w, hw, rfl⟩ := h.exists_weight hA hb hb1 hys
    obtain ⟨w', hw', e⟩ := h'.exists_weight hA hb hb1 hyu
    obtain rfl := IsStair.weight_unique hA hb hb1 h hw h' hw' e.symm
    exact sum_mem_convexHull hw fun p hp =>
      ⟨Finset.mem_image_of_mem _ (not_not.1 fun hn => hp (hw.zero p hn)),
        Finset.mem_image_of_mem _ (not_not.1 fun hn => hp (hw'.zero p hn))⟩
  · refine Subset.antisymm (fun y hy => ?_) (iUnion₂_subset hsub)
    obtain ⟨σ, w, h, hw, rfl, -⟩ := exists_stair hA hb hb1 hy
    exact mem_iUnion₂.2 ⟨_, (hback σ w h hw).1, (hback σ w h hw).2⟩
  · refine Subset.antisymm ?_ (iUnion₂_subset fun s hs y hy => ?_)
    · rintro y ⟨hy, a, ha, hab⟩
      obtain ⟨σ, w, h, hw, rfl, htop⟩ := exists_stair hA hb hb1 hy
      refine mem_iUnion₂.2 ⟨_, Finset.mem_filter.2 ⟨(hback σ w h hw).1, a, ha, fun z hz => ?_⟩,
        (hback σ w h hw).2⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
      have hne : a ≠ p.2 := fun e => h.notMem p hp (e ▸ ha)
      simp [stairPoint, htop a ha hab p hp, hne]
    · obtain ⟨hsT, a, ha, hall⟩ := Finset.mem_filter.1 hs
      refine ⟨hsub s hsT hy, a, ha, ?_⟩
      exact (convex_hyperplane (f := fun z : Fin n → ℝ => z a) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ b
        ).convexHull_subset_iff.2 (fun z hz => hall z hz) hy

end staircase

end LowDimensionalTopology.Tower
