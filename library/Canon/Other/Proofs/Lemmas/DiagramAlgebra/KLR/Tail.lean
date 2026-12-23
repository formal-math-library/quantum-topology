import Canon.Other.Proofs.DiagramAlgebra.KLR.ConcatGrading
import Canon.Other.Proofs.DiagramAlgebra.KLR.DividedPower
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Spanning

/-!
# Idempotents of equally coloured tails

For a colour `i` the idempotent `tailUnit P ν i n` is the sum of the `e s` over the sequences that
end with `n` letters `i`. The corner it cuts out in `R(μ + n i)` is spanned by juxtapositions and
by the elements that pass through tails of length `n + 1`.

## Main statements

* `Canon.KLR.tailUnit_mul_mem`: the spanning of the corner.
-/

noncomputable section

namespace Canon.KLR

universe u v

open scoped TensorProduct
open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {ν : I →₀ ℕ}

/-- A list ends with `n` letters `i`. -/
def HasTail (l : List I) (i : I) (n : ℕ) : Prop :=
  n ≤ l.length ∧ ∀ q, l.length - n ≤ q → q < l.length → l[q]? = some i

variable (ν) in
/-- The sum of the idempotents of the sequences that end with `n` letters `i`. -/
def tailUnit (i : I) (n : ℕ) : KLRAlgebra P ν :=
  ∑ s : Seq ν with HasTail s.1 i n, e P s

lemma e_mul_tailUnit (s : Seq ν) (i : I) (n : ℕ) :
    e P s * tailUnit P ν i n = if HasTail s.1 i n then e P s else 0 := by
  rw [tailUnit, Finset.mul_sum, Finset.sum_filter, Finset.sum_eq_single s]
  · split_ifs <;> simp [e_mul_self]
  · intro t _ h
    split_ifs
    · exact e_mul_of_ne P h.symm
    · rfl
  · simp

lemma tailUnit_mul_e (s : Seq ν) (i : I) (n : ℕ) :
    tailUnit P ν i n * e P s = if HasTail s.1 i n then e P s else 0 := by
  rw [tailUnit, Finset.sum_mul, Finset.sum_filter, Finset.sum_eq_single s]
  · split_ifs <;> simp [e_mul_self]
  · intro t _ h
    split_ifs
    · exact e_mul_of_ne P h
    · rfl
  · simp

lemma tailUnit_mul_self (i : I) (n : ℕ) :
    tailUnit P ν i n * tailUnit P ν i n = tailUnit P ν i n := by
  conv_lhs => enter [2]; rw [tailUnit]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs => by
    rw [tailUnit_mul_e, if_pos (Finset.mem_filter.1 hs).2]

lemma tailUnit_mem_degreePiece (i : I) (n : ℕ) :
    tailUnit P ν i n ∈ degreePiece P ν 0 :=
  sum_mem fun _ _ => e_mem_degreePiece P _

/-- A tail is no longer than the number of its letters. -/
lemma tailUnit_eq_zero {i : I} {n : ℕ} (h : ν i < n) : tailUnit P ν i n = 0 := by
  refine Finset.sum_eq_zero fun s hs => absurd (Finset.mem_filter.1 hs).2 fun ht => ?_
  have hd : s.1.drop (s.1.length - n) = List.replicate n i := by
    refine List.ext_getElem? fun q => ?_
    rw [List.getElem?_drop, List.getElem?_replicate]
    split_ifs with hq
    · exact ht.2 _ (by omega) (by have := ht.1; omega)
    · exact List.getElem?_eq_none (by omega)
  have hc := (List.drop_sublist (s.1.length - n) s.1).count_le i
  rw [hd, List.count_replicate_self, ← Multiset.coe_count, s.2, Finsupp.count_toMultiset] at hc
  omega

/-- A sequence ending with `n` letters `i` is a concatenation. -/
lemma Seq.exists_eq_append {μ : I →₀ ℕ} {i : I} {n : ℕ} (u : Seq (μ + Finsupp.single i n))
    (h : HasTail u.1 i n) : ∃ s : Seq μ, u = s.append (Seq.const i n) := by
  have hlen : u.1.length = size μ + n := by simp
  have hd : u.1.drop (size μ) = List.replicate n i := by
    refine List.ext_getElem? fun q => ?_
    rw [List.getElem?_drop, List.getElem?_replicate]
    split_ifs with hq
    · exact h.2 _ (by omega) (by omega)
    · exact List.getElem?_eq_none (by omega)
  refine ⟨⟨u.1.take (size μ), ?_⟩, Seq.ext ?_⟩
  · have h1 := u.2
    rw [← List.take_append_drop (size μ) u.1, hd, ← Multiset.coe_add, map_add,
      Finsupp.toMultiset_single, Multiset.nsmul_singleton, Multiset.coe_replicate] at h1
    exact add_right_cancel h1
  · simp only [Seq.append_val, Seq.const_val, ← hd, List.take_append_drop]

lemma hasTail_append_const {μ : I →₀ ℕ} {i : I} {n : ℕ} (s : Seq μ) :
    HasTail (s.append (Seq.const i n)).1 i n := by
  refine ⟨by simp, fun q h1 h2 => ?_⟩
  simp only [Seq.append_val, Seq.const_val, List.length_append, Seq.length_eq,
    List.length_replicate] at h1 h2 ⊢
  rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate, if_pos (by simp; omega)]

lemma concatUnit_single (μ : I →₀ ℕ) (i : I) (n : ℕ) :
    concatUnit P μ (Finsupp.single i n) = tailUnit P (μ + Finsupp.single i n) i n := by
  refine (Finset.sum_congr rfl fun s _ => Fintype.sum_eq_single (Seq.const i n) fun t ht =>
    absurd (Seq.eq_const t) ht).trans ?_
  refine Finset.sum_bij (fun s _ => s.append (Seq.const i n))
    (fun s _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hasTail_append_const s⟩)
    (fun s _ s' _ h => (Seq.append_injective h).1) (fun u hu => ?_) fun s _ => rfl
  obtain ⟨s, rfl⟩ := u.exists_eq_append (Finset.mem_filter.1 hu).2
  exact ⟨s, Finset.mem_univ _, rfl⟩

/-- Diagrams whose crossings avoid a position keep the colour there. -/
lemma e_mul_mul_e_eq_zero_of_avoid {q : ℕ} {S : Set ℕ} (hS : ∀ a ∈ S, q ≠ a ∧ q ≠ a + 1)
    {b : KLRAlgebra P ν}
    (hb : b ∈ Algebra.adjoin k (Set.range (x P ν) ∪ Set.range (e P) ∪ tau P ν '' S)) :
    ∀ t u : Seq ν, t.1[q]? ≠ u.1[q]? → e P t * b * e P u = 0 := by
  induction hb using Algebra.adjoin_induction with
  | mem b hb =>
    intro t u h
    have hne : t ≠ u := fun e => h (by rw [e])
    rcases hb with (⟨a, rfl⟩ | ⟨s, rfl⟩) | ⟨a, ha, rfl⟩
    · rw [← x_mul_e, mul_assoc, e_mul_of_ne P hne, mul_zero]
    · rcases eq_or_ne t s with rfl | hts
      · rw [e_mul_self, e_mul_of_ne P hne]
      · rw [e_mul_of_ne P hts, zero_mul]
    · rw [mul_assoc, tau_mul_e, ← mul_assoc, e_mul_of_ne P, zero_mul]
      rintro rfl
      refine h ?_
      show (swapAt u.1 a)[q]? = _
      exact swapAt_getElem? u.1 (hS a ha).1 (hS a ha).2
  | algebraMap r =>
    intro t u h
    rw [← Algebra.commutes, mul_assoc, e_mul_of_ne P (fun e => h (by rw [e])), mul_zero]
  | add a b _ _ ha hb => intro t u h; rw [mul_add, add_mul, ha t u h, hb t u h, add_zero]
  | mul a b _ _ ha hb =>
    intro t u h
    rw [← mul_one a, ← sum_e P, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun w _ => ?_
    rcases eq_or_ne t.1[q]? w.1[q]? with hw | hw
    · rw [show e P t * (a * e P w * b) * e P u = e P t * a * (e P w * b * e P u) by
        simp only [mul_assoc], hb w u (hw ▸ h), mul_zero]
    · rw [show e P t * (a * e P w * b) * e P u = e P t * a * e P w * (b * e P u) by
        simp only [mul_assoc], ha t w hw, zero_mul]

/-- An algebra element on the first `m` strands keeps the colours of the others. -/
lemma e_mul_mul_e_eq_zero {m q : ℕ} (hq : m ≤ q) {b : KLRAlgebra P ν}
    (hb : b ∈ strandAlgebra P ν m) :
    ∀ t u : Seq ν, t.1[q]? ≠ u.1[q]? → e P t * b * e P u = 0 :=
  e_mul_mul_e_eq_zero_of_avoid P (S := {j | j + 1 < m})
    (fun a ha => by simp at ha; omega) hb

/-- A cycle word moves a block of colours one step to the left. -/
lemma exists_cycleWord_mul_e {m : ℕ} (hm : m < size ν) : ∀ l ≤ m, ∀ s : Seq ν,
    ∃ s' : Seq ν, cycleWord P ν m l * e P s = e P s' * cycleWord P ν m l ∧
      (∀ q, q < m - l → s'.1[q]? = s.1[q]?) ∧
      ∀ q, m - l ≤ q → q < m → s'.1[q]? = s.1[q + 1]? := by
  intro l hl
  induction l with
  | zero => exact fun s => ⟨s, by simp [cycleWord], fun q _ => rfl, fun q h1 h2 => by omega⟩
  | succ l ih =>
    intro s
    set a := m - 1 - l with ha
    obtain ⟨s', he, h0, h1⟩ := ih (by omega) (s.swap a)
    obtain ⟨l₁, l₂, c, d, hs, hla⟩ := s.exists_split₂ (a := a) (by omega)
    have hsa : (s.swap a).1[a]? = s.1[a + 1]? := by
      rw [Seq.swap_val_append hs hla, hs, hla]
      simp
    refine ⟨s', ?_, fun q hq => ?_, fun q hq hq' => ?_⟩
    · rw [cycleWord, mul_assoc, tau_mul_e, ← mul_assoc, he, mul_assoc]
    · rw [h0 q (by omega)]
      exact swapAt_getElem? s.1 (by omega) (by omega)
    · rcases eq_or_ne q a with rfl | hqa
      · rw [h0 _ (by omega), hsa]
      · rw [h1 q (by omega) hq']
        exact swapAt_getElem? s.1 (by omega) (by omega)

lemma tau_commute_cycleWord_tail {μ : I →₀ ℕ} {i : I} {n m l : ℕ} (h : size μ + l ≤ m) :
    Commute (cycleWord P (μ + Finsupp.single i n) m l) (tailUnit P _ i n) := by
  induction l with
  | zero => exact Commute.one_left _
  | succ l ih =>
    refine (ih (by omega)).mul_left ?_
    rw [← concatUnit_single]
    exact tau_mul_concatUnit P μ _ (by omega)

section spanning

variable {μ : I →₀ ℕ} {i : I} {n : ℕ}

variable (μ i n) in
/-- The juxtapositions together with what passes through a longer tail. -/
def tailSpan : Submodule k (KLRAlgebra P (μ + Finsupp.single i n)) :=
  LinearMap.range (juxtapose P μ (Finsupp.single i n) :
      KLRAlgebra P μ ⊗[k] KLRAlgebra P (Finsupp.single i n) →ₗ[k] _) ⊔
    Submodule.span k {y | ∃ a b, a * tailUnit P _ i (n + 1) * b = y}

lemma juxtapose_mem_tailSpan (z : KLRAlgebra P μ ⊗[k] KLRAlgebra P (Finsupp.single i n)) :
    juxtapose P μ _ z ∈ tailSpan P μ i n :=
  Submodule.mem_sup_left ⟨z, rfl⟩

lemma mul_mem_tailSpan (a b : KLRAlgebra P (μ + Finsupp.single i n)) :
    a * tailUnit P _ i (n + 1) * b ∈ tailSpan P μ i n :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨a, b, rfl⟩)

lemma tailSpan_mul_juxtapose {y : KLRAlgebra P (μ + Finsupp.single i n)}
    (hy : y ∈ tailSpan P μ i n) (z : KLRAlgebra P μ ⊗[k] KLRAlgebra P (Finsupp.single i n)) :
    y * juxtapose P μ _ z ∈ tailSpan P μ i n := by
  obtain ⟨_, ⟨w, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1 hy
  rw [add_mul]
  refine add_mem ?_ ?_
  · show juxtapose P μ _ w * _ ∈ _
    rw [← map_mul]
    exact juxtapose_mem_tailSpan P _
  · clear hy
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨a, b, rfl⟩ := hu; rw [mul_assoc _ b]; exact mul_mem_tailSpan P _ _
    | zero => simp
    | add u v _ _ hu hv =>
      rw [add_mul]
      exact add_mem hu hv
    | smul c u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu

/-- Dots, idempotents and crossings that avoid the boundary of the tail are juxtapositions. -/
lemma commute_tailUnit_of_mem {b : KLRAlgebra P (μ + Finsupp.single i n)}
    (hb : b ∈ strandAlgebra P _ (size μ)) :
    Commute b (tailUnit P _ i n) ∧ ∃ z, juxtapose P μ _ z = b * tailUnit P _ i n := by
  rw [← concatUnit_single]
  induction hb using Algebra.adjoin_induction with
  | mem b hb =>
    rcases hb with (⟨a, rfl⟩ | ⟨u, rfl⟩) | ⟨a, ha, rfl⟩
    · refine ⟨x_mul_concatUnit P μ _ a, ?_⟩
      rcases lt_or_ge a (size μ) with ha | ha
      · refine ⟨x P μ a ⊗ₜ 1, ?_⟩
        rw [juxtapose_tmul, map_one, Corner.val_one, leftPlacement, x, lift_mk, val_leftGen_x ha,
          mul_assoc, concatUnit_mul_self]
      · refine ⟨1 ⊗ₜ x P _ (a - size μ), ?_⟩
        rw [juxtapose_tmul, map_one, Corner.val_one, rightPlacement, x, lift_mk, val_rightGen_x,
          ← mul_assoc, ← x_mul_concatUnit, mul_assoc, concatUnit_mul_self, Nat.add_sub_cancel' ha]
    · rw [concatUnit_single]
      refine ⟨(e_mul_tailUnit P u i n).trans (tailUnit_mul_e P u i n).symm, ?_⟩
      rw [e_mul_tailUnit]
      split_ifs with h
      · obtain ⟨s, rfl⟩ := u.exists_eq_append h
        exact ⟨e P s ⊗ₜ e P _, juxtapose_e P μ _ s _⟩
      · exact ⟨0, map_zero _⟩
    · refine ⟨tau_mul_concatUnit P μ _ (Nat.ne_of_lt ha), tau P μ a ⊗ₜ 1, ?_⟩
      rw [juxtapose_tmul, map_one, Corner.val_one, leftPlacement, tau, lift_mk,
        val_leftGen_tau ha, mul_assoc, concatUnit_mul_self]
  | algebraMap r =>
    refine ⟨Algebra.commutes r _, r • (1 ⊗ₜ 1), ?_⟩
    rw [map_smul, juxtapose_one, Algebra.smul_def]
  | add a b _ _ ha hb =>
    obtain ⟨hca, za, hza⟩ := ha
    obtain ⟨hcb, zb, hzb⟩ := hb
    exact ⟨hca.add_left hcb, za + zb, by rw [map_add, hza, hzb, add_mul]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨hca, za, hza⟩ := ha
    obtain ⟨hcb, zb, hzb⟩ := hb
    refine ⟨hca.mul_left hcb, za * zb, ?_⟩
    rw [map_mul, hza, hzb, mul_assoc, ← mul_assoc (concatUnit P μ _), ← hcb.eq, mul_assoc b,
      concatUnit_mul_self, mul_assoc]

lemma exists_juxtapose_eq_cycleWord_mul {m l : ℕ} (hl : size μ + l ≤ m) :
    ∃ z, juxtapose P μ (Finsupp.single i n) z =
      cycleWord P (μ + Finsupp.single i n) m l * tailUnit P _ i n := by
  rw [← concatUnit_single]
  induction l with
  | zero => exact ⟨1 ⊗ₜ 1, by rw [juxtapose_one, cycleWord, one_mul]⟩
  | succ l ih =>
    obtain ⟨z, hz⟩ := ih (by omega)
    refine ⟨z * (1 ⊗ₜ tau P _ (m - 1 - l - size μ)), ?_⟩
    rw [map_mul, hz, juxtapose_tmul, map_one, Corner.val_one, rightPlacement, tau, lift_mk,
      val_rightGen_tau, Nat.add_sub_cancel' (by omega : size μ ≤ m - 1 - l), cycleWord]
    simp only [mul_assoc]
    rw [← mul_assoc (concatUnit P μ _) (concatUnit P μ _), concatUnit_mul_self,
      ← mul_assoc (concatUnit P μ _), ← tau_mul_concatUnit P μ _ (a := m - 1 - l) (by omega),
      mul_assoc, concatUnit_mul_self]

/-- The corner cut out by the tails of `n` letters is spanned by juxtapositions and by what
passes through tails of `n + 1` letters. -/
theorem tailUnit_mul_mem (r : KLRAlgebra P (μ + Finsupp.single i n)) :
    tailUnit P _ i n * r * tailUnit P _ i n ∈ tailSpan P μ i n := by
  suffices key : ∀ m, size μ ≤ m → m ≤ size (μ + Finsupp.single i n) →
      ∀ b ∈ strandAlgebra P (μ + Finsupp.single i n) m,
        tailUnit P _ i n * b * tailUnit P _ i n ∈ tailSpan P μ i n from
    key _ (by simp) le_rfl r (by rw [strandAlgebra_eq_top]; exact Algebra.mem_top)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _ b hb
    obtain ⟨hc, z, hz⟩ := commute_tailUnit_of_mem P hb
    rw [← hc.eq, mul_assoc, tailUnit_mul_self, ← hz]
    exact juxtapose_mem_tailSpan P z
  | succ m hm ih =>
    intro hm' b hb
    refine cycleSpan_induction P
      (C := fun y => tailUnit P _ i n * y * tailUnit P _ i n ∈ tailSpan P μ i n)
      (strandAlgebra_succ_le P m hb) (fun b hb l hl => ?_)
      fun y z hy hz => by rw [mul_add, add_mul]; exact add_mem hy hz
    rcases le_or_gt (size μ + l) m with hlm | hlm
    · obtain ⟨z, hz⟩ := exists_juxtapose_eq_cycleWord_mul P (i := i) (n := n) hlm
      have e : cycleWord P (μ + Finsupp.single i n) m l * tailUnit P (μ + Finsupp.single i n) i n =
          tailUnit P _ i n * (cycleWord P (μ + Finsupp.single i n) m l * tailUnit P _ i n) := by
        rw [← mul_assoc, ← (tau_commute_cycleWord_tail P hlm).eq, mul_assoc, tailUnit_mul_self]
      rw [mul_assoc, mul_assoc b, e, ← hz, ← mul_assoc b, ← mul_assoc, ← mul_assoc]
      exact tailSpan_mul_juxtapose P (ih (by omega) b hb) z
    rw [mul_assoc, mul_assoc]
    conv => arg 2; arg 2; arg 2; arg 2; unfold tailUnit
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine sum_mem fun s hs => ?_
    have ht := (Finset.mem_filter.1 hs).2
    have hlen : ∀ u : Seq (μ + Finsupp.single i n), u.1.length = size μ + n := fun u => by simp
    obtain ⟨s', he, -, h1⟩ := exists_cycleWord_mul_e P (m := m) (by omega) l hl s
    rw [he, ← mul_assoc, ← mul_assoc]
    by_cases hs' : HasTail s'.1 i (n + 1)
    · rw [show e P s' = tailUnit P _ i (n + 1) * e P s' by rw [tailUnit_mul_e, if_pos hs'],
        ← mul_assoc (tailUnit P _ i n * b), mul_assoc _ (e P s')]
      exact mul_mem_tailSpan P _ _
    · rw [tailUnit, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine sum_mem fun t ht' => ?_
      suffices h0 : e P t * b * e P s' = 0 by rw [h0, zero_mul]; exact zero_mem _
      have htt := (Finset.mem_filter.1 ht').2
      have hn : 1 ≤ n := by simp at hm'; omega
      by_contra hne
      refine hs' ⟨by rw [hlen]; omega, fun q hq1 hq2 => ?_⟩
      rw [hlen] at hq1 hq2
      rcases lt_or_ge q m with hqm | hqm
      · rw [h1 q (by omega) hqm]
        exact ht.2 _ (by rw [hlen]; omega) (by rw [hlen]; simp at hm'; omega)
      · rw [← not_not (a := t.1[q]? = s'.1[q]?).1 fun h =>
          hne (e_mul_mul_e_eq_zero P hqm hb t s' h)]
        exact htt.2 q (by rw [hlen]; omega) (by rw [hlen]; omega)

end spanning

end Canon.KLR

end
