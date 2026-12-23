import Canon.Other.Proofs.Lemmas.Manifold.Torsion.EulerAbove
import Mathlib.Data.Fintype.Card

/-!
# Flags of simplices at a core

In the faces of a triangulated three-manifold, read as ordered by inclusion, the flags have units
as incidence numbers, a gap of a flag is filled by at most two faces, and the top simplices at a
face are connected through shared facets. A flag from a vertex or an edge of a core made of cycles
to a face off it counts to zero.

## Main results

* `Canon.EndingFlag.incidence_eq_neg_one_pow`
* `Canon.IsExactAbove.eq_or_eq_of_incidence`, `Canon.IsExactAbove.forall_top_of_adjacent`
* `Canon.EndingFlag.sum_middle_eq_zero`
-/

noncomputable section

open Finset

namespace Canon

variable {ι : Type*} {lt : ι → ι → Prop} {q : ι → Prop} {m : ℕ}

namespace EndingFlag

omit q m in
theorem injective_of_isFlagFor [IsTrans ι lt] (hirr : ∀ a, ¬lt a a) {k : ℕ}
    {f : Fin (k + 1) → ι} (hf : IsFlagFor lt f) : Function.Injective f := by
  refine fun i j e => by_contra fun hne => ?_
  rcases lt_or_gt_of_ne hne with h | h
  · exact hirr (f j) (e ▸ isFlagFor_iff_liftFun.1 hf i j h)
  · exact hirr (f i) (e.symm ▸ isFlagFor_iff_liftFun.1 hf j i h)

/-- The incidence of the flag left by dropping the place `j` is the sign of `j`. -/
theorem incidence_eq_neg_one_pow [IsTrans ι lt] (hirr : ∀ a, ¬lt a a) {r s : EndingFlag lt q m}
    {k : ℕ} (hr : r.deg = k) (hs : s.deg = k + 1) (j : Fin (k + 2))
    (h : r.seq hr = s.seq hs ∘ j.succAbove) : incidence r s = (-1 : ℤ) ^ (j : ℕ) := by
  classical
  have hinj := injective_of_isFlagFor hirr (s.isFlagFor_seq hs)
  have key : ∀ i : Fin (k + 2), s.seq hs ∘ i.succAbove = r.seq hr ↔ i = j := fun i => by
    rw [h]
    exact ⟨fun e => Fin.succAbove_left_injective (funext fun l => hinj (congrFun e l)),
      fun e => by rw [e]⟩
  rw [incidence_eq hr hs, flagBoundary_single, Finsupp.add_apply, Finsupp.finsetSum_apply]
  have h0 : (Fin.tail (s.seq hs) : Fin (k + 1) → ι) = s.seq hs ∘ (0 : Fin (k + 2)).succAbove := by
    rw [Fin.succAbove_zero]
    rfl
  simp only [Finsupp.single_apply, h0, key, one_mul]
  cases j using Fin.cases with
  | zero => simp [Fin.succ_ne_zero]
  | succ j => simp [(Fin.succ_ne_zero j).symm, Fin.succ_inj]

end EndingFlag

namespace IsExactAbove

variable [Fintype ι] {deg : ι → ℕ} {d : ι → ι → ℤ} {o : ι → ℤ}
  (hE : IsExactAbove lt deg (m + 1) d o)
include hE

/-- A face of degree one below the top lies under at most two top faces. -/
theorem eq_or_eq_of_incidence {b t₁ t₂ t₃ : ι} (hb : deg b = m) (h₁ : d b t₁ ≠ 0)
    (h₂ : d b t₂ ≠ 0) (h₃ : d b t₃ ≠ 0) (hne : t₁ ≠ t₂) : t₃ = t₁ ∨ t₃ = t₂ := by
  classical
  by_contra h
  push Not at h
  have ht : ∀ {t}, d b t ≠ 0 → deg t = m + 1 := fun ht => hb ▸ hE.deg_of_incidence ht
  have ho : ∀ {t}, d b t ≠ 0 → o t ≠ 0 := fun h' => (hE.isUnit_top (ht h')).ne_zero
  let c : ι → ℤ := fun r => (if r = t₁ then o t₂ else 0) - if r = t₂ then o t₁ else 0
  have hc : ∀ r, c r ≠ 0 → r = t₁ ∨ r = t₂ := fun r hr => by
    by_contra h'
    push Not at h'
    exact hr (by simp [c, h'.1, h'.2])
  obtain ⟨e, he, hce⟩ := hE.exact b (m + 1) c
    (fun r hr => by rcases hc r hr with rfl | rfl
                    exacts [⟨hE.lt_of_incidence h₁, ht h₁⟩, ⟨hE.lt_of_incidence h₂, ht h₂⟩])
    (fun t => sum_eq_zero fun r _ => by
      by_contra h'
      obtain ⟨hr, hd⟩ := mul_ne_zero_iff.1 h'
      have hdeg := hE.deg_of_incidence hd
      have := hE.deg_le t
      rcases hc r hr with rfl | rfl
      exacts [by rw [ht h₁] at hdeg; omega, by rw [ht h₂] at hdeg; omega])
    (by simp only [c, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ,
        if_true]; ring)
  have hsum : ∀ r, c r = e b * d b r := fun r => by
    rw [hce, sum_eq_single_of_mem b (mem_univ b) fun q _ hq => ?_]
    by_contra h'
    obtain ⟨h'', hq'⟩ := he q (left_ne_zero_of_mul h')
    have := hE.deg_lt (h''.resolve_left hq)
    omega
  have h3 := hsum t₃
  simp only [c, if_neg h.1, if_neg h.2, sub_zero, zero_eq_mul, h₃, or_false] at h3
  have h1 := hsum t₁
  simp only [c, if_true, if_neg hne, sub_zero, h3, zero_mul] at h1
  exact ho h₂ h1

/-- Above a face two levels or more below the top, a set of top faces closed under sharing a facet
is empty or everything. -/
theorem forall_top_of_adjacent {v : ι} (hv : deg v < m) {Z : ι → Prop}
    (hadj : ∀ b t t', deg b = m → lt v b → d b t ≠ 0 → d b t' ≠ 0 → Z t → Z t')
    {t₀ : ι} (h₀ : Z t₀) (hv₀ : lt v t₀) (hd₀ : deg t₀ = m + 1) :
    ∀ t, lt v t → deg t = m + 1 → Z t := by
  classical
  intro t₁ hv₁ hd₁
  by_contra h₁
  let c : ι → ℤ := fun r => (if r = t₀ then o t₁ else 0) - if r = t₁ then o t₀ else 0
  have hc : ∀ r, c r ≠ 0 → lt v r ∧ deg r = m + 1 := fun r hr => by
    by_cases e₀ : r = t₀
    · exact e₀ ▸ ⟨hv₀, hd₀⟩
    by_cases e₁ : r = t₁
    · exact e₁ ▸ ⟨hv₁, hd₁⟩
    exact absurd (by simp [c, e₀, e₁]) hr
  obtain ⟨e, he, hce⟩ := hE.exact v (m + 1) c hc
    (fun t => sum_eq_zero fun r _ => by
      by_contra h'
      obtain ⟨hr, hd⟩ := mul_ne_zero_iff.1 h'
      have := hE.deg_of_incidence hd
      have := (hc r hr).2
      have := hE.deg_le t
      omega)
    (by simp only [c, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ,
        if_true]; ring)
  -- pair the chain with the top cycle cut down to the set
  have hl : ∑ r, c r * (if Z r then o r else 0) = o t₁ * o t₀ := by
    simp only [c, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ,
        if_true, h₀, h₁,
      if_false, mul_zero, sub_zero]
  have hr : ∑ r, c r * (if Z r then o r else 0) = 0 := by
    simp only [hce, sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun b _ => ?_
    rcases eq_or_ne (e b) 0 with hb | hb
    · simp [hb]
    obtain ⟨hlt, hdeg⟩ := he b hb
    have hvb : lt v b := hlt.resolve_left fun h => by subst h; omega
    simp only [mul_assoc, ← mul_sum]
    by_cases hz : ∃ r, d b r ≠ 0 ∧ Z r
    · obtain ⟨r, hbr, hZr⟩ := hz
      rw [sum_congr rfl fun r' _ => show d b r' * (if Z r' then o r' else 0) = d b r' * o r' by
        rcases eq_or_ne (d b r') 0 with h' | h'
        · simp [h']
        · rw [if_pos (hadj b r r' (by omega) hvb hbr h' hZr)], hE.incidence_cycle, mul_zero]
    · push Not at hz
      rw [sum_eq_zero fun r _ => ?_, mul_zero]
      rcases eq_or_ne (d b r) 0 with h' | h'
      · simp [h']
      · simp [hz r h']
  exact mul_ne_zero (hE.isUnit_top hd₁).ne_zero (hE.isUnit_top hd₀).ne_zero (hl ▸ hr)

end IsExactAbove

variable {V : Type*} [DecidableEq V]

/-- Between two sets whose sizes differ by two lie at most two sets. -/
theorem eq_or_eq_of_ssubset_ssubset {r z₁ z₂ z₃ s : Finset V} (hcard : s.card = r.card + 2)
    (h₁ : r ⊂ z₁ ∧ z₁ ⊂ s) (h₂ : r ⊂ z₂ ∧ z₂ ⊂ s) (h₃ : r ⊂ z₃ ∧ z₃ ⊂ s) (hne : z₁ ≠ z₂) :
    z₃ = z₁ ∨ z₃ = z₂ := by
  have key : ∀ z, r ⊂ z ∧ z ⊂ s → ∃ x ∈ s \ r, z = insert x r := fun z ⟨hrz, hzs⟩ => by
    obtain ⟨x, hxz, hxr⟩ := Finset.exists_of_ssubset hrz
    refine ⟨x, mem_sdiff.2 ⟨hzs.subset hxz, hxr⟩,
      (eq_of_subset_of_card_le (insert_subset hxz hrz.subset) ?_).symm⟩
    have := card_lt_card hzs
    rw [card_insert_of_notMem hxr]
    omega
  obtain ⟨x₁, hx₁, rfl⟩ := key z₁ h₁
  obtain ⟨x₂, hx₂, rfl⟩ := key z₂ h₂
  obtain ⟨x₃, hx₃, rfl⟩ := key z₃ h₃
  have hc : (s \ r).card = 2 := by
    rw [card_sdiff_of_subset (h₁.1.subset.trans h₁.2.subset)]
    omega
  obtain ⟨a, b, -, e⟩ := card_eq_two.1 hc
  simp only [e, mem_insert, mem_singleton] at hx₁ hx₂ hx₃
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> rcases hx₃ with rfl | rfl <;>
    simp_all

namespace EndingFlag

variable [Fintype ι] {face : ι → Finset V} {dim : ι → ℕ} {d : ι → ι → ℤ} {o : ι → ℤ}
  {C : Finset V}

open Classical in
/-- The flags from a vertex or an edge of a core of cycles to the faces off it count to zero. -/
theorem sum_middle_eq_zero (hE : IsExactAbove (fun r s => face r ⊂ face s) dim 3 d o)
    (hcore : ∀ r, face r ⊆ C → dim r ≤ 1) {r : ι}
    (hr : face r ⊆ C)
    (htwo : dim r = 0 →
      (univ.filter fun e => face r ⊂ face e ∧ face e ⊆ C).card = 2) :
    ∑ f ∈ univ.filter (fun f : EndingFlag (fun r s => face r ⊂ face s)
        (fun s => ¬face s ⊆ C) 3 => f.first = r), (-1 : ℤ) ^ f.deg = 0 := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  let G := EndingFlag (fun r s => face r ⊂ face s) (fun _ : ι => True) 3
  have hall : ∑ f ∈ univ.filter (fun f : G => f.first = r), (-1 : ℤ) ^ f.deg =
      -(-1 : ℤ) ^ dim r :=
    hE.sum_first_eq_neg_one_pow ⟨1, rfl⟩ (fun _ _ => trivial) trivial
  rw [← sum_filter_add_sum_filter_not _ (fun f : G => face f.last ⊆ C), filter_filter,
    filter_filter] at hall
  -- the flags inside the core
  have hin : ∑ f ∈ univ.filter (fun f : G => f.first = r ∧ face f.last ⊆ C), (-1 : ℤ) ^ f.deg =
      -(-1 : ℤ) ^ dim r := by
    have hd0 : ∀ f : G, f.first = r → face f.last ⊆ C →
        (f.deg = 0 ∨ f.deg = 1 ∧ dim r = 0) := fun f hf hl => by
      have hmono : ∀ i j : Fin (f.deg + 1), i < j → dim (f.seq rfl i) < dim (f.seq rfl j) :=
        fun i j hij => hE.deg_lt (isFlagFor_iff_liftFun.1 (f.isFlagFor_seq rfl) i j hij)
      have hlast : dim (f.seq rfl (Fin.last _)) ≤ 1 := by rw [f.seq_last]; exact hcore _ hl
      have h0 : dim (f.seq rfl 0) = dim r := by rw [f.seq_zero, hf]
      rcases Nat.lt_or_ge f.deg 2 with h | h
      · rcases Nat.lt_or_ge f.deg 1 with h' | h'
        · exact .inl (by omega)
        · have := hmono 0 (Fin.last _) (by simp [Fin.lt_def]; omega)
          exact .inr ⟨by omega, by omega⟩
      · have h₁ := hmono 0 ⟨1, by omega⟩ (by simp [Fin.lt_def])
        have h₂ := hmono ⟨1, by omega⟩ (Fin.last _) (by simp [Fin.lt_def]; omega)
        omega
    obtain ⟨f₀, hf₀, hs₀⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
      (q := fun _ : ι => True) (m := 3) (k := 0) (by omega) (f := fun _ => r)
      (fun j => j.elim0) trivial
    have h0e : f₀.first = r ∧ f₀.last = r := by
      rw [← f₀.seq_zero hf₀, ← f₀.seq_last hf₀, hs₀]; exact ⟨rfl, rfl⟩
    rw [← sum_filter_add_sum_filter_not _ (fun f : G => f.deg = 0), filter_filter, filter_filter,
      show univ.filter (fun f : G => (f.first = r ∧ face f.last ⊆ C) ∧ f.deg = 0) = {f₀} from ?_,
      sum_singleton, hf₀, sum_congr rfl (g := fun _ => (-1 : ℤ)) fun f hf => ?_, sum_const]
    rotate_left
    · obtain ⟨-, ⟨h₁, h₂⟩, h₃⟩ := mem_filter.1 hf
      rw [((hd0 f h₁ h₂).resolve_left h₃).1, pow_one]
    · ext f
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun ⟨⟨h₁, _⟩, h₃⟩ => ext_seq h₃ hf₀ (funext fun i => ?_), fun e => e ▸
        ⟨⟨h0e.1, h0e.2.symm ▸ hr⟩, hf₀⟩⟩
      rw [Fin.fin_one_eq_zero i, f.seq_zero, h₁, hs₀]
    rcases (hcore r hr).eq_or_lt with h | h
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 ?_), h]
      · norm_num
      rintro f - ⟨⟨h₁, h₂⟩, h₃⟩
      have := ((hd0 f h₁ h₂).resolve_left h₃).2
      omega
    · have h : dim r = 0 := by omega
      suffices hc : (univ.filter fun f : G =>
          (f.first = r ∧ face f.last ⊆ C) ∧ ¬f.deg = 0).card = 2 by
        rw [hc, h]
        norm_num
      refine Eq.trans ?_ (htwo h)
      refine card_bij (fun f _ => f.last) (fun f hf => ?_) (fun f hf f' hf' e => ?_) fun e he => ?_
      · obtain ⟨-, ⟨h₁, h₂⟩, h₃⟩ := mem_filter.1 hf
        obtain ⟨h₄, -⟩ := (hd0 f h₁ h₂).resolve_left h₃
        refine mem_filter.2 ⟨mem_univ _, ?_, h₂⟩
        have := isFlagFor_iff_liftFun.1 (f.isFlagFor_seq h₄) 0 1 Fin.zero_lt_one
        rwa [f.seq_zero, h₁, show (1 : Fin 2) = Fin.last 1 from rfl, f.seq_last] at this
      · obtain ⟨-, ⟨h₁, h₂⟩, h₃⟩ := mem_filter.1 hf
        obtain ⟨-, ⟨h₁', h₂'⟩, h₃'⟩ := mem_filter.1 hf'
        refine ext_seq ((hd0 f h₁ h₂).resolve_left h₃).1 ((hd0 f' h₁' h₂').resolve_left h₃').1
          (funext fun i => ?_)
        fin_cases i
        · exact (f.seq_zero _).trans (h₁.trans (h₁'.symm.trans (f'.seq_zero _).symm))
        · exact (f.seq_last _).trans (e.trans (f'.seq_last _).symm)
      · obtain ⟨-, he₁, he₂⟩ := mem_filter.1 he
        obtain ⟨f, hf, hs⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
          (q := fun _ : ι => True) (m := 3) (k := 1) (by omega) (f := ![r, e])
          (fun j => by fin_cases j; exact he₁) trivial
        have hl : f.last = e := by rw [← f.seq_last hf, hs]; rfl
        refine ⟨f, mem_filter.2 ⟨mem_univ _, ⟨?_, hl ▸ he₂⟩, by omega⟩, hl⟩
        rw [← f.seq_zero hf, hs]; rfl
  have hout : ∑ f ∈ univ.filter (fun f : EndingFlag (fun r s => face r ⊂ face s)
      (fun s => ¬face s ⊆ C) 3 => f.first = r), (-1 : ℤ) ^ f.deg =
      ∑ f ∈ univ.filter (fun f : G => f.first = r ∧ ¬face f.last ⊆ C), (-1 : ℤ) ^ f.deg := by
    refine sum_bij (fun f _ => (⟨f.1, f.2.1, f.2.2.1, trivial⟩ : G))
      (fun f hf => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hf).2, f.2.2.2⟩) ?_ ?_ fun _ _ => rfl
    · rintro ⟨k, g, hg⟩ _ ⟨k', g', hg'⟩ _ h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
      obtain rfl : g = g' := congrArg Subtype.val (eq_of_heq h)
      rfl
    · rintro ⟨k, g, hg, _⟩ hf
      obtain ⟨-, h₁, h₂⟩ := mem_filter.1 hf
      exact ⟨⟨k, g, hg, h₂⟩, mem_filter.2 ⟨mem_univ _, h₁⟩, rfl⟩
  rw [hout]
  linarith

end EndingFlag

end Canon

end
