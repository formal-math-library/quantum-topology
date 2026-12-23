/-
A chain of tiles glued along arcs is an open disc.
-/
import Canon.Lemmas.Surface.BandGluing
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

/-!
# Chains of tiles

Tiles are disjoint sets with at most two free sides, each a side of exactly one other tile: a tile
with two sides is a band, one with one side a cap.  The tiles met from one with at most one side
make, with their sides, an open disc.

## Main results

* `Surface.exists_disc_of_tiles`: the disc.
-/

open Set Topology

namespace Surface

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [DecidableEq κ]

/-- The tiles of `C` with their sides. -/
def tileUnion (R : ι → Set X) (A : κ → Set X) (inc : ι → Finset κ) (C : Finset ι) : Set X :=
  ⋃ i ∈ C, (R i ∪ ⋃ e ∈ inc i, A e)

variable {R : ι → Set X} {A : κ → Set X} {inc : ι → Finset κ}

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem closure_tileUnion_subset (C : Finset ι) :
    closure (tileUnion R A inc C) ⊆
      ⋃ i ∈ C, (closure (R i) ∪ ⋃ e ∈ inc i, closure (A e)) := by
  rw [tileUnion, Finset.closure_biUnion]
  refine iUnion₂_mono fun i _ => ?_
  rw [closure_union, Finset.closure_biUnion]

/-- **A chain of tiles is an open disc.** -/
theorem exists_disc_of_tiles
    (hRR : ∀ i j, i ≠ j → Disjoint (closure (R i)) (R j))
    (hRA : ∀ i e, e ∉ inc i → Disjoint (closure (R i)) (A e))
    (hA : ∀ e i, Disjoint (closure (A e)) (R i))
    (hAA : ∀ e e', e ≠ e' → Disjoint (closure (A e)) (A e'))
    (htwo : ∀ i, ∀ e ∈ inc i, ∃ j, j ≠ i ∧ ∀ l, e ∈ inc l ↔ l = i ∨ l = j)
    (hle : ∀ i, (inc i).card ≤ 2)
    (hzero : ∀ i, inc i = ∅ → Nonempty (R i ≃ₜ Metric.ball (0 : ℂ) 1))
    (hcap : ∀ i e, inc i = {e} → IsCap (R i) (A e))
    (hband : ∀ i e e', e ≠ e' → inc i = {e, e'} → IsBand (R i) (A e) (A e'))
    {i₀ : ι} (h₀ : (inc i₀).card ≤ 1) :
    ∃ C : Finset ι, i₀ ∈ C ∧ (∀ i ∈ C, ∀ e ∈ inc i, ∀ j, e ∈ inc j → j ∈ C) ∧
      Nonempty (tileUnion R A inc C ≃ₜ Metric.ball (0 : ℂ) 1) := by
  classical
  -- a tile outside a union of tiles does not meet it
  have hsep : ∀ (C : Finset ι) (j : ι), j ∉ C →
      ∀ x ∈ closure (tileUnion R A inc C), x ∉ R j := by
    intro C j hj x hx hxR
    have := closure_tileUnion_subset C hx
    simp only [mem_iUnion, mem_union, exists_prop] at this
    obtain ⟨i, hi, hc | ⟨e, -, hc⟩⟩ := this
    · exact disjoint_left.1 (hRR i j fun h => hj (h ▸ hi)) hc hxR
    · exact disjoint_left.1 (hA e j) hc hxR
  have hsepA : ∀ (C : Finset ι) (e : κ), (∀ i ∈ C, e ∉ inc i) →
      ∀ x ∈ closure (tileUnion R A inc C), x ∉ A e := by
    intro C e he x hx hxA
    have := closure_tileUnion_subset C hx
    simp only [mem_iUnion, mem_union, exists_prop] at this
    obtain ⟨i, hi, hc | ⟨e', he', hc⟩⟩ := this
    · exact disjoint_left.1 (hRA i e (he i hi)) hc hxA
    · exact disjoint_left.1 (hAA e' e fun h => he i hi (h ▸ he')) hc hxA
  -- growing a cap
  have grow : ∀ n (C : Finset ι) (e : κ) (U : Set X), Fintype.card ι - C.card = n → i₀ ∈ C →
      (∃ i ∈ C, e ∈ inc i ∧ ∀ l ∈ C, e ∈ inc l → l = i) →
      (∀ i ∈ C, ∀ e' ∈ inc i, e' ≠ e → ∀ l, e' ∈ inc l → l ∈ C) →
      IsCap U (A e) → tileUnion R A inc C = U ∪ A e →
      ∃ C : Finset ι, i₀ ∈ C ∧ (∀ i ∈ C, ∀ e ∈ inc i, ∀ j, e ∈ inc j → j ∈ C) ∧
        Nonempty (tileUnion R A inc C ≃ₜ Metric.ball (0 : ℂ) 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro C e U hn hi₀ ⟨i, hiC, hie, huniq⟩ hinner hU heq
    obtain ⟨j, hji, hj⟩ := htwo i e hie
    have hje : e ∈ inc j := (hj j).2 (Or.inr rfl)
    have hjC : j ∉ C := fun h => hji (huniq j h hje)
    have hnew : tileUnion R A inc (insert j C) =
        U ∪ A e ∪ (R j ∪ ⋃ e' ∈ inc j, A e') := by
      rw [tileUnion, Finset.set_biUnion_insert, union_comm]
      exact congrArg (· ∪ _) heq
    have hmemA : A e ⊆ ⋃ e' ∈ inc j, A e' := subset_biUnion_of_mem (u := A) hje
    -- the conditions for gluing
    have hcl : closure (U ∪ A e) ∩ (R j ∪ ⋃ e' ∈ inc j, A e') ⊆ U ∪ A e := by
      rintro x ⟨hx, hxR | hxA⟩
      · exact absurd hxR (hsep C j hjC x (heq.symm ▸ hx))
      · simp only [mem_iUnion, exists_prop] at hxA
        obtain ⟨e', he', hxe'⟩ := hxA
        by_cases h : e' = e
        · exact Or.inr (h ▸ hxe')
        · exfalso
          refine hsepA C e' (fun l hl hle' => ?_) x (heq.symm ▸ hx) hxe'
          exact hjC (hinner l hl e' hle' h j he')
    have hcl' : closure (R j ∪ ⋃ e' ∈ inc j, A e') ∩ (U ∪ A e) ⊆
        R j ∪ ⋃ e' ∈ inc j, A e' := by
      rintro x ⟨hx, hxU⟩
      rw [← heq, tileUnion] at hxU
      simp only [mem_iUnion, mem_union, exists_prop] at hxU
      have hx' : x ∈ closure (tileUnion R A inc {j}) := by simpa [tileUnion] using hx
      obtain ⟨l, hl, hxl | ⟨e', he', hxe'⟩⟩ := hxU
      · exact absurd hxl (hsep {j} l (by rw [Finset.mem_singleton]; rintro rfl; exact hjC hl) x hx')
      · by_cases h : e' ∈ inc j
        · exact Or.inr (mem_biUnion h hxe')
        · exact absurd hxe' (hsepA {j} e'
            (fun l' hl' => Finset.mem_singleton.1 hl' ▸ h) x hx')
    have hd : (U ∪ A e) ∩ (R j ∪ ⋃ e' ∈ inc j, A e') = A e := by
      refine Subset.antisymm ?_ fun x hx => ⟨Or.inr hx, Or.inr (hmemA hx)⟩
      rintro x ⟨hxU, hxR | hxA⟩
      · exact absurd hxR (hsep C j hjC x (subset_closure (heq.symm ▸ hxU)))
      · simp only [mem_iUnion, exists_prop] at hxA
        obtain ⟨e', he', hxe'⟩ := hxA
        by_cases h : e' = e
        · exact h ▸ hxe'
        · refine absurd hxe' (hsepA C e' (fun l hl hle' => ?_) x (subset_closure (heq.symm ▸ hxU)))
          exact hjC (hinner l hl e' hle' h j he')
    by_cases hone : inc j = {e}
    · -- the chain ends
      have hb : (⋃ e' ∈ inc j, A e') = A e := by rw [hone]; simp
      rw [hb] at hcl hcl' hd
      obtain ⟨f⟩ := hU.glue_cap (hcap j e hone) hd hcl hcl'
      refine ⟨insert j C, Finset.mem_insert_of_mem hi₀, fun l hl e' he' l' hl' => ?_,
        ⟨(Homeomorph.setCongr ?_).trans f⟩⟩
      · rcases Finset.mem_insert.1 hl with rfl | hl
        · rw [hone, Finset.mem_singleton] at he'
          rw [he'] at hl'
          rcases (hj l').1 hl' with rfl | rfl
          exacts [Finset.mem_insert_of_mem hiC, Finset.mem_insert_self _ _]
        · by_cases h : e' = e
          · subst h
            rcases (hj l').1 hl' with rfl | rfl
            exacts [Finset.mem_insert_of_mem hiC, Finset.mem_insert_self _ _]
          · exact Finset.mem_insert_of_mem (hinner l hl e' he' h l' hl')
      · rw [hnew, hb]
        ext; simp only [mem_union]; tauto
    · -- one more band
      obtain ⟨e', he'e, hpair⟩ : ∃ e', e ≠ e' ∧ inc j = {e, e'} := by
        have hlt : 1 < (inc j).card := by
          by_contra hlt
          refine hone (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 hje) ?_).symm
          rw [Finset.card_singleton]
          omega
        obtain ⟨e', he', hne⟩ := Finset.exists_mem_ne hlt e
        refine ⟨e', hne.symm, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
        · simp [Finset.insert_subset_iff, hje, he']
        · rw [Finset.card_pair hne.symm]; exact hle j
      have hb : (⋃ e'' ∈ inc j, A e'') = A e ∪ A e' := by rw [hpair]; simp
      have hset : R j ∪ (A e ∪ A e') = R j ∪ A e ∪ A e' := (union_assoc _ _ _).symm
      rw [hb, hset] at hcl hcl' hd
      have hlt : C.card < Fintype.card ι := Finset.card_lt_univ_of_notMem hjC
      refine ih (Fintype.card ι - (insert j C).card) ?_ (insert j C) e' (U ∪ A e ∪ R j) rfl
        (Finset.mem_insert_of_mem hi₀) ?_ ?_ (hU.glue_band (hband j e e' he'e hpair) hd hcl hcl') ?_
      · rw [Finset.card_insert_of_notMem hjC]; omega
      · refine ⟨j, Finset.mem_insert_self _ _, by rw [hpair]; simp, fun l hl hle' => ?_⟩
        rcases Finset.mem_insert.1 hl with rfl | hl
        · rfl
        · exact absurd (hinner l hl e' hle' he'e.symm j (by rw [hpair]; simp)) hjC
      · intro l hl e'' he'' hne l' hl'
        by_cases h : e'' = e
        · subst h
          rcases (hj l').1 hl' with rfl | rfl
          exacts [Finset.mem_insert_of_mem hiC, Finset.mem_insert_self _ _]
        rcases Finset.mem_insert.1 hl with rfl | hl
        · rw [hpair] at he''
          simp only [Finset.mem_insert, Finset.mem_singleton] at he''
          tauto
        · exact Finset.mem_insert_of_mem (hinner l hl e'' he'' h l' hl')
      · rw [hnew, hb]
        ext; simp only [mem_union]; tauto
  rcases Nat.eq_zero_or_pos (inc i₀).card with h | h
  · rw [Finset.card_eq_zero] at h
    refine ⟨{i₀}, Finset.mem_singleton_self _, fun i hi e he => ?_, ?_⟩
    · rw [Finset.mem_singleton.1 hi, h] at he
      exact absurd he (Finset.notMem_empty _)
    · rw [tileUnion, Finset.set_biUnion_singleton, h, show (⋃ e ∈ (∅ : Finset κ), A e) = ∅ by simp,
        union_empty]
      exact hzero i₀ h
  · obtain ⟨e, he⟩ := Finset.card_eq_one.1 (show (inc i₀).card = 1 by omega)
    refine grow _ {i₀} e (R i₀) rfl (Finset.mem_singleton_self _)
      ⟨i₀, Finset.mem_singleton_self _, by rw [he]; simp, fun l hl _ => Finset.mem_singleton.1 hl⟩
      (fun l hl e' he' hne => ?_) (hcap i₀ e he) ?_
    · rw [Finset.mem_singleton.1 hl, he, Finset.mem_singleton] at he'
      exact absurd he' hne
    · simp [tileUnion, he]

end Surface
