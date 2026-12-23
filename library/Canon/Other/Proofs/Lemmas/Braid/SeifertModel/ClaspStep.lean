import Canon.Other.Proofs.Lemmas.Braid.SeifertModel
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.RingStep
import Mathlib.Data.List.GetD

/-!
# One more clasp in a closure

A closure of clasps followed by the commutators of the handles, on sets listed by the positions,
gains a meridian of one of its components as a new position before the handles.

## Main definitions

* `Canon.BraidGroup.claspProd`: a product of squared bands.

## Main results

* `Canon.BraidGroup.IsClosureOn.clasp`
-/

noncomputable section

open Set Function Metric

namespace Canon.BraidGroup

/-- The product of the squares of bands between the given positions. -/
def claspProd (n : ℕ) (bs : List (ℕ × ℕ)) : BraidGroup n :=
  (bs.map fun d => natBand n d.1 d.2 ^ 2).prod

@[simp] theorem claspProd_nil (n : ℕ) : claspProd n [] = 1 := rfl

@[simp] theorem claspProd_append (n : ℕ) (bs bs' : List (ℕ × ℕ)) :
    claspProd n (bs ++ bs') = claspProd n bs * claspProd n bs' := by
  simp [claspProd]

variable {n : ℕ}

private theorem exists_bands_claspProd (k : Fin (n + 1)) :
    ∀ bs : List (ℕ × ℕ), (∀ d ∈ bs, d.1 < d.2 ∧ d.2 < k) →
      ∃ l : List (Fin n × Fin n × Bool), (∀ d ∈ l, d.1 < d.2.1) ∧
        bandsProd l = claspProd n bs ∧
        bandsProd (l.map (renameBand k.succAbove)) = claspProd (n + 1) bs
  | [], _ => ⟨[], by simp⟩
  | d :: bs, h => by
    obtain ⟨l, hl, e, e'⟩ := exists_bands_claspProd k bs fun x hx => h x (by simp [hx])
    obtain ⟨h1, h2⟩ := h d (by simp)
    have hn : d.2 < n := h2.trans_le (Nat.le_of_lt_succ k.isLt)
    have hv : ∀ (i : ℕ) (hi : i < n), i < k → (k.succAbove ⟨i, hi⟩ : ℕ) = i := fun i hi hik => by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hik)]
      rfl
    refine ⟨(⟨d.1, h1.trans hn⟩, ⟨d.2, hn⟩, true) :: l, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨h1, hl⟩
    · simp [claspProd, signedBand, e]
    · simp [claspProd, signedBand, renameBand, e', hv _ _ h2, hv _ _ (h1.trans h2)]

private theorem exists_bands_handlesBraid (k : Fin (n + 1)) (hk : 0 < (k : ℕ)) :
    ∀ h o : ℕ, (k : ℕ) ≤ o + 1 → o + 2 * h < n →
      ∃ l : List (Fin n × Fin n × Bool), (∀ d ∈ l, d.1 < d.2.1) ∧
        bandsProd l = handlesBraid n h o ∧
        bandsProd (l.map (renameBand k.succAbove)) = handlesBraid (n + 1) h (o + 1)
  | 0, _, _, _ => ⟨[], List.forall_mem_nil _, rfl, rfl⟩
  | h + 1, o, ho, hn => by
    obtain ⟨l, hl, e, e'⟩ := exists_bands_handlesBraid k hk h (o + 2) (by omega) (by omega)
    have hv0 : ∀ hi : 0 < n, (k.succAbove ⟨0, hi⟩ : ℕ) = 0 := fun hi => by
      rw [Fin.succAbove_of_castSucc_lt k ⟨0, hi⟩ (Fin.lt_def.2 hk)]
      rfl
    have hv : ∀ (i : ℕ) (hi : i < n), (k : ℕ) ≤ i → (k.succAbove ⟨i, hi⟩ : ℕ) = i + 1 :=
      fun i hi hik => by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using hik)]
        rfl
    let z : Fin n := ⟨0, by omega⟩
    let a : Fin n := ⟨o + 1, by omega⟩
    let b : Fin n := ⟨o + 2, by omega⟩
    refine ⟨(z, a, true) :: (z, b, true) :: (z, a, false) :: (z, b, false) :: l, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, hl⟩
    · simp [handlesBraid, signedBand, e, z, a, b, mul_assoc]
    · simp only [List.map_cons, bandsProd_cons, e']
      simp [handlesBraid, signedBand, renameBand, z, a, b, hv0, hv _ _ ho,
        hv _ _ (show (k : ℕ) ≤ o + 2 by omega), mul_assoc]

private theorem getD_insert {X : Type*} (O x d : X) (A B : List X) (k : Fin (n + 1))
    (hk : (k : ℕ) = A.length + 1) (q : Fin n) :
    (O :: (A ++ [x] ++ B)).getD (k.succAbove q) d = (O :: (A ++ B)).getD q d := by
  rcases lt_or_ge (q : ℕ) k with hq | hq
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hq), Fin.val_castSucc]
    rcases h : (q : ℕ) with _ | i
    · simp
    · simp only [List.getD_cons_succ]
      rw [List.append_assoc, List.getD_append _ _ _ _ (by omega),
        List.getD_append _ _ _ _ (by omega)]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using hq), Fin.val_succ]
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hq
    rw [hi, hk, show A.length + 1 + i + 1 = (A.length + 1 + i) + 1 from rfl,
      List.getD_cons_succ, show A.length + 1 + i = A.length + i + 1 by omega,
      List.getD_cons_succ, List.getD_append_right _ _ _ _ (by simp),
      List.getD_append_right _ _ _ _ (by omega)]
    congr 1
    simp

/-- A meridian of the component at the position `s` is a new component before the handles, and a
new clasp from `s`. -/
theorem IsClosureOn.clasp {n' h : ℕ} {bs : List (ℕ × ℕ)} {O X : Set (EuclideanSpace ℝ (Fin 3))}
    {A B : List (Set (EuclideanSpace ℝ (Fin 3)))} {s : ℕ} (hn : n = 1 + A.length + 2 * h)
    (hn' : n' = n + 1) (hbs : ∀ d ∈ bs, d.1 < d.2 ∧ d.2 ≤ A.length) (hs : s ≤ A.length)
    (H : (claspProd n bs * handlesBraid n h A.length).IsClosureOn
      fun q => (O :: (A ++ B)).getD q ∅)
    (disc : ∀ (M : Link) (e : Fin n ≃ Fin M.numComponents),
      (∀ q, range (M.curve (e q)) = (O :: (A ++ B)).getD q ∅) →
        ∀ p : Fin n, (p : ℕ) = s → ∃ η, M.IsMeridianDisc (e p) η ∧ η '' sphere 0 1 = X) :
    (claspProd n' (bs ++ [(s, A.length + 1)]) * handlesBraid n' h (A.length + 1)).IsClosureOn
      fun q => (O :: (A ++ [X] ++ B)).getD q ∅ := by
  subst hn'
  obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), (k : ℕ) = A.length + 1 := ⟨⟨_, by omega⟩, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin n, (p : ℕ) = s := ⟨⟨_, by omega⟩, rfl⟩
  obtain ⟨pre, hpre, e1, e1'⟩ := exists_bands_claspProd k bs fun d hd =>
    ⟨(hbs d hd).1, by have := (hbs d hd).2; omega⟩
  obtain ⟨post, hpost, e2, e2'⟩ := exists_bands_handlesBraid k (by omega) h A.length (by omega)
    (by omega)
  have H' := H
  obtain ⟨F, f, -, hf, hS⟩ := H'
  obtain ⟨η, hη, hX⟩ := disc F.toLink (Equiv.ofBijective f hf) hS p hp
  rw [← e1, ← e2, ← bandsProd_append] at H
  have hring := IsClosureOn.exists_ring (by omega : (p : ℕ) < k) hpre hpost H
    (Equiv.ofBijective f hf) hS hη
  rw [e1', e2', hp, hk] at hring
  rw [claspProd_append, show claspProd (n + 1) [(s, A.length + 1)] =
    natBand (n + 1) s (A.length + 1) ^ 2 by simp [claspProd]]
  refine hring.congr fun q => ?_
  induction q using Fin.succAboveCases k with
  | x =>
    rw [Fin.insertNth_apply_same, hX, hk, List.getD_cons_succ, List.append_assoc,
      List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.singleton_append,
      List.getD_cons_zero]
  | p q => rw [Fin.insertNth_apply_succAbove, getD_insert O X ∅ A B k hk q]

end Canon.BraidGroup

end
