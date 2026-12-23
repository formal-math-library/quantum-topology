/-
Conjugates and centralisers of letters and of cyclic words with distinct letters.
-/
import Canon.Lemmas.GroupTheory.FreeProductCentraliser

/-!
# Letters and cyclic words in a free product

A letter is conjugate only to letters of its factor, by elements of that factor.  A cyclically
reduced word of at least two letters in which no letter occurs twice has infinite order, and what
commutes with one of its powers is a power of it: the repeated word fits on itself only in phase.

## Main results

* `LowDimensionalTopology.FreeProduct.eq_and_mem_range_of_conj`
* `LowDimensionalTopology.FreeProduct.mem_zpowers_of_commute_zpow`
-/

open Monoid Monoid.CoprodI

namespace LowDimensionalTopology.FreeProduct

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [DecidableEq ι] [∀ i, DecidableEq (G i)]

/-- An element that carries a letter to a letter lies in the factor. -/
theorem eq_and_mem_range_of_conj {i j : ι} {a : G i} {b : G j} (ha : a ≠ 1) {u : CoprodI G}
    (h : u * of a * u⁻¹ = of b) : i = j ∧ u ∈ (of (i := i) : G i →* CoprodI G).range := by
  have hij : i = j := by
    by_contra hne
    have h1 := congrArg (CoprodI.lift (Pi.mulSingle (M := fun k => G k →* G i) i
      (MonoidHom.id (G i)))) h
    rw [map_mul, map_mul, map_inv, lift_of, lift_of, Pi.mulSingle_eq_same,
      Pi.mulSingle_eq_of_ne (Ne.symm hne), MonoidHom.one_apply, MonoidHom.id_apply,
      conj_eq_one_iff] at h1
    exact ha h1
  subst hij
  refine ⟨rfl, ?_⟩
  induction hn : syllableLength u using Nat.strong_induction_on generalizing u a b with
  | _ N ih =>
    subst hn
    obtain ⟨v, rfl⟩ : ∃ v : Word G, v.prod = u := ⟨_, Word.equiv.symm_apply_apply u⟩
    by_cases hv : v = Word.empty
    · exact ⟨1, by rw [hv, Word.prod_empty, map_one]⟩
    obtain ⟨k, l, w, rfl⟩ := NeWord.of_word v hv
    simp only [show w.toWord.prod = w.prod from rfl] at h ih ⊢
    by_cases hl : l = i
    · subst hl
      have hlast := NeWord.toList_getLast? w
      obtain ⟨s, hs⟩ : ∃ s : List (Σ i, G i), w.toList = s ++ [⟨l, w.last⟩] :=
        ⟨w.toList.dropLast, (List.dropLast_append_getLast? _ hlast).symm⟩
      let S : Word G := ⟨s, fun m hm => w.toWord.ne_one m (by simp [NeWord.toWord, hs, hm]),
        (List.isChain_append.1 (show List.IsChain _ (s ++ _) by
          rw [← hs]; exact w.toWord.chain_ne)).1⟩
      have hwp : w.prod = S.prod * of w.last := by
        simp [NeWord.prod, Word.prod, NeWord.toWord, hs, S]
      have hlt : syllableLength S.prod < syllableLength w.prod := by
        rw [syllableLength, Word.prod_smul_empty, w.syllableLength_prod, hs]
        simp [S]
      obtain ⟨c, hc⟩ := ih _ hlt (a := w.last * a * w.last⁻¹) (b := b) (by simpa using ha)
        (u := S.prod) (by rw [← h, hwp, map_mul, map_mul, map_inv]; group) rfl
      exact ⟨c * w.last, by rw [map_mul, hc, hwp]⟩
    · exfalso
      let y := w.append hl ((NeWord.singleton a ha).append (Ne.symm hl) w.inv)
      have hy : y.prod = w.prod * of a * w.prod⁻¹ := by simp [y, mul_assoc]
      have h2 := syllableLength_of_le b
      rw [← h, ← hy, y.syllableLength_prod] at h2
      have := w.length_pos
      simp [y] at h2
      omega

variable {w : Word G}

/-- A nontrivial power of a cyclically reduced word is not one. -/
theorem zpow_ne_one (hcyc : ∀ a ∈ w.toList.getLast?, ∀ b ∈ w.toList.head?, a.1 ≠ b.1)
    (hne : w.toList ≠ []) {n : ℤ} (hn : n ≠ 0) : w.prod ^ n ≠ 1 := by
  intro h
  obtain ⟨v, hv, hvp⟩ := Word.exists_toList_eq_flatten_replicate hcyc n.natAbs
  have h0 : v = Word.empty := by
    rw [← Word.prod_smul_empty v, hvp, pow_natAbs_eq_one.2 h, one_smul]
  have h1 := congrArg List.length hv
  rw [h0, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul] at h1
  have := Nat.mul_pos (Int.natAbs_pos.2 hn) (List.length_pos_iff.2 hne)
  simp [Word.empty] at h1
  rcases h1 with h1 | h1
  · exact hn h1
  · exact hne h1

/-- **What commutes with a power of a cyclic word with distinct letters is a power of it.** -/
theorem mem_zpowers_of_commute_zpow
    (hcyc : ∀ a ∈ w.toList.getLast?, ∀ b ∈ w.toList.head?, a.1 ≠ b.1) (hnd : w.toList.Nodup)
    (hlen : 2 ≤ w.toList.length) {y : CoprodI G} {n : ℤ} (hn : n ≠ 0)
    (h : Commute y (w.prod ^ n)) : y ∈ Subgroup.zpowers w.prod := by
  replace h : Commute y (w.prod ^ n.natAbs) := by
    rcases Int.natAbs_eq n with e | e <;> rw [e] at h
    · rwa [zpow_natCast] at h
    · rw [zpow_neg, zpow_natCast] at h
      simpa using h.inv_right
  set l := w.toList
  set m := l.length with hm
  have hpow := Word.exists_toList_eq_flatten_replicate hcyc
  obtain ⟨d₁, h₁⟩ := Word.exists_drop_suffix_smul y
  obtain ⟨d₂, h₂⟩ := Word.exists_drop_suffix_smul y⁻¹
  set N := n.natAbs * (d₁ + d₂ + syllableLength y + 1)
  have hN : d₁ + d₂ + syllableLength y + 1 ≤ N :=
    Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hn)
  have hNm : 2 * N ≤ N * m := by rw [mul_comm]; exact Nat.mul_le_mul_left N hlen
  have hc : Commute y (w.prod ^ N) := by rw [pow_mul]; exact h.pow_right _
  obtain ⟨v, hv, hvp⟩ := hpow N
  have hvget : ∀ i, i < N * m → v.toList[i]? = l[i % m]? := fun i hi => by
    rw [hv, Word.getElem?_flatten_replicate l hi]
  have hvl : v.toList.length = N * m := by simp [hv, m, l, List.sum_replicate]
  have hyv : y • v = (y * w.prod ^ N) • (Word.empty : Word G) := by
    rw [mul_smul, ← hvp, Word.prod_smul_empty]
  set L := (y • v).toList with hL
  have hLle : L.length ≤ syllableLength y + N * m := hvl ▸ length_smul_le y v
  obtain ⟨t, ht⟩ := h₁ v
  have hpre : v.toList.take (N * m - d₂) <+: L := by
    have e := h₂ (v.prod⁻¹ • (Word.empty : Word G))
    rw [← mul_smul, show y⁻¹ * v.prod⁻¹ = (y * w.prod ^ N)⁻¹ by rw [hvp, ← mul_inv_rev, hc.eq],
      Word.toList_inv_smul_empty, Word.toList_inv_smul_empty, Word.prod_smul_empty, ← hyv,
      List.drop_reverse, List.length_map, hvl, ← List.map_take, List.reverse_suffix] at e
    simpa [List.map_map, Function.comp_def, hL] using e.map fun a => (⟨a.1, a.2⁻¹⟩ : Σ i, G i)
  have hLlen : L.length = t.length + (N * m - d₁) := by
    rw [hL, ← ht, List.length_append, List.length_drop, hvl]
  have hfront : ∀ i, i < N * m - d₂ → L[i]? = l[i % m]? := fun i hi => by
    obtain ⟨s, hs⟩ := hpre
    rw [← hvget i (by omega), ← hs, List.getElem?_append_left (by simp [hvl]; omega),
      List.getElem?_take_of_lt hi]
  have hback : ∀ i, i < N * m - d₁ → L[t.length + i]? = l[(d₁ + i) % m]? := fun i hi => by
    rw [← hvget _ (by omega), hL, ← ht, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_drop]
  -- the tail starts in phase
  have hphase : t.length % m = d₁ % m := by
    have e := (hfront t.length (by omega)).symm.trans (by simpa using hback 0 (by omega))
    exact (List.getElem?_inj (Nat.mod_lt _ (by omega)) hnd).1 e
  have hget : ∀ i, i < L.length → L[i]? = l[i % m]? := fun i hi => by
    by_cases hit : i < t.length
    · exact hfront i (by omega)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hit)
      rw [hback i (by omega), Nat.add_mod d₁, ← hphase, ← Nat.add_mod]
  obtain ⟨q, hq⟩ : m ∣ L.length := by
    rw [hLlen, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hphase, ← Nat.add_mod,
      Nat.add_sub_cancel' (by omega), Nat.mul_mod_left]
  obtain ⟨u, hu, hup⟩ := hpow q
  have hLu : y • v = u := Word.ext (List.ext_getElem? fun i => by
    rw [← hL, hu]
    by_cases hi : i < L.length
    · rw [hget i hi, Word.getElem?_flatten_replicate l (by rw [hq, mul_comm] at hi; exact hi)]
    · rw [List.getElem?_eq_none (not_lt.1 hi), List.getElem?_eq_none]
      rw [hq, mul_comm] at hi
      simpa [List.sum_replicate, m, l] using not_lt.1 hi)
  have hyu : y * w.prod ^ N = w.prod ^ q := by
    rw [← hup, ← hLu, hyv]
    exact (Word.equiv.symm_apply_apply _).symm
  exact Subgroup.mem_zpowers_iff.2 ⟨(q : ℤ) - N, by
    rw [zpow_sub, zpow_natCast, zpow_natCast, ← hyu, mul_inv_cancel_right]⟩

end LowDimensionalTopology.FreeProduct
