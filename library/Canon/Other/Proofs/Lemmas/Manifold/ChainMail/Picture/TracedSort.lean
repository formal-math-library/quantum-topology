import Canon.Other.Proofs.Lemmas.Knot.Tangle.TracedBraid
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Slots
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Bundles

/-!
# A sorted row of bundles traced

The word that sorts a row of bundles of `n` strands is traced along a link, step by step, when
in each step the strands of the bundle wanted and those of the bundles it passes meet once each,
in the order of the word, and all others keep their points.

## Main definitions

* `Canon.ChainMail.rowStrands`, `Canon.ChainMail.passedRow`, `Canon.ChainMail.sortCrossings`.

## Main results

* `Canon.ChainMail.traced_sortBundles`.
-/

noncomputable section

namespace Canon.ChainMail

open SlicedTangle

universe u v

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {β : Type u} {n : ℕ}

/-- The strands of a row of bundles of `n`, from left to right. -/
def rowStrands (R : List β) : List (β × Fin n) := R.flatMap fun y => List.ofFn fun m => (y, m)

theorem mem_rowStrands {R : List β} {a : β × Fin n} : a ∈ rowStrands R ↔ a.1 ∈ R := by
  obtain ⟨y, i⟩ := a
  simp [rowStrands, List.mem_ofFn]

theorem rowStrands_append (R R' : List β) :
    (rowStrands (R ++ R') : List (β × Fin n)) = rowStrands R ++ rowStrands R' := by
  simp [rowStrands]

theorem rowStrands_singleton (y : β) :
    (rowStrands [y] : List (β × Fin n)) = List.ofFn fun m => (y, m) := by
  simp [rowStrands]

theorem map_rowStrands {γ : Type*} {R : List β} {f : β → List γ} {e : β × Fin n → γ}
    (he : ∀ y, f y = List.ofFn fun m => e (y, m)) : (rowStrands R).map e = R.flatMap f := by
  simp [rowStrands, List.map_flatMap, funext he, List.map_ofFn, Function.comp_def]

variable [DecidableEq β] (L L' : List β)

/-- The entries passed by `x` in the step `k`, in their order. -/
def passedRow (k : ℕ) (x : β) : List β :=
  (restRow L L' k).take ((restRow L L' k).idxOf x)

/-- The crossings of the steps from `k` on, each pair of points by the passed and the wanted
strand, the passed one over. -/
def sortCrossings (up lo : β × Fin n → β × Fin n → E) (k : ℕ) : List (E × E) :=
  (List.range' k (L'.length - k)).flatMap fun j => ((L'.drop j).take 1).flatMap fun x =>
    braidCrossings true (rowStrands (passedRow L L' j x)) (rowStrands [x]) up lo

variable {L L'}

theorem mem_passedRow (hp : L.Perm L') (hn : L'.Nodup) {k : ℕ} (hk : k < L'.length) {y : β} :
    y ∈ passedRow L L' k L'[k] ↔ y ∈ L ∧ IsPassed L L' k y := by
  obtain ⟨A, B, e, -, hA⟩ := sortedRow_step hp hn hk
  have hP : (L'.take k).length = k := List.length_take_of_le hk.le
  have r : sortedRow L L' k = L'.take k ++ (A ++ L'[k] :: B) := by rw [sortedRow, e]
  have hd := sortedRow_nodup hp hn k
  rw [r] at hd
  have hx : (restRow L L' k).idxOf L'[k] = A.length := by
    rw [e, List.idxOf_append_of_notMem hA, List.idxOf_cons_self, Nat.add_zero]
  have hA' : passedRow L L' k L'[k] = A := by
    rw [passedRow, hx, e, List.take_left]
  have hxP : L'[k] ∉ L'.take k := fun h => List.disjoint_of_nodup_append hd h (by simp)
  have sx : slot L L' k L'[k] = k + A.length := by
    rw [slot, r, List.idxOf_append_of_notMem hxP, List.idxOf_append_of_notMem hA,
      List.idxOf_cons_self, hP, Nat.add_zero]
  rw [hA']
  constructor
  · intro hy
    have hyP : y ∉ L'.take k := fun h => List.disjoint_of_nodup_append hd h (by simp [hy])
    have hyL : y ∈ L :=
      List.mem_of_mem_filter (show y ∈ restRow L L' k by rw [e]; exact List.mem_append_left _ hy)
    refine ⟨hyL, hk, ?_⟩
    rw [sx, slot, r, List.idxOf_append_of_notMem hyP, List.idxOf_append_of_mem hy, hP]
    have := List.idxOf_lt_length_iff.2 hy
    omega
  · rintro ⟨-, _, h₁, h₂⟩
    by_contra hy
    have hyP : y ∉ L'.take k := fun h => by
      have := List.idxOf_lt_length_iff.2 h
      rw [slot, r, List.idxOf_append_of_mem h] at h₁
      omega
    rw [sx, slot, r, List.idxOf_append_of_notMem hyP, List.idxOf_append_of_notMem hy, hP] at h₂
    omega

variable {κ : Type v} {K : Link} {ends : β → List (TangleEnd κ)} {e : β × Fin n → TangleEnd κ}
  {P : ℕ → β × Fin n → E} {up lo : β × Fin n → β × Fin n → E}

/-- The word that sorts a row is traced by the points `P k` of the lines between its steps. -/
theorem traced_sortBundles (he : ∀ y, ends y = List.ofFn fun m => e (y, m)) (hn : L'.Nodup)
    (h : L.Perm L')
    (hsimple : ∀ k ≤ L'.length, ∀ a, a.1 ∈ L → K.IsSimplePoint (P k a))
    (hstay : ∀ k, ∀ hk : k < L'.length, ∀ a, a.1 ∈ L → ¬IsPassed L L' k a.1 → a.1 ≠ L'[k] →
      P (k + 1) a = P k a)
    (hpassed : ∀ k, ∀ hk : k < L'.length, ∀ a ∈ rowStrands (passedRow L L' k L'[k]),
      K.Visits (e a).2 (P k a) ((rowStrands [L'[k]]).map (up a)) (P (k + 1) a))
    (hwanted : ∀ k, ∀ hk : k < L'.length, ∀ b ∈ rowStrands [L'[k]],
      K.Visits (e b).2 (P k b)
        ((rowStrands (passedRow L L' k L'[k])).reverse.map (lo · b)) (P (k + 1) b))
    (hcross : ∀ k, ∀ hk : k < L'.length, ∀ a ∈ rowStrands (passedRow L L' k L'[k]),
      ∀ b ∈ rowStrands [L'[k]], K.Crosses true (e a).2 (e b).2 (up a b) (lo a b)) :
    Traced K (sortBundles (Coupon := NoCoupon κ) ends L L' h).slices
      ((rowStrands L).map (P 0)) ((rowStrands L').map (P L'.length))
      (sortCrossings L L' up lo 0) := by
  suffices key : ∀ R' k, k ≤ L'.length → L'.drop k = R' → ∀ R, R = restRow L L' k →
      ∀ hR : R.Perm R', Traced K
        ((sortBundles (Coupon := NoCoupon κ) ends R R' hR).slices.map
          (Slice.whisker · ((L'.take k).flatMap ends) []))
        ((rowStrands (sortedRow L L' k)).map (P k)) ((rowStrands L').map (P L'.length))
        (sortCrossings L L' up lo k) by
    simpa using key L' 0 (Nat.zero_le _) rfl L restRow_zero.symm h
  intro R'
  induction R' with
  | nil =>
    intro k hk hd R hR hperm
    obtain rfl : k = L'.length := by
      have := List.drop_eq_nil_iff.1 hd
      omega
    rw [sortBundles, slices_copy, slices_id, List.map_nil, sortedRow_of_length_le h le_rfl,
      sortCrossings, Nat.sub_self, List.range'_zero, List.flatMap_nil]
    exact .nil _
  | cons x R'' ih =>
    intro k hk hd R hR hperm
    have hk' : k < L'.length := by
      by_contra hlt
      rw [List.drop_eq_nil_of_le (not_lt.1 hlt)] at hd
      simp at hd
    obtain ⟨hx, hd'⟩ : x = L'[k] ∧ L'.drop (k + 1) = R'' := by
      rw [List.drop_eq_getElem_cons hk'] at hd
      exact ⟨(List.cons.inj hd).1.symm, (List.cons.inj hd).2⟩
    subst hx
    subst hR
    obtain ⟨A, B, eR, eR', hA⟩ := sortedRow_step h hn hk'
    have hidx : (restRow L L' k).idxOf L'[k] = A.length := by
      rw [eR, List.idxOf_append_of_notMem hA, List.idxOf_cons_self, Nat.add_zero]
    have hta : (restRow L L' k).take ((restRow L L' k).idxOf L'[k]) = A := by
      rw [hidx, eR, List.take_left]
    have htb : (restRow L L' k).drop ((restRow L L' k).idxOf L'[k] + 1) = B := by
      rw [hidx, eR, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left, List.drop_one, List.tail_cons]
    have hih := ih (k + 1) hk' hd' _
      (show (restRow L L' k).take ((restRow L L' k).idxOf L'[k]) ++
        (restRow L L' k).drop ((restRow L L' k).idxOf L'[k] + 1) = restRow L L' (k + 1) by
          rw [hta, htb, eR'])
      (perm_take_append_drop hperm)
    have hstill : ∀ y, y ∈ L'.take k ∨ y ∈ B → y ∈ L ∧ ¬IsPassed L L' k y ∧ y ≠ L'[k] := by
      intro y hy
      have hd₀ := sortedRow_nodup h hn k
      rw [sortedRow, eR] at hd₀
      have hyL : y ∈ L := by
        rcases hy with hy | hy
        · exact h.mem_iff.2 (List.mem_of_mem_take hy)
        · exact List.mem_of_mem_filter
            (show y ∈ restRow L L' k by rw [eR]; simp [hy])
      have hyA : y ∉ A := fun hyA => by
        rcases hy with hy | hy
        · exact List.disjoint_of_nodup_append hd₀ hy (by simp [hyA])
        · exact List.disjoint_of_nodup_append (List.nodup_append.1 hd₀).2.1 hyA (by simp [hy])
      refine ⟨hyL, fun hp => hyA ?_, fun e => ?_⟩
      · have := (mem_passedRow h hn hk').2 ⟨hyL, hp⟩
        rwa [passedRow, hta] at this
      · subst e
        rcases hy with hy | hy
        · exact List.disjoint_of_nodup_append hd₀ hy (by simp)
        · exact (List.nodup_cons.1 (List.nodup_append.1 (List.nodup_append.1 hd₀).2.1).2.1).1 hy
    have hpass : passedRow L L' k L'[k] = A := hta
    have hAL : ∀ a ∈ (rowStrands A : List (β × Fin n)), a.1 ∈ L := fun a ha =>
      ((mem_passedRow h hn hk').1 (hpass.symm ▸ mem_rowStrands.1 ha)).1
    have hmid : Traced K (SlicedTangle.braidWord true (A.flatMap ends) (ends L'[k]))
        ((rowStrands A).map (P k) ++ (rowStrands [L'[k]]).map (P k))
        ((rowStrands [L'[k]]).map (P (k + 1)) ++ (rowStrands A).map (P (k + 1)))
        (braidCrossings true (rowStrands A) (rowStrands [L'[k]]) up lo) := by
      rw [← map_rowStrands he, show ends L'[k] = (rowStrands [L'[k]]).map e by
        rw [map_rowStrands he]; simp]
      refine Traced.braidWord true e e (rowStrands [L'[k]]) (ps := P k) (qs := P (k + 1))
        (pt := P k) (rowStrands A) (qt := P (k + 1)) (fun a ha => hsimple k hk'.le a (hAL a ha))
        (fun b hb => hsimple k hk'.le b (h.mem_iff.2 ?_)) (hpass ▸ hpassed k hk')
        (hpass ▸ hwanted k hk') (hpass ▸ hcross k hk')
      rw [mem_rowStrands, List.mem_singleton] at hb
      rw [hb]
      exact List.getElem_mem hk'
    have hstep := hmid.whisker (l := (L'.take k).flatMap ends) (r := B.flatMap ends)
      (Pl := (rowStrands (L'.take k)).map (P (k + 1))) (Pr := (rowStrands B).map (P (k + 1)))
      (by rw [← map_rowStrands he, List.length_map, List.length_map])
      (by rw [← map_rowStrands he, List.length_map, List.length_map])
      (fun p hp => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
        exact hsimple _ hk' a (hstill a.1 (.inl (mem_rowStrands.1 ha))).1)
      (fun p hp => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
        exact hsimple _ hk' a (hstill a.1 (.inr (mem_rowStrands.1 ha))).1)
    have hbot : (rowStrands (sortedRow L L' k)).map (P k) =
        (rowStrands (L'.take k)).map (P (k + 1)) ++ ((rowStrands A).map (P k) ++
          (rowStrands [L'[k]]).map (P k) ++ (rowStrands B).map (P (k + 1))) := by
      have hB : ∀ R : List β, (∀ y ∈ R, y ∈ L'.take k ∨ y ∈ B) →
          (rowStrands R).map (P (k + 1)) = (rowStrands R).map (P k) := fun R hR =>
        List.map_congr_left fun a ha => by
          obtain ⟨h₁, h₂, h₃⟩ := hstill a.1 (hR a.1 (mem_rowStrands.1 ha))
          exact hstay k hk' a h₁ h₂ h₃
      rw [hB _ fun y hy => .inl hy, hB _ fun y hy => .inr hy, sortedRow, eR,
        show A ++ L'[k] :: B = A ++ [L'[k]] ++ B by simp]
      simp only [rowStrands_append, List.map_append, List.append_assoc]
    have htop : (rowStrands (sortedRow L L' (k + 1))).map (P (k + 1)) =
        (rowStrands (L'.take k)).map (P (k + 1)) ++ ((rowStrands [L'[k]]).map (P (k + 1)) ++
          (rowStrands A).map (P (k + 1)) ++ (rowStrands B).map (P (k + 1))) := by
      rw [sortedRow, eR', List.take_succ_eq_append_getElem hk']
      simp only [rowStrands_append, List.map_append, List.append_assoc]
    rw [← hbot, ← htop] at hstep
    have hX : sortCrossings L L' up lo k =
        braidCrossings true (rowStrands A) (rowStrands [L'[k]]) up lo ++
          sortCrossings L L' up lo (k + 1) := by
      rw [sortCrossings, sortCrossings, show L'.length - k = L'.length - (k + 1) + 1 by omega,
        List.range'_succ, List.flatMap_cons]
      congr 1
      rw [List.drop_eq_getElem_cons hk', List.take_succ_cons, List.take_zero,
        List.flatMap_singleton, hpass]
    rw [hX]
    convert hstep.append hih using 1
    simp only [sortBundles, slices_comp, slices_copy, slices_whiskerRight, slices_whiskerLeft,
      List.map_append, List.map_map, List.take_succ_eq_append_getElem hk', List.flatMap_append,
      List.flatMap_singleton, Function.comp_def, Slice.whisker_whisker,
      List.append_nil, hta, htb]

end Canon.ChainMail
