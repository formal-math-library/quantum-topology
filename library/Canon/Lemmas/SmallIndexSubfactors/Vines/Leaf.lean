/-
Finished states of the translated search at index five.
-/
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Closed
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Translate
import Canon.Lemmas.SmallIndexSubfactors.Vines.Search

/-!
# Vines as leaves of the translated search

A state recorded from an even depth `m` that starts with `r` chain edges and ends in an empty
depth describes a finished graph behind a chain of depths `0, …, m + r`. The program finds the
few `m + r` at which its modulus is `√5`; those of the wrong parity are discarded.

* `SmallIndexSubfactors.Vines.isVineLeaf`: the leaf test.
* `SmallIndexSubfactors.Vines.allowed_of_isVineLeaf`: its soundness.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration

namespace SmallIndexSubfactors.Vines

/-- The leaf test on the rows of one graph of a state with `r` chain edges at its start: the last
depth is empty and every possible chain length of the parity of `r` passes `ok`. -/
def isVineLeaf (r : ℕ) (ok : ℕ → Bool) (T : List (List (List ℕ))) : Bool :=
  Nat.ble r T.length && endsEmpty T &&
    match finishedLengths (T.drop r) with
    | none => false
    | some zs => zs.all fun n => n % 2 != r % 2 || ok n

variable {V : Type*} {G : WGraph V}

/-- The level at a depth of the chain is the vertex of the chain alone. -/
theorem levelList_eq_chain {n k : ℕ} {c : ℕ → V} (hc : G.IsChainOf n c) (hk : k < n) {l : List V}
    (hl : IsLevelList G k l) : l = [c k] :=
  List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hl.1 (List.nodup_singleton _)).2 fun v =>
    ⟨fun hv => List.mem_singleton.2 ((hc.1 k hk).2 v ((hl.2 v).1 hv)),
      fun hv => (hl.2 v).2 (List.mem_singleton.1 hv ▸ (hc.1 k hk).1)⟩)

/-- **The tail of a finished state.** If the last stored level from the depth `m` on is empty, the
levels above the end of the chain hold all deeper vertices. -/
theorem tail_of_endsEmpty {d : ℝ} (hG : G.IsGraded d) {m r : ℕ} {c : ℕ → V}
    (hc : G.IsChainOf (m + r + 1) c) {T : List (List (List ℕ))} (hr : r ≤ T.length)
    (hempty : endsEmpty T = true) (lv : ℕ → List V)
    (hlv : ∀ i, i ≤ T.length → IsLevelList G (m + i) (lv i))
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow G (lv i))) :
    lv r = [c (m + r)] ∧
      (∀ i, i < (T.drop r).length →
        IsLevelList G (m + r + i + 1) (lv (r + (i + 1)))) ∧
      (∀ i, i < (T.drop r).length → (T.drop r).getD i [] =
        (lv (r + (i + 1))).map (levelRow G (lv (r + i)))) ∧
      ∀ v, G.depth v ≤ m + r + (T.drop r).length := by
  have hfin := depth_le_add_of_endsEmpty hG lv hlv hrows hempty
  have hbase : lv r = [c (m + r)] := levelList_eq_chain hc (Nat.lt_succ_self _) (hlv r hr)
  refine ⟨hbase, fun i hi => ?_, fun i hi => ?_, fun v => ?_⟩
  · rw [List.length_drop] at hi
    have := hlv (r + (i + 1)) (by omega)
    rwa [show m + (r + (i + 1)) = m + r + i + 1 by omega] at this
  · rw [List.length_drop] at hi
    have hri : r + i < T.length := by omega
    rw [List.getD_eq_getElem _ _ (by rw [List.length_drop]; exact hi), List.getElem_drop,
      ← List.getD_eq_getElem T [] hri, hrows (r + i) hri]
    rfl
  · rw [List.length_drop]
    have := hfin v
    omega

/-- **Soundness of the leaf test.** If the rows of a graph from the even depth `m` on pass the
test, the length `m + r` of its initial chain passes `ok`. -/
theorem allowed_of_isVineLeaf (hG : G.IsGraded (√5)) {m r : ℕ} (hm : Even m) {c : ℕ → V}
    (hc : G.IsChainOf (m + r + 1) c) {ok : ℕ → Bool} {T : List (List (List ℕ))}
    (hleaf : isVineLeaf r ok T = true) (lv : ℕ → List V)
    (hlv : ∀ i, i ≤ T.length → IsLevelList G (m + i) (lv i))
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow G (lv i))) :
    ok (m + r) = true := by
  simp only [isVineLeaf, Bool.and_eq_true, Nat.ble_eq] at hleaf
  obtain ⟨⟨hr, hempty⟩, hzs⟩ := hleaf
  obtain ⟨hbase, hlv', hrows', hfin⟩ := tail_of_endsEmpty hG hc hr hempty lv hlv hrows
  cases hf : finishedLengths (T.drop r) with
  | none => rw [hf] at hzs; simp at hzs
  | some zs =>
    rw [hf] at hzs
    have hmem := length_mem_of_finishedLengths hG hc hf (fun i => lv (r + i)) hbase hlv' hrows' hfin
    have h := List.all_eq_true.1 hzs _ hmem
    rw [Bool.or_eq_true, bne_iff_ne] at h
    refine h.resolve_left fun hne => hne ?_
    obtain ⟨j, hj⟩ := hm
    omega

end SmallIndexSubfactors.Vines
