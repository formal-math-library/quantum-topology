/-
Paths round a loop counted by their turns.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.LoopLine
import Canon.Lemmas.Surface.FatGraph.Contract.Winding

/-!
# Paths round a loop

In the blown up graph an edge path which runs only along a loop at an unmarked vertex is, up to
backtracks, a power of the loop; the exponent is the change of the copy in the cover along it.

## Main definitions

* `Surface.FatGraph.powerWalk`, `Surface.FatGraph.loopWord`: the powers of a loop.

## Main results

* `Surface.FatGraph.pathEquiv_powerWalk_add`: they compose by adding the exponents.
* `Surface.FatGraph.FatMap.pathEquiv_prefixWord_run`: the image of a dart along a run over a loop.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G K : FatGraph} {c : G.Dart}

/-- The edge path which runs `n` times along a loop dart. -/
def powerWalk (H : FatGraph) (x : H.Dart) (n : ℤ) : List H.Dart :=
  if 0 ≤ n then List.replicate n.toNat x else List.replicate (-n).toNat (H.τ x)

theorem powerWalk_zero {H : FatGraph} (x : H.Dart) : H.powerWalk x 0 = [] := by simp [powerWalk]

theorem powerWalk_one {H : FatGraph} (x : H.Dart) : H.powerWalk x 1 = [x] := by simp [powerWalk]

theorem pathEquiv_powerWalk_succ {H : FatGraph} (x : H.Dart) (n : ℤ) :
    H.PathEquiv (H.powerWalk x n ++ [x]) (H.powerWalk x (n + 1)) := by
  rcases le_or_gt 0 n with h | h
  · refine PathEquiv.of_eq ?_
    rw [powerWalk, powerWalk, if_pos h, if_pos (by omega),
      show (n + 1).toNat = n.toNat + 1 by omega, List.replicate_succ']
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -((j : ℤ) + 1) := ⟨(-n).toNat - 1, by omega⟩
    have e : H.powerWalk x (-((j : ℤ) + 1) + 1) = List.replicate j (H.τ x) := by
      rcases j.eq_zero_or_pos with rfl | hj
      · simp [powerWalk]
      · rw [powerWalk, if_neg (by omega), show (-(-((j : ℤ) + 1) + 1)).toNat = j by omega]
    rw [e, powerWalk, if_neg (by omega), show (-(-((j : ℤ) + 1))).toNat = j + 1 by omega,
      List.replicate_succ', List.append_assoc]
    simpa using (PathEquiv.refl (List.replicate j (H.τ x))).append (pathEquiv_revWalk_self [x])

theorem pathEquiv_powerWalk_pred {H : FatGraph} (x : H.Dart) (n : ℤ) :
    H.PathEquiv (H.powerWalk x n ++ [H.τ x]) (H.powerWalk x (n - 1)) := by
  have h := (pathEquiv_powerWalk_succ x (n - 1)).symm.append (PathEquiv.refl [H.τ x])
  rw [sub_add_cancel, List.append_assoc] at h
  refine h.trans ?_
  simpa using (PathEquiv.refl (H.powerWalk x (n - 1))).append (pathEquiv_self_revWalk [x])

/-- Powers of a loop dart add. -/
theorem pathEquiv_powerWalk_add {H : FatGraph} (x : H.Dart) (n m : ℤ) :
    H.PathEquiv (H.powerWalk x n ++ H.powerWalk x m) (H.powerWalk x (n + m)) := by
  induction m using Int.induction_on with
  | zero => simp [powerWalk_zero, PathEquiv.refl]
  | succ m ih =>
    refine ((PathEquiv.refl _).append (pathEquiv_powerWalk_succ x (m : ℤ)).symm).trans ?_
    rw [← List.append_assoc, ← add_assoc]
    exact (ih.append (PathEquiv.refl _)).trans (pathEquiv_powerWalk_succ x _)
  | pred m ih =>
    refine ((PathEquiv.refl _).append (pathEquiv_powerWalk_pred x (-(m : ℤ))).symm).trans ?_
    rw [← List.append_assoc, ← add_sub_assoc]
    exact (ih.append (PathEquiv.refl _)).trans (pathEquiv_powerWalk_pred x _)

theorem revWalk_powerWalk {H : FatGraph} (x : H.Dart) (n : ℤ) :
    H.revWalk (H.powerWalk x n) = H.powerWalk x (-n) := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · rw [powerWalk, powerWalk, if_neg (by omega), if_pos (by omega), revWalk,
      List.reverse_replicate, List.map_replicate, H.τ_τ]
  · simp [powerWalk]
  · rw [powerWalk, powerWalk, if_pos (by omega), if_neg (by omega), revWalk,
      List.reverse_replicate, List.map_replicate, neg_neg]

/-- The path which goes `n` times round the loop `c` against its direction. -/
def loopWord (G : FatGraph) (c : G.Dart) (n : ℤ) : List G.blowUp.Dart :=
  G.blowUp.powerWalk (Sum.inl (G.τ c)) n

theorem loopWord_zero : G.loopWord c 0 = [] :=
  powerWalk_zero (H := G.blowUp) _

theorem loopWord_one : G.loopWord c 1 = ([Sum.inl (G.τ c)] : List G.blowUp.Dart) :=
  powerWalk_one (H := G.blowUp) _

theorem pathEquiv_loopWord_add (n m : ℤ) :
    G.blowUp.PathEquiv (G.loopWord c n ++ G.loopWord c m) (G.loopWord c (n + m)) :=
  pathEquiv_powerWalk_add (H := G.blowUp) _ n m

theorem revWalk_loopWord (n : ℤ) :
    G.blowUp.revWalk (G.loopWord c n) = G.loopWord c (-n) :=
  revWalk_powerWalk (H := G.blowUp) _ n

namespace FatMap

variable (g : FatMap K G)

/-- The junctions at the vertex of an unmarked dart are empty. -/
theorem junctionAt_eq_nil {d : K.Dart} {i : ℕ} (h0 : 0 < i) (hi : i < (g.word d).length)
    (h : (g.word d)[i] ∉ G.marked) : g.junctionAt d i = [] := by
  rw [g.junctionAt_of_pos h0 hi]
  refine g.junction_of_notMem (g.sameVertex_strandCross (s := ⟨d, ⟨i, hi⟩⟩) h0.ne') ?_
  exact fun hm => h ((g.sameVertex_over (g.sameVertex_strandCross
    (s := ⟨d, ⟨i, hi⟩⟩) h0.ne')).mem_marked.1 hm)

/-- The image of a dart along a run over the loop turns by the change of the copy. -/
theorem pathEquiv_prefixWord_run (hc : c ∉ G.marked) {d : K.Dart} {p i : ℕ} (hpi : p ≤ i)
    (hi : i < (g.word d).length)
    (h : ∀ k (hk : k < i), p ≤ k →
      (g.word d)[k]'(hk.trans hi) = c ∨ (g.word d)[k]'(hk.trans hi) = G.τ c)
    (hv : ∀ k (hk : k ≤ i), p < k → G.SameVertex c ((g.word d)[k]'(hk.trans_lt hi))) :
    G.blowUp.PathEquiv (g.prefixWord d i)
      (g.prefixWord d p ++ G.loopWord c (g.runLevel c d i - g.runLevel c d p)) := by
  induction i with
  | zero =>
    obtain rfl : p = 0 := by omega
    rw [sub_self, loopWord_zero, List.append_nil]
  | succ i ih =>
    rcases eq_or_lt_of_le hpi with rfl | hlt
    · rw [sub_self, loopWord_zero, List.append_nil]
    have ih' := ih (by omega) (by omega) (fun k hk hk' => h k (by omega) hk')
      fun k hk hk' => hv k (by omega) hk'
    have hnil : g.junctionAt d (i + 1) = [] :=
      g.junctionAt_eq_nil i.succ_pos hi fun hm => hc ((hv (i + 1) le_rfl hlt).mem_marked.2 hm)
    rw [g.prefixWord_succ (by omega), hnil, List.append_nil, g.runLevel_succ (by omega)]
    refine (ih'.append (PathEquiv.refl _)).trans ?_
    rw [List.append_assoc]
    refine (PathEquiv.refl _).append ?_
    rcases h i (by omega) (by omega) with e | e
    · rw [e, show G.loopLevel c c = -1 from if_pos rfl,
        show g.runLevel c d i + -1 - g.runLevel c d p =
          g.runLevel c d i - g.runLevel c d p - 1 by ring]
      have := pathEquiv_powerWalk_pred (H := G.blowUp) (Sum.inl (G.τ c))
        (g.runLevel c d i - g.runLevel c d p)
      rwa [show G.blowUp.τ (Sum.inl (G.τ c)) = Sum.inl c from congrArg Sum.inl (G.τ_τ c)] at this
    · rw [e, show G.loopLevel c (G.τ c) = 1 by rw [loopLevel, if_neg (G.τ_ne c), if_pos rfl],
        show g.runLevel c d i + 1 - g.runLevel c d p =
          g.runLevel c d i - g.runLevel c d p + 1 by ring]
      exact pathEquiv_powerWalk_succ (H := G.blowUp) _ _

end FatMap

end FatGraph

end Surface

end
