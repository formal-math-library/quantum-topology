import Canon.Hecke.JonesWenzl
import Canon.Lemmas.Garside.PermBraid
import Canon.Lemmas.Braid.SortBraid
import Canon.Lemmas.Soergel.BlockBimodule.Euler

/-!
# The words of the blocks are the permutations that keep the colours

For a colouring with intervals as colour classes the permutations of the words
`Soergel.blockWords c n` are those that keep every colour, each once, and the words are reduced.
So a sum over the words of a function of the length and of the braid is the sum over these
permutations of the function of the number of inversions and of the positive permutation braid
(`Soergel.sum_map_blockWords`).
-/

noncomputable section

namespace Soergel

open Garside.Perm

variable {m : ℕ} {ι : Type*} {c : Fin (m + 1) → ι}

/-- A word of crossings inside the blocks keeps the colours. -/
theorem apply_wordPerm {w : List (Fin m)}
    (h : ∀ l ∈ w, c l.castSucc = c l.succ) (y : Fin (m + 1)) : c (wordPerm w y) = c y := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [wordPerm_cons, Equiv.Perm.mul_apply, adjSwap_apply]
    split_ifs with h1 h2
    · rw [← h l List.mem_cons_self, ← h1]
      exact ih fun l' hl => h l' (List.mem_cons_of_mem l hl)
    · rw [h l List.mem_cons_self, ← h2]
      exact ih fun l' hl => h l' (List.mem_cons_of_mem l hl)
    · exact ih fun l' hl => h l' (List.mem_cons_of_mem l hl)

/-- A word fixes the strands above its letters. -/
theorem wordPerm_apply_of_lt {w : List (Fin m)} {M : ℕ} (h : ∀ l ∈ w, (l : ℕ) < M)
    {y : Fin (m + 1)} (hy : M < y) : wordPerm w y = y := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [wordPerm_cons, Equiv.Perm.mul_apply, ih fun l' hl => h l' (List.mem_cons_of_mem l hl),
      adjSwap_apply, if_neg, if_neg]
    all_goals
      have := h l List.mem_cons_self
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      omega

/-- The letters of a run are crossings of neighbours of one colour, below its end. -/
theorem of_mem_blockRuns' {N : ℕ} {x : List (Fin m)} (hx : x ∈ blockRuns c N) {l : Fin m}
    (hl : l ∈ x) : c l.castSucc = c l.succ ∧ (l : ℕ) < N :=
  of_mem_blockRuns hx hl

/-- A strand with an earlier one of its colour is the upper strand of a crossing in its block. -/
theorem exists_succ_of_earlierCount_pos (hc : HasIntervalFibres c) {v : Fin (m + 1)}
    (h : 0 < earlierCount c v) : ∃ j : Fin m, j.succ = v ∧ c j.castSucc = c j.succ :=
  eq_of_earlierCount_pos hc h

/-- The runs ending at the upper strand of a crossing inside a block. -/
theorem blockRuns_succ {j : Fin m} (hcol : c j.castSucc = c j.succ) :
    (blockRuns c (j.succ : Fin (m + 1)) : List (List (Fin m))) =
      [] :: (blockRuns c (j.castSucc : Fin (m + 1))).map (fun z : List (Fin m) => z ++ [j]) :=
  blockRuns_hi (n := m + 1) (i := j) hcol

/-- The number of earlier strands of the colour grows by one along a crossing inside a block. -/
theorem earlierCount_succ {j : Fin m} (hcol : c j.castSucc = c j.succ) :
    earlierCount c j.succ = earlierCount c j.castSucc + 1 :=
  earlierCount_hi (n := m + 1) (i := j) hcol

/-- A run lengthens every permutation that is increasing towards its end, and moves its end down
by its length. -/
theorem blockRuns_spec (hc : HasIntervalFibres c) : ∀ (d : ℕ) (v : Fin (m + 1)),
    earlierCount c v = d → ∀ z : List (Fin m), z ∈ blockRuns c v →
      (wordPerm z v : ℕ) + z.length = v ∧
      ∀ u : Equiv.Perm (Fin (m + 1)), (∀ p : Fin (m + 1), (p : ℕ) < v → u⁻¹ p < u⁻¹ v) →
        invCount (wordPerm z * u) = z.length + invCount u := by
  intro d
  induction d with
  | zero =>
    intro v h z hz
    rw [blockRuns_eq_of_earlierCount h] at hz
    obtain rfl : z = [] := List.mem_singleton.1 hz
    exact ⟨rfl, fun u _ => by simp⟩
  | succ d ih =>
    intro v h z hz
    obtain ⟨j, rfl, hcol⟩ := exists_succ_of_earlierCount_pos hc (v := v) (by omega)
    rw [earlierCount_succ hcol] at h
    rw [blockRuns_succ hcol, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨rfl, fun u _ => by simp⟩
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    obtain ⟨h1, h2⟩ := ih j.castSucc (by omega) z' hz'
    rw [wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one, List.length_append,
      List.length_singleton]
    refine ⟨?_, fun u hu => ?_⟩
    · rw [Equiv.Perm.mul_apply, adjSwap_succ, Fin.val_succ]
      rw [Fin.val_castSucc] at h1
      omega
    · have hlt : u⁻¹ j.castSucc < u⁻¹ j.succ := hu _ (by simp)
      rw [mul_assoc, h2 (adjSwap j * u) fun p hp => ?_, invCount_adjSwap_mul_of_lt hlt]
      · omega
      rw [mul_inv_rev, adjSwap_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, adjSwap_castSucc,
        adjSwap_apply, if_neg (fun he => by rw [he] at hp; exact lt_irrefl _ hp),
        if_neg (fun he => by rw [he] at hp; simp at hp)]
      exact hu p (lt_trans hp (by simp))

/-- Every earlier strand of the colour is the image of the end of a run. -/
theorem exists_mem_blockRuns_apply (hc : HasIntervalFibres c) : ∀ (d : ℕ) (v : Fin (m + 1)),
    earlierCount c v = d → ∀ j ≤ v, c j = c v →
      ∃ z : List (Fin m), z ∈ blockRuns c v ∧ wordPerm z v = j := by
  classical
  intro d
  induction d with
  | zero =>
    intro v h j hj hcj
    refine ⟨[], by simp [blockRuns_eq_of_earlierCount h], ?_⟩
    by_contra hne
    have : j ∈ (∅ : Finset (Fin (m + 1))) := by
      rw [← Finset.card_eq_zero.1 h]
      simp [hcj, lt_of_le_of_ne hj (Ne.symm hne)]
    simp at this
  | succ d ih =>
    intro v h j hj hcj
    obtain ⟨l, rfl, hcol⟩ := exists_succ_of_earlierCount_pos hc (v := v) (by omega)
    rw [earlierCount_succ hcol] at h
    rw [blockRuns_succ hcol]
    rcases hj.eq_or_lt with rfl | hlt
    · exact ⟨[], List.mem_cons_self, rfl⟩
    have hle : j ≤ l.castSucc := by
      simp only [Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hlt ⊢
      omega
    obtain ⟨z, hz, hzv⟩ := ih l.castSucc (by omega) j hle (hcj.trans hcol.symm)
    refine ⟨z ++ [l], List.mem_cons_of_mem _ (List.mem_map.2 ⟨z, hz, rfl⟩), ?_⟩
    rw [wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one, Equiv.Perm.mul_apply, adjSwap_succ]
    exact hzv

/-- The words are reduced, and their permutations are, each once, the permutations of the
strands before `N` that keep the colours. -/
theorem blockWords_spec (hc : HasIntervalFibres c) : ∀ N ≤ m + 1,
    (∀ x : List (Fin m), x ∈ blockWords c N → Garside.Perm.IsReduced x) ∧
      List.Nodup ((blockWords c N).map fun x : List (Fin m) => wordPerm x) ∧
      ∀ π : Equiv.Perm (Fin (m + 1)),
        π ∈ (blockWords c N).map (fun x : List (Fin m) => wordPerm x) ↔
          (∀ y, c (π y) = c y) ∧ ∀ y : Fin (m + 1), N ≤ y → π y = y := by
  classical
  intro N
  induction N with
  | zero =>
    intro _
    refine ⟨fun x hx => ?_, by simp [blockWords], fun π => ?_⟩
    · obtain rfl : x = [] := List.mem_singleton.1 hx
      exact isReduced_nil
    · simp only [blockWords, List.map_cons, List.map_nil, List.mem_singleton]
      exact ⟨fun h => by subst h; simp, fun h => Equiv.ext fun y => h.2 y (Nat.zero_le _)⟩
  | succ N ih =>
    intro hN
    obtain ⟨v, rfl⟩ : ∃ v : Fin (m + 1), (v : ℕ) = N := ⟨⟨N, by omega⟩, rfl⟩
    obtain ⟨hred, hnd, hmem⟩ := ih (by omega)
    have hrun := blockRuns_spec hc _ v rfl
    have hy : ∀ y : List (Fin m), y ∈ blockWords c v →
        wordPerm y v = v ∧ ∀ p : Fin (m + 1), (p : ℕ) < v → (wordPerm y)⁻¹ p < v := by
      intro y hy
      obtain ⟨-, hfix⟩ := (hmem _).1 (List.mem_map_of_mem hy)
      refine ⟨hfix v le_rfl, fun p hp => ?_⟩
      by_contra hle
      have h1 := hfix _ (not_lt.1 hle)
      rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h1
      rw [Equiv.Perm.coe_inv, ← h1] at hle
      exact hle hp
    refine ⟨fun x hx => ?_, ?_, fun π => ⟨fun hπ => ?_, fun hπ => ?_⟩⟩
    · obtain ⟨z, hz, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hx
      rw [Garside.Perm.IsReduced, wordPerm_append, (hrun z hz).2 (wordPerm y) fun p hp => ?_,
        hred y hy', List.length_append]
      rw [Equiv.Perm.inv_eq_iff_eq.2 (hy y hy').1.symm]
      exact (hy y hy').2 p hp
    · rw [blockWords, List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun z _ => ?_, ?_⟩
      · have h := hnd.map (f := fun π => wordPerm (m := m) z * π) fun a b => mul_left_cancel
        rw [List.map_map] at h
        rw [List.map_map]
        refine (congrArg List.Nodup (List.map_congr_left fun x _ => ?_)).mp h
        exact (wordPerm_append (m := m) z x).symm
      · have hnr : ((blockRuns c v).map List.length).Nodup := by
          rw [map_length_blockRuns hc _ v rfl]
          exact List.nodup_range
        refine List.Nodup.pairwise_of_forall_ne hnr.of_map fun z hz z' hz' hne => ?_
        refine List.disjoint_left.2 fun π h h' => hne ?_
        simp only [List.map_map, List.mem_map, Function.comp_apply] at h h'
        obtain ⟨y, hy1, rfl⟩ := h
        obtain ⟨y', hy2, h'⟩ := h'
        have h2 := congrArg (fun π : Equiv.Perm (Fin (m + 1)) => (π v : ℕ)) h'
        simp only [wordPerm_append, Equiv.Perm.mul_apply, (hy y hy1).1, (hy y' hy2).1] at h2
        exact List.inj_on_of_nodup_map hnr hz hz'
          (by have := (hrun z hz).1; have := (hrun z' hz').1; omega)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hπ
      obtain ⟨z, hz, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hx
      obtain ⟨hcol, hfix⟩ := (hmem _).1 (List.mem_map_of_mem hy')
      simp only [wordPerm_append, Equiv.Perm.mul_apply]
      refine ⟨fun p => ?_, fun p hp => ?_⟩
      · exact (apply_wordPerm (fun l hl => (of_mem_blockRuns' hz hl).1) _).trans (hcol p)
      · rw [hfix p (by omega)]
        exact wordPerm_apply_of_lt (fun l hl => (of_mem_blockRuns' hz hl).2) (by omega)
    · obtain ⟨hcol, hfix⟩ := hπ
      have hle : π v ≤ v := by
        by_contra hgt
        have h := hfix (π v) (Nat.succ_le_of_lt (not_le.1 hgt))
        exact hgt (le_of_eq (π.injective h))
      obtain ⟨z, hz, hzv⟩ := exists_mem_blockRuns_apply hc _ v rfl (π v) hle (hcol v)
      have hyS : (wordPerm z)⁻¹ * π ∈ (blockWords c v).map fun x : List (Fin m) => wordPerm x := by
        refine (hmem _).2 ⟨fun p => ?_, fun p hp => ?_⟩
        · rw [Equiv.Perm.mul_apply, ← hcol p]
          conv_rhs => rw [← (wordPerm z).apply_symm_apply (π p)]
          exact (apply_wordPerm (fun l hl => (of_mem_blockRuns' hz hl).1) _).symm
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
          rcases hp.eq_or_lt with h | h
          · obtain rfl : v = p := Fin.ext h
            exact hzv.symm
          · rw [hfix p h]
            exact (wordPerm_apply_of_lt (fun l hl => (of_mem_blockRuns' hz hl).2) h).symm
      obtain ⟨y, hy', hyπ⟩ := List.mem_map.1 hyS
      refine List.mem_map.2 ⟨z ++ y, List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨y, hy', rfl⟩⟩, ?_⟩
      rw [wordPerm_append, hyπ, mul_inv_cancel_left]

/-- **Sums over the words of the blocks** are sums over the permutations that keep the colours,
the length becoming the number of inversions and the word the positive permutation braid. -/
theorem sum_map_blockWords {A : Type*} [AddCommMonoid A] {n : ℕ} [DecidableEq ι] {c : Fin n → ι}
    (hc : HasIntervalFibres c) (f : ℕ → Braid.BraidGroup n → A) :
    ((blockWords c n).map fun x => f x.length
        (Braid.BraidGroup.mk n (FreeGroup.mk (x.map fun l => (l, true))))).sum =
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ y, c (π y) = c y),
        f (invCount π) (Hecke.positivePermBraid π) := by
  cases n with
  | zero =>
    rw [show (Finset.univ.filter fun π : Equiv.Perm (Fin 0) => ∀ y, c (π y) = c y) =
      {1} from Finset.ext fun π => by simp [Subsingleton.elim π 1], Finset.sum_singleton,
      invCount_one]
    simp only [blockWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_nil]
    exact congrArg (f 0) (map_one _)
  | succ m =>
    obtain ⟨hred, hnd, hmem⟩ := blockWords_spec hc (m + 1) le_rfl
    have hset : (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) => ∀ y, c (π y) = c y) =
        ((blockWords c (m + 1)).map fun x : List (Fin m) => wordPerm x).toFinset := by
      ext π
      rw [List.mem_toFinset, hmem, Finset.mem_filter]
      exact ⟨fun h => ⟨h.2, fun y hy => absurd y.isLt (by omega)⟩,
        fun h => ⟨Finset.mem_univ _, h.1⟩⟩
    rw [hset, List.sum_toFinset _ hnd, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    rw [Function.comp_apply, hred x hx, mk_map_true]
    exact congrArg (f _) (permBraid_wordPerm (Braid.braidRel_σ m) (hred x hx)).symm

end Soergel
