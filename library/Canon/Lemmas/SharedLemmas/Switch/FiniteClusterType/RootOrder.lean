import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.EulerForm

/-!
# An ordering of the positive roots along a Coxeter element

For an ordering of the indices of a Cartan datum of finite type, reflecting repeatedly in the first
index and moving it to the end turns every positive root negative after finitely many steps. The
step at which this happens orders the positive roots so that the Euler form is non-negative forwards
and non-positive backwards along the order. For a quiver of finite type this is the directedness of
its category of representations; here it is proved by reflections alone.

## Main declarations

* `SharedLemmas.ClusterType.passMap`: the product of the first reflections.
* `SharedLemmas.ClusterType.exists_isRootKey`: the ordering exists.
-/

open Finset QuantumGroup

namespace SharedLemmas.ClusterType

variable {ι : Type*} [Fintype ι]

/-- The rank of an index in an ordering: the number of indices before it. -/
def position (r : ι → ℕ) (i : ι) : ℕ :=
  #{j | r j < r i}

/-- The positions are below the number of indices. -/
theorem position_lt (r : ι → ℕ) (i : ι) : position r i < Fintype.card ι :=
  card_lt_univ_of_notMem (x := i) (by simp)

/-- The positions keep the order of the ranks. -/
theorem position_lt_position {r : ι → ℕ} {i j : ι} : position r i < position r j ↔ r i < r j := by
  have key : ∀ a b, r a ≤ r b → position r a ≤ position r b := fun a b hab =>
    card_le_card fun p hp => by simp only [mem_filter, mem_univ, true_and] at hp ⊢; omega
  refine ⟨fun h => not_le.1 fun h' => (key j i h').not_gt h, fun h => ?_⟩
  refine card_lt_card ⟨fun p hp => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢; omega
  · simpa using hsub (by simp [h] : i ∈ ({p | r p < r j} : Finset ι))

variable {r : ι → ℕ} (hr : r.Injective)

include hr in
/-- Distinct indices have distinct positions. -/
theorem position_injective : (position r).Injective := fun i j h => hr <| by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h' | h' <;> have := position_lt_position.2 h' <;> omega

variable (r) in
/-- The rank of an index after `N` steps of moving the first index to the end. -/
def rotatedRank (N : ℕ) (i : ι) : ℕ :=
  (((position r i : ℤ) - N) % (Fintype.card ι : ℤ)).toNat

include hr in
/-- The first index after any number of steps. -/
theorem exists_rotatedRank_eq_zero [Nonempty ι] (N : ℕ) :
    ∃ i, position r i = N % Fintype.card ι ∧ rotatedRank r N i = 0 := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  have hinj : Function.Injective
      fun i => (⟨position r i, position_lt r i⟩ : Fin (Fintype.card ι)) := fun i j h =>
    position_injective hr (Fin.mk.inj_iff.1 h)
  obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩).2
    ⟨N % Fintype.card ι, Nat.mod_lt _ hn⟩
  have hi' : position r i = N % Fintype.card ι := Fin.mk.inj_iff.1 hi
  refine ⟨i, hi', ?_⟩
  rw [rotatedRank, hi', Int.natCast_mod, Int.emod_sub_emod, sub_self]
  simp

include hr in
/-- The rotated ranks are injective. -/
theorem rotatedRank_injective (N : ℕ) : (rotatedRank r N).Injective := by
  intro i j h
  have : Nonempty ι := ⟨i⟩
  have hn : (0 : ℤ) < (Fintype.card ι : ℤ) := by exact_mod_cast Fintype.card_pos
  have h' : ((position r i : ℤ) - N) % Fintype.card ι =
      ((position r j : ℤ) - N) % Fintype.card ι := by
    have h1 := Int.emod_nonneg ((position r i : ℤ) - N) hn.ne'
    have h2 := Int.emod_nonneg ((position r j : ℤ) - N) hn.ne'
    simp only [rotatedRank] at h
    omega
  rw [Int.emod_sub_cancel_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast position_lt r i),
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast position_lt r j)] at h'
  exact position_injective hr (by exact_mod_cast h')

/-- One step of the rotation sends the first index to the end and lowers the other ranks. -/
theorem rotatedRank_succ (N : ℕ) (i : ι) :
    rotatedRank r (N + 1) i =
      if rotatedRank r N i = 0 then Fintype.card ι - 1 else rotatedRank r N i - 1 := by
  have : Nonempty ι := ⟨i⟩
  have hn : (0 : ℤ) < (Fintype.card ι : ℤ) := by exact_mod_cast Fintype.card_pos
  set a := (position r i : ℤ) - N with ha
  have h1 := Int.emod_nonneg a hn.ne'
  have h2 := Int.emod_lt_of_pos a hn
  have h3 : (position r i : ℤ) - (N + 1 : ℕ) = a - 1 := by push_cast; omega
  simp only [rotatedRank, ← ha, h3]
  rw [← Int.emod_sub_emod]
  split_ifs with h
  · rw [show a % (Fintype.card ι : ℤ) - 1 = ((Fintype.card ι : ℤ) - 1) + (-1) * Fintype.card ι by
      omega, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega

variable [DecidableEq ι] (C : CartanDatum ι)

open Classical in
variable (r) in
/-- The product of the first `N` reflections of the rotation, the last one on the left. -/
noncomputable def passMap : ℕ → (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)
  | 0 => LinearEquiv.refl ℤ _
  | N + 1 =>
    if h : ∃ i, rotatedRank r N i = 0 then (passMap N).trans (refl C h.choose) else passMap N

include hr

/-- One step of the pass is the reflection in the current first index. -/
theorem passMap_succ {N : ℕ} {i : ι} (hi : rotatedRank r N i = 0) (x : ι → ℤ) :
    passMap r C (N + 1) x = refl C i (passMap r C N x) := by
  have h : ∃ j, rotatedRank r N j = 0 := ⟨i, hi⟩
  have : h.choose = i := rotatedRank_injective hr N (h.choose_spec.trans hi.symm)
  simp [passMap, dif_pos h, this]

/-- The current Euler form is the first one carried along the pass. -/
theorem euler_passMap [Nonempty ι] (N : ℕ) (x y : ι → ℤ) :
    euler C (rotatedRank r N) (passMap r C N x) (passMap r C N y) = euler C r x y := by
  induction N with
  | zero =>
    have hpos : ∀ p, rotatedRank r 0 p = position r p := fun p => by
      rw [rotatedRank, Nat.cast_zero, sub_zero,
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast position_lt r p)]
      omega
    rw [euler_congr C (r' := r) fun i j => by rw [hpos, hpos, position_lt_position]]
    rfl
  | succ N ih =>
    obtain ⟨i, -, hi⟩ := exists_rotatedRank_eq_zero hr N
    rw [passMap_succ hr C hi, passMap_succ hr C hi, ← ih]
    have hne : ∀ j, j ≠ i → rotatedRank r N j ≠ 0 := fun j hj h =>
      hj (rotatedRank_injective hr N (h.trans hi.symm))
    refine euler_refl_rotate C (fun j hj => ?_) (fun j hj => ?_) (fun p q hp hq => ?_) _ _
    · have := hne j hj; omega
    · have h2 : rotatedRank r N j < Fintype.card ι := by
        have hn : (0 : ℤ) < (Fintype.card ι : ℤ) := by exact_mod_cast Fintype.card_pos
        have := Int.emod_lt_of_pos ((position r j : ℤ) - N) hn
        simp only [rotatedRank]
        omega
      rw [rotatedRank_succ, rotatedRank_succ, if_neg (hne j hj), if_pos hi]
      have := hne j hj
      omega
    · rw [rotatedRank_succ, rotatedRank_succ, if_neg (hne p hp), if_neg (hne q hq)]
      have := hne p hp
      have := hne q hq
      omega

/-- During the first pass a coordinate changes only at the step of its index. -/
theorem passMap_apply [Nonempty ι] (x : ι → ℤ) {N : ℕ} (hN : N ≤ Fintype.card ι) (j : ι)
    (hj : N ≤ position r j) : passMap r C N x j = x j := by
  induction N with
  | zero => rfl
  | succ N ih =>
    obtain ⟨i, hi', hi⟩ := exists_rotatedRank_eq_zero hr N
    rw [Nat.mod_eq_of_lt (by omega)] at hi'
    rw [passMap_succ hr C hi, refl_apply_of_ne C (fun h => by subst h; omega),
      ih (by omega) (by omega)]

/-- After its step a coordinate keeps its value until the end of the first pass. -/
theorem passMap_apply_of_lt [Nonempty ι] (x : ι → ℤ) {N K : ℕ} (hNK : N + K ≤ Fintype.card ι)
    (j : ι) (hj : position r j < N) : passMap r C (N + K) x j = passMap r C N x j := by
  induction K with
  | zero => rfl
  | succ K ih =>
    obtain ⟨i, hi', hi⟩ := exists_rotatedRank_eq_zero hr (N + K)
    rw [Nat.mod_eq_of_lt (by omega)] at hi'
    rw [← Nat.add_assoc, passMap_succ hr C hi, refl_apply_of_ne C (fun h => by subst h; omega),
      ih (by omega)]

/-- A complete pass may be done first. -/
theorem passMap_card_add [Nonempty ι] (N : ℕ) (x : ι → ℤ) :
    passMap r C (Fintype.card ι + N) x = passMap r C N (passMap r C (Fintype.card ι) x) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    obtain ⟨i, -, hi⟩ := exists_rotatedRank_eq_zero hr N
    have hi' : rotatedRank r (Fintype.card ι + N) i = 0 := by
      rw [rotatedRank] at hi ⊢
      rw [show (position r i : ℤ) - (Fintype.card ι + N : ℕ) =
        ((position r i : ℤ) - N) + (-1) * Fintype.card ι by push_cast; ring,
        Int.add_mul_emod_self_right, hi]
    rw [← Nat.add_assoc, passMap_succ hr C hi', passMap_succ hr C hi, ih]

/-- A root stays a root along the pass. -/
theorem passMap_mem_roots [Nonempty ι] {x : ι → ℤ} (h : x ∈ C.roots) (N : ℕ) :
    passMap r C N x ∈ C.roots := by
  induction N with
  | zero => exact h
  | succ N ih =>
    obtain ⟨i, -, hi⟩ := exists_rotatedRank_eq_zero hr N
    rw [passMap_succ hr C hi, refl_apply]
    exact C.rootReflection_mem_roots i ih

variable {C} (hC : C.IsFiniteType)
include hC

/-- A Coxeter element fixes no non-zero vector. -/
theorem eq_zero_of_passMap_eq [Nonempty ι] {x : ι → ℤ}
    (hx : passMap r C (Fintype.card ι) x = x) : x = 0 := by
  have hall : ∀ N, N ≤ Fintype.card ι → passMap r C N x = x := fun N hN => funext fun j => by
    by_cases hj : N ≤ position r j
    · exact passMap_apply hr C x hN j hj
    · obtain ⟨K, hK⟩ := Nat.le.dest hN
      rw [← passMap_apply_of_lt hr C x hK.le j (by omega), hK, hx]
  refine hC.toWeight_injective ((funext fun i => ?_).trans C.toWeight_zero.symm)
  obtain ⟨j, hj', hj⟩ := exists_rotatedRank_eq_zero hr (position r i)
  rw [Nat.mod_eq_of_lt (position_lt r i)] at hj'
  obtain rfl := position_injective hr hj'
  have h1 := hall (position r j + 1) (position_lt r j)
  rw [passMap_succ hr C hj, hall _ (position_lt r j).le, refl_apply,
    CartanDatum.rootReflection] at h1
  simpa using congrFun h1 j

/-- Every root is not positive at some step of the pass. -/
theorem exists_not_nonneg_passMap [Nonempty ι] {x : ι → ℤ} (h : x ∈ C.roots) :
    ∃ N, ¬ 0 ≤ passMap r C N x := by
  by_contra hc
  push Not at hc
  set G := passMap r C (Fintype.card ι)
  set orb : ℕ → ι → ℤ := fun m => passMap r C (Fintype.card ι * m) x
  have horb : ∀ m, orb (m + 1) = G (orb m) := by
    have hcomm : ∀ m z, passMap r C (Fintype.card ι * m) (G z) =
        G (passMap r C (Fintype.card ι * m) z) := by
      intro m
      induction m with
      | zero => intro z; simp [G, passMap]
      | succ m ih =>
        intro z
        rw [Nat.mul_succ, Nat.add_comm, passMap_card_add hr, passMap_card_add hr, ih]
    intro m
    simp only [orb]
    rw [Nat.mul_succ, Nat.add_comm, passMap_card_add hr]
    exact hcomm m x
  have hfin : (Set.range orb).Finite := hC.finite_roots.subset <| by
    rintro _ ⟨m, rfl⟩
    exact passMap_mem_roots hr C h _
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, a < b ∧ orb a = orb b := by
    by_contra hcon
    push Not at hcon
    exact Set.infinite_range_of_injective (fun a b e => by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · exact hcon a b h' e
      · exact hcon b a h' e.symm) hfin
  set w := ∑ m ∈ Finset.Ico a b, orb m with hw
  have hfix : G w = w := by
    rw [hw, map_sum]
    simp only [← horb]
    have h1 := sum_Ico_succ_top hab.le orb
    have h2 := sum_eq_sum_Ico_succ_bot (show a < b + 1 by omega) orb
    rw [sum_Ico_add' orb a b 1]
    rw [h2, hne, add_comm] at h1
    exact add_right_cancel h1
  have hzero := eq_zero_of_passMap_eq hr hC hfix
  refine C.ne_zero_of_mem_roots (passMap_mem_roots hr C h (Fintype.card ι * a))
    (le_antisymm ?_ (hc _))
  rw [← hzero, hw]
  exact single_le_sum (f := orb) (fun m _ => hc _) (mem_Ico.2 ⟨le_rfl, hab⟩)

omit hr hC

variable (C r) in
/-- A key orders the positive roots so that the Euler form is non-negative forwards and
non-positive backwards. -/
def IsRootKey (key : (ι → ℤ) → ℕ) : Prop :=
  ∀ a ∈ C.positiveRoots, ∀ b ∈ C.positiveRoots,
    (key a = key b → a = b) ∧ (key a < key b → 0 ≤ euler C r a b ∧ euler C r b a ≤ 0)

include hr hC in
/-- The positive roots of an ordering have a key. -/
theorem exists_isRootKey : ∃ key, IsRootKey r C key := by
  classical
  refine ⟨fun x => if h : ∃ N, ¬ 0 ≤ passMap r C N x then Nat.find h else 0, ?_⟩
  intro a ha b hb
  have : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact C.ne_zero_of_mem_roots ha.1 (funext fun i => isEmptyElim i)
  have ea := exists_not_nonneg_passMap hr hC ha.1
  have eb := exists_not_nonneg_passMap hr hC hb.1
  simp only [dif_pos ea, dif_pos eb]
  have hlast : ∀ x ∈ C.positiveRoots, ∀ h : ∃ N, ¬ 0 ≤ passMap r C N x,
      ∃ N i, Nat.find h = N + 1 ∧ rotatedRank r N i = 0 ∧ passMap r C N x = Pi.single i 1 := by
    intro x hx h
    have h0 : Nat.find h ≠ 0 := fun e => by
      have := Nat.find_spec h
      rw [e] at this
      exact this hx.2
    obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero h0
    obtain ⟨i, -, hi⟩ := exists_rotatedRank_eq_zero hr N
    refine ⟨N, i, hN, hi, ?_⟩
    by_contra hne
    have hpos : 0 ≤ passMap r C N x := not_not.1 (Nat.find_min h (by omega))
    have := Nat.find_spec h
    rw [hN, passMap_succ hr C hi, refl_apply] at this
    exact this (hC.rootReflection_mem_positiveRoots ⟨passMap_mem_roots hr C hx.1 N, hpos⟩ hne).2
  obtain ⟨N, i, hNa, hi, hai⟩ := hlast a ha ea
  refine ⟨fun e => ?_, fun hlt => ?_⟩
  · obtain ⟨N', i', hNb, hi', hbi⟩ := hlast b hb eb
    obtain rfl : N = N' := by omega
    obtain rfl : i = i' := rotatedRank_injective hr N (hi.trans hi'.symm)
    exact (passMap r C N).injective (hai.trans hbi.symm)
  · have hfirst : ∀ j, j ≠ i → rotatedRank r N i < rotatedRank r N j := fun j hj => by
      have : rotatedRank r N j ≠ 0 := fun h => hj (rotatedRank_injective hr N (h.trans hi.symm))
      omega
    have hbN : 0 ≤ passMap r C N b := not_not.1 (Nat.find_min eb (by omega))
    have hbN' : 0 ≤ passMap r C (N + 1) b := not_not.1 (Nat.find_min eb (by omega))
    rw [passMap_succ hr C hi] at hbN'
    rw [← euler_passMap hr C N a b, ← euler_passMap hr C N b a, hai, euler_first_left C hfirst,
      euler_first_right C (rotatedRank_injective hr N) hfirst]
    have h1 : (0 : ℚ) ≤ passMap r C N b i := by exact_mod_cast hbN i
    have h2 : (0 : ℚ) ≤ refl C i (passMap r C N b) i := by exact_mod_cast hbN' i
    exact ⟨by positivity, neg_nonpos.2 (by positivity)⟩

end SharedLemmas.ClusterType
