/-
Peripheral loops and the graph in which they are shrunk to punctures.
-/
import Canon.Lemmas.Surface.FatGraph.BoundaryCycle
import Canon.Lemmas.Surface.FatGraph.CyclicOrder

/-!
# Shrinking peripheral loops

A monogon is a loop which is a whole boundary cycle.  When monogons at different unmarked
vertices are deleted, these vertices become marked and the other darts keep their cyclic orders.

## Main definitions

* `Surface.FatGraph.IsMonogonSet`: loops at different unmarked vertices which are boundary cycles.
* `Surface.FatGraph.capLoops`: the graph without them, with their vertices marked.

## Main results

* `Surface.FatGraph.IsMonogonSet.sameVertex_iff`, `Surface.FatGraph.IsMonogonSet.btw_iff`: the
  vertices and cyclic orders are those of the given graph.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {L : Set G.Dart}

/-- Loops at different unmarked vertices, each a boundary cycle and not alone at its vertex. -/
structure IsMonogonSet (G : FatGraph) (L : Set G.Dart) : Prop where
  /-- Each is a boundary cycle. -/
  next_eq : ∀ c ∈ L, G.next c = c
  /-- Their vertices are unmarked. -/
  notMem_marked : ∀ c ∈ L, c ∉ G.marked
  /-- Their vertices differ. -/
  eq_of_sameVertex : ∀ c ∈ L, ∀ c' ∈ L, G.SameVertex c c' → c = c'
  /-- There is another dart at the vertex. -/
  σ_ne : ∀ c ∈ L, G.σ c ≠ G.τ c

/-- A dart on one of the loops. -/
def OnLoop (G : FatGraph) (L : Set G.Dart) (d : G.Dart) : Prop :=
  d ∈ L ∨ G.τ d ∈ L

/-- A dart at the vertex of one of the loops. -/
def AtLoop (G : FatGraph) (L : Set G.Dart) (d : G.Dart) : Prop :=
  ∃ c ∈ L, G.SameVertex c d

theorem onLoop_τ_iff {d : G.Dart} : G.OnLoop L (G.τ d) ↔ G.OnLoop L d := by
  rw [OnLoop, OnLoop, G.τ_τ, or_comm]

theorem atLoop_congr {a b : G.Dart} (h : G.SameVertex a b) : G.AtLoop L a ↔ G.AtLoop L b :=
  ⟨fun ⟨c, hc, h'⟩ => ⟨c, hc, h'.trans h⟩, fun ⟨c, hc, h'⟩ => ⟨c, hc, h'.trans h.symm⟩⟩

namespace IsMonogonSet

variable (hL : G.IsMonogonSet L) {c d x y : G.Dart}
include hL

/-- The rotation passes from the reverse of a loop to the loop. -/
theorem σ_τ (hc : c ∈ L) : G.σ (G.τ c) = c :=
  hL.next_eq c hc

theorem sameVertex_τ (hc : c ∈ L) : G.SameVertex c (G.τ c) := by
  have h := sameVertex_σ (G.τ c)
  rw [hL.σ_τ hc] at h
  exact h.symm

theorem τ_notMem (hc : c ∈ L) : G.τ c ∉ L := fun h =>
  G.τ_ne c (hL.eq_of_sameVertex c hc _ h (hL.sameVertex_τ hc)).symm

theorem atLoop_of_onLoop (hd : G.OnLoop L d) : G.AtLoop L d := by
  rcases hd with h | h
  · exact ⟨d, h, SameVertex.refl G d⟩
  · exact ⟨G.τ d, h, by simpa [G.τ_τ] using hL.sameVertex_τ h⟩

theorem not_onLoop_σ (hc : c ∈ L) : ¬ G.OnLoop L (G.σ c) := by
  rintro (h | h)
  · have h' := hL.eq_of_sameVertex c hc _ h (sameVertex_σ c)
    exact G.τ_ne c (G.σ.injective ((hL.σ_τ hc).trans h'))
  · refine hL.σ_ne c hc ?_
    have hv : G.SameVertex (G.τ (G.σ c)) (G.σ c) := by
      have := hL.sameVertex_τ h
      rwa [G.τ_τ] at this
    have e : G.τ (G.σ c) = c :=
      (hL.eq_of_sameVertex c hc _ h ((sameVertex_σ c).trans hv.symm)).symm
    simpa [G.τ_τ] using congrArg G.τ e

/-- A dart off the loops is followed by a loop only through its reverse. -/
theorem exists_of_onLoop_σ (hd : ¬ G.OnLoop L d) (h : G.OnLoop L (G.σ d)) :
    ∃ c ∈ L, G.σ d = G.τ c ∧ G.σ (G.σ d) = c ∧ G.σ (G.σ (G.σ d)) = G.σ c := by
  rcases h with h | h
  · have e : G.τ (G.σ d) = d := G.σ.injective (hL.σ_τ h)
    exact absurd (Or.inr (by rw [← e, G.τ_τ]; exact h)) hd
  · have e := hL.σ_τ h
    rw [G.τ_τ] at e
    exact ⟨_, h, (G.τ_τ _).symm, e, congrArg G.σ e⟩

end IsMonogonSet

/-- The rotation of the darts off the loops, and its inverse for the inverse rotation. -/
def skipLoop (G : FatGraph) (L : Set G.Dart) (f : Equiv.Perm G.Dart) (x : G.Dart) : G.Dart :=
  if G.OnLoop L (f x) then f (f (f x)) else f x

namespace IsMonogonSet

variable (hL : G.IsMonogonSet L) {c d : G.Dart}
include hL

theorem skipLoop_spec (hd : ¬ G.OnLoop L d) :
    ¬ G.OnLoop L (G.skipLoop L G.σ d) ∧
      G.skipLoop L G.σ.symm (G.skipLoop L G.σ d) = d := by
  by_cases h : G.OnLoop L (G.σ d)
  · obtain ⟨c, hc, h₁, h₂, h₃⟩ := hL.exists_of_onLoop_σ hd h
    rw [skipLoop, if_pos h, h₃]
    refine ⟨hL.not_onLoop_σ hc, ?_⟩
    rw [skipLoop, Equiv.symm_apply_apply, if_pos (show G.OnLoop L c from Or.inl hc)]
    rw [← h₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rw [skipLoop, if_neg h]
    exact ⟨h, by rw [skipLoop, Equiv.symm_apply_apply, if_neg hd]⟩

theorem skipLoop_symm_spec (hd : ¬ G.OnLoop L d) :
    ¬ G.OnLoop L (G.skipLoop L G.σ.symm d) ∧
      G.skipLoop L G.σ (G.skipLoop L G.σ.symm d) = d := by
  by_cases h : G.OnLoop L (G.σ.symm d)
  · rw [skipLoop, if_pos h]
    -- the dart before is the loop itself
    set p := G.σ.symm d with hp
    have hσp : G.σ p = d := G.σ.apply_symm_apply d
    have hc : p ∈ L := by
      rcases h with h | h
      · exact h
      · have e := hL.σ_τ h
        rw [G.τ_τ, hσp] at e
        exact absurd (Or.inl (e ▸ h)) hd
    have e : G.σ.symm p = G.τ p := by rw [Equiv.symm_apply_eq, hL.σ_τ hc]
    rw [e]
    set q := G.σ.symm (G.τ p) with hq
    have hσq : G.σ q = G.τ p := G.σ.apply_symm_apply _
    have hn : ¬ G.OnLoop L q := by
      rintro (k | k)
      · have hv : G.SameVertex q p :=
          (hσq ▸ sameVertex_σ q).trans (hL.sameVertex_τ hc).symm
        rw [hL.eq_of_sameVertex q k p hc hv] at hσq
        exact hL.σ_ne p hc hσq
      · have e' := hL.σ_τ k
        rw [G.τ_τ, hσq] at e'
        exact hL.τ_notMem hc (e' ▸ k)
    refine ⟨hn, ?_⟩
    rw [skipLoop, hσq, if_pos (onLoop_τ_iff.2 (Or.inl hc)), hL.σ_τ hc, hσp]
  · rw [skipLoop, if_neg h]
    exact ⟨h, by rw [skipLoop, Equiv.apply_symm_apply, if_neg hd]⟩

end IsMonogonSet

theorem sameVertex_skipLoop (x : G.Dart) : G.SameVertex x (G.skipLoop L G.σ x) := by
  unfold skipLoop
  split_ifs
  · exact ((sameVertex_σ x).trans (sameVertex_σ _)).trans (sameVertex_σ _)
  · exact sameVertex_σ x

/-- The graph without the monogons, their vertices marked. -/
@[reducible] def capLoops (G : FatGraph) {L : Set G.Dart} (hL : G.IsMonogonSet L) : FatGraph where
  Dart := {d // ¬ G.OnLoop L d}
  σ :=
    { toFun := fun x => ⟨G.skipLoop L G.σ x.1, (hL.skipLoop_spec x.2).1⟩
      invFun := fun x => ⟨G.skipLoop L G.σ.symm x.1, (hL.skipLoop_symm_spec x.2).1⟩
      left_inv := fun x => Subtype.ext (hL.skipLoop_spec x.2).2
      right_inv := fun x => Subtype.ext (hL.skipLoop_symm_spec x.2).2 }
  τ x := ⟨G.τ x.1, fun h => x.2 (onLoop_τ_iff.1 h)⟩
  τ_τ x := Subtype.ext (G.τ_τ x.1)
  τ_ne x h := G.τ_ne x.1 (congrArg Subtype.val h)
  marked := {x | x.1 ∈ G.marked ∨ G.AtLoop L x.1}
  σ_mem_marked x := by
    have h := sameVertex_skipLoop (L := L) x.1
    exact or_congr h.symm.mem_marked (atLoop_congr h.symm)

namespace IsMonogonSet

variable (hL : G.IsMonogonSet L)

/-- Powers of the new rotation are powers of the old one which pass only loops. -/
theorem exists_pow_eq (x : (G.capLoops hL).Dart) (k : ℕ)
    (hk : k ≤ (G.capLoops hL).steps x x) :
    ∃ n, k ≤ n ∧ (k = 0 → n = 0) ∧ n ≤ G.steps x.1 x.1
        ∧ (G.σ ^ n) x.1 = (((G.capLoops hL).σ ^ k) x).1 ∧
      ∀ j < k, ∀ m, (G.σ ^ m) x.1 = (((G.capLoops hL).σ ^ j) x).1 → m < G.steps x.1 x.1 →
        m < n := by
  induction k with
  | zero => exact ⟨0, le_rfl, fun _ => rfl, Nat.zero_le _, rfl, fun j hj =>
      absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    obtain ⟨n, hkn, hn0, hn, he, hmono⟩ := ih (by omega)
    have hlt : n < G.steps x.1 x.1 := by
      rcases hn.eq_or_lt with rfl | h
      · rw [pow_steps (SameVertex.refl G _)] at he
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · have := steps_pos (SameVertex.refl G x.1)
          have := hn0 rfl
          omega
        · have := steps_le (G := G.capLoops hL) hk0 (Subtype.ext he.symm)
          omega
      · exact h
    have hstep : (((G.capLoops hL).σ ^ (k + 1)) x).1 = G.skipLoop L G.σ ((G.σ ^ n) x.1) := by
      rw [pow_succ', Equiv.Perm.mul_apply, he]
      rfl
    have hoff : ¬ G.OnLoop L ((G.σ ^ n) x.1) := he ▸ (((G.capLoops hL).σ ^ k) x).2
    have hp1 : G.σ ((G.σ ^ n) x.1) = (G.σ ^ (n + 1)) x.1 := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    have hmono' : ∀ j < k + 1, ∀ m, (G.σ ^ m) x.1 = (((G.capLoops hL).σ ^ j) x).1 →
        m < G.steps x.1 x.1 → m ≤ n := by
      intro j hj m hm hm'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
      · exact (hmono j hj' m hm hm').le
      · by_contra hnm
        exact pow_ne_pow (i := n) (j := m) (a := x.1) (by omega) (by omega) (he.trans hm.symm)
    by_cases h : G.OnLoop L (G.σ ((G.σ ^ n) x.1))
    · obtain ⟨c, hc, h₁, h₂, -⟩ := hL.exists_of_onLoop_σ hoff h
      have hp2 : G.σ (G.σ ((G.σ ^ n) x.1)) = (G.σ ^ (n + 2)) x.1 := by
        rw [hp1, show n + 2 = n + 1 + 1 from rfl, pow_succ' G.σ (n + 1), Equiv.Perm.mul_apply]
      have hle : n + 3 ≤ G.steps x.1 x.1 := by
        by_contra hc'
        rcases (show n + 1 = G.steps x.1 x.1 ∨ n + 2 = G.steps x.1 x.1 by omega) with e | e
        · rw [hp1, e, pow_steps (SameVertex.refl G _)] at h
          exact x.2 h
        · rw [hp2, e, pow_steps (SameVertex.refl G _)] at h₂
          exact x.2 (Or.inl (h₂ ▸ hc))
      refine ⟨n + 3, by omega, by omega, hle, ?_, fun j hj m hm hm' => ?_⟩
      · rw [hstep, skipLoop, if_pos h, hp2, show n + 3 = n + 2 + 1 from rfl, pow_succ',
          Equiv.Perm.mul_apply]
      · have := hmono' j hj m hm hm'
        omega
    · refine ⟨n + 1, by omega, by omega, hlt, ?_, fun j hj m hm hm' => ?_⟩
      · rw [hstep, skipLoop, if_neg h, hp1]
      · have := hmono' j hj m hm hm'
        omega

/-- The vertices of the new graph are those of the old one. -/
theorem sameVertex_iff {x y : (G.capLoops hL).Dart} :
    (G.capLoops hL).SameVertex x y ↔ G.SameVertex x.1 y.1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact SameVertex.refl G _
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (sameVertex_skipLoop _)
  · suffices hs : ∀ n, ∀ z : (G.capLoops hL).Dart, (G.σ ^ n) z.1 = y.1 →
        (G.capLoops hL).SameVertex z y from hs _ x (pow_steps h)
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro z hz
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact (Subtype.ext (by simpa using hz) : z = y) ▸ SameVertex.refl _ _
      by_cases hk : G.OnLoop L (G.σ z.1)
      · obtain ⟨c, hc, h₁, h₂, h₃⟩ := hL.exists_of_onLoop_σ z.2 hk
        have h3 : 3 ≤ n := by
          by_contra hlt
          rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
          · rw [pow_one] at hz
            exact y.2 (hz ▸ hk)
          · rw [pow_two, Equiv.Perm.mul_apply, h₂] at hz
            exact y.2 (Or.inl (hz ▸ hc))
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h3
        refine (sameVertex_σ (G := G.capLoops hL) z).trans (ih n (by omega) _ ?_)
        show (G.σ ^ n) (G.skipLoop L G.σ z.1) = y.1
        rw [skipLoop, if_pos hk, ← hz, add_comm 3 n, pow_add, Equiv.Perm.mul_apply]
        rfl
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
        refine (sameVertex_σ (G := G.capLoops hL) z).trans (ih n (by omega) _ ?_)
        show (G.σ ^ n) (G.skipLoop L G.σ z.1) = y.1
        rw [skipLoop, if_neg hk, ← hz, add_comm 1 n, pow_add, Equiv.Perm.mul_apply, pow_one]

/-- The cyclic orders of the new graph are those of the old one. -/
theorem btw_iff {x y z : (G.capLoops hL).Dart} :
    (G.capLoops hL).Btw x y z ↔ G.Btw x.1 y.1 z.1 := by
  have key : ∀ {y z : (G.capLoops hL).Dart}, (G.capLoops hL).Btw x y z → G.Btw x.1 y.1 z.1 := by
    intro y z h
    obtain ⟨hxy, hxz, hne, hne', hlt⟩ := h
    have hy := steps_lt_self hxy hne
    have hz := steps_lt_self hxz hne'
    obtain ⟨n, hn0, -, hn, hne₁, -⟩ := hL.exists_pow_eq x ((G.capLoops hL).steps x y) hy.le
    obtain ⟨m, -, -, hm, hme, hmono⟩ := hL.exists_pow_eq x ((G.capLoops hL).steps x z) hz.le
    rw [pow_steps hxy] at hne₁
    rw [pow_steps hxz] at hme
    have hp := steps_pos hxy
    have hn' : n < G.steps x.1 x.1 := lt_of_le_of_ne hn fun e => hne (Subtype.ext (by
      rw [← hne₁, e, pow_steps (SameVertex.refl G _)]))
    have hm' : m < G.steps x.1 x.1 := lt_of_le_of_ne hm fun e => hne' (Subtype.ext (by
      rw [← hme, e, pow_steps (SameVertex.refl G _)]))
    have hnm : n < m := hmono _ hlt n (by rw [hne₁, pow_steps hxy]) hn'
    rw [← hne₁, ← hme]
    exact btw_pow (by omega) hnm hm'
  refine ⟨key, fun h => ?_⟩
  obtain ⟨hne, hne₂, hne'⟩ := h.ne
  rcases btw_or_btw (sameVertex_iff hL |>.2 h.1) (sameVertex_iff hL |>.2 h.2.1)
    (fun e => hne (congrArg Subtype.val e)) (fun e => hne' (congrArg Subtype.val e))
    (fun e => hne₂ (congrArg Subtype.val e)) with h' | h'
  · exact h'
  · exact absurd (key h') h.asymm

end IsMonogonSet

end FatGraph

end Surface

end
