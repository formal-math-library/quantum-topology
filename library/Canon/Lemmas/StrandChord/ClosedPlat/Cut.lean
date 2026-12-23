/-
The closed curves of a nested plat cut in the middle of the braid.
-/
import Canon.Lemmas.StrandChord.ClosedPlat.Blocks
import Canon.Lemmas.StrandChord.PlatClosure
import Canon.Lemmas.StrandChord.GlueSupport
import Canon.Lemmas.StrandChord.GluePull

/-!
# Cutting the closed curves of a plat in the middle

Let a plat on `2 * n` strands have an upper factor `U`, a middle factor `y` on the ascending
strands and a lower factor `Z`, its permutation moving the ascending strands by `π` and fixing
the descending ones.  Cut every closed curve between `y` and `U`.  Then each closed curve becomes
a closed braid on the `n` cut strands: on such a strand `y` stands above the fold of `Z` at a cup,
and this above the fold of `U` at a cap, all turned upside down
(`StrandChord.ClosedPlat.kappaC_cut`).
-/

namespace StrandChord

namespace ClosedPlat

open ChordDiagram

variable {n k : ℕ}

/-- The strands of a plat with three factors: those of the upper factor, those of the middle
factor on the ascending strands, named by their lower places, and those of the lower factor. -/
abbrev CutStrand (n : ℕ) : Type :=
  Fin (2 * n) ⊕ (Fin n ⊕ Fin (2 * n))

/-- The strands of the upper factor. -/
def onTop (n : ℕ) : CutStrand n → Option (Fin (2 * n)) :=
  Sum.elim some fun _ => none

/-- The strands of the middle factor. -/
def onMiddle (n : ℕ) : CutStrand n → Option (Fin n) :=
  Sum.elim (fun _ => none) (Sum.elim some fun _ => none)

/-- The strands of the lower factor. -/
def onBottom (n : ℕ) : CutStrand n → Option (Fin (2 * n)) :=
  Sum.elim (fun _ => none) (Sum.elim (fun _ => none) some)

/-- The three factors stacked on the strands of the plat, named by their top places. -/
def stackPiece (τ : Equiv.Perm (Fin (2 * n))) (π : Equiv.Perm (Fin n)) :
    CutStrand n → Fin (2 * n) × ℕ :=
  Sum.elim (fun a => (a, 2)) (Sum.elim (fun j => (Plat.even (π j), 1)) fun b => (τ b, 0))

/-- The pieces of a cut strand, from the bottom: the ascending and the descending upper piece,
the descending and the ascending lower piece, the middle piece. -/
def cutPiece (n : ℕ) : CutStrand n → Fin n × ℕ :=
  Sum.elim (fun a => (Plat.slot a, if Plat.isUp a then 0 else 1))
    (Sum.elim (fun j => (j, 4)) fun b => (Plat.slot b, if Plat.isUp b then 3 else 2))

/-- The turned pieces of a cut strand: the descending ones. -/
def cutTurned (n : ℕ) : CutStrand n → Bool :=
  Sum.elim (fun a => !Plat.isUp a) (Sum.elim (fun _ => false) fun b => !Plat.isUp b)

/-- A cut strand turned upside down. -/
def turnedPiece (n : ℕ) : CutStrand n → Fin n × ℕ :=
  fun a => ((cutPiece n a).1, 4 - (cutPiece n a).2)

/-- The gluing of the descending strand of every pair on top of the ascending one. -/
def capPiece (n : ℕ) : Fin (2 * n) → Fin n × ℕ := fun a =>
  (Plat.slot a, if Plat.isUp a then 0 else 1)

/-- The gluing of the descending strand of every pair below the ascending one. -/
def cupPiece (n : ℕ) : Fin (2 * n) → Fin n × ℕ := fun a =>
  (Plat.slot a, if Plat.isUp a then 1 else 0)

/-- The descending strands are turned. -/
def pairTurned (n : ℕ) : Fin (2 * n) → Bool := fun a => !Plat.isUp a

/-- The pieces at the caps are numbered without repetition. -/
theorem capPiece_injective : Function.Injective (capPiece n) := by
  intro a b hab
  simp only [capPiece, Plat.isUp, Prod.mk.injEq, Fin.ext_iff, Plat.val_slot,
    decide_eq_true_eq] at hab
  obtain ⟨h1, h2⟩ := hab
  apply Fin.ext
  split_ifs at h2 <;> omega

/-- The pieces at the cups are numbered without repetition. -/
theorem cupPiece_injective : Function.Injective (cupPiece n) := by
  intro a b hab
  simp only [cupPiece, Plat.isUp, Prod.mk.injEq, Fin.ext_iff, Plat.val_slot,
    decide_eq_true_eq] at hab
  obtain ⟨h1, h2⟩ := hab
  apply Fin.ext
  split_ifs at h2 <;> omega

/-- The cut strands are numbered without repetition. -/
theorem cutPiece_injective : Function.Injective (cutPiece n) := by
  rintro (a | a | a) (b | b | b) hab <;>
    simp only [cutPiece, Sum.elim_inl, Sum.elim_inr, Plat.isUp, Prod.mk.injEq, Fin.ext_iff,
      Plat.val_slot, decide_eq_true_eq] at hab
  all_goals obtain ⟨h1, h2⟩ := hab
  · exact congrArg Sum.inl (Fin.ext (by split_ifs at h2 <;> omega))
  · split_ifs at h2; omega
  · split_ifs at h2 <;> omega
  · split_ifs at h2; omega
  · exact congrArg (fun c => Sum.inr (Sum.inl c)) (Fin.ext h1)
  · split_ifs at h2 <;> omega
  · split_ifs at h2 <;> omega
  · split_ifs at h2 <;> omega
  · exact congrArg (fun c => Sum.inr (Sum.inr c)) (Fin.ext (by split_ifs at h2 <;> omega))

/-- The turned pieces are numbered without repetition. -/
theorem turnedPiece_injective : Function.Injective (turnedPiece n) := by
  intro a b hab
  refine cutPiece_injective ?_
  have hb : ∀ c : CutStrand n, (cutPiece n c).2 ≤ 4 := by
    rintro (c | c | c) <;> simp only [cutPiece, Sum.elim_inl, Sum.elim_inr] <;>
      (try split_ifs) <;> omega
  have h1 : (cutPiece n a).1 = (cutPiece n b).1 := (Prod.mk.inj hab).1
  have h2 : 4 - (cutPiece n a).2 = 4 - (cutPiece n b).2 := (Prod.mk.inj hab).2
  exact Prod.ext h1 (by have := hb a; have := hb b; omega)

/-- The pieces of the stack are numbered without repetition. -/
theorem stackPiece_injective (τ : Equiv.Perm (Fin (2 * n))) (π : Equiv.Perm (Fin n)) :
    Function.Injective (stackPiece τ π) := by
  rintro (a | a | a) (b | b | b) hab <;>
    simp only [stackPiece, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, one_ne_zero, zero_ne_one,
      and_false, and_true] at hab
  · rw [hab]
  · rw [π.injective (Plat.even_injective hab)]
  · rw [τ.injective hab]

section Cut

open Plat CompletedChordAlgebra

variable {R : Type*} [CommRing R] {τ : Equiv.Perm (Fin (2 * n))}
  {π : Equiv.Perm (Fin n)}

/-- The three factors on the strands of the plat. -/
theorem glue_stackPiece (U Z : CompletedChordAlgebra R (Fin (2 * n)))
    (y : CompletedChordAlgebra R (Fin n)) :
    glue R (stackPiece τ π) (fun _ => false)
        (pull R (onTop n) U * (pull R (onMiddle n) y * pull R (onBottom n) Z)) =
      U * pull R (fun c : Fin (2 * n) =>
          if c.val % 2 = 0 then some (π.symm (slot c)) else none) y *
        pull R (fun c => some (τ.symm c)) Z := by
  have hp := stackPiece_injective τ π
  have hA : SupportedOn R (Set.range (Sum.inl : Fin (2 * n) → CutStrand n))
      (pull R (onTop n) U) := (supportedOn_pull _ U).mono (by
    rintro (a | a) ha
    · exact ⟨a, rfl⟩
    · exact absurd rfl ha)
  have hM : SupportedOn R (Set.range fun j : Fin n => (Sum.inr (Sum.inl j) : CutStrand n))
      (pull R (onMiddle n) y) := (supportedOn_pull _ y).mono (by
    rintro (a | a | a) ha
    · exact absurd rfl ha
    · exact ⟨a, rfl⟩
    · exact absurd rfl ha)
  have hB : SupportedOn R (Set.range fun b : Fin (2 * n) => (Sum.inr (Sum.inr b) : CutStrand n))
      (pull R (onBottom n) Z) := (supportedOn_pull _ Z).mono (by
    rintro (a | a | a) ha
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact ⟨a, rfl⟩)
  have hMB : SupportedOn R (Set.range (Sum.inr : Fin n ⊕ Fin (2 * n) → CutStrand n))
      (pull R (onMiddle n) y * pull R (onBottom n) Z) :=
    (hM.mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩)).mul
      (hB.mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩))
  rw [glue_mul_of_supportedOn hp (by
      rintro _ ⟨a, rfl⟩ _ ⟨b | b, rfl⟩ _ <;> refine Or.inl ?_ <;> simp [stackPiece]) hA hMB,
    glue_mul_of_supportedOn hp (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      refine Or.inl ?_
      simp [stackPiece]) hM hB, ← mul_assoc]
  have e1 : glue R (stackPiece τ π) (fun _ => false) (pull R (onTop n) U) = U := by
    rw [glue_pull_of_injective (e := Sum.inl) (by rintro (c | c) i <;> simp [onTop, eq_comm]) hp]
    exact glue_self R (fun _ => 2) U
  have e2 : glue R (stackPiece τ π) (fun _ => false) (pull R (onMiddle n) y) =
      pull R (fun c : Fin (2 * n) => if c.val % 2 = 0 then some (π.symm (slot c)) else none) y := by
    rw [glue_pull_of_injective (e := fun j => Sum.inr (Sum.inl j))
      (by rintro (c | c | c) i <;> simp [onMiddle, eq_comm]) hp]
    conv_rhs => rw [← glue_self R (fun _ => 1) y]
    rw [pull_glue_of_injective (e := fun j => even (π j)) (fun c i => ?_)
      (fun a b hab => (Prod.mk.inj hab).1)]
    · rfl
    · constructor
      · intro hc
        split_ifs at hc with hev
        rw [← Option.some.inj hc, Equiv.apply_symm_apply, even_slot hev]
      · rintro rfl
        rw [if_pos (by simp), slot_even, Equiv.symm_apply_apply]
  have e3 : glue R (stackPiece τ π) (fun _ => false) (pull R (onBottom n) Z) =
      pull R (fun c => some (τ.symm c)) Z := by
    rw [glue_pull_of_injective (e := fun b => Sum.inr (Sum.inr b))
      (by rintro (c | c | c) i <;> simp [onBottom, eq_comm]) hp]
    conv_rhs => rw [← glue_self R (fun _ => 0) Z]
    rw [pull_glue_of_injective (e := fun b => τ b)
      (fun c i => by rw [Option.some.injEq, Equiv.symm_apply_eq, eq_comm])
      (fun a b hab => (Prod.mk.inj hab).1)]
    rfl
  rw [e1, e2, e3]

/-- The three factors on the cut strands: the middle factor above the fold of the lower one,
above the fold of the upper one. -/
theorem glue_cutPiece (U Z : CompletedChordAlgebra R (Fin (2 * n)))
    (y : CompletedChordAlgebra R (Fin n)) :
    glue R (cutPiece n) (cutTurned n)
        (pull R (onTop n) U * (pull R (onMiddle n) y * pull R (onBottom n) Z)) =
      y * glue R (cupPiece n) (pairTurned n) Z * glue R (capPiece n) (pairTurned n) U := by
  have hp := cutPiece_injective (n := n)
  have hA : SupportedOn R (Set.range (Sum.inl : Fin (2 * n) → CutStrand n))
      (pull R (onTop n) U) := (supportedOn_pull _ U).mono (by
    rintro (a | a) ha
    · exact ⟨a, rfl⟩
    · exact absurd rfl ha)
  have hM : SupportedOn R (Set.range fun j : Fin n => (Sum.inr (Sum.inl j) : CutStrand n))
      (pull R (onMiddle n) y) := (supportedOn_pull _ y).mono (by
    rintro (a | a | a) ha
    · exact absurd rfl ha
    · exact ⟨a, rfl⟩
    · exact absurd rfl ha)
  have hB : SupportedOn R (Set.range fun b : Fin (2 * n) => (Sum.inr (Sum.inr b) : CutStrand n))
      (pull R (onBottom n) Z) := (supportedOn_pull _ Z).mono (by
    rintro (a | a | a) ha
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact ⟨a, rfl⟩)
  set SMB : Set (CutStrand n) := Set.range Sum.inr
  have hMB : SupportedOn R SMB (pull R (onMiddle n) y * pull R (onBottom n) Z) :=
    (hM.mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩)).mul
      (hB.mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩))
  rw [(commute_of_supportedOn_of_disjoint (Set.disjoint_left.mpr (by
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      exact Sum.inr_ne_inl hb)) hA hMB).eq,
    glue_mul_of_supportedOn hp (by
      rintro _ ⟨b, rfl⟩ _ ⟨a, rfl⟩ _
      refine Or.inl ?_
      rcases b with b | b <;> simp [cutPiece] <;> split_ifs <;> omega) hMB hA,
    glue_mul_of_supportedOn hp (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      refine Or.inl ?_
      simp [cutPiece]
      split_ifs <;> omega) hM hB]
  have e1 : glue R (cutPiece n) (cutTurned n) (pull R (onTop n) U) =
      glue R (capPiece n) (pairTurned n) U := by
    rw [glue_pull_of_injective (e := Sum.inl) (by rintro (c | c) i <;> simp [onTop, eq_comm]) hp]
    rfl
  have e2 : glue R (cutPiece n) (cutTurned n) (pull R (onMiddle n) y) = y := by
    rw [glue_pull_of_injective (e := fun j => Sum.inr (Sum.inl j))
      (by rintro (c | c | c) i <;> simp [onMiddle, eq_comm]) hp]
    exact glue_self R (fun _ => 4) y
  have e3 : glue R (cutPiece n) (cutTurned n) (pull R (onBottom n) Z) =
      glue R (cupPiece n) (pairTurned n) Z := by
    rw [glue_pull_of_injective (e := fun b => Sum.inr (Sum.inr b))
      (by rintro (c | c | c) i <;> simp [onBottom, eq_comm]) hp]
    refine glue_congr_of_supportedOn (q := fun b => cutPiece n (Sum.inr (Sum.inr b)))
      (r' := fun b => cutTurned n (Sum.inr (Sum.inr b))) cupPiece_injective (fun a b hab => ?_)
      (S := Set.univ)
      (fun a _ => rfl) (fun a _ b _ _ hlt => ?_) (fun a _ => rfl)
      (x := Z) (fun d => ChordAlgebra.mem_supportedOn_univ _)
    · exact Sum.inr_injective (Sum.inr_injective (hp hab))
    · simp only [cupPiece] at hlt
      simp only [cutPiece, Sum.elim_inr]
      split_ifs at hlt ⊢ <;> omega
  rw [e1, e2, e3]

variable {f : Fin k → Fin n}

/-- A plat whose ascending strands move by `π`, with its lists of circles. -/
theorem isBase_of_cycle (heven : ∀ j, τ (even j) = even (π j)) (hodd : ∀ j, τ (odd j) = odd j)
    {comp : Fin n → Fin k} {o : Fin k → List (Fin n)} (ho : ∀ s i, s ∈ o i ↔ comp s = i)
    (hnd : ∀ i, (o i).Nodup) (hf : ∀ i, f i ∈ o i)
    (hcyc : ∀ i, (o i).map π = (o i).rotate 1) :
    IsBase τ f ∧ (∀ j, rho τ j = π j) ∧
      ∀ i, o i ~r List.iterate π (f i) (period τ f i) := by
  have hrho : ∀ j, rho τ j = π j := fun j => by
    have : τ.symm (odd (π j)) = odd (π j) := (Equiv.symm_apply_eq τ).mpr (hodd _).symm
    unfold rho
    rw [heven, partner_even, this, slot_odd]
  have hrho' : rho τ = ⇑π := funext hrho
  have hclosed : ∀ i (m : ℕ), (⇑π)^[m] (f i) ∈ o i := by
    intro i m
    induction m with
    | zero => exact hf i
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← (List.mem_rotate (n := 1)), ← hcyc i]
      exact List.mem_map_of_mem ih
  have hrot : ∀ i, o i ~r List.iterate π (f i) (o i).length := fun i =>
    List.exists_isRotated_iterate π (hcyc i) (hf i)
  have hlen : ∀ i, period τ f i = (o i).length := by
    intro i
    have hnd' : (List.iterate π (f i) (o i).length).Nodup := (hrot i).nodup_iff.mp (hnd i)
    have hpos : 0 < (o i).length := List.length_pos_of_mem (hf i)
    unfold period
    rw [hrho']
    set p := Function.minimalPeriod (⇑π) (f i) with hp
    have hinj := List.nodup_iff_injective_getElem.mp hnd'
    have hlt : ∀ a b, a < (o i).length → b < (o i).length → (⇑π)^[a] (f i) = (⇑π)^[b] (f i) →
        a = b := by
      intro a b ha hb hab
      have := @hinj ⟨a, by rwa [List.length_iterate]⟩ ⟨b, by rwa [List.length_iterate]⟩
        (by simpa only [List.getElem_iterate] using hab)
      exact congrArg Fin.val this
    obtain ⟨m, hm, hmL⟩ : ∃ m < (o i).length, (⇑π)^[(o i).length] (f i) = (⇑π)^[m] (f i) := by
      obtain ⟨m, hm, h⟩ := List.mem_iterate.mp ((hrot i).mem_iff.mp (hclosed i (o i).length))
      exact ⟨m, hm, h⟩
    have hper : (⇑π)^[(o i).length] (f i) = f i := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simpa using hmL
      · exfalso
        have h1 : (⇑π)^[(o i).length - m] (f i) = f i := by
          refine π.injective.iterate m ?_
          rw [← Function.iterate_add_apply, show m + ((o i).length - m) = (o i).length by omega,
            hmL]
        have := hlt ((o i).length - m) 0 (by omega) hpos (by simpa using h1)
        omega
    refine le_antisymm (Function.IsPeriodicPt.minimalPeriod_le hpos hper) ?_
    by_contra hcon
    have hp0 : 0 < p := Function.IsPeriodicPt.minimalPeriod_pos hpos hper
    have h2 : (⇑π)^[p] (f i) = f i := Function.iterate_minimalPeriod
    have := hlt p 0 (by omega) hpos (by simpa using h2)
    omega
  refine ⟨⟨fun a => ?_, fun j => ⟨comp j, ?_, ?_⟩⟩, hrho, fun i => hlen i ▸ hrot i⟩
  · rcases Nat.mod_two_eq_zero_or_one a.val with h | h
    · rw [← even_slot h, heven, val_even, val_even]
      omega
    · rw [← odd_slot h, hodd]
  · obtain ⟨m, -, hm⟩ :=
      List.mem_iterate.mp ((hrot (comp j)).mem_iff.mp ((ho j _).mpr rfl))
    exact ⟨m, by rw [hrho', ← hm]⟩
  · rintro i ⟨m, rfl⟩
    rw [hrho']
    exact ((ho _ i).mp (hclosed i m)).symm

/-- Gluing the cut strands and turning them upside down. -/
theorem glue_turn_cutPiece (x : CompletedChordAlgebra R (CutStrand n)) :
    glue R (fun s : Fin n => (s, 0)) (fun _ => true) (glue R (cutPiece n) (cutTurned n) x) =
      glue R (turnedPiece n) (fun a => !cutTurned n a) x := by
  refine glue_glue R cutPiece_injective (fun _ _ h => (Prod.mk.inj h).1) _ _ turnedPiece_injective
    (fun _ => rfl) (fun a b h1 h2 => Or.inr ⟨h1, ?_⟩) (fun a => by simp) x
  rw [if_pos rfl]
  simp only [turnedPiece] at h2
  omega

/-- The pieces of a stacked strand, from the top piece of the turned strand down. -/
def stackBlock (τ : Equiv.Perm (Fin (2 * n))) (π : Equiv.Perm (Fin n)) (s : Fin (2 * n)) :
    List (CutStrand n) :=
  if isUp s then [.inr (.inr (τ.symm s)), .inr (.inl (π.symm (slot s))), .inl s]
  else [.inl s, .inr (.inr (τ.symm s))]

/-- The pieces of the first half of a cut strand, turned: both upper ones and the descending
lower one. -/
def capBlock (τ : Equiv.Perm (Fin (2 * n))) (c : Fin n) : List (CutStrand n) :=
  [.inl (even c), .inl (odd c), .inr (.inr (τ.symm (odd c)))]

/-- The pieces of the second half of a cut strand, turned. -/
def cupBlock (c : Fin n) : List (CutStrand n) :=
  [.inr (.inr (even c)), .inr (.inl c)]

/-- The stacked gluing followed by turning the ascending strands. -/
def stackTurned (τ : Equiv.Perm (Fin (2 * n))) (π : Equiv.Perm (Fin n)) (a : CutStrand n) :
    Fin (2 * n) × ℕ :=
  ((stackPiece τ π a).1,
    if isUp (stackPiece τ π a).1 then 2 - (stackPiece τ π a).2 else (stackPiece τ π a).2)

/-- The turning of the ascending strands after the stacked gluing. -/
theorem glue_glue_stackPiece (heven : ∀ j, τ (even j) = even (π j))
    (hodd : ∀ j, τ (odd j) = odd j) (x : ChordAlgebra R (CutStrand n)) :
    Function.Injective (stackTurned τ π) ∧
    ChordAlgebra.glue R (fun a : Fin (2 * n) => (a, 0)) isUp
        (ChordAlgebra.glue R (stackPiece τ π) (fun _ => false) x) =
      ChordAlgebra.glue R (stackTurned τ π) (fun a => !cutTurned n a) x := by
  have hb : ∀ a : CutStrand n, (stackPiece τ π a).2 ≤ 2 := by
    rintro (a | a | a) <;> simp [stackPiece]
  have hinj : Function.Injective (stackTurned τ π) := by
    intro a b hab
    have h1 : (stackPiece τ π a).1 = (stackPiece τ π b).1 := (Prod.mk.inj hab).1
    have h2 := (Prod.mk.inj hab).2
    rw [h1] at h2
    refine stackPiece_injective τ π (Prod.ext h1 ?_)
    have := hb a
    have := hb b
    split_ifs at h2 <;> omega
  refine ⟨hinj, ChordAlgebra.glue_glue R (stackPiece_injective τ π)
    (fun _ _ h => (Prod.mk.inj h).1) _ _ hinj (fun _ => rfl) (fun a b h1 h2 => Or.inr ⟨h1, ?_⟩)
    (fun a => ?_) x⟩
  · have e : (stackPiece τ π a).1 = (stackPiece τ π b).1 := h1
    simp only [stackTurned, ← e] at h2
    split_ifs at h2 ⊢ <;> omega
  · rw [Bool.false_xor]
    rcases a with a | a | b
    · simp [cutTurned, stackPiece]
    · simp [cutTurned, stackPiece]
    · have : isUp (τ b) = isUp b := by
        rcases Nat.mod_two_eq_zero_or_one b.val with h | h
        · rw [← even_slot h, heven, isUp_even, isUp_even]
        · rw [← odd_slot h, hodd]
      simp [cutTurned, stackPiece, this]

/-- **Cutting the closed curves of a plat in the middle.** -/
theorem kappaC_cut (heven : ∀ j, τ (even j) = even (π j)) (hodd : ∀ j, τ (odd j) = odd j)
    {comp : Fin n → Fin k} {o : Fin k → List (Fin n)} (ho : ∀ s i, s ∈ o i ↔ comp s = i)
    (hnd : ∀ i, (o i).Nodup) (hf : ∀ i, f i ∈ o i) (hcyc : ∀ i, (o i).map π = (o i).rotate 1)
    (U Z : CompletedChordAlgebra R (Fin (2 * n))) (y : CompletedChordAlgebra R (Fin n)) (d : ℕ) :
    (kappaC R τ f (U * pull R (fun c : Fin (2 * n) =>
          if c.val % 2 = 0 then some (π.symm (slot c)) else none) y *
        pull R (fun c => some (τ.symm c)) Z) d : ReducedSpace R k) =
      Space.toReduced R k (ChordAlgebra.closures R comp o
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d
          (glue R (fun s : Fin n => (s, 0)) (fun _ => true)
            (y * glue R (cupPiece n) (pairTurned n) Z *
              glue R (capPiece n) (pairTurned n) U)))) := by
  obtain ⟨hbase, hrho, hrot⟩ := isBase_of_cycle heven hodd ho hnd hf hcyc
  rw [← glue_stackPiece (τ := τ) (π :=
      π), ← glue_cutPiece, glue_turn_cutPiece, kappaC_apply, component_glue,
    component_glue, kappa_of_isBase R hbase]
  generalize GradedCompletion.component (ChordAlgebra.degreePart R (CutStrand n)) d
    (pull R (onTop n) U * (pull R (onMiddle n) y * pull R (onBottom n) Z)) = x
  refine congrArg (Space.toReduced R k) ?_
  obtain ⟨hsinj, hstack⟩ := glue_glue_stackPiece (R := R) heven hodd x
  rw [hstack]
  -- the lists of the circles
  set l : Fin k → List (Fin n) := fun i => (List.iterate π (f i) (period τ f i)).map π with hl
  have hlo : ∀ i, o i ~r l i := fun i => by
    have h1 := (hrot i).map π
    rw [hcyc i] at h1
    exact List.IsRotated.trans ⟨1, rfl⟩ h1
  have hlmem : ∀ c i, c ∈ l i ↔ comp c = i := fun c i => (hlo i).mem_iff.symm.trans (ho c i)
  have hlnd : ∀ i, (l i).Nodup := fun i => (hlo i).nodup_iff.mp (hnd i)
  have hlcyc : ∀ i, (l i).map π = (l i).rotate 1 := fun i => by
    obtain ⟨q, hq⟩ := hlo i
    rw [← hq, List.map_rotate, hcyc i, List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
  have horder : ∀ i, order τ f i = (l i).flatMap fun c => [even c, odd c] := fun i => by
    simp only [order, edgeOrder, hl, List.map_flatMap, List.flatMap_map, List.map_cons,
      List.map_nil, heven, hodd, funext hrho]
  rw [← ChordAlgebra.closures_of_isRotated R ho hnd hlo]
  -- the two closures after gluing
  have hg1 : ∀ a c, a ∈ stackBlock τ π c ↔ (stackTurned τ π a).1 = c := by
    intro a c
    rcases Nat.mod_two_eq_zero_or_one c.val with hc | hc
    · rw [stackBlock, if_pos (by simp [isUp, hc])]
      obtain ⟨j, rfl⟩ : ∃ j, even j = c := ⟨slot c, even_slot hc⟩
      rcases a with a | a | b <;>
        simp [stackTurned, stackPiece, Equiv.eq_symm_apply, even_injective.eq_iff]
    · rw [stackBlock, if_neg (by simp [isUp]; omega)]
      obtain ⟨j, rfl⟩ : ∃ j, odd j = c := ⟨slot c, odd_slot hc⟩
      rcases a with a | a | b <;>
        simp [stackTurned, stackPiece, Equiv.eq_symm_apply, even_ne_odd]
  have hd1 : ∀ c, (stackBlock τ π c).Pairwise
      fun a b => (stackTurned τ π b).2 < (stackTurned τ π a).2 := by
    intro c
    rcases Nat.mod_two_eq_zero_or_one c.val with hc | hc
    · obtain ⟨j, rfl⟩ : ∃ j, even j = c := ⟨slot c, even_slot hc⟩
      simp [stackBlock, stackTurned, stackPiece, isUp_even]
    · obtain ⟨j, rfl⟩ : ∃ j, odd j = c := ⟨slot c, odd_slot hc⟩
      simp [stackBlock, stackTurned, stackPiece, isUp_odd]
  have hoddsymm : ∀ j, τ.symm (odd j) = odd j := fun j =>
    (Equiv.symm_apply_eq τ).mpr (hodd j).symm
  have hg2 : ∀ a c, a ∈ capBlock τ c ++ cupBlock c ↔ (turnedPiece n a).1 = c := by
    intro a c
    have hsl : ∀ a : Fin (2 * n), slot a = c ↔ a = even c ∨ a = odd c := fun a => by
      simp only [Fin.ext_iff, val_slot, val_even, val_odd]
      omega
    rcases a with a | a | b <;>
      simp [capBlock, cupBlock, turnedPiece, cutPiece, hoddsymm, hsl, or_comm]
  have hd2 : ∀ c, (capBlock τ c ++ cupBlock c).Pairwise
      fun a b => (turnedPiece n b).2 < (turnedPiece n a).2 := fun c => by
    simp [capBlock, cupBlock, turnedPiece, cutPiece, hoddsymm]
  rw [ChordAlgebra.closures_glue_flatMap R hbase.mem_order_iff hbase.nodup_order hsinj _ _ hg1 hd1,
    ChordAlgebra.closures_glue_flatMap R hlmem hlnd turnedPiece_injective _ _ hg2 hd2]
  obtain ⟨hm2, hn2⟩ := ChordAlgebra.flatMap_lists hlmem hlnd
    (p := turnedPiece n) (fun c => capBlock τ c ++ cupBlock c) hg2 hd2
  have hcompeq : ∀ a : CutStrand n, hbase.comp (stackTurned τ π a).1 =
      comp (turnedPiece n a).1 := by
    have hπ : ∀ j, comp (π j) = comp j := fun j => by
      refine (hlmem _ _).mp ?_
      rw [← List.mem_rotate (n := 1), ← hlcyc]
      exact List.mem_map_of_mem ((hlmem j _).mpr rfl)
    have he : ∀ s, hbase.comp s = comp (slot s) := fun s => by
      refine (hbase.mem_order_iff s _).mp ?_
      rw [horder, List.mem_flatMap]
      refine ⟨slot s, (hlmem _ _).mpr rfl, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one s.val with h | h
      · simp [even_slot h]
      · simp [odd_slot h]
    rintro (a | a | b) <;>
      simp only [stackTurned, turnedPiece, stackPiece, cutPiece, Sum.elim_inl, Sum.elim_inr, he,
        slot_even, hπ]
    rcases Nat.mod_two_eq_zero_or_one b.val with h | h
    · rw [← even_slot h, heven, slot_even, slot_even, hπ]
    · rw [← odd_slot h, hodd]
  rw [funext hcompeq]
  have hflat : ∀ i, (order τ f i).flatMap (stackBlock τ π) =
      (l i).flatMap fun c => cupBlock (π.symm c) ++ capBlock τ c := fun i => by
    rw [horder i, List.flatMap_assoc]
    refine congrArg (fun g => (l i).flatMap g) (funext fun c => ?_)
    have : τ.symm (even c) = even (π.symm c) := by
      rw [Equiv.symm_apply_eq, heven, Equiv.apply_symm_apply]
    simp [stackBlock, capBlock, cupBlock, this]
  refine DFunLike.congr_fun (ChordAlgebra.closures_of_isRotated R hm2 hn2
    (o₂ := fun i => (order τ f i).flatMap (stackBlock τ π)) fun i => ?_) _
  rw [hflat i]
  exact (List.isRotated_flatMap_shift π (capBlock τ) cupBlock (hlcyc i)).symm

end Cut

end ClosedPlat

end StrandChord
