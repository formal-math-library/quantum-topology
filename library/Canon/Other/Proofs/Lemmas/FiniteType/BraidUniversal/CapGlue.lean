import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.CapIdeal
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.GlueInsertion

/-!
# The loop value respects the relations of caps and cups

Where a loop turns from an upward to a downward strand, a chord between the two strands that sits
at the turn is isolated, and a chord from a third strand to either of them has the same place on
the loop with opposite signs. So a map with the loop values on words of chords kills the cap
relations; likewise those of a cup.

## Main statements

* `Canon.FiniteType.StrandLoop.map_eq_zero_of_mem_capSubmodule`
* `Canon.FiniteType.StrandLoop.map_eq_zero_of_mem_cupSubmodule`
-/

noncomputable section

namespace Canon.FiniteType.StrandLoop

open HorizontalChordAlgebra StrandBlocks

variable {R : Type*} [CommRing R] {m : ℕ}

/-- A circle word in which a name follows itself gives zero. -/
theorem toCircle_classOf_cons_cons {α : Type*} [DecidableEq α] [Fintype α] (k : ℕ) (q : α)
    {l r : List α} (h : l ~r q :: q :: r) :
    toCircle (R := R) k (ChordWord.classOf R k fun _ => l) = 0 := by
  unfold ChordWord.classOf
  split_ifs with hw
  · have hi : (ChordWord.diagram (⟨fun _ => l, hw.2⟩ : ChordWord Skeleton.circle α)
        hw.1).HasIsolatedChord := by
      refine (ChordWord.equivalent_relabel _ _).exists_isIsolated_iff.1
        ⟨q, .inl 0, [], [], r, ?_, by simp⟩
      simpa [Skeleton.SameOrder] using h
    rw [toCircle, LinearMap.comp_apply, ChordSpace.ofFramed_ofDiagram,
      ChordSpace.satisfiesOneTerm_ofDiagram R _ hi, map_zero]
  · exact map_zero _

variable (L : StrandLoop m)

/-- The names of the letters of a word with one letter singled out. -/
def around (u v : List (Fin m × Fin m)) (p : Fin m × Fin m) :
    List ((Fin u.length ⊕ Option (Fin v.length)) × (Fin m × Fin m)) :=
  (label u).map (fun z => (.inl z.1, z.2)) ++
    (.inr none, p) :: (label v).map fun z => (.inr (some z.1), z.2)

/-- The value of a word with one letter singled out, named by its places. -/
theorem wordValue_around (u v : List (Fin m × Fin m)) (p : Fin m × Fin m) :
    L.wordValue (R := R) (u ++ p :: v) =
      L.labelledValue (u.length + (v.length + 1)) (around u v p) := by
  have hsnd : (around u v p).map Prod.snd = u ++ p :: v := by
    conv_rhs => rw [← map_snd_label u, ← map_snd_label v]
    simp [around, Function.comp_def]
  have hfst : (around u v p).map Prod.fst =
      (List.finRange u.length).map .inl ++
        .inr none :: (List.finRange v.length).map fun i => .inr (some i) := by
    simp [around, label, Function.comp_def]
  rw [← hsnd]
  refine (L.labelledValue_eq _ ?_ ?_ (by simp)).symm
  · rw [hfst]
    simp [List.nodup_append, List.nodup_map_iff_inj_on, List.nodup_finRange]
  · rw [hfst]
    rintro (a | _ | a) <;> simp

/-- The ends on a strand of a word that avoids it. -/
theorem ends_label_eq_nil {u : List (Fin m × Fin m)} {s : Fin m}
    (h : ∀ p ∈ u, p.1 ≠ s ∧ p.2 ≠ s) : ends (label u) s = [] :=
  ends_eq_nil fun z hz => h z.2 (by
    have := List.mem_map_of_mem (f := Prod.snd) hz
    rwa [map_snd_label] at this)

/-- The ends on a strand of a word with one letter singled out. -/
theorem ends_around (u v : List (Fin m × Fin m)) (p : Fin m × Fin m) (s : Fin m) :
    ends (around u v p) s = (ends (label u) s).map .inl ++
      (if p.1 = s ∨ p.2 = s then [.inr none] else []) ++
        (ends (label v) s).map fun i => .inr (some i) := by
  rw [around, ends_append, ends_map, List.append_assoc]
  refine congrArg _ ?_
  rw [← ends_map fun i => (Sum.inr (some i) : Fin u.length ⊕ Option (Fin v.length))]
  simp only [ends, List.filter_cons, decide_eq_true_eq]
  split_ifs <;> simp

/-- A word with a chord between the two strands of a turn, at the turn, has value zero. -/
theorem wordValue_turn_chord {s t : Fin m} {rest : List (Fin m)} (hL : L.strands ~r s :: t :: rest)
    (u v : List (Fin m × Fin m))
    (h : ∃ A B, L.orient s (ends (around u v (s, t)) s) = A ++ [.inr none] ∧
      L.orient t (ends (around u v (s, t)) t) = .inr none :: B) :
    L.wordValue (R := R) (u ++ (s, t) :: v) = 0 := by
  obtain ⟨A, B, hA, hB⟩ := h
  have hr := L.reading_isRotated hL (around u v (s, t))
  simp only [List.flatMap_cons, hA, hB] at hr
  rw [wordValue_around, L.labelledValue_eq_of_isRotated _ _ hr]
  split_ifs with hne
  · rw [toCircle_classOf_cons_cons _ (.inr none)
      (r := B ++ rest.flatMap (fun x => L.orient x (ends (around u v (s, t)) x)) ++ A)
      (by
        simpa using (List.isRotated_append (l := A) (l' := Sum.inr none :: Sum.inr none ::
          (B ++ rest.flatMap fun x => L.orient x (ends (around u v (s, t)) x))))), smul_zero]
  · rfl

/-- Words that differ only in which strand of a turn a chord from a third strand meets have
opposite values, if their readings at the turn agree. -/
theorem wordValue_turn_add {s t k : Fin m} {rest : List (Fin m)}
    (hL : L.strands ~r s :: t :: rest) (hst : L.endSign t = -L.endSign s) (hks : k ≠ s)
    (hkt : k ≠ t) (u v : List (Fin m × Fin m))
    (h : L.orient s (ends (around u v (k, s)) s) ++ L.orient t (ends (around u v (k, s)) t) =
      L.orient s (ends (around u v (k, t)) s) ++ L.orient t (ends (around u v (k, t)) t)) :
    L.wordValue (R := R) (u ++ (k, s) :: v) + L.wordValue (u ++ (k, t) :: v) = 0 := by
  have hnd : (s :: t :: rest).Nodup := hL.perm.nodup_iff.1 L.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨-, hsr⟩, htr, -⟩ := hnd
  have hr := L.reading_isRotated hL (around u v (k, s))
  have hr' := L.reading_isRotated hL (around u v (k, t))
  have hrest : rest.flatMap (fun x => L.orient x (ends (around u v (k, t)) x)) =
      rest.flatMap fun x => L.orient x (ends (around u v (k, s)) x) :=
    List.flatMap_congr fun x hx => by
      have h₁ : s ≠ x := fun e => hsr (e ▸ hx)
      have h₂ : t ≠ x := fun e => htr (e ▸ hx)
      simp [ends_around, h₁, h₂]
  simp only [List.flatMap_cons, ← List.append_assoc] at hr hr'
  rw [hrest, ← h] at hr'
  rw [wordValue_around, wordValue_around, L.labelledValue_eq_of_isRotated _ _ hr,
    L.labelledValue_eq_of_isRotated _ _ hr']
  have hsnd : ∀ p, (around u v p).map Prod.snd = u ++ p :: v := fun p => by
    conv_rhs => rw [← map_snd_label u, ← map_snd_label v]
    simp [around, Function.comp_def]
  have hne : ∀ p : Fin m × Fin m, p.1 ≠ p.2 → ((∀ x ∈ around u v p, x.2.1 ≠ x.2.2) ↔
      (∀ x ∈ label u, x.2.1 ≠ x.2.2) ∧ ∀ x ∈ label v, x.2.1 ≠ x.2.2) := fun p hp => by
    simp only [around, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map]
    tauto
  by_cases hc : (∀ x ∈ label u, x.2.1 ≠ x.2.2) ∧ ∀ x ∈ label v, x.2.1 ≠ x.2.2
  · rw [if_pos ((hne (k, s) hks).2 hc), if_pos ((hne (k, t) hkt).2 hc), hsnd, hsnd, ← add_smul]
    have : L.wordSign (u ++ (k, s) :: v) + L.wordSign (u ++ (k, t) :: v) = 0 := by
      simp [wordSign, hst]
    rw [this, zero_smul]
  · rw [if_neg (fun h => hc ((hne (k, s) hks).1 h)), if_neg (fun h => hc ((hne (k, t) hkt).1 h)),
      add_zero]

variable {L} {a b : Fin m} {rest : List (Fin m)}

/-- At a cap, a chord between the capped strands at the top gives zero. -/
theorem wordValue_cap_chord (hL : L.strands ~r b :: a :: rest) (hb : L.isUp b = true)
    (ha : L.isUp a = false) {u : List (Fin m × Fin m)}
    (hu : ∀ p ∈ u, (p.1 ≠ a ∧ p.2 ≠ a) ∧ p.1 ≠ b ∧ p.2 ≠ b) (v : List (Fin m × Fin m)) :
    L.wordValue (R := R) (u ++ (b, a) :: v) = 0 := by
  refine L.wordValue_turn_chord hL u v ⟨((ends (label v) b).map fun i => .inr (some i)).reverse,
    (ends (label v) a).map fun i => .inr (some i), ?_, ?_⟩
  · simp only [ends_around, orient, hb, if_true, true_or,
      ends_label_eq_nil fun p hp => (hu p hp).2, List.map_nil, List.nil_append,
      List.singleton_append, List.reverse_cons]
  · simp [ends_around, orient, ha, ends_label_eq_nil fun p hp => (hu p hp).1]

/-- At a cap, chords from a third strand to the two capped strands at the top are opposite. -/
theorem wordValue_cap_add (hL : L.strands ~r b :: a :: rest) (hb : L.isUp b = true)
    (ha : L.isUp a = false) {k : Fin m} (hka : k ≠ a) (hkb : k ≠ b) {u : List (Fin m × Fin m)}
    (hu : ∀ p ∈ u, (p.1 ≠ a ∧ p.2 ≠ a) ∧ p.1 ≠ b ∧ p.2 ≠ b) (v : List (Fin m × Fin m)) :
    L.wordValue (R := R) (u ++ (k, b) :: v) + L.wordValue (u ++ (k, a) :: v) = 0 := by
  have hba : b ≠ a := fun e => by simp [e, ha] at hb
  refine L.wordValue_turn_add hL (by simp [endSign, hb, ha]) hkb hka u v ?_
  simp [ends_around, orient, hb, ha, hka, hkb, hba, hba.symm,
    ends_label_eq_nil fun p hp => (hu p hp).1, ends_label_eq_nil fun p hp => (hu p hp).2]

/-- At a cup, a chord between the joined strands at the bottom gives zero. -/
theorem wordValue_cup_chord (hL : L.strands ~r a :: b :: rest) (ha : L.isUp a = false)
    (hb : L.isUp b = true) (u : List (Fin m × Fin m)) {v : List (Fin m × Fin m)}
    (hv : ∀ p ∈ v, (p.1 ≠ a ∧ p.2 ≠ a) ∧ p.1 ≠ b ∧ p.2 ≠ b) :
    L.wordValue (R := R) (u ++ (a, b) :: v) = 0 := by
  refine L.wordValue_turn_chord hL u v ⟨(ends (label u) a).map .inl,
    ((ends (label u) b).map .inl).reverse, ?_, ?_⟩
  · simp only [ends_around, orient, ha, Bool.false_eq_true, if_false, if_true, true_or,
      ends_label_eq_nil fun p hp => (hv p hp).1, List.map_nil, List.append_nil]
  · simp [ends_around, orient, hb, ends_label_eq_nil fun p hp => (hv p hp).2]

/-- At a cup, chords from a third strand to the two joined strands at the bottom are opposite. -/
theorem wordValue_cup_add (hL : L.strands ~r a :: b :: rest) (ha : L.isUp a = false)
    (hb : L.isUp b = true) {k : Fin m} (hka : k ≠ a) (hkb : k ≠ b) (u : List (Fin m × Fin m))
    {v : List (Fin m × Fin m)}
    (hv : ∀ p ∈ v, (p.1 ≠ a ∧ p.2 ≠ a) ∧ p.1 ≠ b ∧ p.2 ≠ b) :
    L.wordValue (R := R) (u ++ (k, a) :: v) + L.wordValue (u ++ (k, b) :: v) = 0 := by
  have hab : a ≠ b := fun e => by simp [← e, ha] at hb
  refine L.wordValue_turn_add hL (by simp [endSign, hb, ha]) hka hkb u v ?_
  simp [ends_around, orient, hb, ha, hka, hkb, hab, hab.symm,
    ends_label_eq_nil fun p hp => (hv p hp).1, ends_label_eq_nil fun p hp => (hv p hp).2]

/-- The products of all chords span the algebra. -/
theorem mem_chordsInside_univ (z : HorizontalChordAlgebra R m) :
    z ∈ chordsInside (R := R) (Finset.univ : Finset (Fin m)) :=
  HorizontalChordAlgebra.algHom_mem (AlgHom.id R _) _
    (fun i j => StrandBlocks.chord_mem_chordsInside (Finset.mem_univ i) (Finset.mem_univ j)) z

variable (G : HorizontalChordAlgebra R m →ₗ[R] UnframedCircleSum R)
  (hG : ∀ u, G (chordWordProd R u) = L.wordValue u)

include hG

/-- A map with the values of a loop kills the relations of a cap at which the loop turns. -/
theorem map_eq_zero_of_mem_capSubmodule (hL : L.strands ~r b :: a :: rest)
    (hb : L.isUp b = true) (ha : L.isUp a = false) {z : HorizontalChordAlgebra R m}
    (hz : z ∈ capSubmodule a b) : G z = 0 := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, hp, c, hc, z, rfl⟩ := hy
    refine chordsInside_induction (G ∘ₗ (LinearMap.mulRight R (c * z))) 0 (fun u hu => ?_) hp
      |> fun h => by simpa [mul_assoc] using h
    refine chordsInside_induction (G ∘ₗ (LinearMap.mulLeft R (chordWordProd R u * c))) 0
      (fun v _ => ?_) (mem_chordsInside_univ z) |> fun h => by simpa [mul_assoc] using h
    have hu' : ∀ p ∈ u, (p.1 ≠ a ∧ p.2 ≠ a) ∧ p.1 ≠ b ∧ p.2 ≠ b := fun p hp => by
      obtain ⟨h1, h2⟩ := hu p hp
      rw [mem_avoiding] at h1 h2
      exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩
    have word : ∀ i j, chordWordProd R u * chord i j * chordWordProd R v =
        chordWordProd R (u ++ (i, j) :: v) := fun i j => by
      simp [chordWordProd, mul_assoc]
    rcases hc with rfl | ⟨k, hk, rfl⟩
    · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply]
      rw [chord_comm a b, word, hG, wordValue_cap_chord hL hb ha hu']
    · rw [mem_avoiding] at hk
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply, mul_add,
        add_mul, map_add, word, hG]
      rw [add_comm]
      exact wordValue_cap_add hL hb ha hk.1 hk.2 hu' v
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- A map with the values of a loop kills the relations of a cup at which the loop turns. -/
theorem map_eq_zero_of_mem_cupSubmodule (hL : L.strands ~r a :: b :: rest)
    (ha : L.isUp a = false) (hb : L.isUp b = true) {z : HorizontalChordAlgebra R m}
    (hz : z ∈ cupSubmodule a b) : G z = 0 := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, hp, c, hc, z, rfl⟩ := hy
    refine chordsInside_induction (G ∘ₗ (LinearMap.mulLeft R (z * c))) 0 (fun v hv => ?_) hp
      |> fun h => by simpa [mul_assoc] using h
    refine chordsInside_induction (G ∘ₗ (LinearMap.mulRight R (c * chordWordProd R v))) 0
      (fun u _ => ?_) (mem_chordsInside_univ z) |> fun h => by simpa [mul_assoc] using h
    have hv' : ∀ p ∈ v, (p.1 ≠ a ∧ p.2 ≠ a) ∧ p.1 ≠ b ∧ p.2 ≠ b := fun p hp => by
      obtain ⟨h1, h2⟩ := hv p hp
      rw [mem_avoiding] at h1 h2
      exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩
    have word : ∀ i j, chordWordProd R u * (chord i j * chordWordProd R v) =
        chordWordProd R (u ++ (i, j) :: v) := fun i j => by
      simp [chordWordProd]
    rcases hc with rfl | ⟨k, hk, rfl⟩
    · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.zero_apply]
      rw [word, hG, wordValue_cup_chord hL ha hb u hv']
    · rw [mem_avoiding] at hk
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.zero_apply, mul_add,
        add_mul, map_add, word, hG]
      exact wordValue_cup_add hL ha hb hk.1 hk.2 u hv'
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

end Canon.FiniteType.StrandLoop

end
