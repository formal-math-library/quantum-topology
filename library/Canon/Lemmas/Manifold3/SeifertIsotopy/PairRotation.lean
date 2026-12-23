/-
The word of a closed geodesic on a torus with two marked gaps, as a relator.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.PairRelator

/-!
# Rotation words with commutative quotient

A closed curve that crosses a disc `L` times without returns runs through the strands `0, …, L - 1`
by the rotation by `h`, and reads the letter `b` at each crossing; between two gaps `l` apart it
reads one letter `c` for each `g < l` at the strand `g` modulo `L`.  If the word so read has
commutative quotient, then `l ≡ ±1` or `l ≡ ±h` modulo `L`: then one of the two discs can be
twisted to meet the curve twice.

## Main definitions

* `Manifold3.SeifertIsotopy.rotationWord`

## Main results

* `Manifold3.SeifertIsotopy.rotationWord_residue`
-/

open scoped commutatorElement

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The numbers `g < l` on the strand of the `n`th crossing. -/
def strandGaps (L l h n : ℕ) : List ℕ :=
  (List.range l).filter fun g => g % L = n * h % L

/-- One letter `c` for each gap number of the strand, then `b`, crossing by crossing. -/
def rotationWord (L l h : ℕ) : List (Bool × Bool) :=
  (List.range L).flatMap fun n =>
    (strandGaps L l h n).map (fun _ => (true, true)) ++ [(false, true)]

variable {L l h : ℕ}

/-- The gap numbers of all strands are the numbers below `l`. -/
theorem flatMap_strandGaps_perm (hL : 0 < L) (hh : Nat.Coprime h L) :
    ((List.range L).flatMap (strandGaps L l h)).Perm (List.range l) := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_flatMap.2 ⟨fun n _ => ?_, ?_⟩)
    List.nodup_range).2 fun g => ?_
  · exact List.nodup_range.filter _
  · refine List.Pairwise.imp_of_mem (fun {m n} hm hn hmn g hgm hgn => hmn ?_) List.nodup_range
    simp only [strandGaps, List.mem_filter, decide_eq_true_eq] at hgm hgn
    rw [List.mem_range] at hm hn
    have : m ≡ n [MOD L] := Nat.ModEq.cancel_right_of_coprime hh.symm (hgm.2.symm.trans hgn.2)
    exact this.eq_of_lt_of_lt hm hn
  · simp only [List.mem_flatMap, strandGaps, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨fun ⟨_, _, hg, _⟩ => hg, fun hg => ?_⟩
    have : NeZero L := ⟨hL.ne'⟩
    refine ⟨(((g : ZMod L) * (ZMod.unitOfCoprime h hh)⁻¹ : ZMod L)).val, ZMod.val_lt _, hg, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc,
      ← ZMod.coe_unitOfCoprime h hh, Units.inv_mul, mul_one]

theorem letterTerms_append (w : Bool → ℤ) (xs ys : List (Bool × Bool)) :
    letterTerms w (xs ++ ys) = letterTerms w xs ++
      (letterTerms w ys).map fun p => (p.1, (wordWeight w (FreeGroup.mk xs)).toAdd + p.2) := by
  induction xs with
  | nil =>
    change _ = _ ++ (letterTerms w ys).map fun p => (p.1, (wordWeight w 1).toAdd + p.2)
    simp [letterTerms]
  | cons x xs ih =>
    obtain ⟨i, s⟩ := x
    rw [List.cons_append, letterTerms, letterTerms, ih, List.map_append, List.map_map,
      List.append_assoc, show FreeGroup.mk ((i, s) :: xs) = FreeGroup.mk [(i, s)] * FreeGroup.mk xs
        from rfl, map_mul]
    congr 2
    refine List.map_congr_left fun p _ => ?_
    cases s <;> simp [wordWeight, FreeGroup.lift_mk, add_assoc]

theorem wordWeight_replicate (w : Bool → ℤ) (m : ℕ) :
    (wordWeight w (FreeGroup.mk (List.replicate m (true, true)))).toAdd = m * w true := by
  simp [wordWeight, FreeGroup.lift_mk, List.prod_replicate]

theorem letterTerms_replicate (w : Bool → ℤ) (m : ℕ) :
    letterTerms w (List.replicate m (true, true)) =
      (List.range m).map fun i : ℕ => (true, (i : ℤ) * w true) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, letterTerms, ih, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.map_map]
    simp [Function.comp_def, add_mul, add_comm]

/-- Weights, exponent sums and signs of the first crossings. -/
theorem rotationWord_prefix (n : ℕ) :
    let xs := (List.range n).flatMap fun k =>
      (strandGaps L l h k).map (fun _ => (true, true)) ++ [(false, true)]
    ((letterTerms (fun i => if i then (L : ℤ) else -(l : ℤ)) xs).map
        fun p => ((p.2 : ℤ) : ZMod L)) =
        (List.range n).flatMap (fun k => (strandGaps L l h k).map fun _ => -(k : ZMod L) * l) ∧
      ((wordWeight (fun i => if i then (L : ℤ) else -(l : ℤ)) (FreeGroup.mk xs)).toAdd : ZMod L) =
        -(n : ZMod L) * l ∧
      (wordWeight (fun i => if i then (0 : ℤ) else 1) (FreeGroup.mk xs)).toAdd = n ∧
      (wordWeight (fun i => if i then (1 : ℤ) else 0) (FreeGroup.mk xs)).toAdd =
        ((List.range n).flatMap (strandGaps L l h)).length := by
  induction n with
  | zero =>
    intro xs
    simp [xs, letterTerms, ← FreeGroup.one_eq_mk]
  | succ n ih =>
    intro xs
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
    simp only [xs, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_const']
    simp only [List.map_const'] at ih1 ih2 ih3 ih4
    set w : Bool → ℤ := fun i => if i then (L : ℤ) else -(l : ℤ) with hwd
    have hb : ∀ v : Bool → ℤ,
        (wordWeight v (FreeGroup.mk [(false, true)])).toAdd = v false := fun v => by
      simp [wordWeight, FreeGroup.lift_mk]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [letterTerms_append, letterTerms_replicate, List.map_append, List.map_map, ← ih1]
      congr 1
      simp only [letterTerms, Bool.false_eq_true, if_false, List.map_nil,
        List.append_nil]
      rw [show (List.range (strandGaps L l h n).length).map _ =
        (List.range (strandGaps L l h n).length).map fun _ => -(n : ZMod L) * l from
          List.map_congr_left fun i _ => ?_, List.map_const', List.length_range]
      simp only [hwd] at ih2
      simp [Function.comp_def, hwd]
      rw [ih2]
      ring
    · simp only [← FreeGroup.mul_mk, map_mul, toAdd_mul, wordWeight_replicate, hb, Int.cast_add,
        ih2]
      simp [hwd]
      ring
    · simp only [← FreeGroup.mul_mk, map_mul, toAdd_mul, wordWeight_replicate, hb, ih3]
      simp
    · simp only [← FreeGroup.mul_mk, map_mul, toAdd_mul, wordWeight_replicate, hb, ih4]
      simp [List.length_flatMap]

/-- **The residue dichotomy.** A rotation word with commutative quotient has `l ≡ ±1` or
`l ≡ ±h` modulo `L`. -/
theorem rotationWord_residue (hL : 2 ≤ L) (hl : 0 < l) (hlL : Nat.Coprime l L)
    (hh : Nat.Coprime h L)
    (hcomm : ⁅FreeGroup.of false, FreeGroup.of true⁆ ∈
      Subgroup.normalClosure {FreeGroup.mk (rotationWord L l h)}) :
    (l : ZMod L) = 1 ∨ (l : ZMod L) = -1 ∨ (l : ZMod L) = h ∨ (l : ZMod L) = -h := by
  have : Fact (1 < L) := ⟨hL⟩
  have hperm := flatMap_strandGaps_perm (l := l) (by omega : 0 < L) hh
  obtain ⟨h1, -, h3, h4⟩ := rotationWord_prefix (L := L) (l := l) (h := h) L
  rw [hperm.length_eq, List.length_range] at h4
  have hpos : ∀ x ∈ rotationWord L l h, x.1 = true → x.2 = true := by
    intro x hx
    simp only [rotationWord, List.mem_flatMap, List.mem_append, List.mem_map,
      List.mem_singleton] at hx
    rcases hx with ⟨n, -, ⟨-, -, rfl⟩ | rfl⟩ <;> simp
  obtain ⟨a, ha⟩ := weights_eq_consecutive hl hlL rfl hpos hcomm h3 h4
  have ha' := ha.map fun k : ℤ => (k : ZMod L)
  unfold rotationWord at ha'
  simp only [List.map_map, Function.comp_def] at ha'
  rw [h1] at ha'
  set u := ZMod.unitOfCoprime h hh
  have hu : (u : ZMod L) = h := ZMod.coe_unitOfCoprime h hh
  set s : ZMod L := -(l : ZMod L) * ((u⁻¹ : (ZMod L)ˣ) : ZMod L) with hs
  have hblock : ∀ k, ((strandGaps L l h k).map fun _ => -(k : ZMod L) * l) =
      (strandGaps L l h k).map fun g : ℕ => (g : ZMod L) * s := fun k => by
    refine List.map_congr_left fun g hg => ?_
    simp only [strandGaps, List.mem_filter, decide_eq_true_eq] at hg
    have e : (g : ZMod L) = (k : ZMod L) * h := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
      exact hg.2
    rw [e, hs, ← hu]
    linear_combination (k : ZMod L) * l * u.mul_inv
  simp only [hblock, ← List.map_flatMap] at ha'
  have hperm' : ((List.range l).map fun g : ℕ => (g : ZMod L) * s).Perm
      ((List.range l).map fun i : ℕ => (a : ZMod L) - i) := by
    refine (hperm.map _).symm.trans (ha'.trans (.of_eq (List.map_congr_left fun i _ => ?_)))
    simp
  have hsu : IsUnit s := ((ZMod.isUnit_iff_coprime l L).2 hlL).neg.mul (u⁻¹).isUnit
  have key : ∀ x : ZMod L, s = x → (l : ZMod L) = -x * h := fun x hx => by
    rw [← hx, hs, ← hu]
    linear_combination -(l : ZMod L) * u.inv_mul
  rcases eq_one_or_neg_one_of_progression hlL hsu hperm' with h5 | h5 | h5 | h5
  · exact Or.inl h5
  · exact Or.inr (Or.inl h5)
  · exact Or.inr (Or.inr (Or.inr (by simpa using key 1 h5)))
  · exact Or.inr (Or.inr (Or.inl (by simpa using key (-1) h5)))

end Manifold3.SeifertIsotopy
