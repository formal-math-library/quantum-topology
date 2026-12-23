/-
Labellings by least representatives and noncrossing partitions.
-/
import Canon.Combinatorics.NoncrossingPartition
import Canon.Lemmas.Combinatorics.NoncrossingTurning.Table
import Mathlib.Data.List.OfFn
import Mathlib.Order.Lattice.Nat

/-!
# Labellings of noncrossing partitions

`NoncrossingPartition.Turning.isLabelling` tests whether a list of numbers labels each of `n` points
by the least point of its block, for blocks that do not cross.  The official notion is
`Setoid.IsNoncrossing`, for partitions given as equivalence relations.  The two agree: the lists of
length `n` that pass the test are the noncrossing partitions of `n` points.

## Main results

* `SharedLemmas.isLabelling_iff_exists_isNoncrossing`: a list passes the test exactly when it gives
  the least points of the blocks of a noncrossing partition.
* `SharedLemmas.exists_labelling_equiv`: the bijection.
-/

namespace SharedLemmas

open NoncrossingPartition.Turning

variable {n : ℕ}

/-- The test in words: the label of a point is its own label and no larger than the point, and
labels that alternate agree. -/
theorem isLabelling_iff_lab (l : List ℕ) :
    isLabelling n l = true ↔ (∀ x < n, lab l x ≤ x ∧ lab l (lab l x) = lab l x) ∧
      ∀ a b c d, a < b → b < c → c < d → d < n → lab l a = lab l c → lab l b = lab l d →
        lab l a = lab l b := by
  simp only [isLabelling, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true', Bool.and_eq_false_iff]
  refine and_congr Iff.rfl
    ⟨fun h a b c d hab hbc hcd hd hac hbd => ?_, fun h d hd c hc b hb a ha => ?_⟩
  · refine (h d hd c hcd b hbc a hab).resolve_left ?_
    rintro (h | h)
    · exact Nat.ne_of_beq_eq_false h hac
    · exact Nat.ne_of_beq_eq_false h hbd
  · cases hac : Nat.beq (lab l a) (lab l c)
    · exact Or.inl (Or.inl rfl)
    · cases hbd : Nat.beq (lab l b) (lab l d)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (h a b c d ha hb hc hd (Nat.eq_of_beq_eq_true hac)
          (Nat.eq_of_beq_eq_true hbd))

/-- The labels give the least points of the blocks of `r`. -/
theorem eq_iff_of_isLeast {r : Setoid (Fin n)} {l : List ℕ}
    (h : ∀ x : Fin n, IsLeast {y : ℕ | ∃ hy : y < n, r ⟨y, hy⟩ x} (lab l x)) (x y : Fin n) :
    r x y ↔ lab l x = lab l y := by
  refine ⟨fun hxy => (h x).unique ?_, fun hxy => ?_⟩
  · have hset : {z : ℕ | ∃ hz : z < n, r ⟨z, hz⟩ x} = {z : ℕ | ∃ hz : z < n, r ⟨z, hz⟩ y} :=
      Set.ext fun z => exists_congr fun _ =>
        ⟨fun hz => r.trans' hz hxy, fun hz => r.trans' hz (r.symm' hxy)⟩
    exact hset ▸ h y
  · obtain ⟨⟨h₁, hx⟩, -⟩ := h x
    obtain ⟨⟨h₂, hy⟩, -⟩ := h y
    refine r.trans' (r.symm' hx) ?_
    have : (⟨lab l x, h₁⟩ : Fin n) = ⟨lab l y, h₂⟩ := Fin.ext hxy
    rwa [this]

/-- **A list passes the test exactly when it gives the least points of the blocks of a noncrossing
partition.** -/
theorem isLabelling_iff_exists_isNoncrossing (l : List ℕ) :
    isLabelling n l = true ↔ ∃ r : Setoid (Fin n), r.IsNoncrossing ∧
      ∀ x : Fin n, IsLeast {y : ℕ | ∃ hy : y < n, r ⟨y, hy⟩ x} (lab l x) := by
  rw [isLabelling_iff_lab]
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨Setoid.ker fun x : Fin n => lab l x, fun a b c d hab hbc hcd hac hbd =>
      hc a b c d hab hbc hcd d.2 hac hbd, fun x => ⟨⟨(h x x.2).1.trans_lt x.2, (h x x.2).2⟩, ?_⟩⟩
    rintro y ⟨hy, hyx⟩
    exact (Setoid.ker_def.1 hyx).symm.le.trans (h y hy).1
  · rintro ⟨r, hr, h⟩
    have key := eq_iff_of_isLeast h
    refine ⟨fun x hx => ?_, fun a b c d hab hbc hcd hd hac hbd => ?_⟩
    · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h ⟨x, hx⟩
      exact ⟨h₃ ⟨hx, r.refl' _⟩, (key ⟨_, h₁⟩ ⟨x, hx⟩).1 h₂⟩
    · exact (key ⟨a, by omega⟩ ⟨b, by omega⟩).1 <| hr ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩
        ⟨d, hd⟩ hab hbc hcd ((key _ _).2 hac) ((key _ _).2 hbd)

/-- **The lists of length `n` that pass the test are the noncrossing partitions of `n` points**: two
points lie in one block exactly when they have the same label. -/
theorem exists_labelling_equiv (n : ℕ) :
    ∃ e : {l : List ℕ // l.length = n ∧ isLabelling n l = true} ≃ NoncrossingPartition n,
      ∀ l x y, (e l).1 x y ↔ lab l.1 x = lab l.1 y := by
  classical
  choose r hr h using fun l : {l : List ℕ // l.length = n ∧ isLabelling n l = true} =>
    (isLabelling_iff_exists_isNoncrossing l.1).1 l.2.2
  refine ⟨Equiv.ofBijective (fun l => ⟨r l, hr l⟩) ⟨fun l l' hl => ?_, fun s => ?_⟩,
    fun l => eq_iff_of_isLeast (h l)⟩
  · have hl' : r l = r l' := congrArg Subtype.val hl
    refine Subtype.ext (List.ext_getElem (l.2.1.trans l'.2.1.symm) fun x hx hx' => ?_)
    have h₁ := h l ⟨x, hx.trans_eq l.2.1⟩
    rw [hl'] at h₁
    have := h₁.unique (h l' ⟨x, hx.trans_eq l.2.1⟩)
    rwa [lab, lab, List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hx'] at this
  · have hne : ∀ x : Fin n, {y : ℕ | ∃ hy : y < n, s.1 ⟨y, hy⟩ x}.Nonempty :=
      fun x => ⟨x, x.2, s.1.refl' _⟩
    let l : List ℕ := List.ofFn fun x : Fin n => sInf {y : ℕ | ∃ hy : y < n, s.1 ⟨y, hy⟩ x}
    have hlab : ∀ x : Fin n, lab l x = sInf {y : ℕ | ∃ hy : y < n, s.1 ⟨y, hy⟩ x} := by
      intro x
      have hx : (x : ℕ) < l.length := by rw [List.length_ofFn]; exact x.2
      rw [lab, List.getD_eq_getElem _ _ hx, List.getElem_ofFn]
    have hl : ∀ x : Fin n, IsLeast {y : ℕ | ∃ hy : y < n, s.1 ⟨y, hy⟩ x} (lab l x) := fun x => by
      rw [hlab]
      exact ⟨Nat.sInf_mem (hne x), fun y hy => Nat.sInf_le hy⟩
    refine ⟨⟨l, List.length_ofFn, (isLabelling_iff_exists_isNoncrossing l).2 ⟨s.1, s.2, hl⟩⟩,
      Subtype.ext (Setoid.ext fun x y => ?_)⟩
    rw [eq_iff_of_isLeast hl]
    exact eq_iff_of_isLeast (h _) x y

end SharedLemmas
