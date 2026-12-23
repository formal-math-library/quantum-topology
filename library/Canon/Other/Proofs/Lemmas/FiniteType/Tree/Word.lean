import Canon.Other.Proofs.FiniteType.Goussarov.CkMove
import Canon.Other.Proofs.Lemmas.Braid.Artin.Combing
import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.CancellingLayers
import Canon.Other.Proofs.Lemmas.FiniteType.Box.SubBox

/-!
# The braids of trees

The braids of the trees of the simple `C_k`-moves are pure, lie in the lower central series of
the pure braid group and are trivial up to one double point for each node and one more.
-/

namespace Canon.BraidWord

open Layer BraidGroup
open scoped commutatorElement

variable {n m : ℕ}

/-- The Brunnian word is the word of a linear tree. -/
theorem isTreeWord_brunnianWord : ∀ n, IsTreeWord n (brunnianWord n)
  | 0 => .clasp
  | n + 1 => by
    have h := IsTreeWord.grow (isTreeWord_brunnianWord n) (Fin.last (n + 1))
    have he : ((List.finRange (n + 2)).filter fun j => decide (Fin.last (n + 1) < j)) = [] :=
      List.filter_eq_nil_iff.2 fun j _ => by simp [Fin.le_last]
    have hl : lastClasp (Fin.last (n + 1)) =
        [(Fin.last (n + 1), true), (Fin.last (n + 1), true)] := by
      simp only [lastClasp, he, List.reverse_nil, List.map_nil, List.nil_append, List.append_nil]
    rw [hl] at h
    exact h

/-- A tree word is not empty. -/
theorem IsTreeWord.ne_nil {x : BraidWord (n + 2)} (h : IsTreeWord n x) : x ≠ [] := by
  cases h with
  | clasp => simp [brunnianWord]
  | grow h i => simp [lastClasp]

/-- The inverse word stands for the inverse braid. -/
theorem braid_invWord (w : BraidWord n) :
    BraidGroup.ofWord (invWord w) = (BraidGroup.ofWord w)⁻¹ := by
  induction w with
  | nil => simp [invWord, BraidGroup.ofWord]
  | cons l w ih =>
    have h : invWord (l :: w) = List.append (invWord w) [(l.1, !l.2)] := by simp [invWord]
    rw [h, List.append_eq, ofWord_append, ih]
    rcases l with ⟨i, _ | _⟩ <;> simp [BraidGroup.ofWord]

/-- The commutator word stands for the commutator of the braids. -/
theorem braid_commutatorWord (u v : BraidWord n) :
    BraidGroup.ofWord (List.append (List.append (List.append u v) (invWord u)) (invWord v)) =
      BraidGroup.ofWord u * BraidGroup.ofWord v * (BraidGroup.ofWord u)⁻¹ *
        (BraidGroup.ofWord v)⁻¹ := by
  simp only [List.append_eq]
  rw [ofWord_append, ofWord_append, ofWord_append, braid_invWord, braid_invWord]

/-- The descending generators that carry position `i + 1` to the last one multiply to `toLast`. -/
theorem ofWord_descending {n : ℕ} (i : Fin n) :
    BraidGroup.ofWord ((((List.finRange n).filter (i < ·)).reverse).map fun j => (j, true) :
      BraidWord (n + 1)) = toLast n (i + 1) := by
  have hup : ((List.finRange n).filter (fun j => decide (i < j))).map Fin.val =
      List.range' (i + 1) (n - (i + 1)) := by
    have h₁ : ((List.finRange n).filter (fun j => decide (i < j))).map Fin.val =
        (List.range n).filter fun j => decide ((i : ℕ) < j) := by
      rw [← List.map_coe_finRange_eq_range, List.filter_map]
      rfl
    have h₂ : List.range n = List.range' 0 (i + 1) ++ List.range' (i + 1) (n - (i + 1)) := by
      have := List.range'_append_1 (s := 0) (m := (i : ℕ) + 1) (n := n - (i + 1))
      rw [Nat.zero_add, show (i : ℕ) + 1 + (n - (i + 1)) = n by omega] at this
      rw [List.range_eq_range', this]
    rw [h₁, h₂, List.filter_append,
      List.filter_eq_nil_iff.2 fun j hj => by simp [List.mem_range'_1] at hj ⊢; omega,
      List.filter_eq_self.2 fun j hj => by simp [List.mem_range'_1] at hj ⊢; omega]
    rfl
  have hlist : ((List.finRange n).filter (fun j => decide (i < j))).reverse.map Fin.val =
      (List.ofFn fun k : Fin (n - (i + 1)) => n - 1 - (k : ℕ)) := by
    rw [List.map_reverse, hup]
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    simp at hk ⊢
    omega
  rw [toLast, BraidGroup.ofWord, List.map_map,
    show (List.ofFn fun k : Fin (n - (i + 1)) => natGen (n + 1) (n - 1 - k)) =
      (List.ofFn fun k : Fin (n - (i + 1)) => n - 1 - (k : ℕ)).map (natGen (n + 1)) by
        rw [List.map_ofFn]; rfl, ← hlist, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp [natGen_val (n := n + 1) j]

/-- The word for the clasp with a new last strand is the loop of that strand. -/
theorem ofWord_lastClasp (i : Fin n) : BraidGroup.ofWord (lastClasp i) = lastLoop n i := by
  rw [lastClasp, lastLoop, ← ofWord_descending]
  set u : BraidWord (n + 1) := (((List.finRange n).filter (i < ·)).reverse).map fun j => (j, true)
  set s : BraidWord (n + 1) := [(i, true), (i, true)] with hs
  have he : natGen (n + 1) (i : ℕ) = σ (n := n + 1) i := natGen_val (n := n + 1) i
  show BraidGroup.ofWord (n := n + 1) (List.append (List.append u s) (invWord u)) = _
  rw [List.append_eq, List.append_eq, ofWord_append, ofWord_append, braid_invWord]
  simp [hs, BraidGroup.ofWord, pow_two, he, mul_assoc]

/-- The clasp with a further last strand is a pure braid. -/
theorem toPerm_lastClasp (i : Fin n) : toPerm (BraidGroup.ofWord (lastClasp i)) = 1 := by
  rw [ofWord_lastClasp, lastLoop, map_mul, map_mul, map_inv, map_pow,
    natGen_val (n := n + 1) i, toPerm_σ, pow_two, Equiv.swap_mul_self, mul_one, mul_inv_cancel]

/-- The first part of the word for the clasp with a further last strand, in layers on more
strands. -/
def clasperPath (h : n + 1 ≤ m) (i : Fin n) : List (Layer m) :=
  widen h ((((List.finRange n).filter (i < ·)).reverse).map fun j => (j, true))

/-- The layers of the clasp with a further last strand are a conjugated clasp. -/
theorem widen_lastClasp (h : n + 1 ≤ m) (i : Fin n) : widen h (lastClasp i) =
    clasperPath h i ++ Layer.clasp ⟨i, by omega⟩ 1 ++ Layer.inv (clasperPath h i) := by
  simp [clasperPath, widen, lastClasp, Layer.ofWord, Layer.clasp, Layer.inv, List.map_reverse,
    Function.comp_def, withCoeff, coeff]

/-- The layers of a grown tree are the commutator of those of the tree and a conjugated clasp. -/
theorem widen_grow {x : BraidWord (n + 2)} (h : n + 3 ≤ m) (i : Fin (n + 2)) :
    widen h (x.map (fun l => (⟨l.1, by have := l.1.isLt; omega⟩, l.2)) ++
        lastClasp i ++ invWord (x.map fun l => (⟨l.1, by have := l.1.isLt; omega⟩, l.2)) ++
        invWord (lastClasp i)) =
      widen (by omega : n + 2 ≤ m) x ++ widen h (lastClasp i) ++
        Layer.inv (widen (by omega : n + 2 ≤ m) x) ++ Layer.inv (widen h (lastClasp i)) := by
  simp [widen, Layer.ofWord, Layer.inv, invWord, List.map_reverse, Function.comp_def, withCoeff,
    coeff]
  congr 1 <;> congr 1 <;> refine List.map_congr_left fun l _ => ?_ <;> cases l.2 <;> simp

/-- A tree word widened is pure. -/
theorem bottom_widen_grow {x : BraidWord (n + 2)} (h : n + 3 ≤ m) (i : Fin (n + 2))
    (hx : toPerm (BraidGroup.ofWord x) = 1) :
    bottom (widen (by omega : n + 2 ≤ m) x ++ widen h (lastClasp i) ++
        Layer.inv (widen (by omega : n + 2 ≤ m) x) ++ Layer.inv (widen h (lastClasp i))) = 1 := by
  simp [bottom_append, bottom_inv, bottom_widen _ hx, bottom_widen _ (toPerm_lastClasp i)]

/-- A tree word is pure. -/
theorem IsTreeWord.isPure {x : BraidWord (n + 2)} (h : IsTreeWord n x) :
    toPerm (BraidGroup.ofWord x) = 1 := by
  induction h with
  | clasp => simp [brunnianWord, BraidGroup.ofWord, toPerm_σ]
  | grow _ i ih =>
    have hb := bottom_widen_grow le_rfl i ih
    rw [← widen_grow le_rfl i] at hb
    rw [widen, List.map_congr_left (g := id) (fun l _ => by simp), List.map_id,
      bottom_ofWord, inv_eq_one] at hb
    exact hb

section

variable {A : Type*} [AddCommGroup A] {f : List (Layer m) → A} {k : ℕ}

/-- The braid of a tree with `n + 2` leaves is trivial up to `n + 1` double points. -/
theorem IsTreeWord.isTrivialUpTo (hc : CancelsInverses f) (hn : HasOrder k f)
    {x : BraidWord (n + 2)} (h : IsTreeWord n x) (hm : n + 2 ≤ m) :
    IsTrivialUpTo k (n + 1) f (widen hm x) ∧
      IsTrivialUpTo k (n + 1) f (Layer.inv (widen hm x)) := by
  induction h with
  | clasp =>
    set i : Fin (m - 1) := ⟨0, by omega⟩
    have e : widen hm (brunnianWord 0) = Layer.clasp i 1 := by
      simp [widen, brunnianWord, Layer.ofWord, Layer.clasp, i]
    rw [e, inv_clasp]
    exact ⟨isTrivialUpTo_clasp hc hn i (by simp), isTrivialUpTo_clasp hc hn i (by simp)⟩
  | grow _ i ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    rw [widen_grow hm i, widen_lastClasp]
    exact isTrivialUpTo_commutator hc (isSigned_ofWord _) (isSigned_ofWord _) h₁ h₂ _ (by simp)

end

/-- A grown tree stands for the commutator of the tree and a loop of the new last strand. -/
theorem ofWord_grow (x : BraidWord (n + 2)) (i : Fin (n + 2)) :
    BraidGroup.ofWord (x.map (fun l => (⟨l.1, by have := l.1.isLt; omega⟩, l.2)) ++
        lastClasp i ++ invWord (x.map fun l => (⟨l.1, by have := l.1.isLt; omega⟩, l.2)) ++
        invWord (lastClasp i) : BraidWord (n + 3)) =
      ⁅inclusion (Nat.le_succ (n + 2)) (BraidGroup.ofWord x), lastLoop (n + 2) i⁆ := by
  have hw : BraidGroup.ofWord (x.map fun l =>
      ((⟨l.1, by have := l.1.isLt; omega⟩, l.2) : Fin (n + 3 - 1) × Bool)) =
      inclusion (Nat.le_succ (n + 2)) (BraidGroup.ofWord x) :=
    ofWord_map_inclusion (Nat.le_succ (n + 2)) x (fun i => ⟨i, by omega⟩) fun _ => rfl
  refine (braid_commutatorWord _ _).trans ?_
  rw [hw, ofWord_lastClasp, commutatorElement_def]

/-- The braid of a tree with `n + 2` leaves lies in the term `n + 1` of the lower central series
of the pure braid group. -/
theorem IsTreeWord.mem_lowerCentralSeries {x : BraidWord (n + 2)} (h : IsTreeWord n x) :
    (⟨BraidGroup.ofWord x, MonoidHom.mem_ker.2 h.isPure⟩ : pureBraidGroup (n + 2)) ∈
      (⊤ : Subgroup (pureBraidGroup (n + 2))).lowerCentralSeries n := by
  induction h with
  | clasp => simp
  | @grow n x hx i ih =>
    let f : pureBraidGroup (n + 2) →* pureBraidGroup (n + 3) :=
      ((inclusion (Nat.le_succ (n + 2))).comp (pureBraidGroup (n + 2)).subtype).codRestrict _
        fun y => MonoidHom.mem_ker.2 (toPerm_inclusion (Nat.le_succ _) _ (MonoidHom.mem_ker.1 y.2))
    let a : pureBraidGroup (n + 3) :=
      ⟨BraidGroup.ofWord (lastClasp i), MonoidHom.mem_ker.2 (toPerm_lastClasp i)⟩
    have hc : ⁅f ⟨_, MonoidHom.mem_ker.2 hx.isPure⟩, a⁆ ∈
        (⊤ : Subgroup (pureBraidGroup (n + 3))).lowerCentralSeries (n + 1) :=
      Subgroup.commutator_mem_commutator (Subgroup.lowerCentralSeries_mono n le_top
        ((Subgroup.map_lowerCentralSeries ⊤ f n).le (Subgroup.mem_map_of_mem f ih)))
        (Subgroup.mem_top a)
    convert hc using 1
    refine Subtype.ext ?_
    refine (ofWord_grow _ _).trans ?_
    rw [← ofWord_lastClasp]
    simp [commutatorElement_def, f, a, mul_assoc, MonoidHom.codRestrict]

end Canon.BraidWord
