import Canon.Other.Proofs.Lemmas.Braid.StrandCableGroup
import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.TreeSubgroup

/-!
# Doubling the last strand

On the braids that keep the last position, replacing the last strand by two parallel ones is a
homomorphism. The excess of a braid is what is left of its double when the braid with a straight
strand added is undone; it is a loop of the last strand.

## Main definitions

* `Canon.SlicedTangle.bundleWord`: a word with the last strand replaced by parallel strands.
* `Canon.BraidGroup.doubleLast`: the double of the last strand.
* `Canon.BraidGroup.doublingExcess`: the excess.
-/

noncomputable section

namespace Canon

namespace SlicedTangle

open BraidGroup (ofWord toPerm)

variable {M c : ℕ}

/-- A word with the last strand replaced by `c` parallel strands. -/
def bundleWord (c : ℕ) (w : BraidWord (M + 1)) : BraidWord (M + c) :=
  cableWord (show M + c + 1 = M + 1 + c by omega) (Fin.last M) w

theorem ofWord_bundleWord_congr (hc : 1 ≤ c) {v w : BraidWord (M + 1)} (e : ofWord v = ofWord w) :
    ofWord (bundleWord c v) = ofWord (bundleWord c w) :=
  ofWord_cableWord_congr _ hc _ e

theorem bundleWord_append (v : BraidWord (M + 1)) {w : BraidWord (M + 1)}
    (hw : toPerm (ofWord w) (Fin.last M) = Fin.last M) :
    bundleWord c (v ++ w) = bundleWord c v ++ bundleWord c w := by
  rw [bundleWord, cableWord_append, hw]
  rfl

/-- A word away from the last strand keeps its letters. -/
theorem bundleWord_shiftWord (w : BraidWord M) :
    bundleWord c (shiftWord 0 (show 0 + M ≤ M + 1 by omega) w) =
      shiftWord 0 (show 0 + M ≤ M + c by omega) w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    have hp : toPerm (ofWord (shiftWord 0 (show 0 + M ≤ M + 1 by omega) w)) (Fin.last M) =
        Fin.last M := by
      rw [show ofWord (shiftWord 0 (show 0 + M ≤ M + 1 by omega) w) =
        BraidGroup.inclusion M.le_succ (ofWord w) from
          BraidGroup.ofWord_map_inclusion M.le_succ w
            (fun i => ⟨0 + i, by omega⟩) (fun i => Nat.zero_add _)]
      exact BraidGroup.toPerm_inclusion_last M _
    change cableLetter _ (toPerm (ofWord (shiftWord 0
      (show 0 + M ≤ M + 1 by omega) w)) (Fin.last M)) _ ++
      bundleWord c _ = _
    rw [hp, show bundleWord c (List.map _ w) = _ from ih]
    have := l.1.isLt
    unfold cableLetter
    rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega)]
    rfl

end SlicedTangle

namespace BraidGroup

open SlicedTangle (bundleWord cableWord cableLetter shiftWord)

variable {M : ℕ}

/-- The braid with the last strand doubled. -/
def doubleLast (M : ℕ) (x : BraidGroup (M + 1)) : BraidGroup (M + 2) :=
  ofWord (bundleWord 2 (Function.surjInv ofWord_surjective x))

theorem doubleLast_ofWord (w : BraidWord (M + 1)) :
    doubleLast M (ofWord w) = ofWord (bundleWord 2 w) :=
  SlicedTangle.ofWord_bundleWord_congr one_le_two (Function.surjInv_eq ofWord_surjective _)

theorem doubleLast_one : doubleLast M 1 = 1 := by
  rw [← ofWord_nil, doubleLast_ofWord]
  rfl

theorem doubleLast_mul (x : BraidGroup (M + 1)) {y : BraidGroup (M + 1)}
    (hy : toPerm y (Fin.last M) = Fin.last M) :
    doubleLast M (x * y) = doubleLast M x * doubleLast M y := by
  obtain ⟨v, rfl⟩ := ofWord_surjective x
  obtain ⟨w, rfl⟩ := ofWord_surjective y
  rw [← ofWord_append, doubleLast_ofWord, doubleLast_ofWord, doubleLast_ofWord,
    SlicedTangle.bundleWord_append v hy, ofWord_append]

theorem doubleLast_inv {x : BraidGroup (M + 1)} (hx : toPerm x (Fin.last M) = Fin.last M) :
    doubleLast M x⁻¹ = (doubleLast M x)⁻¹ := by
  have := doubleLast_mul x⁻¹ hx
  rw [inv_mul_cancel, doubleLast_one] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem doubleLast_inclusion (b : BraidGroup M) :
    doubleLast M (inclusion M.le_succ b) =
      inclusion (M + 1).le_succ (inclusion M.le_succ b) := by
  obtain ⟨w, rfl⟩ := ofWord_surjective b
  have h : ∀ N (hN : M ≤ N), ofWord (shiftWord 0 (show 0 + M ≤ N by omega) w) =
      inclusion hN (ofWord w) :=
    fun N hN => ofWord_map_inclusion hN w (fun i => ⟨0 + i, by omega⟩) fun i => Nat.zero_add _
  rw [← h, doubleLast_ofWord, SlicedTangle.bundleWord_shiftWord, h (M + 2) (by omega),
    h (M + 1) M.le_succ, inclusion_inclusion]

/-- What is left of the double when the braid with a straight strand added is undone. -/
def doublingExcess (M : ℕ) (x : BraidGroup (M + 1)) : BraidGroup (M + 2) :=
  doubleLast M x * (inclusion (M + 1).le_succ x)⁻¹

/-- The excess of a pure braid is pure. -/
theorem toPerm_doublingExcess {x : BraidGroup (M + 1)} (hx : toPerm x = 1) :
    toPerm (doublingExcess M x) = 1 := by
  obtain ⟨w, rfl⟩ := ofWord_surjective x
  rw [doublingExcess, doubleLast_ofWord, map_mul, map_inv,
    MonoidHom.mem_ker.1 (inclusion_mem_pure _ (MonoidHom.mem_ker.2 hx)), inv_one, mul_one]
  exact MonoidHom.mem_ker.1
    (SlicedTangle.cableWord_mem_pure _ _ (MonoidHom.mem_ker.2 hx))

theorem doublingExcess_inclusion (b : BraidGroup M) :
    doublingExcess M (inclusion M.le_succ b) = 1 := by
  rw [doublingExcess, doubleLast_inclusion, mul_inv_cancel]

theorem doublingExcess_mul (x : BraidGroup (M + 1)) {y : BraidGroup (M + 1)}
    (hy : toPerm y (Fin.last M) = Fin.last M) :
    doublingExcess M (x * y) = doublingExcess M x *
      (inclusion (M + 1).le_succ x * doublingExcess M y * (inclusion (M + 1).le_succ x)⁻¹) := by
  simp only [doublingExcess, doubleLast_mul x hy, map_mul]
  group

theorem doublingExcess_inv {x : BraidGroup (M + 1)} (hx : toPerm x (Fin.last M) = Fin.last M) :
    doublingExcess M x⁻¹ = (inclusion (M + 1).le_succ x)⁻¹ * (doublingExcess M x)⁻¹ *
      inclusion (M + 1).le_succ x := by
  simp only [doublingExcess, doubleLast_inv hx, map_inv]
  group

end BraidGroup

end Canon
