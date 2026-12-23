/-
The octagon subdivision computed on lists of numbers.
-/
import Canon.Lemmas.NormalSurfaces.Decide.CrushList
import Canon.Lemmas.NormalSurfaces.OctagonSubdivision.Gluing

/-!
# The octagon subdivision on lists

The list of the gluing with one tetrahedron cut into eight is computed from the list of the
gluing, the number of the tetrahedron and a number that stands for a renaming of its corners:
a face among the eight reads a fixed table, and every other face reads the old list.

## Main definitions and results

* `NormalSurfaces.cornerPerm`: the renaming that a number stands for, with
  `NormalSurfaces.exists_cornerPerm_eq`.
* `NormalSurfaces.subdivideList`: the computed list, with `NormalSurfaces.subdivideList_eq`.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface Equiv

namespace NormalSurfaces

/-- The renaming of the corners that a number stands for: three exchanges, read off the number in
mixed radix. -/
def cornerPerm (p : ℕ) : Perm (Fin 4) :=
  swap 0 ⟨p % 4, Nat.mod_lt _ (by norm_num)⟩ * swap 1 ⟨1 + p / 4 % 3, by omega⟩ *
    swap 2 ⟨2 + p / 12 % 2, by omega⟩

/-- Every renaming has a number. -/
theorem exists_cornerPerm_eq (σ : Perm (Fin 4)) : ∃ p < 24, cornerPerm p = σ := by
  revert σ
  decide +kernel

/-- The renaming that a number stands for, on numbers. -/
def cornerNat (p u : ℕ) : ℕ :=
  swapNat 0 (p % 4) (swapNat 1 (1 + p / 4 % 3) (swapNat 2 (2 + p / 12 % 2) u))

/-- The inverse of the renaming that a number stands for, on numbers. -/
def cornerInvNat (p u : ℕ) : ℕ :=
  swapNat 2 (2 + p / 12 % 2) (swapNat 1 (1 + p / 4 % 3) (swapNat 0 (p % 4) u))

/-- The renaming is computed correctly on numbers. -/
theorem cornerNat_eq (p : ℕ) (u : Fin 4) : cornerNat p u = (cornerPerm p u).val := by
  simp only [cornerPerm, Perm.mul_apply, ← swapNat_eq]
  rfl

/-- The inverse of the renaming is computed correctly on numbers. -/
theorem cornerInvNat_eq (p : ℕ) (u : Fin 4) : cornerInvNat p u = ((cornerPerm p)⁻¹ u).val := by
  simp only [cornerPerm, mul_inv_rev, swap_inv, Perm.mul_apply, ← swapNat_eq]
  rfl

/-- The number of the tetrahedron `k` of the eight. -/
def cellNat (n t k : ℕ) : ℕ := bif k == 0 then t else n + (k - 1)

/-- Which of the eight a tetrahedron of the subdivision is, if it is one. -/
def cellAt (n t T : ℕ) : ℕ := bif T == t then 0 else T + 1 - n

/-- The face across a face of the eight: zero at a face of the old tetrahedron, else one more
than four times the tetrahedron plus the face. -/
def neighbourNat (k a : ℕ) : ℕ :=
  [28, 20, 8, 0, 31, 23, 0, 3, 14, 0, 22, 18, 0, 9, 29, 25,
    26, 12, 24, 2, 30, 11, 6, 19, 16, 17, 32, 1, 15, 21, 5, 27].getD (4 * k + a) 0

/-- The numbers of a face among the eight that is glued to another one. -/
def innerEntry (n t a v : ℕ) : List ℕ :=
  1 :: cellNat n t ((v - 1) / 4) :: (v - 1) % 4 ::
    (List.range 4).map fun u => swapNat a ((v - 1) % 4) u

/-- A corner of the tetrahedron `T` in the new labels. -/
def frameNat (t p T u : ℕ) : ℕ := bif T == t then cornerInvNat p u else u

/-- A corner of the tetrahedron `T` in the old labels. -/
def unframeNat (t p T u : ℕ) : ℕ := bif T == t then cornerNat p u else u

/-- The numbers of the face of the subdivision that comes from the face `a` of the
tetrahedron `T`. -/
def outerEntry (c : List ℕ) (t p T a : ℕ) : List ℕ :=
  1 :: (bif partnerAt c T a == t then cellNat c.headI t (3 - cornerInvNat p (partnerFaceAt c T a))
      else partnerAt c T a) ::
    frameNat t p (partnerAt c T a) (partnerFaceAt c T a) ::
    (List.range 4).map fun u => frameNat t p (partnerAt c T a) (imageAt c T a (unframeNat t p T u))

/-- The numbers of a face of the subdivision. -/
def subdivideEntry (c : List ℕ) (t p T a : ℕ) : List ℕ :=
  bif T == t || decide (c.headI ≤ T) then
    bif neighbourNat (cellAt c.headI t T) a == 0 then outerEntry c t p t (cornerNat p a)
    else innerEntry c.headI t a (neighbourNat (cellAt c.headI t T) a)
  else outerEntry c t p T a

/-- The list of the subdivided gluing. -/
def subdivideList (c : List ℕ) (t p : ℕ) : List ℕ :=
  (c.headI + 7) :: (List.range (c.headI + 7)).flatMap fun T =>
    (List.range 4).flatMap fun a => subdivideEntry c t p T a

/-! ### Correctness -/

/-- The table is that of the patch. -/
theorem neighbourNat_eq : ∀ (k : Fin 8) (a : Fin 4),
    neighbourNat k a =
      (octagonNeighbour k a).elim 0 fun q => 4 * q.1.val + q.2.val + 1 := by
  decide +kernel

/-- A face of the eight with nothing across is at a port. -/
theorem octagonPortCell_of_eq_none : ∀ (k : Fin 8) (a : Fin 4),
    octagonNeighbour k a = none → octagonPortCell a = k ∧ (octagonPortCell a).val = 3 - a.val := by
  decide +kernel

/-- The port cells are numbered backwards. -/
theorem octagonPortCell_val : ∀ a : Fin 4, (octagonPortCell a).val = 3 - a.val := by decide

/-- Four values read off a function of a corner. -/
theorem map_range_four (f : ℕ → ℕ) : (List.range 4).map f = List.ofFn fun u : Fin 4 => f u := by
  simp [List.range, List.range.loop, List.ofFn_succ]

variable {n : ℕ} (g : TetrahedralGluing (Fin n)) (t₀ : Fin n) (p : ℕ)

/-- The number of one of the eight. -/
theorem cellNat_eq (k : Fin 8) : cellNat n t₀ k = (octagonCellIndex t₀ k).val := by
  by_cases h : k = 0
  · simp [h, cellNat, octagonCellIndex]
  · have hk : k.val ≠ 0 := fun e => h (Fin.ext e)
    simp [h, cellNat, octagonCellIndex, beq_eq_false_iff_ne.2 hk]

/-- The frame is computed correctly on numbers. -/
theorem frameNat_eq (T : Fin n) (u : Fin 4) :
    frameNat t₀ p T u = (octagonFrame t₀ (cornerPerm p) T u).val := by
  by_cases h : T = t₀
  · simp [frameNat, octagonFrame, h, cornerInvNat_eq]
  · simp [frameNat, octagonFrame, h, beq_eq_false_iff_ne.2 (Fin.val_ne_of_ne h)]

/-- The inverse frame is computed correctly on numbers. -/
theorem unframeNat_eq (T : Fin n) (u : Fin 4) :
    unframeNat t₀ p T u = ((octagonFrame t₀ (cornerPerm p) T)⁻¹ u).val := by
  by_cases h : T = t₀
  · simp [unframeNat, octagonFrame, h, cornerNat_eq]
  · simp [unframeNat, octagonFrame, h, beq_eq_false_iff_ne.2 (Fin.val_ne_of_ne h)]

/-- The numbers of a face that comes from an old one. -/
theorem outerEntry_eq (f : Fin n × Fin 4) :
    outerEntry g.numberList t₀ p f.1 f.2 =
      PartialGluing.faceEntry ((octagonSubdivision g t₀ (cornerPerm p)).toPartialGluing.pairing
        (octagonFace t₀ (cornerPerm p) f)) := by
  obtain ⟨h₁, h₂⟩ := octagonSubdivision_outer g t₀ (cornerPerm p) f
  simp only [TetrahedralGluing.toPartialGluing, h₁, h₂, PartialGluing.faceEntry, outerEntry,
    g.partnerAt_numberList, g.partnerFaceAt_numberList, g.headI_numberList, Prod.mk.eta,
    map_range_four, frameNat_eq, unframeNat_eq, g.imageAt_numberList, Perm.mul_apply,
    List.cons.injEq, true_and, and_true]
  by_cases h : (g.partner f).1 = t₀
  · simp [h, octagonFace, octagonFrame, cornerInvNat_eq, ← cellNat_eq, octagonPortCell_val]
  · simp [h, octagonFace, octagonFrame, beq_eq_false_iff_ne.2 (Fin.val_ne_of_ne h)]

/-- The numbers of a face among the eight. -/
theorem subdivideEntry_cellIndex (k : Fin 8) (a : Fin 4) :
    subdivideEntry g.numberList t₀ p (octagonCellIndex t₀ k).val a =
      PartialGluing.faceEntry ((octagonSubdivision g t₀ (cornerPerm p)).toPartialGluing.pairing
        (octagonCellIndex t₀ k, a)) := by
  have hcase : ((octagonCellIndex t₀ k).val == t₀.val ||
      decide (n ≤ (octagonCellIndex t₀ k).val)) = true ∧
      cellAt n t₀ (octagonCellIndex t₀ k).val = k.val := by
    have := t₀.isLt
    by_cases h : k = 0
    · simp [h, cellAt, octagonCellIndex]
    · have hk : k.val ≠ 0 := fun e => h (Fin.ext e)
      have hne : ¬ n + (k.val - 1) = t₀.val := by omega
      simp [h, cellAt, octagonCellIndex, beq_eq_false_iff_ne.2 hne]
      omega
  rw [subdivideEntry, g.headI_numberList, hcase.1, cond_true, hcase.2, neighbourNat_eq]
  rcases h : octagonNeighbour k a with _ | ⟨j, b⟩
  · obtain ⟨hk, -⟩ := octagonPortCell_of_eq_none k a h
    have := outerEntry_eq g t₀ p (t₀, cornerPerm p a)
    simp only [octagonFace, if_true, Perm.inv_def, Equiv.symm_apply_apply] at this
    rw [hk] at this
    simpa [cornerNat_eq] using this
  · obtain ⟨h₁, h₂⟩ := octagonSubdivision_inner g t₀ (cornerPerm p) h
    simp only [Option.elim_some, beq_eq_false_iff_ne.2 (Nat.succ_ne_zero _), cond_false,
      innerEntry, TetrahedralGluing.toPartialGluing, h₁, h₂, PartialGluing.faceEntry,
      map_range_four, Nat.add_sub_cancel, ← cellNat_eq,
      show (4 * j.val + b.val) / 4 = j.val by omega,
      show (4 * j.val + b.val) % 4 = b.val by omega, swapNat_eq]

/-- **Subdividing on lists gives the list of the subdivided gluing.** -/
theorem subdivideList_eq :
    subdivideList g.numberList t₀ p =
      (octagonSubdivision g t₀ (cornerPerm p)).numberList := by
  rw [subdivideList, g.headI_numberList]
  conv_rhs => rw [TetrahedralGluing.numberList]
  rw [
    show List.range (n + 7) = (List.finRange (n + 7)).map Fin.val by simp,
    List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun T _ => ?_
  rw [show List.range 4 = (List.finRange 4).map Fin.val from rfl, List.flatMap_map]
  refine List.flatMap_congr fun a _ => ?_
  revert T
  refine fun T _ => Fin.addCases (fun t => ?_) (fun k => ?_) T
  · by_cases h : t = t₀
    · subst h
      exact subdivideEntry_cellIndex g t p 0 a
    · have := outerEntry_eq g t₀ p (t, a)
      rw [octagonFace, if_neg h] at this
      rw [subdivideEntry, g.headI_numberList,
        show ((Fin.castAdd 7 t).val == t₀.val || decide (n ≤ (Fin.castAdd 7 t).val)) = false by
          simp [Fin.val_ne_of_ne h, t.isLt]]
      simpa using this
  · have := subdivideEntry_cellIndex g t₀ p k.succ a
    simpa [octagonCellIndex, Fin.succ_ne_zero] using this

end NormalSurfaces
