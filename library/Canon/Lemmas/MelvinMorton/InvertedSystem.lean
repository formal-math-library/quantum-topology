/-
The pivoted linear system of a signed braid word.

Lemma-level file: no notion of the library is defined here.
-/
import Canon.Lemmas.Matrix.CyclicBlock
import Canon.Lemmas.Matrix.MacMahonTriangular
import Canon.Lemmas.MelvinMorton.Classical

/-!
# The pivoted linear system of a signed braid word

A word of crossings `c 0, …, c (T - 1)` gives a linear system in the variables
`Fin (T + 1) × ι`, one for every slice and position.  Give every position a sign, `+` at the
base position and the sign of the crossings on its left elsewhere.  Solving the equation of an
arc at a `-` position for one of the variables below it gives a matrix that is triangular modulo
an ideal containing `t`, with the same determinant up to the product of the pivots.

## Main results

* `MelvinMorton.Signed.det_one_sub_pivotMatrix`
* `MelvinMorton.Signed.mem_or_rank_lt`
-/

open Matrix

namespace MelvinMorton

namespace Signed

variable {ι : Type*} [DecidableEq ι] {T : ℕ}

/-- The scalars at the crossings and at the cut: the entries `α`, `β`, `δ` of the matrices of
the crossings, the elements standing for their inverses and for `β / α`, `α / β`, and the
factors of the cut with elements standing for their inverses. -/
structure SliceData (R : Type*) (ι : Type*) (T : ℕ) where
  /-- the entry that keeps a unit at its strand -/
  α : Fin T → R
  /-- the entry of the position that gains units -/
  β : Fin T → R
  /-- the entry of the position that loses units -/
  δ : Fin T → R
  /-- stands for `α⁻¹` -/
  αi : Fin T → R
  /-- stands for `β⁻¹` -/
  βi : Fin T → R
  /-- stands for `δ⁻¹` -/
  δi : Fin T → R
  /-- stands for `β / α` -/
  γ : Fin T → R
  /-- stands for `α / β` -/
  γ' : Fin T → R
  /-- the factor of a position at the cut -/
  z : ι → R
  /-- stands for `z⁻¹` -/
  zi : ι → R

/-- The image of slice data under a map. -/
def SliceData.map {R S : Type*} (D : SliceData R ι T) (f : R → S) : SliceData S ι T where
  α := f ∘ D.α
  β := f ∘ D.β
  δ := f ∘ D.δ
  αi := f ∘ D.αi
  βi := f ∘ D.βi
  δi := f ∘ D.δi
  γ := f ∘ D.γ
  γ' := f ∘ D.γ'
  z := f ∘ D.z
  zi := f ∘ D.zi

/-- The signs `s` and levels `lev` of the positions fit the word `c` with base `o`: the base is
`+` and never right at a crossing, every other position is right at some crossing, the sign of
the right position is that of the crossing, and crossings go up in level from left to right. -/
structure Fits (c : Fin T → Crossing ι) (o : ι) (s : ι → Bool) (lev : ι → ℕ) : Prop where
  /-- the base position is `+` -/
  base : s o = true
  /-- the sign of the right position of a crossing is the sign of the crossing -/
  right_sign : ∀ u, s (c u).right = (c u).pos
  /-- the base position is never right at a crossing -/
  right_ne : ∀ u, (c u).right ≠ o
  /-- every other position is right at some crossing -/
  exists_right : ∀ p, p ≠ o → ∃ u, (c u).right = p
  /-- the level goes up from left to right -/
  lev_lt : ∀ u, lev (c u).left < lev (c u).right

variable {R : Type*} [CommRing R] (c : Fin T → Crossing ι) (o : ι) (s : ι → Bool)

/-- The row of the position `p` above the crossing `u`, in the variables below it. -/
def stdRow (D : SliceData R ι T) (u : Fin T) (p : ι) : Fin (T + 1) × ι → R :=
  if p = (c u).left then
    if (c u).pos then Pi.single (u.castSucc, (c u).left) (D.α u) +
      Pi.single (u.castSucc, (c u).right) (D.β u)
    else Pi.single (u.castSucc, (c u).right) (D.δ u)
  else if p = (c u).right then
    if (c u).pos then Pi.single (u.castSucc, (c u).left) (D.δ u)
    else Pi.single (u.castSucc, (c u).right) (D.α u) +
      Pi.single (u.castSucc, (c u).left) (D.β u)
  else Pi.single (u.castSucc, p) 1

/-- The solved row of a `-` position `p` below the crossing `u`. -/
def invRow (D : SliceData R ι T) (u : Fin T) (p : ι) : Fin (T + 1) × ι → R :=
  if p = (c u).left then
    if (c u).pos then Pi.single (u.succ, (c u).left) (D.αi u) +
      Pi.single (u.castSucc, (c u).right) (-D.γ u)
    else Pi.single (u.succ, (c u).right) (D.βi u) +
      Pi.single (u.castSucc, (c u).right) (-D.γ' u)
  else if p = (c u).right then
    if s (c u).left then Pi.single (u.succ, (c u).right) (D.αi u) +
      Pi.single (u.castSucc, (c u).left) (-D.γ u)
    else Pi.single (u.succ, (c u).left) (D.δi u)
  else Pi.single (u.succ, p) 1

/-- The row of the position `p` in slice `0`, in the variables of the last slice. -/
def cutRow (D : SliceData R ι T) (p : ι) : Fin (T + 1) × ι → R :=
  Pi.single (Fin.last T, p) (if p = o then 0 else D.z p)

/-- The pivoted system. -/
def pivotMatrix (D : SliceData R ι T) : Matrix (Fin (T + 1) × ι) (Fin (T + 1) × ι) R :=
  of fun f => if s f.2 then Fin.cases (cutRow o D f.2) (fun u => stdRow c D u f.2) f.1
    else Fin.lastCases (Pi.single (0, f.2) (D.zi f.2)) (fun u => invRow c s D u f.2) f.1

/-- The pivoted system commutes with ring homomorphisms. -/
theorem pivotMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (D : SliceData R ι T) :
    (pivotMatrix c o s D).map f = pivotMatrix c o s (D.map f) := by
  ext ⟨t, p⟩ g
  simp only [pivotMatrix, map_apply, of_apply]
  split_ifs with h
  · induction t using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero, cutRow, SliceData.map, Pi.single_apply, Function.comp_apply]
      split_ifs <;> simp
    | succ u =>
      simp only [Fin.cases_succ, stdRow, SliceData.map]
      split_ifs <;>
        simp only [Pi.add_apply, Pi.single_apply, Function.comp_apply, map_add] <;>
        split_ifs <;> simp
  · induction t using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last, SliceData.map, Pi.single_apply, Function.comp_apply]
      split_ifs <;> simp
    | cast u =>
      simp only [Fin.lastCases_castSucc, invRow, SliceData.map]
      split_ifs <;>
        simp only [Pi.add_apply, Pi.single_apply, Function.comp_apply, map_add] <;>
        split_ifs <;> simp

section Det

/-- The matrix of the crossing `u`: row the position above, column the position below. -/
def crossingMatrix (D : SliceData R ι T) (u : Fin T) : Matrix ι ι R :=
  of fun p q => stdRow c D u p (u.castSucc, q)

/-- The matrices of the slices: the crossings, then the cut. -/
def sliceMatrix (D : SliceData R ι T) (t : ℕ) : Matrix ι ι R :=
  if h : t < T then crossingMatrix c D ⟨t, h⟩
  else diagonal fun p => if p = o then 0 else D.z p

/-- The position whose equation is solved for a `-` position below the crossing `u`. -/
def partner (u : Fin T) : Equiv.Perm ι :=
  if (c u).pos = false ∧ s (c u).left = false then Equiv.swap (c u).left (c u).right else 1

/-- The equation that is solved for a variable. -/
def pivotPerm : Equiv.Perm (Fin (T + 1) × ι) :=
  (Equiv.prodCongrRight fun t => Fin.lastCases 1 (fun u => partner c s u) t).trans
    (Equiv.prodCongrLeft fun p => if s p then Equiv.refl _ else Equiv.addRight 1)

/-- The factor by which the solved equation is multiplied. -/
def pivotFactor (D : SliceData R ι T) (f : Fin (T + 1) × ι) : R :=
  if s f.2 then 1 else
    Fin.lastCases (-D.zi f.2) (fun u =>
      if f.2 = (c u).left then (if (c u).pos then -D.αi u else -D.βi u)
      else if f.2 = (c u).right then (if s (c u).left then -D.αi u else -D.δi u) else -1) f.1

/-- The elements standing for inverses are inverses where a pivot is taken. -/
structure Compatible (D : SliceData R ι T) : Prop where
  /-- where `α` is a pivot -/
  alpha : ∀ u, (c u).pos ≠ s (c u).left → D.α u * D.αi u = 1 ∧ D.γ u = D.β u * D.αi u
  /-- where `β` and `δ` are pivots -/
  beta : ∀ u, (c u).pos = false → s (c u).left = false →
    D.δ u * D.δi u = 1 ∧ D.β u * D.βi u = 1 ∧ D.γ' u = D.α u * D.βi u
  /-- the cut at a `-` position -/
  cut : ∀ p, s p = false → D.z p * D.zi p = 1

variable {c o s} {lev : ι → ℕ}

/-- The crossings of a fitting word whose left position is `+` or whose right is keep the
signs under `partner`. -/
theorem partner_sign (hc : Fits c o s lev) (u : Fin T) (p : ι) : s (partner c s u p) = s p := by
  unfold partner
  split_ifs with h
  · have h1 : s (c u).right = false := (hc.right_sign u).trans h.1
    rw [Equiv.swap_apply_def]
    split_ifs with e1 e2 <;> simp_all
  · rfl

/-- The value of the pivot permutation at a `+` position. -/
theorem pivotPerm_of_pos (hc : Fits c o s lev) (t : Fin (T + 1)) {p : ι} (hp : s p = true) :
    pivotPerm c s (t, p) = (t, p) := by
  induction t using Fin.lastCases with
  | last => simp [pivotPerm, hp]
  | cast u =>
    have hr : (c u).pos = false → p ≠ (c u).right := fun h e => by
      rw [e, hc.right_sign u, h] at hp; exact Bool.false_ne_true hp
    have : partner c s u p = p := by
      unfold partner
      split_ifs with h
      · refine Equiv.swap_apply_of_ne_of_ne (fun e => ?_) (hr h.1)
        rw [e, h.2] at hp
        exact Bool.false_ne_true hp
      · rfl
    simp [pivotPerm, this, hp]

/-- The value of the pivot permutation at a `-` position below a crossing. -/
theorem pivotPerm_castSucc (hc : Fits c o s lev) (u : Fin T) {p : ι} (hp : s p = false) :
    pivotPerm c s (u.castSucc, p) = (u.succ, partner c s u p) := by
  simp [pivotPerm, partner_sign hc, hp]

/-- The value of the pivot permutation at a `-` position of the last slice. -/
theorem pivotPerm_last {p : ι} (hp : s p = false) :
    pivotPerm c s (Fin.last T, p) = (0, p) := by
  simp [pivotPerm, hp]

/-- The rows of the cyclic system above a crossing. -/
theorem cyclicBlock_succ (D : SliceData R ι T) (u : Fin T) (p : ι) :
    (cyclicBlock fun t : Fin (T + 1) => sliceMatrix c o D t) (u.succ, p) = stdRow c D u p := by
  funext g
  obtain ⟨t, q⟩ := g
  simp only [cyclicBlock, of_apply]
  by_cases ht : t = u.castSucc
  · subst ht
    rw [if_pos Fin.coeSucc_eq_succ.symm]
    simp [sliceMatrix, crossingMatrix]
  · rw [if_neg]
    · simp only [stdRow]
      split_ifs <;> simp [ht]
    · intro h
      rw [← Fin.coeSucc_eq_succ] at h
      exact ht (add_right_cancel h).symm

/-- The rows of the cyclic system at the cut. -/
theorem cyclicBlock_zero (D : SliceData R ι T) (p : ι) :
    (cyclicBlock fun t : Fin (T + 1) => sliceMatrix c o D t) (0, p) = cutRow o D p := by
  funext g
  obtain ⟨t, q⟩ := g
  simp only [cyclicBlock, of_apply, cutRow, Pi.single_apply, Prod.mk.injEq]
  by_cases ht : t = Fin.last T
  · subst ht
    by_cases hq : q = p
    · simp [sliceMatrix, Fin.last_add_one, hq]
    · simp [sliceMatrix, Fin.last_add_one, hq, Ne.symm hq]
  · rw [if_neg, if_neg]
    · simp [ht]
    · intro h
      rw [← Fin.last_add_one T] at h
      exact ht (add_right_cancel h).symm

variable [Fintype ι]

omit [Fintype ι] in
/-- The pivoted system is the cyclic system with the solved equations. -/
theorem one_sub_pivotMatrix (hc : Fits c o s lev) (D : SliceData R ι T)
    (hD : Compatible c s D) :
    1 - pivotMatrix c o s D = of fun f g => pivotFactor c s D f *
      (1 - cyclicBlock fun t : Fin (T + 1) => sliceMatrix c o D t).submatrix
        (pivotPerm c s) id f g := by
  ext f g
  obtain ⟨t, p⟩ := f
  have hone : ∀ x : Fin (T + 1) × ι,
      (1 : Matrix (Fin (T + 1) × ι) (Fin (T + 1) × ι) R) x g =
        (Pi.single x (1 : R) : Fin (T + 1) × ι → R) g := fun x => by
    simp [one_apply, Pi.single_apply, eq_comm]
  have hsc : ∀ (x : Fin (T + 1) × ι) (a : R),
      (Pi.single x a : Fin (T + 1) × ι → R) g =
        a * (Pi.single x (1 : R) : Fin (T + 1) × ι → R) g := fun x a => by
    simp [Pi.single_apply]
  simp only [Matrix.sub_apply, of_apply, submatrix_apply, id_eq, pivotMatrix, pivotFactor]
  cases hp : s p
  · simp only [Bool.false_eq_true, if_false]
    induction t using Fin.lastCases with
    | last =>
      have hpo : p ≠ o := fun e => by rw [e, hc.base] at hp; exact Bool.noConfusion hp
      simp only [Fin.lastCases_last, pivotPerm_last hp, cyclicBlock_zero, cutRow, if_neg hpo,
        hone]
      rw [hsc _ (D.zi p), hsc _ (D.z p)]
      linear_combination (-((Pi.single (Fin.last T, p) (1 : R) : _ → R) g)) * hD.cut p hp
    | cast u =>
      simp only [Fin.lastCases_castSucc, pivotPerm_castSucc hc u hp, cyclicBlock_succ, hone]
      by_cases hl : p = (c u).left
      · subst hl
        cases hpos : (c u).pos
        · obtain ⟨hd, hb, hg⟩ := hD.beta u hpos hp
          have hpart : partner c s u (c u).left = (c u).right := by simp [partner, hpos, hp]
          rw [hpart]
          simp only [invRow, stdRow, if_neg (c u).ne.symm, hpos, Bool.false_eq_true, if_false,
            if_true, Pi.add_apply]
          rw [hsc _ (D.βi u), hsc _ (-D.γ' u), hsc _ (D.α u), hsc _ (D.β u), hg]
          linear_combination (-((Pi.single (u.castSucc, (c u).left) (1 : R) : _ → R) g)) * hb
        · obtain ⟨ha, hg⟩ := hD.alpha u (by simp [hpos, hp])
          have hpart : partner c s u (c u).left = (c u).left := by simp [partner, hpos]
          rw [hpart]
          simp only [invRow, stdRow, hpos, if_true, Pi.add_apply]
          rw [hsc _ (D.αi u), hsc _ (-D.γ u), hsc _ (D.α u), hsc _ (D.β u), hg]
          linear_combination (-((Pi.single (u.castSucc, (c u).left) (1 : R) : _ → R) g)) * ha
      · by_cases hr : p = (c u).right
        · subst hr
          have hpos : (c u).pos = false := (hc.right_sign u).symm.trans hp
          cases hs : s (c u).left
          · obtain ⟨hd, hb, hg⟩ := hD.beta u hpos hs
            have hpart : partner c s u (c u).right = (c u).left := by simp [partner, hpos, hs]
            rw [hpart]
            simp only [invRow, stdRow, if_neg hl, hpos, hs, Bool.false_eq_true, if_false, if_true]
            rw [hsc _ (D.δi u), hsc _ (D.δ u)]
            linear_combination (-((Pi.single (u.castSucc, (c u).right) (1 : R) : _ → R) g)) * hd
          · obtain ⟨ha, hg⟩ := hD.alpha u (by simp [hpos, hs])
            have hpart : partner c s u (c u).right = (c u).right := by simp [partner, hs]
            rw [hpart]
            simp only [invRow, stdRow, if_neg hl, hpos, hs, Bool.false_eq_true, if_false, if_true,
              Pi.add_apply]
            rw [hsc _ (D.αi u), hsc _ (-D.γ u), hsc _ (D.α u), hsc _ (D.β u), hg]
            linear_combination (-((Pi.single (u.castSucc, (c u).right) (1 : R) : _ → R) g)) * ha
        · have hpart : partner c s u p = p := by
            unfold partner
            split_ifs
            · exact Equiv.swap_apply_of_ne_of_ne hl hr
            · rfl
          rw [hpart]
          simp only [invRow, stdRow, if_neg hl, if_neg hr]
          ring
  · simp only [if_true, pivotPerm_of_pos hc t hp, one_mul]
    induction t using Fin.cases with
    | zero => rw [pivotPerm_of_pos hc 0 hp, Fin.cases_zero, cyclicBlock_zero]
    | succ u => rw [pivotPerm_of_pos hc _ hp, Fin.cases_succ, cyclicBlock_succ]

/-- **The determinant of the pivoted system.** -/
theorem det_one_sub_pivotMatrix (hc : Fits c o s lev) (D : SliceData R ι T)
    (hD : Compatible c s D) :
    det (1 - pivotMatrix c o s D) = (∏ f, pivotFactor c s D f) *
      ((Equiv.Perm.sign (pivotPerm c s) : ℤ) : R) *
        det (1 - chainProd (sliceMatrix c o D) (T + 1)) := by
  rw [one_sub_pivotMatrix hc D hD, det_mul_column, det_permute, ← mul_assoc,
    det_one_sub_cyclicBlock]

end Det

section Rank

/-- The slices at which a position hands over to a lower level. -/
def exits (p : ι) : Finset (Fin (T + 1)) :=
  if p = o then {0}
  else (Finset.univ.filter fun u => (c u).right = p).image
    fun u => if s p then u.succ else u.castSucc

/-- The number of slices to the next exit, backwards at a `+` and forwards at a `-`
position. -/
noncomputable def exitDist (t : Fin (T + 1)) (p : ι) : ℕ :=
  sInf ((fun v : Fin (T + 1) => if s p then (t - v).val else (v - t).val) '' exits c o s p)

/-- The rank of a variable before its correction at the negative crossings on its left. -/
noncomputable def baseRank (lev : ι → ℕ) (t : Fin (T + 1)) (p : ι) : ℕ :=
  lev p * (2 * T + 4) + 2 * exitDist c o s t p

/-- The rank in which the pivoted system is triangular. -/
noncomputable def rank (lev : ι → ℕ) (f : Fin (T + 1) × ι) : ℕ :=
  Fin.lastCases (baseRank c o s lev (Fin.last T) f.2) (fun u =>
    if f.2 = (c u).right ∧ (c u).pos = false then
      (if s (c u).left then baseRank c o s lev u.castSucc (c u).left
        else baseRank c o s lev u.succ (c u).left) + 1
    else baseRank c o s lev u.castSucc f.2) f.1

/-- The entries that are small modulo `J`. -/
structure Adic (D : SliceData R ι T) (J : Ideal R) : Prop where
  /-- positive crossing, left `+` -/
  pos_pos : ∀ u, (c u).pos = true → s (c u).left = true → D.β u ∈ J
  /-- positive crossing, left `-` -/
  pos_neg : ∀ u, (c u).pos = true → s (c u).left = false → D.γ u ∈ J
  /-- negative crossing, left `+` -/
  neg_pos : ∀ u, (c u).pos = false → s (c u).left = true → D.αi u ∈ J
  /-- negative crossing, left `-` -/
  neg_neg : ∀ u, (c u).pos = false → s (c u).left = false → D.βi u ∈ J

variable {c o s} {lev : ι → ℕ}

/-- Every position has an exit. -/
theorem exits_nonempty (hc : Fits c o s lev) (p : ι) : (exits c o s p).Nonempty := by
  unfold exits
  by_cases h : p = o
  · rw [if_pos h]
    exact Finset.singleton_nonempty 0
  · obtain ⟨u, hu⟩ := hc.exists_right p h
    rw [if_neg h]
    exact Finset.image_nonempty.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩

/-- The distance to the next exit is less than the number of slices. -/
theorem exitDist_le (hc : Fits c o s lev) (t : Fin (T + 1)) (p : ι) :
    exitDist c o s t p ≤ T := by
  obtain ⟨v, hv⟩ := exits_nonempty hc p
  refine le_trans (Nat.sInf_le ⟨v, hv, rfl⟩) ?_
  dsimp only
  split_ifs <;> omega

/-- One step backwards at a `+` position that is not an exit gets nearer to an exit. -/
theorem exitDist_lt_of_pos (hc : Fits c o s lev) {t t' : Fin (T + 1)} {p : ι} (hp : s p = true)
    (h : t' + 1 = t) (ht : t ∉ exits c o s p) :
    exitDist c o s t' p < exitDist c o s t p := by
  obtain ⟨v, hv, he⟩ := Nat.sInf_mem (((exits_nonempty hc p).to_set).image
    fun v : Fin (T + 1) => if s p then (t - v).val else (v - t).val)
  simp only [hp, if_true] at he
  have hle : exitDist c o s t' p ≤ (t' - v).val :=
    Nat.sInf_le ⟨v, hv, by simp [hp]⟩
  have hne : t - v ≠ 0 := fun e => ht (sub_eq_zero.mp e ▸ hv)
  have hd : t' - v = t - v - 1 := by subst h; abel
  rw [hd] at hle
  refine hle.trans_lt ?_
  change _ < sInf _
  simp only [exitDist, hp, if_true] at *
  rw [← he]
  exact Fin.lt_def.mp (Fin.sub_one_lt_iff.mpr (Fin.pos_iff_ne_zero.mpr hne))

/-- One step forwards at a `-` position that is not an exit gets nearer to an exit. -/
theorem exitDist_lt_of_neg (hc : Fits c o s lev) {t t' : Fin (T + 1)} {p : ι} (hp : s p = false)
    (h : t + 1 = t') (ht : t ∉ exits c o s p) :
    exitDist c o s t' p < exitDist c o s t p := by
  obtain ⟨v, hv, he⟩ := Nat.sInf_mem (((exits_nonempty hc p).to_set).image
    fun v : Fin (T + 1) => if s p then (t - v).val else (v - t).val)
  simp only [hp, Bool.false_eq_true, if_false] at he
  have hle : exitDist c o s t' p ≤ (v - t').val :=
    Nat.sInf_le ⟨v, hv, by simp [hp]⟩
  have hne : v - t ≠ 0 := fun e => ht (sub_eq_zero.mp e ▸ hv)
  have hd : v - t' = v - t - 1 := by subst h; abel
  rw [hd] at hle
  refine hle.trans_lt ?_
  simp only [exitDist, hp, Bool.false_eq_true, if_false] at *
  rw [← he]
  exact Fin.lt_def.mp (Fin.sub_one_lt_iff.mpr (Fin.pos_iff_ne_zero.mpr hne))

/-- The rank never exceeds the uncorrected rank. -/
theorem rank_le (hc : Fits c o s lev) (t : Fin (T + 1)) (p : ι) :
    rank c o s lev (t, p) ≤ baseRank c o s lev t p := by
  induction t using Fin.lastCases with
  | last => simp [rank]
  | cast u =>
    simp only [rank, Fin.lastCases_castSucc]
    split_ifs with h h1
    · rw [h.1]
      have := hc.lev_lt u
      have := exitDist_le hc u.castSucc (c u).left
      simp only [baseRank]
      nlinarith
    · rw [h.1]
      have := hc.lev_lt u
      have := exitDist_le hc u.succ (c u).left
      simp only [baseRank]
      nlinarith
    · exact le_rfl

/-- The rank is bounded. -/
theorem rank_le_of_lev_le (hc : Fits c o s lev) {L : ℕ} (hL : ∀ p, lev p ≤ L)
    (f : Fin (T + 1) × ι) : rank c o s lev f ≤ (L + 1) * (2 * T + 4) := by
  refine (rank_le hc f.1 f.2).trans ?_
  have := exitDist_le hc f.1 f.2
  have := hL f.2
  simp only [baseRank]
  nlinarith

/-- The rank of a `+` variable. -/
theorem rank_of_pos (hc : Fits c o s lev) (t : Fin (T + 1)) {p : ι} (hp : s p = true) :
    rank c o s lev (t, p) = baseRank c o s lev t p := by
  induction t using Fin.lastCases with
  | last => simp [rank]
  | cast u =>
    simp only [rank, Fin.lastCases_castSucc]
    rw [if_neg]
    rintro ⟨e, h⟩
    rw [e, hc.right_sign u, h] at hp
    exact Bool.false_ne_true hp

/-- A lower level gives a lower uncorrected rank. -/
theorem baseRank_lt_of_lev_lt (hc : Fits c o s lev) (t t' : Fin (T + 1))
    {p q : ι} (h : lev q < lev p) :
    baseRank c o s lev t' q < baseRank c o s lev t p := by
  have := exitDist_le hc t' q
  simp only [baseRank]
  nlinarith

/-- A slice above a crossing is an exit only for the right position of a positive one. -/
theorem succ_notMem_exits (u : Fin T) {p : ι} (hp : s p = true)
    (hr : p ≠ (c u).right) : u.succ ∉ exits c o s p := by
  unfold exits
  by_cases h : p = o
  · simp [h, Fin.succ_ne_zero]
  · rw [if_neg h]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hp, if_true]
    rintro ⟨v, hv, e⟩
    exact hr (Fin.succ_injective _ e ▸ hv.symm)

/-- A slice below a crossing is an exit only for the right position of a negative one. -/
theorem castSucc_notMem_exits (hc : Fits c o s lev) (u : Fin T) {p : ι} (hp : s p = false)
    (hr : p ≠ (c u).right) : u.castSucc ∉ exits c o s p := by
  unfold exits
  by_cases h : p = o
  · rw [h, hc.base] at hp
    exact Bool.noConfusion hp
  · rw [if_neg h]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hp,
      Bool.false_eq_true, if_false]
    rintro ⟨v, hv, e⟩
    exact hr (Fin.castSucc_injective _ e ▸ hv.symm)

/-- An entry of a row with one possible entry. -/
theorem single_mem_or_lt {J : Ideal R} {x : Fin (T + 1) × ι} {a : R}
    {g : Fin (T + 1) × ι} {r : ℕ} (f : Fin (T + 1) × ι → ℕ) (h : a ∈ J ∨ f x < r) :
    (Pi.single x a : Fin (T + 1) × ι → R) g ∈ J ∨ f g < r := by
  by_cases e : g = x
  · subst e
    simpa using h
  · exact Or.inl (by simp [e])

/-- An entry of a row with two possible entries. -/
theorem add_single_mem_or_lt {J : Ideal R} {x y : Fin (T + 1) × ι} {a b : R}
    {g : Fin (T + 1) × ι} {r : ℕ} (f : Fin (T + 1) × ι → ℕ) (h : a ∈ J ∨ f x < r)
    (h' : b ∈ J ∨ f y < r) :
    (Pi.single x a + Pi.single y b : Fin (T + 1) × ι → R) g ∈ J ∨ f g < r := by
  rcases single_mem_or_lt f (g := g) h with h1 | h1
  · rcases single_mem_or_lt f (g := g) h' with h2 | h2
    · exact Or.inl (J.add_mem h1 h2)
    · exact Or.inr h2
  · exact Or.inr h1

/-- **Triangularity.** Outside `J` the pivoted system strictly lowers the rank. -/
theorem mem_or_rank_lt (hc : Fits c o s lev) (D : SliceData R ι T) {J : Ideal R}
    (hJ : Adic c s D J) (f g : Fin (T + 1) × ι) :
    pivotMatrix c o s D f g ∈ J ∨ rank c o s lev g < rank c o s lev f := by
  obtain ⟨t, p⟩ := f
  simp only [pivotMatrix, of_apply]
  cases hp : s p
  · simp only [Bool.false_eq_true, if_false]
    induction t using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      refine single_mem_or_lt _ (Or.inr ?_)
      have hpo : p ≠ o := fun e => by rw [e, hc.base] at hp; exact Bool.noConfusion hp
      have hmem : Fin.last T ∉ exits c o s p := by
        simp [exits, hpo, hp, Fin.castSucc_ne_last]
      have := exitDist_lt_of_neg hc hp (Fin.last_add_one T) hmem
      have := rank_le hc (0 : Fin (T + 1)) p
      simp only [rank, Fin.lastCases_last, baseRank] at *
      omega
    | cast u =>
      simp only [Fin.lastCases_castSucc, invRow]
      by_cases hl : p = (c u).left
      · subst hl
        have hlt := exitDist_lt_of_neg hc hp Fin.coeSucc_eq_succ
          (castSucc_notMem_exits hc u hp (c u).ne)
        have hr1 := rank_le hc u.succ (c u).left
        have hf : rank c o s lev (u.castSucc, (c u).left) =
            baseRank c o s lev u.castSucc (c u).left := by
          simp [rank, (c u).ne]
        cases hpos : (c u).pos
        · simp only [if_true, Bool.false_eq_true, if_false]
          refine add_single_mem_or_lt _ (Or.inl (hJ.neg_neg u hpos hp)) (Or.inr ?_)
          rw [hf]
          simp only [rank, Fin.lastCases_castSucc, hpos, hp, and_self, if_true,
            Bool.false_eq_true, if_false, baseRank] at *
          omega
        · simp only [if_true]
          refine add_single_mem_or_lt _ (Or.inr ?_)
            (Or.inl (J.neg_mem (hJ.pos_neg u hpos hp)))
          rw [hf]
          simp only [baseRank] at *
          omega
      · by_cases hr : p = (c u).right
        · subst hr
          have hpos : (c u).pos = false := (hc.right_sign u).symm.trans hp
          simp only [if_neg hl, if_true]
          cases hs : s (c u).left
          · simp only [Bool.false_eq_true, if_false]
            refine single_mem_or_lt _ (Or.inr ?_)
            have := rank_le hc u.succ (c u).left
            simp only [rank, Fin.lastCases_castSucc, hpos, hs, and_self, if_true,
              Bool.false_eq_true, if_false] at *
            omega
          · simp only [if_true]
            refine add_single_mem_or_lt _ (Or.inl (hJ.neg_pos u hpos hs)) (Or.inr ?_)
            rw [rank_of_pos hc _ hs]
            simp [rank, hpos, hs]
        · simp only [if_neg hl, if_neg hr]
          refine single_mem_or_lt _ (Or.inr ?_)
          have := exitDist_lt_of_neg hc hp Fin.coeSucc_eq_succ (castSucc_notMem_exits hc u hp hr)
          have := rank_le hc u.succ p
          simp only [rank, Fin.lastCases_castSucc, hr, false_and, if_false, baseRank] at *
          omega
  · simp only [if_true]
    rw [rank_of_pos hc t hp]
    induction t using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero, cutRow]
      by_cases hpo : p = o
      · exact Or.inl (by simp [hpo])
      · refine single_mem_or_lt _ (Or.inr ?_)
        have hmem : (0 : Fin (T + 1)) ∉ exits c o s p := by
          simp [exits, hpo, hp, Fin.succ_ne_zero]
        have := exitDist_lt_of_pos hc hp (Fin.last_add_one T) hmem
        have := rank_le hc (Fin.last T) p
        simp only [baseRank] at *
        omega
    | succ u =>
      simp only [Fin.cases_succ, stdRow]
      by_cases hl : p = (c u).left
      · subst hl
        have hlt := exitDist_lt_of_pos hc hp Fin.coeSucc_eq_succ
          (succ_notMem_exits u hp (c u).ne)
        cases hpos : (c u).pos
        · simp only [if_true, Bool.false_eq_true, if_false]
          refine single_mem_or_lt _ (Or.inr ?_)
          simp only [rank, Fin.lastCases_castSucc, hpos, hp, and_self, if_true, baseRank] at *
          omega
        · simp only [if_true]
          refine add_single_mem_or_lt _ (Or.inr ?_) (Or.inl (hJ.pos_pos u hpos hp))
          rw [rank_of_pos hc _ hp]
          simp only [baseRank] at *
          omega
      · by_cases hr : p = (c u).right
        · subst hr
          have hpos : (c u).pos = true := (hc.right_sign u).symm.trans hp
          simp only [if_neg hl, hpos, if_true]
          exact single_mem_or_lt _ (Or.inr ((rank_le hc _ _).trans_lt
            (baseRank_lt_of_lev_lt hc _ _ (hc.lev_lt u))))
        · simp only [if_neg hl, if_neg hr]
          refine single_mem_or_lt _ (Or.inr ?_)
          have := exitDist_lt_of_pos hc hp Fin.coeSucc_eq_succ (succ_notMem_exits u hp hr)
          have := rank_le hc u.castSucc p
          simp only [baseRank] at *
          omega

end Rank

end Signed

end MelvinMorton
