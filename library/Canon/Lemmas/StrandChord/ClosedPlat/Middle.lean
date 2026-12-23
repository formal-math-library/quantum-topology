/-
The image of a braid word read on the first strands, and the nested associators of a plat.
-/
import Canon.Lemmas.StrandChord.ClosedPlat.SlideBraid
import Canon.Lemmas.StrandChord.SlicedPlat.Reduction
import Canon.Lemmas.Braid.Perm

/-!
# The parts of a nested plat

* `StrandChord.ClosedPlat.firstPlaces`: the first `n` of `N` places, each over itself.
* `StrandChord.ClosedPlat.left_braidRep_letterBraid_first`: the image of a word read on the first
  strands.
* `StrandChord.ClosedPlat.nestImage`: the product of the permutations and associators that
  remain of the nesting of the first pairs under a closing map.
* `StrandChord.ClosedPlat.nestFactor`, `StrandChord.ClosedPlat.nestImage_eq`: the associators
  `Φ^{A,a,d}` of the pairs, `A` the ascending strands of the pairs before, and the permutation to
  the nested position.
-/

namespace StrandChord

namespace ClosedPlat

open CompletedChordAlgebra SemidirectProduct Braid BraidGroup SlicedPlat

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
  (h : IsAssociator R Φ)

section First

/-- The first `n` of `N` places, each over itself; the other places lie over no strand. -/
def firstPlaces (N n : ℕ) : Fin N → Option (Fin n) := fun c =>
  if hc : c.val < n then some ⟨c.val, hc⟩ else none

variable {N n : ℕ}

/-- The first places match the transposition of two neighbours. -/
theorem firstPlaces_sw (i : Fin (n - 1)) (hN : n ≤ N) (c : Fin N) :
    firstPlaces N n ((sw N i.val).symm c) =
      (firstPlaces N n c).map (adjSwap n i).symm := by
  have hi := i.isLt
  have hs := sw_apply (N := N) (i := i.val) (by omega) c
  rw [sw_symm]
  unfold firstPlaces
  by_cases hc : c.val < n
  · rw [dif_pos hc, dif_pos (by rw [hs]; split_ifs <;> omega), Option.map_some]
    refine congrArg some (Fin.ext ?_)
    rw [BraidRep.adjSwap_symm_apply]
    exact hs
  · rw [dif_neg hc, dif_neg (by rw [hs]; split_ifs <;> omega), Option.map_none]

/-- The image of a letter read on the first strands. -/
theorem left_braidRep_letterBraid_first (i : Fin (n - 1)) (hN : n ≤ N) :
    (braidRep h N (letterBraid N i.val)).left =
      pullU R (firstPlaces N n) (braidRep h n (BraidGroup.σ i)).left := by
  have hi := i.isLt
  have hs : ∀ c, firstPlaces N n ((adjSwap N ⟨i.val, by omega⟩).symm c) =
      (firstPlaces N n c).map (adjSwap n i).symm := by
    have := firstPlaces_sw (N := N) i hN
    unfold sw at this
    rwa [dif_pos (show i.val < N - 1 by omega)] at this
  have hcab : ∀ c, (firstPlaces N n c).bind (BraidRep.cab n i.val) = BraidRep.cab N i.val c := by
    intro c
    unfold firstPlaces BraidRep.cab
    split_ifs <;> first | omega | simp [*]
  have hpair : ∀ c, (firstPlaces N n c).bind (BraidRep.pair n i.val) =
      BraidRep.pair N i.val c := by
    intro c
    unfold firstPlaces BraidRep.pair
    split_ifs <;> first | omega | simp [*]
  rw [braidRep_letterBraid h (show i.val + 1 < N by omega)]
  show _ = pullU R _ (braidRepOfPair h.isBraidingPair n (BraidGroup.σ i)).left
  rw [braidRepOfPair_σ]
  unfold BraidRep.gen
  simp only [mul_left, mul_right, left_inl, right_inl, left_inr, right_inr, inv_left, inv_right,
    map_one, one_mul, mul_one, map_mul, map_inv, MulAut.one_apply, inv_one]
  rw [pullU_pullU_eq R _ _ _ hcab, pullU_pullU_eq R _ _ _ hpair,
    ← permAut_pullU_of_comp (firstPlaces N n) _ (adjSwap n i) hs, pullU_pullU_eq R _ _ _ hcab]

/-- The elements on `N` strands that are an element on `n` strands read on the first places. -/
theorem exists_first (hN : n ≤ N) (v : List (Fin (n - 1) × Bool)) :
    (braidRep h N (BraidGroup.mk N (FreeGroup.mk (firstWord N v)))).left =
        pullU R (firstPlaces N n) (braidRep h n (BraidGroup.mk n (FreeGroup.mk v))).left ∧
      ∀ c, firstPlaces N n
          ((braidRep h N (BraidGroup.mk N (FreeGroup.mk (firstWord N v)))).right.symm c) =
        (firstPlaces N n c).map (braidRep h n (BraidGroup.mk n (FreeGroup.mk v))).right.symm := by
  induction v with
  | nil =>
    simp only [firstWord, List.flatMap_nil, mk_nil, map_one, one_left, one_right]
    refine ⟨trivial, fun c => ?_⟩
    show firstPlaces N n c = Option.map id (firstPlaces N n c)
    rw [Option.map_id]
    rfl
  | cons a v ih =>
    obtain ⟨i, b⟩ := a
    have hcons : BraidGroup.mk n (FreeGroup.mk ((i, b) :: v)) =
        (if b then BraidGroup.σ i else (BraidGroup.σ i)⁻¹) *
          BraidGroup.mk n (FreeGroup.mk v) := by
      rw [show (i, b) :: v = [(i, b)] ++ v from rfl, mk_append]
      congr 1
      have : [(i, b)] = letterWord n i.val b := by
        unfold letterWord
        rw [dif_pos i.isLt]
      rw [this, mk_letterWord]
      unfold letterBraid
      rw [dif_pos i.isLt]
    have hone : (braidRep h N (if b then letterBraid N i.val else (letterBraid N i.val)⁻¹)).left =
          pullU R (firstPlaces N n)
            (braidRep h n (if b then BraidGroup.σ i else (BraidGroup.σ i)⁻¹)).left ∧
        ∀ c, firstPlaces N n ((braidRep h N
            (if b then letterBraid N i.val else (letterBraid N i.val)⁻¹)).right.symm c) =
          (firstPlaces N n c).map
            (braidRep h n (if b then BraidGroup.σ i else (BraidGroup.σ i)⁻¹)).right.symm := by
      have hr : (braidRep h n (BraidGroup.σ i)).right = adjSwap n i := by
        rw [show (braidRep h n (BraidGroup.σ i)).right = toPerm n (BraidGroup.σ i) from
          right_braidRepOfPair h.isBraidingPair n _, toPerm_σ]
      have hperm := firstPlaces_sw (N := N) i hN
      cases b
      · simp only [Bool.false_eq_true, if_false, map_inv, inv_left, inv_right,
          right_braidRep_letterBraid, hr]
        have hinv : ∀ c, firstPlaces N n ((sw N i.val)⁻¹.symm c) =
            (firstPlaces N n c).map (adjSwap n i)⁻¹.symm := by
          intro c
          have e1 : ((sw N i.val)⁻¹).symm c = (sw N i.val).symm c := by
            rw [Equiv.Perm.inv_def, Equiv.symm_symm, sw_symm]
          have e2 : ((adjSwap n i)⁻¹).symm = (adjSwap n i).symm := by
            rw [Equiv.Perm.inv_def, Equiv.symm_symm, adjSwap, Equiv.symm_swap]
          rw [e1, e2]
          exact hperm c
        refine ⟨?_, hinv⟩
        rw [left_braidRep_letterBraid_first h i hN, ← map_inv (permAut R (Fin N)),
          ← map_inv (permAut R (Fin n)),
          permAut_pullU_of_comp (firstPlaces N n) _ _ hinv]
      · simp only [if_true, right_braidRep_letterBraid, hr]
        exact ⟨left_braidRep_letterBraid_first h i hN, hperm⟩
    rw [mk_firstWord_cons, hcons]
    simp only [map_mul, mul_left, mul_right]
    refine ⟨?_, fun c => ?_⟩
    · rw [hone.1, ih.1, permAut_pullU_of_comp (firstPlaces N n) _ _ hone.2]
    · show firstPlaces N n (Equiv.symm _ (Equiv.symm _ c)) = _
      rw [ih.2, hone.2]
      cases firstPlaces N n c <;> rfl

end First

section Nest

variable (N : ℕ)

/-- The permutations and associators that remain of the nesting of the first `p` pairs. -/
noncomputable def nestImage : ℕ → Strands R N
  | 0 => 1
  | p + 1 => nestImage p * (inr (slidePerm N p p) * inl (assoc h N p))

/-- The strands of `Φ` under the associator of the pair `p` in a nested plat: the ascending strands
of the pairs before, the ascending and the descending strand of the pair. -/
def nestStrands (p : ℕ) : Fin N → Option (Fin 3) := fun c =>
  if c.val % 2 = 0 then
    if c.val < 2 * p then some 0 else if c.val = 2 * p then some 1 else none
  else if c.val = 2 * p + 1 then some 2 else none

/-- The product of the associators of the first `p` pairs of a nested plat. -/
noncomputable def nestFactor : ℕ → (CompletedChordAlgebra R (Fin N))ˣ
  | 0 => 1
  | p + 1 => nestFactor p * pullU R (nestStrands N p) h.unit

/-- The permutation to the nested position of the first `p` pairs. -/
noncomputable def nestPerm : ℕ → Equiv.Perm (Fin N)
  | 0 => 1
  | p + 1 => nestPerm p * slidePerm N p p

variable {N}

/-- The values of the permutation of a slide. -/
theorem slidePerm_val (i k : ℕ) (hk : i + k + 1 < N) (c : Fin N) :
    (slidePerm N i k c).val =
      if c.val < i ∨ i + k + 2 ≤ c.val then c.val else if c.val = i then i + k
        else if c.val = i + 1 then i + k + 1 else c.val - 2 := by
  induction k generalizing i c with
  | zero =>
    show c.val = _
    split_ifs <;> omega
  | succ k ih =>
    show (slidePerm N (i + 1) k (sw N i (sw N (i + 1) c))).val = _
    rw [ih (i + 1) (by omega), sw_apply (by omega), sw_apply (by omega)]
    split_ifs <;> omega

/-- The nested position: the ascending strands first, the descending ones after them in reversed
order. -/
theorem nestPerm_val {p : ℕ} (hp : 2 * p ≤ N) (c : Fin N) :
    (nestPerm N p c).val =
      if c.val < p then 2 * c.val else if c.val < 2 * p then 4 * p - 2 * c.val - 1
        else c.val := by
  induction p generalizing c with
  | zero =>
    show c.val = _
    simp
  | succ p ih =>
    show (nestPerm N p (slidePerm N p p c)).val = _
    rw [ih (by omega), slidePerm_val p p (by omega)]
    split_ifs <;> omega

/-- The nested associators, with the permutation below them. -/
theorem nestImage_eq {p : ℕ} (hp : 2 * p ≤ N) :
    nestImage h N p = inl (nestFactor h N p) * inr (nestPerm N p) := by
  induction p with
  | zero => simp [nestImage, nestFactor, nestPerm]
  | succ p ih =>
    have key : permAut R (Fin N) (nestPerm N (p + 1)) (assoc h N p) =
        pullU R (nestStrands N p) h.unit := by
      refine permAut_pullU_eq R _ _ _ (fun a => ?_) _
      set e := (nestPerm N (p + 1)).symm a with he
      have hv : a.val = (nestPerm N (p + 1) e).val := by rw [he, Equiv.apply_symm_apply]
      rw [nestPerm_val hp] at hv
      unfold BraidRep.cab nestStrands
      split_ifs at hv ⊢ <;> first | rfl | omega
    rw [nestImage, ih (by omega), nestFactor, map_mul, ← key]
    show _ = inl (nestFactor h N p) * inl (permAut R (Fin N) (nestPerm N p * slidePerm N p p) _) *
      inr (nestPerm N p * slidePerm N p p)
    rw [mul_assoc (inl (nestFactor h N p)), mul_assoc (inl (nestFactor h N p)), ← inr_mul_inl,
      map_mul (inr : Equiv.Perm (Fin N) →* Strands R N)]
    simp only [mul_assoc]

/-- The permutations of the nesting and of what remains of it agree. -/
theorem right_nestImage (p : ℕ) :
    (nestImage h N p).right = (braidRep h N (nestBraid N p)).right := by
  induction p with
  | zero => simp [nestImage, nestBraid]
  | succ p ih =>
    simp only [nestImage, nestBraid, map_mul, mul_right, right_inr, right_inl, mul_one, ih,
      right_braidRep_slideBraid]

end Nest

end ClosedPlat

end StrandChord
