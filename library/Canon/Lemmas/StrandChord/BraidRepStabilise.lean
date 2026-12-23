/-
The braid group representation of an associator and the addition of a last strand.
-/
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.Braid.PureStabilisation

/-!
# The braid group representation of an associator: adding a strand

The representation `StrandChord.braidRepOfPair` of the braid group on `n` strands is compatible
with the addition of a straight last strand: the image of a braid of `B_n` read in `B_{n+1}` is
the image of the braid with a last strand without end points added
(`StrandChord.left_braidRepOfPair_inclSucc`).
-/

namespace StrandChord

open CompletedChordAlgebra SemidirectProduct Braid BraidGroup

namespace BraidRep

/-- The first `n` of `n + 1` strands lie over themselves, and no strand lies under the last
one. -/
def addLast (n : ℕ) : Fin (n + 1) → Option (Fin n) := fun c =>
  if h : c.val < n then some ⟨c.val, h⟩ else none

/-- Each of the first `n` strands lies over itself. -/
theorem addLast_castSucc (n : ℕ) (k : Fin n) : addLast n k.castSucc = some k := by
  unfold addLast
  rw [dif_pos (by simp)]
  rfl

/-- The last strand lies over no strand. -/
theorem addLast_last (n : ℕ) : addLast n (Fin.last n) = none := by
  unfold addLast
  rw [dif_neg (by simp)]

/-- The map of strands `addLast n` is the one of `CompletedChordAlgebra.addStrand` for the last
place. -/
theorem addLast_eq (n : ℕ) :
    addLast n = Fin.insertNth (Fin.last n) none (fun a => some a) := by
  funext c
  induction c using Fin.lastCases with
  | last => rw [addLast_last, Fin.insertNth_apply_same]
  | cast k =>
    rw [addLast_castSucc, ← Fin.succAbove_last, Fin.insertNth_apply_succAbove]

/-- For `i + 1 < n`, the map of strands `cab (n + 1) i` is `addLast n` followed by `cab n i`. -/
theorem addLast_bind_cab (n i : ℕ) (hi : i + 1 < n) (c : Fin (n + 1)) :
    (addLast n c).bind (cab n i) = cab (n + 1) i c := by
  induction c using Fin.lastCases with
  | last =>
    rw [addLast_last]
    unfold cab
    simp only [Fin.val_last, Option.bind_none]
    split_ifs <;> first | omega | rfl
  | cast k =>
    rw [addLast_castSucc]
    rfl

/-- For `i + 1 < n`, the map of strands `pair (n + 1) i` is `addLast n` followed by
`pair n i`. -/
theorem addLast_bind_pair (n i : ℕ) (hi : i + 1 < n) (c : Fin (n + 1)) :
    (addLast n c).bind (pair n i) = pair (n + 1) i c := by
  induction c using Fin.lastCases with
  | last =>
    rw [addLast_last]
    unfold pair
    simp only [Fin.val_last, Option.bind_none]
    split_ifs <;> first | omega | rfl
  | cast k =>
    rw [addLast_castSucc]
    rfl

/-- The map of strands `addLast n` intertwines the permutation of a braid with a last strand
added and the permutation of the braid. -/
theorem addLast_toPerm (n : ℕ) (β : BraidGroup n) (c : Fin (n + 1)) :
    addLast n ((toPerm (n + 1) (inclSucc n β)).symm c) =
      (addLast n c).map (toPerm n β).symm := by
  induction c using Fin.lastCases with
  | last =>
    have h : (toPerm (n + 1) (inclSucc n β)).symm (Fin.last n) = Fin.last n := by
      rw [Equiv.symm_apply_eq, toPerm_inclSucc_last]
    rw [h, addLast_last]
    rfl
  | cast k =>
    have h : (toPerm (n + 1) (inclSucc n β)).symm k.castSucc =
        ((toPerm n β).symm k).castSucc := by
      rw [Equiv.symm_apply_eq, toPerm_inclSucc_castSucc, Equiv.apply_symm_apply]
    rw [h, addLast_castSucc, addLast_castSucc]
    rfl

end BraidRep

variable {R : Type*} [CommRing R] {Φ : (CompletedChordAlgebra R (Fin 3))ˣ}
  {r : (CompletedChordAlgebra R (Fin 2))ˣ}

/-- The representation of a braiding pair is compatible with the addition of a straight last
strand to a braid: a last strand without end points is added to the element of the completed
algebra of chord diagrams. -/
theorem left_braidRepOfPair_inclSucc (h : IsBraidingPair R Φ r) (n : ℕ) (β : BraidGroup n) :
    (braidRepOfPair h (n + 1) (inclSucc n β)).left =
      pullU R (BraidRep.addLast n) (braidRepOfPair h n β).left := by
  let ψ : BraidGroup n →*
      (CompletedChordAlgebra R (Fin (n + 1)))ˣ ⋊[permAut R (Fin (n + 1))]
        Equiv.Perm (Fin (n + 1)) :=
    { toFun := fun γ => ⟨pullU R (BraidRep.addLast n) (braidRepOfPair h n γ).left,
        toPerm (n + 1) (inclSucc n γ)⟩
      map_one' := by
        apply SemidirectProduct.ext
        · simp only [map_one, SemidirectProduct.one_left]
        · simp only [map_one, SemidirectProduct.one_right]
      map_mul' := fun γ δ => by
        apply SemidirectProduct.ext
        · simp only [map_mul, SemidirectProduct.mul_left, right_braidRepOfPair]
          rw [permAut_pullU_of_comp (BraidRep.addLast n) _ (toPerm n γ)
            (BraidRep.addLast_toPerm n γ)]
        · simp only [map_mul, SemidirectProduct.mul_right] }
  have key : (braidRepOfPair h (n + 1)).comp (inclSucc n) = ψ := by
    apply BraidGroup.hom_ext
    intro i
    have hi : i.val + 1 < n := by omega
    rw [MonoidHom.comp_apply, inclSucc_σ, braidRepOfPair_σ]
    show _ = (⟨pullU R (BraidRep.addLast n) (braidRepOfPair h n (σ i)).left,
        toPerm (n + 1) (inclSucc n (σ i))⟩ : _ ⋊[permAut R (Fin (n + 1))] _)
    rw [braidRepOfPair_σ, inclSucc_σ, toPerm_σ]
    unfold BraidRep.gen
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
        map_one, one_mul, mul_one, map_mul, map_inv, MulAut.one_apply, inv_one]
      rw [pullU_pullU_eq R _ _ _ (BraidRep.addLast_bind_cab n i.val hi),
        pullU_pullU_eq R _ _ _ (BraidRep.addLast_bind_pair n i.val hi)]
      have hs : ∀ c, BraidRep.addLast n ((adjSwap (n + 1) ⟨i.val, by omega⟩).symm c) =
          (BraidRep.addLast n c).map (adjSwap n i).symm := by
        have := BraidRep.addLast_toPerm n (σ i)
        rwa [inclSucc_σ, toPerm_σ, toPerm_σ] at this
      rw [← permAut_pullU_of_comp (BraidRep.addLast n) _ (adjSwap n i) hs,
        pullU_pullU_eq R _ _ _ (BraidRep.addLast_bind_cab n i.val hi)]
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
        SemidirectProduct.right_inr, SemidirectProduct.inv_right, inv_one, one_mul, mul_one]
  exact congrArg SemidirectProduct.left (DFunLike.congr_fun key β)

/-- The representation of an associator is compatible with the addition of a straight last
strand to a braid: the element of the completed algebra of chord diagrams gets a last strand
without end points. -/
theorem left_braidRep_inclSucc [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : IsAssociator R Φ) (n : ℕ) (β : BraidGroup n) :
    ((braidRep h (n + 1) (inclSucc n β)).left : CompletedChordAlgebra R (Fin (n + 1))) =
      addStrand R (Fin.last n) ((braidRep h n β).left : CompletedChordAlgebra R (Fin n)) := by
  have key := congrArg Units.val (left_braidRepOfPair_inclSucc h.isBraidingPair n β)
  rw [val_pullU, BraidRep.addLast_eq] at key
  exact key

end StrandChord
