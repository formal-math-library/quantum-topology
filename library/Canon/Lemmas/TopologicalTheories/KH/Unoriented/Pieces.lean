/-
Models of the vertex pieces of the resolution in characteristic two.
-/
import Canon.Lemmas.Dowlin.Family.Pieces
import Canon.Lemmas.Dowlin.Family.Signs
import Canon.Lemmas.Dowlin.PairChain
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.Deletion

/-!
# Models of vertex pieces

In characteristic two the signs in the operations on families disappear.  `IsPairsModel T l F`
says that the family `F`, extended by the pairs of `l`, the first innermost, is equivalent to the
family `T`; no grading is kept.  For the pieces of a resolution of the family of a grid, a block
with the bit of its crossing is absorbed (`FarTopology.KH.IsPairsModel.succ_absorb`) and one with
the other bit is deleted and gives a pair (`FarTopology.KH.IsPairsModel.succ_delete`); cyclic
homology of the model is that of the piece
(`FarTopology.KH.IsPairsModel.exists_isCyclicHomology`).

## Main declarations

* `FarTopology.KH.IsPairsModel`.
-/

open Finset Function Grid Matrix LinearMap

noncomputable section

namespace FarTopology.KH

open Dowlin MvPolynomial

variable {R : Type} [CommRing R] {m : ℕ} {τ ι ι' : Type} [Fintype τ] [DecidableEq τ] [Fintype ι]
  [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- A twist by ones changes nothing. -/
theorem twist_eq_self (F : Family R m ι) (u : ι → R) (hu : ∀ x, u x * u x = 1)
    (h : ∀ x, u x = 1) : F.twist u hu = F :=
  Family.eq_of_data (fun c x y => by simp [Family.twist, h]) rfl rfl fun _ _ => rfl

/-- In characteristic two a family is its negative. -/
theorem negFamily_eq_self [CharP R 2] (F : Family R m ι) : F.negFamily = F :=
  Family.eq_of_data (fun c x y => by simp [Family.negFamily, CharTwo.neg_eq]) rfl rfl fun _ _ => rfl

/-- Renaming there and back changes nothing. -/
theorem reindex_reindex_symm (F : Family R m ι) (e : ι ≃ ι') :
    (F.reindex e).reindex e.symm = F :=
  Family.eq_of_data (fun c x y => by simp [Family.reindex]) rfl rfl
    fun i x => by simp [Family.reindex]

/-- A renamed family is equivalent to the family. -/
def equivalenceReindexBack (F : Family R m ι) (e : ι ≃ ι') :
    Family.Equivalence (F.reindex e) F :=
  cast (congrArg (Family.Equivalence (F.reindex e)) (reindex_reindex_symm F e))
    ((F.reindex e).equivalenceReindex e.symm)

/-- In characteristic two the cone of a pair is the pair of the cone, renamed. -/
theorem reindex_cone_pair [CharP R 2] (F : Family R m ι) (κ : R) (j : Fin m) (f g : R) :
    ((F.pair f g).cone κ j).reindex (Equiv.sumSumSumComm ι ι ι ι) = (F.cone κ j).pair f g := by
  rw [← Family.cone_pair]
  exact (twist_eq_self _ _ _ fun x => by
    rcases x with x | x | x <;> simp [Family.pairSign, CharTwo.neg_eq]).symm

/-- `F`, extended by the pairs of `l`, is equivalent to `T`; the integers of the pairs are not
used. -/
def IsPairsModel (T : Family R m τ) :
    List (R × R × ℤ) → ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Family R m ι → Prop
  | [], _, _, _, F => Nonempty (Family.Equivalence F T)
  | p :: l, _, _, _, F => IsPairsModel T l (F.pair p.1 p.2.1)

variable {T : Family R m τ} {l : List (R × R × ℤ)} {F : Family R m ι}

/-- A model can be preceded by an equivalence. -/
theorem IsPairsModel.comp {F' : Family R m ι'} (E : Family.Equivalence F F')
    (h : IsPairsModel T l F') : IsPairsModel T l F := by
  induction l generalizing ι ι' with
  | nil => exact ⟨E.trans (Classical.choice h)⟩
  | cons p l ih => exact ih (E.pair p.1 p.2.1) h

/-- One pair on functions of the states. -/
theorem exists_hasPairsHomology_fromBlocks {M : Matrix ι ι R}
    {π : ℤ → (ι → R) →+ (ι → R)} {p : R × R × ℤ} {K : Ideal R} {e : ℤ}
    (h : HasPairsHomology (p :: l) M.vecMulLinear π ⊥ K e) :
    ∃ π', HasPairsHomology l (fromBlocks M (p.1 • 1) (p.2.1 • 1) (-M)).vecMulLinear π' ⊥ K e := by
  rw [hasPairsHomology_cons] at h
  let u := (LinearEquiv.sumArrowLequivProdArrow ι ι R R).symm
  have hu : ∀ v, (fromBlocks M (p.1 • 1) (p.2.1 • 1) (-M)).vecMulLinear (u v) =
      u (M.vecMulLinear.pairExtend p.1 p.2.1 v) := fun v => by
    rw [vecMulLinear_apply, vecMul_fromBlocks_pair]
    ext x
    rcases x with x | x <;> rfl
  refine ⟨fun d => u.toAddMonoidHom.comp ((pairProj p.2.2 π d).comp u.symm.toAddMonoidHom),
    h.of_homotopyEquivalence
    { toMap := u.toLinearMap
      invMap := u.symm.toLinearMap
      homotopy := 0
      homotopy' := 0
      toMap_comm := hu
      invMap_comm := fun v => u.injective (by
        simp only [LinearEquiv.coe_coe, ← hu, LinearEquiv.apply_symm_apply])
      invMap_toMap := fun v => by simp
      toMap_invMap := fun v => by simp } fun d v => by simp⟩

/-- **Cyclic homology of a model is cyclic homology of the family**, at the constant terms. -/
theorem IsPairsModel.exists_isCyclicHomology {c : Fin m → Bool} {π : ℤ → (ι → R) →+ (ι → R)}
    {K : Ideal R} {e : ℤ} (h : IsPairsModel T l F)
    (hH : HasPairsHomology l ((F.mat c).map constantCoeff).vecMulLinear π ⊥ K e) :
    ∃ z : τ → R, IsCyclicHomology ((T.mat c).map constantCoeff).vecMulLinear ⊥ K z := by
  induction l generalizing ι with
  | nil =>
    obtain ⟨E⟩ := h
    obtain ⟨z, -, hz⟩ := hH
    exact ⟨_, hz.of_homotopyEquivalence (E.homotopyEquivalence c)⟩
  | cons p l ih =>
    obtain ⟨π', hπ⟩ := exists_hasPairsHomology_fromBlocks hH
    refine ih h (π := π') ?_
    convert hπ using 2
    ext x y
    rcases x with x | x <;> rcases y with y | y <;>
      simp [Family.pair, Matrix.one_apply, apply_ite (constantCoeff (R := R))]

section Step

variable {H : Family R m τ} {κ : R} {crossing : Fin m → Bool} {k : ℕ}

/-- Before any block the family is the model of its piece. -/
theorem isPairsModel_zero (v : Fin 0 → Bool) :
    IsPairsModel (H.pieceFamily κ crossing 0 (Nat.zero_le m) v) [] H := by
  obtain ⟨E, -⟩ : ∃ E : Family.Equivalence H (H.pieceFamily κ crossing 0 (Nat.zero_le m) v),
      True :=
    ⟨H.equivalenceReindex ((Equiv.uniqueProd τ (Fin 0 → Fin 3)).symm.trans
      (Equiv.subtypeUnivEquiv fun _ => funext fun j => j.elim0).symm), trivial⟩
  exact ⟨E⟩

variable (hk : k + 1 ≤ m) {v : Fin (k + 1) → Bool}
  (h : IsPairsModel (H.pieceFamily κ crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc)) l F)

include h

/-- A model of the next piece at a block with the bit of the crossing. -/
theorem IsPairsModel.succ_evalAt (hv : v (Fin.last k) = crossing ⟨k, hk⟩) :
    IsPairsModel (H.pieceFamily κ crossing (k + 1) hk v) l
      (F.evalAt κ ⟨k, hk⟩ (!crossing ⟨k, hk⟩)) := by
  induction l generalizing ι with
  | nil =>
    obtain ⟨a, key⟩ : ∃ a, ∀ d, slotBit (crossing ⟨k, hk⟩) d = v (Fin.last k) ↔ d = a := by
      rw [hv]
      cases crossing ⟨k, hk⟩
      · exact ⟨0, fun d => by fin_cases d <;> simp [slotBit]⟩
      · exact ⟨2, fun d => by fin_cases d <;> simp [slotBit]⟩
    obtain ⟨E⟩ := h
    rw [H.pieceFamily_succ_evalAt κ crossing hk v a hv key]
    exact ⟨(E.evalAt κ _ _).trans (Family.equivalenceReindex _ _)⟩
  | cons p l ih =>
    have hp := ih h
    rwa [Family.evalAt_pair] at hp

/-- A model of the next piece at a block with the bit against the crossing. -/
theorem IsPairsModel.succ_cone [CharP R 2] (hv : v (Fin.last k) = !crossing ⟨k, hk⟩) :
    IsPairsModel (H.pieceFamily κ crossing (k + 1) hk v) l (F.cone κ ⟨k, hk⟩) := by
  induction l generalizing ι with
  | nil =>
    obtain ⟨E⟩ := h
    cases hs : crossing ⟨k, hk⟩
    · have key : ∀ d, slotBit (crossing ⟨k, hk⟩) d = v (Fin.last k) ↔ d = 2 ∨ d = 1 := by
        intro d
        rw [hv, hs]
        fin_cases d <;> simp [slotBit]
      rw [H.pieceFamily_succ_negFamily_cone κ crossing hk v hs key,
        twist_eq_self _ _ _ fun x => by cases x <;> simp [CharTwo.neg_eq], negFamily_eq_self]
      exact ⟨(E.cone κ _).trans (Family.equivalenceReindex _ _)⟩
    · have key : ∀ d, slotBit (crossing ⟨k, hk⟩) d = v (Fin.last k) ↔ d = 0 ∨ d = 1 := by
        intro d
        rw [hv, hs]
        fin_cases d <;> simp [slotBit]
      rw [H.pieceFamily_succ_cone κ crossing hk v hs key]
      exact ⟨(E.cone κ _).trans (Family.equivalenceReindex _ _)⟩
  | cons p l ih =>
    refine (ih h).comp ?_
    rw [← reindex_cone_pair]
    exact equivalenceReindexBack _ _

end Step

section Grid

variable [CharP R 2] {n r : ℕ} {S : SignAssignment n} {H : Family R m τ}
  {crossing : Fin m → Bool} {k : ℕ} (hk : k + 1 ≤ m) {v : Fin (k + 1) → Bool}

/-- **A block with the bit of its crossing is absorbed.** -/
theorem IsPairsModel.succ_absorb {G : BlockGrid R n (r + 1)} {g : Fin (r + 1) → R}
    {e : Fin (r + 1) → Fin m} (he : Injective e) (j : Fin (r + 1)) (hj : e j = ⟨k, hk⟩)
    (h : IsPairsModel (H.pieceFamily 1 crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc)) l
      ((skewFamily G g S).push e he))
    (hv : v (Fin.last k) = crossing ⟨k, hk⟩) :
    IsPairsModel (H.pieceFamily 1 crossing (k + 1) hk v) l
      ((skewFamily (skewAbsorb G g j (!crossing ⟨k, hk⟩)) (g ∘ j.succAbove) S).push
        (e ∘ j.succAbove) (he.comp Fin.succAbove_right_injective)) := by
  have h' := h.succ_evalAt hk hv
  rw [← hj, evalAt_push_skewFamily g j _ he S] at h'
  rwa [hj] at h'

/-- **A block with the bit against its crossing is deleted and gives a pair.** -/
theorem IsPairsModel.succ_delete {G : BlockGrid R (n + 1) (r + 1)} {g : Fin (r + 1) → R}
    {T : SignAssignment (n + 1)} {e : Fin (r + 1) → Fin m} (he : Injective e) (j : Fin (r + 1))
    (hj : e j = ⟨k, hk⟩) {a b : Fin n} (hp : G.point j = (a.succ, b.succ)) (hG : G.IsInterior)
    (hn : 2 ≤ n) (q : ℤ)
    (h : IsPairsModel (H.pieceFamily 1 crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc)) l
      ((skewFamily G g T).push e he))
    (hv : v (Fin.last k) = !crossing ⟨k, hk⟩) :
    IsPairsModel (H.pieceFamily 1 crossing (k + 1) hk v)
      ((skewScalar G g j, G.upperRow j + G.lowerRow j + G.leftCol j + G.rightCol j, q) :: l)
      ((skewFamily (skewDelete hp hG hn) (g ∘ j.succAbove) S).push (e ∘ j.succAbove)
        (he.comp Fin.succAbove_right_injective)) := by
  have h' := h.succ_cone hk hv
  rw [← hj] at h'
  show IsPairsModel _ l (Family.pair _ _ _)
  rw [← reducedSkewCone_eq hp hG hn g S T he]
  exact h'.comp ((equivalenceReindexBack (reducedSkewCone G g he T j) _).trans
    (Family.retractEquivalence _ (isRetraction_skewCone G g he T j)))

end Grid

end FarTopology.KH

end
