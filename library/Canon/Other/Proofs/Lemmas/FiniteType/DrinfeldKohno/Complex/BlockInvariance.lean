import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Spectrum
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.Rebracketing

/-!
# Operators commuting with the sums of chords of blocks

The sum of the chords between two disjoint blocks is the tensor in the actions of the blocks. So it
commutes with what commutes with both actions and, when the tensor is invariant, with the action
of any block that contains both. Hence so does the rebracketing around a first block.

## Main results

* `Canon.FiniteType.KZ.commute_blockSum_blockLie`
* `Canon.FiniteType.KZ.commute_rebracket_blockLie`
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

open SerreAlgebra

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {V : Type} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V] {n : ℕ}
  {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ}

/-- The chords between two disjoint blocks form the tensor in the actions of the blocks. -/
theorem blockSum_eq_pairProduct (t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ) {S T : Finset (Fin n)}
    (h : Disjoint S T) :
    blockSum V t S T = pairProduct (blockLie D V S) (blockLie D V T) t := by
  rw [pairProduct_blockLie, blockSum]
  exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
    chord_eq_pairProduct t fun e => Finset.disjoint_left.1 h ha (e ▸ hb)

/-- The actions of disjoint blocks commute. -/
theorem commute_blockLie {S T : Finset (Fin n)} (h : Disjoint S T) (x y : D.lieAlgebra ℂ) :
    Commute (blockLie D V S x) (blockLie D V T y) :=
  Commute.sum_left _ _ _ fun a ha => Commute.sum_right _ _ _ fun b hb =>
    commute_placeLie a b (fun e => Finset.disjoint_left.1 h ha (e ▸ hb)) x y

/-- Two disjoint blocks make up the action of their union. -/
theorem blockLie_union {S T : Finset (Fin n)} (h : Disjoint S T) (x : D.lieAlgebra ℂ) :
    blockLie D V (S ∪ T) x = blockLie D V S x + blockLie D V T x :=
  Finset.sum_union h

/-- An invariant tensor between two disjoint blocks commutes with a block that contains both. -/
theorem commute_blockSum_blockLie
    (ht : ∀ z, TensorProduct.map (LieAlgebra.ad ℂ (D.lieAlgebra ℂ) z) LinearMap.id t +
      TensorProduct.map LinearMap.id (LieAlgebra.ad ℂ (D.lieAlgebra ℂ) z) t = 0)
    {S T U : Finset (Fin n)} (h : Disjoint S T) (hS : S ⊆ U) (hT : T ⊆ U) (x : D.lieAlgebra ℂ) :
    Commute (blockSum V t S T) (blockLie D V U x) := by
  rw [blockSum_eq_pairProduct t h]
  have key : ∀ {S : Finset (Fin n)}, S ⊆ U → ∀ z a : D.lieAlgebra ℂ,
      blockLie D V U z * blockLie D V S a - blockLie D V S a * blockLie D V U z =
        blockLie D V S ⁅z, a⁆ := by
    intro S hS z a
    rw [← Finset.sdiff_union_of_subset hS, blockLie_union Finset.sdiff_disjoint z, add_mul,
      mul_add, (commute_blockLie Finset.sdiff_disjoint z a).eq, ← mul_sub_mul_self]
    abel
  exact (commute_pairProduct (key hS) (key hT) ht x).symm

variable [FiniteDimensional ℂ V] {ℏ : ℂ}

/-- An operator commuting with the action of the first block and with the actions at the places
after it and before `m` commutes with the rebracketing up to `m`. -/
theorem commute_rebracket_of_forall (hℏ : ℏ ∈ braidDomain V n t) {p m : ℕ}
    {X : Module.End ℂ (⨂[ℂ] _ : Fin n, V)}
    (hp : ∀ x, Commute X (blockLie D V ({a | (a : ℕ) < p} : Finset (Fin n)) x))
    (hm : ∀ (a : Fin n) x, p ≤ (a : ℕ) → (a : ℕ) < m →
      Commute X (placeLie (D.lieAlgebra ℂ) V a x)) :
    Commute X (rebracket V n p t ℏ m) := by
  induction m with
  | zero => exact Commute.one_right _
  | succ m ih =>
    refine Commute.mul_right ?_ (ih fun a x h h' => hm a x h (by omega))
    rcases le_or_gt p m with h | h
    · have hmid : ∀ x, Commute X (blockLie D V (middlePlaces n p m) x) := fun x =>
        Commute.sum_right _ _ _ fun a ha => by
          simp only [middlePlaces, Finset.mem_filter] at ha
          exact hm a x ha.2.1 (by omega)
      refine commute_rebracketStep hℏ ?_ ?_
      · have e : firstBlock n p m = ({a | (a : ℕ) < p} : Finset (Fin n)) := by
          ext a; simp [firstBlock]; omega
        rw [blockSum_eq_pairProduct t (disjoint_step m).1, e]
        exact commute_pairProduct_of_forall hp hmid t
      · rw [blockSum_eq_pairProduct t (disjoint_step m).2]
        refine commute_pairProduct_of_forall hmid
          (fun x => Commute.sum_right _ _ _ fun a ha => ?_) t
        simp only [placeAt, Finset.mem_filter] at ha
        exact hm a x (ha.2 ▸ h) (by omega)
    · have e : middlePlaces n p m = ∅ := by
        ext a; simp [middlePlaces]; omega
      exact commute_rebracketStep hℏ (by simp [e, blockSum]) (by simp [e, blockSum])

/-- The rebracketing commutes with a block that contains the places up to `m`. -/
theorem commute_rebracket_blockLie
    (ht : ∀ z, TensorProduct.map (LieAlgebra.ad ℂ (D.lieAlgebra ℂ) z) LinearMap.id t +
      TensorProduct.map LinearMap.id (LieAlgebra.ad ℂ (D.lieAlgebra ℂ) z) t = 0)
    (hℏ : ℏ ∈ braidDomain V n t) {p m : ℕ} {U : Finset (Fin n)}
    (hU : ∀ a : Fin n, (a : ℕ) < m → a ∈ U) (x : D.lieAlgebra ℂ) :
    Commute (rebracket V n p t ℏ m) (blockLie D V U x) := by
  induction m with
  | zero => exact Commute.one_left _
  | succ m ih =>
    refine Commute.mul_left (commute_rebracketStep hℏ ?_ ?_).symm
      (ih fun a ha => hU a (by omega))
    all_goals refine (commute_blockSum_blockLie ht ?_ (fun a ha => hU a ?_) (fun a ha => hU a ?_)
      x).symm
    any_goals first
      | exact (disjoint_step m).1
      | exact (disjoint_step m).2
      | (simp only [firstBlock, middlePlaces, placeAt, Finset.mem_filter] at ha; omega)

end Canon.FiniteType.KZ

end
