import Canon.Lemmas.RootSystem.TypeB.SinProduct
import Canon.Published3.RootSystem.PositiveRootsB

/-!
# The positive roots of type `B`

The proofs about the Lie algebra `so(2n + 1)` list its positive roots by their integral coordinates,
`posRootVec`, over the finite set of indices `posRootIndex`.  The list runs through the official
positive roots of type `B_n` once.

## Main result

* `Published3.Links.PositiveRootsB.bijOn_posRootVec`
-/

open QuantumGroup.CartanDatum.FiniteTypes

namespace Published3.Links.PositiveRootsB

/-- The vector with the integral coordinates `v`. -/
noncomputable def toSpace {n : ℕ} (v : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => v i

/-- A vector is determined by its coordinates. -/
theorem toSpace_injective {n : ℕ} : Function.Injective (toSpace (n := n)) := fun _ _ h =>
  funext fun i => Int.cast_injective (congrFun (WithLp.toLp_injective 2 h) i)

/-- The short roots of the list. -/
theorem toSpace_short {n : ℕ} (a : Fin n) :
    toSpace (posRootVec (.inl a)) = EuclideanSpace.single a 1 := by
  ext i
  simp [toSpace, posRootVec, Pi.single_apply]

/-- The long roots of the list. -/
theorem toSpace_long {n : ℕ} (a b : Fin n) (s : Bool) : toSpace (posRootVec (.inr (⟨a, b⟩, s))) =
    if s then EuclideanSpace.single a 1 + EuclideanSpace.single b 1
    else EuclideanSpace.single a 1 - EuclideanSpace.single b 1 := by
  ext i
  cases s <;> by_cases h : i = b <;>
    simp [toSpace, posRootVec, Pi.single_apply, sub_eq_add_neg, h]

/-- **The positive roots of type `B_n`** are the vectors `posRootVec p` for the indices `p` of
`posRootIndex n`, each of them once. -/
theorem bijOn_posRootVec (n : ℕ) :
    Set.BijOn (fun p => toSpace (posRootVec p)) (posRootIndex n) (positiveRootsB n) := by
  refine ⟨?_, fun p hp q hq h => injOn_posRootVec hp hq (congrArg _ (toSpace_injective h)), ?_⟩
  · rintro (a | ⟨⟨a, b⟩, s⟩) hp
    · exact Or.inl ⟨a, toSpace_short a⟩
    · refine Or.inr ⟨a, b, by simpa [posRootIndex] using hp, ?_⟩
      cases s
      exacts [Or.inl (toSpace_long a b false), Or.inr (toSpace_long a b true)]
  · rintro _ (⟨a, rfl⟩ | ⟨a, b, hab, rfl | rfl⟩)
    · exact ⟨.inl a, by simp [posRootIndex], toSpace_short a⟩
    · exact ⟨.inr (⟨a, b⟩, false), by simpa [posRootIndex] using hab, toSpace_long a b false⟩
    · exact ⟨.inr (⟨a, b⟩, true), by simpa [posRootIndex] using hab, toSpace_long a b true⟩

end Published3.Links.PositiveRootsB
