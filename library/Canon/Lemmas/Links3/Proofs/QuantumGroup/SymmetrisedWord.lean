import Canon.Lemmas.Links3.QuantumGroup.SymmetricTensors
import Canon.Lemmas.QuantumInvariant.TypeACabling.SymmetricWords

/-!
# The symmetrised tensor of a word

`QuantumInvariant.symWord a f` is a function on words: a rearrangement of `f` has as its value the
power of `a` with its number of inversions, and every other word has the value zero. For a finite
alphabet, numbered in its order, and a unit `a` these are the coordinates of the official
`a`-symmetrised tensor of `f` (`Published3.qSymmetrisedTensor`) in the basis of words.
-/

namespace Published3.Links.SymmetrisedWord

variable {R : Type*} [CommRing R] {N m : ℕ}

/-- **The symmetrised tensor of a word** has the values of `QuantumInvariant.symWord` as its
coordinates. -/
theorem symWord_eq (q : Rˣ) (f g : Fin m → Fin N) :
    QuantumInvariant.symWord (q : R) f g =
      (WordCoordinates.wordBasis R N m).repr (qSymmetrisedTensor q f) g := by
  have h (w : Fin m → Fin N) : Finset.univ.val.map w = (QSymmetric.letters w).1 := by
    rw [Fin.univ_def, Multiset.map_coe, ← List.ofFn_eq_map, QSymmetric.letters]
  rw [QSymmetric.repr_qSymmetrisedTensor, QuantumInvariant.symWord, h, h]
  exact if_congr Subtype.ext_iff.symm rfl rfl

/-- The same for any alphabet whose letters are numbered in their order by `e`. -/
theorem symWord_eq_comp {ι : Type*} [LinearOrder ι] (e : ι ↪o Fin N) (q : Rˣ) (f g : Fin m → ι) :
    QuantumInvariant.symWord (q : R) f g =
      (WordCoordinates.wordBasis R N m).repr (qSymmetrisedTensor q (e ∘ f)) (e ∘ g) := by
  have h (w : Fin m → ι) : Finset.univ.val.map (e ∘ w) = (Finset.univ.val.map w).map e :=
    (Multiset.map_map _ _ _).symm
  rw [← symWord_eq, QuantumInvariant.symWord, QuantumInvariant.symWord, h, h]
  refine if_congr (Multiset.map_injective e.injective).eq_iff.symm ?_ rfl
  simp only [QuantumInvariant.wordInversions, Function.comp_apply, e.lt_iff_lt]

end Published3.Links.SymmetrisedWord
