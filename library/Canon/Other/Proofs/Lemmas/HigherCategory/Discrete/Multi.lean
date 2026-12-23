import Canon.Other.Proofs.HigherCategory.SegalSpace.NFold
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Segal

/-!
# Discrete n-uple simplicial spaces

A functor to types gives an `n`-uple simplicial space with discrete levels. Constant ones are
complete `n`-fold Segal spaces.
-/

open CategoryTheory Simplicial Opposite

namespace Canon

/-- The constant simplicial set on a type has the strict Segal condition. -/
theorem isStrictSegal_discreteSSet (T : Type) : (discreteSSet T).IsStrictSegal where
  segal m := by
    refine ⟨fun x y h ↦ SSet.Path.congr_vertex h 0, fun p ↦ ⟨p.vertex 0, ?_⟩⟩
    have hv : ∀ i : Fin (m + 1), p.vertex i = p.vertex 0 := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => exact ((p.arrow_tgt i).symm.trans (p.arrow_src i)).trans ih
    exact SSet.Path.ext (funext fun i ↦ (hv i).symm)
      (funext fun i ↦ (hv i.castSucc).symm.trans (p.arrow_src i).symm)

/-- A constant simplicial space on a discrete space is complete. -/
theorem isCompleteSegalSpace_discreteSSet (T : Type) :
    SimplicialSpace.IsCompleteSegalSpace (discreteSpace (discreteSSet T)) := by
  have := isStrictSegal_discreteSSet T
  exact (isCompleteSegalSpace_discreteSpace_iff _).2 fun f _ ↦ ⟨f, rfl⟩

/-- A constant `n`-uple simplicial space on a discrete space is a complete `n`-fold Segal
space. -/
theorem isCompleteNFold_const (n : ℕ) (T : Type) :
    MultiSimplicialSpace.IsCompleteNFoldSegalSpace
      ((Functor.const (MultiSimplex n)ᵒᵖ).obj (discreteSSet T)) where
  isKan _ := kanComplex_discreteSSet T
  isSegal _ _ := (isCompleteSegalSpace_discreteSSet T).toIsSegalSpace
  essentiallyConstant _ _ _ := IsWeakEquivalence.id _
  isComplete _ _ _ := isCompleteSegalSpace_discreteSSet T

/-- A map of discrete spaces given by a bijection is a weak equivalence. -/
theorem isWeakEquivalence_discrete {A B : Type} (f : discreteSSet A ⟶ discreteSSet B)
    (hf : Function.Bijective (f.app (op ⦋0⦌))) : IsWeakEquivalence f := by
  have : IsIso f := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro l
    rw [isIso_iff_bijective]
    convert! hf using 1
    exact funext (discreteHom_app f l)
  exact IsWeakEquivalence.of_isIso f

end Canon
