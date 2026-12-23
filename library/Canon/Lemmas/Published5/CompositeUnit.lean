/-
In a composite with a bimodule category equivalent to the regular one, the image of the unit object
acts by an equivalence.
-/
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct

/-!
# The unit object in composites

Let `U : C ≃ M` be an equivalence of bimodule categories. In every composite `M ⊠ N ≃ N` or
`N ⊠ M ≃ N`, multiplication by the object `U 𝟙` is an equivalence.

* `Published5.isEquivalence_unit_mul`, `Published5.isEquivalence_mul_unit`.
-/

namespace Published5

open CategoryTheory MonoidalCategory TensorCat FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Induced

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C} {c : Composite M N P}
  {c' : Composite M' N' P'} {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'}
  {e : ∀ (m : M.carrier) (n : N.carrier), H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
    (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}

/-- The isomorphisms of an induced functor, for a fixed object of the first factor. -/
def inducedIsoRight (h : c.IsInducedIso c' F G H e) (m : M.carrier) :
    c.functor.functor.obj m ⋙ H.toFunctor ≅
      G.toFunctor ⋙ c'.functor.functor.obj (F.toFunctor.obj m) :=
  NatIso.ofComponents (e m) fun g => by simpa using h.1 (𝟙 m) g

/-- The isomorphisms of an induced functor, for a fixed object of the second factor. -/
def inducedIsoLeft (h : c.IsInducedIso c' F G H e) (n : N.carrier) :
    c.functor.functor.flip.obj n ⋙ H.toFunctor ≅
      F.toFunctor ⋙ c'.functor.functor.flip.obj (G.toFunctor.obj n) :=
  NatIso.ofComponents (fun m => e m n) fun f => by simpa using h.1 f (𝟙 n)

end Induced

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C C}

/-- Multiplication on the left by the image of the unit object is an equivalence. -/
theorem isEquivalence_unit_mul {U : regular C ⟶ M} (hU : U.toFunctor.IsEquivalence)
    (c : Composite M N N) :
    (c.functor.functor.obj (U.toFunctor.obj (𝟙_ C.carrier))).IsEquivalence := by
  obtain ⟨H, ⟨e, he⟩, hH⟩ := (Composite.leftUnit N).exists_isInduced_isEquivalence c U (𝟙 N) hU
    (inferInstanceAs (𝟭 N.carrier).IsEquivalence)
  have i : (Composite.leftUnit N).functor.functor.obj (𝟙_ C.carrier) ≅ 𝟭 N.carrier :=
    NatIso.ofComponents (fun n => λₗ n) fun f =>
      (MonoidalLeftAction.actionUnitIso_hom_naturality f).symm
  have := Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_iso (inducedIsoRight he (𝟙_ C.carrier))

/-- Multiplication on the right by the image of the unit object is an equivalence. -/
theorem isEquivalence_mul_unit {U : regular C ⟶ M} (hU : U.toFunctor.IsEquivalence)
    (c : Composite N M N) :
    (c.functor.functor.flip.obj (U.toFunctor.obj (𝟙_ C.carrier))).IsEquivalence := by
  obtain ⟨H, ⟨e, he⟩, hH⟩ := (Composite.rightUnit N).exists_isInduced_isEquivalence c (𝟙 N) U
    (inferInstanceAs (𝟭 N.carrier).IsEquivalence) hU
  have i : (Composite.rightUnit N).functor.functor.flip.obj (𝟙_ C.carrier) ≅ 𝟭 N.carrier :=
    NatIso.ofComponents (fun n => ρᵣ n) fun f =>
      (MonoidalRightAction.actionUnitIso_hom_naturality f).symm
  have := Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_iso (inducedIsoLeft he (𝟙_ C.carrier))

end Published5
