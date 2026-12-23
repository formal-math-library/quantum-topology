import Canon.Lemmas.Links3.Proofs.TensorCat.PointedBraided

/-!
# The pointed braided category of a bicharacter

The graded vector spaces with the braiding of a bicharacter `β`, in the form
`Canon.PointedBraided β` of some proofs, are the official braided category
`TensorCat.VecG.braidedCategory` of the abelian 3-cocycle `(1, β)`.
-/

universe v u

open CategoryTheory

namespace Published3.Links.PointedBraided

/-- **The braided category of a bicharacter.** A linear braided monoidal functor that keeps the
degrees of the basis vectors is an equivalence from the official category to that of the proofs. -/
theorem exists_braided_equivalence {k : Type v} [CommRing k] {A : Type u} [CommGroup A]
    (β : A →* A →* kˣ) :
    ∃ F : TensorCat.VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle (abelianCocycle β)) ⥤
        Canon.PointedBraided β, F.IsEquivalence ∧ F.Linear k ∧ Nonempty F.Braided ∧
      ∀ X, ∃ e : X.ι ≃ Canon.GradedVect.Index (F.obj X), ∀ i,
        Canon.GradedVect.degree (F.obj X) (e i) = X.deg i :=
  ⟨comparison β, inferInstance, inferInstance, ⟨inferInstance⟩, fun _ =>
    ⟨Equiv.ulift.symm, fun _ => rfl⟩⟩

end Published3.Links.PointedBraided
