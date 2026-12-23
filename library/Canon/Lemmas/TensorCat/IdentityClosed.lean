/-
Closedness of the identity bimodule of a braided fusion category.
-/
import Canon.Lemmas.DeligneProduct.PureTensorIso
import Canon.Lemmas.DeligneProduct.SemisimpleTensor
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.DrinfeldCenter.EmbeddingPair
import Canon.Lemmas.DrinfeldCenter.FactorizationPivotal
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.TensorCat.CentralBimoduleIdentity

/-!
# When the identity bimodule is closed

* `TensorCat.preservesFiniteColimits_tensorLeft_of_isFusion`: the tensor product of a fusion
  category is right exact.
* `TensorCat.CentralBimodule.isClosed_identity_of_isModular`: it is closed for a modular category.
* `TensorCat.CentralBimodule.not_isClosed_identity_of_mugerCenter`: it is not closed when an
  object other than sums of the unit is transparent.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

/-- In a fusion category tensoring with an object preserves finite colimits. -/
theorem preservesFiniteColimits_tensorLeft_of_isFusion (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] (X : C) :
    PreservesFiniteColimits (tensorLeft X) := by
  let _ := IsMultitensor.rigidCategory k C
  have := (tensorLeftAdjunction (ᘁX) X).isLeftAdjoint
  infer_instance

namespace CentralBimodule

variable {k : Type w} [Field k] [IsAlgClosed k] (B : LinearMonoidalCat.{w, v, max u v} k)
  [IsFusion k B.carrier] [RightRigidCategory B.carrier] [PivotalCategoryB B.carrier]
  [IsSpherical B.carrier]

/-- The identity bimodule of a modular category, for the reversed braiding, is closed. -/
theorem isClosed_identity_of_isModular [BraidedCategory B.carrier]
    (h : IsModular k (pivotalTwist B.carrier pivotalIso pivotalIso_naturality)) :
    letI : BraidedCategory B.carrier := reverseBraiding B.carrier
    haveI := preservesFiniteColimits_tensorLeft_of_isFusion k (C := B.carrier)
    IsClosed (identity B) := by
  have h1 := DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided_of_pivotalTwist h
  let _ : BraidedCategory B.carrier := reverseBraiding B.carrier
  have := preservesFiniteColimits_tensorLeft_of_isFusion k (C := B.carrier)
  have h2 : IsDeligneProduct k (identity B).functor := h1
  let _ := (identity B).monoidal
  have hZ : IsFusion k (DrinfeldCenter B.carrier) := h2.isFusion
  have : IsSemisimple B.carrier := IsMultifusion.toIsSemisimple (k := k)
  have : IsLocallyFinite k (DrinfeldCenter (identity B).carrier) := hZ.toIsLocallyFinite
  have : IsSemisimple (DrinfeldCenter (identity B).carrier) :=
    IsMultifusion.toIsSemisimple (k := k) (C := DrinfeldCenter B.carrier)
  exact h2.isDeligneTensorProduct

omit [RightRigidCategory B.carrier] [PivotalCategoryB B.carrier] [IsSpherical B.carrier] in
/-- A nonzero transparent object without maps to the unit makes the identity bimodule, for the
reversed braiding, not closed. -/
theorem not_isClosed_identity_of_mugerCenter [BraidedCategory B.carrier] {X : B.carrier}
    (hX : mugerCenter B.carrier X) (h0 : 𝟙 X ≠ 0) (h1 : Subsingleton (X ⟶ 𝟙_ B.carrier))
    (hu : 𝟙 (𝟙_ B.carrier) ≠ 0) :
    letI : BraidedCategory B.carrier := reverseBraiding B.carrier
    haveI := preservesFiniteColimits_tensorLeft_of_isFusion k (C := B.carrier)
    ¬ IsClosed (identity B) := by
  intro hP
  obtain ⟨ψ⟩ := DrinfeldCenter.nonempty_iso_tensor_of_mugerCenter hX
  rcases IsDeligneProduct.id_eq_zero_of_iso
      (IsDeligneTensorProduct.isDeligneProduct hP) (Or.inl h1) ψ with h | h
  · exact h0 h
  · exact hu h

end CentralBimodule

end TensorCat
