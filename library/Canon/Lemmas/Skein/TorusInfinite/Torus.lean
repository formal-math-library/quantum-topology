import Canon.Lemmas.Skein.TorusInfinite.TorusFunctor
import Canon.QuantumGroup.LusztigRepRibbon

/-!
# The ribbon category of a torus with trivial form

For a torus with the form `B = 0` and the homomorphism `φ = 0` the braiding of `Rep_q(G)`
exchanges the factors and the twist is the identity. So over every field that contains the ring
of definition there is a ribbon functor to the spaces graded by a finite abelian group `Γ`, with
the braiding of a bicharacter `β`, for every homomorphism from the weights to `Γ` on whose image
`β` is trivial.

## Main definitions

* `QuantumGroup.RibbonDatum.laurentClassFunctor`: the functor.

## Main results

* `QuantumGroup.RibbonDatum.laurentBraided_braiding`,
  `QuantumGroup.RibbonDatum.laurentRibbon_twist_app`: the braiding and the twist of the torus.
* `QuantumGroup.RibbonDatum.laurentClassFunctorBraided`,
  `QuantumGroup.RibbonDatum.laurentClassFunctor_map_twist`,
  `QuantumGroup.RibbonDatum.laurentClassFunctor_map_smul`: the functor is braided, keeps the twist
  and is semilinear.
-/

open CategoryTheory MonoidalCategory TensorProduct TensorCat TensorCat.VecG groupCohomology
open scoped LaurentPolynomial

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ} {D : RibbonDatum G ℤ[T;T⁻¹] q}
  (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)

namespace RibbonDatum

/-- The braiding of the ribbon category over the ring of definition. -/
@[reducible]
def laurentBraided : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) :=
  (D.laurentRibbon hD).braided

variable [IsEmpty I]

/-- For a torus with trivial form the braiding exchanges the factors. -/
theorem laurentBraided_braiding (hB : D.form = 0) (X Y : FreeLusztigRep G ℤ[T;T⁻¹] q) :
    letI := laurentBraided hD
    (β_ X Y).hom.hom.1 = (TensorProduct.comm ℤ[T;T⁻¹] X.obj.V Y.obj.V).toLinearMap :=
  LusztigRep.tensor_ext (X := X.obj) (Y := Y.obj) fun x y v hv w hw => by
    have h := (D.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent hD).exists.choose_spec.1
      X Y x y v w hv hw fun i => isEmptyElim i
    refine h.trans ?_
    rw [bicharacter, hB]
    simp
    rfl

/-- For a torus with trivial form and `φ = 0` the twist is the identity. -/
theorem laurentRibbon_twist_app (hB : D.form = 0) (hφ : D.parity = 0)
    (X : FreeLusztigRep G ℤ[T;T⁻¹] q) :
    ((D.laurentRibbon hD).twist.hom.app X : X ⟶ X) = 𝟙 X :=
  ObjectProperty.hom_ext _ (LusztigRep.hom_ext (X.obj.linearMap_ext fun x v hv => by
    have h := (D.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent hD).exists.choose_spec.2.2
      X x v hv fun i => isEmptyElim i
    refine h.trans ?_
    rw [bicharacter, hB, hφ]
    simp
    rfl))

variable {K : Type} [Field K] [Algebra ℤ[T;T⁻¹] K] {Γ : Type} [CommGroup Γ] [Fintype Γ]
  [DecidableEq Γ] (φ : Multiplicative Λ →* Γ) (β : Γ →* Γ →* Kˣ)

/-- Weights modulo a subgroup, on the ribbon category over the ring of definition. -/
def laurentClassFunctor : (D.laurentRibbon hD).Obj ⥤ FreeLusztigRep.ClassSpace β :=
  FreeLusztigRep.classFunctor G q φ β

instance : (laurentClassFunctor hD φ β).Additive :=
  inferInstanceAs (FreeLusztigRep.classFunctor G q φ β).Additive

/-- The functor is monoidal. -/
instance laurentClassFunctorMonoidal : (laurentClassFunctor hD φ β).Monoidal :=
  inferInstanceAs (FreeLusztigRep.classFunctor G q φ β).Monoidal

variable {β} in
/-- The functor is braided. -/
@[reducible]
def laurentClassFunctorBraided (hB : D.form = 0) (hβ : ∀ a b, β (φ a) (φ b) = 1) :
    (laurentClassFunctor hD φ β).Braided where
  braided :=
    letI := laurentBraided hD
    (FreeLusztigRep.classFunctorBraided φ hβ (laurentBraided_braiding hD hB)).braided

variable {β} in
/-- The functor keeps the twist. -/
theorem laurentClassFunctor_map_twist (hB : D.form = 0) (hφ : D.parity = 0)
    (hβ : ∀ a b, β (φ a) (φ b) = 1) (X : (D.laurentRibbon hD).Obj) :
    (laurentClassFunctor hD φ β).map ((D.laurentRibbon hD).twist.hom.app X) =
      (twist (FreeLusztigRep.classCocycle β)).hom.app ((laurentClassFunctor hD φ β).obj X) :=
  (congrArg _ (laurentRibbon_twist_app hD hB hφ X)).trans
    (((FreeLusztigRep.classFunctor G q φ β).map_id X).trans
      (FreeLusztigRep.twist_classFunctor_obj φ hβ X).symm)

omit [IsEmpty I] in
/-- The functor is semilinear. -/
theorem laurentClassFunctor_map_smul {X Y : (D.laurentRibbon hD).Obj} (a : ℤ[T;T⁻¹])
    (f : X ⟶ Y) : (laurentClassFunctor hD φ β).map (a • f) =
      algebraMap ℤ[T;T⁻¹] K a • (laurentClassFunctor hD φ β).map f :=
  FreeLusztigRep.classFunctor_map_smul φ β a f

end RibbonDatum

end QuantumGroup
