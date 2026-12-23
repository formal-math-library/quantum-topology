/-
A crossed endofunctor of the representations of a commutative group with the identity as functor.
-/
import Canon.TensorCat.Gauging.CrossedFunctor
import Canon.Lemmas.TensorCat.GCrossed.OfBraided
import Canon.Lemmas.TensorCat.GradedFamily
import Canon.Lemmas.TensorCat.GradedFamilyExamples
import Canon.Lemmas.TensorCat.Gauging.RepCentral

/-!
# The twisted identity

* `TensorCat.BraidedGCrossedFusion.repTrivial`: the representations of a commutative group, in
  degree `1`, with the trivial action.
* `TensorCat.BraidedGCrossedFusion.twisted`: the identity functor with `η_g` the action of `g`.
* `TensorCat.BraidedGCrossedFusion.withTrivialStructure`: a representation with the trivial
  equivariant structure.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace TensorCat.BraidedGCrossedFusion

open BraidedFusionContainingRep (centralIso centralIso_isMonoidal)

variable {k : Type u} [Field k] {G : Type u} [CommGroup G] [Finite G] [NeZero (Nat.card G : k)]

variable (k G) in
/-- The representations of a commutative group, all in degree `1`, with the trivial action. -/
def repTrivial : BraidedGCrossedFusion.{u, u, u, u + 1} k G where
  carrier := Rep.FinDim k G
  isFusion := Equivariant.isFusion_repFinDim k G
  crossed :=
    have : IsFusion k (Rep.FinDim k G) := Equivariant.isFusion_repFinDim k G
    have : MonoidalPreadditive (Rep.FinDim k G) := IsMultitensor.monoidalPreadditiveB (k := k)
    BraidedGCrossed.ofBraided k
      { component := GradedFamily.trivialFamily G (Rep.FinDim k G)
        tensor_mem := GradedFamily.trivialFamily_tensor_mem
        eq_zero_of_ne := GradedFamily.trivialFamily_eq_zero_of_ne
        unit_mem := GradedFamily.trivialFamily_unit_mem
        exists_decomposition := GradedFamily.trivialFamily_exists_decomposition
        biproduct_mem := GradedFamily.trivialFamily_biproduct_mem
        isClosedUnderIsomorphisms :=
          GradedFamily.isClosedUnderIsomorphisms _ GradedFamily.trivialFamily_biproduct_mem
        isClosedUnderKernels :=
          GradedFamily.isClosedUnderKernels _ GradedFamily.trivialFamily_biproduct_mem
            GradedFamily.trivialFamily_eq_zero_of_ne GradedFamily.trivialFamily_exists_decomposition
        isClosedUnderCokernels :=
          GradedFamily.isClosedUnderCokernels _ GradedFamily.trivialFamily_biproduct_mem
            GradedFamily.trivialFamily_eq_zero_of_ne GradedFamily.trivialFamily_exists_decomposition
        monoidalPreadditive := inferInstance }
      (fun g h X hX => hX.imp (fun h1 => by rw [h1, mul_one, mul_inv_cancel]) id)

/-- The identity functor with `η_g` the action of `g` on each representation. -/
def twisted : repTrivial k G ⟶ repTrivial k G where
  functor := 𝟭 _
  isTensorFunctor := IsTensorFunctor.id k _
  map_component _ _ h := h
  η g := centralIso g fun h => mul_comm h g
  η_monoidal g := centralIso_isMonoidal g _
  η_γ g h V := ObjectProperty.hom_ext _ (Rep.hom_ext (by
    ext x
    change V.obj.ρ h (V.obj.ρ g x) = V.obj.ρ (g * h) x
    rw [mul_comm g h, map_mul]
    rfl))
  map_braiding g X hX Y := by
    rcases (show g = 1 ∨ Limits.IsZero X from hX) with rfl | h0
    · have hu : (centralIso (k := k) (1 : G) fun h => mul_comm h 1).hom.app Y = 𝟙 Y :=
        ObjectProperty.hom_ext _ (Rep.hom_ext (by
          ext x
          change Y.obj.ρ 1 x = x
          rw [map_one]; rfl))
      rw [hu]
      have key : ∀ A B : Rep.FinDim k G,
          (β_ A B).hom ≫ 𝟙 _ ≫ 𝟙 B ▷ A = 𝟙 _ ≫ (β_ A B).hom := fun A B => by simp
      exact key X Y
    · refine Limits.IsZero.eq_of_src ?_ _ _
      exact (Limits.IsZero.iff_id_eq_zero _).2 ((id_whiskerRight X Y).symm.trans
        ((congrArg (· ▷ Y) ((Limits.IsZero.iff_id_eq_zero X).1 h0)).trans
          (MonoidalPreadditive.zero_whiskerRight (C := Rep.FinDim k G))))

/-- A representation with the trivial equivariant structure. -/
def withTrivialStructure (V : Rep.FinDim k G) : Equivariant (repTrivial k G).crossed.action where
  obj := V
  u _ := Iso.refl _
  comm _ _ := rfl

end TensorCat.BraidedGCrossedFusion

end
