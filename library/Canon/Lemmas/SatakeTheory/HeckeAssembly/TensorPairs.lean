import Canon.Lemmas.FoundationalLemmas.UnitAndTensor
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorCalculus

/-!
# Tensor products of pairs of families

The tensor product of a symmetric monoidal infinity-category, as a functor of two variables, gives
the pointwise tensor products of two families.

## Main results

* `SatakeTheory.exists_isPointwiseTensorOf_pair`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
    (underlying C.proj : SSet.{u})}

/-- An associated functor gives transports. -/
theorem isTransport_comp_of_isAssociatedFunctor {X S K : SSet.{u}} {p : X ⟶ S} {s t : S _⦋0⦌}
    {f : Edge s t} {F : (fibre p s : SSet.{u}) ⟶ fibre p t} (hF : IsAssociatedFunctor p f F)
    (y : K ⟶ (fibre p s : SSet.{u})) : ∃ h, IsTransport p f y (y ≫ F) h := by
  obtain ⟨h, hh, h₀, h₁⟩ := hF
  refine ⟨y ▷ Δ[1] ≫ h, isCoCartesianTransformation_comp_left hh y, ?_, ?_⟩
  · rw [ι₀_comp_assoc, h₀]
  · rw [ι₁_comp_assoc, h₁, Category.assoc]

/-- **The tensor product of two families** is their pointwise tensor product. -/
theorem exists_isPointwiseTensorOf_pair (hT : C.IsTensorProduct T) {K : SSet.{u}}
    {P Q b : K ⟶ (underlying C.proj : SSet.{u})}
    (hb : AreNaturallyEquivalent (lift P Q ≫ T) b) :
    ∃ x r t, IsPointwiseTensorOf C.proj ![P, Q] x r b t := by
  have hC := C.isSymmetricMonoidal
  have hq := hC.isCoCartesianFibration
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨x, r, h⟩ := exists_tupleTransports C.proj ![P, Q]
  obtain ⟨F, G, hF, hG, hFG⟩ := id hT
  obtain ⟨t, ht⟩ := isTransport_comp_of_isAssociatedFunctor hF x
  have h₁ (i) : AreNaturallyEquivalent (x ≫ G i) (![P, Q] i) :=
    have ⟨_, hi⟩ := isTransport_comp_of_isAssociatedFunctor (hG i) x
    hi.areNaturallyEquivalent hq (h i)
  have e := FoundationalLemmas.areNaturallyEquivalent_tensor_fold hT hF (hG 0) (hG 1) (h₁ 0) (h₁ 1)
  obtain ⟨t', ht'⟩ := ht.exists_of_target hq.1 (e.symm.trans hb)
  exact ⟨x ≫ (fibre C.proj (NFin.pt 2)).ι, r, t',
    ⟨by rw [Category.assoc, fibre_ι_comp, comp_const],
      fun i => (h i).2.1, fun i => (h i).2.2, fun i => (h i).1⟩,
    ⟨ht'.2.1, ht'.2.2, ht'.1.1⟩, ht'.1⟩

end SatakeTheory
