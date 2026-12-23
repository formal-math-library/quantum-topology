/-
The negligible tensor ideal of the category of a quantum group.
-/
import Canon.Tilting.QuantumGroupCategory
import Canon.TensorCat.NegligibleIdeal
import Canon.Lemmas.TensorCat.OfTraceQuotient
import Canon.Lemmas.TensorCat.TensorIdeal

/-!
# The negligible tensor ideal of the category of a quantum group

The quantum trace on the tensor products of tilting modules is cyclic.  The members of the
tensor ideal `Tilting.quantumGroupCategory.negligible C ζ` are negligible, every tensor ideal
whose members are negligible is contained in it, and it is the tensor ideal of the cyclic trace,
`TensorIdeal.ofTrace`: a homomorphism `f` belongs to it exactly when the quantum trace of
`(W ⊗ f ⊗ Z) ≫ g` vanishes for all objects `W`, `Z` and all `g`.  Hence the quantum trace is
well defined on the classes of endomorphisms in the category of the quantum group.
-/

universe v u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- The quantum trace is cyclic: `f ≫ g` and `g ≫ f` have the same quantum trace. -/
theorem quantumGroupCategory.trace_comp_comm
    {X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ X) :
    quantumGroupCategory.trace C ζ X (f ≫ g) = quantumGroupCategory.trace C ζ Y (g ≫ f) := by
  change LinearMap.trace k X.obj.V (X.obj.ρ _ ∘ₗ (g.hom.1 ∘ₗ f.hom.1)) =
    LinearMap.trace k Y.obj.V (Y.obj.ρ _ ∘ₗ (f.hom.1 ∘ₗ g.hom.1))
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, f.hom.2,
    LinearMap.comp_assoc]

/-- A tensor ideal whose members are negligible is contained in the negligible tensor ideal. -/
theorem quantumGroupCategory.le_negligible
    (J : TensorIdeal k (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (hJ : ∀ (X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory) (f : X ⟶ Y),
      f ∈ J.hom X Y → ∀ g : Y ⟶ X, quantumGroupCategory.trace C ζ X (f ≫ g) = 0)
    (X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory) :
    J.hom X Y ≤ (quantumGroupCategory.negligible C ζ).hom X Y :=
  le_iSup (fun J : {J : TensorIdeal k (quantumGroupCategory.tilting C ζ).FullSubcategory |
    ∀ (X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory) (f : X ⟶ Y),
      f ∈ J.hom X Y → ∀ g : Y ⟶ X, quantumGroupCategory.trace C ζ X (f ≫ g) = 0} =>
    J.1.hom X Y) ⟨J, hJ⟩

/-- The members of the negligible tensor ideal are negligible: the quantum trace of `f ≫ g`
vanishes for every `g` in the opposite direction. -/
theorem quantumGroupCategory.trace_comp_eq_zero_of_mem_negligible
    {X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory} {f : X ⟶ Y}
    (hf : f ∈ (quantumGroupCategory.negligible C ζ).hom X Y) (g : Y ⟶ X) :
    quantumGroupCategory.trace C ζ X (f ≫ g) = 0 := by
  refine Submodule.iSup_induction _
    (motive := fun f => quantumGroupCategory.trace C ζ X (f ≫ g) = 0) hf
    (fun J a ha => J.2 X Y a ha g) ?_ (fun a b ha hb => ?_)
  · rw [Limits.zero_comp, map_zero]
  · rw [Preadditive.add_comp, map_add, ha, hb, add_zero]

/-- The negligible tensor ideal is the tensor ideal of the quantum trace. -/
theorem quantumGroupCategory.negligible_eq_ofTrace :
    quantumGroupCategory.negligible C ζ =
      TensorIdeal.ofTrace (fun X => quantumGroupCategory.trace C ζ X)
        (quantumGroupCategory.trace_comp_comm C ζ) := by
  refine TensorIdeal.ext' fun X Y => le_antisymm (iSup_le fun J f hf W Z g => ?_) ?_
  · exact J.2 _ _ _ (J.1.whiskerRight_mem (J.1.whiskerLeft_mem W hf) Z) g
  · exact quantumGroupCategory.le_negligible C ζ _
      (fun X Y f hf g => TensorIdeal.ofTrace_trace_comp_eq_zero _ _ hf g) X Y

/-- A homomorphism `f` belongs to the negligible tensor ideal exactly when the quantum trace of
`(W ⊗ f ⊗ Z) ≫ g` vanishes for all objects `W`, `Z` and all `g`. -/
theorem quantumGroupCategory.mem_negligible_iff
    {X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory} (f : X ⟶ Y) :
    f ∈ (quantumGroupCategory.negligible C ζ).hom X Y ↔
      ∀ (W Z : (quantumGroupCategory.tilting C ζ).FullSubcategory)
        (g : (W ⊗ Y) ⊗ Z ⟶ (W ⊗ X) ⊗ Z),
        quantumGroupCategory.trace C ζ _ ((W ◁ f) ▷ Z ≫ g) = 0 := by
  rw [quantumGroupCategory.negligible_eq_ofTrace]
  rfl

/-- Objects whose classes are isomorphic in the category of the quantum group have identities of
the same quantum trace. -/
theorem quantumGroupCategory.trace_id_eq_of_iso
    {X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory}
    (e : (quantumGroupCategory.functor C ζ).obj X ≅ (quantumGroupCategory.functor C ζ).obj Y) :
    quantumGroupCategory.trace C ζ X (𝟙 X) = quantumGroupCategory.trace C ζ Y (𝟙 Y) := by
  have key : ∀ N : TensorIdeal k (quantumGroupCategory.tilting C ζ).FullSubcategory,
      N = TensorIdeal.ofTrace (fun X => quantumGroupCategory.trace C ζ X)
        (quantumGroupCategory.trace_comp_comm C ζ) →
      (N.quotientFunctor.obj X ≅ N.quotientFunctor.obj Y) →
      quantumGroupCategory.trace C ζ X (𝟙 X) = quantumGroupCategory.trace C ζ Y (𝟙 Y) := by
    rintro _ rfl e
    exact TensorIdeal.ofTrace_trace_id_eq_of_iso _ _ e
  exact key _ (quantumGroupCategory.negligible_eq_ofTrace C ζ) e

/-- An object whose identity has non-zero quantum trace is not a zero object of the category of
the quantum group. -/
theorem quantumGroupCategory.not_isZero_obj_of_trace_ne_zero
    {X : (quantumGroupCategory.tilting C ζ).FullSubcategory}
    (h : quantumGroupCategory.trace C ζ X (𝟙 X) ≠ 0) :
    ¬ Limits.IsZero ((quantumGroupCategory.functor C ζ).obj X) := by
  intro hz
  have h0 : (quantumGroupCategory.functor C ζ).map (𝟙 X) = 0 := hz.eq_of_src _ _
  have h1 := quantumGroupCategory.trace_comp_eq_zero_of_mem_negligible C ζ
    ((TensorIdeal.quotientFunctor_map_eq_zero_iff _ (𝟙 X)).1 h0) (𝟙 X)
  rw [Category.comp_id] at h1
  exact h h1

end Tilting
