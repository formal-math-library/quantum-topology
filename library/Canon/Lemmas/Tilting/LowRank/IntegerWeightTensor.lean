/-
Products of objects of the category of a quantum group that have no integer weights.
-/
import Canon.Lemmas.Tilting.LowRank.IntegerWeight

/-!
# Products of objects without integer weights

* `Tilting.quantumGroupCategory.integerWeight_tensor`: if the root lattice has index at most two in
  the weight lattice, the product of two simple objects without integer weights has integer weights.
-/

open CategoryTheory MonoidalCategory QuantumGroup

universe v

namespace Tilting

variable {I : Type v} [Fintype I] (C : CartanDatum I) (ζ : ℂˣ)

/-- **Products of simple objects without integer weights.**  If the root lattice has index at most
two, the product of two such objects has integer weights. -/
theorem quantumGroupCategory.integerWeight_tensor (hC : C.IsSimple)
    (h1 : ¬ C.lacingNumber ∣ orderOf (ζ ^ 2) → C.coxeterNumber ≤ orderOf (ζ ^ 2))
    (h2 : C.lacingNumber ∣ orderOf (ζ ^ 2) →
      C.dualCoxeterNumber ≤ orderOf (ζ ^ 2) / C.lacingNumber)
    (hQ : ∀ x y : I → ℤ, x ∉ AddSubgroup.closure (Set.range C.simpleRoot) →
      y ∉ AddSubgroup.closure (Set.range C.simpleRoot) →
        x + y ∈ AddSubgroup.closure (Set.range C.simpleRoot))
    {X Y : quantumGroupCategory C ζ} (hX : Simple X) (hY : Simple Y)
    (hX' : ¬ quantumGroupCategory.integerWeight C ζ X)
    (hY' : ¬ quantumGroupCategory.integerWeight C ζ Y) :
    quantumGroupCategory.integerWeight C ζ (X ⊗ Y) := by
  obtain ⟨-, -, -, hE⟩ := quantumGroupCategory.isFusion C ζ hC h1 h2
  have hmon := isMonoidal_isTilting_of_isFiniteType C ζ hC.1
  -- the weights of an indecomposable module are congruent to its highest weight
  have key : ∀ {X : quantumGroupCategory C ζ}, Simple X →
      ¬ quantumGroupCategory.integerWeight C ζ X →
      ∃ T : (quantumGroupCategory.tilting C ζ).FullSubcategory, isTilting C ζ T.obj ∧
        Nonempty (X ≅ (quantumGroupCategory.functor C ζ).obj T) ∧
        ∀ y, RestrictedUq.weightSpace T.obj.ρ y ≠ ⊥ →
          y ∉ AddSubgroup.closure (Set.range C.simpleRoot) := fun {X} hX hX' => by
    obtain ⟨x, -, T, hT, ⟨e⟩⟩ := hE X hX
    refine ⟨T, hT.1, ⟨e⟩, fun y hy hyQ => hX' ?_⟩
    refine (quantumGroupCategory.integerWeight C ζ).prop_of_iso e.symm
      (quantumGroupCategory.integerWeight_functor_obj C ζ T hT ?_)
    have h := add_mem (AddSubmonoid.closure_le.2 AddSubgroup.subset_closure (hT.2.2.2 y hy)) hyQ
    rwa [sub_add_cancel] at h
  obtain ⟨T, hT, ⟨e⟩, hTw⟩ := key hX hX'
  obtain ⟨T', hT', ⟨e'⟩, hTw'⟩ := key hY hY'
  refine (quantumGroupCategory.integerWeight C ζ).prop_of_iso (e ⊗ᵢ e').symm
    ⟨(quantumGroupCategory.functor C ζ).obj (T ⊗ T'),
      (quantumGroupCategory.integerWeight.representation_iff C ζ hC.1 _).2
        ⟨hmon.prop_tensor _ _ hT hT', fun y hy => ?_⟩, ⟨Iso.refl _⟩⟩
  obtain ⟨a, b, ha, hb, rfl⟩ :=
    RestrictedUq.exists_add_eq_of_weightSpace_tensorRep_ne_bot hT.1 hT'.1 hy
  exact hQ a b (hTw a ha) (hTw' b hb)

end Tilting
