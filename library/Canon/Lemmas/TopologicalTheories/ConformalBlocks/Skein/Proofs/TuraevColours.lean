/-
The colours of the labels in Turaev's construction of a modular functor.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Readout.Sphere
import Canon.Lemmas.DefectTQFT.RT.IsModular

/-!
# The colours of Turaev's construction are simple

The sphere with two marked points has a space of dimension one when their labels are dual to each
other and none otherwise.  In the field theory this space is that of the morphisms from the unit
into the product of the two colours, so the colours are simple objects, no two of them isomorphic.

## Main results

* `FarTopology.ConformalBlocks.IsTuraevModularFunctor.finrank_hom_colour`
* `FarTopology.ConformalBlocks.IsTuraevModularFunctor.isSimpleObject_colour`
-/

open BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory
open scoped Manifold

noncomputable section

namespace FarTopology.ConformalBlocks

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] [Linear ℂ C] {Λ : Type} [ModularFunctor.LabelSet Λ] [Finite Λ]
  {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ} {col : Λ → C} {V : BordismB.ModularFunctor Λ}

/-- Turaev's construction needs a modular category and a square root of its dimension. -/
theorem IsTuraevModularFunctor.isModular_and_sq_eq (hV : IsTuraevModularFunctor θ D col V) :
    TensorCat.IsModular ℂ θ ∧ D ^ 2 = TensorCat.premodularDim ℂ θ :=
  let ⟨obj, map, m, η, hZ, _⟩ := hV
  (⟨obj, map, m, η, hZ⟩ : DefectTQFT.RTTheory ℂ θ D).isModular_and_sq_eq

open Classical in
/-- The morphisms between the colours of two labels. -/
theorem IsTuraevModularFunctor.finrank_hom_colour (hV : IsTuraevModularFunctor θ D col V)
    (a b : Λ) : Module.finrank ℂ (col a ⟶ col b) = if a = b then 1 else 0 := by
  obtain ⟨hθ, hD⟩ := hV.isModular_and_sq_eq
  obtain ⟨obj, map, m, η, hZ, δ, e, φ, -⟩ := hV
  obtain ⟨rigid⟩ := hθ.1.1.rigid
  obtain ⟨_, rfl⟩ := hθ.1.1.abelian
  have := hθ.1.1.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hθ.1.1.monoidalLinear
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  obtain ⟨_, -⟩ := hθ.2
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  let a' := ModularFunctor.LabelSet.dual a
  let l : Fin 2 → Λ := ![b, a']
  obtain ⟨r⟩ := Skein.nonempty_readout hθ hD hZ δ col l
  let n := standardNumbering 2
  have hn : n 1 ≠ n 0 := fun h => by simpa using n.injective h
  have hall : ∀ z, z = n 1 ∨ z = n 0 := fun z => by
    obtain ⟨i, rfl⟩ := n.surjective z
    fin_cases i
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hs := V.finrank_sphere_two (standardPoints 2) (standardRay 2) (fun p => l (n.symm p)) _ _
    hn hall
  simp only [Equiv.symm_apply_apply] at hs
  have h1 : Module.finrank ℂ (𝟙_ C ⟶ TensorCat.tensorWord [col a', col b]) =
      if a = b then 1 else 0 := by
    refine ((e (standardLabeled l)).trans r).finrank_eq.symm.trans ?_
    split_ifs with h
    · exact hs.1 (congrArg _ h)
    · exact hs.2 fun h' => h ((ModularFunctor.LabelSet.dual_dual a).symm.trans
        ((congrArg ModularFunctor.LabelSet.dual h').trans (ModularFunctor.LabelSet.dual_dual b)))
  rw [← h1]
  let E : ((col a')ᘁ ⊗ 𝟙_ C ⟶ col b) ≃ₗ[ℂ] (𝟙_ C ⟶ col a' ⊗ col b) :=
    { tensorLeftHomEquiv (𝟙_ C) (col a') ((col a')ᘁ) (col b) with
      map_add' := fun f g => by
        simp [tensorLeftHomEquiv, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]
      map_smul' := fun c f => by
        simp [tensorLeftHomEquiv, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul] }
  exact ((Linear.homCongr ℂ (φ a ≪≫ (ρ_ _).symm) (Iso.refl (col b))).trans (E.trans
    (Linear.homCongr ℂ (Iso.refl _) (whiskerLeftIso _ (ρ_ (col b)).symm)))).finrank_eq

/-- **The colours of Turaev's construction are simple objects.** -/
theorem IsTuraevModularFunctor.isSimpleObject_colour (hV : IsTuraevModularFunctor θ D col V)
    (a : Λ) : IsSimpleObject ℂ (col a) :=
  (isSimpleObject_iff_finrank (col a)).2 ((hV.finrank_hom_colour a a).trans (if_pos rfl))

end FarTopology.ConformalBlocks

end
