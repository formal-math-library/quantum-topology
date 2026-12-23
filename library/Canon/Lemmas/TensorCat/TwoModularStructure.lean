import Canon.Lemmas.TensorCat.DualCoendStructure
import Canon.Lemmas.TensorCat.TwoModularLegs
import Canon.TensorCat.CoendComul
import Canon.TensorCat.ThreeModular

/-!
# The Hopf algebra structure of the coend of a 2-modular category

The product, the counit and the coproduct of the coend in the cocompletion exist, and those of its
quotient `f` by the annihilator of the pairing are induced by them.
-/

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Abelian D] {ι : C ⥤ D} [ι.Monoidal]
  {θ : 𝟭 C ≅ 𝟭 C} {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ D} {f : C}
  {π : F ⟶ ι.obj f}

theorem IsTwoModular.exists_coend_structure (h : IsTwoModular k ι θ F i ω π)
    {j : ∀ X : C, X ⊗ (ᘁX : C) ⟶ f} (hj : ∀ X : C, ι.map (j X) = i X ≫ π)
    {m : f ⊗ f ⟶ f} {e : f ⟶ 𝟙_ C} {Δ : f ⟶ f ⊗ f} {w : f ⊗ f ⟶ 𝟙_ C} (hm : IsLegMul j m)
    (he : ∀ X : C, j X ≫ e = ε_ (ᘁX : C) X)
    (hΔ : ∀ X : C, j X ≫ Δ = coendComulLeg X ≫ (j X ⊗ₘ j X))
    (hw : ∀ X Y : C, (j X ⊗ₘ j Y) ≫ w = coendPairingTangle X Y) :
    let π₂ : F ⊗ F ⟶ ι.obj (f ⊗ f) := (π ⊗ₘ π) ≫ Functor.LaxMonoidal.μ ι f f
    ∃ (hF : IsDualCoend ι F i) (mF : F ⊗ F ⟶ F) (εF : F ⟶ 𝟙_ D) (ΔF : F ⟶ F ⊗ F),
      IsDualCoendMul ι hF mF ∧ π₂ ≫ ι.map m = mF ≫ π ∧
      IsCoendCounit ι F i εF ∧ π ≫ ι.map e = εF ≫ Functor.LaxMonoidal.ε ι ∧
      IsCoendComul ι F i ΔF ∧ π ≫ ι.map Δ = ΔF ≫ π₂ ∧
      π₂ ≫ ι.map w = ω ≫ Functor.LaxMonoidal.ε ι := by
  intro π₂
  obtain ⟨⟨-, -, -, -, -, -, -, hsmall⟩, hι, ⟨hF, hω⟩, -⟩ := h
  have := hι.hasColimits
  have hl := hι.preservesColimits_tensorLeft
  have hr := hι.preservesColimits_tensorRight
  obtain ⟨mF, hmF, -⟩ := hF.existsUnique_tensorHom_comp_of_preservesColimits hl hr
    (fun X Y => Functor.LaxMonoidal.μ ι _ _ ≫ ι.map (dualCoendBraidLM X Y) ≫ i (X ⊗ Y))
    (fun A B f Y => by
      rw [Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
        ← ι.map_comp_assoc, ← ι.map_comp_assoc, hF.1.dualCoendBraidLM_left])
    fun X A B f => by
      rw [Functor.LaxMonoidal.μ_natural_right_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
        ← ι.map_comp_assoc, ← ι.map_comp_assoc, hF.1.dualCoendBraidLM_right]
  obtain ⟨εF, hεF, -⟩ := hF.2 (fun L => ι.map (ε_ (ᘁL : C) L) ≫ Functor.OplaxMonoidal.η ι)
    fun A B f => by
      rw [← ι.map_comp_assoc, ← ι.map_comp_assoc, leftAdjointMate_comp_evaluation]
  obtain ⟨ΔF, hΔF, -⟩ := hF.2 _ hF.1.coendComulLeg
  have hleg (X Y : C) : (i X ⊗ₘ i Y) ≫ π₂ = Functor.LaxMonoidal.μ ι _ _ ≫ ι.map (j X ⊗ₘ j Y) := by
    rw [← Functor.LaxMonoidal.μ_natural, hj, hj, ← tensorHom_comp_tensorHom, Category.assoc]
  refine ⟨hF, mF, εF, ΔF, (isDualCoendMul_iff_LM mF).2 hmF,
    hF.pair_hom_ext_of_preservesColimits hl hr fun X Y => ?_, ⟨hF, hεF⟩, hF.hom_ext fun X => ?_,
    ⟨hF, hΔF⟩, hF.hom_ext fun X => ?_,
    hF.pair_hom_ext_of_preservesColimits hl hr fun X Y => ?_⟩
  · rw [reassoc_of% hleg X Y, ← ι.map_comp, hm.left, reassoc_of% hmF X Y, ι.map_comp, hj]
  · rw [← reassoc_of% hj X, ← ι.map_comp, he, reassoc_of% hεF X, Functor.Monoidal.η_ε,
      Category.comp_id]
  · rw [← reassoc_of% hj X, ← ι.map_comp, hΔ, reassoc_of% hΔF X, hleg, Functor.Monoidal.δ_μ_assoc,
      ι.map_comp]
  · rw [reassoc_of% hleg X Y, ← ι.map_comp, hw, reassoc_of% hω X Y, Functor.Monoidal.η_ε,
      Category.comp_id]

end TensorCat
