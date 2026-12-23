/-
A Lagrangian subcategory of the centre yields a pointed dual category.
-/
import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.TensorCat.GroupTheoretical.GeneratedIndecomposable
import Canon.Lemmas.TensorCat.GroupTheoretical.LagrangianTrivialization
import Canon.Lemmas.TensorCat.GroupTheoretical.TrivializedPointed
import Canon.Lemmas.TensorCat.MoritaUniverse
import Canon.Lemmas.TensorCat.PointedEquivalence
import Canon.Lemmas.TensorCat.PointedVecG
import Canon.Lemmas.TensorCat.SmallModel
import Canon.TensorCat.GroupTheoretical
import Canon.TensorCat.OppositeDualCategory
import Canon.TensorCat.VecG

/-!
# Recognition of group-theoretical categories

* `TensorCat.GroupTheoretical.exists_pointed_dual`: a fusion category whose centre has a
  Lagrangian subcategory has a finite semisimple indecomposable module category whose dual
  category is a pointed fusion category.
* `TensorCat.GroupTheoretical.exists_vecG_dual`: such a category is categorically Morita
  equivalent to some `Vec_G^ω`, through an indecomposable module category, and is
  group-theoretical.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v u v₂ u₂

namespace TensorCat.GroupTheoretical

open scoped CategoryTheory.RightMod

section Generated

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M]

/-- A semisimple exact module category over a fusion category whose dual is a fusion category is
indecomposable. -/
theorem isIndecomposableModuleCategory_of_isFusion [IsFusion k C] [IsExactModuleCategory k C M]
    [IsSemisimple M] (hD : IsFusion k (ModuleEnd k C M)) :
    IsIndecomposableModuleCategory C M := by
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ (ModuleEnd k C M)))) := hD.unit_end
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  obtain ⟨s, hs⟩ := Ostrik.exists_simple k (inferInstance : IsSemisimple M) hunit
  refine isIndecomposableModuleCategory_of_generated s _ (isZero_zero M) (id_nonzero s) ?_
    (fun c => ?_) (Ostrik.exists_retract_action_of_simple k inferInstance hunit s hs)
  · intro p hp
    by_cases h0 : p = 0
    · exact Or.inl h0
    · have := isIso_of_hom_simple h0
      exact Or.inr ((cancel_epi p).1 (hp.trans (Category.comp_id p).symm))
  · have : (actionLeft M c).Additive :=
      ⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := k) c f g⟩
    exact (actionLeft M c).map_isZero (isZero_zero M)

end Generated

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFusion k C]

attribute [local instance] RightModuleDual.actionLinear

/-- A fusion category whose centre has a Lagrangian subcategory has a finite semisimple
indecomposable exact module category whose dual category is a pointed fusion category, with a
model of that category in the universes of morphisms of the given one. -/
theorem exists_pointed_dual (E : ObjectProperty (DrinfeldCenter C))
    (hE : IsLagrangianSubcategory k E) :
    ∃ (M : Type max u v) (_ : Category.{v} M) (_ : Preadditive M) (_ : Linear k M)
      (_ : MonoidalLeftAction C M) (_ : IsExactModuleCategory k C M),
      IsFiniteAbelian k M ∧ IsSemisimple M ∧ IsIndecomposableModuleCategory C M ∧
        ∃ (D : Type max u v) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
          (_ : MonoidalCategory D),
          IsFusion k D ∧ IsPointed D ∧ IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ := by
  have := hE.isMonoidal
  obtain ⟨K, _, _, e, he, -⟩ := hE.isTannakian
  let _ := inverseBraided e
  let F : FDRep k K ⥤ Center C := e.inverse ⋙ E.ι
  let _ : F.Braided := (inferInstance : (e.inverse ⋙ E.ι).Braided)
  have hinv : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have : (F ⋙ Center.forget C).Additive :=
    (inferInstance : ((e.inverse ⋙ E.ι) ⋙ DrinfeldCenter.forget C).Additive)
  have hfaith : (F ⋙ Center.forget C).Faithful :=
    (inferInstance : ((e.inverse ⋙ E.ι) ⋙ DrinfeldCenter.forget C).Faithful)
  obtain ⟨B, _, hB, hconn, hT⟩ := exists_trivializing_algebra (k := k) F hfaith
  obtain ⟨R⟩ := (inferInstance : IsMultitensor k C).rigid
  have := IsMultitensor.hasCoequalizers k C
  have := fun X : C => IsMultitensor.preservesColimits_tensorLeft (k := k) X
  have := fun X : C => IsMultitensor.preservesColimits_tensorRight (k := k) X
  have hM : IsFiniteAbelian k (CategoryTheory.RightMod C B) :=
    RightModuleDual.isFiniteAbelian k hB
  have hss : IsSemisimple (CategoryTheory.RightMod C B) := RightModuleDual.isSemisimple k hB
  have hcolim : ∀ c : C, PreservesFiniteColimits (actionLeft (CategoryTheory.RightMod C B) c) :=
    fun c => preservesFiniteColimits_actionLeft _ c
  obtain ⟨-, hfus⟩ := RightModuleDual.isFusion_moduleEnd k hB hconn
  obtain ⟨D, _, _, _, _, hD, hDe⟩ :=
    RightModuleDual.exists_isFusion_isTensorEquivalent k hB hconn
  have hZ : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hex := isExactModuleCategory_of_isSemisimple k C (CategoryTheory.RightMod C B)
  have T : ∀ X : DrinfeldCenter C, E X →
      Trivialized k (CategoryTheory.RightMod C B) X := fun X hX => by
    refine (Trivialized.nonempty_of_iso (M := CategoryTheory.RightMod C B)
      (E.ι.mapIso (e.unitIso.app ⟨X, hX⟩)) (hT (e.functor.obj ⟨X, hX⟩)).some).some
  have hpt : IsPointed (ModuleEnd k C (CategoryTheory.RightMod C B)) := by
    refine isPointed_moduleEnd_of_trivialized E (fun S hS => ?_) T fun a b ha hb => ?_
    · rwa [hE.centralizer_eq] at hS
    · obtain ⟨V, i, r, hir⟩ := Ostrik.exists_retract_action_of_simple k hss hfus.unit_end a ha b
      refine ⟨V, r, fun h0 => hb ((IsZero.iff_id_eq_zero b).2 ?_)⟩
      rw [← hir, h0, comp_zero]
  exact ⟨CategoryTheory.RightMod C B, inferInstance, inferInstance, inferInstance, inferInstance,
    hex, hM, hss, isIndecomposableModuleCategory_of_isFusion hfus, D, inferInstance, inferInstance,
    inferInstance, inferInstance, hD, IsPointed.of_isTensorEquivalent hDe (isPointed_mop hpt), hDe⟩

/-- A fusion category whose centre has a Lagrangian subcategory is Morita equivalent to some
`Vec_G^ω`, through an indecomposable module category, and is group-theoretical. -/
theorem exists_vecG_dual (E : ObjectProperty (DrinfeldCenter C))
    (hE : IsLagrangianSubcategory k E) :
    (∃ (G : Type) (_ : Group G) (_ : Finite G) (ω : groupCohomology.mulCocycles₃ G kˣ),
      IsMoritaEquivalent k C (VecG k ω) ∧
        ∃ (M : Type max u v) (_ : Category.{v} M) (_ : Preadditive M) (_ : Linear k M)
          (_ : MonoidalLeftAction C M) (_ : IsModuleCategory k C M),
          IsFiniteAbelian k M ∧ IsSemisimple M ∧ IsIndecomposableModuleCategory C M ∧
            IsTensorEquivalent k (VecG k ω) (oppositeDualCat k C M)) ∧
      IsGroupTheoretical k C := by
  obtain ⟨M, _, _, _, _, _, hfin, hss, hind, D, _, _, _, _, hD, hpt, hDe⟩ :=
    exists_pointed_dual k C E hE
  constructor
  · obtain ⟨D₀, _, _, _, _, hD₀, hD₀e⟩ :=
      exists_small_isFusion_isTensorEquivalent.{w, v, 0} k D
    obtain ⟨G, _, _, ω, hω⟩ := exists_isTensorEquivalent_vecG_of_isPointed (k := k)
      (IsPointed.of_isTensorEquivalent hD₀e hpt)
    exact ⟨G, inferInstance, inferInstance, ω,
      IsMoritaEquivalent.of_isExactModuleCategory_of_isFusion (hω.isTensor_iff.2 inferInstance) M
        (hω.trans (hD₀e.trans hDe)), M, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, hfin, hss, hind, hω.trans (hD₀e.trans hDe)⟩
  · obtain ⟨D₁, _, _, _, _, hD₁, hD₁e⟩ :=
      exists_small_isFusion_isTensorEquivalent.{w, v, u} k D
    exact ⟨inferInstance, D₁, inferInstance, inferInstance, inferInstance, inferInstance, hD₁,
      IsPointed.of_isTensorEquivalent hD₁e hpt,
      IsMoritaEquivalent.of_isExactModuleCategory_of_isFusion inferInstance M (hD₁e.trans hDe)⟩

end TensorCat.GroupTheoretical
