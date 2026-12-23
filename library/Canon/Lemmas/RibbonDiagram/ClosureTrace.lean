import Canon.Lemmas.RibbonDiagram.Marks
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The marked evaluation of a closure

For an object `V` of an ideal with a trace `t`, the closure of a diagram `T` with both ends
`(V, +)` has a marked evaluation on which `t` takes the value `t_V (F(T))`
(`RibbonDiagramB.exists_mem_marks_closure`).  The computation uses the cyclicity of the trace,
the partial trace property with respect to `V` and one zigzag identity; no double dual occurs.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- Closing the last factor of the endomorphism of `(V ⊗ V^*) ⊗ V` that evaluates the last two
factors, applies `f`, and creates `V ⊗ V^*` in front, gives `f` followed by the twisted
evaluation and the coevaluation. -/
theorem rightPartialTrace_zigzag (θ : 𝟭 C ≅ 𝟭 C) (V : C) (f : V ⟶ V) :
    ModifiedTrace.rightPartialTrace θ V
        (((α_ V Vᘁ V).hom ≫ V ◁ ε_ V Vᘁ ≫ (ρ_ V).hom) ≫ f ≫ (λ_ V).inv ≫ η_ V Vᘁ ▷ V) =
      f ▷ Vᘁ ≫ ModifiedTrace.twistedEvaluation θ V ≫ η_ V Vᘁ := by
  dsimp only [ModifiedTrace.rightPartialTrace]
  generalize ModifiedTrace.twistedEvaluation θ V = e
  calc
    _ = 𝟙 _ ⊗≫ V ◁ (Vᘁ ◁ η_ V Vᘁ ⊗≫ ε_ V Vᘁ ▷ Vᘁ) ⊗≫ f ▷ Vᘁ ⊗≫
          (η_ V Vᘁ ▷ (V ⊗ Vᘁ) ≫ (V ⊗ Vᘁ) ◁ e) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ V ◁ (⊗𝟙.hom) ⊗≫ f ▷ Vᘁ ⊗≫ (𝟙_ C ◁ e ≫ η_ V Vᘁ ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.coevaluation_evaluation'', whisker_exchange]
    _ = _ := by monoidal

variable {k : Type w} [CommRing k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {I : ObjectProperty C} {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

/-- A trace on an ideal takes the same value on an endomorphism `f` of an object `V` of the
ideal and on the endomorphism of `V ⊗ V^*` given by `f` on the first factor, the twisted
evaluation and the coevaluation. -/
theorem trace_whiskerRight_comp_twistedEvaluation (ht : ModifiedTrace.IsRightTrace θ I t)
    (P : I.FullSubcategory) (h : I (P.obj ⊗ P.objᘁ)) (f : P.obj ⟶ P.obj) :
    t ⟨P.obj ⊗ P.objᘁ, h⟩
        (f ▷ P.objᘁ ≫ ModifiedTrace.twistedEvaluation θ P.obj ≫ η_ P.obj P.objᘁ) = t P f := by
  have hAV : I ((P.obj ⊗ P.objᘁ) ⊗ P.obj) := (ht.2.1.2 _ _ h).1
  have hab : ((λ_ P.obj).inv ≫ η_ P.obj P.objᘁ ▷ P.obj) ≫
      ((α_ P.obj P.objᘁ P.obj).hom ≫ P.obj ◁ ε_ P.obj P.objᘁ ≫ (ρ_ P.obj).hom) = 𝟙 P.obj := by
    simp
  have h1 := ht.2.2.1 P ⟨_, hAV⟩ (f ≫ (λ_ P.obj).inv ≫ η_ P.obj P.objᘁ ▷ P.obj)
    ((α_ P.obj P.objᘁ P.obj).hom ≫ P.obj ◁ ε_ P.obj P.objᘁ ≫ (ρ_ P.obj).hom)
  have h2 := ht.2.2.2 ⟨_, h⟩ P.obj hAV
    (((α_ P.obj P.objᘁ P.obj).hom ≫ P.obj ◁ ε_ P.obj P.objᘁ ≫ (ρ_ P.obj).hom) ≫ f ≫
      (λ_ P.obj).inv ≫ η_ P.obj P.objᘁ ▷ P.obj)
  rw [rightPartialTrace_zigzag] at h2
  rw [← h2, ← h1, Category.assoc, hab, Category.comp_id]

/-- The closure of a diagram `T` with both ends coloured by an object `V` of an ideal has a
marked evaluation on which a trace `t` on the ideal takes the value `t_V (F(T))`. -/
theorem exists_mem_marks_closure (ht : ModifiedTrace.IsRightTrace θ I t) (P : I.FullSubcategory)
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (P.obj, true))
      (FreeMonoidalCategory.of (P.obj, true))) :
    ∃ φ ∈ marks θ ht.2.1 (closure T), Fac.val t φ (𝟙 (𝟙_ C)) = t P (eval θ T) := by
  have h : I (P.obj ⊗ P.objᘁ) := (ht.2.1.2 _ _ P.property).1
  refine ⟨(Fac.ofCod (I := I) (A := 𝟙_ C) h (η_ P.obj P.objᘁ)).postcomp
    ((eval θ T ≫ θ.hom.app P.obj) ▷ P.objᘁ ≫ (β_ P.obj P.objᘁ).hom ≫ ε_ P.obj P.objᘁ), ?_, ?_⟩
  · refine Or.inl ⟨Fac.ofCod (I := I) (A := 𝟙_ C) h (η_ P.obj P.objᘁ),
      Or.inr ⟨Or.inl P.property, h, rfl⟩, ?_⟩
    show (Fac.ofCod (I := I) (A := 𝟙_ C) h (η_ P.obj P.objᘁ)).postcomp
      (((eval θ T ≫ θ.hom.app P.obj) ⊗ₘ 𝟙 P.objᘁ) ≫ (β_ P.obj P.objᘁ).hom ≫ ε_ P.obj P.objᘁ) = _
    rw [tensorHom_id]
    rfl
  · have key : ∀ g : P.obj ⟶ P.obj,
        (𝟙 _ ≫ (g ≫ θ.hom.app P.obj) ▷ P.objᘁ ≫ (β_ P.obj P.objᘁ).hom ≫ ε_ P.obj P.objᘁ) ≫
          𝟙 _ ≫ η_ P.obj P.objᘁ =
        g ▷ P.objᘁ ≫ ModifiedTrace.twistedEvaluation θ P.obj ≫ η_ P.obj P.objᘁ := by
      intro g
      simp only [ModifiedTrace.twistedEvaluation, Category.id_comp, comp_whiskerRight,
        Category.assoc]
    rw [← trace_whiskerRight_comp_twistedEvaluation ht P h (eval θ T)]
    exact congrArg (t ⟨P.obj ⊗ P.objᘁ, h⟩) (key (eval θ T))

end RibbonDiagramB
