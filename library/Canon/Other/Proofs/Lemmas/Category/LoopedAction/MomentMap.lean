import Canon.Other.Proofs.Lemmas.Category.LoopedAction.Contraction
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.InternalEnd
import Canon.Other.Proofs.Lemmas.Category.Coend.Algebra

/-!
# The moment map of a looped action

The evaluations make the unit object a target of the coend algebra, its counit. For a looped action
and an object `O` the contractions on `O` give an algebra map from the coend algebra to the internal
endomorphisms of `O`.

## Main definitions

* `Canon.CoendAlgebra.counit`: the counit.
* `Canon.LoopedAction.momentMap`: the moment map at an object.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon

universe v u vE uE

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- The map out of the coend algebra given by the evaluations. -/
def CoendAlgebra.counitHom (F : CoendAlgebra A) : F.pt ⟶ 𝟙_ A :=
  (F.isUniversal (CoendCowedge.evaluations A)).choose

@[reassoc]
theorem CoendAlgebra.ι_counitHom (F : CoendAlgebra A) (V : A) [HasRightDual V] :
    F.ι V ≫ F.counitHom = ε_ V (Vᘁ : A) :=
  (F.isUniversal (CoendCowedge.evaluations A)).choose_spec.1 V

/-- The counit of the coend algebra. -/
def CoendAlgebra.counit (F : CoendAlgebra A) : F.toMon ⟶ Mon.trivial A where
  hom := F.counitHom
  isMonHom_hom := letI := F.monObj
    { one_hom := by
        show F.monObj.one ≫ F.counitHom = 𝟙 (𝟙_ A)
        rw [F.one_ι, Category.assoc, F.ι_counitHom,
          show ε_ (𝟙_ A) ((𝟙_ A)ᘁ : A) = (ρ_ (𝟙_ A)).hom from rfl, ← unitors_equal,
          Iso.inv_hom_id]
      mul_hom := by
        refine F.tensor_hom_ext _ _ fun V W _ _ => ?_
        show (F.ι V ⊗ₘ F.ι W) ≫ F.monObj.mul ≫ F.counitHom =
          (F.ι V ⊗ₘ F.ι W) ≫ (F.counitHom ⊗ₘ F.counitHom) ≫ (λ_ (𝟙_ A)).hom
        rw [← Category.assoc, F.mul_ι, tensorHom_comp_tensorHom_assoc, F.ι_counitHom,
          F.ι_counitHom, ← coendMulComponent_evaluation]
        exact (Category.assoc _ _ _).trans (congrArg (coendMulComponent V W ≫ ·)
          (@CoendAlgebra.ι_counitHom A _ _ _ F (V ⊗ W) hasRightDualTensor)) }

variable {E : Type uE} [Category.{vE} E]

attribute [local instance] endofunctorMonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal RightActionEnd

namespace LoopedAction

variable {act : A ⥤ E ⥤ E} [act.Monoidal] (L : LoopedAction act) {O : E} {G : E ⥤ A}
  (adj : act.flip.obj O ⊣ G) (F : CoendAlgebra A)

/-- The contractions on `O`, as maps into its internal endomorphisms. -/
def momentCowedge : CoendCowedge A where
  pt := G.obj O
  ι V := transpose adj (L.contraction O V)
  dinatural g := hom_ext adj (by
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, transpose_ev,
      L.contraction_dinatural O g])

/-- The map out of the coend algebra given by the contractions on `O`. -/
def momentHom : F.pt ⟶ G.obj O :=
  (F.isUniversal (L.momentCowedge adj)).choose

@[reassoc]
theorem ι_momentHom (V : A) [HasRightDual V] :
    F.ι V ≫ L.momentHom adj F = transpose adj (L.contraction O V) :=
  (F.isUniversal (L.momentCowedge adj)).choose_spec.1 V

/-- The moment map of the looped action at `O`. -/
def momentMap : F.toMon ⟶ algebra adj where
  hom := L.momentHom adj F
  isMonHom_hom := letI := F.monObj
    { one_hom := hom_ext adj (by
        show (act.map (F.monObj.one ≫ L.momentHom adj F)).app O ≫ ev adj O =
          (act.map (one adj)).app O ≫ ev adj O
        rw [F.one_ι, Category.assoc, L.ι_momentHom, Functor.map_comp, NatTrans.comp_app,
          Category.assoc, transpose_ev, L.contraction_unit, one, transpose_ev])
      mul_hom := by
        refine F.tensor_hom_ext _ _ fun V W _ _ => hom_ext adj ?_
        show (act.map ((F.ι V ⊗ₘ F.ι W) ≫ F.monObj.mul ≫ L.momentHom adj F)).app O ≫ ev adj O =
          (act.map ((F.ι V ⊗ₘ F.ι W) ≫ (L.momentHom adj F ⊗ₘ L.momentHom adj F) ≫
            actOn adj O)).app O ≫ ev adj O
        have hm : (F.ι V ⊗ₘ F.ι W) ≫ F.monObj.mul ≫ L.momentHom adj F =
            coendMulComponent V W ≫
              transpose adj (@contraction A _ _ _ E _ act _ L O (V ⊗ W) hasRightDualTensor) :=
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (F.mul_ι V W)).trans
            ((Category.assoc _ _ _).trans (congrArg (coendMulComponent V W ≫ ·)
              (@LoopedAction.ι_momentHom A _ _ _ E _ act _ L O G adj F (V ⊗ W)
                hasRightDualTensor))))
        refine Eq.trans (congrArg (fun t => (act.map t).app O ≫ ev adj O) hm) ?_
        rw [Functor.map_comp, NatTrans.comp_app, Category.assoc]
        refine Eq.trans (congrArg (fun t => (act.map (coendMulComponent V W)).app O ≫ t)
          (transpose_ev adj _)) ?_
        rw [L.contraction_mul, tensorHom_comp_tensorHom_assoc, L.ι_momentHom, L.ι_momentHom,
          tensorHom_def]
        simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, actOn_ev]
        rw [← δ_naturalityᵣ_assoc, ← δ_naturalityₗ_assoc, ← NatTrans.naturality_assoc,
          transpose_ev, ← Functor.map_comp_assoc, transpose_ev] }

theorem momentMap_ι_ev (V : A) [HasRightDual V] :
    (act.map (F.ι V ≫ (L.momentMap adj F).hom)).app O ≫ ev adj O = L.contraction O V :=
  (congrArg (fun t => (act.map t).app O ≫ ev adj O) (L.ι_momentHom adj F V)).trans
    (transpose_ev adj _)

end LoopedAction

end Canon

end
