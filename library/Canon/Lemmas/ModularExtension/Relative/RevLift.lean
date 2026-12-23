import Canon.Lemmas.ModularExtension.Relative.Frame

/-!
# The central embedding of local modules

Let `A` be a separable commutative algebra of a braided category `P`. The local `A`-modules, with
the reverse braiding, embed in the Drinfeld centre of the category of `A`-modules:
`TensorCat.LocalMod.revLift`. This is a central embedding (`TensorCat.LocalMod.revLift_embedding`),
its values centralize those of the central functor (`TensorCat.LocalMod.centralize_revLift`), and it
sends the free local modules to free modules (`TensorCat.LocalMod.freeFunctor_revLift`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor (MonoidallyIso)

universe v v₁ u u₁

namespace TensorCat.LocalMod

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P] {A : P} [MonObj A]
  [IsCommMonObj A]

/-- The functor from the local modules over a separable commutative algebra, with the reverse
braiding, to the Drinfeld centre of the category of modules. -/
noncomputable def revLift (hA : IsSeparableAlgebra A) :
    RevBraided (LocalMod A) ⥤ DrinfeldCenter (ProjMod A) :=
  centerLift hA

/-- The local modules with the reverse braiding are embedded in the category of modules. -/
theorem revLift_embedding [Preadditive P] [Linear ℂ P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
    (hA : IsSeparableAlgebra A) : IsCentralEmbedding (revLift hA) where
  additive := centerLift_additive hA
  linear := centerLift_linear ℂ hA
  full := inferInstanceAs (toProjMod hA).Full
  faithful := inferInstanceAs (toProjMod hA).Faithful

/-- The image of a local module in the centre centralizes the values of the central functor. -/
theorem centralize_revLift (hA : IsSeparableAlgebra A) (X : P) (Y : RevBraided (LocalMod A)) :
    Centralize ((ProjMod.central A).obj X) ((revLift hA).obj Y) :=
  (centralizer_centerLift hA Y _ ((ProjMod.central A).obj_mem_essImage X)).symm

variable [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

noncomputable instance (hA : IsSeparableAlgebra A) : (revLift hA).Braided :=
  centerLiftBraided hA

/-- The free local modules along a functor `d` are the free modules on its values. -/
theorem freeFunctor_revLift {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
    (d : D ⥤ P) [d.Braided] (hd : ∀ c, Centralize (d.obj c) A) (hA : IsSeparableAlgebra A) :
    MonoidallyIso (d ⋙ ProjMod.central A ⋙ DrinfeldCenter.forget (ProjMod A))
      (RevBraided.toRev (freeFunctor d hd) ⋙ revLift hA ⋙ DrinfeldCenter.forget (ProjMod A)) := by
  let r : RevBraided (LocalMod A) ⥤ ProjMod A := toProjMod hA
  let _ : r.Monoidal := toProjMod_monoidal hA
  have h : MonoidallyIso (revLift hA ⋙ DrinfeldCenter.forget (ProjMod A)) r := by
    refine ⟨Iso.refl _, ⟨?_, fun X Y => ?_⟩⟩
    · exact (Category.comp_id _).trans (Category.id_comp _)
    · exact (Category.comp_id _).trans ((Category.id_comp _).trans
        ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_tensorHom_id _ _).symm)))
  exact ((ProjMod.monoidallyIso_central A).comp_left d).trans ((MonoidallyIso.symm
    ⟨freeFunctorToProjModIso d hd hA,
      isMonoidal_freeFunctorToProjModIso_hom d hd hA (ev_μ hA) (ev_ε hA)⟩).trans
        (h.symm.comp_left (RevBraided.toRev (freeFunctor d hd))))

end TensorCat.LocalMod
