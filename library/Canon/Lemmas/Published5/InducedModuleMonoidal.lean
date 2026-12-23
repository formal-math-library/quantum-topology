/-
The functor of induced modules over the functions on a group has a tensor structure.
-/
import Canon.Lemmas.Published5.InducedModuleTensor
import Canon.Published5.RegularModule

/-!
# The tensor structure of the functor of induced modules

Let a finite group `G` act on a linear monoidal category `C`, and let `A` be the algebra of
functions on `G` in the category of equivariant objects. The tensor product over `A` of the modules
induced from two objects of `C` is the module induced from their tensor product, and `A` is the
module induced from the unit object. So the functor from `C` to the `A`-modules is a tensor functor,
in only one way that comes from the canonical maps `Ind X ⊗ Ind Y ⟶ Ind (X ⊗ Y)`.

* `Published5.IsRepCentralFunctor.existsUnique_tensorIso`: the isomorphism
  `Ind X ⊗_A Ind Y ≅ Ind (X ⊗ Y)`.
* `Published5.IsRepCentralFunctor.one_regularModuleIso`: the unit of `A` goes to the unit of the
  induction functor.
* `Published5.IsRepCentralFunctor.existsUnique_inducedMonoidal`: the tensor structure.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal

universe w v u

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

namespace IsRepCentralFunctor

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C} [Finite G]
  {Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
  (h : IsRepCentralFunctor Φ e) [HasFiniteBiproducts C] [∀ g, (T.F g).Additive]

/-- The unit of `A` goes to the unit of the induction functor. -/
theorem one_regularModuleIso :
    MonObj.one (X := Φ.regularAlgebra.X) ≫ h.regularModuleIso.hom.hom = ε (induction T) :=
  Equivariant.hom_ext (biproduct.hom_ext _ _ fun g => by
    have h1 := h.one_eval g
    change ((MonObj.one (X := Φ.regularAlgebra.X)).1 ≫ h.regularIso.hom) ≫ _ = _
    simp only [regularIso, Category.assoc, biproduct.lift_π]
    rw [reassoc_of% h1]
    exact (Category.id_comp _).trans (inductionUnit_π T g).symm)

/-- The unit object of the modules over `A` is the module induced from the unit object, by an
isomorphism over the unit of the induction functor. -/
theorem exists_unitIso [IsIdempotentComplete (Equivariant T)] :
    ∃ u : 𝟙_ (Mod (Equivariant T) Φ.regularAlgebra.X) ≅ h.inducedModule.obj (𝟙_ C),
      ε (Mod.forget Φ.regularAlgebra.X) ≫ u.hom.hom = ε (induction T) := by
  obtain ⟨u, hu⟩ := Φ.tensorCategory_spec.1.1
  exact ⟨u.symm ≪≫ h.regularModuleIso, (congrArg (· ≫ _) hu).trans
    ((comp_hom_comp_inv_comp ((Mod.forget _).mapIso u)
      (MonObj.one (X := Φ.regularAlgebra.X)) _).trans h.one_regularModuleIso)⟩

variable [MonoidalPreadditive C]

/-- For every tensor product over `A` there is exactly one isomorphism of modules from the product
of two induced modules to the module induced from the tensor product under which the projection from
`Ind X ⊗ Ind Y` becomes the canonical map to `Ind (X ⊗ Y)`. -/
theorem existsUnique_tensorIso {m : MonoidalCategory (Mod (Equivariant T) Φ.regularAlgebra.X)}
    {L : (Mod.forget (D := Equivariant T) Φ.regularAlgebra.X).LaxMonoidal}
    (hm : Φ.IsRelativeTensor m L) (X Y : C) :
    ∃! f : h.inducedModule.obj X ⊗ h.inducedModule.obj Y ≅ h.inducedModule.obj (X ⊗ Y),
      μ (Mod.forget Φ.regularAlgebra.X) (h.inducedModule.obj X) (h.inducedModule.obj Y) ≫
        f.hom.hom = inductionTensor T X Y := by
  obtain ⟨w, ⟨c⟩⟩ := hm.2.2 (h.inducedModule.obj X) (h.inducedModule.obj Y)
  have ha := hm.2.1 (h.inducedModule.obj X) (h.inducedModule.obj Y)
  obtain ⟨f, hf, hf'⟩ := h.exists_iso_of_isColimit (h.rightAction_π X) rfl rfl w c ha
    (b := ModObj.smul (M := Φ.regularAlgebra.X) (X := (h.inducedModule.obj (X ⊗ Y)).X)) rfl
  exact ⟨modIsoMk f hf', hf, fun f' hf'' =>
    Iso.ext (Mod.hom_ext _ _ (Cofork.IsColimit.hom_ext c (hf''.trans hf.symm)))⟩

variable [IsIdempotentComplete (Equivariant T)]

/-- The projection from `Ind X ⊗ Ind Y` to the tensor product over `A` is a split epimorphism. -/
theorem isSplitEpi_μ_induced (X Y : C) : IsSplitEpi
    (μ (Mod.forget Φ.regularAlgebra.X) (h.inducedModule.obj X) (h.inducedModule.obj Y)) := by
  obtain ⟨f, hf, -⟩ := h.existsUnique_tensorIso Φ.tensorCategory_spec.1 X Y
  exact isSplitEpi_of_comp_hom ((Mod.forget _).mapIso f) hf (tensorSection_tensor X Y)

/-- The functor of induced modules has exactly one tensor structure for which the projection from
`Ind X ⊗ Ind Y` to the tensor product over `A`, followed by the structure isomorphism, is the
canonical map to `Ind (X ⊗ Y)`. -/
theorem existsUnique_inducedMonoidal :
    ∃! _ : h.inducedModule.Monoidal, ∀ X Y : C,
      μ (Mod.forget Φ.regularAlgebra.X) (h.inducedModule.obj X) (h.inducedModule.obj Y) ≫
        (μ h.inducedModule X Y).hom = inductionTensor T X Y := by
  let : (h.inducedModule ⋙ Mod.forget Φ.regularAlgebra.X).LaxMonoidal := laxMonoidalInduction T
  have : (Mod.forget (D := Equivariant T) Φ.regularAlgebra.X).Faithful :=
    ⟨fun hf => Mod.hom_ext _ _ hf⟩
  exact existsUnique_monoidal (U := Mod.forget Φ.regularAlgebra.X) h.exists_unitIso
    (fun X Y => (h.existsUnique_tensorIso Φ.tensorCategory_spec.1 X Y).exists)
    h.isSplitEpi_μ_induced

/-- Its unit isomorphism lies over the unit of the induction functor. -/
theorem ε_inducedMonoidal :
    letI := h.existsUnique_inducedMonoidal.choose
    ε (Mod.forget Φ.regularAlgebra.X) ≫ (ε h.inducedModule).hom = ε (induction T) := by
  let := h.existsUnique_inducedMonoidal.choose
  let : (h.inducedModule ⋙ Mod.forget Φ.regularAlgebra.X).LaxMonoidal := laxMonoidalInduction T
  exact ε_comp_map_ε (U := Mod.forget Φ.regularAlgebra.X) h.exists_unitIso h.isSplitEpi_μ_induced
    h.existsUnique_inducedMonoidal.choose_spec.1

end IsRepCentralFunctor

end Published5

end
