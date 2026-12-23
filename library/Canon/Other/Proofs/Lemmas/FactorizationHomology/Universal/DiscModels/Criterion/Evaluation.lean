import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Bridges
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Criterion.HomModel
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Criterion.Lifting
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Criterion.Pointwise

/-!
# Cocones which represent the evaluation of models

If the values of the models, as functors of the model, are representable, then the representing
objects form a cocone whose maps into the models are the models.

## Main definitions

* `Canon.DiscCocone.homInto`: the embedding of a category in the functors from its opposite to the
  opposite of the category of modules, by maps into the objects.

## Main results

* `Canon.DiscCocone.exists_homModel_iso`
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace Canon

universe w v u uD uM

attribute [local instance] ModuleActions.linearOpposite

namespace DiscCocone

variable (k : Type w) [CommRing k] (D : Type uD) [Category.{v} D] [Preadditive D] [Linear k D]

/-- An object as the functor of maps from it into the objects. -/
def homInto : D ⥤ Dᵒᵖ ⥤ (ModuleCat.{v} k)ᵒᵖ :=
  (linearYonedaOp k D).flip

instance : (homInto k D).Additive where
  map_add {x x' f g} := by
    ext y
    exact ((linearYonedaOp k D).obj y).map_add

instance : (homInto k D).Linear k where
  map_smul {x x'} f r := by
    ext y
    exact ((linearYonedaOp k D).obj y).map_smul r f

instance : (homInto k D).Faithful where
  map_injective {x x' f g} h := by
    have h' := congrArg (fun t : _ ⟶ _ => (t.app (op x')).unop.hom (𝟙 x')) h
    exact (Category.comp_id f).symm.trans (h'.trans (Category.comp_id g))

instance : (homInto k D).Full where
  map_surjective {x x'} η := ⟨(η.app (op x')).unop.hom (𝟙 x'), by
    ext y
    refine Quiver.Hom.unop_inj ?_
    ext q
    have h := congrArg (fun t : (_ : (ModuleCat.{v} k)ᵒᵖ) ⟶ _ => t.unop.hom (𝟙 x'))
      (η.naturality (Quiver.Hom.op (q : x' ⟶ y.unop)))
    exact h.trans (congrArg (η.app y).unop.hom (Category.id_comp q))⟩

instance : PreservesColimitsOfSize.{v, v} (homInto k D) :=
  preservesColimits_of_evaluation _ fun y =>
    inferInstanceAs (PreservesColimitsOfSize.{v, v} ((linearYonedaOp k D).obj y))

variable {k D} {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  [BalancedBraided A] [Preadditive A] [Linear k A] {M : Type uM} [TopologicalSpace M]
  {o : SurfaceOrientation M} (K : D ⥤ (DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o)ᵒᵖ)
  {σ : DiscCocone k A D o} (f : (σ.postcomp (homInto k D)).Hom (ofDiagram K.leftOp))

/-- The component at a model of an isomorphism to the evaluation. -/
def componentHom (y : D) :
    (σ.postcomp ((linearYonedaOp k D).obj (op y))).Hom (K.obj y).unop.cocone where
  iso r := NatIso.ofComponents
    (fun e => NatIso.ofComponents
      (fun X => (((f.iso r).app e).app X).app (op y))
      fun g => NatTrans.congr_app (((f.iso r).hom.app e).naturality g) (op y))
    fun p => by
      ext X
      exact NatTrans.congr_app (NatTrans.congr_app ((f.iso r).hom.naturality p) X) (op y)
  relabel_comm τ := by
    ext e X
    exact NatTrans.congr_app (NatTrans.congr_app (NatTrans.congr_app (f.relabel_comm τ) e) X)
      (op y)
  fuse_comm r := by
    ext e X
    exact NatTrans.congr_app (NatTrans.congr_app (NatTrans.congr_app (f.fuse_comm r) e) X) (op y)
  unit_comm r := by
    ext e X
    exact NatTrans.congr_app (NatTrans.congr_app (NatTrans.congr_app (f.unit_comm r) e) X) (op y)

/-- The maps into the models of a cocone representing the evaluation are the models. -/
def homModelIso : homModel k σ ≅ K :=
  NatIso.ofComponents
    (fun y => (componentHom K f y).toIso.symm.op)
    fun {y y'} g => Quiver.Hom.unop_inj (Transformation.ext (funext fun r => by
      ext e X
      exact ((((f.iso r).inv.app e).app X).naturality g.op).symm))

/-- If the values of the models are representable then a cocone of representing objects has the
models as its maps into them. -/
theorem exists_homModel_iso
    (h : ∀ (r : ℕ) (e : DiscEmbeddings o r) (X : Fin r → A),
      (homInto k D).essImage ((ofDiagram K.leftOp).value.obj e X)) :
    ∃ σ : DiscCocone k A D o, Nonempty (homModel k σ ≅ K) := by
  obtain ⟨σ, ⟨f⟩⟩ := exists_lift (ofDiagram K.leftOp) h
  exact ⟨σ, ⟨homModelIso K f⟩⟩

end DiscCocone

end Canon

end
