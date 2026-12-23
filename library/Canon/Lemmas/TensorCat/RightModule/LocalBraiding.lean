import Canon.Lemmas.TensorCat.RightModule.LocalClosure

/-!
# The braiding of local modules inside all right modules

For two local modules the braiding of the ambient category descends to exactly one isomorphism
`M ⊗_A N ≅ N ⊗_A M` of right modules, and these isomorphisms are a braiding on the full monoidal
subcategory of local modules.

## Main definitions and results

* `TensorCat.RightMod.existsUnique_localBraiding`: existence and uniqueness of the descended
  isomorphism.
* `TensorCat.RightMod.localBraidedCategory`: the braided category of local right modules.
-/

universe w v u

open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

namespace RightMod

/-- The isomorphism of right modules that the braiding of `C` induces on the tensor product over
`A` of two local modules. -/
noncomputable def localBraidingIso {M N : RightMod A} (hM : isLocal A M) (hN : isLocal A N) :
    M ⊗ N ≅ N ⊗ M :=
  isoMk (LocalMod.braidingX (LocalMod.ofRightMod M hM) (LocalMod.ofRightMod N hN))
    (LocalMod.braiding (LocalMod.ofRightMod M hM) (LocalMod.ofRightMod N hN)).hom.2

/-- The descended isomorphism is induced by the braiding of `C`. -/
theorem tensorπ_localBraidingIso {M N : RightMod A} (hM : isLocal A M) (hN : isLocal A N) :
    tensorπ M N ≫ (localBraidingIso hM hN).hom.1 = (β_ M.X N.X).hom ≫ tensorπ N M :=
  LocalMod.tensorπ_braiding (LocalMod.ofRightMod M hM) (LocalMod.ofRightMod N hN)

/-- Isomorphisms out of a tensor product over `A` that agree on the projection are equal. -/
theorem iso_ext_tensorπ {M N K : RightMod A} {e e' : M ⊗ N ≅ K}
    (h : tensorπ M N ≫ e.hom.1 = tensorπ M N ≫ e'.hom.1) : e = e' :=
  Iso.ext (RightMod.hom_ext ((cancel_epi (tensorπ M N)).1 h))

/-- The braiding of two local modules descends to exactly one isomorphism of right modules. -/
theorem existsUnique_localBraiding {M N : RightMod A} (hM : isLocal A M) (hN : isLocal A N) :
    ∃! e : M ⊗ N ≅ N ⊗ M, tensorπ M N ≫ e.hom.1 = (β_ M.X N.X).hom ≫ tensorπ N M :=
  ⟨localBraidingIso hM hN, tensorπ_localBraidingIso hM hN, fun _ he =>
    iso_ext_tensorπ (he.trans (tensorπ_localBraidingIso hM hN).symm)⟩

variable (A) in
/-- The braiding of the full monoidal subcategory of local right modules induced by the braiding
of `C`. -/
@[instance_reducible]
noncomputable def localBraidedCategory [ObjectProperty.IsMonoidal (isLocal A)] :
    BraidedCategory (isLocal A).FullSubcategory where
  braiding X Y := (isLocal A).isoMk (localBraidingIso X.2 Y.2)
  braiding_naturality_right X Y Z f := by
    let g : LocalMod.ofRightMod Y.1 Y.2 ⟶ LocalMod.ofRightMod Z.1 Z.2 := ⟨f.hom.1, f.hom.2⟩
    refine ObjectProperty.hom_ext _ (RightMod.hom_ext ?_)
    exact congrArg (fun t => t.1) (braiding_naturality_right (LocalMod.ofRightMod X.1 X.2) g)
  braiding_naturality_left {X Y} f Z := by
    let g : LocalMod.ofRightMod X.1 X.2 ⟶ LocalMod.ofRightMod Y.1 Y.2 := ⟨f.hom.1, f.hom.2⟩
    refine ObjectProperty.hom_ext _ (RightMod.hom_ext ?_)
    exact congrArg (fun t => t.1) (braiding_naturality_left g (LocalMod.ofRightMod Z.1 Z.2))
  hexagon_forward X Y Z :=
    ObjectProperty.hom_ext _ <| RightMod.hom_ext <|
      congrArg Subtype.val (hexagon_forward (LocalMod.ofRightMod X.1 X.2)
        (LocalMod.ofRightMod Y.1 Y.2) (LocalMod.ofRightMod Z.1 Z.2))
  hexagon_reverse X Y Z :=
    ObjectProperty.hom_ext _ <| RightMod.hom_ext <|
      congrArg Subtype.val (hexagon_reverse (LocalMod.ofRightMod X.1 X.2)
        (LocalMod.ofRightMod Y.1 Y.2) (LocalMod.ofRightMod Z.1 Z.2))

/-- Some braiding on the full monoidal subcategory of local modules is induced by that of `C`. -/
theorem exists_localBraidedCategory [ObjectProperty.IsMonoidal (isLocal A)] :
    ∃ b : BraidedCategory (isLocal A).FullSubcategory, ∀ X Y : (isLocal A).FullSubcategory,
      tensorπ X.1 Y.1 ≫ (b.braiding X Y).hom.hom.1 =
        (β_ X.1.X Y.1.X).hom ≫ tensorπ Y.1 X.1 :=
  ⟨localBraidedCategory A, fun X Y => tensorπ_localBraidingIso X.2 Y.2⟩

end RightMod

end TensorCat
