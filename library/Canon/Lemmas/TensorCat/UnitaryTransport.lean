import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Unitary

/-!
# Transport of a unitary structure along a full embedding

Let `F : C ⥤ M` be a full, faithful, additive and `ℂ`-linear functor into a category `M` with
a dagger.  Then `C` has exactly one dagger that `F` preserves: the adjoint of `f` is the
morphism that `F` sends to the adjoint of `F f`.

If `F` is monoidal and its unit and tensor isomorphisms are unitary in `M`, the transported
dagger makes `C` a unitary fusion category as soon as `M` is one: `F` sends a tensor product
of morphisms, an associator and a unitor of `C` to composites of unitary morphisms of `M`.
The same holds for unitary braided fusion categories when `F` is braided, and for unitary
modular categories when `F` is moreover an equivalence.

## Main definitions

* `TensorCat.DaggerCategory.transport F`: the dagger of `M` transported to `C` along `F`.

## Main results

* `TensorCat.DaggerCategory.map_dagger_transport`: `F` carries the transported dagger to the
  dagger of `M`.
* `TensorCat.IsUnitaryFusion.transport`, `TensorCat.IsUnitaryBraidedFusion.transport`,
  `TensorCat.IsUnitaryModular.transport`: with the transported dagger, `C` is a unitary
  fusion, unitary braided fusion, unitary modular category when `M` is one.
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [DaggerCategory M]
  (F : C ⥤ M) [F.Full] [F.Faithful] [F.Additive] [F.Linear ℂ]

/-- The dagger of `M` transported to `C` along a full, faithful, additive and linear functor
`F : C ⥤ M`: the adjoint of a morphism `f` of `C` is the morphism that `F` sends to the
adjoint of `F f`. -/
@[instance_reducible]
noncomputable def DaggerCategory.transport : DaggerCategory C where
  dagger {X Y} :=
    { toFun := fun f => F.preimage (dagger (F.map f))
      map_add' := fun f g => F.map_injective (by simp)
      map_smul' := fun c f => F.map_injective (by simp [Functor.map_smul]) }
  dagger_comp f g := F.map_injective (by simp [dagger_comp])
  dagger_dagger f := F.map_injective (by simp [dagger_dagger])

/-- The functor `F` carries the transported dagger of `C` to the dagger of `M`. -/
theorem DaggerCategory.map_dagger_transport {X Y : C} (f : X ⟶ Y) :
    F.map ((DaggerCategory.transport F).dagger f) = dagger (F.map f) :=
  F.map_preimage _

/-- The transported dagger is the only dagger of `C` that `F` carries to the dagger of
`M`. -/
theorem DaggerCategory.eq_transport (d : DaggerCategory C)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.dagger f) = dagger (F.map f)) :
    d = DaggerCategory.transport F := by
  obtain ⟨dag, h₁, h₂⟩ := d
  have key : @dag = @(DaggerCategory.transport F).dagger := by
    funext X Y
    ext f
    exact F.map_injective ((h f).trans (map_dagger_transport F f).symm)
  subst key
  rfl

section Monoidal

variable [MonoidalCategory C] [MonoidalCategory M] [F.Monoidal]

/-- If `M` is a unitary fusion category and the unit and tensor isomorphisms of the monoidal
full embedding `F : C ⥤ M` are unitary, the fusion category `C` with the transported dagger
is a unitary fusion category. -/
theorem IsUnitaryFusion.transport [IsFusion ℂ C] [IsFusion ℂ M] [IsUnitaryFusion M]
    (hε : dagger (ε F) = η F) (hμ : ∀ X Y : C, dagger (μ F X Y) = δ F X Y) :
    @IsUnitaryFusion C _ _ _ _ _ (DaggerCategory.transport F) := by
  let _ : DaggerCategory C := DaggerCategory.transport F
  have hmap : ∀ {X Y : C} (f : X ⟶ Y), F.map (dagger f) = dagger (F.map f) :=
    fun f => map_dagger_transport F f
  have hδ : ∀ X Y : C, dagger (δ F X Y) = μ F X Y := fun X Y => by
    rw [← hμ, dagger_dagger]
  have hη : dagger (η F) = ε F := by rw [← hε, dagger_dagger]
  refine
    { eq_zero_of_dagger_comp_self := fun {X Y} f h => ?_
      exists_comp_dagger_eq := fun {X Y} f => ?_
      dagger_tensorHom := fun {W X Y Z} f g => ?_
      dagger_associator := fun X Y Z => ?_
      dagger_leftUnitor := fun X => ?_
      dagger_rightUnitor := fun X => ?_ }
  · apply F.map_injective
    rw [F.map_zero]
    apply IsUnitaryFusion.eq_zero_of_dagger_comp_self
    rw [← hmap, ← F.map_comp, h, F.map_zero]
  · obtain ⟨g, hg⟩ := IsUnitaryFusion.exists_comp_dagger_eq (F.map f)
    refine ⟨F.preimage g, F.map_injective ?_⟩
    rw [F.map_comp, F.map_comp, hmap, hmap, hg, F.map_preimage]
  · apply F.map_injective
    rw [hmap, Functor.Monoidal.map_tensor, Functor.Monoidal.map_tensor, dagger_comp,
      dagger_comp, hδ, hμ, IsUnitaryFusion.dagger_tensorHom, hmap, hmap, Category.assoc]
  · apply F.map_injective
    rw [hmap, Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv]
    simp only [dagger_comp, hδ, hμ, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator, Category.assoc]
  · apply F.map_injective
    rw [hmap, Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_leftUnitor_inv]
    simp only [dagger_comp, hδ, hη, IsUnitaryFusion.dagger_whiskerRight,
      IsUnitaryFusion.dagger_leftUnitor, Category.assoc]
  · apply F.map_injective
    rw [hmap, Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_rightUnitor_inv]
    simp only [dagger_comp, hδ, hη, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_rightUnitor, Category.assoc]

end Monoidal

section Braided

variable [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory M] [BraidedCategory M]
  [F.Braided]

/-- If `M` is a unitary braided fusion category and the unit and tensor isomorphisms of the
braided full embedding `F : C ⥤ M` are unitary, the braided fusion category `C` with the
transported dagger is a unitary braided fusion category. -/
theorem IsUnitaryBraidedFusion.transport [IsFusion ℂ C] [IsFusion ℂ M]
    [IsUnitaryBraidedFusion M]
    (hε : dagger (ε F) = η F) (hμ : ∀ X Y : C, dagger (μ F X Y) = δ F X Y) :
    @IsUnitaryBraidedFusion C _ _ _ _ _ _ (DaggerCategory.transport F) := by
  let _ : DaggerCategory C := DaggerCategory.transport F
  have hU : IsUnitaryFusion C := IsUnitaryFusion.transport F hε hμ
  have hδ : ∀ X Y : C, dagger (δ F X Y) = μ F X Y := fun X Y => by
    rw [← hμ, dagger_dagger]
  refine { hU with dagger_braiding := fun X Y => ?_ }
  apply F.map_injective
  rw [map_dagger_transport, Functor.map_braiding, dagger_comp, dagger_comp, hδ, hμ,
    IsUnitaryBraidedFusion.dagger_braiding, Category.assoc]
  have h := Functor.map_braiding F Y X
  rw [← cancel_epi (F.map (β_ X Y).hom), ← F.map_comp, Iso.hom_inv_id, F.map_id,
    Functor.map_braiding]
  simp

/-- If `M` is a unitary modular category and the unit and tensor isomorphisms of the braided
equivalence `F : C ⥤ M` are unitary, the braided fusion category `C` with the transported
dagger is a unitary modular category. -/
theorem IsUnitaryModular.transport [F.EssSurj] [IsFusion ℂ C] [IsFusion ℂ M]
    [IsUnitaryModular M]
    (hε : dagger (ε F) = η F) (hμ : ∀ X Y : C, dagger (μ F X Y) = δ F X Y) :
    @IsUnitaryModular C _ _ _ _ _ _ (DaggerCategory.transport F) := by
  let _ : DaggerCategory C := DaggerCategory.transport F
  have hU : IsUnitaryBraidedFusion C := IsUnitaryBraidedFusion.transport F hε hμ
  exact { hU with
    hasTrivialMugerCenter :=
      HasTrivialMugerCenter.of_essSurj F (IsUnitaryModular.hasTrivialMugerCenter (C := M)) }

end Braided

end TensorCat
