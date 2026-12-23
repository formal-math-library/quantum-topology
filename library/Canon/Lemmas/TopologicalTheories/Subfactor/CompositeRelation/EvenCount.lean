/-
The multiplicity of the unit in the alternating powers of the even bimodules.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.CategoryCount
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.EvenWordData
import Canon.Lemmas.Semisimple.SchurClass

/-!
# The word data count the unit in the powers of even bimodules

If `W` is the word data of the even bimodules `g`, `τ` and the even bimodules `X`, `Y` are
isomorphic to `1 ⊞ g` and `1 ⊞ τ`, then the multiplicity of the unit in `(Y ⊗ X) ^ n`, computed
among all bimodules, is `WordData.boxCount`.

## Main results

* `FarTopology.Subfactor.IsWordDataOf.finrank_unit_hom_iterate`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat
  CategoryTheory.Semisimple Subfactor

noncomputable section

universe u

namespace FarTopology.Subfactor

variable {B : Type u} [Ring B] [Algebra ℂ B] {N : Subalgebra ℂ B}

/-- The classes of an even bimodule that is a direct sum, among all bimodules, of two even
bimodules. -/
theorem classVec_eq_add_of_iso_biprod [IsLocallyFinite ℂ (EvenBimod N)]
    [IsSemisimple (EvenBimod N)] {X Y Z : EvenBimod N} (e : X.obj ≅ Y.obj ⊞ Z.obj) :
    classVec X = classVec Y + classVec Z := by
  ext c
  rw [Finsupp.add_apply, classVec_apply, classVec_apply, classVec_apply]
  have h : ∀ A : EvenBimod N, (c.out ⟶ A) ≃ₗ[ℂ] (c.out.obj ⟶ A.obj) := fun A =>
    { toFun := fun f => f.hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ObjectProperty.homMk f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := IsLocallyFinite.finite_hom (k := ℂ) c.out Y
  have := IsLocallyFinite.finite_hom (k := ℂ) c.out Z
  have := Module.Finite.equiv (h Y)
  have := Module.Finite.equiv (h Z)
  rw [(h X).finrank_eq, (h Y).finrank_eq, (h Z).finrank_eq,
    (Linear.homCongr ℂ (Iso.refl c.out.obj) e).finrank_eq,
    (homBiprodRightEquiv ℂ c.out.obj Y.obj Z.obj).finrank_eq, Module.finrank_prod]

/-- **The multiplicity of the unit in the powers, by the word data.** -/
theorem IsWordDataOf.finrank_unit_hom_iterate [IsTensor ℂ (EvenBimod N)]
    [IsSemisimple (EvenBimod N)] [Simple (𝟙_ (EvenBimod N))] {tr : B →ₗ[ℂ] ℂ}
    {g τ X Y : EvenBimod N} [Simple g] [Simple τ] {W : WordData (SimpleClass (EvenBimod N))}
    (hW : IsWordDataOf tr g τ W) (eX : X.obj ≅ 𝟙_ (BimodCatB ℂ ↥N) ⊞ g.obj)
    (eY : Y.obj ≅ 𝟙_ (BimodCatB ℂ ↥N) ⊞ τ.obj) (n : ℕ) :
    finrank ℂ (𝟙_ (BimodCatB ℂ ↥N) ⟶
        (fun Z : BimodCatB ℂ ↥N => Y.obj ⊗ (X.obj ⊗ Z))^[n] (𝟙_ _)) = W.boxCount n := by
  have : MonoidalPreadditive (EvenBimod N) := IsMultitensor.monoidalPreadditiveB (k := ℂ)
  have : MonoidalLinear ℂ (EvenBimod N) := IsMultitensor.monoidalLinear
  have hone : ∀ {A : EvenBimod N} {c : SimpleClass (EvenBimod N)}, (c.out ≅ A) →
      classVec A = Finsupp.single c 1 := fun e => by
    rw [classVec_congr e.symm, classVec_simple, SimpleClass.mk_out]
  obtain ⟨e1⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ (EvenBimod N))
  obtain ⟨ee⟩ := hW.e_iso
  rw [← finrank_unit_hom_iterate_fullSubcategory (IsEvenBimodule N) X Y n]
  refine finrank_unit_hom_iterate_eq_boxCount (g := g) (τ := τ) W
    (SimpleClass.eq_of_nonempty_out_iso ⟨ee ≪≫ e1.symm⟩) (fun a => hone (hW.G_iso a).some)
    (fun a => ?_) ?_ ?_ n
  · ext c
    rw [classVec_apply, hW.T_eq]
  · rw [classVec_eq_add_of_iso_biprod (Y := 𝟙_ (EvenBimod N)) (Z := g) eX, classVec_simple,
      classVec_simple]
  · rw [classVec_eq_add_of_iso_biprod (Y := 𝟙_ (EvenBimod N)) (Z := τ) eY, classVec_simple,
      classVec_simple]

end FarTopology.Subfactor
