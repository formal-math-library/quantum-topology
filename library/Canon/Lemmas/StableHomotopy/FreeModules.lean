/-
The universal property of free modules over an S-algebra.
-/
import Canon.AlgebraicTopology.Spectrum.SModule.RModule

/-!
# Free modules over an S-algebra

For an S-algebra `R` and an S-module `X` the `R`-module `R ∧ X` is free on `X`: every map of `X` to
an `R`-module extends to exactly one map of `R`-modules out of it.

* `CoordinateFree.LSmashStructure.ModuleSpectrum.existsUnique_hom_of_isSModule`.
-/

universe u v

open CategoryTheory

namespace CoordinateFree.LSmashStructure

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}

/-- The unit map in the second factor. -/
theorem map_braid_comp_unitMap (M X : 𝕃.Algebra) :
    (L.smash.map ((L.braid M L.sphere).hom ≫ L.unitMap.app M)).app X =
      (L.assoc M L.sphere X).hom ≫ (L.smash.obj M).map (L.unitMap.app X) := by
  have h2 : (L.smash.obj M).map (L.unitMap.app X) ≫ (L.braid M X).hom = _ :=
    L.braid_naturality_right M (L.unitMap.app X)
  have h3 : _ = L.unitMap.app ((L.smash.obj M).obj X) ≫ (L.braid M X).hom :=
    L.unitMap.naturality (L.braid M X).hom
  rw [← cancel_mono (L.braid M X).hom, Functor.map_comp, NatTrans.comp_app, ← L.unitMap_assoc M X]
  simp only [Category.assoc]
  rw [h2, ← h3, ← L.unitMap_assoc X M]
  exact ((reassoc_of% (L.hexagon M L.sphere X)) _).symm

/-- **The free module on an S-module.**  Let `R` be an S-algebra, `X` an S-module and `M` an
`R`-module.  Then every map of `𝕃`-spectra `g : X ⟶ M` extends to exactly one map `f` of `R`-modules
`R ∧ X ⟶ M`: the composite of `f` with `S ∧ X ⟶ R ∧ X` is `g` on `S ∧ X ≅ X`. -/
theorem ModuleSpectrum.existsUnique_hom_of_isSModule (R : L.SAlgebra) (X : L.SModule)
    (M : L.ModuleSpectrum R.unit R.mul) (g : X.obj ⟶ M.carrier) :
    ∃! f : ModuleSpectrum.Hom L (L.smashRModule R X.obj).obj M,
      (L.smash.map R.unit).app X.obj ≫ f.hom = L.unitMap.app X.obj ≫ g := by
  have hX : IsIso (L.unitMap.app X.obj) := X.property
  have h0 : (L.smash.obj L.sphere).map g ≫ L.unitMap.app M.carrier = L.unitMap.app X.obj ≫ g :=
    L.unitMap.naturality g
  let a : (L.smash.obj R.carrier.obj).obj ((L.smash.obj R.carrier.obj).obj X.obj) ⟶
      (L.smash.obj R.carrier.obj).obj X.obj :=
    (L.assoc R.carrier.obj R.carrier.obj X.obj).inv ≫ (L.smash.map R.mul).app X.obj
  have h1 : (L.smash.obj R.carrier.obj).map ((L.smash.map R.unit).app X.obj) ≫ a =
      (L.smash.obj R.carrier.obj).map (L.unitMap.app X.obj) := by
    have h2 : (L.smash.obj R.carrier.obj).map ((L.smash.map R.unit).app X.obj) ≫
        (L.assoc R.carrier.obj R.carrier.obj X.obj).inv =
          (L.assoc R.carrier.obj L.sphere X.obj).inv ≫
            (L.smash.map ((L.smash.obj R.carrier.obj).map R.unit)).app X.obj := by
      rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_middle, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h2, ← NatTrans.comp_app, ← Functor.map_comp, R.mul_unit,
      map_braid_comp_unitMap, Iso.inv_hom_id_assoc]
  refine ⟨⟨(L.smash.obj R.carrier.obj).map g ≫ M.act, ?_⟩, ?_, fun f hf => ?_⟩
  · have h2 := (L.smash.map R.mul).naturality g
    have h3 := L.assoc_naturality_right R.carrier.obj R.carrier.obj g
    change _ = a ≫ (L.smash.obj R.carrier.obj).map g ≫ M.act
    rw [Category.assoc, ← reassoc_of% h2, M.act_assoc, reassoc_of% h3, Iso.inv_hom_id_assoc]
    exact Functor.map_comp_assoc _ _ _ _
  · have h2 := (L.smash.map R.unit).naturality g
    change (L.smash.map R.unit).app X.obj ≫ (L.smash.obj R.carrier.obj).map g ≫ M.act = _
    rw [← reassoc_of% h2, M.act_unit, h0]
  · let f' : (L.smash.obj R.carrier.obj).obj X.obj ⟶ M.carrier := f.hom
    have h2 : (L.smash.obj R.carrier.obj).map f' ≫ M.act = a ≫ f' := f.comm
    have h3 : (L.smash.map R.unit).app X.obj ≫ f' = L.unitMap.app X.obj ≫ g := hf
    refine Hom.ext ((cancel_epi ((L.smash.obj R.carrier.obj).map (L.unitMap.app X.obj))).1 ?_)
    change _ ≫ f' = _ ≫ (L.smash.obj R.carrier.obj).map g ≫ M.act
    rw [← h1, Category.assoc, ← h2, ← Functor.map_comp_assoc, h3, Functor.map_comp_assoc, ← h1]

end CoordinateFree.LSmashStructure
