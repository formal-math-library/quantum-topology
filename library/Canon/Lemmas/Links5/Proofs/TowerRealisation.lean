/-
Two versions of the realisation of a tensor category by bimodules over a tower algebra.
-/
import Canon.Lemmas.Links5.Proofs.TowerRealisation.Frame
import Canon.Lemmas.Links5.Proofs.TowerRealisation.HasFrame
import Canon.Lemmas.Links5.Proofs.TowerRealisation.Restrict

/-!
# Two versions of the realisation by bimodules over a tower algebra

Let `P n` be the tensor powers of an object `A` of a tensor category, and let `N` be the direct
limit of the algebras `End (P n)`. The functor `Published5.towerRealization` sends an object `c` to
the direct limit of the spaces `Hom (P n, P n ⊗ c)`, an `N`-`N`-bimodule. It is monoidal on the
objects with a frame.

In the proofs the category is a unitary fusion category, and the functor `TensorCat.towerSect` sends
an object `c` with a frame to a homomorphism from `N` to matrices over `N`. The columns fixed by the
image of `1` form an `N`-`N`-bimodule. The coefficients in the frame identify the two bimodules. By
`Links5.hasTowerFrame_iff` the objects with a frame are the same.

## Main definitions

* `Links5.towerRealisationIso`: **the two functors are isomorphic**, as monoidal functors.
-/

namespace Links5

open CategoryTheory MonoidalCategory MulOpposite Published5 Subfactor
open TensorCat (TowerLimit towerAlg towerSect TowerFrame IsFusion DaggerCategory IsUnitaryFusion)
open TensorCat.DaggerCategory (dagger)
open scoped TensorProduct ModuleCat.Algebra

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {A : C}

/-- The map from the bimodule of `c` to the bimodule of the sector of a frame of `c`. -/
noncomputable def realisationMap {c : C} (F : TowerFrame A c) : towerBimodule ℂ (fun _ => A) c ⟶
    (restrictBimod (towerAlgEquiv A).toAlgHom (towerAlgEquiv A).toAlgHom).obj F.toSect.bimod :=
  bimodTensor.homOfPure ((restrictBoth.res _ _).toAddMonoidHom.comp
    ((frameElt F).comp (towerHom A c))) fun a b x => by
      obtain ⟨b, rfl⟩ := op_surjective b
      change restrictBoth.res _ _ (frameElt F (towerHom A c _)) =
        _ • restrictBoth.res _ _ (frameElt F (towerHom A c x))
      rw [towerHom_smul, restrictBoth.smul_res]
      exact congrArg _ (smul_frameElt F _ _ _).symm

theorem realisationMap_apply {c : C} (F : TowerFrame A c) (x : towerBimodule ℂ (fun _ => A) c) :
    (realisationMap F).hom x = restrictBoth.res _ _ (frameElt F (towerHom A c x)) :=
  rfl

instance {c : C} (F : TowerFrame A c) : IsIso (realisationMap F) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ((restrictBoth.res (towerAlgEquiv A).toAlgHom F.toSect.bimod).bijective.comp
      ((frameElt_bijective F).comp (towerHom_bijective A c)))

/-- The maps to the bimodules of sectors are natural. -/
theorem map_comp_realisationMap {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) (g : c ⟶ d) :
    towerBimodule.map g ≫ realisationMap G =
      realisationMap F ≫ (restrictBimod _ _).map (Sect.bim.map (F.sectHom G g)) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change restrictBoth.res _ _ (frameElt G (towerHom A d ((towerBimodule.map g).hom x))) =
    restrictBoth.res _ _ ((Sect.bim.map (F.sectHom G g)).hom (frameElt F (towerHom A c x)))
  rw [towerHom_map, map_sectHom_frameElt]

open Functor.LaxMonoidal

/-- The maps to the bimodules of sectors respect the tensor products. -/
theorem μ_comp_realisationMap {c d : C} {F : TowerFrame A c} {G : TowerFrame A d}
    {H : TowerFrame A (c ⊗ d)} {T : F.toSect ⊗ G.toSect ⟶ H.toSect}
    (hT : T.mat = (F.tensor G).intertwiner H (𝟙 _)) :
    towerBimodule.μ ℂ (fun _ => A) c d ≫ realisationMap H =
      bimodTensor.map (realisationMap F) (realisationMap G) ≫
        (restrictBoth.μ _ F.toSect.bimod G.toSect.bimod ≫
          (restrictBimod _ _).map (μ Sect.bim F.toSect G.toSect)) ≫
            (restrictBimod _ _).map (Sect.bim.map T) := by
  refine bimodTensor.hom_ext fun x y => ?_
  have h : (towerBimodule.μ ℂ (fun _ => A) c d).hom (bimodTensor.tmul x y) =
      towerBimodule.mul x y := by
    rw [towerBimodule.μ, bimodTensor.homMk_tmul, bimodTensor.liftK_tmul]
    rfl
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, bimodTensor.map_tmul, h,
    realisationMap_apply, restrictBoth.μ_tmul]
  rw [towerHom_mul]
  exact congrArg _ (map_μ_frameElt hT _ _).symm

/-- The map of the unit object respects the units. -/
theorem ε_comp_realisationMap {H : TowerFrame A (𝟙_ C)}
    {T : 𝟙_ (Sect ℂ (towerAlg A)) ⟶ H.toSect} (hT : ∀ j, T.mat j Sect.unitIdx = dagger (H.f j)) :
    towerBimodule.ε ℂ (fun _ => A) ≫ realisationMap H =
      (restrictBoth.ε (towerAlgEquiv A).toAlgHom ≫ (restrictBimod _ _).map (ε Sect.bim)) ≫
        (restrictBimod _ _).map (Sect.bim.map T) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  obtain ⟨a, rfl⟩ := (regularBimod.equiv ℂ (TowerAlgebra ℂ (fun _ => A))).surjective a
  exact congrArg (restrictBoth.res (towerAlgEquiv A).toAlgHom H.toSect.bimod)
    (map_ε_frameElt hT (towerAlgEquiv A a)).symm

/-- The bimodule of `c` is isomorphic to the bimodule of the sector of a frame of `c`. -/
noncomputable def realisationObjIso {c : C} (F : TowerFrame A c) :
    (towerRealization ℂ (fun _ => A)).obj c ≅
      (restrictBoth (towerAlgEquiv A).toAlgHom).obj (Sect.bim.obj F.toSect) :=
  show towerBimodule ℂ (fun _ => A) c ≅ (restrictBimod _ _).obj F.toSect.bimod from
    asIso (realisationMap F)

variable (P : ObjectProperty C) [P.IsMonoidal] (Fr : ∀ c : P.FullSubcategory, TowerFrame A c.obj)

/-- **The two realisations are isomorphic.** The objects of the full monoidal subcategory `P` have
frames `Fr`; a bimodule over the algebra of the proofs is restricted to the tower algebra along the
isomorphism of the two algebras. -/
noncomputable def towerRealisationIso : P.ι ⋙ towerRealization ℂ (fun _ => A) ≅
    towerSect P Fr ⋙ Sect.bim ⋙ restrictBoth (towerAlgEquiv A).toAlgHom :=
  NatIso.ofComponents (fun c => realisationObjIso (Fr c))
    fun {c d} g => map_comp_realisationMap (Fr c) (Fr d) g.hom

/-- The isomorphism of the two realisations is monoidal. -/
instance : NatTrans.IsMonoidal (towerRealisationIso P Fr).hom where
  unit := by
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε,
      ObjectProperty.ι_ε, CategoryTheory.Functor.map_id, Category.comp_id]
    refine ε_comp_realisationMap (T := ε (towerSect P Fr)) (H := Fr (𝟙_ P.FullSubcategory))
      fun j => ?_
    rw [TensorCat.towerSect_ε_mat]
    change 𝟙 (⟨𝟙_ C⟩ : TowerLimit A) ≫ TowerLimit.ofHom A (𝟙 _) ≫ dagger _ = dagger _
    rw [TowerLimit.ofHom_id, Category.id_comp, Category.id_comp]
  tensor c d := by
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ,
      ObjectProperty.ι_μ, CategoryTheory.Functor.map_id, Category.comp_id]
    exact μ_comp_realisationMap (TensorCat.towerSect_μ_mat Fr c d)

end Links5
