/-
The bimodule of the sector of a frame consists of morphisms of the limit category.
-/
import Canon.Lemmas.Sector.BimoduleMonoidal
import Canon.Lemmas.TensorCat.FusionTower.SectorDagger

/-!
# The bimodule of the sector of a frame

Let `F` be a frame of an object `c` of a unitary fusion category, in the limit category of the tower
of an object `A`. A morphism `x` from the unit object to `c` has a column of coefficients
`x ≫ (f a)†`. This identifies these morphisms with the bimodule of the sector of `F`.

## Main definitions

* `Links5.frameElt F`: the element of the bimodule of a morphism.
-/

namespace Links5

open CategoryTheory MonoidalCategory MulOpposite Subfactor
open TensorCat (TowerLimit towerAlg TowerFrame IsFusion DaggerCategory IsUnitaryFusion)
open TensorCat.DaggerCategory (dagger)
open scoped TensorProduct Matrix

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {A : C} {c d : C} (F : TowerFrame A c) (G : TowerFrame A d)

/-- The coefficients of a morphism `x` in a frame. -/
noncomputable def frameVec (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨c⟩) : F.toSect.J → towerAlg A :=
  fun a : F.J => x ≫ dagger (F.f a)

/-- The matrix of an element `a` of the algebra acts by `x ↦ x ≫ (a ⊗ c)`. -/
theorem toFun_mulVec_frameVec (a : towerAlg A) (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨c⟩) :
    F.toSect.toFun a *ᵥ frameVec F x = frameVec F (x ≫ TowerLimit.unitWhiskerHom c a) :=
  funext fun _ => (F.sum_comp_dagger_comp x _).trans (Category.assoc _ _ _).symm

/-- The matrix of a morphism `g` acts by composition with `g`. -/
theorem mat_mulVec_frameVec (g : c ⟶ d) (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨c⟩) :
    (F.sectHom G g).mat *ᵥ frameVec F x = frameVec G (x ≫ TowerLimit.ofHom A g) :=
  funext fun _ => (F.sum_comp_dagger_comp x _).trans (Category.assoc _ _ _).symm

theorem frameVec_add (x y : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨c⟩) :
    frameVec F (x + y) = frameVec F x + frameVec F y :=
  funext fun _ => Preadditive.add_comp _ _ _ _ _ _

theorem toFun_one_mulVec_frameVec (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨c⟩) :
    F.toSect.toFun 1 *ᵥ frameVec F x = frameVec F x := by
  rw [toFun_mulVec_frameVec, End.one_def, TowerLimit.unitWhiskerHom_id, Category.comp_id]

/-- The product of two columns is the column of `y ≫ (x ⊗ d)` in the product frame. -/
theorem mulCol_frameVec (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨c⟩) (y : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨d⟩) :
    Sect.mulCol F.toSect G.toSect (frameVec F x) (frameVec G y) = frameVec (F.tensor G)
      (y ≫ TowerLimit.ofHom A (λ_ d).inv ≫ TowerLimit.whiskerRight x d) := by
  refine Sect.tensorObj_funext fun j l => ?_
  refine (congrFun (toFun_mulVec_frameVec G _ y) l).trans ?_
  change (y ≫ TowerLimit.unitWhiskerHom d (x ≫ dagger (F.f j))) ≫ dagger (G.f l) =
    (y ≫ TowerLimit.ofHom A (λ_ d).inv ≫ TowerLimit.whiskerRight x d) ≫
      dagger ((F.tensor G).f (j, l))
  rw [F.dagger_tensor_f, TowerLimit.unitWhiskerHom_def, TowerLimit.whiskerRight_comp]
  simp only [Category.assoc]

/-- The element of the bimodule of the sector of a frame with the coefficients of a morphism `x`. -/
noncomputable def frameElt : ((⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨c⟩) →+ F.toSect.bimod :=
  AddMonoidHom.mk' (fun x => F.toSect.ofVec (frameVec F x) (toFun_one_mulVec_frameVec F x))
    fun x y => Sect.vec_ext (by
      rw [map_add, Sect.vec_ofVec, Sect.vec_ofVec, Sect.vec_ofVec, frameVec_add])

theorem vec_frameElt (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨c⟩) :
    F.toSect.vec (frameElt F x) = frameVec F x :=
  Sect.vec_ofVec _ _ (toFun_one_mulVec_frameVec F x)

/-- The bimodule of the sector of `F` consists of the morphisms from the unit object to `c`. -/
theorem frameElt_bijective : Function.Bijective (frameElt F) := by
  refine ⟨fun x y h => ?_, fun u => ⟨∑ a, F.toSect.vec u a ≫ F.f a, Sect.vec_ext ?_⟩⟩
  · have hx (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨c⟩) :
        ∑ a, F.toSect.vec (frameElt F x) a ≫ F.f a = x := by
      have h := F.sum_comp_dagger_comp x (𝟙 _)
      rw [Category.comp_id] at h
      rw [vec_frameElt]
      exact (Finset.sum_congr rfl fun a _ => congrArg _ (Category.comp_id _).symm).trans h
    rw [← hx x, h, hx y]
  · rw [vec_frameElt]
    refine Eq.trans (funext fun a => ?_) (F.toSect.one_mulVec_vec u)
    refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun b _ => ?_)
    exact (Category.assoc _ _ _).trans
      (congrArg (F.toSect.vec u b ≫ ·) (F.sector_one_apply a b).symm)

/-- The actions of the algebra: `a x b` is `b ≫ x ≫ (a ⊗ c)`. -/
theorem smul_frameElt (a b : towerAlg A) (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨c⟩) :
    (a ⊗ₜ[ℂ] op b) • frameElt F x = frameElt F (b ≫ x ≫ TowerLimit.unitWhiskerHom c a) := by
  refine Sect.vec_ext ?_
  rw [Sect.vec_smul, vec_frameElt, vec_frameElt]
  funext j
  refine (congrArg (· * b) (congrFun (toFun_mulVec_frameVec F a x) j)).trans ?_
  exact (Category.assoc _ _ _).symm

/-- The map of bimodules of a morphism `g` is the composition with `g`. -/
theorem map_sectHom_frameElt (g : c ⟶ d) (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨c⟩) :
    (Sect.bim.map (F.sectHom G g)).hom (frameElt F x) = frameElt G (x ≫ TowerLimit.ofHom A g) := by
  refine Sect.vec_ext ?_
  rw [Sect.vec_map, vec_frameElt, vec_frameElt, mat_mulVec_frameVec]

open Functor.LaxMonoidal

variable {F G}

/-- A tensorator whose matrix is that of the identity from the product frame sends the class of
`x ⊗ y` to the product of `x` and `y`. -/
theorem map_μ_frameElt {H : TowerFrame A (c ⊗ d)} {T : F.toSect ⊗ G.toSect ⟶ H.toSect}
    (hT : T.mat = (F.tensor G).intertwiner H (𝟙 _)) (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨c⟩)
    (y : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨d⟩) :
    (Sect.bim.map T).hom ((μ Sect.bim F.toSect G.toSect).hom
      (bimodTensor.tmul (frameElt F x) (frameElt G y))) =
        frameElt H (y ≫ TowerLimit.ofHom A (λ_ d).inv ≫ TowerLimit.whiskerRight x d) := by
  refine Sect.vec_ext ?_
  rw [Sect.bim_μ_hom_tmul, Sect.vec_map, Sect.vec_mulElt, vec_frameElt, vec_frameElt, vec_frameElt,
    mulCol_frameVec, hT]
  refine (mat_mulVec_frameVec (F.tensor G) H (𝟙 _) _).trans ?_
  rw [TowerLimit.ofHom_id, Category.comp_id]

/-- A unit with the coefficients of the identity sends `a` to `a`. -/
theorem map_ε_frameElt {H : TowerFrame A (𝟙_ C)} {T : 𝟙_ (Sect ℂ (towerAlg A)) ⟶ H.toSect}
    (hT : ∀ j, T.mat j Sect.unitIdx = dagger (H.f j)) (a : towerAlg A) :
    (Sect.bim.map T).hom ((ε (Sect.bim (k := ℂ) (N := towerAlg A))).hom
      (regularBimod.equiv ℂ (towerAlg A) a)) = frameElt H a := by
  refine Sect.vec_ext (funext fun j => ?_)
  rw [Sect.vec_map, vec_frameElt, Matrix.mulVec_eq_sum, Finset.sum_apply, Sect.sum_tensorUnit,
    Sect.vec_bim_ε_hom_apply]
  exact congrArg (fun t : towerAlg A => t * a) (hT j)

end Links5
