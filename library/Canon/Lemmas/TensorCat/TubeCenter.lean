/-
The functor from the cut nets on the annulus to the Drinfeld centre: induction.
-/
import Canon.Lemmas.Center.InductionDimension
import Canon.Lemmas.Center.TubeUnit
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.TensorCat.CutNetsSemisimple
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.TensorCat.TubeCategory

/-!
# Nets on the annulus and the Drinfeld centre

Let `C` be a rigid pivotal linear monoidal category over a field `k` with finite direct sums and
a finite split semisimple family `X` (`CenterInduction.IsSplitSemisimple`). A net on the annulus
from `V` to `W` (`TensorCat.Tube.Hom k V W`) gives a morphism from `V` to the object
`⨁ᵢ (X i)ᘁ ⊗ W ⊗ X i` under the induction of `W` to the Drinfeld centre
(`TensorCat.Tube.toUnit`), hence, by the adjunction between the induction and the forgetful
functor, a morphism of the centre from the induction of `V` to the induction of `W`.

* `TensorCat.Tube.toUnit_id`, `TensorCat.Tube.toUnit_comp`: the annulus of radial strands gives
  the unit of the induction, and stacking of annuli gives the composition in the centre.
* `TensorCat.Tube.toUnit_bijective`: every morphism from `V` to the object under the induction
  of `W` comes from exactly one net.
* `TensorCat.CutNetCat.toCenter`: the functor from the category of cut nets to the Drinfeld
  centre, which sends a family of coloured points to the induction of the tensor product of its
  colours; it is additive, full and faithful.
* `TensorCat.CutNetCat.exists_retract_toCenter`: if every morphism of the centre is von Neumann
  regular, every object of the centre is a retract of an object in the image.
-/

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory DirectSum CenterInduction

namespace TensorCat

attribute [local instance] PivotalCategoryB.leftDualPairing TensorCat.centerPreadditive
  TensorCat.centerLinear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [HasFiniteBiproducts C]
  {ι : Type*} [Fintype ι] {X : ι → C} (h : IsSplitSemisimple k X)

namespace Tube

/-- The morphism to the object under the induction of `W` given by a cut net with the strand
`Z` across the radius, as a linear map in the cut net; the strand is bent around by the
coevaluation of the pivotal structure. -/
def cutToUnit (V W Z : C) :
    (Z ⊗ V ⟶ W ⊗ Z) →ₗ[k] (V ⟶ indObj X (fun i => ((X i)ᘁ : C)) W) where
  toFun f := tubeUnit (fun i => ((X i)ᘁ : C)) h Z (Zᘁ : C) f
  map_add' f g := tubeUnit_add (fun i => ((X i)ᘁ : C)) h Z (Zᘁ : C) f g
  map_smul' c f := tubeUnit_smul (fun i => ((X i)ᘁ : C)) h Z (Zᘁ : C) c f

open scoped Classical in
/-- The morphism from `V` to the object `⨁ᵢ (X i)ᘁ ⊗ W ⊗ X i` under the induction of `W` that
a net on the annulus from `V` to `W` gives: the class of a cut net `f : Z ⊗ V ⟶ W ⊗ Z` goes to
`CenterInduction.tubeUnit` of `f`, for the dual `Zᘁ` with the pairings of the pivotal
structure. -/
def toUnit (V W : C) : Hom k V W →ₗ[k] (V ⟶ indObj X (fun i => ((X i)ᘁ : C)) W) :=
  (slide k V W).liftQ (toModule k C _ fun Z => cutToUnit k h V W Z) (by
    rw [slide, Submodule.span_le]
    rintro _ ⟨A, B, φ, f, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, toModule_lof, toModule_lof, sub_eq_zero]
    exact tubeUnit_slide (fun i => ((X i)ᘁ : C)) h A (Aᘁ : C) B (Bᘁ : C) φ
      (PivotalCategoryB.matesAgree φ) f)

/-- The map `toUnit` on the class of a cut net. -/
theorem toUnit_mk (V W Z : C) (f : Z ⊗ V ⟶ W ⊗ Z) :
    toUnit k h V W (mk k Z f) = tubeUnit (fun i => ((X i)ᘁ : C)) h Z (Zᘁ : C) f := by
  classical
  change (slide k V W).liftQ _ _ ((slide k V W).mkQ (lof k C (fun Z => (Z ⊗ V ⟶ W ⊗ Z)) Z f)) = _
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply, toModule_lof]
  rfl

/-- The annulus of radial strands gives the unit of the induction. -/
theorem toUnit_id (V : C) :
    toUnit k h V V (id k V) = inductionUnit (fun i => ((X i)ᘁ : C)) V h := by
  rw [id, toUnit_mk, ← tubeUnit_unit]
  have key := tubeUnit_slide (fun i => ((X i)ᘁ : C)) h (𝟙_ C) (𝟙_ C) (𝟙_ C)
    (@HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)))
    (𝟙 (𝟙_ C)) PivotalCategoryB.matesAgree_id_unit ((λ_ V).hom ≫ (ρ_ V).inv)
  rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id] at key
  exact key.symm

omit [PivotalCategoryB C] in
/-- The morphism of the induced objects that corresponds, under the adjunction, to a morphism
into the object under the induction of `W` is additive in that morphism, and vanishes on
zero. -/
theorem adjHom_zero (V W : C) :
    adjHom (X := X) (fun i => ((X i)ᘁ : C)) V (halfBraiding (fun i => ((X i)ᘁ : C)) W h)
      (0 : V ⟶ indObj X (fun i => ((X i)ᘁ : C)) W) = 0 := by
  have key := adjHom_add (X := X) (fun i => ((X i)ᘁ : C))
    (halfBraiding (fun i => ((X i)ᘁ : C)) W h) (0 : V ⟶ indObj X (fun i => ((X i)ᘁ : C)) W) 0
  rw [add_zero] at key
  exact left_eq_add.mp key

/-- Stacking of annuli gives the composition in the Drinfeld centre: the morphism of a
composite net is the morphism of the first net followed by the morphism of induced objects
that corresponds to the second net under the adjunction. -/
theorem toUnit_comp (U V W : C) (s : Hom k U V) (t : Hom k V W) :
    toUnit k h U W (comp k U V W s t) =
      toUnit k h U V s ≫ adjHom (fun i => ((X i)ᘁ : C)) V
        (halfBraiding (fun i => ((X i)ᘁ : C)) W h) (toUnit k h V W t) := by
  induction s using Hom.induction_on with
  | zero => simp
  | mk Z f =>
    induction t using Hom.induction_on with
    | zero => simp [adjHom_zero]
    | mk Y g =>
      rw [comp_mk_mk, toUnit_mk, toUnit_mk, toUnit_mk, tubeUnit_comp_adjHom]
      have key := tubeUnit_slide (fun i => ((X i)ᘁ : C)) h (Y ⊗ Z) ((Zᘁ : C) ⊗ (Yᘁ : C)) (Y ⊗ Z)
        ((Y ⊗ Z)ᘁ : C) (𝟙 (Y ⊗ Z)) (PivotalCategoryB.matesAgree_id_tensor_rightDual Y Z)
        ((α_ Y Z U).hom ≫ Y ◁ f ≫ (α_ Y V Z).inv ≫ g ▷ Z ≫ (α_ W Y Z).hom)
      rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id,
        Category.comp_id] at key
      exact key.symm
    | add a b ha hb =>
      rw [map_add, map_add, map_add, ha, hb, adjHom_add, Preadditive.comp_add]
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, ha, hb, Preadditive.add_comp]

/-- Every morphism from `V` to the object under the induction of `W` comes from a net on the
annulus: the sum of the nets with the strands `X i` across the radius that its components on
the summands of the induced object give. -/
theorem toUnit_surjective (V W : C) : Function.Surjective (toUnit k h V W) := by
  intro g
  refine ⟨∑ i, mk k (X i) (tubeUnbend (X i) ((X i)ᘁ : C)
    (g ≫ prj X (fun i => ((X i)ᘁ : C)) W i)), ?_⟩
  have key : ∀ i, toUnit k h V W (mk k (X i) (tubeUnbend (X i) ((X i)ᘁ : C)
      (g ≫ prj X (fun i => ((X i)ᘁ : C)) W i))) =
      g ≫ prj X (fun i => ((X i)ᘁ : C)) W i ≫ inj X (fun i => ((X i)ᘁ : C)) W i := by
    intro i
    rw [toUnit_mk, tubeUnit, tubeBend_tubeUnbend, iota_family, Category.assoc]
  rw [map_sum, Finset.sum_congr rfl fun i _ => key i, ← Preadditive.comp_sum, prj_inj_total,
    Category.comp_id]

/-- Two nets on the annulus that give the same morphism to the object under the induction are
equal. -/
theorem toUnit_injective (V W : C) : Function.Injective (toUnit k h V W) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  let e : (⨁ j, (X j ⊗ V ⟶ W ⊗ X j)) ≃ₗ[k] Hom k V W :=
    CutNets.simplesEquiv k X h.orth h.scalar (fun Z => (h.decomp Z).some) V W
  have he : ∀ (i : ι) (f : X i ⊗ V ⟶ W ⊗ X i),
      e (lof k ι (fun j => (X j ⊗ V ⟶ W ⊗ X j)) i f) = mk k (X i) f :=
    fun i f => CutNets.ofSimples_lof k X V W i f
  obtain ⟨x, rfl⟩ := e.surjective y
  have key : ∀ (x : ⨁ j, (X j ⊗ V ⟶ W ⊗ X j)) (j : ι),
      toUnit k h V W (e x) ≫ prj X (fun i => ((X i)ᘁ : C)) W j =
        tubeBend (X j) ((X j)ᘁ : C) (x j) := by
    intro x j
    induction x using DirectSum.induction_on with
    | zero => simp [tubeBend]
    | of i f =>
      rw [← lof_eq_of k, he, toUnit_mk, tubeUnit, iota_family, Category.assoc]
      by_cases hij : i = j
      · subst hij
        rw [biproduct.ι_π_self, Category.comp_id, lof_eq_of k, of_eq_same]
      · rw [biproduct.ι_π_ne _ hij, comp_zero, lof_eq_of k, of_eq_of_ne _ _ _ (Ne.symm hij)]
        simp [tubeBend]
    | add x y hx hy =>
      rw [map_add, map_add, Preadditive.add_comp, hx, hy, DirectSum.add_apply, tubeBend_add]
  have hx : x = 0 := by
    refine DFinsupp.ext fun j => ?_
    have h1 := key x j
    rw [hy, zero_comp] at h1
    have h2 := congrArg (tubeUnbend (X j) ((X j)ᘁ : C)) h1
    rw [tubeUnbend_tubeBend] at h2
    rw [← h2]
    simp [tubeUnbend]
  rw [hx, map_zero]

/-- **Nets on the annulus are the morphisms to the induced object.** The map from the nets on
the annulus from `V` to `W` to the morphisms from `V` to the object under the induction of
`W` is bijective. -/
theorem toUnit_bijective (V W : C) : Function.Bijective (toUnit k h V W) :=
  ⟨toUnit_injective k h V W, toUnit_surjective k h V W⟩

end Tube

namespace Tube

/-- The unit of the induction to the Drinfeld centre: the morphism from `V` to the object under
the induction of `V`. -/
def centerUnit (V : C) :
    V ⟶ (DrinfeldCenter.forget C).obj (DrinfeldCenter.induction h V) :=
  inductionUnit (fun i => ((X i)ᘁ : C)) V h

/-- The adjunction between the induction and the forgetful functor of the Drinfeld centre:
morphisms of the centre from the induction of `V` to `Y` are the morphisms from `V` to the
object under `Y`, by restriction along the unit; a linear equivalence. -/
def centerHomEquiv (V : C) (Y : DrinfeldCenter C) :
    (DrinfeldCenter.induction h V ⟶ Y) ≃ₗ[k] (V ⟶ (DrinfeldCenter.forget C).obj Y) :=
  inductionHomLinearEquiv (fun i => ((X i)ᘁ : C)) h Y

/-- The morphism of the Drinfeld centre, from the induction of `V` to the induction of `W`,
that a net on the annulus from `V` to `W` gives under the adjunction between the induction and
the forgetful functor; a linear map in the net. -/
def toCenter (V W : C) :
    Hom k V W →ₗ[k] (DrinfeldCenter.induction h V ⟶ DrinfeldCenter.induction h W) :=
  (centerHomEquiv k h V (DrinfeldCenter.induction h W)).symm.toLinearMap ∘ₗ toUnit k h V W

/-- The morphism of the centre given by a net, restricted along the unit of the induction, is
the morphism to the induced object given by the net. -/
theorem centerHomEquiv_toCenter (V W : C) (t : Hom k V W) :
    centerHomEquiv k h V (DrinfeldCenter.induction h W) (toCenter k h V W t) =
      toUnit k h V W t :=
  (centerHomEquiv k h V (DrinfeldCenter.induction h W)).apply_symm_apply _

/-- The annulus of radial strands gives the identity of the induction. -/
theorem toCenter_id (V : C) : toCenter k h V V (id k V) = 𝟙 _ := by
  apply (centerHomEquiv k h V (DrinfeldCenter.induction h V)).injective
  rw [centerHomEquiv_toCenter, toUnit_id]
  exact (Category.comp_id _).symm

/-- Stacking of annuli gives the composition of the Drinfeld centre. -/
theorem toCenter_comp (U V W : C) (s : Hom k U V) (t : Hom k V W) :
    toCenter k h U W (comp k U V W s t) = toCenter k h U V s ≫ toCenter k h V W t := by
  apply (centerHomEquiv k h U (DrinfeldCenter.induction h W)).injective
  rw [centerHomEquiv_toCenter, toUnit_comp]
  have h1 := centerHomEquiv_toCenter k h U V s
  change inductionUnit (fun i => ((X i)ᘁ : C)) U h ≫
    adjHom (fun i => ((X i)ᘁ : C)) U (halfBraiding (fun i => ((X i)ᘁ : C)) V h)
      (toUnit k h U V s) = toUnit k h U V s at h1
  change _ = inductionUnit (fun i => ((X i)ᘁ : C)) U h ≫
    adjHom (fun i => ((X i)ᘁ : C)) U (halfBraiding (fun i => ((X i)ᘁ : C)) V h)
      (toUnit k h U V s) ≫
    adjHom (fun i => ((X i)ᘁ : C)) V (halfBraiding (fun i => ((X i)ᘁ : C)) W h)
      (toUnit k h V W t)
  rw [← Category.assoc, h1]

/-- Every morphism of the centre between two inductions is given by exactly one net on the
annulus. -/
theorem toCenter_bijective (V W : C) : Function.Bijective (toCenter k h V W) :=
  (centerHomEquiv k h V (DrinfeldCenter.induction h W)).symm.bijective.comp
    (toUnit_bijective k h V W)

end Tube

namespace CutNetCat

open Autonomous

/-- The functor from the category of cut nets on the annulus to the Drinfeld centre: a family
of coloured points goes to the induction of the tensor product of its colours, and a net to the
morphism of induced objects that it gives under the adjunction between the induction and the
forgetful functor. -/
def toCenter : CutNetCat k C ⥤ DrinfeldCenter C where
  obj L := DrinfeldCenter.induction h (listObj (fun X : C => X) L)
  map {L L'} t := Tube.toCenter k h (listObj (fun X : C => X) L) (listObj (fun X : C => X) L') t
  map_id _ := Tube.toCenter_id k h _
  map_comp s t := Tube.toCenter_comp k h _ _ _ s t

/-- The functor to the Drinfeld centre is additive. -/
instance toCenter_additive : (toCenter k h).Additive where
  map_add {L L' s t} :=
    map_add (Tube.toCenter k h (listObj (fun X : C => X) L) (listObj (fun X : C => X) L')) s t

/-- The functor to the Drinfeld centre is faithful. -/
instance toCenter_faithful : (toCenter k h).Faithful where
  map_injective {_ _} := (Tube.toCenter_bijective k h _ _).1

/-- The functor to the Drinfeld centre is full. -/
instance toCenter_full : (toCenter k h).Full where
  map_surjective {_ _} := (Tube.toCenter_bijective k h _ _).2

/-- If every morphism of the Drinfeld centre is von Neumann regular, every object `Y` of the
centre is a retract of an object in the image of the functor from the cut nets: of the
induction of the object under `Y`, by the counit of the adjunction. -/
theorem exists_retract_toCenter
    (hreg : ∀ {A B : DrinfeldCenter C} (φ : A ⟶ B), ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ)
    (Y : DrinfeldCenter C) :
    ∃ (L : CutNetCat k C) (i : Y ⟶ (toCenter k h).obj L) (π : (toCenter k h).obj L ⟶ Y),
      i ≫ π = 𝟙 Y := by
  let V : C := listObj (fun X : C => X) [(DrinfeldCenter.forget C).obj Y]
  let e : (DrinfeldCenter.induction h V ⟶ Y) ≃ₗ[k] (V ⟶ (DrinfeldCenter.forget C).obj Y) :=
    Tube.centerHomEquiv k h V Y
  let π : DrinfeldCenter.induction h V ⟶ Y := e.symm (ρ_ ((DrinfeldCenter.forget C).obj Y)).hom
  have hπ : Tube.centerUnit k h V ≫ (DrinfeldCenter.forget C).map π =
      (ρ_ ((DrinfeldCenter.forget C).obj Y)).hom := e.apply_symm_apply _
  obtain ⟨ψ, hψ⟩ := hreg π
  have key : ψ ≫ π = 𝟙 Y := by
    apply DrinfeldCenter.hom_ext
    have h1 := congrArg (fun f => Tube.centerUnit k h V ≫ (DrinfeldCenter.forget C).map f) hψ
    simp only [Functor.map_comp] at h1
    rw [← Category.assoc, hπ] at h1
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    exact (cancel_epi (ρ_ ((DrinfeldCenter.forget C).obj Y)).hom).1
      (h1.trans (Category.comp_id _).symm)
  exact ⟨CutNetCat.obj k [(DrinfeldCenter.forget C).obj Y], ψ, π, key⟩

end CutNetCat

end TensorCat
