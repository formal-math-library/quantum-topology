import Canon.Lemmas.Center.Averaging
import Canon.Lemmas.Center.LoopAverage
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.SphericalDimNeZero
import Canon.Lemmas.TensorCat.TubeCenterEquivalence

/-!
# The projector of an object of the Drinfeld centre

For `C` with `IsSpherical C` and `IsFusion k C`, every object `Y` of the Drinfeld centre is a retract
of the induction of the object of `C` under it. The projector to it is given by nets on the annulus:
loops that cross the radial strand `Y` by its half-braiding, one for each simple object and with its
dimension as weight (Kirillov, *String-net model of Turaev–Viro invariants*, Figure 16 and
Lemma 8.3).

## Main definitions and results

* `TensorCat.Tube.crossLoop`, `TensorCat.Tube.loopProjector`: the loop in one colour, and the
  projector.
* `TensorCat.Tube.exists_toCenter_loopProjector`: it is the projector to an object of the centre.
* `TensorCat.exists_karoubi_mat_equivalence_retract`: the equivalence of an idempotent complete
  category with a completion carries retracts to retracts.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

namespace TensorCat

section Completion

open Idempotents

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasFiniteBiproducts D]

/-- The extension of an additive functor to the completion under finite direct sums restricts to
the functor. -/
def embeddingCompMatExtension (G : A ⥤ D) [G.Additive] : Mat_.embedding A ⋙ matExtension G ≅ G :=
  NatIso.ofComponents (fun X =>
    { hom := biproduct.π (fun _ : PUnit => G.obj X) PUnit.unit
      inv := biproduct.ι (fun _ : PUnit => G.obj X) PUnit.unit
      hom_inv_id := by
        refine biproduct.hom_ext' _ _ fun i => ?_
        obtain rfl : i = PUnit.unit := rfl
        exact (biproduct.ι_π_self_assoc ..).trans (Category.comp_id _).symm
      inv_hom_id := biproduct.ι_π_self _ _ }) fun {X Y} f => by
    refine biproduct.hom_ext' (f := fun _ : PUnit.{1} => G.obj X) _ _ fun i => ?_
    obtain rfl : i = PUnit.unit := rfl
    refine Eq.trans ?_ (biproduct.ι_π_self_assoc (fun _ : PUnit => G.obj X) PUnit.unit _).symm
    exact (congrArg _ (biproduct.matrix_π (fun _ _ : PUnit => G.map f) PUnit.unit)).trans
      (biproduct.ι_desc _ PUnit.unit)

/-- **The equivalence with a completion and retracts.** A fully faithful additive functor `G` of
whose values all objects are retracts extends to an equivalence from the completion under finite
direct sums and idempotents. The inverse carries the image of an idempotent `G p` to that of
`p`. -/
theorem exists_karoubi_mat_equivalence_retract [IsIdempotentComplete D] (G : A ⥤ D) [G.Additive]
    [G.Full] [G.Faithful]
    (hG : ∀ Y : D, ∃ (X : A) (i : Y ⟶ G.obj X) (r : G.obj X ⟶ Y), i ≫ r = 𝟙 Y) :
    ∃ E : D ≌ Karoubi (Mat_ A), ∀ (Y : D) (X : A) (s : Y ⟶ G.obj X) (r : G.obj X ⟶ Y)
      (p : X ⟶ X), s ≫ r = 𝟙 Y → r ≫ s = G.map p →
      ∃ (s' : E.functor.obj Y ⟶ (Mat_.embedding A ⋙ toKaroubi _).obj X)
        (r' : (Mat_.embedding A ⋙ toKaroubi _).obj X ⟶ E.functor.obj Y),
        s' ≫ r' = 𝟙 _ ∧ r' ≫ s' = (Mat_.embedding A ⋙ toKaroubi _).map p := by
  let e := (functorExtension (Mat_ A) D).obj (matExtension G)
  have : e.IsEquivalence :=
    functorExtension_obj_isEquivalence (matExtension G) (exists_retract_matExtension G hG)
  let η : (Mat_.embedding A ⋙ toKaroubi _) ⋙ e ≅ G :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
      (toKaroubiCompFunctorExtensionObjIso (matExtension G)) ≪≫ embeddingCompMatExtension G
  refine ⟨e.asEquivalence.symm, fun Y X s r p h1 h2 => ?_⟩
  let c : e.obj (e.asEquivalence.symm.functor.obj Y) ≅ Y := e.asEquivalence.counitIso.app Y
  refine ⟨e.preimage (c.hom ≫ s ≫ η.inv.app X), e.preimage (η.hom.app X ≫ r ≫ c.inv),
    e.map_injective ?_, e.map_injective ?_⟩
  · rw [e.map_comp, e.map_preimage, e.map_preimage, e.map_id]
    simp [reassoc_of% h1]
  · rw [e.map_comp, e.map_preimage, e.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h2]
    rw [← η.hom.naturality_assoc]
    simp

end Completion

universe w v u

open CenterInduction

attribute [local instance] PivotalCategoryB.leftDualPairing TensorCat.centerPreadditive
  TensorCat.centerLinear

namespace Tube

section CrossLoop

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {V : C} {Y : DrinfeldCenter C} (v : V ≅ (DrinfeldCenter.forget C).obj Y)

/-- The loop around the annulus coloured `Z` that crosses the radial strand, an object of the
Drinfeld centre, by its half-braiding. -/
def crossLoop (Z : C) : Hom k V V :=
  mk k Z (Z ◁ v.hom ≫ (DrinfeldCenter.halfBraiding Y Z).inv ≫ v.inv ▷ Z)

/-- The loops in isomorphic colours are equal. -/
theorem crossLoop_eq_of_iso {Z W : C} (e : Z ≅ W) : crossLoop k v Z = crossLoop k v W := by
  rw [crossLoop, crossLoop, ← mk_conj k e]
  congr 1
  have h1 := CenterAveraging.halfBraiding_inv_naturality Y e.hom
  calc
    _ = (e.inv ▷ V ≫ Z ◁ v.hom) ≫ (DrinfeldCenter.halfBraiding Y Z).inv ≫ v.inv ▷ Z ≫
          V ◁ e.hom := by simp only [Category.assoc]
    _ = W ◁ v.hom ≫ e.inv ▷ _ ≫ ((DrinfeldCenter.halfBraiding Y Z).inv ≫ _ ◁ e.hom) ≫
          v.inv ▷ W := by
      rw [← whisker_exchange, ← whisker_exchange]
      simp only [Category.assoc]
    _ = _ := by
      rw [h1, Category.assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
        Category.id_comp]

/-- The projector to an object of the Drinfeld centre: the loops around the annulus in all simple
colours that cross the radial strand by the half-braiding, weighted by their dimensions and divided
by the dimension of the category. -/
def loopProjector [RightRigidCategory C] [PivotalCategoryB C] : Hom k V V :=
  (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ •
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out • crossLoop k v i.out

end CrossLoop

section Average

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [HasFiniteBiproducts C] {ι : Type*} [Fintype ι] {X : ι → C}
  (h : IsSplitSemisimple k X) {V : C} {Y : DrinfeldCenter C}
  (v : V ≅ (DrinfeldCenter.forget C).obj Y)

/-- The loops in the duals of a family, weighted, are the average of the unit of the induction. -/
theorem toUnit_sum_crossLoop (d : ι → k) :
    toUnit k h V V (∑ i, d i • crossLoop k v ((X i)ᘁ : C)) =
      v.hom ≫ CenterAveraging.average X (fun i => ((X i)ᘁ : C)) d Y (DrinfeldCenter.induction h V)
        (v.inv ≫ centerUnit k h V) := by
  rw [map_sum, CenterAveraging.average, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Linear.comp_smul, crossLoop, toUnit_mk]
  congr 1
  have hσ : (DrinfeldCenter.halfBraiding (DrinfeldCenter.induction h V) (X i)).inv =
      tau (fun i => ((X i)ᘁ : C)) V h ((X i)ᘁ : C) (X i) := by
    have h1 : (DrinfeldCenter.halfBraiding (DrinfeldCenter.induction h V) (X i)).hom =
        sigma (fun i => ((X i)ᘁ : C)) V h (X i) ((X i)ᘁ : C) := rfl
    have h2 := sigma_tau (fun i => ((X i)ᘁ : C)) V h ((X i)ᘁ : C) (X i) ((X i)ᘁ : C)
    rw [← h1] at h2
    exact ((Iso.hom_comp_eq_id _).1 h2).symm
  have h3 : Pivotal.rightPartialTrace (X i) ((X i)ᘁ : C) (CenterAveraging.conj Y
      (DrinfeldCenter.induction h V) (v.inv ≫ centerUnit k h V) (X i)) =
      tubeUnit (fun i => ((X i)ᘁ : C)) h ((X i)ᘁ : C) (X i)
        ((DrinfeldCenter.halfBraiding Y ((X i)ᘁ : C)).inv ≫ v.inv ▷ ((X i)ᘁ : C)) := by
    rw [CenterAveraging.conj, hσ]
    exact rightPartialTrace_inductionUnit (fun i => ((X i)ᘁ : C)) h V
      (Sigma.snd (show Center C from Y)) v.inv (X i) ((X i)ᘁ : C)
  refine Eq.trans ?_ (congrArg (fun f => v.hom ≫ f) h3).symm
  refine Eq.trans ?_ (comp_tubeUnit (fun i => ((X i)ᘁ : C)) h V v.hom ((X i)ᘁ : C) (X i) _).symm
  have key := tubeUnit_slide (fun i => ((X i)ᘁ : C)) h ((X i)ᘁ : C) (X i) ((X i)ᘁ : C)
    (((X i)ᘁ : C)ᘁ : C) (𝟙 _) (PivotalCategoryB.matesAgree_id_rightDual (X i))
    (((X i)ᘁ : C) ◁ v.hom ≫ (DrinfeldCenter.halfBraiding Y ((X i)ᘁ : C)).inv ≫
      v.inv ▷ ((X i)ᘁ : C))
  rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id] at key
  exact key.symm

/-- The loops in the duals of a family of simple objects, weighted by their left dimensions `d` and
divided by the sum of the products of the left and right dimensions, are the projector to an object
of the Drinfeld centre. -/
theorem exists_toCenter_sum_crossLoop (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (hu : ∃ u, Nonempty (X u ≅ 𝟙_ C)) (d d' : ι → k)
    (hd : ∀ i, Pivotal.leftTrace (X i) ((X i)ᘁ : C) (𝟙 _) = d i • 𝟙 _)
    (hd' : ∀ i, Pivotal.rightTrace (X i) ((X i)ᘁ : C) (𝟙 _) = d' i • 𝟙 _)
    (hD : ∑ i, d i * d' i ≠ 0) :
    ∃ (s : Y ⟶ DrinfeldCenter.induction h V) (r : DrinfeldCenter.induction h V ⟶ Y),
      s ≫ r = 𝟙 Y ∧ r ≫ s = toCenter k h V V
        ((∑ i, d i * d' i)⁻¹ • ∑ i, d i • crossLoop k v ((X i)ᘁ : C)) := by
  let r : DrinfeldCenter.induction h V ⟶ Y := (centerHomEquiv k h V Y).symm v.hom
  have hr : centerUnit k h V ≫ (DrinfeldCenter.forget C).map r = v.hom :=
    (centerHomEquiv k h V Y).apply_symm_apply v.hom
  let a := CenterAveraging.average X (fun i => ((X i)ᘁ : C)) d Y (DrinfeldCenter.induction h V)
    (v.inv ≫ centerUnit k h V)
  have ha := CenterAveraging.average_comm X (fun i => ((X i)ᘁ : C)) d hd h.orth h.scalar h0 hu
    h.decomp Y (DrinfeldCenter.induction h V) (v.inv ≫ centerUnit k h V)
  refine ⟨(∑ i, d i * d' i)⁻¹ • DrinfeldCenter.homMk a ha, r, DrinfeldCenter.hom_ext ?_, ?_⟩
  · rw [Functor.map_comp, DrinfeldCenter.forget_map_smul, DrinfeldCenter.forget_map_homMk,
      Linear.smul_comp]
    have h1 := CenterAveraging.average_comp X (fun i => ((X i)ᘁ : C)) d (𝟙 Y)
      (v.inv ≫ centerUnit k h V) r
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Category.assoc, hr,
      Iso.inv_hom_id, ← CategoryTheory.Functor.map_id,
      CenterAveraging.average_map X (fun i => ((X i)ᘁ : C)) d d' hd'] at h1
    rw [← h1, smul_smul, inv_mul_cancel₀ hD, one_smul]
  · apply (centerHomEquiv k h V (DrinfeldCenter.induction h V)).injective
    rw [centerHomEquiv_toCenter, map_smul, toUnit_sum_crossLoop]
    change centerUnit k h V ≫ (DrinfeldCenter.forget C).map (r ≫ _) = _
    rw [Functor.map_comp, ← Category.assoc, hr, DrinfeldCenter.forget_map_smul,
      DrinfeldCenter.forget_map_homMk, Linear.comp_smul]
    rfl

end Average

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] [HasFiniteBiproducts C]
  [Fintype (SimpleClass C)] (h : IsSplitSemisimple k fun a : SimpleClass C => a.out)

/-- **The projector to an object of the Drinfeld centre** is given by the loops around the annulus
that cross the radial strand by the half-braiding. -/
theorem exists_toCenter_loopProjector {V : C} {Y : DrinfeldCenter C}
    (v : V ≅ (DrinfeldCenter.forget C).obj Y) :
    ∃ (s : Y ⟶ DrinfeldCenter.induction h V) (r : DrinfeldCenter.induction h V ⟶ Y),
      s ≫ r = 𝟙 Y ∧ r ≫ s = toCenter k h V V (loopProjector k v) := by
  have hC : IsFusion k C := inferInstance
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := hC.unit_end
  have hsimple : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hd : ∀ i : SimpleClass C, Pivotal.leftTrace i.out (i.outᘁ : C) (𝟙 _) =
      PivotalCategoryB.scalarDim k i.out • 𝟙 _ := by
    intro i
    rw [← PivotalCategoryB.leftTrace_eq]
    exact (endScalar_smul_id_eq hunit _).symm
  have hd' : ∀ i : SimpleClass C, Pivotal.rightTrace i.out (i.outᘁ : C) (𝟙 _) =
      PivotalCategoryB.scalarDim k i.out • 𝟙 _ := by
    intro i
    rw [← PivotalCategoryB.rightTrace_eq, ← IsSpherical.leftTrace_eq_rightTrace]
    exact (endScalar_smul_id_eq hunit _).symm
  have hsum : ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out *
      PivotalCategoryB.scalarDim k i.out = ∑ᶠ i : SimpleClass C,
        PivotalCategoryB.scalarDim k i.out ^ 2 := by
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  have hne := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
  have key := exists_toCenter_sum_crossLoop k h v (fun i => SimpleClass.id_out_ne_zero i)
    ⟨SimpleClass.mk (𝟙_ C), SimpleClass.nonempty_out_mk_iso (𝟙_ C)⟩ _ _ hd hd' (hsum ▸ hne)
  have h1 : ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
      crossLoop k v (i.outᘁ : C) = ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
        crossLoop k v i.out := by
    refine Eq.trans ?_ (Equiv.sum_comp (SimpleClass.dual_involutive k).toPerm fun i =>
      PivotalCategoryB.scalarDim k i.out • crossLoop k v i.out)
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k i
    have e : (SimpleClass.dual k i).out ≅ (i.outᘁ : C) := rightDualIso p inferInstance
    change _ = PivotalCategoryB.scalarDim k (SimpleClass.dual k i).out •
      crossLoop k v (SimpleClass.dual k i).out
    rw [crossLoop_eq_of_iso k v e, PivotalCategoryB.scalarDim_eq_of_iso k e,
      PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hunit]
  rwa [h1, hsum, ← finsum_eq_sum_of_fintype fun i : SimpleClass C =>
    PivotalCategoryB.scalarDim k i.out • crossLoop k v i.out] at key

end Tube

end TensorCat
