import Canon.Lemmas.RefinedNotions.StringNet.Completion
import Canon.Lemmas.RefinedNotions.StringNet.LoopTubes
import Canon.Lemmas.Published5.StringNet.BoxProduct

/-!
# Objects of the centre on the boundary circles

The boundary circles of a surface carry objects of the Drinfeld centre. The string-net space is then
that of one leg on each circle, coloured by the object under the object of the centre, modulo the
loops along the boundary that cross this leg by the half-braiding.

## Main definitions

* `RefinedNotions.StringNet.oneLeg`: the boundary value with one leg.
* `RefinedNotions.StringNet.loopNet`: the leg with a loop.
* `RefinedNotions.StringNet.actAt`: the action of the string nets on the annulus at one circle.
* `RefinedNotions.StringNet.loopRelations`: the relations by which the loops are their dimensions.

## Main results

* `RefinedNotions.StringNet.exists_equivalence_loops`: objects of the centre as quotients of one leg.
* `RefinedNotions.StringNet.exists_boundarySpace_equiv`: the string-net space as a quotient.
* `RefinedNotions.StringNet.loopRelations_eq_span_dual`: loops coloured by duals suffice.
-/

open CategoryTheory Limits MonoidalCategory TensorCat Idempotents Published5.StringNet
open BordismPresentation.StringNet
open scoped Manifold

universe w s v u

namespace RefinedNotions.StringNet

section Pivotal

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C]

/-- The boundary value with one leg on the circle, coloured by the object under `Y`. -/
noncomputable def oneLeg (Y : DrinfeldCenter C) : CircleValue C :=
  ⟨[(1 / 2, (DrinfeldCenter.forget C).obj Y)], List.pairwise_singleton _ _, by norm_num⟩

/-- The leg coloured by `Y` with a loop coloured by `X`, which crosses the leg by the
half-braiding. -/
noncomputable def loopNet (Y : DrinfeldCenter C) (X : C) :
    CircleCat.obj k (oneLeg Y) ⟶ CircleCat.obj k (oneLeg Y) :=
  (cutAnnulus k (isUnitCentral_of_isFusion k C) (oneLeg Y) (oneLeg Y)).symm (Tube.crossLoop k Y X)

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]

/-- The action of families of string nets on the annulus, one along each boundary circle. -/
noncomputable def actHom (c : Collars σ A) (V W : A → CircleValue C) :
    MultilinearMap k (fun a => CircleCat.obj k (V a) ⟶ CircleCat.obj k (W a))
      (SpaceWithLegs k σ c.interior (c.value V) →ₗ[k] SpaceWithLegs k σ c.interior (c.value W)) :=
  c.insertSpace k

theorem actHom_id (c : Collars σ A) (W : A → CircleValue C)
    (z : SpaceWithLegs k σ c.interior (c.value W)) :
    actHom k c W W (fun a => 𝟙 (CircleCat.obj k (W a))) z = z :=
  LinearMap.congr_fun (c.insertSpace_identityGraph k (isUnitCentral_of_isFusion k C)) z

theorem actHom_comp (c : Collars σ A) {U V W : A → CircleValue C}
    (f : ∀ a, CircleCat.obj k (U a) ⟶ CircleCat.obj k (V a))
    (g : ∀ a, CircleCat.obj k (V a) ⟶ CircleCat.obj k (W a))
    (z : SpaceWithLegs k σ c.interior (c.value U)) :
    actHom k c V W g (actHom k c U V f z) = actHom k c U W (fun a => f a ≫ g a) z := by
  refine (LinearMap.congr_fun (c.act_tprod k (V := V) (W := W) g).symm _).trans
    ((congrArg _ (LinearMap.congr_fun (c.act_tprod k (V := U) (W := V) f).symm z)).trans ?_)
  refine (LinearMap.congr_fun (c.act_comp k (U := U) (V := V) (W := W)
    (PiTensorProduct.tprod k f) (PiTensorProduct.tprod k g)) z).symm.trans ?_
  exact LinearMap.congr_fun ((congrArg (c.act k (V := U) (W := W))
    (PiTensorProduct.map₂_tprod_tprod ..)).trans (c.act_tprod k _)) z

open scoped Classical in
/-- The action of the string nets on the annulus along the boundary circle `a`. -/
noncomputable def actAt (c : Collars σ A) {W : A → CircleValue C} (a : A) :
    (CircleCat.obj k (W a) ⟶ CircleCat.obj k (W a)) →ₗ[k]
      Module.End k (SpaceWithLegs k σ c.interior (c.value W)) :=
  (actHom k c W W).toLinearMap (fun b => 𝟙 (CircleCat.obj k (W b))) a

theorem actAt_id (c : Collars σ A) {W : A → CircleValue C} (a : A)
    (z : SpaceWithLegs k σ c.interior (c.value W)) :
    actAt k c a (𝟙 (CircleCat.obj k (W a))) z = z := by
  classical
  refine Eq.trans ?_ (actHom_id k c W z)
  rw [actAt, MultilinearMap.toLinearMap_apply, Function.update_eq_self]

open scoped Classical in
theorem actAt_actHom (c : Collars σ A) {V W : A → CircleValue C} (a : A)
    (g : CircleCat.obj k (W a) ⟶ CircleCat.obj k (W a))
    (f : ∀ a, CircleCat.obj k (V a) ⟶ CircleCat.obj k (W a))
    (z : SpaceWithLegs k σ c.interior (c.value V)) :
    actAt k c a g (actHom k c V W f z) =
      actHom k c V W (Function.update f a (f a ≫ g)) z := by
  rw [actAt, MultilinearMap.toLinearMap_apply, actHom_comp]
  congr 2
  funext b
  by_cases h : b = a
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h, Category.comp_id]

theorem actAt_comp (c : Collars σ A) {W : A → CircleValue C} (a : A)
    (f g : CircleCat.obj k (W a) ⟶ CircleCat.obj k (W a))
    (z : SpaceWithLegs k σ c.interior (c.value W)) :
    actAt k c a (f ≫ g) z = actAt k c a g (actAt k c a f z) := by
  classical
  have h1 : actAt k c a f z =
      actHom k c W W (Function.update (fun b => 𝟙 (CircleCat.obj k (W b))) a f) z := rfl
  rw [h1, actAt_actHom, Function.update_self, Function.update_idem]
  rfl

/-- The relations by which each loop along a boundary circle is its dimension. -/
noncomputable def loopRelations (c : Collars σ A) (Y : A → DrinfeldCenter C) :
    Submodule k (SpaceWithLegs k σ c.interior (c.value fun a => oneLeg (Y a))) :=
  Submodule.span k {z | ∃ a X x, z =
    actAt k c (W := fun a => oneLeg (Y a)) a (loopNet k (Y a) X) x -
      PivotalCategoryB.scalarDim k X • x}

end Pivotal

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **The Drinfeld centre is the completed category of boundary values on the circle**, and the
object `Y` is the quotient of one leg by the loops. -/
theorem exists_equivalence_loops : ∃ K : DrinfeldCenter C ≌ Karoubi (Mat_ (CircleCat k C)),
    ∀ Y : DrinfeldCenter C,
      ∃ (i : K.functor.obj Y ⟶ (circleEmbedding k C).obj (CircleCat.obj k (oneLeg Y)))
        (r : (circleEmbedding k C).obj (CircleCat.obj k (oneLeg Y)) ⟶ K.functor.obj Y),
        i ≫ r = 𝟙 _ ∧
        (∀ X : C, (circleEmbedding k C).map (loopNet k Y X) ≫ r =
          PivotalCategoryB.scalarDim k X • r) ∧
        ∀ f : CircleCat.obj k (oneLeg Y) ⟶ CircleCat.obj k (oneLeg Y),
          (circleEmbedding k C).map f ≫ r = 0 →
            f ∈ Submodule.span k {x | ∃ (X : C)
              (g : CircleCat.obj k (oneLeg Y) ⟶ CircleCat.obj k (oneLeg Y)),
              x = g ≫ loopNet k Y X - PivotalCategoryB.scalarDim k X • g} := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hbi : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have hic : IsIdempotentComplete C := by
    let := IsLocallyFinite.toAbelian k C
    infer_instance
  have : HasFiniteBiproducts (DrinfeldCenter C) := CenterBiproduct.hasFiniteBiproducts
  have : IsIdempotentComplete (DrinfeldCenter C) := CenterRetract.isIdempotentComplete
  have h := isSplitSemisimple_out k (inferInstance : IsFusion k C)
  let G' : TubeCat k C ⥤ DrinfeldCenter C := CutNetCat.toCenter k h
  have : G'.Additive := CutNetCat.toCenter_additive k h
  have : G'.Full := CutNetCat.toCenter_full k h
  have : G'.Faithful := CutNetCat.toCenter_faithful k h
  let G : CircleCat k C ⥤ DrinfeldCenter C := cutCircle k C ⋙ G'
  have : G.Additive := inferInstanceAs (cutCircle k C ⋙ G').Additive
  have : G.Full := inferInstanceAs (cutCircle k C ⋙ G').Full
  have : G.Faithful := inferInstanceAs (cutCircle k C ⋙ G').Faithful
  let ε (Y : DrinfeldCenter C) : G.obj (CircleCat.obj k (oneLeg Y)) ⟶ Y := Tube.strandCounit h Y
  have hε (Y : DrinfeldCenter C) : ∃ s, s ≫ ε Y = 𝟙 Y := Tube.exists_comp_strandCounit k h Y
  obtain ⟨K, ⟨e⟩⟩ := exists_completion_equivalence G fun Y => ⟨_, _, ε Y, (hε Y).choose_spec⟩
  refine ⟨K, fun Y => ?_⟩
  obtain ⟨s, hs⟩ := hε Y
  have key {V : CircleCat k C} (f : V ⟶ CircleCat.obj k (oneLeg Y)) :
      (circleEmbedding k C).map f ≫ e.inv.app _ ≫ K.functor.map (ε Y) =
        e.inv.app _ ≫ K.functor.map (G.map f ≫ ε Y) := by
    rw [← Category.assoc, e.inv.naturality, Category.assoc, K.functor.map_comp]
    rfl
  refine ⟨K.functor.map s ≫ e.hom.app _, e.inv.app _ ≫ K.functor.map (ε Y), ?_, fun X => ?_,
    fun f hf => ?_⟩
  · rw [Category.assoc, Iso.hom_inv_id_app_assoc, ← K.functor.map_comp, hs, K.functor.map_id]
  · have h1 : G.map (loopNet k Y X) ≫ ε Y =
        G.map (PivotalCategoryB.scalarDim k X • 𝟙 _) ≫ ε Y := by
      have h2 : G.map (PivotalCategoryB.scalarDim k X • 𝟙 (CircleCat.obj k (oneLeg Y))) =
          PivotalCategoryB.scalarDim k X • 𝟙 _ := by
        refine (congrArg G'.map ((cutCircle k C).map_smul _ _)).trans ?_
        refine (map_smul (Tube.toCenter k h _ _) _ _).trans ?_
        exact congrArg _ (G.map_id (CircleCat.obj k (oneLeg Y)))
      rw [h2, Linear.smul_comp, Category.id_comp]
      refine Eq.trans (congrArg (· ≫ ε Y) (congrArg (Tube.toCenter k h _ _)
        ((cutAnnulus k (isUnitCentral_of_isFusion k C) _ _).apply_symm_apply _))) ?_
      exact Tube.toCenter_crossLoop_comp k h Y X
    rw [key, h1, ← key]
    have h2 : (circleEmbedding k C).map
        (PivotalCategoryB.scalarDim k X • 𝟙 (CircleCat.obj k (oneLeg Y))) =
          PivotalCategoryB.scalarDim k X • 𝟙 _ :=
      congrArg (PivotalCategoryB.scalarDim k X • ·) ((circleEmbedding k C).map_id _)
    rw [h2, Linear.smul_comp, Category.id_comp]
  · have h1 : G.map f ≫ ε Y = 0 := by
      have h2 := key (V := CircleCat.obj k (oneLeg Y)) 0
      rw [Functor.map_zero, zero_comp, ← hf, key, cancel_epi] at h2
      rw [K.functor.map_injective h2, Functor.map_zero, zero_comp]
    let L := cutAnnulus k (isUnitCentral_of_isFusion k C) (oneLeg Y) (oneLeg Y)
    rw [← L.symm_apply_apply f]
    refine (Submodule.span_le (p := (Submodule.span k _).comap L.symm.toLinearMap)).2 ?_
      (Tube.mem_span_of_comp_eq_zero k h Y (L f) h1)
    rintro _ ⟨X, g, rfl⟩
    refine Submodule.subset_span ⟨X, L.symm g, (LinearEquiv.symm_apply_eq L).2 ?_⟩
    refine Eq.trans ?_ (map_sub L _ _).symm
    refine congrArg₂ (· - ·) ?_ ?_
    · refine Eq.trans ?_ (cutAnnulus_stackSpace k (isUnitCentral_of_isFusion k C) (L.symm g)
        (loopNet k Y X)).symm
      exact (congrArg₂ (fun x y => Tube.comp k _ _ _ x y) (L.apply_symm_apply g)
        (L.apply_symm_apply (Tube.crossLoop k Y X))).symm
    · exact ((L.map_smul _ _).trans (congrArg _ (L.apply_symm_apply g))).symm

variable {C} in
omit [IsAlgClosed k] [CharZero k] in
/-- The loops coloured by duals give the same relations. -/
theorem loopRelations_eq_span_dual {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]
    (c : Collars σ A) (Y : A → DrinfeldCenter C) :
    loopRelations k c Y = Submodule.span k {z | ∃ a X x, z =
      actAt k c (W := fun a => oneLeg (Y a)) a (loopNet k (Y a) (Xᘁ : C)) x -
        PivotalCategoryB.scalarDim k X • x} := by
  have hdim (X : C) : PivotalCategoryB.scalarDim k (Xᘁ : C) = PivotalCategoryB.scalarDim k X :=
    PivotalCategoryB.scalarDim_rightDual_of_isSpherical k IsFusion.unit_end X
  refine congrArg _ (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨a, X, x, rfl⟩
    refine ⟨a, (Xᘁ : C), x, ?_⟩
    rw [hdim, loopNet, loopNet, Tube.crossLoop_congr k (Y a) (PivotalCategoryB.pivotalIso X)]
  · rintro ⟨a, X, x, rfl⟩
    exact ⟨a, (Xᘁ : C), x, by rw [hdim]⟩

/-- **Objects of the centre on the boundary circles.** The string-net space is the space of one leg
on each circle modulo the loops along the boundary. -/
theorem exists_boundarySpace_equiv : ∃ K : DrinfeldCenter C ≌ Karoubi (Mat_ (CircleCat k C)),
    ∀ {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
      {σ : SurfaceOrientation S} {A : Type} [Fintype A] (c : Collars σ A)
      (Y : A → DrinfeldCenter C), Nonempty
        (BoundarySpace k c (boxProduct k fun a => K.functor.obj (Y a)) ≃ₗ[k]
          SpaceWithLegs k σ c.interior (c.value fun a => oneLeg (Y a)) ⧸ loopRelations k c Y) := by
  classical
  obtain ⟨K, hK⟩ := exists_equivalence_loops k C
  refine ⟨K, fun {S _ _ _ σ A _} c Y => ?_⟩
  choose i r hir hloop hker using fun a => hK (Y a)
  let W : A → CircleValue C := fun a => oneLeg (Y a)
  let π := BoundarySpace.pair k (c := c) W (boxIn k r)
  have hsurj : Function.Surjective π := fun z => by
    refine ⟨BoundarySpace.valueEquiv k W (BoundarySpace.map k (boxOut k i) z), ?_⟩
    refine (BoundarySpace.pair_valueEquiv k _ _).trans ?_
    rw [BoundarySpace.map_map, boxOut_comp_boxIn k hir, BoundarySpace.map_id]
  suffices h : LinearMap.ker π = loopRelations k c Y from
    ⟨(π.quotKerEquivOfSurjective hsurj).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ h⟩
  refine le_antisymm (fun z hz => ?_) (Submodule.span_le.2 ?_)
  · choose e he using fun a => (circleEmbedding k C).map_surjective (r a ≫ i a)
    have hact (a : A) (x : SpaceWithLegs k σ c.interior (c.value W)) :
        actAt k c (W := W) a (𝟙 _ - e a) x ∈ loopRelations k c Y := by
      refine (Submodule.span_le (p := (loopRelations k c Y).comap
        (LinearMap.applyₗ x ∘ₗ actAt k c (W := W) a))).2 ?_ (hker a _ ?_)
      · rintro _ ⟨X, g, rfl⟩
        refine Submodule.subset_span ⟨a, X, actAt k c (W := W) a g x, ?_⟩
        refine (LinearMap.congr_fun (map_sub (actAt k c (W := W) a) _ _) x).trans ?_
        rw [LinearMap.sub_apply, actAt_comp, map_smul, LinearMap.smul_apply]
      · rw [Functor.map_sub, he, CategoryTheory.Functor.map_id, Preadditive.sub_comp,
          Category.id_comp, Category.assoc, hir, Category.comp_id, sub_self]
    have hfin (s : Finset A) : z - actHom k c W W (fun b => if b ∈ s then e b else 𝟙 _) z ∈
        loopRelations k c Y := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, if_false]
        rw [actHom_id, sub_self]
        exact Submodule.zero_mem _
      | insert a s has ih =>
        have h1 : actHom k c W W (fun b => if b ∈ insert a s then e b else 𝟙 _) z =
            actAt k c a (e a) (actHom k c W W (fun b => if b ∈ s then e b else 𝟙 _) z) := by
          rw [actAt_actHom]
          congr 2
          funext b
          by_cases h : b = a
          · subst h
            rw [Function.update_self, if_pos (Finset.mem_insert_self b s), if_neg has,
              Category.id_comp]
          · rw [Function.update_of_ne h]
            simp only [Finset.mem_insert, h, false_or]
        have h2 := add_mem ih (hact a (actHom k c W W (fun b => if b ∈ s then e b else 𝟙 _) z))
        rwa [map_sub, LinearMap.sub_apply, actAt_id, ← h1, sub_add_sub_cancel] at h2
    have h0 : actHom k c W W e z = 0 := by
      refine (LinearMap.congr_fun (c.act_tprod k (V := W) (W := W) e).symm z).trans ?_
      refine (BoundarySpace.valueEquiv_pair k _ z).symm.trans ?_
      refine (congrArg (fun φ => BoundarySpace.valueEquiv k W (BoundarySpace.pair k W φ z))
        (boxIn_comp_boxOut k fun a => (he a).symm).symm).trans ?_
      refine (congrArg _ (BoundarySpace.map_pair k (boxOut k i) (boxIn k r) z).symm).trans ?_
      refine (congrArg (fun y => BoundarySpace.valueEquiv k W (BoundarySpace.map k (boxOut k i) y))
        (LinearMap.mem_ker.1 hz)).trans ?_
      rw [map_zero, map_zero]
    have h1 := hfin Finset.univ
    simp only [Finset.mem_univ, if_true] at h1
    rwa [h0, sub_zero] at h1
  · rintro _ ⟨a, X, x, rfl⟩
    refine LinearMap.mem_ker.2 ((map_sub π _ _).trans (sub_eq_zero.2 ?_))
    refine (pair_boxIn_insertSpace k r _ x).trans ?_
    have h1 := (boxInMap k (fun a => K.functor.obj (Y a)) W).map_update_smul r a
      (PivotalCategoryB.scalarDim k X) (r a)
    rw [Function.update_eq_self] at h1
    refine (congrArg (fun φ => BoundarySpace.pair k W φ x)
      (Eq.trans (congrArg (boxIn k) (funext fun b => ?_)) h1)).trans ?_
    · by_cases h : b = a
      · subst h
        refine Eq.trans ?_ (Function.update_self b (PivotalCategoryB.scalarDim k X • r b) r).symm
        refine Eq.trans ?_ (hloop b X)
        exact congrArg (fun f => (circleEmbedding k C).map f ≫ r b) (Function.update_self ..)
      · refine Eq.trans ?_ (Function.update_of_ne h (PivotalCategoryB.scalarDim k X • r a) r).symm
        refine Eq.trans ?_ (Category.id_comp (r b))
        exact congrArg (· ≫ r b) ((congrArg (circleEmbedding k C).map
          (Function.update_of_ne h ..)).trans ((circleEmbedding k C).map_id _))
    · refine (LinearMap.congr_fun (map_smul (BoundarySpace.pair k W) _ (boxIn k r)) x).trans ?_
      exact (map_smul π _ x).symm

end RefinedNotions.StringNet
