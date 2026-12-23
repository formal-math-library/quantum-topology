import Canon.ChainFactorization.DeligneCentre
import Canon.Lemmas.FurtherTheory.SetCentres.SideBySide
import Canon.Models.FurtherTheory.SetCentres.CentresExist

/-!
# The centre of a set is the monoid of its maps

An algebra over the little intervals in sets is a monoid: two elements are multiplied by putting
their intervals side by side.  The centre of an algebra over the little `0`-cubes in sets is the
monoid of all maps of its underlying set to itself.

## Main results

* `FurtherTheory.SetCentres.nonempty_mulEquiv_of_isHigherCentre`
* `FurtherTheory.SetCentres.exists_algebraSet`: every set with an element is the underlying set of
  an algebra over the little `0`-cubes.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FactorizationHomology

noncomputable section

namespace FurtherTheory.SetCentres

section Multiplication

variable (Z : (FunTensor (cubeFamilies.proj.{1} 1) TypeProd.proj : SSet.{1}) _⦋0⦌)

/-- The values of an algebra over the little intervals in sets at the families of unions of
intervals. -/
abbrev intervalSets : RectFam.{1} 1 ⥤ Type :=
  functorOfNerveMap (familyAlgebra Z) ⋙ total

/-- The value at two intervals is the product of the values at each. -/
theorem bijective_keepInterval : Function.Bijective
    fun (z : (intervalSets Z).obj (intervals 2)) k => (intervalSets Z).map (keepInterval k) z :=
  (isFamilyAlgebra_familyAlgebra Z).isSegal (Fin 2) _ _ _ (fun _ => rectCoCartesian_unionHom _)
    fun i => ⟨i, (congrFun (index_keepInterval i) i).trans_ne
      ((keepIndex_ne_none_iff i i).2 rfl), fun k hk => ((keepIndex_ne_none_iff k i).1
        ((congrFun (index_keepInterval k) i).symm.trans_ne hk)).symm⟩

/-- The multiplication of an algebra over the little intervals in sets: the two intervals are put
side by side in one, that of the first factor on the left. -/
instance : Mul (algebraSet Z) where
  mul x y := (intervalSets Z).map sideBySide
    ((Equiv.ofBijective _ (bijective_keepInterval Z)).symm ![x, y])

end Multiplication

/-- On the families of unions of intervals with the rectilinear morphisms the comparison with
colours is the functor of operations. -/
theorem rectNerve_comp_intervalModules :
    rectNerve.{1} 1 ≫ intervalModules = nerveMap LittleIntervals.intervalModulesFunctor.1 := by
  refine hom_ext_of_app_one fun e => ?_
  obtain ⟨A, A', F, rfl⟩ := ComposableArrows.mk₁_surjective e
  let x : (cubeFamilies.{1} 1 : SSet.{1}) _⦋1⦌ := (rectNerve 1).app _ (ComposableArrows.mk₁ F)
  have hx : x.1 = (FrOp.ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁ F.1) :=
    RectFam.nerveMap_app_edge F
  have hm := hx ▸ x.2
  have h : x = ⟨_, hm⟩ := Subtype.ext hx
  exact (congrArg (intervalModules.app (op ⦋1⦌)) h).trans ((intervalModules_app_edge F hm).trans
    (nerveMap_app_mk₁ (F := LittleIntervals.intervalModulesFunctor.1) F).symm)

variable {B : (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) _⦋0⦌}
  {Z : (FunTensor (cubeFamilies.proj.{1} 1) TypeProd.proj : SSet.{1}) _⦋0⦌}

/-- On the families of unions of intervals, the algebra of a centre is the algebra part of an
action that is final. -/
theorem exists_centre_iso (h : IsHigherCentre TypeProd.proj 0 B Z) :
    ∃ F : (algebraActions (cubeFamilies.proj.{1} 0) TypeProd.proj B : SSet.{1}) _⦋0⦌,
      IsCentre (cubeFamilies.proj.{1} 0) TypeProd.proj B F ∧
        Nonempty (LittleIntervals.intervalModulesFunctor.1 ⋙ colours (pairing F) onePoint ≅
          functorOfNerveMap (familyAlgebra Z)) := by
  have : InnerFibration TypeProd.proj := TypeProd.isCoCartesianFibration_proj.1
  obtain ⟨F, hF, hFZ⟩ := h
  refine ⟨F, hF, nonempty_iso_of_nerveMap (q := TypeProd.proj) ?_⟩
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left (rectNerve.{1} 1 ≫
    lift (𝟙 _) (SSet.const (cubesVertex fun _ : Fin 1 => 1))) hFZ
  rw [Category.assoc, Category.assoc, cubesProduct_point_comp] at h
  have e : nerveMap (LittleIntervals.intervalModulesFunctor.1 ⋙ colours (pairing F) onePoint) =
      rectNerve.{1} 1 ≫ lift (𝟙 _) (SSet.const (cubesVertex fun _ : Fin 1 => 1)) ≫
        intervalModules ▷ (cubeFamilies.{1} 0 : SSet.{1}) ≫
          (homVertexEquiv _ (nerve TypeProd)).symm F.1 := by
    have h₁ : nerveMap (LittleIntervals.intervalModulesFunctor.1 ⋙ colours (pairing F) onePoint) =
        (rectNerve.{1} 1 ≫ intervalModules) ≫ nerveMap (colours (pairing F) onePoint) := by
      rw [rectNerve_comp_intervalModules]
      rfl
    rw [h₁, nerveMap_colours]
    rfl
  rw [e, nerveMap_functorOfNerveMap]
  exact h

/-- When the values at unions of intervals are those of an action by all maps, the monoid is that
of all maps. -/
theorem nonempty_mulEquiv_of_iso {L : ModuleFamily.{1} ⥤ Type}
    (hL : IsSegal ModuleFamily.indexFunctor moduleCoCartesian L) (ha : ActsByAll L)
    (i : intervalSets Z ≅ LittleIntervals.intervalModulesFunctor.1 ⋙ L) :
    Nonempty (algebraSet Z ≃* Function.End (L.obj ModuleFamily.module)) := by
  let r : LittleIntervals.modulesOf (intervals 1) ⟶ ModuleFamily.algebra :=
    ModuleFamily.regroup _ fun _ => (0 : Fin 1)
  let φ : algebraSet Z → L.obj ModuleFamily.module → L.obj ModuleFamily.module := fun x =>
    act hL (L.map r (i.hom.app (intervals 1) x))
  have hφ : Function.Bijective φ := ((actsByAll_iff_bijective_act hL).1 ha).comp
    ((bijective_regroup hL _ _).comp ((isIso_iff_bijective (i.hom.app (intervals 1))).1
      inferInstance))
  let m : (intervals.{1} 2 ⟶ intervals 1) →
      (LittleIntervals.modulesOf (intervals 2) ⟶ ModuleFamily.algebra) := fun f =>
    LittleIntervals.intervalModulesFunctor.1.map f ≫ r
  have hm : ∀ f, (m f).1.1.fibre (0 : Fin 1) = LittleIntervals.fibre f (0 : Fin 1) := fun f =>
    List.flatMap_singleton _ _
  have key : ∀ f z, φ ((intervalSets Z).map f z) =
      act hL (L.map (m f) (i.hom.app (intervals 2) z)) := fun f z => by
    have h : i.hom.app (intervals 1) ((intervalSets Z).map f z) =
        L.map (LittleIntervals.intervalModulesFunctor.1.map f) (i.hom.app (intervals 2) z) :=
      NatTrans.naturality_apply i.hom f z
    have h' := Functor.map_comp_apply L (LittleIntervals.intervalModulesFunctor.1.map f) r
      (i.hom.app (intervals 2) z)
    exact congrArg (act hL) ((congrArg (L.map r) h).trans h'.symm)
  have hf : (m sideBySide).1.1.fibre (0 : Fin 1) =
      (m (keepInterval 0)).1.1.fibre (0 : Fin 1) ++ (m (keepInterval 1)).1.1.fibre (0 : Fin 1) :=
    (hm _).trans ((fibre_sideBySide _).trans (congrArg₂ (· ++ ·)
      ((hm _).trans (fibre_keepInterval 0 _)) ((hm _).trans (fibre_keepInterval 1 _))).symm)
  have hmul : ∀ z, φ ((intervalSets Z).map sideBySide z) =
      φ ((intervalSets Z).map (keepInterval 0) z) ∘ φ ((intervalSets Z).map (keepInterval 1) z) :=
    fun z => by
      rw [key, key, key]
      exact act_product hL hf _
  refine ⟨MulEquiv.mk' (Equiv.ofBijective φ hφ) fun x y => ?_⟩
  have hz := congrFun ((Equiv.ofBijective _ (bijective_keepInterval Z)).apply_symm_apply ![x, y])
  exact (hmul _).trans (congrArg₂ (· ∘ ·) (congrArg φ (hz 0)) (congrArg φ (hz 1)))

/-- **The centre of an algebra over the little `0`-cubes in sets is the monoid of all maps of its
underlying set to itself**, under composition. -/
theorem nonempty_mulEquiv_of_isHigherCentre (h : IsHigherCentre TypeProd.proj 0 B Z) :
    Nonempty (algebraSet Z ≃* Function.End (algebraSet B)) := by
  obtain ⟨F, hF, ⟨e⟩⟩ := exists_centre_iso h
  have hB : (colours (pairing F) onePoint ⋙ total).obj ModuleFamily.module = algebraSet B :=
    congrArg (fun β => total.obj ((functorOfNerveMap β).obj onePoint)) (moduleInclusion_pairing F)
  exact (congrArg (fun A : Type => Nonempty (algebraSet Z ≃* Function.End A)) hB).mp
    (nonempty_mulEquiv_of_iso ((isPairing_pairing F).isSegal_colours onePoint)
      (actsByAll_of_isCentre hF) (Functor.isoWhiskerRight e total).symm)

/-- A set with an element is the underlying set of an algebra over the little `0`-cubes. -/
theorem exists_algebraSet (A : Type) [Nonempty A] :
    ∃ B : (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) _⦋0⦌,
      Nonempty (algebraSet B ≃ A) := by
  let : Zero A := ⟨Classical.arbitrary A⟩
  obtain ⟨B, F, hF⟩ := exists_standardAction A
  have hB : familyAlgebra B = moduleInclusion _ ≫ endPairing A :=
    (moduleInclusion_pairing F).symm.trans (congrArg (moduleInclusion _ ≫ ·) hF)
  exact ⟨B, (congrArg (fun β => Nonempty (total.obj ((functorOfNerveMap β).obj onePoint) ≃ A))
    hB).mpr ⟨Equiv.ofBijective elementAt bijective_elementAt⟩⟩

end FurtherTheory.SetCentres

end
