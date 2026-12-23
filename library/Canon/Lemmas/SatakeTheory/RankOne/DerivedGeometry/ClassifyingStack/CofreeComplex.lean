import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.CofreeOrigin
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.VectorSpaces.Derived
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The complex of comodules of a cofree complex

A map of the underlying complexes from a complex of comodules to one with trivial coaction gives
a map of the underlying cochain complexes, which is that of the models.  The sum of the terms of
the cofree complex on a complex of vector spaces, with the counit to the sum of the latter, is
such a map through which the coaction is bijective, and it gives the counit of the adjunction on
cochain complexes.

## Main results

* `DerivedGeometry.ComoduleComplex.toCochainVect_map_modelHom_counitHom`;
* `DerivedGeometry.ComoduleComplex.exists_cofreeComplex`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory DirectSum
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.ComoduleComplex

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.ComoduleComplex
open _root_.DerivedGeometry.ComoduleTuple

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Counit

variable {M W : ComoduleComplex k H} (ε : M.toComod.carrier →ₗ[k] W.toComod.carrier)
  (hε : ∀ {n : ℤ} {x : M.toComod.carrier}, x ∈ M.deg n → ε x ∈ W.deg n)
  (hd : ∀ x, ε (M.diff x) = W.diff (ε x))

/-- A map of the underlying complexes, on the cochain complexes of vector spaces. -/
def counitCochain :
    ((Comod.forget k H).mapHomologicalComplex _).obj M.toCochain ⟶
      ((Comod.forget k H).mapHomologicalComplex _).obj W.toCochain where
  f i := ModuleCat.ofHom
    ((ε ∘ₗ (M.deg (-i)).subtype).codRestrict (W.deg (-i)) fun u => hε u.2)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun u => Subtype.ext ?_)
    exact (W.toCochainVal_d i _).trans ((hd _).symm.trans
      (congrArg ε (M.toCochainVal_d i u)).symm)

/-- The map of the models of a map of the underlying complexes is that map. -/
theorem toCochainVect_map_modelHom_counitHom :
    (SemifreeModuleCat.toCochainVect k).map
        (InducedCategory.homMk (modelHom (counitHom ε hε hd)) :
          @Quiver.Hom (SemifreeModuleCat (groundAlgebra k).obj) _ M.model W.model) =
      M.modelCochainIso.inv ≫ counitCochain ε hε hd ≫ W.modelCochainIso.hom := by
  refine (Iso.eq_inv_comp _).2 ?_
  refine HomologicalComplex.hom_ext _ _ fun i =>
    ModuleCat.hom_ext (LinearMap.ext fun u => Subtype.ext ?_)
  refine (SemifreeModuleCat.mapComponent_ofSemifreeMap
    (InducedCategory.homMk (modelHom (counitHom ε hε hd)) :
      @Quiver.Hom (SemifreeModuleCat (groundAlgebra k).obj) _ M.model W.model) (-i)
      (M.modelPiece i u)).trans ?_
  exact congrArg (fun z => W.toModel (ε z)) (M.toModel.symm_apply_apply u.1)

end Counit

/-- A vector space, as a comodule with trivial coaction. -/
abbrev trivialComod (V : ModuleCat.{u} k) : Comod.{u, u, u} k H where
  carrier := V
  coact := (TensorProduct.mk k V H).flip 1
  coassoc := LinearMap.ext fun x => by simp [Algebra.TensorProduct.one_def]
  counit := LinearMap.ext fun x => by simp

/-- A complex of vector spaces, with trivial coaction. -/
abbrev trivialCochain (V : CochainComplex (ModuleCat.{u} k) ℤ) :
    CochainComplex (Comod.{u, u, u} k H) ℤ where
  X i := trivialComod (V.X i)
  d i j := Comod.ofHom (M := trivialComod (H := H) (V.X i)) (N := trivialComod (V.X j))
    (V.d i j).hom (LinearMap.ext fun _ => rfl)
  shape i j h := Comod.hom_ext (congrArg ModuleCat.Hom.hom (V.shape i j h))
  d_comp_d' i j l _ _ := Comod.hom_ext (congrArg ModuleCat.Hom.hom (V.d_comp_d i j l))

/-- The counit on a cofree comodule, extended over the coaction, is the identity. -/
theorem counit_rTensor_coact (V : ModuleCat.{u} k) (y) :
    ((Comod.forgetCofreeAdj k H).counit.app V).hom.rTensor H
      (((Comod.cofree k H).obj V).coact y) = y := by
  have h := LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap
    ((Comod.forgetCofreeAdj k H).right_triangle_components V)) y
  rw [Comod.toLinearMap_comp, LinearMap.comp_apply] at h
  refine Eq.trans ?_ h
  exact congrArg (((Comod.forgetCofreeAdj k H).counit.app V).hom.rTensor H)
    (LinearMap.congr_fun (Comod.toLinearMap_coactHom ((Comod.cofree k H).obj V)) y).symm

/-- **The complex of a cofree complex**, with the counit as a map to a complex with trivial
coaction. -/
theorem exists_cofreeComplex (V : CochainComplex (ModuleCat.{u} k) ℤ) :
    ∃ (M W : ComoduleComplex k H) (ε : M.toComod.carrier →ₗ[k] W.toComod.carrier)
      (hε : ∀ {n : ℤ} {x : M.toComod.carrier}, x ∈ M.deg n → ε x ∈ W.deg n)
      (hd : ∀ x, ε (M.diff x) = W.diff (ε x)),
      (∀ w, W.toComod.coact w = TensorProduct.tmul k w (1 : H)) ∧
      Function.Bijective (ε.rTensor H ∘ₗ M.toComod.coact) ∧
      ∃ (θ : M.toCochain ≅ ((Comod.cofree k H).mapHomologicalComplex _).obj V)
        (ρ : ((Comod.forget k H).mapHomologicalComplex _).obj W.toCochain ≅ V),
        ((Comod.forget k H).mapHomologicalComplex _).map θ.hom ≫
            (Comod.forgetCofreeAdj k H).mapComplexes.counit.app V =
          counitCochain ε hε hd ≫ ρ.hom := by
  let K := ((Comod.cofree k H).mapHomologicalComplex (ComplexShape.up ℤ)).obj V
  let K₀ := trivialCochain (H := H) V
  let c : ∀ i, (K.X i).carrier →ₗ[k] (K₀.X i).carrier :=
    fun i => ((Comod.forgetCofreeAdj k H).counit.app (V.X i)).hom
  let ε : (⨁ i, (K.X i).carrier) →ₗ[k] ⨁ i, (K₀.X i).carrier :=
    DirectSum.toModule k ℤ _ fun i => ComoduleComplex.inSum K₀.X i ∘ₗ c i
  have hi : ∀ i x, ε (ComoduleComplex.inSum K.X i x) = ComoduleComplex.inSum K₀.X i (c i x) :=
    fun i x =>
    DirectSum.toModule_lof (R := k) (M := fun j => (K.X j).carrier) i x
  have hε : ∀ {n : ℤ} {x : (ofCochain K).toComod.carrier},
      x ∈ (ofCochain K).deg n → ε x ∈ (ofCochain K₀).deg n := by
    rintro n _ ⟨y, rfl⟩
    exact ⟨c _ y, (hi _ y).symm⟩
  have hc : ∀ i x, c (i + 1) (Comod.Hom.toLinearMap (K.d i (i + 1)) x) =
      Comod.Hom.toLinearMap (K₀.d i (i + 1)) (c i x) := fun i x =>
    congrArg (fun f => ModuleCat.Hom.hom f x)
      ((Comod.forgetCofreeAdj k H).counit.naturality (V.d i (i + 1)))
  have hd : ∀ x, ε ((ofCochain K).diff x) = (ofCochain K₀).diff (ε x) :=
    LinearMap.congr_fun (f := ε ∘ₗ sumDiff K) (g := sumDiff K₀ ∘ₗ ε)
      (DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => by
        change ε (sumDiff K (ComoduleComplex.inSum K.X i x)) =
          sumDiff K₀ (ε (ComoduleComplex.inSum K.X i x))
        rw [sumDiff_inSum, hi, hi, sumDiff_inSum, hc])
  have hW : ∀ w, (ofCochain K₀).toComod.coact w = TensorProduct.tmul k w (1 : H) :=
    LinearMap.congr_fun (f := sumCoact K₀.X)
      (g := (TensorProduct.mk k (⨁ j, (K₀.X j).carrier) H).flip 1)
      (DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => sumCoact_inSum K₀.X i x)
  let e : (⨁ i, (K.X i).carrier) ≃ₗ[k] (⨁ i, (K₀.X i).carrier) ⊗[k] H :=
    (TensorProduct.directSumLeft k k (fun i => (K₀.X i).carrier) H).symm
  have hbij : ε.rTensor H ∘ₗ (ofCochain K).toComod.coact = e.toLinearMap := by
    refine DirectSum.linearMap_ext k fun i => ?_
    have he : ∀ z : (K.X i).carrier, e (ComoduleComplex.inSum K.X i z) =
      (ComoduleComplex.inSum K₀.X i).rTensor H z :=
      LinearMap.congr_fun (f := e.toLinearMap ∘ₗ ComoduleComplex.inSum K.X i) (g :=
        (ComoduleComplex.inSum K₀.X i).rTensor H)
        (TensorProduct.ext' fun v h =>
          TensorProduct.directSumLeft_symm_lof_tmul (R := k) (S := k)
            (M₁ := fun i => (K₀.X i).carrier) i v h)
    refine LinearMap.ext fun x => ?_
    change ε.rTensor H (sumCoact K.X (ComoduleComplex.inSum K.X i x)) =
      e (ComoduleComplex.inSum K.X i x)
    rw [sumCoact_inSum, ← LinearMap.rTensor_comp_apply,
      show ε ∘ₗ ComoduleComplex.inSum K.X i =
        ComoduleComplex.inSum K₀.X i ∘ₗ c i from LinearMap.ext (hi i),
      LinearMap.rTensor_comp_apply, he]
    exact congrArg ((ComoduleComplex.inSum K₀.X i).rTensor H) (counit_rTensor_coact (V.X i) x)
  refine ⟨ofCochain K, ofCochain K₀, ε, hε, hd, hW, ?_, (toCochainIso K).symm,
    HomologicalComplex.Hom.isoOfComponents (fun i => (termEquiv K₀ i).symm.toModuleIso)
      (fun i j hij => ?_), ?_⟩
  · exact (congrArg (fun f : (⨁ i, (K.X i).carrier) →ₗ[k] _ => Function.Bijective f)
      hbij).mpr
      e.bijective
  · obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun u => ?_)
    obtain ⟨x, rfl⟩ := (termEquiv K₀ i).surjective u
    refine (congrArg (V.d i (i + 1)).hom ((termEquiv K₀ i).symm_apply_apply x)).trans ?_
    refine (LinearEquiv.eq_symm_apply _).2 (Subtype.ext ?_)
    exact (((ofCochain K₀).toCochainVal_d i (termEquiv K₀ i x)).trans
      (sumDiff_inSum K₀ i x)).symm
  · refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun u => ?_)
    obtain ⟨x, rfl⟩ := (termEquiv K i).surjective u
    change c i ((termEquiv K i).symm (termEquiv K i x)) = (termEquiv K₀ i).symm
      ⟨ε (termEquiv K i x).1, hε (termEquiv K i x).2⟩
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.eq_symm_apply]
    exact Subtype.ext (hi i x).symm

end SatakeTheory.RankOne.DerivedGeometry.ComoduleComplex
