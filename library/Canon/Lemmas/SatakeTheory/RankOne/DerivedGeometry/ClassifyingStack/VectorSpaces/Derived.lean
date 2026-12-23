import Canon.DerivedGeometry.DG.ModuleMaps
import Canon.DerivedGeometry.DGCategory
import Canon.DerivedGeometry.Representation.VectorSpaces
import Canon.Lemmas.Algebra.Homology.ExtEquivalence
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.VectorSpaces.ModelFunctor
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationUnary
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeCategory
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.ForgetAdjoint

/-!
# Semifree complexes of vector spaces are cochain complexes

Comodules over the field are vector spaces, so semifree modules over the ground algebra are
cochain complexes of vector spaces, every one up to isomorphism, and the semifree models of
complexes of comodules have their underlying cochain complexes.

## Main definitions and results

* `DerivedGeometry.SemifreeModuleCat.toCochainVect k`: the equivalence with cochain complexes;
* `DerivedGeometry.ComoduleTuple.modelModule k H`, with `modelModuleIso`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry
open _root_.DerivedGeometry.ComoduleTuple ComoduleComplex DerivedGeometry.Koszul

variable {k : Type u} [Field k]

namespace SemifreeModuleCat

open _root_.DerivedGeometry.SemifreeModuleCat

/-- A map of semifree complexes, as a map of complexes of comodules over the point. -/
def ofSemifreeMap {M N : SemifreeModuleCat (groundAlgebra k).obj} (g : M ⟶ N) :
    point (ComoduleComplex.ofDGModule (SemifreeModule.toDGModule M)) ⟶
      point (ComoduleComplex.ofDGModule (SemifreeModule.toDGModule N)) :=
  ⟨(SemifreeOperators.toComoduleTuple k).map
      (chainMapHom (R := groundSemifree k) (DGModule.homCycleOfHom g.hom)),
    IsHomLift.of_fac' _ _ _ rfl rfl (by simp; rfl)⟩

/-- The component of the map of complexes of comodules. -/
theorem mapComponent_ofSemifreeMap {M N : SemifreeModuleCat (groundAlgebra k).obj} (g : M ⟶ N)
    (n : ℤ) (u) : (mapComponent (ofSemifreeMap g) n u).1 = g.hom.toLinearMap u.1 := by
  classical
  let X := point (ComoduleComplex.ofDGModule (SemifreeModule.toDGModule M))
  exact congrArg (fun z : (complexOf X).toDGModule.Homog => g.hom.toLinearMap z.val)
    (Function.update_self (β := fun b => (X.1.obj b).toDGModule.Homog) (pos X) _ _)

variable (k) in
/-- Semifree complexes of vector spaces, as complexes of comodules over the field. -/
def toPoint : SemifreeModuleCat (groundAlgebra k).obj ⥤ Point k k where
  obj M := point (ComoduleComplex.ofDGModule (SemifreeModule.toDGModule M))
  map g := ofSemifreeMap g
  map_id _ := (toCochainFunctor k k).map_injective (HomologicalComplex.hom_ext _ _ fun _ =>
    Comod.hom_ext (LinearMap.ext fun u => Subtype.ext
      ((mapComponent_ofSemifreeMap _ _ u).trans (mapComponent_id _ _ u).symm)))
  map_comp g g' := (toCochainFunctor k k).map_injective
    (HomologicalComplex.hom_ext _ _ fun _ => Comod.hom_ext (LinearMap.ext fun u => Subtype.ext
      ((mapComponent_ofSemifreeMap _ _ u).trans (Eq.symm
        ((congrArg Subtype.val (mapComponent_comp (ofSemifreeMap g) (ofSemifreeMap g') _ u)).trans
          ((mapComponent_ofSemifreeMap g' _ _).trans
            (congrArg g'.hom.toLinearMap (mapComponent_ofSemifreeMap g _ u))))))))

instance : (toPoint k).Faithful where
  map_injective {M N g g'} h := InducedCategory.hom_ext (by
    have key : ∀ {A : DGAlgCat.{u} k} {P Q : DGModule A} (a b : P ⟶ Q),
        (∀ n u, u ∈ P.deg n → a.toLinearMap u = b.toLinearMap u) → a = b := fun {_ P _} a b hab =>
      DGModule.Hom.ext (LinearMap.ext fun x => by
        induction x using DGModule.induction_on (M := P) with
        | h₀ => rw [map_zero, map_zero]
        | hadd u v hu hv => rw [map_add, map_add, hu, hv]
        | hmem n u hu => exact hab n u hu)
    refine key _ _ fun n u hu => ?_
    exact (mapComponent_ofSemifreeMap g n ⟨u, hu⟩).symm.trans
      ((congrArg (fun φ : (toPoint k).obj M ⟶ (toPoint k).obj N =>
          (mapComponent φ n (⟨u, hu⟩ : (complexOf ((toPoint k).obj M)).deg n)).1) h).trans
        (mapComponent_ofSemifreeMap g' n ⟨u, hu⟩)))

instance : (toPoint k).Full where
  map_surjective {M N} φ := by
    obtain ⟨f, hf⟩ : ∃ f : SemifreeModule.toDGModule M ⟶ SemifreeModule.toDGModule N,
        ∀ x, (φ.1.1.maps (0 : Fin 1)).toFun x = f.toLinearMap (x (0 : Fin 1)).val := by
      have hI : φ.1.1.indexHom = 𝟙 (FinPtd.of.{u} 1) := funext fun c => (indexHom_pos φ c).trans
        (congrArg some (Subsingleton.elim (α := Fin 1) _ c))
      obtain ⟨⟨⟨α, ι, maps⟩, hφ⟩, _⟩ := φ
      obtain rfl : α = 𝟙 (groundAlgebra k) := groundAlgebra_hom_ext _ _
      obtain rfl : ι = 𝟙 (FinPtd.of.{u} 1) := hI
      exact MultilinearMap.exists_hom_eq (maps (0 : Fin 1)) (ModuleTuple.fibre_id _)
    let X := (toPoint k).obj M
    refine ⟨InducedCategory.homMk f, (toCochainFunctor k k).map_injective
      (HomologicalComplex.hom_ext _ _ fun i => Comod.hom_ext (LinearMap.ext fun u => Subtype.ext
        ((mapComponent_ofSemifreeMap _ _ u).trans (Eq.symm ((hf _).trans
          (congrArg (fun z : (complexOf X).toDGModule.Homog => f.toLinearMap z.val)
            (Function.update_self (β := fun b => (X.1.obj b).toDGModule.Homog) (pos X) _ _)))))))⟩

variable (k) in
/-- Semifree complexes of vector spaces, as cochain complexes. -/
def toCochainVect :
    SemifreeModuleCat (groundAlgebra k).obj ⥤ CochainComplex (ModuleCat.{u} k) ℤ :=
  toPoint k ⋙ toCochainFunctor k k ⋙ (Comod.forget k k).mapHomologicalComplex _

instance : (toCochainVect k).Full :=
  inferInstanceAs (toPoint k ⋙ toCochainFunctor k k ⋙
    (Comod.forget k k).mapHomologicalComplex _).Full

instance : (toCochainVect k).Faithful :=
  inferInstanceAs (toPoint k ⋙ toCochainFunctor k k ⋙
    (Comod.forget k k).mapHomologicalComplex _).Faithful

/-- A map is a quasi-isomorphism exactly when its map of cochain complexes is one. -/
theorem quasiIso_toCochainVect_iff {M N : SemifreeModuleCat (groundAlgebra k).obj} (g : M ⟶ N) :
    QuasiIso ((toCochainVect k).map g) ↔ quasiIsomorphisms (groundAlgebra k).obj g := by
  refine (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (Comod.forget k k)).trans
    ((isQuasiIso_iff_quasiIso _).symm.trans ((ComoduleTuple.isQuasiIso_iff _).trans ?_))
  have e : ∀ n u (hu : u ∈ (SemifreeModule.toDGModule M).deg n),
      (((toPoint k).map g).1.1.maps (pos _)).single (pos _) n u hu = g.hom.toLinearMap u :=
    fun n u hu => mapComponent_ofSemifreeMap g n ⟨u, hu⟩
  refine forall_congr' fun n => and_congr ?_ ?_
  · refine forall_congr' fun y => forall_congr' fun _ => ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, e n x hx.1 ▸ h⟩,
      fun ⟨x, hx, h⟩ => ⟨x, hx, (e n x hx.1).symm ▸ h⟩⟩
  · exact forall_congr' fun x => ⟨fun h hx hb => h hx ((e n x hx.1).symm ▸ hb),
      fun h hx hb => h hx (e n x hx.1 ▸ hb)⟩

end SemifreeModuleCat

namespace ComoduleComplex

variable {H : Type u} [CommRing H] [Bialgebra k H] (M : ComoduleComplex k H)

/-- The piece of one degree of a complex, as that of its model. -/
def modelPiece (i : ℤ) :
    M.deg (-i) ≃ₗ[k] (ofDGModule (SemifreeModule.toDGModule M.model)).deg (-i) where
  toFun u := ⟨M.toModel u.1, M.toModel_mem u.2⟩
  invFun v := ⟨M.toModel.symm v.1, M.toModel_symm_mem v.2⟩
  map_add' u v := Subtype.ext (map_add M.toModel u.1 v.1)
  map_smul' c u := Subtype.ext (M.toModel.map_smul c u.1)
  left_inv u := Subtype.ext (M.toModel.symm_apply_apply u.1)
  right_inv v := Subtype.ext (M.toModel.apply_symm_apply v.1)

/-- The cochain complex of a complex of comodules is that of its model. -/
def modelCochainIso :
    ((Comod.forget k H).mapHomologicalComplex _).obj M.toCochain ≅
      ((Comod.forget k k).mapHomologicalComplex _).obj
        (ofDGModule (SemifreeModule.toDGModule M.model)).toCochain :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (M.modelPiece i).toModuleIso) fun i j hij => by
    obtain rfl : i + 1 = j := hij
    let N := ofDGModule (SemifreeModule.toDGModule M.model)
    refine ModuleCat.hom_ext (LinearMap.ext fun u => Subtype.ext ?_)
    have h₁ := N.toCochainVal_d i (M.modelPiece i u)
    have h₂ := congrArg M.toModel (M.toCochainVal_d i u)
    exact h₁.trans ((M.toModel_diff _).symm.trans h₂.symm)

end ComoduleComplex

namespace ComoduleTuple

variable (k) (H : Type u) [CommRing H] [Bialgebra k H]

/-- Conjugates of maps by isomorphisms compose. -/
theorem conj_comp_conj {C : Type*} [Category C] {A A' B B' D D' : C} (a : A' ⟶ A) (e : B ≅ B')
    (d : D ⟶ D') (f : A ⟶ B) (g : B ⟶ D) :
    a ≫ (f ≫ g) ≫ d = (a ≫ f ≫ e.hom) ≫ e.inv ≫ g ≫ d := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The semifree models of complexes of comodules, as a functor. -/
def modelModule : Point k H ⥤ SemifreeModuleCat (groundAlgebra k).obj where
  obj X := (complexOf X).model
  map {X Y} φ := (SemifreeModuleCat.toCochainVect k).preimage ((complexOf X).modelCochainIso.inv ≫
    (toCochainFunctor k H ⋙ (Comod.forget k H).mapHomologicalComplex _).map φ ≫
      (complexOf Y).modelCochainIso.hom)
  map_id X := (SemifreeModuleCat.toCochainVect k).map_injective
    ((Functor.map_preimage _ _).trans (((congrArg
      (fun f => (complexOf X).modelCochainIso.inv ≫ f ≫ (complexOf X).modelCochainIso.hom)
        (CategoryTheory.Functor.map_id _ X)).trans ((congrArg
          ((complexOf X).modelCochainIso.inv ≫ ·) (Category.id_comp _)).trans
            (complexOf X).modelCochainIso.inv_hom_id)).trans
              (CategoryTheory.Functor.map_id _ _).symm))
  map_comp {X Y Z} φ ψ := (SemifreeModuleCat.toCochainVect k).map_injective
    ((Functor.map_preimage _ _).trans (Eq.trans (b := ((complexOf X).modelCochainIso.inv ≫
        (toCochainFunctor k H ⋙ (Comod.forget k H).mapHomologicalComplex _).map φ ≫
          (complexOf Y).modelCochainIso.hom) ≫ ((complexOf Y).modelCochainIso.inv ≫
        (toCochainFunctor k H ⋙ (Comod.forget k H).mapHomologicalComplex _).map ψ ≫
          (complexOf Z).modelCochainIso.hom))
      ((congrArg (fun f => (complexOf X).modelCochainIso.inv ≫ f ≫
          (complexOf Z).modelCochainIso.hom)
        (CategoryTheory.Functor.map_comp _ φ ψ)).trans (conj_comp_conj _ _ _ _ _))
      ((congrArg₂ (· ≫ ·) (Functor.map_preimage (SemifreeModuleCat.toCochainVect k) _).symm
        (Functor.map_preimage (SemifreeModuleCat.toCochainVect k) _).symm).trans
        (CategoryTheory.Functor.map_comp _ _ _).symm)))

/-- The models have the underlying cochain complexes of the complexes. -/
def modelModuleIso :
    toCochainFunctor k H ⋙ (Comod.forget k H).mapHomologicalComplex _ ≅
      modelModule k H ⋙ SemifreeModuleCat.toCochainVect k :=
  NatIso.ofComponents (fun X => (complexOf X).modelCochainIso) fun _ =>
    Eq.symm ((congrArg (_ ≫ ·) (Functor.map_preimage (SemifreeModuleCat.toCochainVect k) _)).trans
      (Iso.hom_inv_id_assoc _ _))

end ComoduleTuple

namespace SemifreeModuleCat

instance : (toCochainVect k).EssSurj where
  mem_essImage C :=
    let E := toCochainFunctor k k ⋙ (Comod.forget k k).mapHomologicalComplex _
    ⟨(ComoduleTuple.modelModule k k).obj (E.objPreimage C),
      ⟨((ComoduleTuple.modelModuleIso k k).app (E.objPreimage C)).symm ≪≫ E.objObjPreimageIso C⟩⟩

instance : (toCochainVect k).IsEquivalence where

end SemifreeModuleCat

namespace ComoduleTuple

variable {H : Type u} [CommRing H] [Bialgebra k H]

/-- The values of the map of models of a map of complexes. -/
theorem modelModule_map_apply {X Y : Point k H} (φ : X ⟶ Y) (n : ℤ) (u : (complexOf X).deg n) :
    ((modelModule k H).map φ).hom.toLinearMap ((complexOf X).toModel u.1) =
      (complexOf Y).toModel (mapComponent φ n u).1 := by
  obtain ⟨i, rfl⟩ : ∃ i, n = -i := ⟨-n, (neg_neg n).symm⟩
  have h : (complexOf X).modelCochainIso.hom ≫
      (SemifreeModuleCat.toCochainVect k).map ((modelModule k H).map φ) =
      (toCochainFunctor k H ⋙ (Comod.forget k H).mapHomologicalComplex _).map φ ≫
        (complexOf Y).modelCochainIso.hom :=
    ((modelModuleIso k H).hom.naturality φ).symm
  have h' := congrArg (fun f => ((f.f i).hom u).1) h
  exact (SemifreeModuleCat.mapComponent_ofSemifreeMap ((modelModule k H).map φ) (-i)
    ((complexOf X).modelPiece i u)).symm.trans h'

end ComoduleTuple

end SatakeTheory.RankOne.DerivedGeometry
