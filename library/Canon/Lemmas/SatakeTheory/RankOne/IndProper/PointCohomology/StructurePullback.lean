import Canon.ClassicalLanglands.DModule.Linear
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.KFlatFamily.Family
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Forgetful.UnitTuple

/-!
# The inverse image of the structure sheaf, and scalars

These replace `Lemmas/DerivedGeometry/SmoothCrystals/Forgetful/StructurePullback`: scalars are
shown to commute with maps of tuples of length one for an arbitrary functor to complexes of
quasi-coherent sheaves first, so that the kernel never unfolds that functor.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Mustaţă, D-modules and singularities, Section 6.1 and Remark 6.6.

## Main results

* `SatakeTheory.PointCohomology.exists_structureMap`: the coCartesian map.
* `SatakeTheory.PointCohomology.singleMap_scalar_comp`: scalars commute with maps.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

namespace SatakeTheory.RankOne.PointCohomology

open SatakeTheory.RankOne
open _root_.AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry CategoryTheory Opposite
  TopologicalSpace _root_.DerivedGeometry
open _root_.AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap KFlatTuple)

variable {k : Type u} [CommRing k]

attribute [local instance] sectionsAlgebra

/-- A constant function multiplies as the constant operator. -/
theorem mulOn_algebraMap (X : Over (Spec (CommRingCat.of k))) (U : X.left.Opens) (c : k) :
    mulOn X U (algebraMap k Γ(X.left, U) c) = algebraMap k (differentialOperatorsOn X U) c := by
  refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
  change restrictSections X V.2 (algebraMap k Γ(X.left, U) c) • s = c • s
  rw [AlgHom.commutes, algebraMap_smul]

/-- Maps of schemes over the ground ring carry constants to constants. -/
theorem app_algebraMap {X Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ X) (U : X.left.Opens)
    (c : k) :
    (f.left.app U).hom (algebraMap k Γ(X.left, U) c) =
      algebraMap k Γ(Y.left, f.left ⁻¹ᵁ U) c := by
  change (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      X.hom.appLE ⊤ U (le_top.trans_eq X.hom.preimage_top.symm)) ≫ f.left.app U).hom c =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      Y.hom.appLE ⊤ (f.left ⁻¹ᵁ U) (le_top.trans_eq Y.hom.preimage_top.symm)).hom c
  rw [Category.assoc, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  congr 4
  exact Over.w f

/-- A constant times the identity of a complex of D-modules, read on functions. -/
theorem forgetActionComplex_scalar_app {X : Over (Spec (CommRingCat.of k))}
    (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) (c : k) (n : ℤ)
    (U : X.left.Opens) (s : Γ(((forgetActionComplex X).obj K).X n, U)) :
    (((forgetActionComplex X).map (c • 𝟙 K)).f n).app U s =
      algebraMap k Γ(X.left, U) c • s := by
  change ((c • 𝟙 K : K ⟶ K).f n).val.app (op U) s = functionSMul (K.X n) _ s
  rw [HomologicalComplex.smul_f_apply, HomologicalComplex.id_f]
  refine (ClassicalLanglands.constantSmul_app c (𝟙 (K.X n)) (op U) s).trans ?_
  exact (congrArg (fun o => operatorSMul (K.X n) o s) (mulOn_algebraMap X U c)).symm

open DModuleTuple

section Tuples

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- A constant times the identity of a complex, as a map of tuples of length one. -/
abbrev scalarMap (X : P.FullSubcategory) (K : (isKFlatDModuleComplex X.obj).FullSubcategory)
    (c : k) : singleObj X K ⟶ singleObj X K :=
  singleMap X (ObjectProperty.homMk (c • 𝟙 K.obj))

/-- Scalars commute with maps of tuples of length one, for any functor to complexes of
quasi-coherent sheaves. -/
theorem ofHoms_single_scalar_comp
    (F : ∀ Z : P.FullSubcategory, (isKFlatDModuleComplex Z.obj).FullSubcategory ⥤
      (Scheme.isKFlatQuasicoherent Z.obj.left).FullSubcategory)
    {X Y : P.FullSubcategory} {K : (isKFlatDModuleComplex X.obj).FullSubcategory}
    {L : (isKFlatDModuleComplex Y.obj).FullSubcategory}
    (H : (⟨(singleObj X K).base, (singleObj X K).arity, fun i =>
          (F (singleObj X K).base).obj ((singleObj X K).complex i)⟩ : KFlatTuple P) ⟶
        ⟨(singleObj Y L).base, (singleObj Y L).arity, fun i =>
          (F (singleObj Y L).base).obj ((singleObj Y L).complex i)⟩)
    (hH : ∀ i, H.index i = some (0 : Fin 1))
    (χ : (F X).obj K ⟶ (F X).obj K) (ψ : (F Y).obj L ⟶ (F Y).obj L) (c : k)
    (hχ : ∀ (n : ℤ) (U : X.obj.left.Opens) (s : Γ(((F X).obj K).obj.X n, U)),
      (χ.hom.f n).app U s = algebraMap k Γ(X.obj.left, U) c • s)
    (hψ : ∀ (n : ℤ) (U : Y.obj.left.Opens) (s : Γ(((F Y).obj L).obj.X n, U)),
      (ψ.hom.f n).app U s = algebraMap k Γ(Y.obj.left, U) c • s) :
    H ≫ KFlatTuple.ofHoms (X := (singleObj Y L).base)
        (K := fun i => (F (singleObj Y L).base).obj ((singleObj Y L).complex i))
        (L := fun i => (F (singleObj Y L).base).obj ((singleObj Y L).complex i)) (fun _ => ψ) =
      KFlatTuple.ofHoms (X := (singleObj X K).base)
        (K := fun i => (F (singleObj X K).base).obj ((singleObj X K).complex i))
        (L := fun i => (F (singleObj X K).base).obj ((singleObj X K).complex i)) (fun _ => χ) ≫
        H := by
  refine Scheme.KFlatTuple.comp_ofHoms_eq_ofHoms_comp (fun _ => χ) H.base H.index H.map H.map
    (fun _ => ψ) fun j U x q => ?_
  let i₀ : {i : Fin 1 // H.index i = some j} :=
    ⟨0, (hH 0).trans (congrArg some (Fin.fin_one_eq_zero j).symm)⟩
  let x' := fun p : {i : Fin 1 // H.index i = some j} => x p.1
  let v := (x' i₀).2
  have hx : x' = Function.update x' i₀ ⟨(x' i₀).1, v⟩ := (Function.update_eq_self i₀ x').symm
  have hxc : (fun p : {i : Fin 1 // H.index i = some j} => (x p.1).mapHom χ.hom) =
      Function.update x' i₀ ⟨(x' i₀).1, algebraMap k Γ(X.obj.left, U) c • v⟩ := by
    funext p
    obtain rfl : p = i₀ := Subtype.ext (Fin.fin_one_eq_zero _)
    rw [Function.update_self]
    exact Sigma.ext rfl (heq_of_eq (hχ _ U _))
  refine (hψ q _ _).trans (Eq.trans ?_ (congrArg (fun y => (H.map j).app U y q) hxc).symm)
  refine Eq.trans ?_ ((H.map j).map_smul U x' i₀ _ _ v q).symm
  exact congrArg₂ (fun a b => a • b) (app_algebraMap H.base U c).symm
    (congrArg (fun y => (H.map j).app U y q) hx)

/-- **Constants commute with maps of tuples of length one.** -/
theorem singleMap_scalar_comp {X Y : P.FullSubcategory}
    {K : (isKFlatDModuleComplex X.obj).FullSubcategory}
    {L : (isKFlatDModuleComplex Y.obj).FullSubcategory} (φ : singleObj X K ⟶ singleObj Y L)
    (hφ : ∀ i, φ.1.index i = some 0) (c : k) :
    φ ≫ scalarMap Y L c = scalarMap X K c ≫ φ :=
  Subtype.ext (ofHoms_single_scalar_comp (fun Z => underlyingKFlat Z.obj) φ.1 hφ
    ((underlyingKFlat X.obj).map (ObjectProperty.homMk (c • 𝟙 K.obj)))
    ((underlyingKFlat Y.obj).map (ObjectProperty.homMk (c • 𝟙 L.obj))) c
    (forgetActionComplex_scalar_app K.obj c) (forgetActionComplex_scalar_app L.obj c))

end Tuples

end SatakeTheory.RankOne.PointCohomology

namespace SatakeTheory.RankOne.PointCohomology

open _root_.AlgebraicGeometry CategoryTheory Opposite _root_.DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry _root_.DerivedGeometry.DModuleTuple
  SatakeTheory.RankOne.DerivedGeometry.DModuleTuple
open _root_.AlgebraicGeometry.Scheme (KFlatTuple)

variable {k : Type u} [Field k] [CharZero k]
  {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- **The structure sheaf pulls back to the structure sheaf**: a coCartesian map over every map
of smooth schemes. -/
theorem exists_structureMap (hP : ∀ X, P X → Smooth X.hom) {X Y : P.FullSubcategory}
    (f : Y ⟶ X) :
    ∃ u : singleObj X (structureKFlat X.obj) ⟶ singleObj Y (structureKFlat Y.obj),
      (proj.{u} (P := P)).map u = ((f.op, 𝟙 (InfinityCat.FinPtd.of 1)) :
        (op X, InfinityCat.FinPtd.of 1) ⟶ (op Y, InfinityCat.FinPtd.of 1)) ∧
      (proj.{u} (P := P)).IsStronglyCocartesian ((proj.{u} (P := P)).map u) u := by
  let p := proj.{u} (P := P)
  let e₀ : emptyTuple X ⟶ emptyTuple Y :=
    ⟨{ base := f.hom, index := Fin.elim0, map := fun j => j.elim0 }, fun j => j.elim0⟩
  let g : p.obj (singleObj X (structureKFlat X.obj)) ⟶
      p.obj (singleObj Y (structureKFlat Y.obj)) :=
    ((f.op, 𝟙 _) : (op X, InfinityCat.FinPtd.of.{u + 1} 1) ⟶ (op Y, InfinityCat.FinPtd.of 1))
  have := isStronglyCocartesian_unitMap hP X
  have := isStronglyCocartesian_unitMap hP Y
  have : p.IsStronglyCocartesian (p.map e₀) e₀ :=
    isStronglyCocartesian_of_isUniversal hP e₀ fun j => j.elim0
  have hψ : p.map (e₀ ≫ unitMap Y) = p.map (unitMap X) ≫ g := by
    refine Prod.ext ?_ (funext fun i => Fin.elim0 i)
    refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ ?_)
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  have hY : p.IsStronglyCocartesian (p.map (unitMap Y)) (unitMap Y) :=
    isStronglyCocartesian_unitMap hP Y
  have h₀ : p.IsStronglyCocartesian (p.map e₀ ≫ p.map (unitMap Y)) (e₀ ≫ unitMap Y) :=
    @Functor.IsStronglyCocartesian.comp _ _ _ _ p _ _ _ _ _ _ (p.map e₀) (p.map (unitMap Y)) e₀
      (unitMap Y) this hY
  have hc : p.IsStronglyCocartesian (p.map (unitMap X) ≫ g) (e₀ ≫ unitMap Y) := by
    rw [← hψ, Functor.map_comp]
    exact h₀
  have hX : p.IsStronglyCocartesian (p.map (unitMap X)) (unitMap X) :=
    isStronglyCocartesian_unitMap hP X
  let u := Functor.IsStronglyCocartesian.map p (p.map (unitMap X)) (unitMap X)
    (g := g) rfl (e₀ ≫ unitMap Y)
  have : p.IsHomLift g u := inferInstance
  have hu : p.map u = g := (IsHomLift.eq_of_isHomLift p g u).symm
  have : p.IsStronglyCocartesian (p.map (unitMap X) ≫ g) (unitMap X ≫ u) :=
    (Functor.IsStronglyCocartesian.fac p (p.map (unitMap X)) (unitMap X) (g := g) rfl
      (e₀ ≫ unitMap Y)).symm ▸ hc
  have := Functor.IsStronglyCocartesian.of_comp p (f := p.map (unitMap X)) (g := g)
    (φ := unitMap X) (ψ := u)
  exact ⟨u, hu, hu ▸ this⟩

end SatakeTheory.RankOne.PointCohomology

end
