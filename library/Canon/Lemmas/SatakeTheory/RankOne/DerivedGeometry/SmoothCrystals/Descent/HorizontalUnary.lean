import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.InverseImageTensor.Derivative
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Maps of modules commuting with vector fields are linear over differential operators

On a smooth scheme over a field of characteristic zero functions and vector fields generate the
differential operators near every point.  So a map of `O`-modules underlying sheaves of D-modules
is a map of D-modules if it commutes with vector fields, and a horizontal map of complexes in one
variable over the identity is a map of complexes of D-modules.

## Main results

* `DerivedGeometry.exists_forgetAction_map_eq`: commuting with vector fields suffices;
* `DerivedGeometry.exists_underlyingKFlat_map_eq`: horizontal maps in one variable.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap KFlatTuple)
open AlgebraicGeometry.Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

omit [CharZero k] [Smooth X.hom] in
private lemma restrictDSection_le_rfl {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {U : X.left.Opens} (m : DSections M U) (h : U ≤ U) : restrictDSection M h m = m := by
  change (M.val.presheaf.map (homOfLE h).op).hom m = m
  rw [show homOfLE h = 𝟙 U from rfl, op_id, M.val.presheaf.map_id]
  rfl

/-- A map of modules that commutes with vector fields commutes with differential operators. -/
theorem map_operatorSMul_of_vectorField
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : (forgetAction X).obj M ⟶ (forgetAction X).obj M')
    (hφ : ∀ (T : X.left.Opens) (v : differentialOperatorsOn X T), IsVectorField v →
      ∀ s : DSections M T, φ.app T (operatorSMul M v s) = operatorSMul M' v (φ.app T s))
    {W : X.left.Opens} (P : differentialOperatorsOn X W) (s : DSections M W) :
    φ.app W (operatorSMul M P s) = operatorSMul M' P (φ.app W s) := by
  refine FlatConnection.sections_ext (N := (forgetAction X).obj M') fun p hp => ?_
  obtain ⟨T, hTW, hpT, hT, n, ⟨x⟩⟩ := exists_coordinates_le X hp
  refine ⟨T, hTW, hpT, ?_⟩
  have e : ∀ (N : SheafOfModules.{u} (differentialOperatorSheaf X)) (t : DSections N W),
      ((forgetAction X).obj N).res hTW (operatorSMul N P t) =
        operatorSMul N (restrictOperators X hTW P) (((forgetAction X).obj N).res hTW t) :=
    fun N t => restrictDSection_operatorSMul hTW P t
  refine (res_app φ hTW _).trans ((congrArg (φ.app T) (e M s)).trans (Eq.trans ?_
    ((e M' _).trans (congrArg (operatorSMul M' _) (res_app φ hTW s))).symm))
  let S : Subalgebra k (differentialOperatorsOn X T) :=
    { carrier := {Q | ∀ t : DSections M T,
        φ.app T (operatorSMul M Q t) = operatorSMul M' Q (φ.app T t)}
      add_mem' := fun {a b} ha hb t => by
        refine ((congrArg (φ.app T) (add_smul (R := (differentialOperatorSheaf X).obj.obj (op T))
          (M := DSections M T) a b t)).trans (map_add (φ.app T).hom _ _)).trans ?_
        exact (congrArg₂ (· + ·) (ha t) (hb t)).trans (add_smul
          (R := (differentialOperatorSheaf X).obj.obj (op T)) (M := DSections M' T) a b _).symm
      mul_mem' := fun {a b} ha hb t => by
        refine (congrArg (φ.app T) (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op T))
          (β := DSections M T) a b t)).trans ((ha _).trans ?_)
        exact (congrArg (operatorSMul M' a) (hb t)).trans (mul_smul
          (α := (differentialOperatorSheaf X).obj.obj (op T)) (β := DSections M' T) a b _).symm
      algebraMap_mem' := fun r t => by
        rw [show algebraMap k (differentialOperatorsOn X T) r =
            mulOn X T (algebraMap k Γ(X.left, T) r) from
          Subtype.ext (funext fun V => LinearMap.ext fun z => by
            change algebraMap k (Module.End k Γ(X.left, V.1)) r z =
              restrictSections X V.2 (algebraMap k _ r) * z
            rw [AlgHom.commutes, Module.algebraMap_end_apply, Algebra.smul_def])]
        exact φ.app_smul _ _ }
  let ev : differentialOperatorsOn X T →ₐ[k] Module.End k Γ(X.left, T) :=
    (Pi.evalAlgHom k (fun V : {V : X.left.Opens // V ≤ T} => Module.End k Γ(X.left, V.1))
      ⟨T, le_rfl⟩).comp (differentialOperatorsOn X T).val
  obtain ⟨m, hm⟩ := (evalOperators X hT.isCompact (restrictOperators X hTW P)).2
  have hle : Algebra.adjoin k (Set.range (Algebra.lsmul k k Γ(X.left, T) :
        Γ(X.left, T) → Module.End k Γ(X.left, T)) ∪
      Set.range fun i => ((x.deriv i : Γ(X.left, T) →ₗ[k] Γ(X.left, T)) :
        Module.End k Γ(X.left, T))) ≤ S.map ev := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨mulOn X T a, fun t => φ.app_smul a t, LinearMap.ext fun r => ?_⟩
      change restrictSections X le_rfl a * r = a * r
      rw [restrictSections_self]
    · exact ⟨coordinateField hT x i, hφ T _ (isVectorField_coordinateField hT x i),
        LinearMap.ext fun r => coordinateField_apply hT x i r⟩
  obtain ⟨Q, hQ, hQe⟩ := hle ((FlatConnection.isCoordinateSystem x).mem_adjoin hm)
  obtain rfl : Q = restrictOperators X hTW P := differentialOperatorsOn_ext hT hQe
  exact hQ _

/-- A map of modules that commutes with vector fields comes from a map of sheaves of D-modules. -/
theorem exists_forgetAction_map_eq {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : (forgetAction X).obj M ⟶ (forgetAction X).obj M')
    (hφ : ∀ (T : X.left.Opens) (v : differentialOperatorsOn X T), IsVectorField v →
      ∀ s : DSections M T, φ.app T (operatorSMul M v s) = operatorSMul M' v (φ.app T s)) :
    ∃ g : M ⟶ M', (forgetAction X).map g = φ :=
  ⟨⟨PresheafOfModules.homMk φ.mapPresheaf fun _ P s => map_operatorSMul_of_vectorField φ hφ P s⟩,
    hom_ext _ _ fun _ => rfl⟩

omit [CharZero k] in
/-- A horizontal map of complexes in one variable commutes with vector fields in every degree. -/
theorem commutes_vectorField_of_isHorizontal
    {K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
    (ψ : (forgetActionComplex X).obj K ⟶ (forgetActionComplex X).obj L) {ι : Type} [Fintype ι]
    [LinearOrder ι] [Unique ι]
    (hψ : IsHorizontalMultilinear (f := 𝟙 X) (L := L)
      (ComplexMultilinearMap.ofHom
        (K := fun _ : ι => (forgetActionComplex X).obj K) ψ))
    (n : ℤ) (T : X.left.Opens) (v : differentialOperatorsOn X T) (hv : IsVectorField v)
    (s : DSections (K.X n) T) :
    (ψ.f n).app T (operatorSMul (K.X n) v s) = operatorSMul (L.X n) v ((ψ.f n).app T s) := by
  refine FlatConnection.sections_ext (N := (forgetAction X).obj (L.X n)) fun p hp => ?_
  obtain ⟨U, hUT, hpU, hU, N, ⟨x⟩⟩ := exists_coordinates_le X hp
  refine ⟨U, hUT, hpU, ?_⟩
  let w := restrictOperators X hUT v
  have hw : IsVectorField w := hv.restrict hUT
  let t : DSections (K.X n) U := restrictDSection (K.X n) hUT s
  have hrep := representsDerivative_coordinate (K.X n) hU x t
  have h := hψ U (fun _ => (⟨n, t⟩ : GradedSection ((forgetActionComplex X).obj K) U)) n
    (fun _ => N) (fun _ => x.coord) (fun _ i => operatorSMul (K.X n) (coordinateField hU x i) t)
    (fun _ => hrep) U le_rfl w hw
  rw [Fintype.sum_unique] at h
  have e : ∀ (A : SheafOfModules.{u} (differentialOperatorSheaf X)) (a : DSections A T),
      ((forgetAction X).obj A).res hUT (operatorSMul A v a) =
        operatorSMul A w (((forgetAction X).obj A).res hUT a) :=
    fun A a => restrictDSection_operatorSMul hUT v a
  refine (res_app (ψ.f n) hUT _).trans ((congrArg ((ψ.f n).app U) (e (K.X n) s)).trans (Eq.trans ?_
    ((e (L.X n) _).trans (congrArg (operatorSMul (L.X n) w) (res_app (ψ.f n) hUT s))).symm))
  have happ : ∀ z : DSections (K.X n) U,
      ((ComplexMultilinearMap.ofHom (K := fun _ : ι => (forgetActionComplex X).obj K) ψ).app U
        (fun _ => (⟨n, z⟩ : GradedSection ((forgetActionComplex X).obj K) U)) n) =
        (ψ.f n).app U z := fun z =>
    congrArg ((ψ.f n).app U)
      (GradedSection.component_self (⟨n, z⟩ : GradedSection ((forgetActionComplex X).obj K) U))
  have hexp := hrep U le_rfl w hw
  rw [restrictDSection_le_rfl] at hexp
  refine (congrArg ((ψ.f n).app U) hexp).trans ?_
  refine (map_sum (ConcreteCategory.hom ((ψ.f n).app U)) _ _).trans ?_
  refine Eq.trans ?_ (Eq.trans h.symm ?_)
  · refine Finset.sum_congr rfl fun i _ => ((ψ.f n).app_smul _ _).trans ?_
    refine congrArg (functionSMul (L.X n) _) ?_
    erw [restrictDSection_le_rfl, restrictDSection_le_rfl]
    exact (happ _).symm.trans (congrArg (fun y => (ComplexMultilinearMap.ofHom
      (K := fun _ : ι => (forgetActionComplex X).obj K) ψ).app U y n) (funext fun a => by
        obtain rfl := Unique.eq_default a
        exact (Function.update_self (β := fun _ : ι =>
          GradedSection ((forgetActionComplex X).obj K) U) _ _ _).symm))
  · erw [restrictDSection_le_rfl]
    exact congrArg (operatorSMul (L.X n) w) (happ t)

/-- **A horizontal map in one variable is a map of complexes of D-modules.** -/
theorem exists_underlyingKFlat_map_eq {ι : Type} [Fintype ι] [LinearOrder ι] [Unique ι]
    {K : ι → (isKFlatDModuleComplex X).FullSubcategory}
    {L : (isKFlatDModuleComplex X).FullSubcategory}
    (ψ : (underlyingKFlat X).obj (K default) ⟶ (underlyingKFlat X).obj L)
    (hψ : IsHorizontalMultilinear (f := 𝟙 X) (L := L.obj)
      (ComplexMultilinearMap.ofHom
        (K := fun a : ι => (forgetActionComplex X).obj (K a).obj) ψ.hom)) :
    ∃ φ : K default ⟶ L, (underlyingKFlat X).map φ = ψ := by
  obtain ⟨K, rfl⟩ : ∃ K₀, K = fun _ => K₀ :=
    ⟨K default, funext fun a => congrArg K (Unique.eq_default a)⟩
  choose g hg using fun n => exists_forgetAction_map_eq (ψ.hom.f n)
    (commutes_vectorField_of_isHorizontal ψ.hom hψ n)
  have : (forgetAction X).Faithful :=
    have : (forgetAction X ⋙ Scheme.Modules.toAbSheaf (X := X.left)).Faithful :=
      inferInstanceAs (SheafOfModules.toSheaf (differentialOperatorSheaf X)).Faithful
    Functor.Faithful.of_comp _ (Scheme.Modules.toAbSheaf (X := X.left))
  refine ⟨ObjectProperty.homMk { f := g, comm' := fun i j hij =>
                                   (forgetAction X).map_injective ?_ },
    ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ hg)⟩
  rw [Functor.map_comp, Functor.map_comp, hg, hg]
  exact ψ.hom.comm i j

end SatakeTheory.RankOne.DerivedGeometry
