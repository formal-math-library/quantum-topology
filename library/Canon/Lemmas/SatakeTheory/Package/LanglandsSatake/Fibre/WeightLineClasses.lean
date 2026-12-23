import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutEndomorphism
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LineProjection
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProjectionConstant
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceComparison
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightProductClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightProductDegrees

/-!
# Classes of one parity off a fibre of a product with the line

The functions have no map to a module which a function `s` with a vector field `v s = 1` near its
zeros kills by powers. So on a product `Z` of `X` with the line the cut at such an `s` has no
classes in degree `0`, and in degree `m + 1` none for the inverse image of a module without classes
of degree `m`. When a holonomic `N` on `X` has no classes of degree `e - 1`, every class of degree
`e - 1` of its inverse image where `s` is invertible is therefore pulled back from one of degree
`e`.

## Main results

* `LanglandsSatake.subsingleton_ext_zero_of_torsion`
* `LanglandsSatake.exists_gradedMap_eq_of_line`
-/

universe w u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedCategory
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison LanglandsStatement

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt sectionsAlgebra stalkFunctionModule
  sectionOperatorsRing

section Torsion

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  (s : Γ(X.left, ⊤))
  (hv : ∀ x : X.left, IsUnit (cutGerm s x) ∨ ∃ (U : X.left.Opens) (v : differentialOperatorsOn X U),
    x ∈ U ∧ IsVectorField v ∧
      v.1 ⟨U, le_rfl⟩ (restrictSections X (le_top : U ≤ ⊤) s) = 1)

include hv in
/-- **The functions have no map to a module killed by powers of `s`.** -/
theorem subsingleton_ext_zero_of_torsion {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hN : IsZero ((localisation s).obj N)) : Subsingleton (Ext (structureModule X) N 0) := by
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  suffices g = 0 by rw [this, Ext.mk₀_zero]
  refine SheafOfModules.hom_ext_stalkAb fun x => ConcreteCategory.hom_ext _ _ fun z => ?_
  rw [Functor.map_zero]
  change stalkLinearMap g x z = 0
  obtain ⟨a, rfl⟩ := (stalkStructureEquiv X x).surjective z
  have h1 : stalkLinearMap g x (stalkOne X x) = 0 := by
    have htN := (isZero_localisation_obj_iff s).1 hN
    rcases hv x with hu | ⟨U, v, hx, hvf, hvs⟩
    · obtain ⟨n, hn⟩ := htN x (stalkLinearMap g x (stalkOne X x))
      exact (hu.pow n).smul_eq_zero.1 hn
    · refine eq_zero_of_smul_derivative_eq_zero (cutGerm s x)
        (δ := DistribSMul.toAddMonoidHom (StalkModule X N x) (operatorGerm X x hx v))
        (operatorGerm_smul_cutGerm_smul s hvf hvs hx) (fun _ hn => bijective_nsmul_stalk N hn)
        (htN x _) ?_
      change cutGerm s x • operatorGerm X x hx v • (show StalkModule X N x from
        stalkLinearMap g x (stalkOne X x)) = 0
      rw [← stalkLinearMap_operatorGerm_smul g hx v, operatorGerm_smul_stalkOne hvf hx, map_zero,
        smul_zero]
  exact (map_smul (stalkLinearMap g x) a (stalkOne X x)).trans ((congrArg (a • ·) h1).trans
    (smul_zero a))

end Torsion

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  [SmoothOfRelativeDimension 1 (affineLineVariety (k := k)).obj.hom]
  {Z X : SmoothVariety k} [Smooth X.obj.hom] [Smooth Z.obj.hom]
  {p : Z ⟶ X} {q : Z ⟶ affineLineVariety}
  (H : IsPullback (toSchemeHom q) (toSchemeHom p) (toSchemeHom (toPoint affineLineVariety))
    (toSchemeHom (toPoint X))) (s : Γ(Z.obj.left, ⊤))
  [PreservesFiniteLimits (modulePullback p.hom)]
  [PreservesFiniteColimits (modulePullback p.hom)]
  (hcut : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X.obj), IsHolonomicDModule M →
    ∀ m, Function.Bijective fun x : Ext (structureModule Z.obj)
      ((modulePullback p.hom).obj M) m => x.comp (cut s _) rfl)
  (i : X ⟶ Z) [IsClosedImmersion (toSchemeHom i)] (hip : i ≫ p = 𝟙 X)
  (hs : toSchemeHom i ⁻¹ᵁ Z.obj.left.basicOpen s = ⊥)
  (hscov : ∀ x : point ⟶ Z, pointImage x ∉ Z.obj.left.basicOpen s → ∃ x', x' ≫ i = x)
  (hv : ∀ x : Z.obj.left, IsUnit (cutGerm s x) ∨
    ∃ (U : Z.obj.left.Opens) (v : differentialOperatorsOn Z.obj U),
      x ∈ U ∧ IsVectorField v ∧
        v.1 ⟨U, le_rfl⟩ (restrictSections Z.obj (le_top : U ≤ ⊤) s) = 1)
  {V : Over (Spec (CommRingCat.of k))} [Smooth V.hom] (ι : V ⟶ Z.obj) [IsOpenImmersion ι.left]
  (hι : ι.left.opensRange = Z.obj.left.basicOpen s)
  [PreservesFiniteLimits (modulePullback (ι ≫ p.hom))]
  [PreservesFiniteColimits (modulePullback (ι ≫ p.hom))]

include I H hcut hip hs hscov hv hι in
/-- Off a fibre of a product with the line the classes of degree `n` of an inverse image are inverse
images, when the module has no classes of the degree below. -/
private theorem surjective_mapExactFunctor_of_line
    {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M) (n : ℕ)
    (hn : ∀ m, n = m + 1 → Subsingleton (Ext (structureModule X.obj) M m)) :
    Function.Surjective fun y : Ext (structureModule X.obj) M n =>
      y.mapExactFunctor (modulePullback (ι ≫ p.hom)) := by
  have : SmoothOfRelativeDimension 1 p.hom.left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback H
      ‹SmoothOfRelativeDimension 1 (affineLineVariety (k := k)).obj.hom›
  obtain ⟨hK, -⟩ := constant_push_modulePullback I p q H.flip 1 hM
  obtain ⟨E⟩ := nonempty_holPull_section_iso I i p hip 1 (holonomicComplexes_single _ hM)
  have := mono_localisationUnit_of_shriekPullback I i s hs hscov hK E
  let u : structureModule Z.obj ≅ (modulePullback p.hom).obj (structureModule X.obj) :=
    (transferPullbackEvalIso p.hom).symm
  have hp : ∀ m, Function.Bijective fun y : Ext (structureModule X.obj) M m =>
      (Ext.mk₀ u.hom).comp (y.mapExactFunctor (modulePullback p.hom)) (zero_add m) := fun m => by
    obtain ⟨f, hf⟩ := exists_iso_pullbackVariety_line H
    exact bijective_comp_mapExactFunctor_lineProjection P p isHolonomicDModule_structureModule hM
      u.hom m f hf
  have hu : ∀ (A : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)) (m : ℕ),
      Function.Bijective fun y : Ext ((modulePullback p.hom).obj (structureModule X.obj)) A m =>
        (Ext.mk₀ u.hom).comp y (zero_add m) := fun A m =>
    Function.bijective_iff_has_inverse.2 ⟨fun y => (Ext.mk₀ u.inv).comp y (zero_add m),
      fun y => by simp, fun y => by simp⟩
  have hsub : Subsingleton (Ext ((modulePullback p.hom).obj (structureModule X.obj))
      ((cutTarget s).obj ((modulePullback p.hom).obj M)) n) := by
    suffices Subsingleton (Ext (structureModule Z.obj)
        ((cutTarget s).obj ((modulePullback p.hom).obj M)) n) from (hu _ n).1.subsingleton
    rcases n with _ | m
    · exact subsingleton_ext_zero_of_torsion s hv (isZero_localisation_cutTarget s _)
    · have := hn m rfl
      have := (hp m).2.subsingleton
      exact (hcut M hM m).2.subsingleton
  exact surjective_mapExactFunctor_modulePullback_of_invertible p.hom s ι hι rfl
    hK.isQuasicoherent
    (fun y => (hp n).2 ((Ext.mk₀ u.hom).comp y (zero_add n)) |>.imp fun _ h => (hu _ n).1 h) hsub

include I H hcut hip hs hscov hv hι in
/-- **Off a fibre of a product with the line the classes of one degree of an inverse image are
inverse images**, when the module has no classes of the degree below. -/
theorem exists_gradedMap_eq_of_line {N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (hN : IsHolonomicDModule N) {e : ℤ}
    (hdeg : degreeClasses (e - 1) (structureModule X.obj) N = ⊥)
    {x : ∀ n, Ext ((modulePullback (ι ≫ p.hom)).obj (structureModule X.obj))
      ((modulePullback (ι ≫ p.hom)).obj N) n}
    (hx : x ∈ degreeClasses (e - 1) _ _) :
    ∃ y ∈ degreeClasses e (structureModule X.obj) N,
      LanglandsSatake.gradedMap (modulePullback (ι ≫ p.hom)) y = x := by
  have : SmoothOfRelativeDimension 1 p.hom.left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback H
      ‹SmoothOfRelativeDimension 1 (affineLineVariety (k := k)).obj.hom›
  have : SmoothOfRelativeDimension 1 (ι ≫ p.hom).left :=
    smoothOfRelativeDimension_comp (n := 0) (m := 1) ι.left p.hom.left
  refine exists_gradedMap_modulePullback_eq (ι ≫ p.hom) 1 (fun n => ?_)
    (by rwa [Nat.cast_one])
  have : IsClosedImmersion (degreeLocus X.obj e n).ι := IsClosedImmersion.of_isPreimmersion _
    (by rw [Scheme.Opens.range_ι]; exact isClosed_degreeLocus e n)
  refine surjective_mapExactFunctor_of_line I H s hcut i hip hs hscov hv ι hι
    (isHolonomicDModule_extendFromOpen (degreeLocus X.obj e n) hN) n ?_
  rintro m rfl
  have hW : degreeLocus X.obj e (m + 1) = degreeLocus X.obj (e - 1) m :=
    iSup_congr fun d => by rw [show ((d : ℤ) + e = ((m + 1 : ℕ) : ℤ)) =
      ((d : ℤ) + (e - 1) = (m : ℤ)) from propext (by omega)]
  rw [hW]
  exact subsingleton_ext_part_of_degreeClasses_eq_bot hdeg m

end SatakePackage.LanglandsSatake

end
