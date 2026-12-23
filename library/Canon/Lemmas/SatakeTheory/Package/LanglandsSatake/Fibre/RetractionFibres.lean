import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyChartData
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProjectionCut
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceRetraction
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TorsorFibres

/-!
# Fibres of families along a retraction onto a slice

An automorphism `e` of the product of `W` with the line over the line gives at a point `c` the
retraction `p` onto the slice. A comparison of the cut of a family with the slice image along the
projection gives one with the slice image along `p`, and following by the cut is bijective on the
classes of inverse images along `p`: the data of a fibre at `c` whose direct image is the slice
image along `p`. So the lift of an object on the torsor of the family has such fibres at the origin
and at the other points.

## Main results

* `LanglandsSatake.cutTarget_iso_sliceRetraction`: the fibre at a point along a retraction.
* `LanglandsSatake.cutTarget_iso_sliceRetraction_origin`,
  `LanglandsSatake.cutTarget_iso_sliceRetraction_apart`:
  the fibres of the lift of an object.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement HopfAlgebra

open scoped Polynomial

open Polynomial (X C)

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

section

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.Smooth k k[X]]
  (W : SmoothVariety k) {Y : Over (Spec (CommRingCat.of k))} (hY : W.obj = Y) [Smooth Y.hom]
  [Smooth (Y ⨯ baseOver k k[X]).hom] (c : k)
  (e : Y ⨯ baseOver k k[X] ≅ Y ⨯ baseOver k k[X]) (he : e.hom ≫ prod.snd = prod.snd)
  {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : IsHolonomicDModule M)

include hY he hM in
/-- **The fibre at a point along a retraction**: a comparison of the cut of a family with the slice
image along the projection gives one along the retraction, where following by the cut is bijective
on the classes of the inverse image. -/
theorem cutTarget_iso_sliceRetraction {r : k[X]} (hr : (X - C c : k[X]) = r)
    {K : SheafOfModules.{u} (differentialOperatorSheaf (Y ⨯ baseOver k k[X]))}
    (θ : (cutTarget (parameterFunction Y r)).obj K ≅
      (sliceImage (prod.fst : Y ⨯ baseOver k k[X] ⟶ _) (parameterFunction Y r)).obj M) :
    let p := sliceRetraction e (Polynomial.aeval c)
    let s := parameterFunction Y r
    Nonempty ((cutTarget s).obj K ≅ (sliceImage p s).obj M) ∧
      (∀ m, Function.Bijective fun x : Ext.{u} (structureModule (Y ⨯ baseOver k k[X]))
        ((modulePullback p).obj M) m => x.comp (cut s _) rfl) := by
  subst hY
  intro p s
  subst hr
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  obtain ⟨a⟩ := nonempty_sliceImage_sliceRetraction_iso e (Polynomial.aeval c) he I
    (r := (X - C c : k[X])) (by simp [Polynomial.C_eq_algebraMap])
    (fun φ' h => Polynomial.algHom_ext (by
      simpa [sub_eq_zero, Polynomial.C_eq_algebraMap] using h))
    (smoothOfRelativeDimension_line k) hM
  refine ⟨⟨θ ≪≫ a.symm⟩, bijective_comp_cut_modulePullback_retraction W c hM
    (sliceRetractionMap e (Polynomial.aeval c))
    (isPullback_sliceRetraction e _ he) (rationalSlice_sliceRetraction e _ he)⟩

end

section

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints smooth_line
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver quasiCompact_graphAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient smooth_latticeAmbient_jets
  standardDModuleDerived

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  (ρ : MatrixRealisation k H) {N a : ℕ}
  (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)
  (e : graphAmbient ρ a (N + a) ⨯ baseOver k k[X] ≅ graphAmbient ρ a (N + a) ⨯ baseOver k k[X])
  (he : e.hom ≫ prod.snd = prod.snd)

include hG he in
/-- **The fibre at the origin of the lift of an object along a retraction**: the object on the
window. -/
theorem cutTarget_iso_sliceRetraction_origin (A : ρ.SatakeCategory P)
    (hA : HasSatakeLevel ρ P A N) :
    let p := sliceRetraction e (Polynomial.aeval 0)
    let s := parameterFunction (graphAmbient ρ a (N + a)) (X : k[X])
    let L : SheafOfModules.{u}
        (differentialOperatorSheaf (graphAmbient ρ a (N + a) ⨯ baseOver k k[X])) :=
      (familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a) (Polynomial.monic_X_pow N)
        (Polynomial.natDegree_X_pow N) hf hfa rfl (familyTorsor ρ a (N + a) N (X : k[X]))).obj
          (StableSystem.obj A.obj N)
    IsHolonomicDModule (windowObj ρ P A a (N + a)) ∧
      Nonempty ((cutTarget s).obj L ≅ (sliceImage p s).obj (windowObj ρ P A a (N + a))) ∧
      (∀ m, Function.Bijective fun x : Ext.{u} (structureModule _)
        ((modulePullback p).obj (windowObj ρ P A a (N + a))) m => x.comp (cut s _) rfl) := by
  intro p s L
  obtain ⟨θ⟩ := nonempty_cutTarget_torsorLift_origin_iso hG P ρ hf hfa A hA
  exact ⟨isHolonomicDModule_graphLift ρ (hA.2 (N + a) (Nat.le_add_right N a)).1.1,
    cutTarget_iso_sliceRetraction (graphVariety ρ a (N + a)) (Y := graphAmbient ρ a (N + a)) rfl 0 e
      he
      (isHolonomicDModule_graphLift ρ (hA.2 (N + a) (Nat.le_add_right N a)).1.1)
      (by simp : (X - C (0 : k) : k[X]) = X) θ⟩

variable [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  [SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom]
  {R' : Type u} [CommRing R'] [Algebra k R'] {s' : R'} {r q : R'[X]} (hs : IsUnit s')
  (hq : IsRootMultiplier N a s' r q) (ψ : R' →ₐ[k] k) (c : k) (hc : ψ s' = c)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hA : IsHolonomicDModule A) (hoff : IsZeroOn A (loopFreeOpen ρ N))

include hG P hc hA hoff he in
/-- **The fibre of the lift at a generic point along a retraction**: the direct image along the
torsor of the inverse image of the object. -/
theorem cutTarget_iso_sliceRetraction_apart :
    let p := sliceRetraction e (Polynomial.aeval c)
    let s := parameterFunction (graphAmbient ρ a (N + a)) (X - C c : k[X])
    let L : SheafOfModules.{u}
        (differentialOperatorSheaf (graphAmbient ρ a (N + a) ⨯ baseOver k k[X])) :=
      (familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a) (Polynomial.monic_X_pow N)
        (Polynomial.natDegree_X_pow N) hf hfa rfl (familyTorsor ρ a (N + a) N (X : k[X]))).obj A
    let M : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a (N + a))) :=
      (pushforwardDModule (rootSlice ρ hs hq ψ)).obj ((modulePullback (prod.fst :
        ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ _)).obj A)
    IsHolonomicDModule M ∧ Nonempty ((cutTarget s).obj L ≅ (sliceImage p s).obj M) ∧
      (∀ m, Function.Bijective fun x : Ext.{u} (structureModule _)
        ((modulePullback p).obj M) m => x.comp (cut s _) rfl) := by
  intro p s L M
  obtain ⟨θ⟩ := nonempty_cutTarget_torsorLift_apart_iso hG P ρ hf hfa hs hq ψ c hc hA hoff
  let V := prodVariety (ambientVariety ρ N) (jetVariety k H a)
  let σ : V ⟶ graphVariety ρ a (N + a) := ObjectProperty.homMk (rootSlice ρ hs hq ψ)
  have : IsClosedImmersion (toSchemeHom σ) := isClosedImmersion_rootSlice ρ hs hq ψ
  have := V.property.1
  have : Smooth (prodVarietyFst (ambientVariety ρ N) (jetVariety k H a)).hom.left :=
    MorphismProperty.of_isPullback (P := @Smooth) (isPullback_prodVariety _ _).flip
      (jetVariety k H a).property.1
  have hM := isHolonomicDModule_pushforward σ
    (isHolonomicDModule_transferPullback (prodVarietyFst (ambientVariety ρ N)
      (jetVariety k H a)).hom hA)
  exact ⟨hM, cutTarget_iso_sliceRetraction (graphVariety ρ a (N + a))
    (Y := graphAmbient ρ a (N + a)) rfl c e he hM rfl θ⟩

end

end SatakePackage.LanglandsSatake

end
