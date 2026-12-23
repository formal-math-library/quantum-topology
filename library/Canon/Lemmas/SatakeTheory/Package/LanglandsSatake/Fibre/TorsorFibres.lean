import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TorsorFamilyConstant
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowSpecialFibre

/-!
# The two fibres of the lift on the torsor of the family over the line

Over the line the family with roots `0`, `N` times, and the coordinate, `a` times, has the closed
points of the torsor and one cohomology module of its sections with support. So at the origin the
cut of the lift of an object is the direct image of the object on the window, and at any other
point it is the direct image along the torsor of the pullback to lattices and jets.

## Main results

* `LanglandsSatake.nonempty_cutTarget_torsorLift_origin_iso`
* `LanglandsSatake.nonempty_cutTarget_torsorLift_apart_iso`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement HopfAlgebra

open scoped Polynomial

open Polynomial (X C)

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints smooth_line
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver quasiCompact_graphAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient smooth_latticeAmbient_jets
  SheafOfModules.hasExt standardDModuleDerived

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  (ρ : MatrixRealisation k H) {N a : ℕ}
  (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)

include hG P in
/-- Over the line the other cohomology of the lift on the torsor vanishes. -/
theorem isZero_homology_lineTorsorLift
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : IsHolonomicDModule A) (hoff : IsZeroOn A (loopFreeOpen ρ N)) (m : ℤ)
    (hm : m ≠ -(jetsDimension k H (2 * a) : ℤ)) :
    IsZero ((homologyFunctor _ m).obj
      ((derivedSupportedSections (familyTorsor ρ a (N + a) N (X : k[X])) _).obj
        ((shriekPullback (familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) hf hfa)).obj
          ((singleFunctor _ 0).obj ((pushforwardDModule (familyInclusion ρ rfl (X ^ N : (k[X])[X])
            (rootPolynomial (X : k[X]) a) (Polynomial.monic_X_pow N)
            (Polynomial.natDegree_X_pow N) hf hfa)).obj
              ((modulePullback (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k k[X] ⟶ _)).obj
                A)))))) := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.Smooth k (JetAlgebra k H (2 * a)) := JetAlgebra.smooth k H (2 * a)
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  exact isZero_homology_torsorLift hG ρ
    (fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some) a hf hfa I _ rfl hA hoff
    m hm

include hG P in
/-- Over the line the closed points of the torsor are the twisted graphs. -/
theorem lineTorsor_inter_closedPoints :
    (familyTorsor ρ a (N + a) N (X : k[X]) :
        Set (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]).left) ∩ closedPoints _ ⊆
      twistedPoints ρ a (N + a) N (X : k[X]) := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.Smooth k (JetAlgebra k H (2 * a)) := JetAlgebra.smooth k H (2 * a)
  exact familyTorsor_inter_closedPoints hG ρ
    (fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some) a

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A comparison of a cut with a slice image does not depend on the spelling of the product. -/
theorem nonempty_cutTarget_iso_sliceImage_of_heq {X Y W : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Y.hom] [Smooth W.hom] (h : X = Y) {s : Γ(X.left, ⊤)}
    {t : Γ(Y.left, ⊤)} (hst : s ≍ t) {p : X ⟶ W} {q : Y ⟶ W} (hpq : p ≍ q)
    {K : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {L : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hKL : K ≍ L)
    {M : SheafOfModules.{u} (differentialOperatorSheaf W)}
    (e : Nonempty ((cutTarget s).obj K ≅ (sliceImage p s).obj M)) :
    Nonempty ((cutTarget t).obj L ≅ (sliceImage q t).obj M) := by
  subst h hst hpq hKL
  exact e

include hG in
/-- **At the origin** the cut of the lift of an object is the direct image of the object on the
window. -/
theorem nonempty_cutTarget_torsorLift_origin_iso (A : ρ.SatakeCategory P)
    (hA : HasSatakeLevel ρ P A N) :
    Nonempty ((cutTarget (parameterFunction (graphAmbient ρ a (N + a)) (X : k[X]))).obj
        ((familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a) (Polynomial.monic_X_pow N)
          (Polynomial.natDegree_X_pow N) hf hfa rfl (familyTorsor ρ a (N + a) N (X : k[X]))).obj
            (StableSystem.obj A.obj N)) ≅
      (sliceImage (prod.fst : graphAmbient ρ a (N + a) ⨯ _ ⟶ _)
          (parameterFunction (graphAmbient ρ a (N + a)) (X : k[X]))).obj
        (windowObj ρ P A a (N + a))) := by
  -- an abstract point keeps one spelling of the line, which the kernel compares fast
  obtain ⟨φ, hφ⟩ : ∃ φ : k[X] →ₐ[k] k, φ = Polynomial.aeval 0 := ⟨_, rfl⟩
  have h0 : φ (X : k[X]) = 0 := by simp [hφ]
  have h := nonempty_cutTarget_familyLift_windowObj_iso (R := k[X]) hG P ρ (X : k[X]) φ
      h0 (smoothOfRelativeDimension_line k) hf hfa (Polynomial.monic_X_pow N)
      (Polynomial.natDegree_X_pow N) (lineTorsor_inter_closedPoints hG P ρ) A hA
      (isZero_homology_lineTorsorLift hG P ρ hf hfa (hA.2 N le_rfl).1.1
        (isZeroOn_loopFreeOpen ρ (hA.2 N le_rfl).1))
      (r := X) h0
      fun φ' h => Polynomial.algHom_ext (by simpa [hφ] using h)
  refine nonempty_cutTarget_iso_sliceImage_of_heq ?_ ?_ ?_ ?_ h
  exacts [rfl, HEq.rfl, HEq.rfl, HEq.rfl]

include hG P in
/-- **At a point `c` other than the origin** the cut of the lift is the direct image along the
torsor of the pullback to lattices and jets. -/
theorem nonempty_cutTarget_torsorLift_apart_iso
    [SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom]
    {R' : Type u} [CommRing R'] [Algebra k R']
    {s' : R'} {r' q : R'[X]} (hs : IsUnit s') (hq : IsRootMultiplier N a s' r' q)
    (ψ : R' →ₐ[k] k) (c : k) (hc : ψ s' = c)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : IsHolonomicDModule A) (hoff : IsZeroOn A (loopFreeOpen ρ N)) :
    Nonempty ((cutTarget (parameterFunction (graphAmbient ρ a (N + a)) (X - C c : k[X]))).obj
        ((familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a) (Polynomial.monic_X_pow N)
          (Polynomial.natDegree_X_pow N) hf hfa rfl (familyTorsor ρ a (N + a) N (X : k[X]))).obj
            A) ≅
      (sliceImage (prod.fst : graphAmbient ρ a (N + a) ⨯ _ ⟶ _)
          (parameterFunction (graphAmbient ρ a (N + a)) (X - C c : k[X]))).obj
        ((pushforwardDModule (rootSlice ρ hs hq ψ)).obj ((modulePullback (prod.fst :
          ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ _)).obj A))) := by
  subst hc
  obtain ⟨φ, hφ⟩ : ∃ φ : k[X] →ₐ[k] k, φ = Polynomial.aeval (ψ s') := ⟨_, rfl⟩
  have h := nonempty_cutTarget_familyLift_iso_sliceImage (R := k[X]) ρ hs hq ψ (φ := φ)
      (r := X - C (ψ s')) (t := X) (h := (X ^ N : (k[X])[X]))
      (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa (by simp [hφ])
      (by simp [rootPolynomial, hφ]) (smoothOfRelativeDimension_line k) (by simp [hφ])
      (fun φ' h => Polynomial.algHom_ext (by
        simpa [hφ, sub_eq_zero, Polynomial.C_eq_algebraMap] using h)) hA hG P
      (by simp [hφ]) (lineTorsor_inter_closedPoints hG P ρ)
      (isZero_restrictModules_of_isZeroOn fun V hV => hoff V (hV.trans fun x hx hx' => hx
        (closure_mono (Set.image_mono fun _ hg => hg.1) hx')))
      (isZero_homology_lineTorsorLift hG P ρ hf hfa hA hoff)
  refine nonempty_cutTarget_iso_sliceImage_of_heq ?_ ?_ ?_ ?_ h
  exacts [rfl, HEq.rfl, HEq.rfl, HEq.rfl]

end SatakePackage.LanglandsSatake

end
