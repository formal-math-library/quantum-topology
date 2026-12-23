import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphChartCover
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LevelSchubert
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ConvolutionWindows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.RationalSliceZeros
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowMember

/-!
# The special fibre of the family of an object on windows

For an object of level at most `N` the family with roots `0`, `N` times, and `s`, `a` times, has
at a zero of `s` the object on the window `(a, N + a)` as fibre: the cut of `L_S` of the member of
level `N` is the direct image of the fibre of that module.

## Main results

* `LanglandsSatake.isZero_homology_graphSections_windowLevelHom`: concentration over the point.
* `LanglandsSatake.nonempty_cutTarget_familyLift_windowObj_iso`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement Polynomial

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver
  quasiCompact_graphAmbient_baseOver MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X₀ : Type u} [AddCommGroup X₀] [Module.Free ℤ X₀]
  [Module.Finite ℤ X₀] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X₀)
  (ρ : MatrixRealisation k H) {N a B : ℕ}
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

include hG in
/-- **Concentration of the lift on a window**, the level on either side of the sum. -/
theorem isZero_homology_graphSections_windowLevelHom (hB : N + a = B)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient B k))}
    (hM : IsHolonomicDModule M) (hV : VanishesOffLevel ρ P N B M) {n : ℤ}
    (hn : n ≠ -jetsDimension k H (2 * a)) :
    IsZero ((homologyFunctor _ n).obj
      ((derivedSupportedSections (graphLocus ρ a B) (differentialOperatorSheaf _)).obj
        ((shriekPullback (graphLattice ρ a B)).obj ((singleFunctor _ 0).obj M)))) := by
  obtain rfl : B = a + N := hB.symm.trans (Nat.add_comm N a)
  exact isZero_homology_graphSections hG P ρ hM hV.isZeroOn_boundedPoints_compl hn

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] (s₀ : R) (φ : R →ₐ[k] k)
  (h0 : φ s₀ = 0) (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom)
  (hf : (rootPolynomial s₀ a).Monic) (hfa : (rootPolynomial s₀ a).natDegree = a)
  (hh : (X ^ N : R[X]).Monic) (hhN : (X ^ N : R[X]).natDegree = N)
  (hclosed : (familyTorsor ρ a (N + a) N s₀ :
      Set (graphAmbient ρ a (N + a) ⨯ baseOver k R).left) ∩ closedPoints _ ⊆
    twistedPoints ρ a (N + a) N s₀)
  (A : ρ.SatakeCategory P) (hA : HasSatakeLevel ρ P A N)
  (hC : letI : ∀ T : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
      fun _ => HasDerivedCategory.standard _
    ∀ m, m ≠ -(jetsDimension k H (2 * a) : ℤ) → IsZero ((homologyFunctor _ m).obj
      ((derivedSupportedSections (familyTorsor ρ a (N + a) N s₀) _).obj
        ((shriekPullback (familyLattice ρ (N + a) (rootPolynomial s₀ a) hf hfa)).obj
          ((singleFunctor _ 0).obj ((pushforwardDModule
            (familyInclusion ρ rfl (X ^ N) (rootPolynomial s₀ a) hh hhN hf hfa)).obj
              ((modulePullback (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k R ⟶ _)).obj
                (StableSystem.obj A.obj N))))))))
  {r : R} (hr : φ r = 0) (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = φ)

omit [∀ Z : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))] in
include hG h0 hd hclosed hA hC hr huniq in
/-- **The special fibre of the family of an object**: the cut of its lift is the direct image of
the fibre of the object on the window. -/
theorem nonempty_cutTarget_familyLift_windowObj_iso :
    Nonempty ((cutTarget (parameterFunction (graphAmbient ρ a (N + a)) r)).obj
        ((familyLift ρ (X ^ N) (rootPolynomial s₀ a) hh hhN hf hfa rfl
        (familyTorsor ρ a (N + a) N s₀)).obj (StableSystem.obj A.obj N)) ≅
      (sliceImage (prod.fst : graphAmbient ρ a (N + a) ⨯ baseOver k R ⟶ _)
          (parameterFunction (graphAmbient ρ a (N + a)) r)).obj
        (windowObj ρ P A a (N + a))) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨hM, -⟩ := hA.2 N le_rfl
  obtain ⟨hM', hV⟩ := hA.2 (N + a) (Nat.le_add_right N a)
  obtain ⟨e⟩ := nonempty_pushforward_windowLevelHom_iso ρ A.obj hA.1 a
  obtain ⟨c⟩ := nonempty_cutTarget_familyLift_iso ρ (X ^ N) (rootPolynomial s₀ a) hh hhN hf hfa φ
    (by simp) (by simp [rootPolynomial, h0]) hd (familyTorsor ρ a (N + a) N s₀)
    (mem_graphLocus_iff_rationalSlice_mem_familyTorsor ρ hG P rfl h0 hclosed) hM.1 hC
    (fun m hm => (isZero_homology_graphSections_windowLevelHom hG P ρ rfl hM'.1 hV
      hm).of_iso ((homologyFunctor _ m).mapIso ((derivedSupportedSections _ _).mapIso
        ((shriekPullback _).mapIso ((singleFunctor _ 0).mapIso e)))))
    (parameterFunction (graphAmbient ρ a (N + a)) r)
    (preimage_rationalSlice_basicOpen φ hr _)
    (exists_comp_rationalSlice_eq φ huniq (graphVariety ρ a (N + a)))
  exact ⟨c ≪≫ (sliceImage _ _).mapIso ((graphLift ρ a (N + a)).mapIso e)⟩

end SatakePackage.LanglandsSatake

end
