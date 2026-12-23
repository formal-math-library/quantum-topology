import Canon.Lemmas.ClassicalLanglands.CurveBridge.CanonicalRoot
import Canon.Lemmas.LanglandsSatake.Exact.FibreDimension
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.WeightShape
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChartKernel
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ConstantKernel
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.InvertibleOnOrbits
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.MonoidalComparison
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.Step
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.GivenColours
import Canon.Lemmas.StatementNotions.RankOne

/-!
# The kernel of a Hecke functor along loops

Let a connected reductive group be dual to the structure group, with pinnings, and let `S` be a
Satake functor.  The Hecke functor of an irreducible representation of highest weight `μ` has a
kernel on the lattices.  The kernel lives on the Schubert variety of `μ` and is invertible on the
open orbit.

The value of the Hecke functor at a half-twisted crystal is known at each chart of bundles with a
root and a point of the curve.  Up to a line it is the direct image of a crystal on pairs of a
lattice and a point of the chart.  Along loops this crystal is the product of the kernel, at the
inverse loop, and of the half-twisted crystal, at the bundle changed by the loop.

## Main definitions and results

* `SatakeTheory.MainEquivalence.nonempty_canonicalSquareRoot`: theta characteristics exist.
* `SatakeTheory.MainEquivalence.IsLoopKernel`: kernels of the Hecke functors of a representation.
* `SatakeTheory.MainEquivalence.exists_isLoopKernel`: the kernels of irreducible representations.
* `SatakeTheory.MainEquivalence.exists_loopKernel`: kernels on the orbits of all cocharacters.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry InfinityCat LanglandsStatement SSet
open ClassicalLanglands LanglandsTheory LanglandsSpectral MonoidalCategory CartesianMonoidalCategory
open LanglandsTheory.Hecke
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow SatakeTheory.OneLabel
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

/-- The canonical bundle of a smooth projective curve has a square root. -/
theorem nonempty_canonicalSquareRoot {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] :
    Nonempty (CanonicalSquareRoot X.hom) := by
  have := CurveBridge.isIntegral X.hom
  obtain ⟨L, h, ⟨i⟩⟩ := CurveBridge.exists_canonicalRoot X.hom
  exact ⟨⟨⟨_, StatementNotions.isInvertible_of_rank_one h⟩, i⟩⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Algebra.FinitePresentation k H] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

variable (η L S) in
/-- A crystal `J` on the lattices of level `N` is **the kernel** of the Hecke functors of `V` under
`S`: at each chart the value of such a functor at a half-twisted crystal `F` is, up to a line, the
direct image of a crystal that is given by `J` and `F` along loops. -/
structure IsLoopKernel (V : FDComod.{u, u} k Hd) {ρ : MatrixRealisation k H} {N : ℕ}
    (J : SchemeCrystals (ρ.latticeAmbient N k)) : Prop where
  exists_values {c : SheafClasses BG} : IsRepresentationClass η (degreeZero V) c →
    ∀ {O : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌},
      sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c →
    ∀ {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
      {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
        (automorphicFamily.proj k H X) S} {hl : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
      {v : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
        (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
          halfTwistedProd L (pointsStack X (Labels.{u} 0))},
      IsColourValue hS hl v →
    ∀ {F : StableHomotopy (isStableCategory_halfTwisted L)} {A : Type u} [CommRing A] [Algebra k A]
      (α : A →ₐ[k] End ((ofHalfTwisted L).obj F)) (β : A →ₐ[k] End ((valuesAlong v O).obj F)),
      (∀ (a : A) (f : F ⟶ F), (ofHalfTwisted L).map f = α a → β a = (valuesAlong v O).map f) →
    ∀ (Q : SquareRootPoint L) [Algebra.Smooth k Q.point.algebra]
      (x : testScheme Q.point.algebra ⟶ X) {U : X.left.Opens} {s : Γ(X.left, U)}
      (hU : IsAffineOpen U) (hs : IsCoordinate X.hom s) (hx : ⊤ ≤ x.left ⁻¹ᵁ U)
      (σ : PointSection Q.point x),
    ∃ (M : SchemeCrystals (testScheme Q.point.algebra)) (β' : A →ₐ[k] End M)
      (E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme Q.point.algebra)) (γ : A →ₐ[k] End E)
      (ε : E ⟶ (schemeInverse (snd _ _)).obj M),
      IsMultipleBy (ObjectProperty.ι fun N => IsUnit (toSkeleton N))
        (fun r => (toSheafColours _).map (β' r))
        (fun r => (toSheafColours _).map ((chartRestriction (rootWithPoint Q x)).map (β r))) ∧
      (schemeInverse (snd _ _)).IsUniversalArrowTo ε ∧
      (∀ r, (γ r : E ⟶ E) ≫ ε = ε ≫ (schemeInverse (snd _ _)).map (β' r : M ⟶ M)) ∧
      vanishesOff _ (loopClosed (testScheme Q.point.algebra) ρ N) E ∧
      HasLoopValues σ hU hs hx J γ α

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory

variable [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)

include hG hGd hdual hη hS

/-- **The kernel of an irreducible representation** of highest weight `μ`, on the lattices of a high
level: it lives on the Schubert variety of `μ` and is invertible on the open orbit. -/
theorem exists_isLoopKernel : ∃ ρ : MatrixRealisation k H, ∀ {V : FDComod.{u, u} k Hd} [Simple V]
    {μ : Module.Dual ℤ Λ}, Pd.IsHighestWeight V μ → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ J : SchemeCrystals (ρ.latticeAmbient N k), (∀ {l : Λ →+ ℤ}, P.toBorelTorus.arcOrbit l =
        P.toBorelTorus.arcOrbit μ.toAddMonoidHom → IsOrbitCrystal P.toBorelTorus l J) ∧
          IsLoopKernel η L S V J := by
  have : Algebra.Smooth k H := hG.1
  have (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Y.obj) := HasDerivedCategory.standard _
  obtain ⟨θ⟩ := nonempty_canonicalSquareRoot X
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨F₀⟩ := nonempty_adjointForm hG
  obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, -⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  have hL := (leftFibrations_chains (X := X) hG).1
  obtain ⟨ρ, hρ, J, hJ, hJ'⟩ := exists_constantKernel hG 𝒜 F₀ hL hGd hE hloc hpull hEc hE₀ hext
    hdual hη
  refine ⟨ρ, fun {V} hV μ hμ => ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_isOrbitCrystal (P := P.toBorelTorus) hG hE hloc hpull hE₀ hρ
    (isDominant_of_isHighestWeight hG hGd hdual hμ)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hb, I, hI, hO⟩ := hN₀ N hN
  refine ⟨_, hO, ⟨?_⟩⟩
  intro c hc O hO' χ hχ hS' hl' v hv F A _ _ α β hαβ Q _ x U s hU hs hx σ
  obtain ⟨v₀, hv₀, h₀⟩ := Tori.exists_colourSection
    ((fibreMap S hS'.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O))
  obtain ⟨m, hm, h⟩ := hJ' S hS V hV
  have hw := hJ hV hμ hU hs
  obtain ⟨i⟩ := hw.nonempty_iso hI
  exact exists_hasLoopValues hL hG hv O hv₀ h₀ α β hαβ P.toBorelTorus hρ 𝒜 F₀ _ hU hs i
    (hw.mem_zeroCrystals hb) (RK1.isUnit_sheafClass hm).unit
    (h _ (isGivenByRepresentation_ofComodule hc hO') v₀ hv₀ h₀) Q inferInstance x hx σ

/-- **The kernel of a Hecke functor.**  For each cocharacter `l` there are a representation `V ≠ 0`
and a crystal `J` on the lattices, which lives on the Schubert variety of `-l` and is invertible on
its open orbit.  At each chart the value of the Hecke functor of `V` at `F` is, up to a line, the
direct image of a crystal that is given by `J` and `F` along loops. -/
theorem exists_loopKernel : ∃ ρ : MatrixRealisation k H, ∀ l : Λ →+ ℤ,
    ∃ (V : FDComod.{u, u} k Hd) (N₀ : ℕ), Nontrivial V ∧
      ∀ N ≥ N₀, ∃ J : SchemeCrystals (ρ.latticeAmbient N k),
        IsOrbitCrystal P.toBorelTorus (-l) J ∧
  ∀ {c : SheafClasses BG}, IsRepresentationClass η (degreeZero V) c →
    ∀ {O : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌},
      sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c →
    ∀ {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
      {hS' : PreservesValuesAndColimits (representationFamily.proj X BG)
        (automorphicFamily.proj k H X) S} {hl' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
      {v : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
        (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
          halfTwistedProd L (pointsStack X (Labels.{u} 0))},
      IsColourValue hS' hl' v →
    ∀ {F : StableHomotopy (isStableCategory_halfTwisted L)} {A : Type u} [CommRing A] [Algebra k A]
      (α : A →ₐ[k] End ((ofHalfTwisted L).obj F)) (β : A →ₐ[k] End ((valuesAlong v O).obj F)),
      (∀ (a : A) (f : F ⟶ F), (ofHalfTwisted L).map f = α a → β a = (valuesAlong v O).map f) →
    ∀ (Q : SquareRootPoint L) [Algebra.Smooth k Q.point.algebra]
      (x : testScheme Q.point.algebra ⟶ X) {V : X.left.Opens} {s : Γ(X.left, V)}
      (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s) (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
      (σ : PointSection Q.point x),
    ∃ (M : SchemeCrystals (testScheme Q.point.algebra)) (β' : A →ₐ[k] End M)
      (E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme Q.point.algebra)) (γ : A →ₐ[k] End E)
      (ε : E ⟶ (schemeInverse (snd _ _)).obj M),
      IsMultipleBy (ObjectProperty.ι fun N => IsUnit (toSkeleton N))
        (fun r => (toSheafColours _).map (β' r))
        (fun r => (toSheafColours _).map ((chartRestriction (rootWithPoint Q x)).map (β r))) ∧
      (schemeInverse (snd _ _)).IsUniversalArrowTo ε ∧
      (∀ r, (γ r : E ⟶ E) ≫ ε = ε ≫ (schemeInverse (snd _ _)).map (β' r : M ⟶ M)) ∧
      vanishesOff _ (loopClosed (testScheme Q.point.algebra) ρ N) E ∧
      HasLoopValues σ hV hs hx J γ α := by
  obtain ⟨ρ, h⟩ := exists_isLoopKernel (L := L) hG hGd hdual hη hS
  refine ⟨ρ, fun l => ?_⟩
  obtain ⟨μ, ⟨hμ, hl⟩, -⟩ := HopfAlgebra.BorelTorus.existsUnique_mem_arcOrbit P.toBorelTorus hG
    (P.toBorelTorus.grassmannianPoint (-l))
  obtain ⟨V, hV, hV'⟩ := exists_simple_isHighestWeight_of_isDominant hG hGd hdual
    (l := μ.toIntLinearMap) hμ
  obtain ⟨N₀, h⟩ := h hV'
  refine ⟨V, N₀, nontrivial_of_simple V, fun N hN => ?_⟩
  obtain ⟨J, hJ, ⟨hJ'⟩⟩ := h N hN
  exact ⟨J, hJ (LanglandsSatake.arcOrbit_eq_of_mem P.toBorelTorus hl), @hJ'⟩

end SatakeTheory.MainEquivalence

end
