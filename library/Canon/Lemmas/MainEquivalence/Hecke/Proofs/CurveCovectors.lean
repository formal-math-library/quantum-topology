import Canon.Lemmas.MainEquivalence.Covectors.Proofs.PointMotions
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopKernel
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.TranslationCovectors
import Canon.Lemmas.MainEquivalence.Hecke.UniformiserGerms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PointFibre

/-!
# Covectors of the values of representations along a curve

A representation of the dual group takes a half-twisted crystal on the stack of bundles to a crystal
on bundles with a point of the curve. A covector of the crystal at a bundle changed by a loop gives
one of this value, and its number on the motion of the point is that of the velocity of the loop.

## Main result

* `SatakeTheory.MainEquivalence.exists_isCharacteristic_valuesAlong`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.ClassicalPrestack
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  LanglandsSpectral MonoidalCategory CartesianMonoidalCategory SatakeTheory.CoarseFunctor
  SatakeTheory.OneLabel Opposite HopfAlgebra LaurentSeries
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.SmoothCrystalsLight (openPoint)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base}
  (hD : D.torus = P.torus)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (hb : P.HasBasedRootDatum D.P b)
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {A : Type u} [CommRing A] [Algebra k A]
  [IsNoetherianRing A] {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] {χ : A →ₐ[k] K}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k K)))}
  {χL : RatioFamily.{u, u + 1} L} {hχL : IsDetRatio χL}
  {hS' : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hl' : leftFibrations (nerveMap (HeckeChain.toBase χL hχL))}
  {v : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hv : IsColourValue hS' hl' v) {l : Λ →+ ℤ} (hl : b.IsDominantCoweight l)

include hG hGd hdual hη hS hD hev hb hv hl

/-- **Covectors of the values of representations along a curve.** If a translation `t ^ l` changes a
bundle with a covector `ξ` into one with a covector of a half-twisted crystal, and no other loop in
the closure of its orbit does so with the same value of `ξ` on its velocity, then this value is zero
as soon as the crystal of a representation does not vary along the curve. -/
theorem exists_isCharacteristic_valuesAlong (r : DiscFrame ht ⟨.of k K, T⟩)
    {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))}
    (h : D.power l ∈ modifyingLoopsFor α χ r ξ)
    (h' : ∀ g ∈ modifyingLoopsFor α χ r ξ, g ∈ D.boundedLoops b l →
      loopForm r ξ (velocity (derivationT k K) g) =
        loopForm r ξ (velocity (derivationT k K) (D.power l)) →
          (D.power l)⁻¹ * g ∈ (ArcGroup.toLoopGroup k H K).range) :
    ∃ (V : FDComod.{u, u} k Hd) (c : SheafClasses BG), Nontrivial V ∧
      IsRepresentationClass η (degreeZero V) c ∧
      ∀ {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌},
        sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c →
        ∀ β : A →ₐ[k] End ((valuesAlong v O).obj N),
          (∀ (a : A) (f : N ⟶ N), (ofHalfTwisted L).map f = α a → β a = (valuesAlong v O).map f) →
          ∃ (z : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj)
            (_ : IsDomain (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj z))
            (χ' : A →ₐ[k] ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj z)
            (ζ : ClassicalPrestack.Covector z) (z' : _) (g : z' ⟶ z)
            (D' : tangentVectors
              (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.map g).hom)
            (w : (squareRootGerbe L).obj) (m : w ⟶ z'.fst),
            Joint.IsCharacteristic β χ' ζ ∧
              D'.1 ∘ₗ ((squareRootGerbe L).p.map m).hom.toLinearMap = 0 ∧
                (ζ.toFun g D' = 0 →
                  loopForm r ξ (velocity (derivationT k K) (D.power l)) = 0) := by
  have : Algebra.FinitePresentation k H := hG.1.finitePresentation
  obtain ⟨ρ, hker⟩ := exists_loopKernel hG hGd hdual hη hS
  obtain ⟨V, N₀, hV, hker⟩ := hker l
  obtain ⟨c, hc, -, -⟩ := exists_isRepresentationClass hη
  refine ⟨V, c (degreeZero V), hV, hc _, fun {O} hO β hβ => ?_⟩
  obtain ⟨U, hxU, s, hU, hs, hst⟩ := exists_isCoordinate_germ ht
  have hK : IsField (CommAlgCat.of k K) := Field.toIsField K
  obtain ⟨w₀, hw₀⟩ := exists_squareRootPoint_of_isField L
    (b := (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))) hK
  obtain ⟨_, M₀, hM₀, sq, hsq⟩ := w₀
  obtain rfl := hw₀
  let w₀ : SquareRootPoint L := ⟨⟨.of k K, T⟩, M₀, hM₀, sq, hsq⟩
  let x₀ : testScheme (.of k K) ⟶ X := toUnit _ ≫ x
  have hx₀ : ⊤ ≤ x₀.left ⁻¹ᵁ U := fun _ _ => top_le_preimage hxU trivial
  obtain ⟨N₁, hN₁⟩ := OneLabel.exists_hasLevel ρ (D.power l : LoopGroup k H K)
  obtain ⟨J, hJ, hker⟩ := hker (max N₀ N₁) (le_max_left _ _)
  have hm : 2 * max N₀ N₁ + 1 ≠ 0 := Nat.succ_ne_zero _
  have hchart := exists_movingChart hU hs hG hm (w₀ := w₀) (K := K) (Iso.refl _) (x := x₀) hx₀
  obtain ⟨Q, n, η', σ, hn, hsm, hQ, hσ⟩ := hchart
  have key := hker (hc _) hO hv α β hβ Q (pointUnder (openPoint hU) (Under.mk η')) hU hs
    (fun _ _ => le_preimage_openPoint hU trivial) σ
  obtain ⟨M, β', E, γ, ε, hM, hε, hγ, hE, hval⟩ := key
  have : IsDomain (CommAlgCat.of k K) := hK.isDomain
  have key := exists_schemeCovector_of_power hG hD hev hb hl hU hs hst hn hσ
    (Nat.lt_succ_self _) hJ (hN₁ _ (le_max_right _ _)) hε hγ hE hval r h h'
  obtain ⟨θ, φ, hφ, hθ, hθ'⟩ := key
  exact exists_covector_motion hU hs hK hn hQ hM hφ hθ hθ'

end SatakeTheory.MainEquivalence

end
