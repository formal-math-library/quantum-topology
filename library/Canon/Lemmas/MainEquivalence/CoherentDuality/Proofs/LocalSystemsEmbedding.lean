import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.Lemmas.MainEquivalence.CoherentDuality.Proofs.CoherentEmbedding
import Canon.Lemmas.MainEquivalence.CoherentDuality.Proofs.ZeroSection

/-!
# Coherent sheaves on the stack of local systems embed in compact ones

Every coherent sheaf `M ≥ 0` on the stack of local systems of a reductive group on a curve is part
of a distinguished triangle `M ⟶ B ⟶ M'` with `B` compact and `M' ≥ 0` coherent, such that maps out
of `B` to sheaves of low degrees are zero, with one bound for all `M`: local systems are the zero
locus of the polar part in a smooth stack of connections with poles.

## Main results

* `SatakeTheory.MainEquivalence.exists_embedding_of_mem_supportedCoherent`
-/

universe u

open CategoryTheory Pretriangulated Triangulated MonoidalCategory Simplicial Opposite SSet
  InfinityCat DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsSpectral.PoleChart LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open AlgebraicGeometry (Spec IsSmoothProjectiveCurve)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Coherent sheaves on the stack of local systems embed in compact ones**, with one bound for
maps out of the latter. -/
theorem exists_embedding_of_mem_supportedCoherent {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (hG : HopfAlgebra.IsReductive k H) {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η)
    {T : TStructure (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))}
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves (localSystems X BG)) : ∃ d : ℤ,
    ∀ M : StableHomotopy (isStableCategory_qcoh (localSystems X BG)),
      M.as.as ∈ (supportedCoherent (localSystems X BG) ⊤).obj (op ⦋0⦌) →
      T.ge 0 M → ∃ (B M' : StableHomotopy (isStableCategory_qcoh (localSystems X BG)))
        (f : M ⟶ B) (g : B ⟶ M') (δ : M' ⟶ M⟦(1 : ℤ)⟧), Triangle.mk f g δ ∈ distTriang _ ∧
          M'.as.as ∈ (supportedCoherent (localSystems X BG) ⊤).obj (op ⦋0⦌) ∧
          T.ge 0 M' ∧ factorsFiniteSums.{u} _ B ∧
          ∀ Q m, T.le m Q → m < -d → ∀ φ : B ⟶ Q, φ = 0 := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Algebra.Smooth k H := hG.1
  obtain ⟨P, hP, ι, u, h, ⟨hB, hBs⟩, ⟨hV, hVs, hq⟩, hY, hYs, hi, y, _, hy, -⟩ :=
    exists_polarModel (X := X) hG hη
  obtain ⟨hqs, v, hv⟩ := isQuasiSmoothStack_and_atlas_localSystems X hG BG η hη
  have hL := isPerfectArtinStack_localSystems (X := X) hG hη
  obtain ⟨t, ht, -⟩ := exists_tStructure_stableHomotopy (isStableCategory_qcoh (P.openPole BG u))
    (isTStructure_connectiveSheaves hY.1)
  obtain ⟨d, hd⟩ := exists_forall_hom_eq_zero_of_mem_dualisableClasses hY y hy fun E => ht E.as.as
  have hz := isAffineMorphism_openZero hq
  have := isLeftAdjoint_pullbackColourMap (hm := hm) hz
  have := isLeftAdjoint_pullbackColourMap (hm := hm) hi
  let adjz := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (P.openZero BG u))
  let adjF := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (toOpenPole h))
  have := isLeftAdjoint_pushforward hL hY adjF
  let adjG := CategoryTheory.Adjunction.ofIsLeftAdjoint
    (pullbackColourMap hm (toOpenPole h)).rightAdjoint
  obtain ⟨P₁, ⟨_⟩⟩ := exists_exactPairing_openZero hη hBs hV.1 hVs hz adjz
  obtain ⟨⟨P₀, ⟨_⟩⟩, hG'⟩ := exists_exactPairing_zeroLocus hB hV hz (P.openZero_openForget BG u)
    adjz (openRestrict_comm h) (isEquivalence_openToZeroLocus h (isEquivalence_toZeroLocus hη hP))
    adjF adjG (d := P₁)
  exact exists_embedding_of_isCoherent hqs hL hv hY hYs (fun E => ht E.as.as) hd hi adjF (P₀ := P₀)
    adjG hG' hT

end SatakeTheory.MainEquivalence

end
