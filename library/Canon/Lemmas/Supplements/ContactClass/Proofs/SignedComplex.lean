/-
Lemmas only: the cobordism class of a contact structure exists.
-/
import Canon.HeegaardFloer.ContactClass.Cobordism
import Canon.Lemmas.FloerTheory.TriangleEdges.Reduction
import Canon.Lemmas.FurtherNotions.ContactClass.UniqueClass
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.PlusSquare

/-!
# The cobordism class exists

Both diagrams of a turned two-handle are admissible.  So at a generic path the signed counts of the
first reduce to the counts modulo two, and the signed differential of its plus complex squares to
zero.  Hence the canonical class modulo two is unique, and so is its image under the map of the
two-handle (Ozsváth and Szabó, *Heegaard Floer homology and contact structures*, Section 1).

## Main results

* `Supplements.ContactClass.isSignedComplex_of_turnedTwoHandle`: the signed counts give a complex.
* `Supplements.ContactClass.isCobordismClass_of_isMap`: the image is the cobordism class.
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold3 HeegaardFloer FloerAnalysis
open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace Supplements.ContactClass

section Triple

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  (σ : TurnedTwoHandleTriple h D₀ J₀ D J)

include σ in
/-- **The signed counts of a turned two-handle give a complex** at a generic path. -/
theorem isSignedComplex_of_turnedTwoHandle (hJ₀ : J₀ ∈ GenericPaths D₀) (or₀ : D₀.Orientations)
    (k : Manifold.VectorFieldClass (𝓡 3) X₀.carrier) :
    FurtherNotions.ContactClass.IsSignedComplex or₀ J₀ (D₀.spinGenerators k) := by
  by_cases hd : 0 < D₀.genus + 1 - 1
  · have hJ := FloerTheory.GenericPaths.isRegular_of_mem hd hJ₀
    have hanti := FlavourLevels.hasDomainAntichain_of_isAdmissible (D := pointed D₀ hd)
      ((congrArg (IsAdmissibleDiagram univ D₀.lower D₀.upper) range_const).mpr
        (FloerTheory.ContactClass.isAdmissibleDiagram_of_turnedTwoHandle σ).1) (D₀.spinGenerators k)
    exact ⟨FloerTheory.ContactClass.countsReduce_of_isRegular hJ hanti or₀,
      FurtherProofs.ContactClass.levelDifferential_plus_comp_self_of_antichain hJ hanti or₀⟩
  · have h0 : FurtherProofs.ContactClass.signedCoefficients or₀ J₀ (D₀.spinGenerators k) = 0 :=
      funext fun x => funext fun y => funext fun n =>
        (ContactCurves.CobordismReduction.count_eq_zero_of_genus (by omega) x.1 y.1 n).1
    have h1 : levelDifferential (FurtherProofs.ContactClass.signedCoefficients or₀ J₀
        (D₀.spinGenerators k)) Flavour.plus.levels = 0 := by
      rw [h0]
      exact Finsupp.lhom_ext fun p r => by simp [levelDifferential]
    exact ⟨ContactCurves.CobordismReduction.countsReduce_of_genus (by omega),
      (congrArg (· ∘ₗ _) h1).trans (LinearMap.zero_comp _)⟩

/-- The map of a turned two-handle is unique. -/
theorem eq_of_isMap {G₀ : Set D₀.Generator} {G : Set D.Generator}
    {m m' : D₀.homology J₀ Flavour.hat G₀ →ₗ[(ZMod 2)[X]] D.homology J Flavour.hat G}
    (hm : σ.IsMap G₀ G m) (hm' : σ.IsMap G₀ G m') : m = m' := by
  have hd := D₀.isDiagram.complexStructure
  have : CompactSpace D₀.Surface := ((hd.isHeegaardSplitting.isOfType_inter.of_homeomorph
    ((hd.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hd.range_eq)).symm))).compactSpace
  obtain ⟨J₂, ⟨⟨θ, hθ⟩, h₁⟩, -, h₂⟩ :=
    (HoldsForGenericPath.and_of_compactSpace hm hm').exists_path
  obtain ⟨L, hL₁, hL₂, -⟩ := σ.exists_isNearlySymmetric
  obtain ⟨F, hF, hF'⟩ :=
    FloerTheory.TriangleEdges.exists_family_and ⟨L, hL₁⟩ ⟨L, hL₂⟩ (h₁ θ hθ) (h₂ θ hθ)
  exact hF.unique hF'

end Triple

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ}
  {S : BindingSurgery X K π} {D₀ : AnalyticDiagram (-S.result.orientation)}
  {J₀ : D₀.StructurePath} {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- **The cobordism class exists** at generic paths, where the plus groups of the fibred manifold are
infinite cyclic: the map of the triple carries the reduction of a homogeneous class over a generator
to it. -/
theorem isCobordismClass_of_isMap
    {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsSupportingOpenBook X.orientation α K π)
    {σ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ D J} (hJ₀ : J₀ ∈ GenericPaths D₀)
    (hJ : J ∈ GenericPaths D) (hS : IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1})
    (i : ∀ or, D₀.integralHomology or J₀ Flavour.plus (D₀.spinGenerators S.canonicalClass) ≃+ ℤ)
    {or₀ : D₀.Orientations} {a g m}
    (ha : D₀.IsHomogeneousGenerator or₀ J₀ (D₀.spinGenerators S.canonicalClass) a)
    (hg : IsModTwoReduction a g) (hm : σ.IsMap (D₀.spinGenerators S.canonicalClass) univ m) :
    IsCobordismClass α σ or₀ (m g) := by
  refine ⟨hα, hJ₀, hJ, hS, ⟨a, g, m, ha, hg, m, hm, rfl⟩, ?_⟩
  rintro or a' g' _ ha' hg' ⟨m', hm', rfl⟩
  rw [eq_of_isMap σ hm' hm, FurtherNotions.ContactClass.eq_of_isHomogeneousGenerator_of_equiv
    (isSignedComplex_of_turnedTwoHandle σ hJ₀ or _)
    (isSignedComplex_of_turnedTwoHandle σ hJ₀ or₀ _) (i or) (i or₀) ha' ha hg' hg]

end Supplements.ContactClass

end
