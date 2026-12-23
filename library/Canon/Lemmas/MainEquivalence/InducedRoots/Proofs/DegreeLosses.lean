import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FactoredValues
import Canon.Lemmas.MainEquivalence.HighestParts.Exactness
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.DualPartSheaves
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.DegreeKernels
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SheafDegrees
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LinearActionKernels

/-!
# Degrees of the kernels of representations and of their highest parts

Let `M` be a Levi subgroup of a reductive group `G`.  A representation of the dual group of `G` with
a degree has a highest part, a representation of the dual group of `M`.  The kernels of the highest
part live on the chains of bundles of `M` that lose the degree, and those of the representation have
poles of at most this order.

## Main results

* `MainEquivalence.exists_values_iso`: the dual values of irreducible representations.
* `MainEquivalence.hasLosses_highestPart`: the kernels of highest parts.
* `MainEquivalence.hasSheafPoles_factoredValues`: the kernels of representations with a degree.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry Opposite InfinityCat
  MonoidalCategory LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory TensorCat
  FDComod SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor ClassicalLanglands
open DerivedGeometry.Prestack (toPoint point)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue)

namespace MainEquivalence

attribute [local instance] additiveColours

variable {k H H' Λ A A' Q : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [ConnectedSpace (PrimeSpectrum A)] [CommRing A'] [HopfAlgebra k A'] [CommRing Q] [HopfAlgebra k Q]
  {P : Pinning k H Λ} {P' : Pinning k H' Λ}
  -- the dual groups
  (hA : IsReductive k A) {T : BorelTorus k A (Module.Dual ℤ Λ)} {Pd : Pinning k A (Module.Dual ℤ Λ)}
  {Pd' : Pinning k A' (Module.Dual ℤ Λ)} {l : Module.Dual ℤ Λ →+ ℤ} (hl : T.IsDominant l)
  {π : A →ₐc[k] Q} {ι : Q →ₐc[k] A'} {ρ : A' →ₐc[k] Q} {ζ : A' →ₐc[k] AddMonoidAlgebra k ℤ}
  (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))
  (hT : Pd'.torus.comp (ι.comp π) = T.torus)
  (hpos : Pd'.positiveRoots = {α ∈ T.positiveRoots | l α = 0}) (hPd : Pd.torus = T.torus)
  (hPdl : Pd.IsDominant (-l)) (hPd' : Pd'.positiveRoots ⊆ Pd.positiveRoots)
  (hlρ : ∀ ν : Module.Dual ℤ Λ, ν (P.twoRho - P'.twoRho) = -l ν)
  -- the dual sheaves
  {BG BM : Prestack k} {η : classifyingPoints k A ⟶ BG.obj} {η' : classifyingPoints k A' ⟶ BM.obj}
  {G : _} (hR : IsRealisation η G) {G' : _} (hR' : IsRealisation η' G')
  {V : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BG}
  (hV : AreDual (((levelRepresentations _).ι ⋙ corestrict (graphHom (.id k A) 1).toCoalgHom) ⋙
    hR.sheaves) V)
  {V' : (FDComod.{u, u} k A')ᵒᵖ ⥤ sheafColours BM} (hV' : AreDual hR'.sheaves V')

include hA hl hD hT hpos hPd hPdl hPd' hlρ hV hV'

/-- **The dual values of an irreducible representation** and of its highest part are those of
irreducible representations with at most its degree. -/
theorem exists_values_iso {w : ℕ} (U : (ofDegreeProperty (boundedRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)) w).FullSubcategory)
    (hU : Simple U.obj) :
    (∃ (V₀ : FDComod.{u, u} k A) (ν : Module.Dual ℤ Λ), Simple V₀ ∧ Pd.IsHighestWeight V₀ ν ∧
      ν (P.twoRho - P'.twoRho) ≤ w ∧
      Nonempty (V.obj (op ((degreeInclusion _ w ⋙ ofBounded _).obj U)) ≅ hR.sheaves.obj V₀)) ∧
    ∃ (V₀ : FDComod.{u, u} k A') (ν : Module.Dual ℤ Λ),
      Nonempty ((D.functor.op ⋙ V').obj (op ((degreeInclusion _ w ⋙ ofBounded _).obj U)) ≅
        hR'.sheaves.obj V₀) ∧
      (ν (P.twoRho - P'.twoRho) = w ∧ Simple V₀ ∧ Pd'.IsHighestWeight V₀ ν ∨ Subsingleton V₀) := by
  obtain ⟨V₀, V₀', ν, h₁, h₂, h₃, h₄, h⟩ := exists_dualValues_iso hA hl hD D hT hpos hPd hPdl hPd'
    hR hR' hV (hV'.precomp D.functor) U hU
  exact ⟨⟨V₀, ν, h₁, h₂, (hlρ ν).trans_le (h.elim (·.1.le) (·.1.le)), h₃⟩, V₀', ν, h₄,
    h.imp (fun h => ⟨(hlρ ν).trans h.1, h.2⟩) (·.2)⟩

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (q : (boundedRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategory)

/-- **The kernels of highest parts** live on the chains that lose the degree. -/
theorem hasLosses_highestPart [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
    [ConnectedSpace (PrimeSpectrum A')] (hH' : IsReductive k H') (hA' : IsReductive k A')
    (hdual' : P'.IsDual Pd') (hη' : IsClassifyingStack k A' η')
    {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
    (hS' : IsSatakeMap P'.toBorelTorus Pd'.toBorelTorus η' S')
    {L' : StackLine (bunStack X (hopfGroup k H'))} {χ' : RatioFamily.{u, u + 1} L'}
    {hχ' : IsDetRatio χ'} {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
    (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase k H' X)))
    {W : FDComod.{u, u} k H'} (hW : Module.finrank k W = 1)
    (hW' : weightSpace P'.torus W (P.twoRho - P'.twoRho) = ⊤) :
    HasLosses hG' hS'.1.choose ((V' ⋙ colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0))).obj
      (op ((ofBounded _ ⋙ D.functor).obj q))) W q.obj.1.as := by
  intro s e 𝒦' h𝒦' x hx hf
  have := h𝒦'.additive hH' hS'.1
  have : IsLocallyFinite k (FDComod.{u, u} k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have : IsSemisimple (FDComod.{u, u} k A) := hA.isSemisimple_comod
  have : Algebra.Smooth k A' := hA'.1
  have := hR'.additive_sheaves
  have : MonoidalPreadditive (sheafColours BM) := monoidalPreadditive_colours _
  have : V'.Additive := hV'.additive
  obtain ⟨⟨⟨w⟩, U⟩, hU⟩ := q
  by_contra hx'
  refine hf (vanishesAt_of_degree (V := D.functor.op ⋙ V') (w := w) hx (fun U hU => ?_) ⟨U, hU⟩)
  obtain h | h := losesDegree_or_isZero_of_degree hH' hA' hdual' hη' hW hW' hS' h𝒦' hL' hR'
    (V' := D.functor.op ⋙ V') (w := w) (fun U hU => (exists_values_iso hA hl hD D hT hpos hPd hPdl
      hPd' hlρ hR hR' hV hV' U hU).2) U hU
  · exact by_contra fun hf => hx' (h x hx hf)
  · exact vanishesAt_of_sum (n := 0) (N := nofun) hx nofun nofun (h.eq_of_src _ _) nofun

include D hR' in
/-- **The kernels of representations with a degree** have poles of at most this order. -/
theorem hasSheafPoles_factoredValues [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) (hdual : P.IsDual Pd)
    (hη : IsClassifyingStack k A η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
    {hχ : IsDetRatio χ} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    {J : Discrete ℕ ⥤ sheafColours (point k)} (hJ : ∀ n, ∃ E, Nonempty (E ⊗ J.obj n ≅ 𝟙_ _))
    (hJ' : ∀ (Y : Prestack k) (n : ℕ) (M N : Prestack.qcohHo.obj (op Y)),
      IsShift (Prestack.QCoh Y : SSet.{u + 1}) n M.as.as N.as.as →
        Nonempty ((toSheafColours Y).obj M ⊗ (colourPullback (toPoint Y)).obj (J.obj ⟨n⟩) ≅
          (toSheafColours Y).obj N)) :
    HasSheafPoles hG hS.1.choose ((LabelWord.factoredValues X (ofBounded _) (representationDegree _)
      V J).obj (op q)) P (P.twoRho - P'.twoRho) fun _ => q.obj.1.as := by
  intro s e 𝒦 h𝒦 W₀ hW₀ hξ m b Y hY hf v y hy
  have := h𝒦.additive hH hS.1
  have : IsLocallyFinite k (FDComod.{u, u} k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have : IsSemisimple (FDComod.{u, u} k A) := hA.isSemisimple_comod
  have : Algebra.Smooth k A := hA.1
  have := hR.additive_sheaves
  have : MonoidalPreadditive (sheafColours BG) := monoidalPreadditive_colours _
  have : V.Additive := hV.additive
  obtain ⟨⟨⟨w⟩, U⟩, hU⟩ := q
  exact hasKernelPoles_of_degree (w := w) hH hA hdual hη hL hS h𝒦 hR hξ b (fun U hU =>
    (exists_values_iso hA hl hD D hT hpos hPd hPdl hPd' hlρ hR hR' hV hV' U hU).1) ⟨U, hU⟩ hY
      (fun h => hf ((h𝒦.vanishesAt_withFactor_iff hH hS hJ hJ' w _).2 h)) hy

end MainEquivalence

end
