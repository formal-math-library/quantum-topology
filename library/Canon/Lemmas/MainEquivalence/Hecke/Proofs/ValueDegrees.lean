import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SmoothFamilies
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.VanishingValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopKernel
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.OpenPartChanges
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PointedFamilies
import Canon.Lemmas.MainEquivalence.HighestParts.DualWeights
import Canon.Lemmas.MainEquivalence.Reducible.BorelDegree
import Canon.Lemmas.MainEquivalence.Truncation.FiniteTypePoints

/-!
# Hecke functors and the degrees of bundles

The value of a half-twisted crystal for a representation of the dual group at a bundle depends on
the crystal at the bundles whose degrees differ from that of the given one by weights of the
representation.

## Main results

* `SatakeTheory.MainEquivalence.VanishesAtChanges.isZero_chartRestriction`: charts and irreducible
  representations.
* `SatakeTheory.MainEquivalence.zeroOver_valuesAlong_of_vanishesAtChanges`: all representations.
* `SatakeTheory.MainEquivalence.zeroOver_valuesAlong`: the bundles of given degrees.
* `SatakeTheory.MainEquivalence.zeroOver_valuesAlong_of_isOpenPart`: open parts.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial DerivedGeometry LanglandsStatement SSet
  ClassicalLanglands LanglandsTheory LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor
  SatakeTheory.OneLabel
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)
open _root_.MainEquivalence (HasBorelDegree HasWeightsLE ofBorelDegree)
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

/-- Sheaves are zero if their products with invertible ones are. -/
theorem isZero_of_isUnit {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N M : sheafColours Y}
    (hN : IsUnit (toSkeleton N)) (h : IsZero (N ⊗ M)) : IsZero M := by
  obtain ⟨N', -, ⟨e⟩⟩ := (isUnit_toSkeleton_iff N).1 hN
  exact (Tori.isZero_tensor_sheafColours N' h).of_iso
    ((λ_ M).symm ≪≫ whiskerRightIso e.symm M ≪≫ α_ N' N M)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Algebra.FinitePresentation k H] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hS' : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S} {hl : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hb : IsColourValue hS' hl b)

include hG hGd hdual hη hS hb

/-- **The value for an irreducible representation** is zero at a chart with a section on the disc at
the point if the crystal vanishes at the bundles changed by loops there. -/
theorem VanishesAtChanges.isZero_chartRestriction {V : FDComod.{u, u} k Hd} [Simple V]
    {μ : Module.Dual ℤ Λ} (hμ : Pd.toBorelTorus.IsHighestWeight V μ) {v : SheafClasses BG}
    (hv : IsRepresentationClass η (degreeZero V) v)
    {O : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) v)
    {T : StableHomotopy (isStableCategory_halfTwisted L)} {Q : SquareRootPoint L}
    [Algebra.Smooth k Q.point.algebra] {x : testScheme Q.point.algebra ⟶ X} {U : X.left.Opens}
    {s : Γ(X.left, U)} {hU : IsAffineOpen U} {hs : IsCoordinate X.hom s} {hx : ⊤ ≤ x.left ⁻¹ᵁ U}
    {σ : PointSection Q.point x}
    (hT : VanishesAtChanges P.toBorelTorus μ.toAddMonoidHom σ hU hs hx T) :
    IsZero ((chartRestriction (rootWithPoint Q x)).obj ((valuesAlong b O).obj T)) := by
  obtain ⟨ρ, h⟩ := exists_isLoopKernel (L := L) hG hGd hdual hη hS
  obtain ⟨N₀, h⟩ := h hμ
  obtain ⟨N₁, hN₁⟩ := ρ.exists_isBounded (P.toBorelTorus.loopPoint μ.toAddMonoidHom)
  obtain ⟨J, hJ, hker⟩ := h (max N₀ N₁) (le_max_left _ _)
  obtain ⟨β, hβ⟩ := exists_valuesAction hG hb O (Algebra.ofId k (End ((ofHalfTwisted L).obj T)))
  obtain ⟨M, β', E, γ, ε, ⟨N, e, -⟩, hε, -, hE, hval⟩ :=
    hker.exists_values hv hO hb _ β hβ Q x hU hs hx σ
  have h₀ : IsZero E := hT.isZero_of_hasLoopValues hG
    (isDominant_of_isHighestWeight hG hGd hdual hμ) (hN₁.mono (le_max_right _ _))
    (hJ rfl).vanishesOff hE hval
  have (Y : Prestack k) : (toSheafColours Y).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor Y)
  exact IsZero.of_full_of_faithful_of_isZero (toSheafColours _) _ (isZero_of_isUnit N.2
    ((Tori.isZero_obj_of_isEquivalence (toSheafColours _)
      (isZero_of_isUniversalArrowTo (D := StableHomotopy (isStableCategory_qcoh
        ((Prestack.schemeDeRham k).obj (testScheme Q.point.algebra)))) hε h₀
          (isZero_zero _))).of_iso e.symm))

/-- **The value of a representation vanishes** at a class of bundles if the crystal vanishes at the
bundles changed by loops with the poles of the weights of the representation. -/
theorem zeroOver_valuesAlong_of_vanishesAtChanges {V : FDComod.{u, u} k Hd} {v : SheafClasses BG}
    (hv : IsRepresentationClass η (degreeZero V) v)
    {O : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) v)
    {U : ObjectProperty (bunStack X (hopfGroup k H)).obj}
    (hU : ∀ {a b : (bunStack X (hopfGroup k H)).obj}, (a ⟶ b) → U a → U b)
    (hU' : ∀ E : BunPoint X (hopfGroup k H), U E →
      ∃ E₀ : BunPoint X (hopfGroup k H), U E₀ ∧ Algebra.FiniteType k E₀.algebra ∧ Nonempty (E₀ ⟶ E))
    {T : StableHomotopy (isStableCategory_halfTwisted L)}
    (hT : ∀ {μ : Module.Dual ℤ Λ}, FDComod.weightSpace Pd.torus V μ ≠ ⊥ → ∀ {Q : SquareRootPoint L},
      U Q.point → ∀ {x : testScheme Q.point.algebra ⟶ X} (σ : PointSection Q.point x)
        {W : X.left.Opens} {s : Γ(X.left, W)} (hW : IsAffineOpen W) (hs : IsCoordinate X.hom s)
        (hx : ⊤ ≤ x.left ⁻¹ᵁ W), VanishesAtChanges P.toBorelTorus μ.toAddMonoidHom σ hW hs hx T) :
    ZeroOver ((prodFst (squareRootGerbe L) (pointsStack X (Labels.{u} 0))).obj ⁻¹'
      {y | U (SquareRootPoint.point y)}) ((valuesAlong b O).obj T) := by
  have hU₁ {a b : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj} (f : a ⟶ b) :
      U a.fst.point → U b.fst.point := hU f.fst.point
  refine zeroOver_valuesAlong_of_subrepresentations hG hGd hη hb (W := fun y => U y.fst.point) hU₁
    (fun {V'} _ i _ {c} hc {O} hO => ?_) hv hO
  refine zeroOver_of_smoothFamilies hU₁ (fun a ha ha' => ?_) fun a ha h h' => ?_
  · obtain ⟨E, hE, hE', ⟨g⟩⟩ := hU' _ ha
    obtain ⟨x, ⟨m⟩, hx⟩ := exists_finiteType_of_hom a ha' g hE'
    exact ⟨x, hU m hE, hx⟩
  have : Algebra.Smooth k a.fst.point.algebra := h
  have : IsDomain a.fst.point.algebra := h'
  obtain ⟨Q, x, m, σ, W, s, hQ, hQ', hm, hW, hs, hx⟩ := exists_pointSection_of_isDomain a
  obtain ⟨-, hhw, -⟩ := representationsOfReductiveGroups_proved k Hd (Module.Dual ℤ Λ) hGd
    Pd.toBorelTorus
  obtain ⟨-, ⟨μ, hμ, -⟩, -⟩ := hhw V' ‹_›
  have h₁ : FDComod.weightSpace Pd.torus V μ ≠ ⊥ := fun h => by
    obtain ⟨l, hl, hle⟩ := hμ
    obtain rfl : l = ⊥ := le_bot_iff.1 fun v hv => FDComod.injective_of_mono i
      ((h.le (SatakeCategory.map_mem_weightSpace Pd.torus i (hle hv))).trans (map_zero _).symm)
    exact zero_ne_one ((finrank_bot k V').symm.trans hl.1)
  exact ⟨_, m, hQ', hm, VanishesAtChanges.isZero_chartRestriction hG hGd hdual hη hS hb hμ hc hO
    (hT h₁ (Q := Q) (hU m.fst.point ha) σ hW hs hx)⟩

/-- **Hecke functors change Borel degrees by weights**: if a crystal vanishes at the bundles whose
degrees differ from those in `D` by weights of `V`, its value for `V` vanishes at those of the
degrees `D`. -/
theorem zeroOver_valuesAlong {V : FDComod.{u, u} k Hd} {v : SheafClasses BG}
    (hv : IsRepresentationClass η (degreeZero V) v)
    {O : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) v)
    {D D' : Set (Module.Dual ℤ Λ)}
    (hD : ∀ d ∈ D, ∀ d' : Module.Dual ℤ Λ, (∀ (l : Module.Dual ℤ Λ →+ ℤ) (w : ℤ),
      HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) w V.toComod →
        l d' ≤ l d + w) → d' ∈ D')
    {T : StableHomotopy (isStableCategory_halfTwisted L)}
    (hT : ZeroOver {y | ofBorelDegree P.toBorelTorus D' (SquareRootPoint.point y)}
      ((ofHalfTwisted L).obj T)) :
    ZeroOver ((prodFst (squareRootGerbe L) (pointsStack X (Labels.{u} 0))).obj ⁻¹'
      {y | ofBorelDegree P.toBorelTorus D (SquareRootPoint.point y)})
        ((valuesAlong b O).obj T) :=
  zeroOver_valuesAlong_of_vanishesAtChanges hG hGd hdual hη hS hb hv hO
    (fun f ⟨E₀, d, hd, h, h', ⟨g⟩⟩ => ⟨E₀, d, hd, h, h', ⟨g ≫ f⟩⟩)
    (fun _ ⟨E₀, d, hd, h, h', g⟩ => ⟨E₀, ⟨E₀, d, hd, h, h', ⟨𝟙 E₀⟩⟩, h, g⟩)
    fun h₁ _ ⟨_, d, hd, _, hE₀, ⟨g⟩⟩ _ _ _ _ _ _ _ =>
      vanishesAtChanges_of_hasBorelDegree hG (hE₀.of_hom hG g) (fun d' hd' => hD d hd d'
        fun _ _ hw => hdual.apply_le_of_hasWeightsLE hG hGd h₁ hd' hw) hT

/-- **Hecke functors and open parts**: the value of a representation vanishes over an open part `U`
if the crystal vanishes over an open part `U'` that contains the bundles whose degrees differ by
weights of the representation from that of some Borel reduction of a bundle in `U`. -/
theorem zeroOver_valuesAlong_of_isOpenPart {V : FDComod.{u, u} k Hd} {v : SheafClasses BG}
    (hv : IsRepresentationClass η (degreeZero V) v)
    {O : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) v)
    {U U' : ObjectProperty (bunStack X (hopfGroup k H)).obj}
    (hU : (bunStack X (hopfGroup k H)).IsOpenPart U)
    (hU' : (bunStack X (hopfGroup k H)).IsOpenPart U')
    (h : ∀ W : BunPoint X (hopfGroup k H), Function.Bijective (algebraMap k W.algebra) → U W →
      ∃ d : Module.Dual ℤ Λ, HasBorelDegree P.toBorelTorus W d.toAddMonoidHom ∧
        ofBorelDegree P.toBorelTorus {d' | ∀ (l : Module.Dual ℤ Λ →+ ℤ) (w : ℤ), HasWeightsLE
          ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) w V.toComod →
            l d' ≤ l d + w} ≤ U')
    {T : StableHomotopy (isStableCategory_halfTwisted L)}
    (hT : ZeroOver {y | U' (SquareRootPoint.point y)} ((ofHalfTwisted L).obj T)) :
    ZeroOver ((prodFst (squareRootGerbe L) (pointsStack X (Labels.{u} 0))).obj ⁻¹'
      {y | U (SquareRootPoint.point y)}) ((valuesAlong b O).obj T) := by
  refine zeroOver_valuesAlong_of_vanishesAtChanges hG hGd hdual hη hS hb hv hO
    (fun f h => hU.of_hom f h) (fun E hE => ?_) fun {μ} h₁ {Q} hQ _ σ _ _ hW hs hx =>
      vanishesAtChanges_of_isOpenPart hG hU hU' (fun W hW hW' => ?_) hQ hT
  · obtain ⟨E₀, φ, hE₀, -⟩ := BunG.exists_descend_bunStack X hG E
    exact hU.exists_finiteType (hx := hE₀) φ hE
  · obtain ⟨d, hd, hle⟩ := h W hW hW'
    exact ⟨d, hd, fun _ ⟨E, d', hd', hE⟩ => hle _ ⟨E, d', fun _ _ hw =>
      hdual.apply_le_of_hasWeightsLE hG hGd h₁ hd' hw, hE⟩⟩

end SatakeTheory.MainEquivalence

end
