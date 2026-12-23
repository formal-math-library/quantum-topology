import Canon.Lemmas.FurtherTheory.InfinityCat.IndOfCompactObjects
import Canon.Lemmas.LanglandsTheory.Main.Proofs.Assembly

/-!
# The geometric Langlands equivalence from its values on compact objects

Half-twisted crystals, when compactly generated, are the Ind-completion of their compact objects.
So a coarse Langlands functor that restricts to an equivalence from the compact objects to the
coherent sheaves with nilpotent singular support lifts to an equivalence with ind-coherent sheaves.
This is the form in which the equivalence is left to prove: no Ind-completion occurs in it.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.6.

## Main results

* `SatakeTheory.exists_isEquivalence_lift_of_compactObjects`
* `SatakeTheory.exists_langlandsEquivalence_of_compactObjects`
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  LanglandsStatement LanglandsTheory ClassicalLanglands
open scoped Cardinal

namespace SatakeTheory

/-- A functor out of a compactly generated infinity-category that preserves filtered colimits and
restricts to an equivalence from the compact objects to a full subcategory `C` lifts to an
equivalence with any Ind-completion of `C`. -/
theorem exists_isEquivalence_lift_of_compactObjects {D X I : SSet.{w + 1}}
    (hD : InfinityCat.IsCompactlyGenerated.{w} D) [Quasicategory X]
    (hX : HasFilteredColimits.{w} X) {C : X.Subcomplex} {j : (C : SSet.{w + 1}) ⟶ I}
    (hj : IsIndCompletion.{w} j) {J : SSet.{w + 1}} [∀ n, Small.{w} (J.obj n)]
    {φ : J ⟶ (C : SSet.{w + 1})} (hφ : InfinityCat.IsEquivalence φ) {Ψ : I ⟶ X}
    (hΨ : InfinityCat.PreservesFilteredColimits.{w} Ψ)
    (hjΨ : AreNaturallyEquivalent (j ≫ Ψ) C.ι) {c : D ⟶ X}
    (hc : InfinityCat.PreservesFilteredColimits.{w} c) {K : Set (D _⦋0⦌)}
    (hK : ∀ x, SSet.IsCardinalCompact.{w} ℵ₀ x ↔ x ∈ K)
    {f : (InfinityCat.fullSubcomplex D K : SSet.{w + 1}) ⟶ (C : SSet.{w + 1})}
    (hf : f ≫ C.ι = (InfinityCat.fullSubcomplex D K).ι ≫ c) (hfe : InfinityCat.IsEquivalence f) :
    ∃ E : D ⟶ I, InfinityCat.IsEquivalence E ∧ AreNaturallyEquivalent (E ≫ Ψ) c := by
  obtain ⟨hX', hY', g, h₁, h₂⟩ := id hfe
  have hg : InfinityCat.IsEquivalence g := ⟨hY', hX', f, h₂.symm, h₁.symm⟩
  obtain ⟨E, hE, h⟩ := exists_isEquivalence_comp_extension (hφ.comp hg) (hD.isIndCompletion hK)
    (hj.equivalence_comp hfe) hX hc hΨ (by
      have := (hjΨ.comp_left f).symm
      rwa [hf, ← Category.assoc] at this)
  exact ⟨E, hE, h.symm⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u}
  [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- **The equivalence from compact objects.**  Let half-twisted crystals be compactly generated and
let `c` be a colimit-preserving Langlands functor to quasi-coherent sheaves that restricts to an
equivalence from the compact objects to the coherent sheaves with support in `N`.  Then there is an
equivalence with an Ind-completion of these that is a Langlands functor over quasi-coherent
sheaves. -/
theorem exists_langlandsEquivalence_of_compactObjects
    (hY : Prestack.IsArtinStack (localSystems X BG))
    (hl : Prestack.IsLocallyAlmostOfFiniteType (localSystems X BG))
    (N : Prestack.SupportCondition (localSystems X BG))
    (hQ : (fibre (spectralFamily.proj X BG) moduleVertex : SSet.{u + 1}).Quasicategory)
    (hD : InfinityCat.IsCompactlyGenerated.{u} (halfTwisted L : SSet.{u + 1}))
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c) (hcL : HasLanglandsLaws η S coeff c)
    {K : Set ((halfTwisted L : SSet.{u + 1}) _⦋0⦌)}
    (hK : ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ x ∈ K)
    {f : (InfinityCat.fullSubcomplex (halfTwisted L : SSet.{u + 1}) K : SSet.{u + 1}) ⟶
      (Prestack.supportedCoherent (localSystems X BG) N : SSet.{u + 1})}
    (hf : f ≫ (Prestack.supportedCoherent (localSystems X BG) N).ι =
      (InfinityCat.fullSubcomplex (halfTwisted L : SSet.{u + 1}) K).ι ≫ c)
    (hfe : InfinityCat.IsEquivalence f) :
    ∃ (I : SSet.{u + 1})
      (j : (Prestack.supportedCoherent (localSystems X BG) N : SSet.{u + 1}) ⟶ I)
      (Ψ : I ⟶ Prestack.QCoh (localSystems X BG)) (E : (halfTwisted L : SSet.{u + 1}) ⟶ I),
      IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
        AreEquivalentFunctors (j ≫ Ψ)
          (Prestack.supportedCoherent (localSystems X BG) N).ι ∧
        InfinityCat.IsEquivalence E ∧ HasLanglandsLaws η S coeff (E ≫ Ψ :) := by
  obtain ⟨I, j, Ψ, hj, hΨ, h⟩ := exists_indCompletion_supportedCoherent hY hl N
  obtain ⟨hs, ι, g, hg⟩ := exists_small_representatives hY N
  obtain ⟨J, _, φ, hφ⟩ := Prestack.exists_small_model_supportedCoherent g hg hs
  have := Prestack.quasicategory_qcoh (localSystems X BG)
  have : Quasicategory (Prestack.supportedCoherent (localSystems X BG) N : SSet.{u + 1}) := hj.fst
  have hco : SSet.IsCocomplete.{u} (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) :=
    Prestack.isCocomplete_qcoh _
  obtain ⟨E, hE, hEΨ⟩ := exists_isEquivalence_lift_of_compactObjects hD
    (fun K hK _ p => hco K hK p) hj hφ (fun K hK p c _ hc' => hΨ K hK p c hc')
    (CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv h)
    (fun K hK p c' _ hc' => hc K hK p c' hc') hK hf hfe
  exact ⟨I, j, Ψ, E, hj, hΨ, h, hE, hasLanglandsLaws_congr hcL hEΨ.symm⟩

end SatakeTheory

end
