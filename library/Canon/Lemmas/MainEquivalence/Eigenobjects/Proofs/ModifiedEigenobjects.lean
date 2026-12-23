import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.Copies
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.LargerFields

/-!
# Covectors of eigenobjects from bundles changed by a loop

Let a translation be the only loop in the closure of its orbit that changes a bundle with a covector
into one with a covector of an eigenobject. Then the covector belongs to the value of a
representation, so to the eigenobject itself.

## Main result

* `SatakeTheory.MainEquivalence.IsEigenobjectFor.isCovectorOf_of_modifyingLoops`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  MonoidalCategory CartesianMonoidalCategory SatakeTheory.CoarseFunctor HopfAlgebra Opposite
open DerivedGeometry.ClassicalPrestack (Covector)
open LanglandsTheory.RanTuples (Labels)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {v : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)} (hN : IsEigenobjectFor η v α)
  (hα : ∀ (E : BunPoint X (hopfGroup k H)) (_ : IsField E.algebra)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) E),
    IsCovectorOf α ξ → ∀ D, ξ.toFun (𝟙 E) D = 0)
  {ι Λ : Type u} [Finite ι] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base} {P : BorelTorus k H Λ} (hD : D.torus = P.torus)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) {p : testScheme (.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (PointFibre.ratPoint p))}
  {ht : IsUniformizerAt (PointFibre.ratPoint p) t}

include hG hN hα hD hev in
/-- **Covectors of eigenobjects from bundles changed by a loop.** -/
theorem IsEigenobjectFor.isCovectorOf_of_modifyingLoops {l : Λ →+ ℤ}
    (hl : ∀ {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {χ : K →ₐ[k] Ω}
      {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k Ω)))}
      (r : DiscFrame ht ⟨.of k Ω, T⟩)
      {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k Ω, T⟩ : BunPoint X (hopfGroup k H))},
      D.power l ∈ modifyingLoopsFor α χ r ξ →
      (∀ g ∈ modifyingLoopsFor α χ r ξ, g ∈ D.boundedLoops b l →
        (D.power l)⁻¹ * g ∈ (ArcGroup.toLoopGroup k H Ω).range) →
      ∃ (V : FDComod.{u, u} k Hd) (c : SheafClasses BG), Nontrivial V ∧
        IsRepresentationClass η (degreeZero V) c ∧
        ∀ {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌},
          sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c →
          ∀ β : K →ₐ[k] End ((ofHalfTwisted L).obj ((StableHomotopy.map
              (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
                (actionAtPoint v (fun _ => p) O)).obj N)),
            (∀ (a : K) (f : N ⟶ N), (ofHalfTwisted L).map f = α a → β a = (ofHalfTwisted L).map
              ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
                (actionAtPoint v (fun _ => p) O)).map f)) →
            IsCovectorFor (x := (⟨.of k Ω, T⟩ : BunPoint X (hopfGroup k H))) β χ ξ)
    {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    (r : DiscFrame ht ⟨.of k k, T⟩)
    {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
    (h : D.tpow (ofAdd l) ∈ modifyingLoops α r ξ)
    (h' : ∀ g ∈ modifyingLoops α r ξ, g ∈ D.schubertUnion b l →
      (D.tpow (ofAdd l))⁻¹ * g ∈ (ArcGroup.toLoopGroup k H k).range) : IsCovectorOf α ξ := by
  obtain ⟨Ω, _, _, _, χ, T', r', u, ξ', hξ, h₁, h₂⟩ :=
    exists_mem_modifyingLoopsFor hG hα hD hev r h h'
  obtain ⟨V, c, -, hc, hV⟩ := hl r' h₁ h₂
  obtain ⟨O, hO⟩ := exists_sheafClass_eq
    (pullbackClass (Tori.entryValue X BG (⟨0⟩ : Labels.{u} 0)) c)
  obtain ⟨β, hβ, hβ'⟩ := hN.exists_action hc hO fun _ => p
  exact (hβ' (hV hO β hβ)).isCovectorOf.of_isMap hξ

end SatakeTheory.MainEquivalence

end
