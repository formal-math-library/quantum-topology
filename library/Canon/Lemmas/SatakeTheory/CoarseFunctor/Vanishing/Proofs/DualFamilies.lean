import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableDetection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourActions

/-!
# Dual families of sheaves act by adjoint functors

Sheaves on the spread of a classifying stack act on the half-twisted crystals on the product of the
stack of bundles with a power of the curve.  The product of dualisable sheaves at the points acts by
a left adjoint of the action of the product of their duals.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_dualAdjunction_spreadClass`: the statement.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
  (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
      ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
        (nerveEquiv.symm (moduleObject s)) : SSet.{u + 1}), IsAction χ hχ e
          (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) N N)

include hH hone

/-- **Dual families of sheaves act on half-twisted crystals by adjoint functors.** -/
theorem nonempty_dualAdjunction_spreadClass {V A : Labels.{u} m → sheafColours BG}
    (hVA : ∀ j, Nonempty (ExactPairing (V j) (A j)))
    {O O' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    {a b : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hO : sheafClass O = spreadClass X fun j => toSkeleton (V j))
    (hO' : sheafClass O' = spreadClass X fun j => toSkeleton (A j))
    (ha : IsSheafAction hS hG O a) (hb : IsSheafAction hS hG O' b) :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwistedProd L _) a ⊣ StableHomotopy.map _ _ b) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  suffices h : ∀ (s : Finset (Labels.{u} m)) {O O' a b},
      sheafClass O = ∏ j ∈ s, pullbackClass (Tori.entryValue X BG j) (toSkeleton (V j)) →
      sheafClass O' = ∏ j ∈ s, pullbackClass (Tori.entryValue X BG j) (toSkeleton (A j)) →
      IsSheafAction hS hG O a → IsSheafAction hS hG O' b →
        Nonempty (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
          (isStableCategory_halfTwistedProd L _) a ⊣ StableHomotopy.map _ _ b) from
    h Finset.univ hO hO' ha hb
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro O O' a b hO hO' ha hb
    obtain ⟨i⟩ := nonempty_action_iso_id hH hone (hO.trans Finset.prod_empty) ha
    obtain ⟨i'⟩ := nonempty_action_iso_id hH hone (hO'.trans Finset.prod_empty) hb
    exact ⟨(Adjunction.id.ofNatIsoLeft i.symm).ofNatIsoRight i'.symm⟩
  | insert j s hj ih =>
    intro O O' a b hO hO' ha hb
    rw [Finset.prod_insert hj] at hO hO'
    have h (c : SheafClasses (spreadPrestack X BG (Labels.{u} m))) :
        ∃ O a, sheafClass O = c ∧ IsSheafAction hS hG O a := by
      obtain ⟨O, hO⟩ := exists_sheafClass_eq c
      obtain ⟨a, ha⟩ := exists_isSheafAction hS hG hL hA O
      exact ⟨O, a, hO, ha⟩
    obtain ⟨O₁, a₁, h₁, ha₁⟩ := h (pullbackClass (Tori.entryValue X BG j) (toSkeleton (V j)))
    obtain ⟨O₁', b₁, h₁', hb₁⟩ := h (pullbackClass (Tori.entryValue X BG j) (toSkeleton (A j)))
    obtain ⟨O₂, a₂, h₂, ha₂⟩ := h _
    obtain ⟨O₂', b₂, h₂', hb₂⟩ := h _
    obtain ⟨_⟩ := hVA j
    obtain ⟨adj₁⟩ := nonempty_dualAdjunction hH hone j (V j) (A j) h₁ h₁' ha₁ hb₁
    obtain ⟨adj₂⟩ := ih h₂ h₂' ha₂ hb₂
    obtain ⟨i⟩ := nonempty_action_comp_iso hH (hO.trans (by rw [h₁, h₂])) ha₁ ha₂ ha
    obtain ⟨i'⟩ := nonempty_action_comp_iso hH (hO'.trans (by rw [h₁', h₂', mul_comm])) hb₂ hb₁ hb
    exact ⟨((adj₁.comp adj₂).ofNatIsoLeft i.symm).ofNatIsoRight i'.symm⟩

end SatakeTheory.CoarseFunctor

end
