import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.ExteriorGenerators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ThickColours
import Canon.Lemmas.SatakeTheory.HeckeUnit.Proofs.UnitColourProved
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.IteratedIntegrals

/-!
# Integrals of colours at one point and at several points

Let a class of half-twisted crystals be closed under triangles and summands.  If the integrals of
the values of colours at one point keep it, then so do those at several points: the colours are
built from exterior products, whose integrals are integrals in turn.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4–1.6.

## Main result

* `SatakeTheory.MainEquivalence.prop_integral_of_oneLabel`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
  DerivedGeometry InfinityCat SSet SatakeTheory.CoarseFunctor LanglandsTheory SatakeTheory.Tori
open DerivedGeometry.Prestack (QCoh SheafClasses pullbackClass sheafClass
  pullbackClass_pullbackClass exists_sheafClass_eq)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

section Classes

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) {B : Prestack k}
  {ι κ τ : Type u} [Fintype ι] [Fintype κ] [Fintype τ] {φ : ι → τ} {ψ : κ → τ}

/-- **The class of a colour** on a decomposition of the labels. -/
theorem pullbackClass_mul_spreadClass (h : Function.Bijective (Sum.elim φ ψ))
    (a : SheafClasses (tuplesDeRham X ι)) (b : SheafClasses (tuplesDeRham X κ))
    (v : τ → SheafClasses B) :
    pullbackClass (spreadProj X B τ)
        (pullbackClass (tuplesDiagonal X φ) a * pullbackClass (tuplesDiagonal X ψ) b) *
          spreadClass X v =
      pullbackClass (spreadDiagonal X B φ)
          (pullbackClass (spreadProj X B ι) a * spreadClass X (v ∘ φ)) *
        pullbackClass (spreadDiagonal X B ψ)
          (pullbackClass (spreadProj X B κ) b * spreadClass X (v ∘ ψ)) := by
  have hs {ι : Type u} (φ : ι → τ) : spreadDiagonal X B φ ≫ spreadProj X B ι =
      spreadProj X B τ ≫ tuplesDiagonal X φ :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w
      (mappingFibration.pushBase (isDiscreteLeftFibration_tuplesDiagonal X φ)
        (incidenceRestrict X φ) (targetRestrict X B φ))))
  have hv : spreadClass X v = (∏ i, pullbackClass (entryValue X B (φ i)) (v (φ i))) *
      ∏ i, pullbackClass (entryValue X B (ψ i)) (v (ψ i)) :=
    (h.prod_comp fun i => pullbackClass (entryValue X B i) (v i)).symm.trans
      (Fintype.prod_sum_type _)
  rw [hv]
  simp only [spreadClass, map_mul, map_prod, pullbackClass_pullbackClass, hs,
    spreadDiagonal_entryValue, Function.comp_apply]
  exact mul_mul_mul_comm _ _ _ _

end Classes

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S)
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hb : IsColourValue hS.1 hG' b) {Q : ObjectProperty (HoHalfTwisted L)} [Q.IsTriangulated]
  [Q.IsStableUnderRetracts]

include hG hGd hη hb

/-- **Integrals of colours at one point** give those at several points: a thick class of
half-twisted crystals that the former keep is kept by the latter. -/
theorem prop_integral_of_oneLabel
    (hQ : ∀ O, sheafClass O ∈ crystalClasses X BG (Labels.{u} 0) →
      ∀ F T, Q F → IsColourIntegral b O F T → Q T) {m : ℕ}
    {b' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
        (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb' : IsColourValue hS.1 hG' b') {O} (hO : sheafClass O ∈ crystalClasses X BG (Labels.{u} m))
    {F T : HoHalfTwisted L} (hF : Q F) (hT : IsColourIntegral b' O F T) : Q T := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Algebra.Smooth k Hd := hGd.1
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  have hL := (leftFibrations_chains (X := X) hG).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ hG' hL hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (HeckeUnit.actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ hG' hL hA)
  induction m generalizing F T with
  | zero => exact hQ O hO F T hF (hT.of_isColourValue hG hb' hb)
  | succ m ih =>
    -- the first label and the others
    let φ : Fin (0 + 1) → Fin (m + 1 + 1) := fun _ => 0
    let ψ : Fin (m + 1) → Fin (m + 1 + 1) := Fin.succ
    have hφψ : Function.Bijective (Sum.elim φ ψ) := by
      refine ⟨?_, fun j => ?_⟩
      · rintro (i | i) (j | j) hij
        · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _)
        · exact ((Fin.succ_ne_zero j) hij.symm).elim
        · exact ((Fin.succ_ne_zero i) hij).elim
        · exact congrArg Sum.inr (Fin.succ_injective _ hij)
      · induction j using Fin.cases with
        | zero => exact ⟨.inl 0, rfl⟩
        | succ j => exact ⟨.inr j, rfl⟩
    let φ' (i : Labels.{u} 0) : Labels.{u} (m + 1) := ULift.up (φ i.down)
    let ψ' (i : Labels.{u} m) : Labels.{u} (m + 1) := ULift.up (ψ i.down)
    have hφψ' : Function.Bijective (Sum.elim φ' ψ') := by
      refine (congrArg Function.Bijective (funext fun i => ?_)).mp ((Equiv.sumCongr Equiv.ulift
        Equiv.ulift).trans ((Equiv.ofBijective _ hφψ).trans Equiv.ulift.symm)).bijective
      cases i <;> rfl
    obtain ⟨_, _, h₁⟩ := exists_isPerfectCover_tuplesDeRham X (Labels.{u} 0)
    obtain ⟨_, _, h₂⟩ := exists_isPerfectCover_tuplesDeRham X (Labels.{u} m)
    obtain ⟨I, A, B, N, hN, hdet⟩ := exists_exteriorGenerators h₁ h₂
      (hasCompactGenerators_tuplesDeRham (X := X) hm (Labels.{u} 0))
      (hasCompactGenerators_tuplesDeRham (X := X) hm (Labels.{u} m))
      (isIso_prodLift_of_isPullback (isPullback_tuplesDiagonal_of_bijective X hφψ'))
    obtain ⟨N₀, v, hN₀, hv, hO⟩ := hO
    obtain ⟨b₂, hb₂⟩ := exists_isColourValue hS.1 hG' (L := L) hL hA m
    obtain ⟨T₁, η₁, -, hη₁⟩ := exists_colourIntegral hG hb
    obtain ⟨T₂, η₂, -, hη₂⟩ := exists_colourIntegral hG hb₂
    obtain ⟨T', η', hT', hη'⟩ := exists_colourIntegral hG hb'
    obtain ⟨F, rfl⟩ : ∃ G, hoObj G = F := ⟨F.as.as, rfl⟩
    obtain ⟨i⟩ := IsColourIntegral.nonempty_iso ⟨_, hη' (hoObj O) (hoObj F)⟩ hT
    refine Q.prop_of_iso i (prop_of_spreadProj X hT' Q (fun l => (hN l).2.2.1) hdet
      (spreadClass X v) (fun l O' hO' => ?_) hN₀ hO)
    obtain ⟨O₁, hO₁⟩ := exists_sheafClass_eq (pullbackClass (spreadProj X BG (Labels.{u} 0))
      (sheafClass (A l)) * spreadClass X (v ∘ φ'))
    obtain ⟨O₂, hO₂⟩ := exists_sheafClass_eq (pullbackClass (spreadProj X BG (Labels.{u} m))
      (sheafClass (B l)) * spreadClass X (v ∘ ψ'))
    have hF₁ := hQ O₁ ⟨A l, _, (hN l).1, fun j => hv _, hO₁⟩ _ _ hF ⟨_, hη₁ _ _⟩
    have hF₂ := ih hb₂ (O := O₂) ⟨B l, _, (hN l).2.1, fun j => hv _, hO₂⟩ hF₁ ⟨_, hη₂ _ _⟩
    rw [(hN l).2.2.2, pullbackClass_mul_spreadClass X hφψ', ← hO₁, ← hO₂] at hO'
    obtain ⟨i⟩ := IsColourIntegral.nonempty_iso (IsColourIntegral.exterior hG hb hb₂ hb' hφψ hO'
      hS.2.1 hU ⟨_, hη₁ (hoObj O₁) (hoObj F)⟩ ⟨_, hη₂ (hoObj O₂) _⟩) ⟨_, hη' (hoObj O') (hoObj F)⟩
    exact Q.prop_of_iso i hF₂

end SatakeTheory.MainEquivalence

end
