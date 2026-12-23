import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualRepresentations
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.CharacterActions
import Canon.Lemmas.MainEquivalence.DeepBundles.LeviParts
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.DualActions
import Canon.Lemmas.MainEquivalence.HighestParts.CentralDegrees
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Weights
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviParts

/-!
# Characters of the dual Levi subgroup act between deep parts

The dual of a character of the dual group of a Levi subgroup acts on half-twisted crystals at a
point of the curve.  It translates the degrees of bundles.  If the character is the direction in
which the types of bundles become deep, it takes crystals on the part of one type to crystals on the
part of the type before.

## Main results

* `MainEquivalence.hasWeightsLE_of_iso_characterObj`: the weights of the dual of a character.
* `HopfAlgebra.CellDatum.DeepTypes.eventually_exists_comp_iso`: the action between deep parts.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands CurveField DerivedGeometry FDComod Filter
open DerivedGeometry.Prestack HopfAlgebra LanglandsSpectral LanglandsStatement MonoidalCategory
open SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence SatakeTheory.Parabolic TensorProduct
open _root_.MainEquivalence
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry.ClassicalPrestack (restrictPointsι)

/-- **The dual of a character** has the opposite weight. -/
theorem MainEquivalence.hasWeightsLE_of_iso_characterObj {k A X : Type u} [Field k] [CommRing A]
    [HopfAlgebra k A] [AddCommGroup X] {φ : A →ₐc[k] AddMonoidAlgebra k X} {χ : A}
    (hχ : IsGroupLikeElem k χ) {μ : X} (hμ : φ χ = .single μ 1) {V V' : FDComod.{u, u} k A}
    [ExactPairing V V'] (i : V ≅ characterObj χ hχ) (l : X →+ ℤ) :
    HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) (l (-μ)) V'.toComod := by
  have hC : weightSpace φ (characterObj χ hχ) μ = ⊤ :=
    Submodule.eq_top_iff'.2 fun c => mem_weightSpace.2 (congrArg (c ⊗ₜ[k] ·) hμ)
  have hV := CentralDegree.weightSpace_eq_top_of_iso i.symm hC
  refine hasWeightsLE_comp_iff.2 fun ν hν => ?_
  by_contra h
  let _ := BraidedCategory.exactPairing_swap V V'
  have h₁ := weightSpace_neg_ne_bot φ (V := V') (V' := V) h
  by_cases h₂ : -ν = μ
  · rw [← h₂, neg_neg] at hν
    exact lt_irrefl _ hν
  · have h₃ := (iSupIndep_weightSpace φ V).pairwiseDisjoint h₂
    exact h₁ (by simpa [Function.onFun, hV] using h₃)

namespace HopfAlgebra.CellDatum.DeepTypes

variable {k H Λ I F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Finite I] {D : CellDatum k H I Λ (Λ →+ ℤ)}
  [D.P.IsReduced] {b : D.P.Base} {n : b.support → ℕ}
  {V : ∀ i : b.support, D.FundamentalRep b i (n i)} {q : Λ →+ ℤ} {j₀ : b.support} [Field F]
  [Algebra k F] [IsCurveField k F]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))

include hψ hδ

/-- **Translations by `-μ`** take the bundles for the Levi subgroup of one type to those of the
next, for a given torus. -/
theorem eventually_ofBorelDegree_sub_le_leviPart {μ : Λ →+ ℤ} (θ : DeepTypes V q μ j₀)
    (h₀ : μ (D.P.root j₀) < 0) (h : ∀ j ∈ b.support, j ≠ j₀ → μ (D.P.root j) = 0)
    (hG : IsReductive k H) {P : BorelTorus k H Λ} (hD : D.torus = P.torus)
    (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i}) :
    ∀ᶠ m : ℕ in atTop, ∀ W : BunPoint X (hopfGroup k (H ⧸ fixedIdeal (innerAction P.torus) μ)),
      Function.Bijective (algebraMap k W.algebra) → θ.leviPart C δ (genus k F) m hD W →
        ∃ d : Module.Dual ℤ Λ, HasBorelDegree (leviBorelTorus hG P μ) W d.toAddMonoidHom ∧
          ofBorelDegree (X := X) (leviBorelTorus hG P μ) {d - μ.toIntLinearMap} ≤
            θ.leviPart C δ (genus k F) (m + 1) hD := by
  obtain ⟨B, τ, N, h₁, h₂, h₃, h₄, h₅⟩ := P
  obtain rfl : D.torus = τ := hD
  exact θ.eventually_ofBorelDegree_sub_le hψ hδ h₀ (fun j hj => h j j.2 fun h => hj (Subtype.ext h))
    (fun a => a.elim0) (fun a => a.elim0) hG rfl hb (fun _ => rfl) (fun _ => Ideal.mem_map_of_mem _)
    le_rfl

/-- **The dual of the character `μ` acts between deep parts**: its action on half-twisted crystals
for the Levi subgroup, on the bundles of the type `m`, depends only on the crystals on the bundles
of the type `m + 1`. -/
theorem eventually_exists_comp_iso {μ : Module.Dual ℤ Λ} (θ : DeepTypes V q μ.toAddMonoidHom j₀)
    (h₀ : μ (D.P.root j₀) < 0) (h : ∀ j ∈ b.support, j ≠ j₀ → μ (D.P.root j) = 0)
    (hG : IsReductive k H) {P : Pinning k H Λ} (hμ : P.IsDominant μ.toAddMonoidHom)
    (R : RootDecomposition P.torus D.P) (hD : D.torus = P.torus)
    (hb : leviBorelTorus hG (R.toBorelTorus P.isMaximalTorus b) μ.toAddMonoidHom =
      leviBorelTorus hG P.toBorelTorus μ.toAddMonoidHom)
    -- the dual group of the Levi subgroup
    {B : Type u} [CommRing B] [HopfAlgebra k B] [ConnectedSpace (PrimeSpectrum B)]
    (hB : IsReductive k B) {Pd' : Pinning k B (Module.Dual ℤ Λ)}
    (hdual' : (leviPinning hG P hμ).IsDual Pd') {BM : Prestack k}
    {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
    {S' : representationFamily X BM ⟶ (automorphicFamily k
      (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) X : SSet.{u + 1})}
    (hS' : IsSatakeMap (leviPinning hG P hμ).toBorelTorus Pd'.toBorelTorus ηM S')
    -- the character
    {χ : B} (hχ : IsGroupLikeElem k χ) (hχμ : Pd'.torus χ = .single μ 1) {U : FDComod.{u, u} k B}
    (i : U ≅ characterObj χ hχ) {x : point k ⟶ schemeDeRham X}
    {L' : StackLine (bunStack X (hopfGroup k
      (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)))}
    {W : HoHalfTwisted L' ⥤ HoHalfTwisted L'} (hW : IsDualAction hS' x U W) :
    ∀ᶠ m in atTop, ∃ Q, Nonempty (W ⋙ pullHalfTwisted (restrictPointsι _ _
        (θ.isOpenPart_leviPart C δ (genus k F) m hD h₀ h).of_hom) (.refl _) ≅
      pullHalfTwisted (restrictPointsι _ _
        (θ.isOpenPart_leviPart C δ (genus k F) (m + 1) hD h₀ h).of_hom) (.refl _) ⋙ Q) := by
  obtain ⟨_, _, _, a, ha, _, p, O, U', v, -, -, ⟨_⟩, hv, hO, rfl⟩ := hW
  have key := θ.eventually_ofBorelDegree_sub_le_leviPart hψ hδ h₀ h hG
    (P := R.toBorelTorus P.isMaximalTorus b) hD
    (RootDecomposition.positiveRoots_eq (P := R.toBorelTorus P.isMaximalTorus b) R rfl)
  rw [hb] at key
  have h' (d : Module.Dual ℤ Λ) : d - μ.toAddMonoidHom.toIntLinearMap = d + -μ :=
    sub_eq_add_neg d μ
  simp only [h'] at key
  exact key.mono fun m hm => exists_actionAtPoint_comp_iso (isReductive_fixed R _) hB hdual' hηM hS'
    ha hv hO (hasWeightsLE_of_iso_characterObj hχ hχμ i) p
    (θ.isOpenPart_leviPart C δ (genus k F) m hD h₀ h)
    (θ.isOpenPart_leviPart C δ (genus k F) (m + 1) hD h₀ h) hm

end HopfAlgebra.CellDatum.DeepTypes

end
