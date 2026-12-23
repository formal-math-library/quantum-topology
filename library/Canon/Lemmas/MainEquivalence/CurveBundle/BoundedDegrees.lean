import Canon.Lemmas.MainEquivalence.CurveBundle.BundleParts
import Canon.Lemmas.MainEquivalence.CurveBundle.ReducedForm
import Canon.Lemmas.MainEquivalence.Reduced.FiniteDegrees
import Canon.Lemmas.MainEquivalence.Truncation.OpenParts
import Canon.Lemmas.MainEquivalence.Truncation.OpenUnions

/-!
# The part of bundles with bounded degrees

The bundles whose lines of highest weights have bounded degrees, and whose lines of characters have
given ones, form a quasi-compact open part of the stack of bundles.

## Main results

* `HopfAlgebra.CellDatum.isOpenPart_hasDegreesLE`
* `HopfAlgebra.CellDatum.isQuasiCompactPart_hasDegreesLE`
-/

noncomputable section

universe u

open AlgebraicGeometry AlgebraicSet CategoryTheory CurveField DerivedGeometry TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace HopfAlgebra.CellDatum

variable {k H Λ : Type u} {ι Y : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [AddCommGroup Λ] [AddCommGroup Y] [Finite ι]
  {D : CellDatum k H ι Λ Y} {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {δ r : ℕ} {κ : Fin r → H}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))

include hκ

/-- **Bundles with bounded degrees** are an open part. -/
theorem isOpenPart_hasDegreesLE (g : ℕ) (θ : b.support → ℤ) (d : Fin r → ℤ) :
    (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).IsOpenPart
      fun e : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) ↦
        D.HasDegreesLE V κ δ g θ d (restriction C e).family := by
  let U : b.support ⊕ Fin r ⊕ Fin r →
      ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :=
    Sum.elim (fun i e ↦ (restriction C e).family.LineDegreeLE (V i).c δ g (θ i)) (Sum.elim
      (fun a e ↦ (restriction C e).family.LineDegreeLE (fun _ _ : Fin 1 ↦ κ a) δ g (d a))
      fun a e ↦ (restriction C e).family.LineDegreeLE
        (fun _ _ : Fin 1 ↦ antipode k (κ a)) δ g (-d a))
  have hU : ∀ i, (bunStack X _).IsOpenPart (U i) := by
    rintro (i | a | a)
    exacts [MainEquivalence.isOpenPart_cohomologyLE (V i).isComatrix _ _ C,
      MainEquivalence.isOpenPart_cohomologyLE (hκ a) _ _ C,
      MainEquivalence.isOpenPart_cohomologyLE (hκ a).transpose_antipode _ _ C]
  have h (e) : D.HasDegreesLE V κ δ g θ d (restriction C e).family ↔ ∀ i, U i e :=
    ⟨fun h ↦ Sum.rec h.weight_le (Sum.rec h.character_le h.le_character), fun h ↦
      ⟨fun i ↦ h (.inl i), fun a ↦ h (.inr (.inl a)), fun a ↦ h (.inr (.inr a))⟩⟩
  simp only [h]
  exact ClassicalPrestack.isOpenPart_iInf hU

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  [D.P.IsReduced] (hH : IsReductive k H) {F : Type u} [Field F] [Algebra k F] [IsCurveField k F]
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k)))) {χ : Fin r → Λ}

include hH hψ hδ

/-- **Bundles with bounded degrees are quasi-compact.** -/
theorem isQuasiCompactPart_hasDegreesLE
    (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)
    (hχ : ∀ x : Λ, ∃ N : ℕ, 0 < N ∧
      N • x ∈ AddSubgroup.closure (Set.range D.P.root ∪ Set.range χ))
    (θ : b.support → ℤ) (d : Fin r → ℤ) :
    (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).IsQuasiCompactPart
      fun e : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) ↦
        D.HasDegreesLE V κ δ (genus k F) θ d (restriction C e).family := by
  obtain ⟨⟨N, c, σ, hc, hσ, hdet, htop⟩, -⟩ := hH.exists_representation
  obtain ⟨m, hm⟩ := exists_forall_surjective_cech (D := D) (b := b) hψ hc htop
    (finite_degrees V hχ (genus k F) θ d)
  refine (isOpenPart_hasDegreesLE V hκ _ θ d).isQuasiCompactPart
    (MainEquivalence.isQuasiCompactPart_cohomologyLE hH C hc hσ hdet htop m) fun e he hU ↦ ?_
  obtain ⟨T, s, β, hβ, hred, key⟩ := exists_reducedForm hH V C hψ he
  have hT : D.HasDegreesLE V κ δ (genus k F) θ d T :=
    ⟨fun i ↦ (key (V i).isComatrix _ _).2 (hU.weight_le i), fun a ↦ (key (hκ a) _ _).2
      (hU.character_le a), fun a ↦ (key (hκ a).transpose_antipode _ _).2 (hU.le_character a)⟩
  obtain ⟨h₁, h₂⟩ := (hasDegreesLE_iff V hψ hβ hδ hκ hκχ).1 hT
  exact (key hc m 0).1 ((TwoChartTorsor.cohomologyLE_zero_iff hc m T).2 (hm (.id k H) T β.degree
    ⟨hred, fun i ↦ (V i).degree_le_of_lineDegreeLE hψ hβ hδ (h₁ i), h₂⟩
    ⟨s, β, β.point, rfl, fun x ↦ ⟨rfl, hβ x⟩⟩))

end HopfAlgebra.CellDatum

end
