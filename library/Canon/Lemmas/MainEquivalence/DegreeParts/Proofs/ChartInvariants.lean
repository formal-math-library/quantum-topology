import Canon.Lemmas.MainEquivalence.DegreeParts.UniversalInvariants
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ActedSheaves
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImageCharts

/-!
# Universal invariant arrows on a chart

Let the groups `H i` act on prestacks `W i` over `V` and on sheaves on them.  One of a family of
universal invariant arrows from these sheaves to a sheaf on `V` restricts to a universal invariant
arrow over a smooth chart of `V`, if the other `W i` have no points over the chart.

## Main results

* `SatakeTheory.MainEquivalence.IsUniversalInvariant.restrictChart`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)] {S V : Prestack k}
  {p : S ⟶ V} (hp : SSet.leftFibrations (Hom.points p)) (hP : HasPointwisePushforward p)
  {I : Type*} {W S' : I → Prestack k} {f : ∀ i, W i ⟶ V} {b : ∀ i, S' i ⟶ W i} {f' : ∀ i, S' i ⟶ S}
  (sq : ∀ i, IsPullback (dgPointsMap (f' i)) (dgPointsMap (b i)) (dgPointsMap p)
    (dgPointsMap (f i))) (w : ∀ i, b i ≫ f i = f' i ≫ p)
  {H : I → Type*} [∀ i, Group (H i)] {s : ∀ i, H i → (W i ⟶ W i)}
  {hs : ∀ i σ τ, s i σ ≫ s i τ = s i (σ * τ)} (M : ∀ i, ActedSheaf (hs i))
  (hf : ∀ i σ, s i σ ≫ f i = f i) {P : sheafColours V}
  {t : ∀ i, (M i).obj ⟶ (colourPullback (f i)).obj P}

include hp hP sq w

/-- **One of a family of universal invariant arrows restricts to a chart**, and further along a map
to its fibre product with the chart whose pullback is fully faithful, if the other fibre products
have no sheaves. -/
theorem IsUniversalInvariant.restrictChart
    (ht : IsUniversalInvariant (fun i => (M i).onArrows fun σ => colourPullback_of_comp (hf i σ)) t)
    {i₀ : I} (h₀ : ∀ i, i ≠ i₀ → ∀ N : sheafColours (S' i), Limits.IsZero N) {T : Prestack k}
    {κ : T ⟶ S' i₀} [(colourPullback κ).Full] [(colourPullback κ).Faithful] {y : T ⟶ W i₀}
    (hy : κ ≫ b i₀ = y) {z : T ⟶ S} (hz : κ ≫ f' i₀ = z) {r : H i₀ → (T ⟶ T)}
    {hr : ∀ σ τ, r σ ≫ r τ = r (σ * τ)} (hry : ∀ σ, r σ ≫ y = y ≫ s i₀ σ) (hrz : ∀ σ, r σ ≫ z = z)
    (hyz : colourPullback (f i₀) ⋙ colourPullback y = colourPullback p ⋙ colourPullback z) :
    IsUniversalInvariant (fun _ : Unit => ((M i₀).pullback hr y hry).onArrows fun σ =>
      colourPullback_of_comp (hrz σ)) fun _ => MainEquivalence.squareArrow hyz (t i₀) := by
  refine IsUniversalInvariant.squareArrow M hyz _ _ _ ht fun N => ?_
  obtain ⟨R, ε, hε⟩ := exists_isDirectImage_of_leftFibration hp hP N
  have h (i) := hε.pullImage_of_leftFibration hp hP (sq i) (w i).symm
  refine ⟨R, ε, hε, fun L => ?_, fun i hi L => ?_⟩
  · refine bijective_squareArrow_comp ((colourPullback_of_comp (w i₀)).trans
      (colourPullback_comp rfl)) (colourPullback κ) (colourPullback_of_comp hy).symm
        (colourPullback_of_comp hz).symm hyz
          (Eq.mp (congrArg Function.Bijective (funext fun φ => ?_)) (h i₀ L))
    exact (Category.assoc _ _ _).symm
  · have ⟨_⟩ := (h₀ i hi ((colourPullback (f' i)).obj N)).unique_from ((colourPullback (b i)).obj L)
    exact ⟨(Equiv.ofBijective _ (h i L)).unique⟩

end SatakeTheory.MainEquivalence
