import Canon.Lemmas.InfinityCat.FinalTransport
import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantAlong

/-!
# Transport along paths over which a left fibration is constant

Transport in a left fibration along a path over which it is constant is homotopic to an isomorphism
of the fibres.

## Main results

* `SatakeTheory.isWeakEquivalence_fibre_of_isConstantAlong`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace SatakeTheory

variable {K M S P₀ P₁ : SSet.{u}} {g : M ⟶ S}

/-- **Transport in a left fibration along a path over which it is constant** is a weak equivalence
of fibres. -/
theorem isWeakEquivalence_fibre_of_isConstantAlong (hg : leftFibrations g) {t : K ⊗ Δ[1] ⟶ S}
    {m₀ : P₀ ⟶ M} {d₀ : P₀ ⟶ K} (h₀ : IsPullback m₀ d₀ g (ι₀ ≫ t)) {m₁ : P₁ ⟶ M} {d₁ : P₁ ⟶ K}
    (h₁ : IsPullback m₁ d₁ g (ι₁ ≫ t)) {J : P₀ ⊗ Δ[1] ⟶ M} (hJ₀ : ι₀ ≫ J = m₀)
    (hJ : J ≫ g = d₀ ▷ Δ[1] ≫ t) {c : P₀ ⟶ P₁} (hc : c ≫ m₁ = ι₁ ≫ J) (hcd : c ≫ d₁ = d₀)
    {y : K _⦋0⦌} (hy : IsConstantAlong g ((SSet.const y : Δ[0] ⟶ K) ▷ Δ[1] ≫ t)) :
    HigherCat.IsWeakEquivalence
      (pullback.map d₀ (SSet.const (X := Δ[0]) y) d₁ (SSet.const y) c (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hcd.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  let v : (Δ[0] : SSet.{u}) ⟶ K := SSet.const y
  let φ := pullback.map d₀ v d₁ v c (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hcd.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hφ : φ ≫ pullback.fst d₁ v = pullback.fst d₀ v ≫ c := pullback.lift_fst _ _ _
  have q₀ : IsPullback (pullback.fst d₀ v ≫ m₀) (pullback.snd d₀ v) g (ι₀ ≫ v ▷ Δ[1] ≫ t) := by
    rw [ι₀_comp_assoc]
    exact (IsPullback.of_hasPullback d₀ v).paste_horiz h₀
  have q₁ : IsPullback (pullback.fst d₁ v ≫ m₁) (pullback.snd d₁ v) g (ι₁ ≫ v ▷ Δ[1] ≫ t) := by
    rw [ι₁_comp_assoc]
    exact (IsPullback.of_hasPullback d₁ v).paste_horiz h₁
  obtain ⟨J', e, hJ', hJ₀', hJ₁', -⟩ := hy.exists_ends q₀ q₁
  have hN : ι₁ ≫ v ▷ Δ[1] ≫ t = SSet.const ((ι₁ ≫ t).app _ y) := by
    rw [ι₁_comp_assoc, const_comp]
  rw [hN] at q₁
  let ι := q₁.isoPullback
  have hι : ι.hom ≫ pullback.fst _ _ = pullback.fst d₁ v ≫ m₁ := q₁.isoPullback_hom_fst
  have key := IsTransport.homotopyClass_eq hg (Φ := φ ≫ ι.hom) (Φ' := e.hom ≫ ι.hom)
    (g := pullback.fst d₀ v ≫ m₀) (κ := pullback.snd d₀ v ▷ Δ[1] ≫ v ▷ Δ[1] ≫ t)
    ⟨pullback.fst d₀ v ▷ Δ[1] ≫ J, by rw [ι₀_comp_assoc, hJ₀], by
      rw [Category.assoc, hJ, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        pullback.condition], by
      rw [ι₁_comp_assoc, ← hc, Category.assoc, hι, reassoc_of% hφ]⟩
    ⟨J', hJ₀', hJ', by rw [hJ₁', Category.assoc, hι]⟩
  exact (HigherCat.isWeakEquivalence_of_isIso ι.hom).of_comp_right
    ((HigherCat.isWeakEquivalence_of_isIso (e.hom ≫ ι.hom)).of_homotopyClass_eq key.symm)

end SatakeTheory
