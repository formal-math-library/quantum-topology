import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.TargetCharts

/-!
# Local maps between the charts of framed bundles

The charts of framed bundles at two twists have, locally on the chart at the smaller twist, maps to
a common point of the gerbe of square roots that agree on the generators of the roots.

## Main results

* `SatakeTheory.CoarseFunctor.Detection.exists_localPoint`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry LanglandsStatement
open ClassicalLanglands.BunG.TwoChartTorsor (surjective_cech_mono)
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (FrameScheme)
open SatakeTheory.CoarseFunctor.Presentation SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.CoarseFunctor.Detection

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {n : ℕ} {c : Fin n → Fin n → H}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}

/-- **Local maps between charts.** -/
theorem exists_localPoint (hc : FDComod.IsComatrix (k := k) c) {m : ℤ} {a : ℕ}
    {Q : FrameScheme C.toTwoChartCurve c m a} {w : SquareRootPoint L} {W : Restriction C w.point}
    {v : Fin a → W.family.P₀.rows c × W.family.P₁.rows c} {y : Fin (Nat.card Q.ι) → w.point.algebra}
    {δ : w.root} (hw : IsGerbeChart Q W v y δ) {m' : ℤ} (hm : m ≤ m') {a' : ℕ}
    (ha' : IsFrameLength C.toTwoChartCurve c m' a') {Q' : FrameScheme C.toTwoChartCurve c m' a'}
    {b : SquareRootPoint L} {B : Restriction C b.point}
    {v' : Fin a' → B.family.P₀.rows c × B.family.P₁.rows c}
    {y' : Fin (Nat.card Q'.ι) → b.point.algebra} {δ' : b.root} (hb : IsGerbeChart Q' B v' y' δ')
    {q : Ideal w.point.algebra} (hq : q.IsPrime) :
    ∃ g ∉ q, ∃ (p : SquareRootPoint L) (t : w ⟶ p) (e : CommAlgCat.of k (Localization.Away g) ≅
      p.point.algebra) (P : Restriction C p.point) (f : b ⟶ p) (a₁ : ℕ)
      (v₁ : Fin a₁ → P.family.P₀.rows c × P.family.P₁.rows c), Nontrivial p.point.algebra ∧
      t.point.map = CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ (Localization.Away g)) ≫ e.hom ∧
        f.root δ' = t.root δ ∧ P.family.IsFrame c (m - 1) v₁ := by
  have hW := surjective_cech_mono hw.surjective_cech (by omega : m - 1 ≤ m' - 1)
  obtain ⟨s, hs, hfr⟩ := ha' W.family hW
  obtain ⟨g, hg, hgq⟩ : ∃ g ∈ s, g ∉ q := by
    by_contra! hle
    exact hq.ne_top (top_unique (hs ▸ Ideal.span_le.2 hle))
  obtain ⟨s₁, hs₁, hfr₁⟩ := W.family.exists_localFrame hc hw.surjective_cech
  obtain ⟨g₁, hg₁, hgq₁⟩ : ∃ g ∈ s₁, g ∉ q := by
    by_contra! hle
    exact hq.ne_top (top_unique (hs₁ ▸ Ideal.span_le.2 hle))
  obtain ⟨a₁, ha₁⟩ := hfr₁ g₁ hg₁
  have h₀ := exists_away (X := squareRootGerbe L) w (q := ⟨q, hq⟩) (g := g * g₁)
    fun hmem ↦ (hq.mem_or_mem hmem).elim hgq hgq₁
  obtain ⟨p, t, e, ht, hsm, q', hq'⟩ := h₀
  change SquareRootPoint L at p
  change w ⟶ p at t
  let P := restriction C p.point
  have hu : IsUnit (t.point.map.hom (g * g₁)) := by
    have := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g * g₁))
      (g * g₁)).map e.hom.hom
    exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ht) (g * g₁)).symm ▸ this
  rw [map_mul, IsUnit.mul_iff] at hu
  obtain ⟨v₁, hv₁⟩ := ha₁ _ _ _ (W.hom P t.point) hu.2
  obtain ⟨v₂, hv₂⟩ := hfr g hg (W.hom P t.point) hu.1
  have hP := (W.hom P t.point).surjective_cech hc hW
  obtain ⟨x, hx, -⟩ := Q'.existsUnique_point hP hv₂
  have h₁ := (Ideal.eq_top_iff_one _).1 (Q'.span_eq_top hP hv₂ hx)
  rw [← range_comp_partFunctions, Ideal.mem_span_range_iff_exists_fun] at h₁
  obtain ⟨y₁, hy₁⟩ := h₁
  obtain ⟨f, ⟨-, -, hf⟩, -⟩ := hb.existsUnique_hom P hP hv₂ hx y₁
    (isUnit_iff_exists_inv.2 ⟨1, by simpa [mul_comm] using hy₁⟩)
    (span_root_eq_top t hw.span_eq_top)
  exact ⟨g * g₁, fun hmem ↦ (hq.mem_or_mem hmem).elim hgq hgq₁, p, t, e, P, f, a₁, v₁,
    q'.nontrivial, ht, hf, hv₁⟩

end SatakeTheory.CoarseFunctor.Detection
