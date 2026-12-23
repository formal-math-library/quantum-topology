/-
Steps between labelled data, after a restriction of the allowed pairs.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LabelledSteps

/-!
# Restrictions before a labelled step

A labelled step is the continuation map of a short step between restrictions.  So it does not matter
whether some pairs were allowed before, which the step leaves out.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsLabelledStep.comp_isRestriction`: one more restriction.
-/

open Finsupp Manifold MonopoleFloer
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- Restrictions one after the other, if the second one leaves out nothing. -/
private theorem isRestriction_comp {D : SliceDatum}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {X Z Z' : D.LabelledDatum lab a}
    {E E'} (h : X.IsRestriction Z E) (h' : Z.IsRestriction Z' E') (hZ : Z'.toChange = Z.toChange) :
    X.IsRestriction Z' (E' ∘ₗ E) := by
  classical
  refine ⟨?_, fun g g'' => ?_⟩
  · obtain ⟨⟨S, hS, hr, l, deg, hc, hm, rfl⟩, -⟩ := h
    obtain ⟨⟨S', hS', hr', l', deg', hc', hm', rfl⟩, -⟩ := h'
    exact ⟨S', hS', hr', l', deg', hc', hm', rfl⟩
  have h1 {c c' : D.Change} (hc : c = c') (g : c.datum.CriticalClass) :
      ∃ g' : c'.datum.CriticalClass, ∀ x, g.IsRepresentedBy x ↔ g'.IsRepresentedBy x := by
    subst hc
    exact ⟨g, fun _ => .rfl⟩
  rw [LinearMap.comp_apply]
  by_cases h2 : ∃ g' : Z.toChange.datum.CriticalClass, ∃ x, g.IsRepresentedBy x ∧
      g'.IsRepresentedBy x
  · obtain ⟨g', x, hx, hx'⟩ := h2
    have h3 : E (single g 1) = single g' 1 := by
      ext g₁
      rw [h.2, single_apply]
      refine if_congr ⟨fun ⟨y, hy, hy'⟩ => ?_, fun h => ⟨x, hx, h ▸ hx'⟩⟩ rfl rfl
      obtain ⟨γ, hγ, rfl⟩ := hx.iff.1 hy
      exact (hx'.gaugeField hγ).eq hy'
    rw [h3, h'.2]
    refine if_congr ⟨fun ⟨y, hy, hy'⟩ => ?_, fun ⟨y, hy, hy'⟩ => ?_⟩ rfl rfl
    · obtain ⟨γ, hγ, rfl⟩ := hx'.iff.1 hy
      exact ⟨_, hx.gaugeField hγ, hy'⟩
    · obtain ⟨γ, hγ, rfl⟩ := hx.iff.1 hy
      exact ⟨_, hx'.gaugeField hγ, hy'⟩
  · have h3 : E (single g 1) = 0 := by
      ext g₁
      rw [h.2, if_neg fun h => h2 ⟨g₁, h⟩, Finsupp.zero_apply]
    rw [h3, map_zero, Finsupp.zero_apply, if_neg]
    rintro ⟨x, hx, hx'⟩
    obtain ⟨g', hg'⟩ := h1 hZ g''
    exact h2 ⟨g', x, hx, (hg' x).1 hx'⟩

/-- The pairs of small values do not depend on the allowed pairs. -/
private theorem lowChange_eq {D : SliceDatum}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {X Z : D.LabelledDatum lab a}
    (h : X.IsVariant Z) (α : ℝ) : D.lowChange Z.isTame α = D.lowChange X.isTame α := by
  obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := h
  rfl

/-- Four linear maps in a row. -/
private theorem comp_eq {B₁ B₂ B₃ B₄ B₅ : Type*} {F : (B₂ →₀ ℤ) →ₗ[ℤ] (B₅ →₀ ℤ)}
    {E' : (B₄ →₀ ℤ) →ₗ[ℤ] (B₅ →₀ ℤ)} {G : (B₃ →₀ ℤ) →ₗ[ℤ] (B₄ →₀ ℤ)}
    {E₁ : (B₂ →₀ ℤ) →ₗ[ℤ] (B₃ →₀ ℤ)} (h : F = E' ∘ₗ G ∘ₗ E₁)
    (E : (B₁ →₀ ℤ) →ₗ[ℤ] (B₂ →₀ ℤ)) : F ∘ₗ E = E' ∘ₗ G ∘ₗ E₁ ∘ₗ E := by
  rw [h]
  rfl

/-- Restrictions before a labelled step. -/
theorem IsLabelledStep.comp_isRestriction {Q : DataPath Y V} {ρ α β : ℝ} {t t' : V}
    {X Z : (Q.datum t).LabelledDatum lab a} {X' : (Q.datum t').LabelledDatum lab a} {E F}
    (hE : X.IsRestriction Z E) (hZ : Z.toChange = (Q.datum t).lowChange Z.isTame α)
    (hF : Q.IsLabelledStep ρ α β Z X' F) : Q.IsLabelledStep ρ α β X X' (F ∘ₗ E) := by
  obtain ⟨Z₁, Z', E₁, G, E', h1, h2, h3, h4, h5, h6⟩ := hF
  exact ⟨Z₁, Z', E₁ ∘ₗ E, G, E', isRestriction_comp hE h1 (h3.trans hZ.symm), h2,
    h3.trans (lowChange_eq hE.1 α), h4, h5, comp_eq h6 E⟩

end FurtherProofs.MonopoleKnot.DataPath
