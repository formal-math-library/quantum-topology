/-
Complexes of data which differ by their allowed pairs.
-/
import Canon.Lemmas.MonopoleFloer.Lines.OtherPairs

/-!
# Restrictions

Two data with labels may differ by their allowed pairs only.  Then their generators of small action
are the same, and a map between their complexes keeps the common generators.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.IsRestriction`: the map that keeps the
  common generators.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.IsRestriction.isEquiv`
* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.IsRestriction.comp_apply`: compositions.
-/

open Finsupp MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum

variable {Λ : Type*} {A : Λ → ℝ} {D : SliceDatum}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ} {X Z W : D.LabelledDatum lab a}

theorem IsVariant.symm (h : X.IsVariant Z) : Z.IsVariant X := by
  obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := h
  exact ⟨X.allowed, X.gaugeField_mem, X.isRegular, X.label, X.degree, X.hasClusters,
    X.mem_allowed, rfl⟩

theorem IsVariant.trans (h : X.IsVariant Z) (h' : Z.IsVariant W) : X.IsVariant W := by
  obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := h
  obtain ⟨S', hS', hr', l', deg', hc', hm', rfl⟩ := h'
  exact ⟨S', hS', hr', l', deg', hc', hm', rfl⟩

open Classical in
/-- The map `E` keeps the classes which are generators of both data, and leaves out the others.  The
data differ by their allowed pairs only. -/
def IsRestriction (X X' : D.LabelledDatum lab a)
    (E : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)) :
    Prop :=
  X.IsVariant X' ∧ ∀ g g', E (single g 1) g' =
    if ∃ x, g.IsRepresentedBy x ∧ g'.IsRepresentedBy x then 1 else 0

variable (X) in
theorem isRestriction_id : X.IsRestriction X .id := by
  classical
  refine ⟨⟨_, X.gaugeField_mem, X.isRegular, _, _, X.hasClusters, X.mem_allowed, rfl⟩,
    fun g g' => ?_⟩
  rw [LinearMap.id_apply, single_apply]
  refine if_congr ⟨fun h => ?_, fun ⟨x, hx, hx'⟩ => hx.eq hx'⟩ rfl rfl
  obtain ⟨x, hx⟩ := g.exists_isRepresentedBy
  exact ⟨x, hx, h ▸ hx⟩

theorem IsVariant.exists_isRestriction (h : X.IsVariant Z) : ∃ E, X.IsRestriction Z E :=
  let ⟨E, _, hE⟩ := exists_isEquiv_of_isVariant h
  ⟨E, h, hE⟩

namespace IsRestriction

variable {E E₁ : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (Z.toChange.datum.CriticalClass →₀ ℤ)}
  {E' : (Z.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (W.toChange.datum.CriticalClass →₀ ℤ)}
  {E'' : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (W.toChange.datum.CriticalClass →₀ ℤ)}
  {g : X.toChange.datum.CriticalClass}

/-- There is one restriction. -/
theorem eq (h : X.IsRestriction Z E) (h' : X.IsRestriction Z E₁) : E = E₁ :=
  lhom_ext' fun g => LinearMap.ext_ring (Finsupp.ext fun g' => (h.2 g g').trans (h'.2 g g').symm)

/-- Restrictions respect the clusters. -/
theorem isEquiv (h : X.IsRestriction Z E) : X.IsEquiv Z E := by
  obtain ⟨E', h1, h2⟩ := exists_isEquiv_of_isVariant h.1
  exact h.eq ⟨h.1, h2⟩ ▸ h1

/-- Classes of small action are generators of both data. -/
private theorem exists_single (h : X.IsRestriction Z E) (hg : A (X.label g) ≤ a) :
    ∃ g', E (single g 1) = single g' 1 ∧ Z.label g' = X.label g ∧
      ∀ x, g'.IsRepresentedBy x ↔ g.IsRepresentedBy x := by
  classical
  obtain ⟨⟨S, hS, hr, l, deg, hc, hm, rfl⟩, hE⟩ := h
  obtain ⟨h1, h2, -⟩ := X.hasClusters.exists_label_eq hc hm g hg
  let g₁ : (Change.datum { X.toChange with allowed := S, gaugeField_mem := hS }).CriticalClass :=
    ⟨g.1, h1⟩
  refine ⟨g₁, Finsupp.ext fun g' => (hE g g').trans (.trans ?_ single_apply.symm), h2,
    fun x => Iff.rfl⟩
  refine if_congr ⟨fun ⟨x, hx, hx'⟩ => ?_, fun h3 => ?_⟩ rfl rfl
  · exact CriticalClass.IsRepresentedBy.eq (a := g₁) hx hx'
  · obtain ⟨x, hx⟩ := g.exists_isRepresentedBy
    exact ⟨x, hx, h3 ▸ hx⟩

/-- **One restriction after the other**, on generators of small action. -/
theorem comp_apply (h : X.IsRestriction Z E) (h' : Z.IsRestriction W E')
    (h'' : X.IsRestriction W E'') (hg : A (X.label g) ≤ a) :
    E' (E (single g 1)) = E'' (single g 1) := by
  obtain ⟨g', h1, h2, h3⟩ := h.exists_single hg
  obtain ⟨g₁, h4, -, h5⟩ := h'.exists_single (h2 ▸ hg)
  obtain ⟨g₂, h6, -, h7⟩ := h''.exists_single hg
  obtain ⟨x, hx⟩ := g.exists_isRepresentedBy
  rw [h1, h4, h6, CriticalClass.IsRepresentedBy.eq ((h5 x).2 ((h3 x).2 hx)) ((h7 x).2 hx)]

end IsRestriction

end FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum
