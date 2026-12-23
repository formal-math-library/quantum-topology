/-
Maps that count solutions, for data with fewer allowed pairs.
-/
import Canon.Lemmas.MonopoleFloer.Lines.RegionMaps
import Canon.Lemmas.MonopoleFloer.Lines.Restrictions
import Canon.Lemmas.MonopoleFloer.Signs.ComplexLimits
import Canon.Lemmas.MonopoleFloer.Signs.StillNumbers

/-!
# Count maps and restrictions

Data may allow fewer pairs.  Then the maps which count solutions in a region are followed by the map
that keeps the common generators, or they follow it.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsCountMap.comp_isRestriction`,
  `FurtherProofs.MonopoleKnot.DataPath.IsCountMap.isRestriction_comp`: fewer pairs at the end, and
  at the beginning.
-/

open Finsupp MonopoleFloer Set
open FurtherProofs.AdmissibleFloer (mapOfMatrix mapOfMatrix_single_apply)
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace SliceDatum.LabelledDatum

variable {Λ : Type*} {A : Λ → ℝ} {D : SliceDatum}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ} {X Z : D.LabelledDatum lab a}

/-- Generators are generators of the datum with more allowed pairs. -/
theorem IsVariant.exists_isRepresentedBy (h : X.IsVariant Z) (hX : X.allowed ⊆ Z.allowed)
    (g : X.toChange.datum.CriticalClass) :
    ∃ k : Z.toChange.datum.CriticalClass, ∃ x, g.IsRepresentedBy x ∧ k.IsRepresentedBy x := by
  obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := h
  obtain ⟨x, hx⟩ := g.exists_isRepresentedBy
  exact ⟨g.allow (D := X.toChange.datum) hX, x, hx, hx⟩

namespace IsRestriction

variable
  {E : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (Z.toChange.datum.CriticalClass →₀ ℤ)}
  (hE : X.IsRestriction Z E) {g : X.toChange.datum.CriticalClass}
  {k : Z.toChange.datum.CriticalClass} (h : ∃ x, g.IsRepresentedBy x ∧ k.IsRepresentedBy x)
include hE h

/-- A common generator is kept. -/
theorem single_eq : E (single g 1) = single k 1 := by
  classical
  obtain ⟨⟨S, hS, hr, l, deg, hc, hm, rfl⟩, hE⟩ := hE
  obtain ⟨x, hx, hk⟩ := h
  refine Finsupp.ext fun k' => (hE g k').trans (.trans ?_ single_apply.symm)
  refine if_congr ⟨fun ⟨y, hy, hy'⟩ => ?_, fun h1 => ⟨x, hx, h1 ▸ hk⟩⟩ rfl rfl
  exact Subtype.ext (hk.choose_spec.symm.trans (hx.choose_spec.trans
    (hy.choose_spec.symm.trans hy'.choose_spec)))

/-- The coefficients of common generators are kept. -/
theorem apply_eq (y) : E y k = y g := by
  classical
  obtain ⟨⟨S, hS, hr, l, deg, hc, hm, rfl⟩, hE⟩ := hE
  obtain ⟨x, hx, hk⟩ := h
  have h1 : lapply k ∘ₗ E = lapply (R := ℤ) g := by
    refine lhom_ext' fun g' => LinearMap.ext_ring ?_
    refine (hE g' k).trans (.trans ?_ single_apply.symm)
    refine if_congr ⟨fun ⟨y, hy, hy'⟩ => ?_, fun h1 => ⟨x, h1 ▸ hx, hk⟩⟩ rfl rfl
    exact Subtype.ext (hy.choose_spec.symm.trans (hy'.choose_spec.trans
      (hk.choose_spec.symm.trans hx.choose_spec)))
  exact LinearMap.congr_fun h1 y

end IsRestriction

end SliceDatum.LabelledDatum

namespace DataPath

open SliceDatum.LabelledDatum (isRestriction_id)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}
  {X X' X'' X₀ X₀' : (P.datum s).LabelledDatum lab a}
  {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {b : (ℝ → MonopoleFloer.Field Y) → ℝ}
  {f : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)}

private theorem smul_mapOfMatrix_apply {α β : Type*} [Finite β] (η : ℤˣ) (M : α → β → ℤ) (g : α)
    (g' : β) : (η • mapOfMatrix M) (single g 1) g' = η * M g g' := by
  rw [LinearMap.smul_apply, Finsupp.smul_apply, mapOfMatrix_single_apply, one_mul, Units.smul_def,
    smul_eq_mul]

/-- The counts for fewer allowed pairs. -/
private theorem IsCountMap.exists_of_isVariant (hf : IsCountMap X X' p b f) (h : X₀.IsVariant X)
    (h' : X₀'.IsVariant X') (hX : X₀.allowed ⊆ X.allowed) (hX' : X₀'.allowed ⊆ X'.allowed) :
    ∃ f₀, IsCountMap X₀ X₀' p b f₀ ∧ ∀ {g k g' k'}, (∃ x, g.IsRepresentedBy x ∧ k.IsRepresentedBy x)
      → (∃ x, g'.IsRepresentedBy x ∧ k'.IsRepresentedBy x) →
        f₀ (single g 1) g' = f (single k 1) k' := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨r, r', W, F, hF, η, hW, hη, hp, hr, rfl⟩ := hf
  have : Finite X'.toChange.datum.CriticalClass := X'.isRegular.finite_criticalClass
  have : Finite X₀'.toChange.datum.CriticalClass := X₀'.isRegular.finite_criticalClass
  obtain ⟨W₀, hF₀, hW₀, hr₀⟩ : ∃ (W₀ : (P.still s).Continuation X₀.counted X₀'.counted)
      (_ : F.IsCylindrical W₀), HasTimes W₀ r r' ∧
      ∀ x, (F.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W₀.toEnd x} 0 := by
    obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := h
    obtain ⟨S', hS', hr', l', deg', hc', hm', rfl⟩ := h'
    refine ⟨SpincBundle.Continuation.restrict (c := X₀.toChange) (c' := X₀'.toChange) W,
      SpincBundle.Continuation.isCylindrical_restrict hX hX' hF,
      ⟨hW.map_inl, hW.map_inr⟩, fun x => ?_⟩
    have h1 := SpincBundle.Continuation.withLimits_restrict (W := W) (hc := X₀.isRegular)
      (hc' := X₀'.isRegular) hX hX' (x (.inl ())) (x (.inr ()))
    have h2 : x = SpincBundle.Continuation.limits (x (.inl ())) (x (.inr ())) :=
      funext (Sum.rec (fun _ => rfl) fun _ => rfl)
    exact (hr _).mono fun z hz => ((congrArg (withLimits _) h2).trans h1).subset hz
  obtain ⟨η₀, hη₀⟩ := W₀.exists_isComplexSign fun u hu =>
    SpincBundle.isSmooth_pairs_stretch.2
      (SliceDatum.isSmooth_pairI (SpincBundle.isSmooth_pairs_stretch.1 hu))
  exact ⟨_, ⟨r, r', W₀, F, hF₀, η₀, hW₀, hη₀, hp, hr₀, rfl⟩, fun hg hg' =>
    (smul_mapOfMatrix_apply ..).trans <| (hW₀.smul_clockEntries_eq_of_isVariant h h' hX hX' hW hη₀
      hη hF₀ hF hp.metric_eq_one hp.metric_eq_one (fun _ _ => rfl) (fun _ _ => rfl) hg hg').trans
        (smul_mapOfMatrix_apply ..).symm⟩

/-- **Fewer allowed pairs** at the end: the counts keep the common generators. -/
theorem IsCountMap.comp_isRestriction
    {E : (X'.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X''.toChange.datum.CriticalClass →₀ ℤ)}
    (h : IsCountMap X X' p b f) (hE : X'.IsRestriction X'' E) (hX : X''.allowed ⊆ X'.allowed) :
    IsCountMap X X'' p b (E ∘ₗ f) := by
  obtain ⟨f₀, h1, h2⟩ := h.exists_of_isVariant (isRestriction_id X).1 hE.1.symm subset_rfl hX
  obtain rfl : f₀ = E ∘ₗ f := by
    refine lhom_ext' fun g => LinearMap.ext_ring (Finsupp.ext fun g'' => ?_)
    obtain ⟨x, hx⟩ := g.exists_isRepresentedBy
    obtain ⟨g', h3⟩ := hE.1.symm.exists_isRepresentedBy hX g''
    exact (h2 ⟨x, hx, hx⟩ h3).trans (hE.apply_eq (h3.imp fun _ => And.symm) _).symm
  exact h1

/-- **Fewer allowed pairs** at the beginning: the counts keep the common generators. -/
theorem IsCountMap.isRestriction_comp
    {E : (X₀.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X.toChange.datum.CriticalClass →₀ ℤ)}
    (h : IsCountMap X X' p b f) (hE : X₀.IsRestriction X E) (hX : X₀.allowed ⊆ X.allowed) :
    IsCountMap X₀ X' p b (f ∘ₗ E) := by
  obtain ⟨f₀, h1, h2⟩ := h.exists_of_isVariant hE.1 (isRestriction_id X').1 hX subset_rfl
  obtain rfl : f₀ = f ∘ₗ E := by
    refine lhom_ext' fun g => LinearMap.ext_ring (Finsupp.ext fun g' => ?_)
    obtain ⟨x, hx⟩ := g'.exists_isRepresentedBy
    obtain ⟨k, h3⟩ := hE.1.exists_isRepresentedBy hX g
    exact (h2 h3 ⟨x, hx, hx⟩).trans (congrArg (fun y => f y g') (hE.single_eq h3)).symm
  exact h1

end DataPath

end FurtherProofs.MonopoleKnot
