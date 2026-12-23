import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SurfaceSlab
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption
import Canon.Other.Proofs.Lemmas.Topology.BandIsotopy

/-!
# Absorbing the slab of a fixed surface

A homeomorphism that fixes a two-sided middle and a set meeting each of its components fibre by
fibre keeps the two sides. It is isotopic relative to the set to one that is the identity on a
band: insert a growing band, on which the map is the identity, and conjugate by squeezing it away.

Route: Alexander's trick across the band, as along a collar; no uniqueness of bands is used, as
the comparison of two bands is not relative to the boundary.

## Main results

* `Canon.exists_isIsotopicToIdRel_eqOn_band`
* `Canon.CutFrame.exists_isIsotopicToIdRel_eqOn_slab`
-/

noncomputable section

open Set Function Topology Filter
open scoped unitInterval Manifold ContDiff

namespace Canon

variable {C M : Type*} [TopologicalSpace M] {u : C × ℝ → M}

/-- The heights squeezed so that those up to `s` go to zero. -/
private def shrinkHeight (s : I) (t : ℝ) : ℝ :=
  max 0 (min t (2 * (t - s) / (2 - s))) + min 0 (max t (2 * (t + s) / (2 - s)))

/-- The heights other than zero spread apart to those of size above `s`. -/
private def spreadHeight (s : I) (t : ℝ) : ℝ :=
  t + s * (t / |t|) * max 0 (1 - |t| / 2)

private theorem continuous_shrinkHeight :
    Continuous fun p : I × ℝ => shrinkHeight p.1 p.2 := by
  have h : ∀ p : I × ℝ, 2 - (p.1 : ℝ) ≠ 0 := fun p => by linarith [p.1.2.2]
  unfold shrinkHeight
  fun_prop (disch := exact h)

private theorem continuousAt_spreadHeight {p : I × ℝ} (h : p.2 ≠ 0) :
    ContinuousAt (fun p : I × ℝ => spreadHeight p.1 p.2) p := by
  unfold spreadHeight
  fun_prop (disch := simp [h])

private theorem shrinkHeight_eq_self (s : I) (t : ℝ) (ht : 2 ≤ |t|) : shrinkHeight s t = t := by
  have hs : 0 < 2 - (s : ℝ) := by linarith [s.2.2]
  rcases le_abs'.1 ht with h | h
  · have h1 : 2 * (t + s) / (2 - s) ≤ t := by rw [div_le_iff₀ hs]; nlinarith [s.2.1]
    rw [shrinkHeight, max_eq_left ((min_le_left _ _).trans (by linarith)), max_eq_left h1,
      min_eq_right (by linarith), zero_add]
  · have h1 : t ≤ 2 * (t - s) / (2 - s) := by rw [le_div_iff₀ hs]; nlinarith [s.2.1]
    rw [shrinkHeight, min_eq_left h1, max_eq_right (by linarith),
      min_eq_left ((le_max_left _ _).trans' (by linarith)), add_zero]

private theorem spreadHeight_eq_self (s : I) (t : ℝ) (ht : 2 ≤ |t|) : spreadHeight s t = t := by
  rw [spreadHeight, max_eq_left (by linarith), mul_zero, add_zero]

private theorem shrinkHeight_eq_zero_iff (s : I) (t : ℝ) : shrinkHeight s t = 0 ↔ |t| ≤ s := by
  have hs : 0 < 2 - (s : ℝ) := by linarith [s.2.2]
  have hpos : ∀ t : ℝ, (s : ℝ) < t → 0 < min t (2 * (t - s) / (2 - s)) := fun t ht =>
    lt_min (by linarith [s.2.1]) (div_pos (by linarith) hs)
  refine ⟨fun h => le_of_not_gt fun hlt => ?_, fun h => ?_⟩
  · rcases lt_abs.1 hlt with ht | ht
    · rw [shrinkHeight, min_eq_left ((le_max_left t _).trans' (by linarith [s.2.1]))] at h
      linarith [le_max_right (0 : ℝ) (min t (2 * (t - s) / (2 - s))), hpos t ht]
    · rw [shrinkHeight, max_eq_left ((min_le_left t _).trans (by linarith [s.2.1]))] at h
      have : max t (2 * (t + s) / (2 - s)) < 0 :=
        max_lt (by linarith [s.2.1]) (div_neg_of_neg_of_pos (by linarith) hs)
      linarith [min_le_right (0 : ℝ) (max t (2 * (t + s) / (2 - s)))]
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    rw [shrinkHeight,
      max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le)),
      min_eq_left ((le_max_right _ _).trans' (div_nonneg (by linarith) hs.le)), add_zero]

private theorem spreadHeight_shrinkHeight (s : I) (t : ℝ) (ht : (s : ℝ) < |t|) :
    spreadHeight s (shrinkHeight s t) = t := by
  rcases le_or_gt 2 |t| with h2 | h2
  · rw [shrinkHeight_eq_self s t h2, spreadHeight_eq_self s t h2]
  have hs : 0 < 2 - (s : ℝ) := by linarith [s.2.2]
  rcases lt_abs.1 ht with h | h
  · have h0 : 0 < t := by linarith [s.2.1]
    rw [abs_of_pos h0] at h2
    have hle : 2 * (t - s) / (2 - s) ≤ t := by rw [div_le_iff₀ hs]; nlinarith [s.2.1]
    have hpos : 0 < 2 * (t - s) / (2 - s) := div_pos (by linarith) hs
    rw [shrinkHeight, min_eq_right hle, max_eq_right hpos.le,
      min_eq_left ((le_max_left _ _).trans' h0.le), add_zero, spreadHeight, abs_of_pos hpos,
      div_self hpos.ne', max_eq_right (by linarith)]
    field_simp
    ring
  · have h0 : t < 0 := by linarith [s.2.1]
    rw [abs_of_neg h0] at h2
    have hle : t ≤ 2 * (t + s) / (2 - s) := by rw [le_div_iff₀ hs]; nlinarith [s.2.1]
    have hneg : 2 * (t + s) / (2 - s) < 0 := div_neg_of_neg_of_pos (by linarith) hs
    rw [shrinkHeight, max_eq_left ((min_le_left _ _).trans h0.le), max_eq_right hle,
      min_eq_right hneg.le, zero_add, spreadHeight, abs_of_neg hneg, div_neg_self hneg.ne,
      max_eq_right (by linarith)]
    field_simp
    ring

private theorem lt_abs_spreadHeight (s : I) {t : ℝ} (ht : t ≠ 0) :
    (s : ℝ) < |spreadHeight s t| ∧ shrinkHeight s (spreadHeight s t) = t := by
  rcases le_or_gt 2 |t| with h2 | h2
  · rw [spreadHeight_eq_self s t h2, shrinkHeight_eq_self s t h2]
    exact ⟨by linarith [s.2.2], rfl⟩
  have hs : 0 < 2 - (s : ℝ) := by linarith [s.2.2]
  rcases ht.lt_or_gt with h | h
  · have he : spreadHeight s t = t * (2 - s) / 2 - s := by
      rw [spreadHeight, abs_of_neg h, div_neg_self ht,
        max_eq_right (by linarith [abs_of_neg h])]
      ring
    have hlt : spreadHeight s t < -(s : ℝ) := by rw [he]; nlinarith
    refine ⟨lt_abs.2 (.inr (by linarith)), ?_⟩
    have hin : t ≤ 2 * (spreadHeight s t + s) / (2 - s) := le_of_eq (by rw [he]; field_simp; ring)
    have heq : 2 * (spreadHeight s t + s) / (2 - s) = t := by rw [he]; field_simp; ring
    have hle : spreadHeight s t ≤ t := by rw [he]; nlinarith [s.2.1, abs_of_neg h]
    rw [shrinkHeight, heq, max_eq_left ((min_le_left _ _).trans (by linarith [s.2.1])),
      max_eq_right hle, min_eq_right h.le, zero_add]
  · have he : spreadHeight s t = t * (2 - s) / 2 + s := by
      rw [spreadHeight, abs_of_pos h, div_self ht, max_eq_right (by linarith [abs_of_pos h])]
      ring
    have hlt : (s : ℝ) < spreadHeight s t := by rw [he]; nlinarith
    refine ⟨lt_abs.2 (.inl hlt), ?_⟩
    have heq : 2 * (spreadHeight s t - s) / (2 - s) = t := by rw [he]; field_simp; ring
    have hle : t ≤ spreadHeight s t := by rw [he]; nlinarith [s.2.1, abs_of_pos h]
    rw [shrinkHeight, heq, min_eq_right hle, max_eq_right h.le,
      min_eq_left ((le_max_left _ _).trans' (by linarith [s.2.1])), add_zero]

/-- The map of the space that moves the heights of the band by `ρ`. -/
private def bandMap (u : C × ℝ → M) (ρ : I → ℝ → ℝ) (p : I × M) : M :=
  extend u (fun q => u (q.1, ρ p.1 q.2)) id p.2

omit [TopologicalSpace M] in
private theorem bandMap_apply (hu : Injective u) (ρ : I → ℝ → ℝ) (s : I) (z : C) (t : ℝ) :
    bandMap u ρ (s, u (z, t)) = u (z, ρ s t) :=
  hu.extend_apply _ _ _

omit [TopologicalSpace M] in
private theorem bandMap_of_notMem (ρ : I → ℝ → ℝ) (s : I) {x : M} (hx : x ∉ range u) :
    bandMap u ρ (s, x) = x :=
  extend_apply' _ _ _ hx

variable [TopologicalSpace C]

private theorem continuousAt_bandMap_apply (hu : IsOpenEmbedding u) {ρ : I → ℝ → ℝ} {s : I} {z : C}
    {t : ℝ} (hρ : ContinuousAt (uncurry ρ) (s, t)) :
    ContinuousAt (bandMap u ρ) (s, u (z, t)) := by
  refine ((IsOpenEmbedding.id.prodMap hu).continuousAt_iff (x := (s, (z, t)))).1 ?_
  rw [show bandMap u ρ ∘ Prod.map id u = fun q : I × C × ℝ => u (q.2.1, ρ q.1 q.2.2) from
    funext fun q => bandMap_apply hu.injective ρ q.1 q.2.1 q.2.2]
  exact hu.continuous.continuousAt.comp ((continuous_fst.comp continuous_snd).continuousAt.prodMk
    (hρ.comp (f := fun q : I × C × ℝ => (q.1, q.2.2)) (x := (s, (z, t)))
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt))

variable [CompactSpace C]

private theorem continuousAt_bandMap_of_notMem [T2Space M] (hu : IsOpenEmbedding u)
    {ρ : I → ℝ → ℝ} (hρ : ∀ s t, 2 ≤ |t| → ρ s t = t) {s : I} {x : M} (hx : x ∉ range u) :
    ContinuousAt (bandMap u ρ) (s, x) := by
  have hK : IsClosed (u '' (univ ×ˢ Icc (-2) 2)) :=
    ((isCompact_univ.prod isCompact_Icc).image hu.continuous).isClosed
  refine continuous_snd.continuousAt.congr ?_
  filter_upwards [prod_mem_nhds univ_mem (hK.isOpen_compl.mem_nhds fun h => hx
    (image_subset_range _ _ h))] with ⟨r, y⟩ hy
  by_cases hy' : y ∈ range u
  · obtain ⟨⟨z, t⟩, rfl⟩ := hy'
    rw [bandMap_apply hu.injective, hρ r t (not_lt.1 fun h => hy.2 ⟨(z, t),
      ⟨trivial, (abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩, rfl⟩)]
  · rw [bandMap_of_notMem ρ r hy']

/-- A homeomorphism fixing the middle of a band, and the fibres over a set that meets each
component of the middle, keeps near the middle the two sides. -/
private theorem exists_keeps_sides [T2Space C] (hu : IsOpenEmbedding u) (f : M ≃ₜ M)
    (hf₀ : ∀ z, f (u (z, 0)) = u (z, 0))
    (hfix : ∀ z, ∃ a ∈ connectedComponent z, ∀ t, f (u (a, t)) = u (a, t)) :
    ∃ δ > 0, ∀ z t, |t| < δ → ∃ q, u q = f (u (z, t)) ∧ (0 < t → 0 < q.2) ∧ (t < 0 → q.2 < 0) := by
  obtain ⟨A, B, -, hB, hA, hB0, hAB⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℝ)))
    (hu.isOpen_range.preimage (f.continuous.comp hu.continuous)) (by
      rintro ⟨z, t⟩ ⟨-, rfl : t = 0⟩
      exact ⟨(z, 0), (hf₀ z).symm⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hB 0 (hB0 rfl)
  let φ : C × ℝ → C × ℝ := fun q => (q.1, δ / 3 * squashInterval q.2)
  have hφ : IsOpenEmbedding φ :=
    IsOpenEmbedding.id.prodMap ((Homeomorph.mulLeft₀ (δ / 3) (by positivity)).isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp squashInterval.isOpenEmbedding))
  have hr : ∀ q, ∃ w, u w = f (u (φ q)) := fun q => hAB (a := φ q) ⟨hA (mem_univ _), hball (by
    have h3 : |(squashInterval q.2 : ℝ)| < 3 := abs_lt.2 (squashInterval q.2).2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by positivity : 0 < δ / 3)]
    nlinarith)⟩
  choose w hw using hr
  have hwo : IsOpenEmbedding w := IsOpenEmbedding.of_comp w hu
    ((funext hw : u ∘ w = f ∘ u ∘ φ) ▸ f.isOpenEmbedding.comp (hu.comp hφ))
  have hφs : ∀ z t, |t| ≤ 2 → φ (z, t) = (z, δ / 3 * t) := fun z t ht => by
    simp only [φ, squashInterval_of_abs_le ht]
  obtain ⟨ε, hε, hside⟩ := exists_bicollar_sides hwo fun z => hu.injective (by
    rw [hw, hφs z 0 (by norm_num), mul_zero, hf₀])
  have hε' : ∀ z, ε z = false := fun z => by
    obtain ⟨a, ha, hfa⟩ := hfix z
    rw [← hε.apply_eq_of_isPreconnected isPreconnected_connectedComponent ha
      mem_connectedComponent]
    have h := (hside a 1 one_pos).1
    cases hc : ε a
    · rfl
    · rw [hc, if_pos rfl, hu.injective (a₁ := w (a, -1)) (a₂ := (a, δ / 3 * -1))
        (by rw [hw, hφs a _ (by norm_num), hfa])] at h
      linarith [show δ / 3 * -1 = -(δ / 3) by ring]
  refine ⟨δ / 3, by positivity, fun z t ht => ⟨w (z, 3 * t / δ), ?_, fun h0 => ?_, fun h0 => ?_⟩⟩
  · rw [hw, hφs z _ (by
      rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ, abs_mul, abs_of_pos three_pos]; linarith)]
    congr 3
    field_simp
  · simpa [hε' z] using (hside z (3 * t / δ) (by positivity)).1
  · have := (hside z (-(3 * t / δ)) (by
      rw [neg_pos]; exact div_neg_of_neg_of_pos (by linarith) hδ)).2
    simpa [hε' z] using this

open scoped Classical in
/-- The map with a band inserted, on which it is the identity. -/
private def insertBand (u : C × ℝ → M) (f : M → M) (p : I × M) : M :=
  if ∃ z t, |t| ≤ (p.1 : ℝ) ∧ u (z, t) = p.2 then p.2
  else bandMap u spreadHeight (p.1, f (bandMap u shrinkHeight p))

omit [CompactSpace C] [TopologicalSpace M] [TopologicalSpace C] in
private theorem insertBand_band (f : M → M) {s : I} {z : C} {t : ℝ} (ht : |t| ≤ (s : ℝ)) :
    insertBand u f (s, u (z, t)) = u (z, t) :=
  if_pos ⟨z, t, ht, rfl⟩

omit [CompactSpace C] in
/-- Off the band, the squeezed point is not in the middle. -/
private theorem shrink_notMem_middle (hu : IsOpenEmbedding u) {s : I} {x : M}
    (h : ¬ ∃ z t, |t| ≤ (s : ℝ) ∧ u (z, t) = x) (z : C) :
    bandMap u shrinkHeight (s, x) ≠ u (z, 0) := by
  by_cases hx : x ∈ range u
  · obtain ⟨⟨w, t⟩, rfl⟩ := hx
    rw [bandMap_apply hu.injective]
    intro he
    exact h ⟨w, t, (shrinkHeight_eq_zero_iff s t).1 (congrArg Prod.snd (hu.injective he)), rfl⟩
  · rw [bandMap_of_notMem _ _ hx]
    exact fun he => hx ⟨_, he.symm⟩

omit [CompactSpace C] in
/-- Spreading undoes squeezing off the band. -/
private theorem spread_shrink (hu : IsOpenEmbedding u) {s : I} {x : M}
    (h : ¬ ∃ z t, |t| ≤ (s : ℝ) ∧ u (z, t) = x) :
    bandMap u spreadHeight (s, bandMap u shrinkHeight (s, x)) = x := by
  by_cases hx : x ∈ range u
  · obtain ⟨⟨z, t⟩, rfl⟩ := hx
    rw [bandMap_apply hu.injective, bandMap_apply hu.injective,
      spreadHeight_shrinkHeight s t (not_le.1 fun ht => h ⟨z, t, ht, rfl⟩)]
  · rw [bandMap_of_notMem _ _ hx, bandMap_of_notMem _ _ hx]

omit [CompactSpace C] in
/-- Off the middle, squeezing undoes spreading, which leads off the band. -/
private theorem shrink_spread (hu : IsOpenEmbedding u) (s : I) {y : M}
    (h : ∀ z, y ≠ u (z, 0)) :
    bandMap u shrinkHeight (s, bandMap u spreadHeight (s, y)) = y ∧
      ¬ ∃ z t, |t| ≤ (s : ℝ) ∧ u (z, t) = bandMap u spreadHeight (s, y) := by
  by_cases hy : y ∈ range u
  · obtain ⟨⟨z, t⟩, rfl⟩ := hy
    obtain ⟨h1, h2⟩ := lt_abs_spreadHeight s (t := t) fun h0 => h z (by rw [h0])
    rw [bandMap_apply hu.injective, bandMap_apply hu.injective, h2]
    exact ⟨rfl, fun ⟨w, r, hr, he⟩ => by
      rw [show r = _ from congrArg Prod.snd (hu.injective he)] at hr; exact absurd hr (not_le.2 h1)⟩
  · rw [bandMap_of_notMem _ _ hy, bandMap_of_notMem _ _ hy]
    exact ⟨rfl, fun ⟨w, r, _, he⟩ => hy ⟨_, he⟩⟩

omit [CompactSpace C] in
/-- Inserting a band into the inverse inverts. -/
private theorem insertBand_symm (hu : IsOpenEmbedding u) (f : M ≃ₜ M)
    (hf₀ : ∀ z, f (u (z, 0)) = u (z, 0)) (s : I) (x : M) :
    insertBand u f.symm (s, insertBand u f (s, x)) = x := by
  by_cases hx : ∃ z t, |t| ≤ (s : ℝ) ∧ u (z, t) = x
  · obtain ⟨z, t, ht, rfl⟩ := hx
    rw [insertBand_band _ ht, insertBand_band _ ht]
  · have hy : ∀ z, f (bandMap u shrinkHeight (s, x)) ≠ u (z, 0) := fun z he =>
      shrink_notMem_middle hu hx z (f.injective (he.trans (hf₀ z).symm))
    obtain ⟨h1, h2⟩ := shrink_spread hu s hy
    rw [show insertBand u f (s, x) =
      bandMap u spreadHeight (s, f (bandMap u shrinkHeight (s, x))) from if_neg hx]
    refine (if_neg h2).trans ?_
    dsimp only
    rw [h1, f.symm_apply_apply, spread_shrink hu hx]

/-- A map with a band inserted is continuous, jointly with the width. -/
private theorem continuous_insertBand [T2Space M] (hu : IsOpenEmbedding u) (f : M ≃ₜ M)
    (hf₀ : ∀ z, f (u (z, 0)) = u (z, 0))
    {δ : ℝ} (hδ : 0 < δ) (hside : ∀ z t, |t| < δ →
      ∃ q, u q = f (u (z, t)) ∧ (0 < t → 0 < q.2) ∧ (t < 0 → q.2 < 0)) :
    Continuous (insertBand u f) := by
  have hband : IsClosed {p : I × M | ∃ z t, |t| ≤ (p.1 : ℝ) ∧ u (z, t) = p.2} := by
    have hc : IsClosed {q : I × C × ℝ | |q.2.2| ≤ (q.1 : ℝ)} :=
      isClosed_le (by fun_prop) (by fun_prop)
    convert ((IsCompact.of_isClosed_subset (isCompact_univ.prod (isCompact_univ.prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))) hc fun q hq => ⟨trivial, trivial,
        abs_le.1 ((show |q.2.2| ≤ (q.1 : ℝ) from hq).trans q.1.2.2)⟩).image
      (continuous_id.prodMap hu.continuous)).isClosed using 1
    ext ⟨s, x⟩
    constructor
    · rintro ⟨z, t, ht, rfl⟩; exact ⟨(s, z, t), ht, rfl⟩
    · rintro ⟨⟨r, z, t⟩, ht, he⟩
      cases he
      exact ⟨z, t, ht, rfl⟩
  have hspread : ∀ {s : I} {y : M}, (∀ z, y ≠ u (z, 0)) →
      ContinuousAt (bandMap u spreadHeight) (s, y) := fun {s y} hy => by
    by_cases hy' : y ∈ range u
    · obtain ⟨⟨z, t⟩, rfl⟩ := hy'
      exact continuousAt_bandMap_apply hu
        (continuousAt_spreadHeight (p := (s, t)) fun (h0 : t = 0) => hy z (by rw [h0]))
    · exact continuousAt_bandMap_of_notMem hu spreadHeight_eq_self hy'
  have hshrink : Continuous (bandMap u shrinkHeight) :=
      continuous_iff_continuousAt.2 fun ⟨s, x⟩ => by
    by_cases hx : x ∈ range u
    · obtain ⟨⟨z, t⟩, rfl⟩ := hx
      exact continuousAt_bandMap_apply hu continuous_shrinkHeight.continuousAt
    · exact continuousAt_bandMap_of_notMem hu shrinkHeight_eq_self hx
  refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
  by_cases hx : ∃ z t, |t| ≤ (s : ℝ) ∧ u (z, t) = x
  swap
  · refine ((hspread (s := s) fun z he => shrink_notMem_middle hu hx z
      (f.injective (he.trans (hf₀ z).symm))).comp_of_eq (f := fun p : I × M =>
        (p.1, f (bandMap u shrinkHeight p))) (continuous_fst.prodMk
        (f.continuous.comp hshrink)).continuousAt (x := (s, x)) rfl).congr ?_
    filter_upwards [hband.isOpen_compl.mem_nhds hx] with p hp using (if_neg hp).symm
  obtain ⟨z, t, ht, rfl⟩ := hx
  refine ((IsOpenEmbedding.id.prodMap hu).continuousAt_iff (x := (s, (z, t)))).1 ?_
  rcases ht.lt_or_eq with hlt | heq
  · refine (hu.continuous.comp continuous_snd).continuousAt.congr ?_
    filter_upwards [(isOpen_lt (f := fun q : I × C × ℝ => |q.2.2|) (g := fun q => (q.1 : ℝ))
      (by fun_prop) (by fun_prop)).mem_nhds hlt] with q hq
    exact (insertBand_band f (le_of_lt (show |q.2.2| < (q.1 : ℝ) from hq))).symm
  -- at the edge of the band
  let y : I × C × ℝ → M := fun q => f (u (q.2.1, shrinkHeight q.1 q.2.2))
  have hK : Continuous fun q : I × C × ℝ => shrinkHeight q.1 q.2.2 :=
    continuous_shrinkHeight.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hK0 : shrinkHeight s t = 0 := (shrinkHeight_eq_zero_iff s t).2 ht
  have hyc : Continuous y :=
    f.continuous.comp (hu.continuous.comp ((continuous_fst.comp continuous_snd).prodMk hK))
  have hy0 : y (s, (z, t)) = u (z, 0) := by simp only [y, hK0, hf₀]
  classical
  -- the coordinates of the image
  let g : I × C × ℝ → C × ℝ := fun q =>
    if h : ∃ w, u w = y q then h.choose else (z, 0)
  have hg : ∀ᶠ q in 𝓝 (s, (z, t)), u (g q) = y q := by
    filter_upwards [hyc.continuousAt.eventually (hu.isOpen_range.mem_nhds ⟨_, hy0.symm⟩)] with q hq
    simp only [g, dif_pos (show ∃ w, u w = y q from hq)]
    exact (show ∃ w, u w = y q from hq).choose_spec
  have hgt : Tendsto g (𝓝 (s, (z, t))) (𝓝 (z, 0)) := by
    rw [hu.tendsto_nhds_iff]
    exact (hy0 ▸ hyc.tendsto _).congr' (hg.mono fun q hq => hq.symm)
  have hin : insertBand u f (s, u (z, t)) = u (z, t) := insertBand_band f ht
  show Tendsto (insertBand u f ∘ Prod.map id u) (𝓝 (s, (z, t))) (𝓝 (insertBand u f (s, u (z, t))))
  rw [hin]
  -- the heights tend to that of the edge
  have hnum : Tendsto (fun q : I × C × ℝ => if |q.2.2| ≤ (q.1 : ℝ) then q.2.2
      else spreadHeight q.1 (g q).2) (𝓝 (s, (z, t))) (𝓝 t) := by
    have hg2 : Tendsto (fun q => (g q).2) (𝓝 (s, (z, t))) (𝓝 0) :=
      (continuous_snd.tendsto _).comp hgt
    have ht2 : Tendsto (fun q : I × C × ℝ => q.2.2) (𝓝 (s, (z, t))) (𝓝 t) :=
      (continuous_snd.comp continuous_snd).tendsto _
    have hs1 : Tendsto (fun q : I × C × ℝ => (q.1 : ℝ)) (𝓝 (s, (z, t))) (𝓝 (s : ℝ)) :=
      (continuous_subtype_val.comp continuous_fst).tendsto _
    refine Tendsto.if (ht2.mono_left inf_le_left) ?_
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [abs_zero] at heq
      refine Tendsto.mono_left ?_ inf_le_left
      refine squeeze_zero_norm (fun q => ?_) (show Tendsto (fun q : I × C × ℝ =>
        |(g q).2| + (q.1 : ℝ)) _ (𝓝 0) by simpa [← heq] using hg2.abs.add hs1)
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      have h1 : |(g q).2 / (|(g q).2|)| ≤ 1 := by
        rw [abs_div, abs_abs]; exact div_self_le_one _
      rw [abs_mul, abs_mul, abs_of_nonneg q.1.2.1,
        abs_of_nonneg (le_max_left (0 : ℝ) _), mul_assoc]
      exact mul_le_of_le_one_right q.1.2.1 (mul_le_one₀ h1 (le_max_left _ _)
        (max_le zero_le_one (by linarith [abs_nonneg (g q).2])))
    · -- off the band the image is on the side of the point
      have hlim : Tendsto (fun q : I × C × ℝ => (g q).2 + q.1 * (t / |t|) *
          max 0 (1 - |(g q).2| / 2)) (𝓝 (s, (z, t))) (𝓝 t) := by
        have := hg2.add ((hs1.mul_const (t / |t|)).mul (tendsto_const_nhds.max
          ((hg2.abs.div_const 2).const_sub 1) : Tendsto (fun q => max (0 : ℝ) (1 - |(g q).2| / 2))
          _ _))
        simpa [← heq, mul_div_cancel₀ _ (abs_ne_zero.2 ht0)] using this
      refine (hlim.mono_left inf_le_left).congr' ?_
      have hsmall : ∀ᶠ q in 𝓝 (s, (z, t)), |shrinkHeight q.1 q.2.2| < δ :=
        hK.abs.continuousAt.eventually (Iio_mem_nhds (by simpa [hK0] using hδ))
      have hsgn : ∀ᶠ q : I × C × ℝ in 𝓝 (s, (z, t)), 0 < t * q.2.2 :=
        (ht2.const_mul t).eventually (Ioi_mem_nhds (mul_self_pos.2 ht0))
      filter_upwards [eventually_inf_principal.2 (Eventually.of_forall fun q hq => hq),
        (hsmall.and (hsgn.and hg)).filter_mono inf_le_left] with q hq hq'
      obtain ⟨hsm, hsg, hgq⟩ := hq'
      have hout : (q.1 : ℝ) < |q.2.2| := not_le.1 hq
      obtain ⟨w, hw, hpos, hneg⟩ := hside q.2.1 _ hsm
      have hgw : g q = w := hu.injective (hgq.trans hw.symm)
      have hrec := spreadHeight_shrinkHeight q.1 q.2.2 hout
      have hne : shrinkHeight q.1 q.2.2 ≠ 0 := fun h0 =>
        hout.not_ge ((shrinkHeight_eq_zero_iff _ _).1 h0)
      show _ = spreadHeight q.1 (g q).2
      rw [spreadHeight, hgw]
      congr 3
      -- the squeezed height has the sign of the height
      rcases hne.lt_or_gt with hK' | hK'
      · have hq2 : q.2.2 < 0 := by
          rw [← hrec, spreadHeight, abs_of_neg hK', div_neg_self hne]
          nlinarith [q.1.2.1, le_max_left (0 : ℝ) (1 - -shrinkHeight q.1 q.2.2 / 2)]
        have ht' : t < 0 := by
          by_contra h; nlinarith [not_lt.1 h]
        rw [abs_of_neg ht', div_neg_self ht0, abs_of_neg (hneg hK'), div_neg_self (hneg hK').ne]
      · have hq2 : 0 < q.2.2 := by
          rw [← hrec, spreadHeight, abs_of_pos hK', div_self hne]
          nlinarith [q.1.2.1, le_max_left (0 : ℝ) (1 - shrinkHeight q.1 q.2.2 / 2)]
        have ht' : 0 < t := by
          by_contra h; nlinarith [not_lt.1 h]
        rw [abs_of_pos ht', div_self ht0, abs_of_pos (hpos hK'), div_self (hpos hK').ne']
  -- the points
  have hpt : Tendsto (fun q : I × C × ℝ => if |q.2.2| ≤ (q.1 : ℝ) then q.2.1 else (g q).1)
      (𝓝 (s, (z, t))) (𝓝 z) :=
    Tendsto.if (((continuous_fst.comp continuous_snd).tendsto _).mono_left inf_le_left)
      (((continuous_fst.tendsto _).comp hgt).mono_left inf_le_left)
  refine ((hu.continuous.tendsto (z, t)).comp (hpt.prodMk_nhds hnum)).congr' ?_
  filter_upwards [hg] with q hq
  show _ = insertBand u f (q.1, u q.2)
  by_cases hb : |q.2.2| ≤ (q.1 : ℝ)
  · simp only [comp_apply, if_pos hb, insertBand_band f hb]
  · simp only [comp_apply, if_neg hb]
    rw [show insertBand u f (q.1, u q.2) = _ from if_neg (fun ⟨w, r, hr, he⟩ => hb (by
        rwa [← show (w, r) = q.2 from hu.injective he])),
      bandMap_apply hu.injective, show f (u (q.2.1, _)) = u (g q) from hq.symm,
      bandMap_apply hu.injective]

/-- A homeomorphism of a compact space that fixes the middle of a band and a set made up of
fibres of it, which meets each component of the middle, is moved relative to the set to one that
is the identity on the band of half width one. -/
theorem exists_isIsotopicToIdRel_eqOn_band [T2Space M] [CompactSpace M] [T2Space C]
    (hu : IsOpenEmbedding u)
    {A : Set M} (hA : ∀ z t, u (z, t) ∈ A ↔ u (z, 0) ∈ A) {f : M ≃ₜ M} (hfA : EqOn f id A)
    (hf₀ : ∀ z, f (u (z, 0)) = u (z, 0))
    (hmeet : ∀ z, ∃ a ∈ connectedComponent z, u (a, 0) ∈ A) :
    ∃ φ, IsIsotopicToIdRel A φ ∧ ∀ z t, |t| ≤ 1 → f.trans φ (u (z, t)) = u (z, t) := by
  have hfix : ∀ g : M ≃ₜ M, EqOn g id A →
      ∀ z, ∃ a ∈ connectedComponent z, ∀ t, g (u (a, t)) = u (a, t) := fun g hg z => by
    obtain ⟨a, ha, ha'⟩ := hmeet z
    exact ⟨a, ha, fun t => hg ((hA a t).2 ha')⟩
  have hfA' : EqOn f.symm id A := fun x hx => f.symm_apply_eq.2 (hfA hx).symm
  have hf₀' : ∀ z, f.symm (u (z, 0)) = u (z, 0) := fun z => f.symm_apply_eq.2 (hf₀ z).symm
  obtain ⟨δ, hδ, hside⟩ := exists_keeps_sides hu f hf₀ (hfix f hfA)
  obtain ⟨δ', hδ', hside'⟩ := exists_keeps_sides hu f.symm hf₀' (hfix _ hfA')
  have hc := continuous_insertBand hu f hf₀ hδ hside
  have hc' := continuous_insertBand hu f.symm hf₀' hδ' hside'
  let h : I → M ≃ₜ M := fun s =>
    { toFun := fun x => insertBand u f (s, x)
      invFun := fun x => insertBand u f.symm (s, x)
      left_inv := insertBand_symm hu f hf₀ s
      right_inv := fun x => by simpa using insertBand_symm hu f.symm hf₀' s x
      continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hc'.comp (continuous_const.prodMk continuous_id) }
  refine ⟨f.symm.trans (h 1), IsIsotopicToIdRel.of_bijective (fun s x => h s (f.symm x))
    (hc.comp (continuous_fst.prodMk (f.symm.continuous.comp continuous_snd)))
    (fun s => (h s).bijective.comp f.symm.bijective) (fun x => ?_) (fun _ => rfl)
    (fun s x hx => ?_), fun z t ht => ?_⟩
  · show insertBand u f (0, f.symm x) = x
    by_cases hb : ∃ z t, |t| ≤ ((0 : I) : ℝ) ∧ u (z, t) = f.symm x
    · obtain ⟨z, t, ht, he⟩ := hb
      obtain rfl : t = 0 := abs_nonpos_iff.1 (by simpa using ht)
      rw [← he, insertBand_band f ht, ← hf₀ z, he, f.apply_symm_apply]
    · have hK : bandMap u shrinkHeight (0, f.symm x) = f.symm x := by
        by_cases hx : f.symm x ∈ range u
        · obtain ⟨⟨z, t⟩, he⟩ := hx
          rw [← he, bandMap_apply hu.injective]
          congr 2
          simp only [shrinkHeight]
          rcases le_total t 0 with h | h <;> simp [h]
        · exact bandMap_of_notMem _ _ hx
      rw [show insertBand u f (0, f.symm x) = _ from if_neg hb, hK, f.apply_symm_apply]
      by_cases hx : x ∈ range u
      · obtain ⟨⟨z, t⟩, rfl⟩ := hx
        rw [bandMap_apply hu.injective]
        simp [spreadHeight]
      · exact bandMap_of_notMem _ _ hx
  · show insertBand u f (s, f.symm x) = x
    rw [hfA' hx, id]
    by_cases hb : ∃ z t, |t| ≤ (s : ℝ) ∧ u (z, t) = x
    · exact if_pos hb
    · have hKA : bandMap u shrinkHeight (s, x) ∈ A := by
        by_cases hxr : x ∈ range u
        · obtain ⟨⟨z, t⟩, rfl⟩ := hxr
          rw [bandMap_apply hu.injective]
          exact (hA _ _).2 ((hA _ _).1 hx)
        · rwa [bandMap_of_notMem _ _ hxr]
      rw [show insertBand u f (s, x) = _ from if_neg hb, hfA hKA, id, spread_shrink hu hb]
  · show insertBand u f (1, f.symm (f (u (z, t)))) = _
    rw [f.symm_apply_apply]
    exact insertBand_band f (by simpa using ht)

namespace CutFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}

/-- A homeomorphism that fixes the boundary and a surface, each component of which meets the
boundary, is moved relative to the boundary to one that is the identity on the closed unit slab. -/
theorem exists_isIsotopicToIdRel_eqOn_slab (D : CutFrame S) (hS : IsClosed S)
    (hmeet : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty)
    {f : M ≃ₜ M} (hfb : EqOn f id (manifoldBoundary 3 M)) (hfS : EqOn f id S) :
    ∃ φ, IsIsotopicToIdRel (manifoldBoundary 3 M) φ ∧
      EqOn (f.trans φ) id (D.slab '' {p | |(p.2 : ℝ)| ≤ 1}) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  let Q : S × ℝ ≃ₜ S × Ioo (-3 : ℝ) 3 := (Homeomorph.refl S).prodCongr squashInterval
  have hQ : ∀ z (t : Ioo (-3 : ℝ) 3), |(t : ℝ)| ≤ 2 → Q (z, (t : ℝ)) = (z, t) := fun z t ht =>
    Prod.ext rfl (Subtype.ext (squashInterval_of_abs_le ht))
  have h0 : ∀ z : S, D.slab (Q (z, 0)) = z := fun z =>
    (congrArg D.slab (hQ z ⟨0, by norm_num⟩ (by norm_num))).trans (D.slab_zero z)
  obtain ⟨φ, hφ, hband⟩ := exists_isIsotopicToIdRel_eqOn_band (u := D.slab ∘ Q) (f := f)
    (D.isOpenEmbedding.comp Q.isOpenEmbedding) (A := manifoldBoundary 3 M)
    (fun z t => (D.slab_mem_boundary (Q (z, t))).trans (D.slab_mem_boundary (Q (z, 0))).symm) hfb
    (fun z => by rw [comp_apply, h0]; exact hfS z.2) fun z => by
      obtain ⟨a, ha, hab⟩ := hmeet z z.2
      rw [connectedComponentIn_eq_image z.2] at ha
      obtain ⟨a, ha, rfl⟩ := ha
      exact ⟨a, ha, by rwa [comp_apply, h0]⟩
  refine ⟨φ, hφ, ?_⟩
  rintro _ ⟨⟨z, t⟩, ht, rfl⟩
  have := hband z t ht
  rwa [comp_apply, hQ z t ((show |(t : ℝ)| ≤ 1 from ht).trans one_le_two)] at this

end CutFrame

end Canon

end
