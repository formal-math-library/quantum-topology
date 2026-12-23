/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.Wall.StripSlice
import Canon.Lemmas.Skein.BandGermSlice

/-!
# Slices of a family of germs of tangles

Let `C u`, `A u`, `u ∈ [0, 1]`, be a smooth family of germs of tangles with ends
(`Skein.KRel.IsTangleGermFamily`).  If the time `u` of the family is made to depend on the
parameter of the core, as `u = a + w * σ s` on the closed cores and `u = a + w * ρ t` on the
arcs, with fixed profiles `σ`, `ρ` with values in `[0, 1]`, the hybrid maps are again a germ of a
tangle as soon as the slope `w` is small, uniformly in the base time `a` and in a compact family
of profiles (`Skein.KRel.IsTangleGermFamily.exists_pos_forall_isTangleGerm_slice`).  This is the
version with ends of `Skein.exists_pos_forall_isBandGerm_slice`, which gives the closed
components.

For the arcs the maps are read as the slices of one map with the three parameters `(w, a, v)`,
smooth on the product of the parameters with the strip `[0, 1] × ℝ` (`Skein.KRel.sliceMap`).  For
`w = 0` the slice is `A a`; the injectivity of the differential along the cores and the embedding
of the cores are open conditions in the parameters near a compact set, by the slice lemmas within
the strip of `Canon/Lemmas/Skein/Wall/StripSlice.lean`.  The closed cores stay off the arcs by
compactness.  The ends of a hybrid are ends of the family at times which differ by at most `w`;
the component of the end locus under an end does not change in time, so ends over one component
keep distinct heights when `w` is small.

## Main results

* `Skein.KRel.exists_pos_forall_injective_mfderivWithin_slice`,
  `Skein.KRel.exists_pos_forall_arc_injective_slice`: hybrids of small slope of a family of arcs
  are immersed along their cores, which are embedded and pairwise disjoint.
* `Skein.KRel.exists_pos_forall_closed_ne_arc_slice`: the hybrid closed cores do not meet the
  hybrid arcs.
* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_end_eq_of_abs_sub_le`: ends at nearby times
  over one component of the end locus have distinct heights.
* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_isTangleGerm_slice`: the hybrids are germs of
  tangles.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KRel

/-! ### Two compactness principles and the time of a hybrid -/

/-- A continuous positive function on a compact set has a positive lower bound. -/
theorem exists_pos_forall_le_of_isCompact {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (hK : IsCompact K) {h : Y → ℝ} (hh : ContinuousOn h K) (h0 : ∀ y ∈ K, 0 < h y) :
    ∃ ε > 0, ∀ y ∈ K, ε ≤ h y := by
  rcases K.eq_empty_or_nonempty with hempty | hne
  · exact ⟨1, one_pos, fun y hy => absurd hy (hempty ▸ notMem_empty y)⟩
  · obtain ⟨z, hz, hzmin⟩ := hK.exists_isMinOn hne hh
    exact ⟨h z, h0 z hz, fun y hy => hzmin hy⟩

/-- A set which is a neighbourhood within `D` of every point of a compact set `K` contains the
points of `D` at a small distance from `K`. -/
theorem exists_pos_forall_mem_of_mem_nhdsWithin {Y : Type*} [PseudoMetricSpace Y] {K D Q : Set Y}
    (hK : IsCompact K) (hQ : ∀ x ∈ K, Q ∈ 𝓝[D] x) :
    ∃ δ > 0, ∀ x ∈ D, ∀ y ∈ K, dist x y < δ → x ∈ Q := by
  choose! U hUo hUsub using fun x hx => mem_nhdsWithin.1 (hQ x hx)
  have hsub : K ⊆ ⋃ x ∈ K, U x := fun x hx => mem_biUnion hx (hUsub x hx).1
  obtain ⟨δ, hδ, hδsub⟩ := hK.exists_thickening_subset_open
    (isOpen_biUnion fun x hx => hUo x hx) hsub
  refine ⟨δ, hδ, fun x hxD y hy hxy => ?_⟩
  have hx : x ∈ Metric.thickening δ K := Metric.mem_thickening_iff.2 ⟨y, hy, hxy⟩
  obtain ⟨x₀, hx₀, hxU⟩ := mem_iUnion₂.1 (hδsub hx)
  exact (hUsub x₀ hx₀).2 ⟨hxU, hxD⟩

/-- The time of a hybrid lies in `[0, 1]`. -/
theorem add_mul_mem_Icc {a w r : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) (haw : a + w ≤ 1)
    (hr : r ∈ Icc (0 : ℝ) 1) : a + w * r ∈ Icc a (a + w) ∧ a + w * r ∈ Icc (0 : ℝ) 1 := by
  have h1 := mul_nonneg hw hr.1
  have h2 := mul_le_of_le_one_right hw hr.2
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-! ### Hybrids of arcs -/

section Arc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ}

/-- The hybrids of a family `A u` of maps of the strip, read as one map with the three
parameters `(w, a, v)`: the time of the family is `a + w * ρ v j t` at the point `(t, s)`. -/
def sliceMap (A : ℝ → Fin m → ℝ × ℝ → M) (ρ : ℝ → Fin m → ℝ → ℝ) (j : Fin m)
    (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) : M :=
  A (x.1.2.1 + x.1.1 * ρ x.1.2.2 j x.2.1) j x.2

/-- The map of the hybrids is smooth on the product of the parameters with the strip. -/
theorem contMDiffOn_sliceMap {A : ℝ → Fin m → ℝ × ℝ → M} {ρ : ℝ → Fin m → ℝ → ℝ}
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => A q.1 j q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hρ : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => ρ q.1 j q.2) (j : Fin m) :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ × ℝ) × (ℝ × ℝ)) I ∞ (sliceMap A ρ j)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
  have hρj : ContDiff ℝ ∞ fun x : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => ρ x.1.2.2 j x.2.1 :=
    (hρ j).comp ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).prodMk
      (contDiff_fst.comp contDiff_snd))
  have hmap : ContDiff ℝ ∞ fun x : (ℝ × ℝ × ℝ) × (ℝ × ℝ) =>
      ((x.1.2.1 + x.1.1 * ρ x.1.2.2 j x.2.1, x.2) : ℝ × ℝ × ℝ) :=
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).add
      ((contDiff_fst.comp contDiff_fst).mul hρj)).prodMk contDiff_snd
  exact (hA j).comp (contMDiff_iff_contDiff.2 hmap).contMDiffOn fun x hx => ⟨mem_univ _, hx.2⟩

variable [IsManifold I ∞ M]

/-- **Hybrids of small slope are immersed along the cores.**  Let `A u` be a jointly smooth
family of maps of the strip whose differentials within the strip are injective along the cores,
for `u` in `[0, 1]`, and let `ρ v j` be smooth profiles with values in `[0, 1]` on `[0, 1]`.
For a small slope `w` the hybrids `(t, s) ↦ A (a + w * ρ v j t) j (t, s)` have the same
property. -/
theorem exists_pos_forall_injective_mfderivWithin_slice {A : ℝ → Fin m → ℝ × ℝ → M}
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => A q.1 j q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (A u j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)))
    {ρ : ℝ → Fin m → ℝ → ℝ} (hρ : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => ρ q.1 j q.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a w v : ℝ, a ∈ Icc (0 : ℝ) 1 → 0 ≤ w → w ≤ ε → v ∈ Icc (0 : ℝ) 1 →
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I
        (fun q : ℝ × ℝ => A (a + w * ρ v j q.1) j q) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)) := by
  have hj : ∀ j : Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ a w v : ℝ, a ∈ Icc (0 : ℝ) 1 → 0 ≤ w → w ≤ ε →
      v ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I
        (fun q : ℝ × ℝ => A (a + w * ρ v j q.1) j q) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)) := by
    intro j
    have hΦ := contMDiffOn_sliceMap hA hρ j
    set Q : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) := {x | Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => sliceMap A ρ j (x.1, q))
        (Icc (0 : ℝ) 1 ×ˢ univ) x.2)} with hQ
    set K₀ : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) :=
      ({0} ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) ×ˢ (Icc 0 1 ×ˢ {0}) with hK₀
    have hK₀c : IsCompact K₀ :=
      (isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)).prod
        (isCompact_Icc.prod isCompact_singleton)
    have hnhds : ∀ x ∈ K₀, Q ∈ 𝓝[univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)] x := by
      rintro ⟨⟨w, a, v⟩, t, s⟩ ⟨⟨hw, ha, -⟩, ht, hs⟩
      have hw0 : w = 0 := hw
      have hs0 : s = 0 := hs
      subst hw0 hs0
      refine eventually_injective_mfderivWithin_slice_prod uniqueDiffOn_strip hΦ
        (x₀ := ((0, a, v), (t, (0 : ℝ)))) ⟨mem_univ _, ht, mem_univ _⟩ ?_
      have e : (fun q : ℝ × ℝ => sliceMap A ρ j ((0, a, v), q)) = A a j := by
        funext q
        simp only [sliceMap, zero_mul, add_zero]
      rw [e]
      exact himm a ha j t ht
    obtain ⟨δ, hδ, hδQ⟩ := exists_pos_forall_mem_of_mem_nhdsWithin hK₀c hnhds
    refine ⟨δ / 2, by positivity, fun a w v ha hw hwδ hv t ht => ?_⟩
    have hd : dist (((w, a, v), (t, 0)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) ((0, a, v), (t, 0)) < δ := by
      have : dist (((w, a, v), (t, 0)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) ((0, a, v), (t, 0)) = |w| := by
        simp [Prod.dist_eq]
      rw [this, abs_of_nonneg hw]
      linarith
    exact hδQ ((w, a, v), (t, 0)) ⟨mem_univ _, ht, mem_univ _⟩ ((0, a, v), (t, 0))
      ⟨⟨rfl, ha, hv⟩, ht, rfl⟩ hd
  choose ε hε hεi using hj
  obtain ⟨δ₁, hδ₁, hδ₁i⟩ := NormalBand.exists_pos_forall_le ε hε
  exact ⟨δ₁, hδ₁, fun a w v ha hw hwδ hv j t ht =>
    hεi j a w v ha hw (hwδ.trans (hδ₁i j)) hv t ht⟩

/-- **Hybrids of small slope have embedded, pairwise disjoint cores.**  Let `A u` be a jointly
smooth family of maps of the strip into a Hausdorff manifold which, for `u` in `[0, 1]`, are
immersed along the cores and have embedded, pairwise disjoint cores, and let `ρ v j` be smooth
profiles.  For a small slope `w` the cores of the hybrids
`(t, s) ↦ A (a + w * ρ v j t) j (t, s)` are embedded and pairwise disjoint. -/
theorem exists_pos_forall_arc_injective_slice [T2Space M] {A : ℝ → Fin m → ℝ × ℝ → M}
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => A q.1 j q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (A u j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      A u j (t, 0) = A u j' (t', 0) → j = j' ∧ t = t')
    {ρ : ℝ → Fin m → ℝ → ℝ} (hρ : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => ρ q.1 j q.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a w v : ℝ, a ∈ Icc (0 : ℝ) 1 → 0 ≤ w → w ≤ ε → v ∈ Icc (0 : ℝ) 1 →
      ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        A (a + w * ρ v j t) j (t, 0) = A (a + w * ρ v j' t') j' (t', 0) → j = j' ∧ t = t' := by
  -- the product of the parameters with the strip, as a space
  set D : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) := univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ) with hD
  have hDc : IsClosed D := isClosed_univ.prod (isClosed_Icc.prod isClosed_univ)
  set Ψ : Fin m → D → (ℝ × ℝ × ℝ) × M := fun j x => (x.1.1, sliceMap A ρ j x.1) with hΨ
  have hΨc : ∀ j, Continuous (Ψ j) := fun j =>
    (continuous_fst.comp continuous_subtype_val).prodMk
      (continuousOn_iff_continuous_domRestrict.1 (contMDiffOn_sliceMap hA hρ j).continuousOn)
  set K : Set D := Subtype.val ⁻¹'
    ((Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) ×ˢ (Icc 0 1 ×ˢ {0})) with hKdef
  have hK : IsCompact K := hDc.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
      (isCompact_Icc.prod isCompact_singleton))
  set h : D → ℝ := fun x => |x.1.1.1| with hh
  have hhc : Continuous h :=
    (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).abs
  have h0 : ∀ i j, ∀ x ∈ K, ∀ y ∈ K, h x ≤ 0 → h y ≤ 0 → Ψ i x = Ψ j y →
      i = j ∧ ∃ (_ : ℤ) (U : Set D), IsOpen U ∧ InjOn (Ψ i) U ∧ x ∈ U ∧ y ∈ U := by
    rintro i j ⟨⟨⟨w, a, v⟩, t, s⟩, hxD⟩ ⟨⟨-, ha, -⟩, ht, hs⟩ ⟨⟨⟨w', a', v'⟩, t', s'⟩, hyD⟩
      ⟨-, ht', hs'⟩ hw hw' heq
    have hs0 : s = 0 := hs
    have hs0' : s' = 0 := hs'
    have hw0 : w = 0 := abs_nonpos_iff.1 hw
    have hw0' : w' = 0 := abs_nonpos_iff.1 hw'
    subst hs0 hs0' hw0 hw0'
    simp only [hΨ, Prod.mk.injEq] at heq
    obtain ⟨⟨-, haa, hvv⟩, hcc⟩ := heq
    subst haa hvv
    simp only [sliceMap, zero_mul, add_zero] at hcc
    obtain ⟨hij, htt⟩ := hinj a ha i j t ht t' ht' hcc
    subst htt
    have hslice0 : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I
        (fun q : ℝ × ℝ => sliceMap A ρ i ((0, a, v), q)) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)) := by
      have e : (fun q : ℝ × ℝ => sliceMap A ρ i ((0, a, v), q)) = A a i := by
        funext q
        simp only [sliceMap, zero_mul, add_zero]
      rw [e]
      exact himm a ha i t ht
    obtain ⟨U₀, hU₀, hU₀inj⟩ := exists_nhds_injOn_prodMk_of_injective_mfderivWithin_slice_prod
      uniqueDiffOn_strip convex_strip (contMDiffOn_sliceMap hA hρ i)
      (x₀ := ((0, a, v), (t, (0 : ℝ)))) ⟨mem_univ _, ht, mem_univ _⟩ hslice0
    obtain ⟨U, hUU₀, hUo, hU⟩ := mem_nhds_iff.1 hU₀
    refine ⟨hij, 0, Subtype.val ⁻¹' U, hUo.preimage continuous_subtype_val, ?_, hU, hU⟩
    intro p hp q hq hpq
    exact Subtype.ext (hU₀inj ⟨hUU₀ hp, p.2⟩ ⟨hUU₀ hq, q.2⟩ hpq)
  obtain ⟨ε₀, hε₀, hmain⟩ := NormalBand.exists_pos_forall_injOn_shift hΨc
    (τ := fun _ x => x) (fun _ => continuous_id) hK hhc h0
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun a w v ha hw hwε hv j j' t ht t' ht' heq => ?_⟩
  have hwε₀ : w ≤ ε₀ := hwε.trans (min_le_left _ _)
  have hw1 : w ≤ 1 := hwε.trans (min_le_right _ _)
  obtain ⟨hjj, -, U, -, hUinj, hxU, hyU⟩ := hmain j j'
    ⟨((w, a, v), (t, 0)), mem_univ _, ht, mem_univ _⟩ ⟨⟨⟨hw, hw1⟩, ha, hv⟩, ht, rfl⟩
    ⟨((w, a, v), (t', 0)), mem_univ _, ht', mem_univ _⟩ ⟨⟨⟨hw, hw1⟩, ha, hv⟩, ht', rfl⟩
    (by simp only [hh, abs_of_nonneg hw]; exact hwε₀)
    (by simp only [hh, abs_of_nonneg hw]; exact hwε₀)
    (by simp only [hΨ, sliceMap, Prod.mk.injEq, true_and]; exact heq)
  subst hjj
  have hpair := hUinj hxU hyU (by simp only [hΨ, sliceMap, Prod.mk.injEq, true_and]; exact heq)
  exact ⟨rfl, (Prod.mk.inj (Prod.mk.inj (congrArg Subtype.val hpair)).2).1⟩

end Arc

/-! ### Closed cores against arcs, and the heights of the ends -/

section Apart

variable {M : Type*} [TopologicalSpace M] {n m : ℕ}

/-- **Hybrids of small slope keep the closed cores off the arcs.**  Let `C u`, `A u` be jointly
continuous families of closed curves (of period `1`) and of arcs which do not meet for `u` in
`[0, 1]`, in a Hausdorff space.  For a small slope `w` the hybrid closed curves
`s ↦ C (a + w * σ v i s) i (s, 0)` do not meet the hybrid arcs
`t ↦ A (a + w * ρ v j t) j (t, 0)`. -/
theorem exists_pos_forall_closed_ne_arc_slice [T2Space M] {C : ℝ → Fin n → ℝ × ℝ → M}
    {A : ℝ → Fin m → ℝ × ℝ → M}
    (hC : ∀ i, Continuous fun q : ℝ × ℝ × ℝ => C q.1 i q.2)
    (hCper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, C u i (s + 1, t) = C u i (s, t))
    (hA : ∀ j, ContinuousOn (fun q : ℝ × ℝ × ℝ => A q.1 j q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s j, ∀ t ∈ Icc (0 : ℝ) 1, C u i (s, 0) ≠ A u j (t, 0))
    {σ : ℝ → Fin n → ℝ → ℝ} {ρ : ℝ → Fin m → ℝ → ℝ}
    (hσ : ∀ i, Continuous fun q : ℝ × ℝ => σ q.1 i q.2)
    (hper : ∀ v i s, σ v i (s + 1) = σ v i s)
    (hσ01 : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s, σ v i s ∈ Icc (0 : ℝ) 1)
    (hρ : ∀ j, Continuous fun q : ℝ × ℝ => ρ q.1 j q.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a w v : ℝ, 0 ≤ a → 0 ≤ w → w ≤ ε → a + w ≤ 1 → v ∈ Icc (0 : ℝ) 1 →
      ∀ i s j, ∀ t ∈ Icc (0 : ℝ) 1,
        C (a + w * σ v i s) i (s, 0) ≠ A (a + w * ρ v j t) j (t, 0) := by
  have hij : ∀ p : Fin n × Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ a w v : ℝ, a ∈ Icc (0 : ℝ) 1 → 0 ≤ w →
      w ≤ ε → v ∈ Icc (0 : ℝ) 1 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        C (a + w * σ v p.1 s) p.1 (s, 0) ≠ A (a + w * ρ v p.2 t) p.2 (t, 0) := by
    rintro ⟨i, j⟩
    -- the two cores as continuous maps of the parameters `((w, a, v), (s, t))`
    set F : (ℝ × ℝ × ℝ) × (ℝ × ℝ) → M := fun x =>
      C (x.1.2.1 + x.1.1 * σ x.1.2.2 i x.2.1) i (x.2.1, 0) with hF
    set G : (ℝ × ℝ × ℝ) × (ℝ × ℝ) → M := fun x =>
      A (x.1.2.1 + x.1.1 * ρ x.1.2.2 j (projIcc (0 : ℝ) 1 zero_le_one x.2.2)) j
        (projIcc (0 : ℝ) 1 zero_le_one x.2.2, 0) with hG
    have hFc : Continuous F := by
      have h1 : Continuous fun x : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => σ x.1.2.2 i x.2.1 :=
        (hσ i).comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
          (continuous_fst.comp continuous_snd))
      exact (hC i).comp ((((continuous_fst.comp (continuous_snd.comp continuous_fst)).add
        ((continuous_fst.comp continuous_fst).mul h1))).prodMk
          ((continuous_fst.comp continuous_snd).prodMk continuous_const))
    have hGc : Continuous G := by
      have hp : Continuous fun x : (ℝ × ℝ × ℝ) × (ℝ × ℝ) =>
          (projIcc (0 : ℝ) 1 zero_le_one x.2.2 : ℝ) :=
        continuous_subtype_val.comp (continuous_projIcc.comp (continuous_snd.comp continuous_snd))
      have h1 : Continuous fun x : (ℝ × ℝ × ℝ) × (ℝ × ℝ) =>
          ρ x.1.2.2 j (projIcc (0 : ℝ) 1 zero_le_one x.2.2) :=
        (hρ j).comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk hp)
      exact (hA j).comp_continuous ((((continuous_fst.comp (continuous_snd.comp
        continuous_fst)).add ((continuous_fst.comp continuous_fst).mul h1))).prodMk
          (hp.prodMk continuous_const))
        fun x => ⟨mem_univ _, (projIcc (0 : ℝ) 1 zero_le_one x.2.2).2, mem_univ _⟩
    set Z : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) :=
      ((Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) ∩ {x | F x = G x} with hZ
    have hZc : IsCompact Z :=
      ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
        (isCompact_Icc.prod isCompact_Icc)).inter_right (isClosed_eq hFc hGc)
    have hZpos : ∀ x ∈ Z, 0 < |x.1.1| := by
      rintro ⟨⟨w, a, v⟩, s, t⟩ ⟨⟨⟨-, ha, -⟩, -, ht⟩, heq⟩
      rw [abs_pos]
      rintro rfl
      simp only [hF, hG, mem_ofPred_eq, zero_mul, add_zero, projIcc_of_mem zero_le_one ht] at heq
      exact hne a ha i s j t ht heq
    obtain ⟨ε, hε, hεle⟩ := exists_pos_forall_le_of_isCompact hZc
      (continuous_fst.comp continuous_fst).abs.continuousOn hZpos
    refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos,
      fun a w v ha hw hwε hv s hs t ht heq => ?_⟩
    have hmem : (((w, a, v), (s, t)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) ∈ Z := by
      refine ⟨⟨⟨⟨hw, hwε.trans (min_le_right _ _)⟩, ha, hv⟩, hs, ht⟩, ?_⟩
      simp only [hF, hG, mem_ofPred_eq, projIcc_of_mem zero_le_one ht]
      exact heq
    have h1 : ε ≤ |w| := hεle _ hmem
    have h2 : w ≤ ε / 2 := hwε.trans (min_le_left _ _)
    rw [abs_of_nonneg hw] at h1
    linarith
  choose ε hε hεi using hij
  obtain ⟨δ, hδ, hδle⟩ := NormalBand.exists_pos_forall_le ε hε
  refine ⟨δ, hδ, fun a w v ha hw hwδ haw hv i s j t ht => ?_⟩
  have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  -- reduction of the parameter of the closed core to `[0, 1]`
  have hs₀ := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) 0 s
  rw [zero_add] at hs₀
  have hσs : σ v i (toIcoMod (one_pos : (0 : ℝ) < 1) 0 s) = σ v i s :=
    NormalBand.periodic_toIcoMod (c := σ v i) (hper v i) one_pos s
  have hu := (add_mul_mem_Icc ha hw haw (hσ01 v hv i s)).2
  have hCs : C (a + w * σ v i s) i (toIcoMod (one_pos : (0 : ℝ) < 1) 0 s, 0) =
      C (a + w * σ v i s) i (s, 0) :=
    NormalBand.periodic_toIcoMod (c := fun s' : ℝ => C (a + w * σ v i s) i (s', 0))
      (fun s' => hCper _ hu i s' 0) one_pos s
  rw [← hCs, ← hσs]
  exact hεi (i, j) a w v ha1 hw (hwδ.trans (hδle _)) hv _ ⟨hs₀.1, hs₀.2.le⟩ t ht

variable {S : Type*} [TopologicalSpace S]

/-- Along a continuous path in a set `X`, the component in `X` of the point does not change. -/
theorem connectedComponentIn_eq_of_continuous {X : Set S} {x : ℝ → S} (hx : Continuous x)
    (hX : ∀ u ∈ Icc (0 : ℝ) 1, x u ∈ X) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    connectedComponentIn X (x u) = connectedComponentIn X (x 0) := by
  have hT : IsPreconnected (x '' Icc (0 : ℝ) 1) := isPreconnected_Icc.image _ hx.continuousOn
  have h0 : x 0 ∈ x '' Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
  have hsub : x '' Icc (0 : ℝ) 1 ⊆ X := by
    rintro _ ⟨u', hu', rfl⟩
    exact hX u' hu'
  exact (connectedComponentIn_eq (hT.subset_connectedComponentIn h0 hsub ⟨u, hu, rfl⟩)).symm

/-- **The heights of two ends stay apart for nearby times.**  Let `x u`, `x' u` be two points
of `S × ℝ` over a set `X`, depending continuously on `u`, which for no `u` in `[0, 1]` lie over
the same component of `X` at the same height.  Then `x u` and `x' u'` do not lie over the same
component of `X` at the same height when the times `u`, `u'` in `[0, 1]` are close. -/
theorem exists_pos_forall_height_ne {X : Set S} {x x' : ℝ → S × ℝ} (hx : Continuous x)
    (hx' : Continuous x') (hX : ∀ u ∈ Icc (0 : ℝ) 1, (x u).1 ∈ X)
    (hX' : ∀ u ∈ Icc (0 : ℝ) 1, (x' u).1 ∈ X)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1,
      connectedComponentIn X (x u).1 = connectedComponentIn X (x' u).1 → (x u).2 ≠ (x' u).2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - u'| ≤ δ →
      connectedComponentIn X (x u).1 = connectedComponentIn X (x' u').1 →
        (x u).2 ≠ (x' u').2 := by
  have hc : ∀ u ∈ Icc (0 : ℝ) 1,
      connectedComponentIn X (x u).1 = connectedComponentIn X (x 0).1 := fun u hu =>
    connectedComponentIn_eq_of_continuous (x := fun u => (x u).1) (continuous_fst.comp hx) hX hu
  have hc' : ∀ u ∈ Icc (0 : ℝ) 1,
      connectedComponentIn X (x' u).1 = connectedComponentIn X (x' 0).1 := fun u hu =>
    connectedComponentIn_eq_of_continuous (x := fun u => (x' u).1) (continuous_fst.comp hx') hX'
      hu
  by_cases h0 : connectedComponentIn X (x 0).1 = connectedComponentIn X (x' 0).1
  · -- the two points lie over one component at all times: their heights differ at equal times
    have hne' : ∀ u ∈ Icc (0 : ℝ) 1, (x u).2 ≠ (x' u).2 := fun u hu =>
      hne u hu (by rw [hc u hu, hc' u hu]; exact h0)
    set Z : Set (ℝ × ℝ) :=
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p | (x p.1).2 = (x' p.2).2} with hZ
    have hZc : IsCompact Z := (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_eq (continuous_snd.comp (hx.comp continuous_fst))
        (continuous_snd.comp (hx'.comp continuous_snd)))
    have hZpos : ∀ p ∈ Z, 0 < |p.1 - p.2| := by
      intro p hp
      obtain ⟨⟨hu, -⟩, heq⟩ := hp
      rw [abs_pos, sub_ne_zero]
      intro h
      have h2 : (x' p.2).2 = (x' p.1).2 := by rw [h]
      exact hne' p.1 hu (Eq.trans heq h2)
    obtain ⟨ε, hε, hεle⟩ := exists_pos_forall_le_of_isCompact hZc
      (continuous_fst.sub continuous_snd).abs.continuousOn hZpos
    refine ⟨ε / 2, half_pos hε, fun u hu u' hu' huu _ heq => ?_⟩
    have h1 : ε ≤ |u - u'| := hεle (u, u') ⟨⟨hu, hu'⟩, heq⟩
    linarith
  · refine ⟨1, one_pos, fun u hu u' hu' _ hcomp _ => h0 ?_⟩
    rw [← hc u hu, ← hc' u' hu']
    exact hcomp

end Apart

/-! ### Hybrids of a family of germs of tangles -/

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}
  {n m : ℕ}

/-- **The ends of a family of germs of tangles stay apart for nearby times.**  For times `u`,
`u'` in `[0, 1]` which are close, two ends, one of the germ at the time `u` and one of the germ at
the time `u'`, which lie over one component of `X` at the same height are the same end. -/
theorem IsTangleGermFamily.exists_pos_forall_end_eq_of_abs_sub_le
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleGermFamily I X C A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - u'| ≤ δ →
      ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
        connectedComponentIn X (A u j (t, 0)).1 = connectedComponentIn X (A u' j' (t', 0)).1 →
        (A u j (t, 0)).2 = (A u' j' (t', 0)).2 → j = j' ∧ t = t' := by
  have h01 : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    · exact left_mem_Icc.2 zero_le_one
    · exact right_mem_Icc.2 zero_le_one
  have hcont : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), Continuous fun u : ℝ => A u j (t, 0) :=
    fun j t ht => (h.contMDiffOn j).continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) fun u => ⟨mem_univ _, h01 t ht, mem_univ _⟩
  -- the two ends of an arc, indexed by `Bool`
  obtain ⟨e, he⟩ : ∃ e : Bool → ℝ, ∀ b, e b = if b then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hemem : ∀ b, e b ∈ ({0, 1} : Set ℝ) := fun b => by
    rw [he]
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have heinj : Function.Injective e := by
    intro b b' hbb
    rw [he, he] at hbb
    cases b <;> cases b' <;> simp_all
  have hesurj : ∀ t ∈ ({0, 1} : Set ℝ), ∃ b, e b = t := by
    rintro t (rfl | rfl)
    · exact ⟨false, by rw [he]; rfl⟩
    · exact ⟨true, by rw [he]; rfl⟩
  have hpair : ∀ p : (Fin m × Bool) × (Fin m × Bool), ∃ δ : ℝ, 0 < δ ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - u'| ≤ δ →
        connectedComponentIn X (A u p.1.1 (e p.1.2, 0)).1 =
          connectedComponentIn X (A u' p.2.1 (e p.2.2, 0)).1 →
        (A u p.1.1 (e p.1.2, 0)).2 = (A u' p.2.1 (e p.2.2, 0)).2 → p.1 = p.2 := by
    rintro ⟨⟨j, b⟩, j', b'⟩
    by_cases hsame : (j, b) = (j', b')
    · exact ⟨1, one_pos, fun _ _ _ _ _ _ _ => hsame⟩
    · obtain ⟨δ, hδ, hδne⟩ := exists_pos_forall_height_ne (X := X)
        (hcont j (e b) (hemem b)) (hcont j' (e b') (hemem b'))
        (fun u hu => ((h.isTangleGerm hu).end_vertical j (e b) (hemem b) 0).2)
        (fun u hu => ((h.isTangleGerm hu).end_vertical j' (e b') (hemem b') 0).2)
        fun u hu hcomp hheight => by
          obtain ⟨hj, hb⟩ := (h.isTangleGerm hu).end_height j j' (e b) (hemem b) (e b')
            (hemem b') hcomp hheight
          exact hsame (Prod.ext hj (heinj hb))
      exact ⟨δ, hδ, fun u hu u' hu' huu hcomp hheight =>
        absurd hheight (hδne u hu u' hu' huu hcomp)⟩
  choose δ hδ hδp using hpair
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ := NormalBand.exists_pos_forall_le δ hδ
  refine ⟨δ₀, hδ₀, fun u hu u' hu' huu j j' t ht t' ht' hcomp hheight => ?_⟩
  obtain ⟨b, rfl⟩ := hesurj t ht
  obtain ⟨b', rfl⟩ := hesurj t' ht'
  have hp := hδp ((j, b), (j', b')) u hu u' hu' (huu.trans (hδ₀le _)) hcomp hheight
  exact ⟨(Prod.mk.inj hp).1, congrArg e (Prod.mk.inj hp).2⟩

/-- **Slices of small slope of a family of germs of tangles are germs of tangles.**
Let `C u`, `A u` be a smooth family of germs of tangles, and let `σ v i` (of period `1`) and
`ρ v j`, for `v` in `[0, 1]`, be smooth profile functions on the parameter lines of the closed
cores and of the arcs, depending smoothly on `v`, with values in `[0, 1]` (for the arcs: on
`[0, 1]`).  Then there is `w₀ > 0` such that for every time `a ≥ 0`, every `0 ≤ w ≤ w₀` with
`a + w ≤ 1` and every `v` in `[0, 1]` the hybrid maps
`(s, t) ↦ C (a + w * σ v i s) i (s, t)` and `(t, s) ↦ A (a + w * ρ v j t) j (t, s)`, in which the
time of the family depends on the parameter of the core, form a germ of a tangle.  The profiles
are fixed and the slope `w` is small: a bound on the step of the time alone would not do. -/
theorem IsTangleGermFamily.exists_pos_forall_isTangleGerm_slice [T2Space S] [IsManifold I ∞ S]
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleGermFamily I X C A) {σ : ℝ → Fin n → ℝ → ℝ} {ρ : ℝ → Fin m → ℝ → ℝ}
    (hσ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 i q.2)
    (hper : ∀ v i s, σ v i (s + 1) = σ v i s)
    (hσ01 : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s, σ v i s ∈ Icc (0 : ℝ) 1)
    (hρ : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => ρ q.1 j q.2)
    (hρ01 : ∀ v ∈ Icc (0 : ℝ) 1, ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ρ v j s ∈ Icc (0 : ℝ) 1) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ a w v : ℝ, 0 ≤ a → 0 ≤ w → w ≤ w₀ → a + w ≤ 1 → v ∈ Icc (0 : ℝ) 1 →
      IsTangleGerm I X (fun i q => C (a + w * σ v i q.1) i q)
        (fun j q => A (a + w * ρ v j q.1) j q) := by
  have himm0 := fun u hu => (h.isTangleGerm (u := u) hu).injective_mfderivWithin
  obtain ⟨w₁, hw₁, hclosed⟩ := exists_pos_forall_isBandGerm_slice h.contMDiff
    (fun u hu => (h.isTangleGerm hu).closed) hσ hper hσ01
  obtain ⟨w₂, hw₂, himm⟩ := exists_pos_forall_injective_mfderivWithin_slice h.contMDiffOn
    himm0 hρ
  obtain ⟨w₃, hw₃, hinj⟩ := exists_pos_forall_arc_injective_slice h.contMDiffOn himm0
    (fun u hu => (h.isTangleGerm hu).arc_injective) hρ
  obtain ⟨w₄, hw₄, hne⟩ := exists_pos_forall_closed_ne_arc_slice
    (fun i => (h.contMDiff i).continuous) (fun u hu => (h.isTangleGerm hu).closed.2.1)
    (fun j => (h.contMDiffOn j).continuousOn) (fun u hu => (h.isTangleGerm hu).closed_ne_arc)
    (fun i => (hσ i).continuous) hper hσ01 fun j => (hρ j).continuous
  obtain ⟨w₅, hw₅, hend⟩ := h.exists_pos_forall_end_eq_of_abs_sub_le
  refine ⟨min (min (min w₁ w₂) (min w₃ w₄)) w₅,
    lt_min (lt_min (lt_min hw₁ hw₂) (lt_min hw₃ hw₄)) hw₅, fun a w v ha hw hw₀ haw hv => ?_⟩
  have hww₁ : w ≤ w₁ :=
    hw₀.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hww₂ : w ≤ w₂ :=
    hw₀.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hww₃ : w ≤ w₃ :=
    hw₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hww₄ : w ≤ w₄ :=
    hw₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hww₅ : w ≤ w₅ := hw₀.trans (min_le_right _ _)
  have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have h01 : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    · exact left_mem_Icc.2 zero_le_one
    · exact right_mem_Icc.2 zero_le_one
  have hu := fun j t (ht : t ∈ Icc (0 : ℝ) 1) =>
    add_mul_mem_Icc ha hw haw (hρ01 v hv j t ht)
  exact
    { closed := hclosed a w v ha hw hww₁ haw hv
      contMDiffOn := fun j =>
        contMDiffOn_slice_prod (contMDiffOn_sliceMap h.contMDiffOn hρ j) (w, a, v)
      injective_mfderivWithin := fun j t ht => himm a w v ha1 hw hww₂ hv j t ht
      arc_injective := fun j j' t ht t' ht' heq => hinj a w v ha1 hw hww₃ hv j j' t ht t' ht' heq
      closed_ne_arc := fun i s j t ht => hne a w v ha hw hww₄ haw hv i s j t ht
      mem_boundary_iff := fun j t ht s =>
        (h.isTangleGerm (hu j t ht).2).mem_boundary_iff j t ht s
      end_vertical := fun j t ht s =>
        (h.isTangleGerm (hu j t (h01 t ht)).2).end_vertical j t ht s
      end_upward := fun j t ht => (h.isTangleGerm (hu j t (h01 t ht)).2).end_upward j t ht
      end_height := fun j j' t ht t' ht' hcomp hheight => by
        have h1 := hu j t (h01 t ht)
        have h2 := hu j' t' (h01 t' ht')
        refine hend _ h1.2 _ h2.2 ?_ j j' t ht t' ht' hcomp hheight
        rw [abs_le]
        constructor <;> linarith [h1.1.1, h1.1.2, h2.1.1, h2.1.2] }

end Main

end Skein.KRel
