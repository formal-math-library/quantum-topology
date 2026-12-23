/-
Isotopic foams with dots differ by an isotopy of space-time with compact support.
-/
import Canon.Lemmas.GaugeAnalysis.FoamIsotopy.Flattening
import Canon.Lemmas.WebFoams.Isotopy.Cutoff
import Canon.Lemmas.WebFoams.Move

/-!
# Isotopies of foams with compact support

An isotopy of foams with dots is made the identity to infinite order at the ends of the slab, by a
clock that changes neither the foams nor the dots. Then it extends to space-time, and its velocity
is cut off away from the track of the foam.

## Main results

* `WebFoams.exists_isSupportedFamily_of_isIsotopic`: the isotopy of space-time.
* `WebFoams.exists_isMove_of_isIsotopic`: its last map.
-/

open Set Filter InstantonWeb GaugeAnalysis.FoamIsotopy FurtherTheorems.DottedFoams
open scoped ContDiff Topology

noncomputable section

namespace WebFoams

/-- Clocks that differ from the time only near the ends do not change a foam. -/
theorem _root_.InstantonWeb.Foam.eventually_clock_mem_iff {K₀ K₁ : Web} (F : Foam K₀ K₁) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      (clock ε t, x) ∈ F.carrier ↔ (t, x) ∈ F.carrier := by
  obtain ⟨a, ha, h⟩ := F.exists_collar
  filter_upwards [Ioo_mem_nhdsGT (lt_min ha one_half_pos)] with ε hε t ht x
  have h1 : ε < a := hε.2.trans_le (min_le_left _ _)
  exact mem_clock_iff F hε.1 (hε.2.trans_le (min_le_right _ _))
    (fun t x h0 h2 => (h t x).1 h0 (by linarith)) (fun t x h2 h0 => (h t x).2 (by linarith) h0) ht x

/-- Clocks that differ from the time only near the ends do not change a finite set of inner
events. -/
theorem eventually_clock_mem_iff {D : Set SpaceTime} (hD : D.Finite)
    (hD' : ∀ q ∈ D, 0 < q.1 ∧ q.1 < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (clock ε t, x) ∈ D ↔ (t, x) ∈ D := by
  have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ D, ε < q.1 ∧ q.1 < 1 - ε := by
    refine (eventually_all_finite hD).2 fun q hq => ?_
    obtain ⟨h0, h1⟩ := hD' q hq
    filter_upwards [Ioo_mem_nhdsGT (lt_min h0 (sub_pos.2 h1))] with ε hε
    exact ⟨hε.2.trans_le (min_le_left _ _), by linarith [hε.2.trans_le (min_le_right _ _)]⟩
  filter_upwards [h, Ioo_mem_nhdsGT (one_half_pos (α := ℝ))] with ε hε ⟨h0, h1⟩ t ht x
  by_cases hI : t ∈ Icc ε (1 - ε)
  · rw [clock_of_mem h0 hI]
  refine iff_of_false (fun hx => ?_) fun hx => hI ⟨(hε _ hx).1.le, (hε _ hx).2.le⟩
  have hm := (strictMonoOn_clock h0 h1).monotoneOn
  rcases lt_or_ge t ε with h2 | h2
  · have h3 := hm ht ⟨h0.le, by linarith⟩ h2.le
    rw [clock_of_mem h0 ⟨le_rfl, by linarith⟩] at h3
    exact h3.not_gt (hε _ hx).1
  · have h3 := hm ⟨by linarith, by linarith⟩ ht (lt_of_not_ge fun h3 => hI ⟨h2, h3⟩).le
    rw [clock_of_mem h0 ⟨by linarith, le_rfl⟩] at h3
    exact h3.not_gt (hε _ hx).2

section Flatten

variable {ε : ℝ} {h k : ℝ × SpaceTime → SpaceTime}

/-- The flattened family starts at the identity if the family does. -/
private theorem flatten_zero (hε : 0 < ε) (hε' : ε < 1 / 2) (H : IsSlabFamily h k)
    (h0 : ∀ q ∈ Foam.slab, h (0, q) = q) (q : SpaceTime) : flatten ε h (0, q) = q := by
  by_cases hq : q.1 ∈ Icc (0 : ℝ) 1
  · have e : h (atClock ε (0, q)) = (clock ε q.1, q.2) := h0 _ (atClock_mem hε hε' (0, q)).2
    simp only [flatten, if_pos hq]
    rw [e]
    exact Prod.ext (clockInv_clock hε hε' hq) rfl
  · exact flatten_of_not_mem hε hε' H 0 fun h => hq (Ioo_subset_Icc_self h)

/-- The flattened family carries `X` onto `Y` if the family does and the clock changes neither. -/
private theorem flatten_mem_iff (hε : 0 < ε) (hε' : ε < 1 / 2) (H : IsSlabFamily h k) (s : ℝ)
    {X Y : Set SpaceTime} (hX : X ⊆ Foam.slab) (hY : Y ⊆ Foam.slab)
    (cX : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (clock ε t, x) ∈ X ↔ (t, x) ∈ X)
    (cY : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (clock ε t, x) ∈ Y ↔ (t, x) ∈ Y)
    (hXY : (fun q => h (s, q)) '' X = Y) (q : SpaceTime) : flatten ε h (s, q) ∈ Y ↔ q ∈ X := by
  by_cases hq : q.1 ∈ Icc (0 : ℝ) 1
  · have hm : (clock ε q.1, q.2) ∈ Foam.slab := (atClock_mem hε hε' (s, q)).2
    obtain ⟨h1, h2⟩ := clock_clockInv hε hε' (H.mapsTo_left s _ hm).1
    simp only [flatten, if_pos hq, atClock]
    rw [← cY _ h1, h2, ← hXY]
    refine Iff.trans ?_ (cX q.1 hq q.2)
    refine ⟨?_, fun hq => ⟨_, hq, rfl⟩⟩
    rintro ⟨z, hz, e⟩
    have := congrArg (fun y => k (s, y)) (show h (s, z) = h (s, (clock ε q.1, q.2)) from e)
    rw [H.left_inv s z (hX hz), H.left_inv s _ hm] at this
    rwa [← this]
  · rw [flatten_of_not_mem hε hε' H s fun h => hq (Ioo_subset_Icc_self h)]
    exact iff_of_false (fun h => hq (hY h).1) fun h => hq (hX h).1

end Flatten

variable {K₀ K₁ : Web} {F F' : DottedFoam K₀ K₁}

/-- **Isotopic foams with dots differ by an isotopy of space-time with compact support.** It is the
identity outside the open slab, and its last map carries the first foam onto the second and the
dots of the first onto those of the second. -/
theorem exists_isSupportedFamily_of_isIsotopic (hF : F.IsIsotopic F') :
    ∃ Θ : ℝ → SpaceTime → SpaceTime, Manifold.IsSupportedFamily univ Θ ∧
      (∀ s q, q.1 ∉ Ioo (0 : ℝ) 1 → Θ s q = q) ∧
      (∀ q, Θ 1 q ∈ F'.foam.carrier ↔ q ∈ F.foam.carrier) ∧ ∀ q, Θ 1 q ∈ F'.dots ↔ q ∈ F.dots := by
  obtain ⟨h, k, hh, hk, hs, h0, hfoam, hdots⟩ := hF
  have H : IsSlabFamily h k := isSlabFamily_of_isotopy hh hk hs
  have hd : ∀ G : DottedFoam K₀ K₁, ∀ q ∈ G.dots, 0 < q.1 ∧ q.1 < 1 := fun G q hq =>
    ⟨(G.isFacetPoint q hq).1, (G.isFacetPoint q hq).2.1⟩
  have hmem : ∀ q ∈ F.dots, h (1, q) ∈ F'.dots := fun q hq => by
    rw [← hdots]
    exact ⟨q, hq, rfl⟩
  obtain ⟨f, g, hf, hg, hinv, hout, hf0, hcar, hfd⟩ := exists_flat_of_isSlabFamily H h0 hfoam
    F.finite_dots fun q hq => ⟨hd F q hq, hd F' _ (hmem q hq)⟩
  have hfdots : ∀ q, f (1, q) ∈ F'.dots ↔ q ∈ F.dots := fun q => by
    refine ⟨fun hq => ?_, fun hq => by rw [hfd q hq]; exact hmem q hq⟩
    rw [← hdots] at hq
    obtain ⟨p, hp, e⟩ := hq
    have e' : f (1, p) = f (1, q) := (hfd p hp).trans e
    have hpq : p = q := by rw [← (hinv 1 p).1, e', (hinv 1 q).1]
    exact hpq ▸ hp
  obtain ⟨Θ, hΘ, hK, hfix⟩ := Manifold.exists_isSupportedFamily_eqOn hf hg hinv hf0
    F.foam.isCompact_carrier
  -- on subsets of the foam both isotopies end with the same map
  have key : ∀ X ⊆ F.foam.carrier, ∀ Y : Set SpaceTime, (∀ q, f (1, q) ∈ Y ↔ q ∈ X) →
      ∀ q, Θ 1 q ∈ Y ↔ q ∈ X := fun X hX Y hXY q => by
    refine ⟨fun hq => ?_, fun hq => (hK q (hX hq)).symm ▸ (hXY q).2 hq⟩
    have hp := (hXY (g (1, Θ 1 q))).1 (by rwa [(hinv 1 _).2])
    have e := (hK _ (hX hp)).trans (hinv 1 (Θ 1 q)).2
    exact (hΘ.bijective 1).1 e ▸ hp
  have hdot : ∀ G : DottedFoam K₀ K₁, G.dots ⊆ G.foam.carrier := fun G q hq => by
    obtain ⟨φ, hp, hφ, -, -, hm⟩ := (G.isFacetPoint q hq).2.2
    exact (hm q hp).2 (by simp [hφ, facetModel])
  exact ⟨Θ, hΘ, fun s q hq => hfix q (fun s => hout s q hq) s,
    key _ subset_rfl _ hcar, key _ (hdot F) _ hfdots⟩

/-- **Isotopic foams with dots differ by a diffeomorphism of space-time with compact support** that
keeps the orientation. -/
theorem exists_isMove_of_isIsotopic (hF : F.IsIsotopic F') :
    ∃ h k, IsMove F F' h k ∧ ∀ q, 0 < (fderiv ℝ h q).det := by
  obtain ⟨Θ, hΘ, hfix, hfoam, hdots⟩ := exists_isSupportedFamily_of_isIsotopic hF
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  refine ⟨Θ 1, Θ' 1, ⟨hΘ.contDiff 1, hΘ'.contDiff 1, fun q => (hinv 1 q).1, fun q => (hinv 1 q).2,
    hfix 1, ?_, hfoam, hdots⟩, hΘ.det_fderiv_pos 1⟩
  obtain ⟨-, -, -, C, hC, -, hout⟩ := hΘ
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  exact ⟨R + 1, fun q hq => hout 1 q fun h => by linarith [hR q h, norm_snd_le q]⟩

end WebFoams
