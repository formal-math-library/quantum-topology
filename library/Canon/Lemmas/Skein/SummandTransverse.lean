/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.LiftCrossing
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.TangleSummand

/-!
# Vertical transversality over a summand of the surface

Let `j : S₁ → S` be the inclusion of a summand of the surface `S` (`Skein.IsSummand`), for
instance one of the two surfaces of a disjoint union.  A stated tangle of `S` that is vertically
transverse to the members of a family of sets of interior points at once has a part over `S₁`,
and this part, with whatever states on its ends, is vertically transverse to the parts of these
sets in `S₁` at once.

## Main statement

* `Skein.IsSummand.isJointlyVerticallyTransverse_of_eq_preimage`: a stated tangle of the summand
  with the bands of the part of a jointly transverse tangle is jointly transverse.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o₁ : Manifold.Orientation I S₁} {o : Manifold.Orientation I S} {j : S₁ → S} {r : S → S₁}

/-- **Joint transversality over a summand.**  Let `j : S₁ → S` be the inclusion of a summand of
the surface `S` whose boundary points are exactly the points that go to boundary points, and let
the stated tangle `T` of `S` be vertically transverse to the sets `c k` at once, none of which
meets the boundary.  Every stated tangle of `S₁` whose bands are the preimage of the bands of `T`
is vertically transverse to the preimages of the sets `c k` at once. -/
theorem IsSummand.isJointlyVerticallyTransverse_of_eq_preimage [T2Space S₁]
    (h : IsSummand o₁ o j r) (hb : j ⁻¹' I.boundary S = I.boundary S₁) {ι : Type*}
    {c : ι → Set S} (hcb : ∀ k, Disjoint (c k) (I.boundary S))
    {T : StatedSurfaceTangle I S} (hT : T.IsJointlyVerticallyTransverse c)
    {T₁ : StatedSurfaceTangle I S₁} (hB : T₁.1.1 = Prod.map j id ⁻¹' T.1.1) :
    T₁.IsJointlyVerticallyTransverse fun k => j ⁻¹' c k := by
  obtain ⟨n, m, cl, a, σ, hp, hT1, hk⟩ := hT
  obtain ⟨k, k', e, e', hinj, hinj', hmem, hmem', hsurj, hsurj'⟩ :=
    hp.1.exists_enumerations h.isClopen_range_prodMap
  have hp₁ := h.isTangleParam_corestrict hp hinj hinj' hmem hmem'
  rw [hb] at hp₁
  have hB₁ : T₁.1.1 = bandSystemSet (fun i => Prod.map r (id : ℝ → ℝ) ∘ cl (e i))
      (fun i => Prod.map r (id : ℝ → ℝ) ∘ a (e' i)) := by
    rw [hB, congrArg Prod.fst hT1, h.bandSystemSet_corestrict hmem hmem' hsurj hsurj']
  obtain ⟨σ₁, hσ₁⟩ := T₁.exists_labels_of_bands_eq hp₁ hB₁
  have hinj₀ : ∀ (κ : ι) (x y : S₁), j x = j y → j x ∈ c κ → x = y := fun _ x y hxy _ =>
    h.injective hxy
  refine ⟨k, k', _, _, σ₁, hp₁, Prod.ext hB₁ hσ₁, fun κ => ⟨fun i p hp2 hpc => ?_,
    fun i p hpr hpc => ?_, StatedTangle.eq_of_snd_eq_of_fst_eq_preimage (hinj₀ κ) hB (hk κ).2.2⟩⟩
  · have hcov : ∀ q, Prod.map j (id : ℝ → ℝ) (Prod.map r (id : ℝ → ℝ) (cl (e i) q)) =
        cl (e i) q := fun q => h.prodMap_retraction (hmem i q)
    refine IsVerticalCrossing.of_prodMap_comp_eq (ρ := id) h.contMDiff (hinj₀ κ) hp2 hpc
      (hasDerivAt_id _) one_ne_zero (Filter.Eventually.of_forall fun t s _ => hcov (t, s)) ?_
    refine (hk κ).1 (e i) p hp2 ?_
    rw [← hcov p]
    exact hpc
  · have hcov : ∀ q ∈ bandRect, Prod.map j (id : ℝ → ℝ) (Prod.map r (id : ℝ → ℝ)
        (a (e' i) q)) = a (e' i) q := fun q hq => h.prodMap_retraction (hmem' i q hq)
    have hpc' : (a (e' i) p).1 ∈ c κ := by
      rw [← hcov p hpr]
      exact hpc
    -- the parameter is not at an end of the rectangle
    have hp1 : p.1 ∈ Ioo (0 : ℝ) 1 := by
      have hne : ∀ t ∈ ({0, 1} : Set ℝ), p.1 ≠ t := by
        intro t ht hpt
        have hbd : (a (e' i) (t, p.2)).1 ∈ I.boundary S := (hp.2.1 (e' i) t ht p.2 hpr.2).1
        have hpe : p = (t, p.2) := Prod.ext hpt rfl
        rw [← hpe] at hbd
        exact Set.disjoint_left.1 (hcb κ) hpc' hbd
      exact ⟨lt_of_le_of_ne hpr.1.1 fun h0 => hne 0 (by simp) h0.symm,
        lt_of_le_of_ne hpr.1.2 fun h1 => hne 1 (by simp) h1⟩
    refine IsVerticalCrossing.of_prodMap_comp_eq (ρ := id) h.contMDiff (hinj₀ κ) hpr.2 hpc
      (hasDerivAt_id _) one_ne_zero ?_ ((hk κ).2.1 (e' i) p hpr hpc')
    filter_upwards [Ioo_mem_nhds hp1.1 hp1.2] with t ht s hs
    exact hcov (t, s) ⟨⟨ht.1.le, ht.2.le⟩, hs⟩

end Skein
