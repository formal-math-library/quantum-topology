/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.PhaseFunctions
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Moduli

/-!
# Flat phases over the moduli space

A flat circle bundle over the moduli space of flat connections is trivial. Here such a bundle is
given by its phases: functions on the moduli space with values in the circle, one near every class,
whose quotients are continuous, and phases along the smooth curves of representations that come from
these functions near the irreducible classes.

## Main results

* `QuantumRep.BundleMaps.exists_flat_phase`: the global phase.
-/

open FurtherTheory.Faithful FlatConnection Filter QuantumRep.SUn Set Topology

namespace QuantumRep.BundleMaps

variable {g n : ℕ} {d : ZMod n}

/-- **Flat phases are trivial.** If the phases `u m` near the classes `m` have continuous quotients,
and the phases along smooth curves of representations are constant multiples of those near an
irreducible class, then some phase on the whole moduli space is near every class a continuous
multiple of the given one, which is constant near an irreducible class. -/
theorem exists_flat_phase (h : HasPhaseFunctions g n d) (hg : 2 ≤ g) (hn : 0 < n)
    {Ph : (ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)) → (ℝ → Circle) → Prop}
    {O : SpecialUnitaryModuli g n d → Set (SpecialUnitaryModuli g n d)}
    {u : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d → Circle}
    (hO : ∀ m, IsOpen (O m)) (hmO : ∀ m, m ∈ O m)
    (hu : ∀ m m', ContinuousOn (fun x => u m x / u m' x) (O m ∩ O m'))
    (hPh : ∀ γ, IsSmoothCurve γ →
      Continuous (fun t => (Quotient.mk'' (γ t) : SpecialUnitaryModuli g n d)) ∧
        ∃ e, Ph γ e ∧ ∀ m t, Quotient.mk'' (γ t) ∈ O m →
          ContinuousAt (fun s => e s / u m (Quotient.mk'' (γ s))) t)
    (hirr : ∀ m ∈ irreducibleModuli g n d, ∀ γ e, Ph γ e → ∀ t, Quotient.mk'' (γ t) ∈ O m →
      ∀ᶠ s in 𝓝 t, e s / u m (Quotient.mk'' (γ s)) = e t / u m (Quotient.mk'' (γ t))) :
    ∃ b : SpecialUnitaryModuli g n d → Circle, ∀ m,
      (∀ᶠ x in 𝓝 m, ContinuousAt (fun x => b x / u m x) x) ∧
        (m ∈ irreducibleModuli g n d → ∀ᶠ x in 𝓝 m, b x / u m x = b m / u m m) := by
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have := compactSpace_moduli (g := g) (n := n) (d := d)
  have := h.locallyConnectedSpace
  -- two phases that are constant multiples of those along curves
  have key {W : Set (SpecialUnitaryModuli g n d)} (hW : IsOpen W)
      {A B : SpecialUnitaryModuli g n d → Circle} (hAB : ContinuousOn (fun x => A x / B x) W)
      (hA : ∀ γ e, IsSmoothCurve γ → Ph γ e → ∀ t, Quotient.mk'' (γ t) ∈ W ∩ irreducibleModuli g n d
        → ∀ᶠ s in 𝓝 t, e s / A (Quotient.mk'' (γ s)) = e t / A (Quotient.mk'' (γ t)))
      (hB : ∀ γ e, IsSmoothCurve γ → Ph γ e → ∀ t, Quotient.mk'' (γ t) ∈ W ∩ irreducibleModuli g n d
        → ∀ᶠ s in 𝓝 t, e s / B (Quotient.mk'' (γ s)) = e t / B (Quotient.mk'' (γ t)))
      {x : SpecialUnitaryModuli g n d} (hx : x ∈ W) : ∀ᶠ y in 𝓝 x, A y / B y = A x / B x := by
    refine h.eventually_eq x W (hW.mem_nhds hx) _ hAB fun γ hγ t ht => ?_
    obtain ⟨-, e, he, -⟩ := hPh γ hγ
    filter_upwards [hA γ e hγ he t ht, hB γ e hγ he t ht] with s h1 h2
    rw [← div_div_div_cancel_left _ _ (e s), h1, h2, div_div_div_cancel_left]
  -- phases near every class
  have hloc (m : SpecialUnitaryModuli g n d) := h.exists_function m (O m) ((hO m).mem_nhds (hmO m))
    (fun γ e' => ∃ e, Ph γ e ∧ e' = fun s => e s / u m (Quotient.mk'' (γ s)))
    (fun γ hγ hγO => by
      obtain ⟨-, e, he, hc⟩ := hPh γ hγ
      exact ⟨_, continuous_iff_continuousAt.2 fun t => hc m t (hγO t), e, he, rfl⟩)
    fun m' hm' => ⟨O m', (hO m').mem_nhds (hmO m'), fun x => u m' x / u m x, by
      rintro γ _ ⟨e, he, rfl⟩ t ht
      filter_upwards [hirr m' hm'.2 γ e he t ht] with s hs
      simpa only [div_div_div_cancel_right] using hs⟩
  choose O' hO' G hG hGe using hloc
  let W (m : SpecialUnitaryModuli g n d) := O m ∩ interior (O' m)
  have hW (m) : IsOpen (W m) := (hO m).inter isOpen_interior
  have hmW (m) : m ∈ W m := ⟨hmO m, mem_interior_iff_mem_nhds.2 (hO' m)⟩
  have hGW (m) : ContinuousOn (G m) (W m) := (hG m).mono fun x hx => interior_subset hx.2
  let β (m x : SpecialUnitaryModuli g n d) := u m x * G m x
  have hβ (m) (γ e) (hγ : IsSmoothCurve γ) (he : Ph γ e) (t)
      (ht : Quotient.mk'' (γ t) ∈ W m ∩ irreducibleModuli g n d) :
      ∀ᶠ s in 𝓝 t, e s / β m (Quotient.mk'' (γ s)) = e t / β m (Quotient.mk'' (γ t)) := by
    filter_upwards [hGe m γ _ ⟨e, he, rfl⟩ t (hPh γ hγ).1.continuousAt
      ⟨interior_subset ht.1.2, ht.2⟩] with s hs
    simpa only [β, div_div] using hs
  obtain ⟨b, hb⟩ := exists_flatSection (isFlatAcyclic_moduli hg hn) hW hmW (β := β)
    fun m m' p hp => key ((hW m).inter (hW m')) (by
      simp only [β, mul_div_mul_comm]
      exact ((hu m m').mono fun x hx => ⟨hx.1.1, hx.2.1⟩).mul
        (((hGW m).mono inter_subset_left).div' ((hGW m').mono inter_subset_right)))
      (fun γ e hγ he t ht => hβ m γ e hγ he t ⟨ht.1.1, ht.2⟩)
      (fun γ e hγ he t ht => hβ m' γ e hγ he t ⟨ht.1.2, ht.2⟩) hp
  have hbG (m x) : b x / u m x = b x / β m x * G m x := by
    rw [div_mul_eq_mul_div, mul_div_mul_right_eq_div]
  refine ⟨b, fun m => ⟨?_, fun hm => ?_⟩⟩
  · filter_upwards [(hW m).mem_nhds (hmW m)] with x hx
    refine (((continuousAt_const (y := b x / β m x)).mul
      ((hGW m).continuousAt ((hW m).mem_nhds hx)))).congr ?_
    filter_upwards [hb m x hx] with y hy
    rw [hbG, hy]
    rfl
  · have h1 := key (hW m) (A := β m) (B := u m) (by simpa only [β, mul_div_cancel_left] using hGW m)
      (hβ m) (fun γ e _ he t ht => hirr m hm γ e he t ht.1.1) (hmW m)
    filter_upwards [hb m m (hmW m), h1] with x hx hx'
    rw [← div_mul_div_cancel (b x) (β m x), hx, hx', div_mul_div_cancel]

end QuantumRep.BundleMaps
