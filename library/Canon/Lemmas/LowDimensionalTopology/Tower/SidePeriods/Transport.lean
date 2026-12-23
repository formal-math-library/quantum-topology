/-
Periods over the sides under a homeomorphism of the space.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.Basic

/-!
# Transport of periods

A map between two lattice covered sets lifts to the plane, and its translations carry the periods
of maps to the circle back.  If a homeomorphism of space carries one side onto another and both
sides have a single slope, the slope comes back to the slope or to its negative.

## Main results

* `LowDimensionalTopology.Tower.IsLatticeCover.periods_comp`.
* `LowDimensionalTopology.Tower.IsLatticeCover.exists_unit_periods_comp`.
-/

open Set Complex

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The periods of a power are the multiples of the periods. -/
theorem IsLatticeCover.periods_zpow {X : Type*} [TopologicalSpace X] {c : C(ℂ, X)}
    (hc : IsLatticeCover c) (g : C(X, Circle)) (n : ℤ) :
    periods c (g ^ n) = n • periods c g := by
  obtain ⟨φ, hφ⟩ := hc.exists_periodsHom
  have := map_zpow φ g n
  rw [hφ, hφ, ← ofAdd_zsmul] at this
  exact Multiplicative.ofAdd.injective this

/-- **The translations of a lift carry the periods back.** -/
theorem IsLatticeCover.periods_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {c : C(ℂ, X)} {c' : C(ℂ, Y)} (hc : IsLatticeCover c) (hc' : IsLatticeCover c') (h : C(X, Y))
    {F : C(ℂ, ℂ)} (hF : ∀ z, c' (F z) = h (c z)) {m n : ℤ × ℤ}
    (hstep : ∀ z (a b : ℤ), F (z + (a + b * I)) =
      F z + (((a * m.1 + b * n.1 : ℤ) : ℂ) + ((a * m.2 + b * n.2 : ℤ) : ℂ) * I))
    (g : C(Y, Circle)) :
    periods c (g.comp h) = (m.1 * (periods c' g).1 + m.2 * (periods c' g).2,
      n.1 * (periods c' g).1 + n.2 * (periods c' g).2) := by
  obtain ⟨G, hG, hG'⟩ := hc'.exists_lift_periods g
  refine hc.periods_eq (G := G.comp F) ⟨fun z => ?_, fun z a b => ?_⟩
  · simp [hG, hF]
  · simp only [ContinuousMap.comp_apply, hstep, hG']
    push_cast
    ring

variable {E : Type*} [NormedAddCommGroup E] {T A : Set E}

/-- **Slopes go to slopes.**  If a homeomorphism of space carries a side with a single slope to a
side with a single slope, it carries slope to slope, up to sign. -/
theorem IsLatticeCover.exists_unit_periods_comp {c : C(ℂ, T)} (hc : IsLatticeCover c)
    (H : E ≃ₜ E) {c' : C(ℂ, ↥(H '' T))} (hc' : IsLatticeCover c') {u u' : ℤ × ℤ} (hu0 : u ≠ 0)
    (hu : sidePeriods c A = range fun k : ℤ => k • u)
    (hu' : sidePeriods c' (H '' A) = range fun k : ℤ => k • u') :
    ∃ (g' : C(↥(H '' T), Circle)) (p : ℤ), |p| = 1 ∧ periods c' g' = u' ∧
      periods c (g'.comp (H.image T : C(T, ↥(H '' T)))) = p • u := by
  obtain ⟨f', g', hf', hfg', hg'⟩ : u' ∈ sidePeriods c' (H '' A) := hu' ▸ ⟨1, one_zsmul u'⟩
  obtain ⟨f, g, hf, hfg, hg⟩ : u ∈ sidePeriods c A := hu ▸ ⟨1, one_zsmul u⟩
  set h : C(T, ↥(H '' T)) := (H.image T : C(T, ↥(H '' T)))
  set h' : C(↥(H '' T), T) := ((H.image T).symm : C(↥(H '' T), T))
  have hh : ∀ x, h' (h x) = x := fun x => (H.image T).symm_apply_apply x
  have hp : periods c (g'.comp h) ∈ sidePeriods c A :=
    ⟨f' ∘ H, g'.comp h, hf'.comp H.continuous.continuousOn fun x hx => mem_image_of_mem H hx,
      fun x => hfg' _, rfl⟩
  have hq : periods c' (g.comp h') ∈ sidePeriods c' (H '' A) :=
    ⟨f ∘ H.symm, g.comp h', hf.comp H.symm.continuous.continuousOn (by
      rintro _ ⟨x, hx, rfl⟩
      rwa [H.symm_apply_apply]), fun y => hfg (h' y), rfl⟩
  rw [hu] at hp
  rw [hu'] at hq
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  dsimp only at hp hq
  refine ⟨g', p, ?_, hg', hp.symm⟩
  obtain ⟨ψ, hψ⟩ := hc'.periods_eq_zero_iff.1 (show periods c' (g.comp h' / g' ^ q) = 0 by
    rw [hc'.periods_div, hc'.periods_zpow, hg', hq, sub_self])
  have h0 : periods c (g / g'.comp h ^ q) = 0 := hc.periods_eq_zero_iff.2
    ⟨ψ.comp h, fun x => by simp [hψ, hh]⟩
  rw [hc.periods_div, hc.periods_zpow, ← hp, hg, smul_smul, sub_eq_zero] at h0
  have h1 : (1 - q * p) • u = 0 := by rw [sub_smul, one_smul, ← h0, sub_self]
  exact Int.isUnit_iff_abs_eq.1 (IsUnit.of_mul_eq_one_right q
    (sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hu0)).symm)

end LowDimensionalTopology.Tower
