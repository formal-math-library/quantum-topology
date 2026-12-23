/-
Loops of nearby levels pushed to one level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandFlow
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Fillings

/-!
# Pushing a level onto a nearby one

A flow of unit speed across a band, slowed to nothing at the two sides of the band, gives a map of
the whole space that sends a level of the band to the middle one and each of its two sides into
the same side of the middle level. A curve of a map of the plane in a level is thus seen in the
middle level, with the sets in which it can be filled.

## Main results

* `Manifold3.SeifertIsotopy.exists_push_to_middle`
* `Manifold3.SeifertIsotopy.exists_pushed_loop`

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Function

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] {h : M → ℝ} {Θ : ℝ → M → M} {u δ t : ℝ}

/-- **The push.** Above `K`, a level of the band goes to the middle one, each side to its side. -/
theorem exists_push_to_middle (hh : Continuous h) (hΘ : Thin.IsBandFlow h Θ u δ)
    (ht : |t - u| ≤ δ / 2) {K : Set M} (hK : ∀ x ∈ K, h x < u - δ) :
    ∃ G : C(M, M), MapsTo G ({x | h x ≤ t} \ K) ({x | h x ≤ u} \ K) ∧
      MapsTo G {x | t ≤ h x} {x | u ≤ h x} ∧ (∀ x, h x < u - δ → G x = x) ∧
      ∀ x, h x = t → h (G x) = u ∧ G x = Θ (u - t) x ∧ Θ (t - u) (G x) = x := by
  have hδ := hΘ.pos
  let φ : ℝ → ℝ := fun r => (u - t) * max 0 (1 - |r - t| / (δ / 2))
  have hφ : ∀ r, (δ / 2 ≤ |r - t| → φ r = 0) ∧
      (|r - t| ≤ δ / 2 → |r - u| ≤ δ ∧ |r + φ r - u| ≤ δ) ∧
      (r ≤ t → r + φ r ≤ u) ∧ (t ≤ r → u ≤ r + φ r) := by
    intro r
    have hm0 := le_max_left (0 : ℝ) (1 - |r - t| / (δ / 2))
    obtain ⟨hu0, hu1⟩ := abs_le.1 ht
    rcases le_or_gt (δ / 2) |r - t| with hr | hr
    · have hz : φ r = 0 := by
        have h1 : 1 ≤ |r - t| / (δ / 2) := by rw [le_div_iff₀ (half_pos hδ), one_mul]; exact hr
        simp [φ, max_eq_left (sub_nonpos.2 h1)]
      refine ⟨fun _ => hz, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
      · obtain ⟨h0, h1⟩ := abs_le.1 h'
        have : |r - u| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
        exact ⟨this, by rwa [hz, add_zero]⟩
      · rw [abs_of_nonpos (by linarith)] at hr
        rw [hz]
        linarith
      · rw [abs_of_nonneg (by linarith)] at hr
        rw [hz]
        linarith
    · have hφr : φ r = (u - t) - (u - t) * (|r - t| / (δ / 2)) := by
        have h1 : |r - t| / (δ / 2) ≤ 1 := by rw [div_le_one (half_pos hδ)]; exact hr.le
        simp only [φ, max_eq_right (sub_nonneg.2 h1)]
        ring
      set q := |r - t| / (δ / 2)
      have hq : q * (δ / 2) = |r - t| := div_mul_cancel₀ _ (half_pos hδ).ne'
      have hq0 : 0 ≤ q := by positivity
      refine ⟨fun h' => absurd h' (not_le.2 hr), fun _ => ?_, fun h' => ?_, fun h' => ?_⟩
      · obtain ⟨h0, h1⟩ := abs_le.1 hr.le
        refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ?_⟩
        have hq1 : q ≤ 1 := by nlinarith
        have e : r + φ r - u = (r - t) - (u - t) * q := by rw [hφr]; ring
        rw [e]
        constructor <;> nlinarith
      · rw [abs_of_nonpos (by linarith)] at hq
        nlinarith
      · rw [abs_of_nonneg (by linarith)] at hq
        nlinarith
  have hc : Continuous fun x => Θ (φ (h x)) x :=
    hΘ.continuous.comp ((show Continuous fun x => φ (h x) by fun_prop).prodMk continuous_id)
  have hval : ∀ x, h (Θ (φ (h x)) x) = h x + φ (h x) := fun x => by
    rcases le_or_gt (δ / 2) |h x - t| with hr | hr
    · rw [(hφ _).1 hr, hΘ.map_zero, add_zero]
    · exact hΘ.height _ x ((hφ _).2.1 hr.le).1 ((hφ _).2.1 hr.le).2
  have hKG : ∀ x ∉ K, Θ (φ (h x)) x ∉ K := fun x hx hxK => by
    rcases le_or_gt (δ / 2) |h x - t| with hr | hr
    · exact hx (by rwa [(hφ _).1 hr, hΘ.map_zero] at hxK)
    · have := hK _ hxK
      rw [hval] at this
      linarith [(abs_le.1 ((hφ _).2.1 hr.le).2).1]
  refine ⟨⟨_, hc⟩, fun x hx => ⟨?_, hKG x hx.2⟩, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · show h (Θ (φ (h x)) x) ≤ u
    rw [hval]
    exact (hφ _).2.2.1 hx.1
  · show u ≤ h (Θ (φ (h x)) x)
    rw [hval]
    exact (hφ _).2.2.2 hx
  · show Θ (φ (h x)) x = x
    rw [(hφ _).1, hΘ.map_zero]
    rw [abs_of_nonpos] <;> linarith [(abs_le.1 ht).1]
  · have e : φ (h x) = u - t := by simp [φ, hx]
    refine ⟨?_, by show Θ (φ (h x)) x = _; rw [e], ?_⟩
    · show h (Θ (φ (h x)) x) = u
      rw [hval, e, hx]
      ring
    · show Θ (t - u) (Θ (φ (h x)) x) = x
      rw [e, ← hΘ.map_add]
      simp [hΘ.map_zero]

/-- **A curve seen in the middle level.** Its loop there is embedded, is null where the curve
can be filled, and is null there only if the curve can be filled in its own level. -/
theorem exists_pushed_loop (hh : Continuous h) (hΘ : Thin.IsBandFlow h Θ u δ)
    (ht : |t - u| ≤ δ / 2) {K : Set M} (hK : ∀ x ∈ K, h x < u - δ) {a : ℂ → M}
    (γ : C(Circle, ℂ)) (hγi : Injective γ) (ha : ContinuousOn a (range γ))
    (hinj : InjOn a (range γ)) (hCt : ∀ ζ, h (a (γ ζ)) = t) (hCK : ∀ ζ, a (γ ζ) ∉ K) :
    ∃ ρ : C(Circle, {x // h x = u}), Injective ρ ∧ (∀ ζ, (ρ ζ : M) = Θ (u - t) (a (γ ζ))) ∧
      (¬ Jordan.HasFilling a (range γ) {x | h x = t} → ¬ ρ.Nullhomotopic) ∧
      (Jordan.HasFilling a (range γ) ({x | h x ≤ t} \ K) →
        ∀ σ : C(Circle, ↥({x | h x ≤ u} \ K)), (∀ ζ, (σ ζ : M) = ρ ζ) → σ.Nullhomotopic) ∧
      (Jordan.HasFilling a (range γ) {x | t ≤ h x} → ∀ σ : C(Circle, ↥{x | u ≤ h x}),
        (∀ ζ, (σ ζ : M) = ρ ζ) → σ.Nullhomotopic) := by
  obtain ⟨G, hlo, hhi, -, hlev⟩ := exists_push_to_middle hh hΘ ht hK
  have hac : Continuous fun ζ => a (γ ζ) :=
    ha.comp_continuous γ.continuous fun ζ => mem_range_self ζ
  let ρ : C(Circle, {x // h x = u}) :=
    ⟨fun ζ => ⟨G (a (γ ζ)), (hlev _ (hCt ζ)).1⟩,
      (G.continuous.comp hac).subtype_mk _⟩
  have hback : ∀ ζ, Θ (t - u) (ρ ζ) = a (γ ζ) := fun ζ =>
    (hlev _ (hCt ζ)).2.2
  have push : ∀ (T T' : Set M), MapsTo G T T' → (∀ ζ, a (γ ζ) ∈ T) →
      Jordan.HasFilling a (range γ) T → ∀ σ : C(Circle, ↥T'), (∀ ζ, (σ ζ : M) = ρ ζ) →
        σ.Nullhomotopic := by
    intro T T' hG hT hfill σ hσ
    let g : C(↥T, ↥T') := ⟨fun x => ⟨G x, hG x.2⟩, by fun_prop⟩
    let ρT : C(Circle, ↥T) := ⟨fun ζ => ⟨a (γ ζ), hT ζ⟩, hac.subtype_mk _⟩
    have := ((hasFilling_iff_nullhomotopic hγi ρT fun ζ => rfl).1 hfill).comp_right g
    rwa [show g.comp ρT = σ from ContinuousMap.ext fun ζ => Subtype.ext (hσ ζ).symm] at this
  refine ⟨ρ, fun ζ ζ' e => hγi (hinj (mem_range_self ζ) (mem_range_self ζ') ?_),
    fun ζ => (hlev _ (hCt ζ)).2.1, fun hno hnull => hno ?_,
    push _ _ hlo fun ζ => ⟨(hCt ζ).le, hCK ζ⟩,
    push _ _ hhi fun ζ => (hCt ζ).ge⟩
  · rw [← hback ζ, ← hback ζ', e]
  · have hdown : ∀ x : {x // h x = u}, h (Θ (t - u) x) = t := fun x => by
      rw [hΘ.height _ _ (by rw [x.2, sub_self, abs_zero]; exact hΘ.pos.le) (by
        rw [x.2, show u + (t - u) - u = t - u by ring]; linarith [hΘ.pos]), x.2]
      ring
    let g : C({x // h x = u}, ↥{x | h x = t}) := ⟨fun x => ⟨Θ (t - u) x, hdown x⟩,
      (hΘ.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
    exact (hasFilling_iff_nullhomotopic hγi (g.comp ρ) fun ζ => hback ζ).2
      (hnull.comp_right g)

end Manifold3.SeifertIsotopy
