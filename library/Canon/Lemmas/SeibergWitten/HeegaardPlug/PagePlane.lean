/-
The planes in the product of the line with a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortOrbit

/-!
# Planes outside the plug

The complex time is a holomorphic function on the product of the line with the region outside the
plug. Its fibres are planes. They begin at some time, and at late times they come near the short
orbit.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.plane`: these planes.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.plane_eq_range`: they are the pages outside the plug.
* `SeibergWitten.HeegaardPlug.PlugField.exists_le_of_mem_plane`: they begin at some time.
* `SeibergWitten.HeegaardPlug.PlugField.exists_abs_le_of_mem_plane`: off the short orbit they end,
  too.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L)

/-- The points of the product with the line that have the complex time `σ`. -/
def plane (σ : ℂ) : Set (ℝ × M) :=
  {p | exp (2 * π / T * p.1) * F.winding p.2 = exp (2 * π / T * σ)}

variable {F} {σ : ℂ} {p : ℝ × M}

theorem mem_plane_iff :
    p ∈ F.plane σ ↔ F.winding p.2 = exp (2 * π / T * ((σ.re - p.1 : ℝ) + σ.im * I)) := by
  have h1 : ((σ.re - p.1 : ℝ) + σ.im * I : ℂ) = σ - p.1 := by
    nth_rw 3 [← re_add_im σ]
    push_cast
    ring
  rw [h1, mul_sub, exp_sub, eq_div_iff (exp_ne_zero _), mul_comm]
  rfl

theorem isClosed_plane : IsClosed (F.plane σ) :=
  isClosed_eq ((Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp continuous_fst))).mul
      (F.contMDiff_winding.continuous.comp continuous_snd)) continuous_const

/-- The planes lie over closed pages. -/
theorem mem_slice_of_mem_plane (h : p ∈ F.plane σ) : p.2 ∈ F.slice σ.im := by
  refine ⟨Real.exp (2 * π / T * (σ.re - p.1)), (Real.exp_pos _).le, ?_⟩
  rw [mem_plane_iff.1 h, ofReal_exp, ← exp_add]
  congr 1
  push_cast
  ring

/-- The planes are the **pages** outside the plug. -/
theorem plane_eq_range (hT : 6 < T) (hσ : σ.im ∈ Ioo (5 / 2) (T + 1 / 2)) :
    F.plane σ = range fun w => F.backMap (2 + I * σ, w) := by
  ext ⟨s, x⟩
  rw [mem_plane_iff]
  constructor
  · intro h
    have h2 := F.mem_back x ((σ.re - s : ℝ) + σ.im * I) (by simpa using hσ) h
    obtain ⟨⟨w, t⟩, hw, rfl⟩ : ∃ q ∈ F.back.source, F.back q = x :=
      ⟨_, F.back.map_target h2, F.back.right_inv h2⟩
    have h3 := h.symm.trans (F.winding_back _ hw)
    have h4 : t ∈ Ioo (1 / 2) (T + 1 / 2) := (F.back_source ▸ hw).1
    have h5 : σ.im = t := eq_of_exp_eq (by linarith) (abs_lt.2 ⟨by linarith [hσ.1, h4.2],
      by linarith [hσ.2, h4.1]⟩) h3
    have h6 := congrArg norm h3
    rw [norm_exp_time, norm_exp_time, Real.exp_eq_exp] at h6
    have h7 : σ.re - s = F.backHeight w := mul_left_cancel₀ (by positivity) h6
    refine ⟨w, (F.backMap_eq σ w).trans ?_⟩
    rw [h5, ← h7, sub_sub_cancel]
  · rintro ⟨w, hw⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((F.backMap_eq σ w).symm.trans hw)
    have h2 : (w, σ.im) ∈ F.back.source := by
      rw [F.back_source]
      exact ⟨⟨by linarith [hσ.1], hσ.2⟩, fun h => absurd h (not_le.2 hσ.1)⟩
    rw [F.winding_back _ h2, sub_sub_cancel]

/-- The planes begin at some time. -/
theorem exists_le_of_mem_plane [CompactSpace M] (F : PlugField o ι a b c thin T L) (hT : 0 < T)
    (σ : ℂ) : ∃ S, ∀ p ∈ F.plane σ, S ≤ p.1 := by
  obtain ⟨R, hR⟩ := F.exists_norm_winding_le
  refine ⟨σ.re - T / (2 * π) * R, fun p hp => ?_⟩
  have h1 := hR p.2
  rw [mem_plane_iff.1 hp, norm_exp_time] at h1
  have h2 : σ.re - p.1 = T / (2 * π) * (2 * π / T * (σ.re - p.1)) := by
    field_simp
  have h3 : T / (2 * π) * (2 * π / T * (σ.re - p.1)) ≤ T / (2 * π) * R :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * π / T * (σ.re - p.1))])
      (by positivity)
  linarith

/-- Off the short orbit the planes are at bounded times. -/
theorem exists_abs_le_of_mem_plane [CompactSpace M] (F : PlugField o ι a b c thin T L) (hT : 0 < T)
    (σ : ℂ) {A : Set M} (hA : IsCompact A) (hA0 : ∀ y ∈ A, F.winding y ≠ 0) :
    ∃ S, ∀ p ∈ F.plane σ, p.2 ∈ A → |p.1| ≤ S := by
  obtain ⟨κ, hκ, hκA⟩ := hA.exists_forall_le' (f := fun y => ‖F.winding y‖)
    F.contMDiff_winding.continuous.norm.continuousOn (a := 0) fun y hy => norm_pos_iff.2 (hA0 y hy)
  obtain ⟨S, hS⟩ := F.exists_le_of_mem_plane hT σ
  have h1 : Tendsto (fun t : ℝ => Real.exp (2 * π / T * (σ.re - t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_atBot_add_const_left _ _
      tendsto_neg_atTop_atBot).const_mul_atBot (by positivity))
  obtain ⟨S', hS'⟩ := eventually_atTop.1 (h1.eventually_lt_const hκ)
  refine ⟨max (-S) S', fun p hp hpA => abs_le'.2 ⟨(le_max_right _ _).trans' ?_,
    (le_max_left _ _).trans' (neg_le_neg (hS p hp))⟩⟩
  by_contra! h2
  have h3 := hκA p.2 hpA
  rw [mem_plane_iff.1 hp, norm_exp_time] at h3
  exact (hS' p.1 h2.le).not_ge h3

end SeibergWitten.HeegaardPlug.PlugField
