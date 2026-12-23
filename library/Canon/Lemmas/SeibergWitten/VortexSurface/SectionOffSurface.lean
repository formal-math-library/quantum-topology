/-
Local sections of the spinor line bundle at points off a surface.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionEnd
import Canon.Lemmas.SeibergWitten.VortexSurface.SheetSection
import Canon.Lemmas.SeibergWitten.VortexSurface.Vacuum

/-!
# Sections off a surface

Near the points that are not on a closed surface, the spinor line bundle has sections with the zeros
of the cylinders over closed orbits only.

## Main results

* `SeibergWitten.VortexSurface.exists_isMovingSectionAt_of_notMem`: these sections.
-/

open Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
  {k : ι → ℕ} {C : Set (ℝ × Y)} {σ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}

/-- **Sections at points off a surface.** -/
theorem exists_isMovingSectionAt_of_notMem [T2Space Y] [Finite ι]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun q : ℝ × Y => v q.1 q.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hT : ∀ i t p, ‖p.2‖ < (T i).radius →
      v t (T i p) = ![1, 0, 0] ∧ direction he u (T i p) = ![-1, 0, 0])
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hp : ∀ᶠ q in 𝓝 p, q ∉ C) : ∃ τ, IsMovingSectionAt he u T k C v τ p := by
  by_cases hc : ∃ i t, k i ≠ 0 ∧ p.2 = T i (t, 0)
  · obtain ⟨i, t, hi, ht⟩ := hc
    obtain ⟨s, y⟩ := p
    obtain rfl : y = T i (t, 0) := ht
    have hr (t : ℝ) : ‖((t, 0) : ℝ × ℂ).2‖ < (T i).radius := by simpa using (T i).radius_pos
    have h1 (t : ℝ) : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, t, 0), (T i).extend
        (fun q => orbitSpinor (q.2 ^ k i)) (T i x.2) = orbitSpinor (x.2.2 ^ k i) :=
      (continuousAt_snd.eventually (LinearTube.eventually_lt (hr t))).mono fun x hx =>
        (T i).extend_apply (fun _ _ => rfl) hx
    have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => x.2.2 ^ k i :=
      (contDiff_snd.comp contDiff_snd).pow _
    have h3 : IsSectionAt he u (fun _ => ![1, 0, 0]) T k ∅
        (fun _ => (T i).extend fun q => orbitSpinor (q.2 ^ k i)) (s, T i (t, 0)) :=
      isSectionAt_of_tube (q := (s, t, 0)) hd (hr t) (fun x hx => ⟨rfl, (hT i 0 x hx).2⟩)
        (.of_forall fun _ h => h.elim) ((h1 t).mono fun x hx => ⟨h2.contDiffAt, hx⟩)
        (.of_forall fun x => by simp [hi]) (.of_forall fun _ h => h.elim) fun t' _ _ =>
          ⟨fun _ => 1, one_ne_zero, (h1 t').mono fun x hx =>
            ⟨contDiffAt_const, hx.trans (by rw [one_mul])⟩⟩
    refine ⟨_, h3.congr_field ?_⟩
    filter_upwards [hp, eventually_exists_tube (he := he) (T i) (hr t) (r := s)
      (.of_forall fun _ => trivial)] with q h4 ⟨q', _, h5, h6⟩
    exact ⟨by rw [← h6, (hT i q.1 q' h5).1], iff_of_false h4 id⟩
  · push Not at hc
    obtain ⟨b, hb⟩ := exists_alphaPart_ne_zero (v p.1 p.2) (direction he u p.2)
    exact ⟨fun t y => LargeField.alphaPart (v t y) (direction he u y) b,
      isMovingSectionAt_of_ne_zero (hp.mono fun q hq => ⟨contMDiff_alphaPart hn hv b q,
        LargeField.imQ_mul_alphaPart (hv1 _ _) (hn1 _), hq⟩) hb hc⟩

end SeibergWitten.VortexSurface
