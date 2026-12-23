/-
Kink families along the cores: the cores, the types of the bands, the number of the kinks.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Shadow
import Canon.Lemmas.Skein.MarkedReidemeister.Framed
import Canon.Lemmas.Skein.RelTwist.Tangent

/-!
# Kink families along the cores

Let `b` be a germ of a family of annuli and Möbius bands with a system of windows, and let the
maps `Ξ v` put kinks of the size `v` into the windows (`Skein.FramedKink.IsKinkFamily`).  This
file reads off what the kinks do to the cores and to the types of the bands.

## Main results

* `Skein.FramedKink.IsKinkFamily.apply_core`, `Skein.FramedKink.IsKinkFamily.apply_core_of_forall`:
  the cores of the kinked bands, in the windows and outside the supports of the kinks.
* `Skein.FramedKink.IsKinkFamily.apply_zero_core`: kinks of the size `0` do not move the cores.
* `Skein.FramedKink.IsKinkFamily.isKinked`: the cores of the bands with the full kinks are the
  cores of `b` with kinks in the windows.
* `Skein.FramedKink.IsKinkFamily.sameType`: the kinked bands have the types of the bands `b`.
* `Skein.FramedKink.sum_sign_sigma_natAbs`: windows `Σ i, Fin |κ i|` with the signs of the
  integers `κ i` carry `κ i` kinks on the `i`-th band, counted with signs.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

namespace FramedKink

open Diagram.MarkedDiagram

variable [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {W : Type*}
  {win : W → Window n M F} {o : Manifold.Orientation I M} {p : M → F}
  {b : Fin n → ℝ × ℝ → M} {h : W → ℤ} {Ξ : ℝ → M → M} {w : W} {j : Fin n} {u t : ℝ}

/-- The core of a band at a parameter of a window, in the chart of the window: the point of the
sloped line. -/
theorem IsWindowSystem.core_eq (hw : IsWindowSystem o p b win) (hb : IsTwistedBandGerm I b)
    (hI : InWindow win w j u t) : b j (u, 0) = (win w).chart !₂[t, 0, t] := by
  obtain ⟨rfl, ht, m, rfl⟩ := hI
  obtain ⟨e, -, he⟩ := exists_sign_forall_apply_add_int_mul (hb.2.1 (win w).comp) m
  rw [he, mul_zero]
  have := hw.band_eq w t 0 ht (by norm_num)
  rwa [mul_zero, mul_zero] at this

variable [T2Space M]

omit [IsManifold I ∞ M] in
/-- The core of a kinked band at a parameter of a window, in the chart of the window. -/
theorem IsKinkFamily.apply_core (hΞ : IsKinkFamily I b win h Ξ) (hb : IsTwistedBandGerm I b)
    (v : ℝ) (hI : InWindow win w j u t) :
    Ξ v (b j (u, 0)) = (win w).chart (kinkBand (h w) v (win w).side t 0) := by
  obtain ⟨rfl, ht, m, rfl⟩ := hI
  obtain ⟨e, -, he⟩ := exists_sign_forall_apply_add_int_mul (hb.2.1 (win w).comp) m
  rw [he, mul_zero]
  have := hΞ.apply_window v w t 0 ht (by norm_num)
  rwa [mul_zero] at this

/-- The kinks do not move the cores outside their supports: a point of the `j`-th core whose
parameter has distance at least `1` from the middles of the windows of the `j`-th band, in the
scales of the windows, is fixed. -/
theorem IsKinkFamily.apply_core_of_forall (hΞ : IsKinkFamily I b win h Ξ)
    (hw : IsWindowSystem o p b win) (hb : IsTwistedBandGerm I b) (v : ℝ)
    (hu : ∀ w, (win w).comp = j → ∀ m : ℤ,
      1 ≤ |(u - (win w).mid - m * (2 * Real.pi)) / (win w).scale|) :
    Ξ v (b j (u, 0)) = b j (u, 0) := by
  rcases inWindow_or_far hw j u with ⟨w, t, hI⟩ | hF
  · have h1 : 1 ≤ |t| := by
      obtain ⟨hwj, -, m, hm⟩ := hI
      have h2 := hu w hwj m
      have h3 : (u - (win w).mid - m * (2 * Real.pi)) / (win w).scale = t := by
        have := (hw.scale_pos w).ne'
        rw [hm]
        field_simp
        ring
      rwa [h3] at h2
    rw [hΞ.apply_core hb v hI, kinkBand_of_one_le_abs _ _ _ h1, mul_zero, hw.core_eq hb hI]
  · exact (hΞ.eventually_eq v j u hF).self_of_nhds

/-- Kinks of the size `0` do not move the cores. -/
theorem IsKinkFamily.apply_zero_core (hΞ : IsKinkFamily I b win h Ξ)
    (hw : IsWindowSystem o p b win) (hb : IsTwistedBandGerm I b) (i : Fin n) (s : ℝ) :
    Ξ 0 (b i (s, 0)) = b i (s, 0) := by
  rcases inWindow_or_far hw i s with ⟨w, t, hI⟩ | hF
  · rw [hΞ.apply_core hb 0 hI, kinkBand_zero_zero, hw.core_eq hb hI]
  · exact (hΞ.eventually_eq 0 i s hF).self_of_nhds

/-- The cores of the bands with the full kinks are the cores of the bands `b` with kinks in the
windows. -/
theorem IsKinkFamily.isKinked (hΞ : IsKinkFamily I b win h Ξ) (hw : IsWindowSystem o p b win)
    (hb : IsTwistedBandGerm I b) (hh : ∀ w, h w = 1 ∨ h w = -1) :
    IsKinked b win h fun i s => Ξ 1 (b i (s, 0)) := by
  refine ⟨fun i s => ?_, hh, fun w t ht => ?_, fun j u hu => hΞ.apply_core_of_forall hw hb 1 hu⟩
  · obtain ⟨e, -, he⟩ := exists_sign_forall_apply_add_int_mul (hb.2.1 i) 1
    have h1 := he s 0
    simp only [Int.cast_one, one_mul, mul_zero] at h1
    exact congrArg (Ξ 1) h1
  · rw [hΞ.apply_core hb 1 ⟨rfl, ht, 0, by simp⟩, kinkBand_one_zero]

omit [IsManifold I ∞ M] in
/-- The kinked bands have the types of the bands `b`: annuli stay annuli and Möbius bands stay
Möbius bands. -/
theorem IsKinkFamily.sameType (hΞ : IsKinkFamily I b win h Ξ) (hb : IsTwistedBandGerm I b)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : SameType (fun i q => Ξ v (b i q)) b := by
  intro i
  refine ⟨fun hper => ?_, fun hper s a => congrArg (Ξ v) (hper s a)⟩
  rcases hb.2.1 i with hp | ha
  · exact hp
  · exact absurd hper ((hΞ.isTwistedBandGerm v hv).not_periodic_of_antiperiodic
      fun s a => congrArg (Ξ v) (ha s a))

omit [IsManifold I ∞ M] in
/-- The kinked bands depend smoothly on the size of the kinks and the parameters together. -/
theorem IsKinkFamily.contMDiff_comp (hΞ : IsKinkFamily I b win h Ξ)
    (hb : IsTwistedBandGerm I b) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun z : ℝ × ℝ × ℝ => Ξ z.1 (b i z.2) :=
  hΞ.contMDiff.comp (contDiff_fst.contMDiff.prodMk ((hb.1 i).comp contDiff_snd.contMDiff))

/-- With `|κ i|` windows on the `i`-th band, each carrying the sign of `κ i`, the signs of the
windows of the `i`-th band add up to `κ i`. -/
theorem sum_sign_sigma_natAbs (κ : Fin n → ℤ) (i : Fin n) :
    (∑ w : Σ i, Fin (κ i).natAbs, if w.1 = i then (κ w.1).sign else 0) = κ i := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm]
    exact Int.sign_mul_natAbs (κ i)
  · intro j _ hji
    simp [hji]
  · simp

end FramedKink

end Skein
