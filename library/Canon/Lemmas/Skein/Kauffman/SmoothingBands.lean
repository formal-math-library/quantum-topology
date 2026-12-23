/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.SmoothingBandsChart
import Canon.Lemmas.Skein.Kauffman.TwistTransportCrossing

/-!
# The bands of a smoothing of a crossing

For the affine charts of `ℝ³` the bands of a smoothing of a crossing
(`Skein.KauffmanSphere.exists_bands_of_smoothing_box`) have the total twist of the old family
against the blackboard framing, because the new bands are the old ones outside the box and are
flat inside.

## Main results

* `Skein.KauffmanSphere.exists_bands_of_smoothing_of_windows`: the bands of a smoothing of a
  crossing in standard position in `ℝ³`: the set they sweep out, their cores, their total twist,
  and the pieces of the old bands outside the box as pieces of the new ones.
* `Skein.KauffmanSphere.exists_bands_of_smoothing`: the same without the last clause.
* `Skein.KauffmanSphere.exists_bands_of_smoothing_of_faceUp`: for bands lying face up at the
  crossing, the pieces of the old bands outside the box are pieces of the new ones with the same
  side up.
-/

open scoped Manifold ContDiff Topology

open Diagram Set Function

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- **The bands of a smoothing of a crossing, with the old bands as windows.**  Let `b` be a
family of bands in standard position at a crossing, with the same side of the band up on both
strands if they lie on one band.  Replacing the crossing, in the box, by one of its two standard
smoothings gives a set which is again swept out by a family of bands; the cores of the new bands
are the old cores outside the box and the cores of the smoothing inside, and the new family has
the same total twist against the blackboard framing as the old one.  Moreover every lengthwise
piece of an old band whose core misses the box is, in its full width, a lengthwise piece of a
new band, run through at constant speed `w` with a transverse sign `e`; and `w e` is positive
unless the old band passes the crossing with its face down. -/
theorem exists_bands_of_smoothing_of_windows {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    {hb : IsBandFamily 𝓘(ℝ, E3) b} {D : PlaneDiagram n} {q₀ : E3} {ε η : ℝ}
    (hs : IsStandardCrossing b hb D q₀ ε η) (hside : SameSideUp b (boxChart q₀ ε η))
    {T C : Set E3}
    (hT : (T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs)) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → E3) (hb' : IsBandFamily 𝓘(ℝ, E3) b'),
      bandSet b' = (bandSet b \ boxChart q₀ ε η '' crossBox) ∪
        boxChart q₀ ε η '' (T ∩ crossBox) ∧
      (coreLink b' hb').carrier = ((coreLink b hb).carrier \ boxChart q₀ ε η '' crossBox) ∪
        boxChart q₀ ε η '' (C ∩ crossBox) ∧
      bbTwist b' = bbTwist b ∧
      ∀ (i : Fin n) (α β : ℝ), α ≤ β →
        (∀ s ∈ Icc α β, b i (s, 0) ∉ boxChart q₀ ε η '' crossBox) →
        ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
          (∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b' i' (a + w * s, e * t) = b i (s, t)) ∧
          (w * e < 0 → FaceDown b (boxChart q₀ ε η) i) := by
  have hε := hs.pos_fst
  have hη := hs.pos_snd
  obtain ⟨n', b', hb', hset, hcore, hlocal, hwin⟩ :=
    exists_bands_of_smoothing_box hb (contDiff_boxChart q₀ ε η)
      (boxChart_injective hε.ne' hη.ne').injOn
      (fun p _ => injective_fderiv_boxChart hε.ne' hη.ne' p) hs.cross_over hs.cross_under
      hs.inter hside hT
  have hcar : (coreLink b' hb').carrier =
      ((coreLink b hb).carrier \ boxChart q₀ ε η '' crossBox) ∪
        boxChart q₀ ε η '' (C ∩ crossBox) := by
    ext x
    rw [mem_carrier_coreLink, hcore x, mem_union, mem_sdiff, mem_carrier_coreLink]
  refine ⟨n', b', hb', hset, hcar, ?_, hwin⟩
  refine hs.bbTwist_eq_of_locally_reparam hb' hcar fun i' s' => ?_
  rcases hlocal i' s' with ⟨i, a, w, e, hw, he, hev⟩ | ⟨hbox, d, d', θ, -, -, -, -, hev⟩
  · refine Or.inr ⟨i, fun x => a + w * x, e, he, by fun_prop, ?_, hev⟩
    have hd : HasDerivAt (fun x : ℝ => a + w * x) w s' := by
      simpa using ((hasDerivAt_id s').const_mul w).const_add a
    rw [hd.deriv]
    exact hw
  · refine Or.inl ⟨hbox, twistDensity_eq_zero_of_flat (z₀ := q₀ 2) ?_⟩
    filter_upwards [hev] with q hq
    rw [hq, boxChart_apply_two, smoothingStrip_apply_two, mul_zero, add_zero]

/-- **The bands of a smoothing of a crossing.**  Let `b` be a family of bands in standard
position at a crossing, with the same side of the band up on both strands if they lie on one
band.  Replacing the crossing, in the box, by one of its two standard smoothings gives a set which
is again swept out by a family of bands; the cores of the new bands are the old cores outside the
box and the cores of the smoothing inside, and the new family has the same total twist against
the blackboard framing as the old one. -/
theorem exists_bands_of_smoothing {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    {hb : IsBandFamily 𝓘(ℝ, E3) b} {D : PlaneDiagram n} {q₀ : E3} {ε η : ℝ}
    (hs : IsStandardCrossing b hb D q₀ ε η) (hside : SameSideUp b (boxChart q₀ ε η))
    {T C : Set E3}
    (hT : (T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs)) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → E3) (hb' : IsBandFamily 𝓘(ℝ, E3) b'),
      bandSet b' = (bandSet b \ boxChart q₀ ε η '' crossBox) ∪
        boxChart q₀ ε η '' (T ∩ crossBox) ∧
      (coreLink b' hb').carrier = ((coreLink b hb).carrier \ boxChart q₀ ε η '' crossBox) ∪
        boxChart q₀ ε η '' (C ∩ crossBox) ∧
      bbTwist b' = bbTwist b := by
  obtain ⟨n', b', hb', h1, h2, h3, -⟩ := exists_bands_of_smoothing_of_windows hs hside hT
  exact ⟨n', b', hb', h1, h2, h3⟩

/-- **The bands of a smoothing of a crossing of bands lying face up.**  Let `b` be a family of
bands in standard position at a crossing, lying face up on both strands.  Replacing the crossing,
in the box, by one of its two standard smoothings gives a set which is again swept out by a
family of bands; the cores of the new bands are the old cores outside the box and the cores of
the smoothing inside, and the new family has the same total twist against the blackboard framing
as the old one.  Moreover every lengthwise piece of an old band which misses the box is a
lengthwise piece of a new band with the same side up: it is run through at constant speed `w`
with a transverse sign `e` such that `w e` is positive. -/
theorem exists_bands_of_smoothing_of_faceUp {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    {hb : IsBandFamily 𝓘(ℝ, E3) b} {D : PlaneDiagram n} {q₀ : E3} {ε η : ℝ}
    (hs : IsStandardCrossing b hb D q₀ ε η) (hup : FaceUp b (boxChart q₀ ε η))
    {T C : Set E3}
    (hT : (T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs)) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → E3) (hb' : IsBandFamily 𝓘(ℝ, E3) b'),
      bandSet b' = (bandSet b \ boxChart q₀ ε η '' crossBox) ∪
        boxChart q₀ ε η '' (T ∩ crossBox) ∧
      (coreLink b' hb').carrier = ((coreLink b hb).carrier \ boxChart q₀ ε η '' crossBox) ∪
        boxChart q₀ ε η '' (C ∩ crossBox) ∧
      bbTwist b' = bbTwist b ∧
      ∀ (i : Fin n) (α β : ℝ), α ≤ β →
        (∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b i (s, t) ∉ boxChart q₀ ε η '' crossBox) →
        ∃ (i' : Fin n') (a w e : ℝ), 0 < w * e ∧ |e| = 1 ∧
          ∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b' i' (a + w * s, e * t) = b i (s, t) := by
  obtain ⟨n', b', hb', h1, h2, h3, hwin⟩ :=
    exists_bands_of_smoothing_of_windows hs hup.sameSideUp hT
  refine ⟨n', b', hb', h1, h2, h3, fun i α β hαβ hmiss => ?_⟩
  obtain ⟨i', a, w, e, hw, he, h, hdown⟩ :=
    hwin i α β hαβ fun s hs => hmiss s hs 0 ⟨by norm_num, by norm_num⟩
  have he0 : e ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at he
    exact zero_ne_one he
  exact ⟨i', a, w, e, lt_of_le_of_ne (not_lt.1 fun hneg => hup.not_faceDown i (hdown hneg))
    (mul_ne_zero hw he0).symm, he, h⟩

end KauffmanSphere

end Skein
