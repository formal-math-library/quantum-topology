/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.FramedSkein
import Canon.Lemmas.Skein.OrientedFraming
import Canon.Lemmas.Skein.Fibred.CoreFamily

/-!
# Submodules of the framed skein and the framings of links

When the framing parameter is a unit, whether the class of a framed link lies in a given
submodule of the framed HOMFLYPT skein depends on the cores of the link only, and does not change
along a smooth family of cores.

## Main results

* `SkeinStructure.Spanning.mk_mem_iff_of_core_eq`: two links with the same cores.
* `SkeinStructure.Spanning.mk_mem_iff_of_isCoreFamily`: two links at the ends of a family of cores.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.Spanning

open Skein Skein.Fibred Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {R : Type*} [CommRing R] {o : Manifold.Orientation I M} {a z δ : R}
  (S : Submodule R (FramedSkein o a z δ)) {n : ℕ} {b b' : Fin n → ℝ × ℝ → M}

/-- Membership of the class of a link in a submodule depends on the cores only, when the framing
parameter is a unit. -/
theorem mk_mem_iff_of_core_eq (hE : Module.finrank ℝ E = 3) (ha : IsUnit a)
    (hb : IsBandFamily I b) (hb' : IsBandFamily I b') (h : ∀ i s, b' i (s, 0) = b i (s, 0)) :
    FramedSkein.mk o a z δ b hb ∈ S ↔ FramedSkein.mk o a z δ b' hb' ∈ S := by
  refine Iff.of_eq (OrientedFramedLink.apply_eq_of_core_eq
    (f := fun L : OrientedFramedLink I M => FramedSkein.mk o a z δ L.2.1 L.2.2 ∈ S) o hE
    (fun L L' hL => ?_) (fun k c i g hc hg ht => ?_) hb hb' h)
  · exact congrArg (· ∈ S) (FramedSkein.mk_congr o a z δ (Quotient.sound hL))
  · show (FramedSkein.mk o a z δ (Function.update c i g) hg ∈ S) = _
    rw [FramedSkein.mk_twist hc hg ht]
    exact propext (S.smul_mem_iff_of_isUnit ha)

/-- Membership of the class of a link in a submodule is constant along a family of cores, when
the framing parameter is a unit. -/
theorem mk_mem_iff_of_isCoreFamily (hE : Module.finrank ℝ E = 3) (ha : IsUnit a)
    {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C) (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') (h : ∀ i s, b i (s, 0) = C 0 i s)
    (h' : ∀ i s, b' i (s, 0) = C 1 i s) :
    FramedSkein.mk o a z δ b hb ∈ S ↔ FramedSkein.mk o a z δ b' hb' ∈ S := by
  obtain ⟨b₁, -, hb₁, -, e₁, -, hiso⟩ :=
    (coresCarried_of_isCoreFamily hC).1 b ⟨bandSet b, n, b, hb, rfl⟩ hb rfl h
  rw [FramedSkein.mk_congr o a z δ
    (hb := hb) (hb' := hb₁) (Quotient.sound hiso)]
  exact mk_mem_iff_of_core_eq S hE ha hb₁ hb' fun i s => (h' i s).trans (e₁ i s).symm

end SkeinStructure.Spanning
