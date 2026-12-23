/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ExactVertical
import Canon.Lemmas.Skein.Wall.StraightenNear

/-!
# Vertical realisations of a germ of a tangle in good position

A germ of a tangle whose cores are in good position with respect to a wall has a vertical
realisation (`Skein.KRel.IsVerticalRealisation`), for every choice of the states of its ends.
The framing of the germ is first replaced by one in its class which is vertical at the wall
points to first order; the germ obtained, seen as a constant family, is then replaced by one
whose thin bands are exactly vertical at the wall.

## Main results

* `Skein.KRel.exists_isVerticalRealisation_of`: a germ of a tangle with cores in good position
  has a vertical realisation, given the two facts which the proof assembles: the germ has a
  framing in its class which is vertical at the wall to first order, and a family of germs which
  is vertical at the wall to first order can be reframed so that its thin bands cross the wall
  vertically.
* `Skein.KRel.exists_isVerticalRealisation`: a germ of a tangle whose cores are in good position
  with respect to a wall curve of a surface has a vertical realisation.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

/-- **Existence of vertical realisations.**  A germ of a tangle whose cores are in good position
with respect to a wall has a vertical realisation, for every choice of states.

The theorem is the assembly of two facts, which are its hypotheses: the germ has a framing of the
same cores, in the class of the given one, which is vertical at the wall to first order
(`hstr`); a family of germs which is vertical at the wall to first order can be reframed so that
its thin bands of one width are tangles at all times and cross the wall vertically and
transversally, with distinct heights over each component of the wall, at the times of a closed
set at which the cores are in good position (`hvert`).  The second is applied to the constant
family of the germ which the first gives. -/
theorem exists_isVerticalRealisation_of (o : Manifold.Orientation I S) {W : Set S}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hstr : ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGerm I (I.boundary S) c' a' ∧ core c' a' = core c a ∧
      IsVerticalAtWall o W c' a' ∧ FramingHomotopic I (I.boundary S) c c' a a')
    (hvert : ∀ {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGermFamily I (I.boundary S) C A → ∀ {F : Set ℝ}, IsClosed F →
      (∀ u ∈ Icc (0 : ℝ) 1, u ∈ F → IsCoreGood o W (C u) (A u)) →
      (∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u)) →
      ∃ (C' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A' : ℝ → Fin m → ℝ × ℝ → S × ℝ) (w : ℝ), 0 < w ∧
        IsTangleGermFamily I (I.boundary S) C' A' ∧
        (∀ u ∈ Icc (0 : ℝ) 1, SameCores (C' u) (C u) (A' u) (A u) ∧
          IsVerticalAtWall o W (C' u) (A' u) ∧
          FramingHomotopic I (I.boundary S) (C u) (C' u) (A u) (A' u) ∧
          IsTangleParam I (I.boundary S) (thinBand w (C' u)) (thinBand w (A' u))) ∧
        (∀ e, IsLocalTangleFamily e C A → IsLocalTangleFamily e C' A') ∧
        ∀ u ∈ Icc (0 : ℝ) 1, u ∈ F →
          (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w (C' u) i p).1 ∈ W →
            IsVerticalCrossing I W (thinBand w (C' u) i) p) ∧
          (∀ j, ∀ p ∈ bandRect, (thinBand w (A' u) j p).1 ∈ W →
            IsVerticalCrossing I W (thinBand w (A' u) j) p) ∧
          ∀ p ∈ bandSystemSet (thinBand w (C' u)) (thinBand w (A' u)),
            ∀ q ∈ bandSystemSet (thinBand w (C' u)) (thinBand w (A' u)), p.1 ∈ W → q.1 ∈ W →
            connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q)
    (hgood : IsCoreGood o W c a) (σ : Fin m → Bool → ℤˣ) :
    ∃ T, IsVerticalRealisation I W c a σ T := by
  -- a framing in the class of the given one which is vertical at the wall to first order
  obtain ⟨c₁, a₁, hg₁, hcore₁, hvert₁, hfr₁⟩ := hstr
  have hgood₁ : IsCoreGood o W c₁ a₁ := hgood.of_sameCores hcore₁.symm
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the germ obtained, as a constant family, is made exactly vertical at the wall
  obtain ⟨C₂, A₂, w, hw, -, hall, -, hF⟩ := hvert hg₁.isTangleGermFamily_const isClosed_univ
    (fun _ _ _ => hgood₁) fun _ _ => hvert₁
  obtain ⟨-, -, hfr₂, hparam⟩ := hall 0 h0
  obtain ⟨hclosed, harcs, hheights⟩ := hF 0 h0 (mem_univ _)
  exact ⟨StatedTangle.ofParam hparam σ, C₂ 0, A₂ 0, w, hw, hfr₁.trans hfr₂, hparam, rfl, hclosed,
    harcs, hheights⟩

/-- **Existence of vertical realisations.**  A germ of a tangle whose cores are in good position
with respect to a wall curve of a surface has a vertical realisation, for every choice of
states: the framing is straightened at the wall points, where the cores cross the wall
transversally, and the thin bands of the straightened germ are then made exactly vertical at the
wall. -/
theorem exists_isVerticalRealisation [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I (I.boundary S) c a) (hgood : IsCoreGood o W c a)
    (σ : Fin m → Bool → ℤˣ) : ∃ T, IsVerticalRealisation I W c a σ T :=
  exists_isVerticalRealisation_of o
    (exists_isVerticalAtWall_of_isCoreTransverse hE o hW hg hgood.isCoreTransverse)
    (fun hG _ hF hgood hvert => exists_thinBand_isVerticalCrossing hE o hW hG hF hgood hvert)
    hgood σ

end Skein.KRel
