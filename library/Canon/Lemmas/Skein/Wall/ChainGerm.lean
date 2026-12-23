/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.IsChain
import Canon.Lemmas.Skein.Wall.FragChain
import Canon.Lemmas.Skein.Wall.OffWall
import Canon.Lemmas.Skein.Wall.WallEquiv

/-!
# The wall chain theorem for germs of tangles: the assembly

A family of germs of tangles whose two ends have cores in good position with respect to a wall
curve `W` is cut into families which move only over the unit disc of a wall chart or only off
the wall (`Skein.KRel.IsTangleGermFamily.isChain_local`); the junctions are put in good
position; a family in a wall chart is put in general position, and a family which moves only off
the wall stays in good position: this gives a chain of wall steps.  The ends of a wall step have
vertical realisations which are equivalent under the moves of the wall presentation, and two
vertical realisations of one germ are equivalent.  Hence any vertical realisations of the two
ends of the family are equivalent.

## Main results

* `Skein.KRel.IsChain.isWallStep_of_local`: a chain of local families whose junctions have cores
  in good position is refined to a chain of wall steps, given general position in a wall chart.
* `Skein.KRel.wallEquiv_of_isTangleGermFamily_of`: the wall chain theorem for germs, given good
  position of the junctions, general position in a wall chart, the equivalence of vertical
  realisations along a wall step and the equivalence of two vertical realisations of one germ.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S] {n m : ℕ}

/-- A chain of families of germs of tangles whose junctions have cores in good position, each
family moving only over the unit disc of a wall chart, or only off the wall, or having cores in
good position at all times, is refined to a chain of wall steps: a family in a wall chart is
replaced by a chain of wall steps (the hypothesis `hgen`, general position in a wall chart), and
a family which moves only off the wall stays in good position. -/
theorem IsChain.isWallStep_of_local (o : Manifold.Orientation I S) {W X : Set S}
    (hgen : ∀ {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
      {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {K : ℝ → Fin n → ℝ × ℝ → S × ℝ}
      {L : ℝ → Fin m → ℝ × ℝ → S × ℝ}, IsWallChart o W e ψ → IsTangleGermFamily I X K L →
      IsLocalTangleFamily e K L → IsCoreGood o W (K 0) (L 0) → IsCoreGood o W (K 1) (L 1) →
      IsChain (IsWallStep o W X) (K 0) (K 1) (L 0) (L 1))
    {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsChain (fun K L => IsTangleGermFamily I X K L ∧
      IsCoreGood o W (K 0) (L 0) ∧ IsCoreGood o W (K 1) (L 1) ∧
      ((∃ e ψ, IsWallChart o W e ψ ∧ IsLocalTangleFamily e K L) ∨ IsOffWallFamily W K L ∨
        ∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (K u) (L u))) c c' a a') :
    IsChain (IsWallStep o W X) c c' a a' := by
  refine h.bind fun K L hKL => ?_
  obtain ⟨hG, hg0, hg1, ⟨e, ψ, hψ, hloc⟩ | hoff | hall⟩ := hKL
  · exact hgen hψ hG hloc hg0 hg1
  · exact IsChain.single (isWallStep_of_forall_isCoreGood hG (hoff.isCoreGood o hG hg0))
  · exact IsChain.single (isWallStep_of_forall_isCoreGood hG hall)

/-- **The wall chain theorem for germs, assembled.**  Let `W` be a wall curve of an oriented
surface.  If the two ends of a family of germs of tangles have cores in good position with
respect to `W`, then any vertical realisations of the two ends, with the same states, are
equivalent under the moves of the wall presentation.

The theorem is the assembly of four facts, which are its hypotheses: the junctions of a chain of
local families between two germs in good position can be put in good position (`hjunc`); a family
which moves only over the unit disc of a wall chart, with ends in good position, is replaced by a
chain of wall steps (`hgen`); a wall step is replaced by a chain of families whose two ends have
equivalent vertical realisations (`hstep`); two vertical realisations of one germ are equivalent
(`huniq`). -/
theorem wallEquiv_of_isTangleGermFamily_of [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W) {σ : Fin m → Bool → ℤˣ}
    (hjunc : ∀ {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ},
      IsChain (fun K L => IsTangleGermFamily I (I.boundary S) K L ∧
        ((∃ e ψ, IsWallChart o W e ψ ∧ IsLocalTangleFamily e K L) ∨ IsOffWallFamily W K L))
        c c' a a' →
      IsCoreGood o W c a → IsCoreGood o W c' a' →
      IsChain (fun K L => IsTangleGermFamily I (I.boundary S) K L ∧
        IsCoreGood o W (K 0) (L 0) ∧ IsCoreGood o W (K 1) (L 1) ∧
        ((∃ e ψ, IsWallChart o W e ψ ∧ IsLocalTangleFamily e K L) ∨ IsOffWallFamily W K L ∨
          ∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (K u) (L u))) c c' a a')
    (hgen : ∀ {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
      {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {K : ℝ → Fin n → ℝ × ℝ → S × ℝ}
      {L : ℝ → Fin m → ℝ × ℝ → S × ℝ}, IsWallChart o W e ψ →
      IsTangleGermFamily I (I.boundary S) K L → IsLocalTangleFamily e K L →
      IsCoreGood o W (K 0) (L 0) → IsCoreGood o W (K 1) (L 1) →
      IsChain (IsWallStep o W (I.boundary S)) (K 0) (K 1) (L 0) (L 1))
    (hstep : ∀ {K : ℝ → Fin n → ℝ × ℝ → S × ℝ} {L : ℝ → Fin m → ℝ × ℝ → S × ℝ},
      IsWallStep o W (I.boundary S) K L →
      IsChain (fun K' L' => ∃ T T', IsVerticalRealisation I W (K' 0) (L' 0) σ T ∧
        IsVerticalRealisation I W (K' 1) (L' 1) σ T' ∧ WallEquiv o W T T')
        (K 0) (K 1) (L 0) (L 1))
    (huniq : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
      {T T' : StatedSurfaceTangle I S}, IsVerticalRealisation I W c a σ T →
      IsVerticalRealisation I W c a σ T' → WallEquiv o W T T')
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I (I.boundary S) C A)
    (h0 : IsCoreGood o W (C 0) (A 0)) (h1 : IsCoreGood o W (C 1) (A 1))
    {T T' : StatedSurfaceTangle I S} (hT : IsVerticalRealisation I W (C 0) (A 0) σ T)
    (hT' : IsVerticalRealisation I W (C 1) (A 1) σ T') : WallEquiv o W T T' := by
  have hsteps : IsChain (IsWallStep o W (I.boundary S)) (C 0) (C 1) (A 0) (A 1) :=
    (hjunc (hG.isChain_local hE o hW) h0 h1).isWallStep_of_local o hgen
  exact (hsteps.bind fun _ _ hKL => hstep hKL).rel_of_realisations
    (V := fun c a T => IsVerticalRealisation I W c a σ T) (r := WallEquiv o W)
    (fun _ _ _ => WallEquiv.trans) (fun _ _ _ _ h h' => huniq h h') (fun _ _ hKL => hKL) hT hT'

end Skein.KRel
