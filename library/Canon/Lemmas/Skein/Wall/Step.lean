/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.StepsLemmas

/-!
# The two ends of a wall step

A wall step (`Skein.KRel.IsWallStep`) is a family of germs of tangles whose cores are in good
position with respect to the wall at all times, or have one tangency with the wall, or one
exchange of heights on it.  The two ends of a wall step whose bands are vertical at the wall, to
first order, at all times have vertical realisations which are equivalent under the moves of the
wall presentation (`Skein.KRel.WallEquiv`): a family in good position at all times is made
exactly vertical at the wall and is a wall isotopy of its thin bands, a tangency is a cup move
through the wall, and an exchange of heights is a height exchange on the wall.  The same holds
for a family whose two ends are framings in the classes of the two ends of such a wall step.

## Main results

* `Skein.KRel.IsWallStep.exists_wallEquiv_of_isVerticalAtWall`: the two ends of a wall step which
  is vertical at the wall, given the three facts on families of germs which the proof assembles.
* `Skein.KRel.exists_wallEquiv_of_exists_isWallStep`: the two ends of a family which has a
  straightening, a wall step vertical at the wall whose ends are framings in the classes of the
  ends of the family.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

/-- **The two ends of a wall step which is vertical at the wall.**  The two ends of a wall step
whose bands are vertical at the wall, to first order, at all times have vertical realisations,
with any given states, which are equivalent under the moves of the wall presentation.

The theorem is the assembly of three facts on families of germs of tangles, which are its
hypotheses: a family which is vertical at the wall to first order can be reframed so that its
thin bands of one width are tangles at all times and cross the wall vertically and
transversally, with distinct heights over each component of the wall, at the times of a closed
set at which the cores are in good position (`hvert`); the two ends of a family which is
vertical at the wall and has one tangency with the wall have equivalent vertical realisations
(`hcap`), and so have the two ends of a family which is vertical at the wall and has one
exchange of heights on the wall (`hexc`). -/
theorem IsWallStep.exists_wallEquiv_of_isVerticalAtWall (o : Manifold.Orientation I S) {W : Set S}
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
    (hcap : ∀ {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
      {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}, IsWallChart o W e ψ →
      ∀ {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGermFamily I (I.boundary S) C A → IsLocalTangleFamily e C A →
      ∀ {u₀ : ℝ} {k : Fin n ⊕ Fin m} {s₀ : ℝ}, IsWallTangency o W e C A u₀ k s₀ →
      (∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u)) → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (C 0) (A 0) σ T ∧
        IsVerticalRealisation I W (C 1) (A 1) σ T' ∧ WallEquiv o W T T')
    (hexc : ∀ {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGermFamily I (I.boundary S) C A →
      ∀ {u₀ : ℝ} {k₁ k₂ : Fin n ⊕ Fin m} {σ₁ σ₂ : ℝ → ℝ},
      IsWallHeightExchange o W C A u₀ k₁ k₂ σ₁ σ₂ →
      (∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u)) → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (C 0) (A 0) σ T ∧
        IsVerticalRealisation I W (C 1) (A 1) σ T' ∧ WallEquiv o W T T')
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsWallStep o W (I.boundary S) C A)
    (hv : ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u)) (σ : Fin m → Bool → ℤˣ) :
    ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (C 0) (A 0) σ T ∧
      IsVerticalRealisation I W (C 1) (A 1) σ T' ∧ WallEquiv o W T T' := by
  rcases hG.2 with hgood | ⟨e, ψ, u₀, k, s₀, hψ, hloc, hev⟩ | ⟨u₀, k₁, k₂, σ₁, σ₂, hev⟩
  · -- the cores are in good position at all times: a wall isotopy of exactly vertical bands
    obtain ⟨T, T', hT, hT', hTT'⟩ :=
      IsTangleGermFamily.exists_isWallIsotopic_of o hvert hG.1 hgood hv σ
    exact ⟨T, T', hT, hT', wallEquiv_of_isWallIsotopic o hTT'⟩
  · -- one tangency with the wall
    exact hcap hψ hG.1 hloc hev hv σ
  · -- one exchange of heights on the wall
    exact hexc hG.1 hev hv σ

/-- **The two ends of a family with a straightening.**  Let a family of germs of tangles have a
straightening (`hstr`): a wall step with the same cores whose bands are vertical at the wall, to
first order, at all times, which moves where the family does, and whose two ends are framings in
the classes of the two ends of the family.  Then the two ends of the family have vertical
realisations, with any given states, which are equivalent under the moves of the wall
presentation.  Of the straightening the proof uses the wall step, the vertical bands and the
classes of the two ends.

The hypotheses `hvert`, `hcap` and `hexc` are those of
`Skein.KRel.IsWallStep.exists_wallEquiv_of_isVerticalAtWall`. -/
theorem exists_wallEquiv_of_exists_isWallStep (o : Manifold.Orientation I S) {W : Set S}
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
    (hcap : ∀ {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
      {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}, IsWallChart o W e ψ →
      ∀ {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGermFamily I (I.boundary S) C A → IsLocalTangleFamily e C A →
      ∀ {u₀ : ℝ} {k : Fin n ⊕ Fin m} {s₀ : ℝ}, IsWallTangency o W e C A u₀ k s₀ →
      (∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u)) → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (C 0) (A 0) σ T ∧
        IsVerticalRealisation I W (C 1) (A 1) σ T' ∧ WallEquiv o W T T')
    (hexc : ∀ {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGermFamily I (I.boundary S) C A →
      ∀ {u₀ : ℝ} {k₁ k₂ : Fin n ⊕ Fin m} {σ₁ σ₂ : ℝ → ℝ},
      IsWallHeightExchange o W C A u₀ k₁ k₂ σ₁ σ₂ →
      (∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u)) → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (C 0) (A 0) σ T ∧
        IsVerticalRealisation I W (C 1) (A 1) σ T' ∧ WallEquiv o W T T')
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hstr : ∃ (C' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A' : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsWallStep o W (I.boundary S) C' A' ∧
      (∀ u ∈ Icc (0 : ℝ) 1, SameCores (C' u) (C u) (A' u) (A u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C' u) (A' u)) ∧
      (∀ e, IsLocalTangleFamily e C A → IsLocalTangleFamily e C' A') ∧
      FramingHomotopic I (I.boundary S) (C 0) (C' 0) (A 0) (A' 0) ∧
      FramingHomotopic I (I.boundary S) (C 1) (C' 1) (A 1) (A' 1))
    (σ : Fin m → Bool → ℤˣ) :
    ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (C 0) (A 0) σ T ∧
      IsVerticalRealisation I W (C 1) (A 1) σ T' ∧ WallEquiv o W T T' := by
  obtain ⟨C₁, A₁, hstep, -, hv, -, hF0, hF1⟩ := hstr
  obtain ⟨T, T', hT, hT', hTT'⟩ :=
    hstep.exists_wallEquiv_of_isVerticalAtWall o hvert hcap hexc hv σ
  exact ⟨T, T', hT.of_framingHomotopic hF0, hT'.of_framingHomotopic hF1, hTT'⟩

end Skein.KRel
