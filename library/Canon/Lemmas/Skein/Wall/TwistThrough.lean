/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Unwind
import Canon.Lemmas.Skein.Wall.TwistAffine
import Canon.Lemmas.Skein.Wall.OffWallArc
import Canon.Lemmas.Skein.Wall.ExchangeWindow
import Canon.Lemmas.Skein.Wall.RealisationUnique

/-!
# The twist through the wall: a local homotopy of framings

Let `G u`, `B u` be a family of germs of tangles with constant cores which is stationary off an
arc of one core, the arc lying over the unit disc of a wall chart and carrying at most one wall
parameter, and let the thin bands of one width of its two ends be tangles which cross the wall
vertically and transversally with distinct heights.  Then the stated tangles of the two ends
are equivalent under the moves of the wall presentation, as soon as a full turn of a standard
band goes through the wall (`Skein.KRel.HasFullTurn`).

If the arc has no wall parameter the family is exactly vertical at the wall at all times and
its thin bands of small widths are a wall isotopy.  If it has one, the homotopy of the framing
along the arc is unwound (`Skein.KRel.exists_twist_of_local_family`): up to wall isotopies the
two ends are two germs which are affine along a window about the wall parameter and differ by
a number of full turns to one side of the wall parameter, undone to the other side; these are
equivalent (`Skein.KRel.thinWallEquiv_of_twist_of`), a full turn being carried through the wall.

## Main results

* `Skein.KRel.wallEquiv_of_local_family_of`: the two ends of a local homotopy of framings are
  equivalent under the moves of the wall presentation.
* `Skein.KRel.IsVerticalRealisation.wallEquiv_of_hasFullTurn`: two vertical realisations of one
  germ of a tangle are equivalent under the moves of the wall presentation.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

/-- **The twist through the wall, for a local homotopy of framings.**  Let `G u`, `B u` be a
family of germs of tangles with constant cores in good position with respect to the wall, which
is stationary off an arc `[s₁, s₂]` of one core; let the arc lie over the unit disc of a wall
chart and carry at most one wall parameter.  If the thin bands of the width `w` are tangles at
all times and, at the times `0` and `1`, cross `W × ℝ` vertically and transversally with
distinct heights over each component of `W`, the stated tangles they sweep out at the times `0`
and `1`, with the same states at the ends, are equivalent under the moves of the wall
presentation, provided that a full turn of a standard band goes through the wall. -/
theorem wallEquiv_of_local_family_of [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hmodel : HasFullTurn I o W n m)
    (hW : IsWallCurve I W)
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {G : ℝ → Fin n → ℝ × ℝ → S × ℝ} {B : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I (I.boundary S) G B)
    (hcore : ∀ u ∈ Icc (0 : ℝ) 1, SameCores (G u) (G 0) (B u) (B 0))
    (hgood : IsCoreGood o W (G 0) (B 0))
    {k₀ : Fin n ⊕ Fin m} {s₁ s₂ : ℝ}
    (h12 : Icc s₁ s₂ ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hstat : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (¬∃ s' ∈ Icc s₁ s₂, SameParam k k₀ s s') →
      ∀ t, Sum.elim (G u) (B u) k (s, t) = Sum.elim (G 0) (B 0) k (s, t))
    (hdisc : ∀ s ∈ Icc s₁ s₂, (core (G 0) (B 0) k₀ s).1 ∈ e.symm '' Metric.ball 0 1)
    (hone : ∀ s ∈ Icc s₁ s₂, ∀ s' ∈ Icc s₁ s₂, (core (G 0) (B 0) k₀ s).1 ∈ W →
      (core (G 0) (B 0) k₀ s').1 ∈ W → s = s')
    {w : ℝ} (hw : 0 < w)
    (hT : ∀ u ∈ Icc (0 : ℝ) 1,
      IsTangleParam I (I.boundary S) (thinBand w (G u)) (thinBand w (B u)))
    (hvert : ∀ u ∈ ({0, 1} : Set ℝ),
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w (G u) i p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w (G u) i) p) ∧
      (∀ j, ∀ p ∈ bandRect, (thinBand w (B u) j p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w (B u) j) p) ∧
      ∀ p ∈ bandSystemSet (thinBand w (G u)) (thinBand w (B u)),
        ∀ q ∈ bandSystemSet (thinBand w (G u)) (thinBand w (B u)), p.1 ∈ W → q.1 ∈ W →
        connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q)
    (σ : Fin m → Bool → ℤˣ) {T T' : StatedSurfaceTangle I S}
    (h0 : T.1 = (bandSystemSet (thinBand w (G 0)) (thinBand w (B 0)),
      bandEnds (thinBand w (B 0)) σ))
    (h1 : T'.1 = (bandSystemSet (thinBand w (G 1)) (thinBand w (B 1)),
      bandEnds (thinBand w (B 1)) σ)) :
    WallEquiv o W T T' := by
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hg0 := hG.isTangleGerm h0mem
  have hg1 := hG.isTangleGerm h1mem
  have hv0 := hvert 0 (by simp)
  have hv1 := hvert 1 (by simp)
  have hex0 : IsExactAtWall W (G 0) (B 0) w :=
    isExactAtWall_of_isVerticalCrossing hw hv0.1 hv0.2.1
  have hex1 : IsExactAtWall W (G 1) (B 1) w :=
    isExactAtWall_of_isVerticalCrossing hw hv1.1 hv1.2.1
  have key : ThinWallEquiv o W (G 0) (G 1) (B 0) (B 1) := by
    by_cases hwall : ∃ s ∈ Icc s₁ s₂, (core (G 0) (B 0) k₀ s).1 ∈ W
    · -- a wall parameter on the arc: a window about it
      obtain ⟨s₀, hs₀, hW₀⟩ := hwall
      have hsrc₀ : (core (G 0) (B 0) k₀ s₀).1 ∈ e.source := by
        obtain ⟨q, -, hq⟩ := hdisc s₀ hs₀
        rw [← hq]
        exact e.map_target (by rw [hψ.isFibreChart.target_eq]; trivial)
      obtain ⟨δ₀, hδ₀, hwin₀⟩ := hgood.isCoreTransverse.exists_pos_forall_mem_Icc
        (fun x hx => hW.exists_isWallChart hE o x hx) hg0 hψ (interior_subset (h12 hs₀)) hsrc₀ hW₀
      have hδ : 0 < min δ₀ (1 / 3) := lt_min hδ₀ (by norm_num)
      have hδ2 : min δ₀ (1 / 3) < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hsub : Icc (s₀ - min δ₀ (1 / 3)) (s₀ + min δ₀ (1 / 3)) ⊆ Icc (s₀ - δ₀) (s₀ + δ₀) :=
        Icc_subset_Icc (by linarith [min_le_left δ₀ (1 / 3)]) (by linarith [min_le_left δ₀ (1 / 3)])
      obtain ⟨δ', δ₁, τ', κ, c₁, c₂, a₁, a₂, α, Θ, M, hδ₁, hδ₁', hδ'δ, hτ', hκ, hgc₁, hgc₂, hc₁,
        hc₂, hoff, hex₁, hα, hα0, hαne, hαs₀, hΘ, hΘend, hΘs₀, haff₁, haff₂, hE02, hE11⟩ :=
        exists_twist_of_local_family hE o hW hψ hG hcore hgood hstat hW₀
          (fun s hs h => hone s hs s₀ hs₀ h hW₀) hδ hδ2 (fun s hs => (hwin₀ s (hsub hs)).1)
          (fun s hs => (hwin₀ s (hsub hs)).2.1) (fun s hs => (hwin₀ s (hsub hs)).2.2.1) hw hex0
          hex1
      -- the two affine germs differ by full turns
      have hsub' : Icc (s₀ - δ') (s₀ + δ') ⊆ Icc (s₀ - δ₀) (s₀ + δ₀) :=
        (Icc_subset_Icc (by linarith) (by linarith)).trans hsub
      have hwin' : Icc (s₀ - δ') (s₀ + δ') ⊆ interior (coreDom (n := n) (m := m) k₀) :=
        fun s hs => (hwin₀ s (hsub' hs)).1
      have hceq : ∀ s ∈ Icc (s₀ - δ') (s₀ + δ'), core c₁ a₁ k₀ s = core (G 0) (B 0) k₀ s :=
        fun s hs => hc₁ k₀ s (interior_subset (hwin' hs))
      have hmem : s₀ ∈ Icc (s₀ - δ') (s₀ + δ') := ⟨by linarith, by linarith⟩
      have htw : ThinWallEquiv o W c₁ c₂ a₁ a₂ :=
        thinWallEquiv_of_twist_of hE o hmodel hW hψ hgc₁ hgc₂ (hc₂.trans hc₁.symm)
          (hgood.of_sameCores_on hg0 hc₁) hδ₁ hδ₁' (lt_of_le_of_lt hδ'δ hδ2) hτ' hκ hwin'
          (fun s hs => by rw [hceq s hs]; exact (hwin₀ s (hsub' hs)).2.1)
          (fun s hs => by
            rw [SameCores.deriv_chart_core_eq hc₁ (hwin' hs)]
            exact (hwin₀ s (hsub' hs)).2.2.1)
          (by rw [hceq s₀ hmem]; exact hW₀) hoff hex₁ hα hα0 hαne hαs₀ hΘ hΘend hΘs₀
          (fun s t hs ht => by
            rw [hceq s (abs_sub_le_iff_mem_Icc.1 hs)]
            exact haff₁ s t hs ht)
          (fun s t hs ht => by
            rw [hceq s (abs_sub_le_iff_mem_Icc.1 hs)]
            exact haff₂ s t hs ht)
      exact (hE02.trans hgc₂ htw.symm).trans hgc₁ hE11
    · -- no wall parameter on the arc: the family is exactly vertical at the wall at all times
      exact hG.thinWallEquiv hE o hW (fun u hu => hgood.of_sameCores_on hg0 (hcore u hu)) hw
        fun u hu => isExactAtWall_of_eqOffArc_of_core_notMem (hG.isTangleGerm hu) hex0
          (hstat u hu) fun s hs h => hwall ⟨s, hs, by
            rwa [← hcore u hu k₀ s (interior_subset (h12 hs))]⟩
  exact key.wallEquiv hg0 hg1 hw (hT 0 h0mem) hv0 (hT 1 h1mem) hv1 σ h0 h1

/-- **Uniqueness of the vertical realisation.**  Two vertical realisations of one germ of a
tangle are equivalent under the moves of the wall presentation, provided that a full turn of a
standard band goes through the wall. -/
theorem IsVerticalRealisation.wallEquiv_of_hasFullTurn [T2Space S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {W : Set S}
    (hmodel : HasFullTurn I o W n m) (hW : IsWallCurve I W)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → ℤˣ}
    {T T' : StatedSurfaceTangle I S} (hT : IsVerticalRealisation I W c a σ T)
    (hT' : IsVerticalRealisation I W c a σ T') : WallEquiv o W T T' :=
  hT.wallEquiv_of hE o hW
    (fun hψ _ _ hG hcore hgood _ _ _ h12 hstat hdisc hone _ hw hT hvert σ _ _ h0 h1 =>
      wallEquiv_of_local_family_of hE o hmodel hW hψ hG hcore hgood h12 hstat hdisc hone hw hT
        hvert σ h0 h1)
    hT'

end Skein.KRel
