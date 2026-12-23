/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ExchangeEnds
import Canon.Lemmas.Skein.Wall.ExchangeGerm
import Canon.Lemmas.Skein.Wall.Framing
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Lemmas.Skein.Wall.StepsLemmas
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Skein.Wall.WallEquiv
import Canon.Lemmas.Skein.Wall.WallFinite
import Canon.Lemmas.Skein.Wall.WallParams

/-!
# A transversal coincidence of heights on the wall is a height exchange

Let a family of germs of tangles, vertical at the wall, have one transversal coincidence of the
heights of two wall points `p₁`, `p₂` at the time `u₀` (`Skein.KRel.IsWallHeightExchange`).  This
file joins the two ends of the family, by chains of families in good position and vertical at
the wall, to two germs with vertical realisations which differ by the exchange of the heights of
two crossings on the wall (`Skein.StatedTangle.IsWallHeightExchange`).

The germ `G₀` at the time of the event is shifted by `z ↦ z + θ b x`, where `b` is the bump
function around the base point of `p₁` of `Skein.KRel.IsWallHeightExchange.exists_bump` and
`θ > 0` is small against the gap of the heights of the wall points of `G₀`: in the shifted
germ `p₁` lies just above `p₂`, the other wall points of their component of the wall are far,
and the order of the heights of all other pairs is that of `G₀`.  Two changes of heights of
the shifted germ, one keeping the order of the wall points and one reversing `p₁`, `p₂`, with
vertical realisations which differ by a height exchange, are an input; the first is joined to
the beginning of the family and the second to its end
(`Skein.KRel.IsWallHeightExchange.isChain_left`, `isChain_right`), when the heights of `p₁`
and `p₂` cross downwards; otherwise the two points are exchanged.

## Main results

* `Skein.KRel.IsWallHeightExchange.swap`: the two followed wall points may be exchanged.
* `Skein.KRel.IsWallHeightExchange.exists_isWallHeightExchange_of_deriv_neg`: the statement
  above when the first followed point crosses the second downwards, from the exchange of two
  close wall points of a germ in good position.
* `Skein.KRel.IsWallHeightExchange.exists_isWallHeightExchange`: the statement above.
* `Skein.KRel.exists_wallEquiv_of_isWallHeightExchange`: the two ends of the family have
  vertical realisations which are equivalent under the moves of the wall presentation.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein.KRel

/-- The distances between the different points of a finite set of real numbers are bounded below
by a positive number. -/
theorem exists_pos_forall_le_abs_sub_of_finite {T : Set ℝ} (hT : T.Finite) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ y ∈ T, ∀ y' ∈ T, y ≠ y' → γ ≤ |y - y'| := by
  have hQ : ((fun q : ℝ × ℝ => |q.1 - q.2|) '' ((T ×ˢ T) ∩ {q | q.1 ≠ q.2})).Finite :=
    ((hT.prod hT).subset inter_subset_left).image _
  rcases ((fun q : ℝ × ℝ => |q.1 - q.2|) '' ((T ×ˢ T) ∩ {q | q.1 ≠ q.2})).eq_empty_or_nonempty
    with h | h
  · refine ⟨1, one_pos, fun y hy y' hy' hne => ?_⟩
    have h1 : |y - y'| ∈ (fun q : ℝ × ℝ => |q.1 - q.2|) '' ((T ×ˢ T) ∩ {q | q.1 ≠ q.2}) :=
      ⟨(y, y'), ⟨⟨hy, hy'⟩, hne⟩, rfl⟩
    rw [h] at h1
    exact absurd h1 (notMem_empty _)
  · obtain ⟨γ, hγ, hmin⟩ := exists_min_image _ id hQ h
    obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hγ
    exact ⟨_, abs_pos.2 (sub_ne_zero.2 hq), fun y hy y' hy' hne =>
      hmin _ ⟨(y, y'), ⟨⟨hy, hy'⟩, hne⟩, rfl⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

/-- **The two followed points exchanged.**  The two followed wall points of a transversal
coincidence of heights on the wall may be named in the other order. -/
theorem IsWallHeightExchange.swap {o : Manifold.Orientation I S} {W : Set S}
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    {u₀ : ℝ} {k₁ k₂ : Fin n ⊕ Fin m} {σ₁ σ₂ : ℝ → ℝ}
    (hev : IsWallHeightExchange o W C A u₀ k₁ k₂ σ₁ σ₂) :
    IsWallHeightExchange o W C A u₀ k₂ k₁ σ₂ σ₁ := by
  refine ⟨hev.mem, hev.good, hev.transverse, ⟨hev.contDiff.2, hev.contDiff.1⟩, fun u hu => ?_,
    fun h => hev.ne h.symm, hev.component.symm, hev.height_eq.symm, ?_,
    fun k k' s hs s' hs' hw hw' hc hz => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hev.wall u hu
    exact ⟨h2, h1, h4, h3⟩
  · have h : (fun u => (core (C u) (A u) k₂ (σ₂ u)).2 - (core (C u) (A u) k₁ (σ₁ u)).2) =
        fun u => -((core (C u) (A u) k₁ (σ₁ u)).2 - (core (C u) (A u) k₂ (σ₂ u)).2) := by
      funext u
      ring
    rw [h, deriv.fun_neg]
    exact neg_ne_zero.2 hev.speed
  · rcases hev.unique k k' s hs s' hs' hw hw' hc hz with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

/-- **A coincidence of heights on the wall is a height exchange, downward case.**  Let a family
of germs of tangles, vertical at the wall, have one transversal coincidence of the heights of
two wall points, the first crossing the second downwards.  Let every germ in good position which
is vertical at the wall have a vertical realisation (`hfrm`), and let every germ in good
position with a vertical realisation and two wall points `p₁` above `p₂` over one
component of the wall, close in height and isolated in height from the other wall points of that
component, have changes of heights `Φ₁` (keeping the order of the wall points) and `Φ₂`
(reversing `p₁`, `p₂` only) with vertical realisations which differ by a height exchange on the
wall (`hX`).  Then there are germs `(c₀, a₀)` and `(c₁, a₁)`, joined to the two ends of the family
by chains of families in good position and vertical at the wall, with vertical realisations
`T₁`, `T₂` such that `T₂` is `T₁` with the heights of two crossings exchanged on the wall. -/
theorem IsWallHeightExchange.exists_isWallHeightExchange_of_deriv_neg [T2Space S]
    (hE : Module.finrank ℝ E = 2) {o : Manifold.Orientation I S} {W : Set S}
    (hW : IsWallCurve I W)
    (hfrm : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → IsCoreGood o W c a → IsVerticalAtWall o W c a →
      ∀ σ : Fin m → Bool → ℤˣ, ∃ T, IsVerticalRealisation I W c a σ T)
    (hX : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → IsCoreGood o W c a →
      ∀ {σ : Fin m → Bool → ℤˣ} {T₀ : StatedSurfaceTangle I S},
      IsVerticalRealisation I W c a σ T₀ → ∀ {k₁ k₂ : Fin n ⊕ Fin m} {s₁ s₂ L : ℝ},
      s₁ ∈ coreDom (n := n) (m := m) k₁ → s₂ ∈ coreDom (n := n) (m := m) k₂ →
      (core c a k₁ s₁).1 ∈ W → (core c a k₂ s₂).1 ∈ W →
      connectedComponentIn W (core c a k₁ s₁).1 = connectedComponentIn W (core c a k₂ s₂).1 →
      (core c a k₁ s₁).1 ≠ (core c a k₂ s₂).1 → (core c a k₂ s₂).2 < (core c a k₁ s₁).2 →
      32 * ((core c a k₁ s₁).2 - (core c a k₂ s₂).2) ≤ L →
      (∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c a k s).1 ∈ W →
        connectedComponentIn W (core c a k s).1 = connectedComponentIn W (core c a k₂ s₂).1 →
        |(core c a k s).2 - (core c a k₂ s₂).2| ≤ L →
        SameParam k k₁ s s₁ ∨ SameParam k k₂ s s₂) →
      ∃ (Φ₁ Φ₂ : S → ℝ → ℝ) (T₁ T₂ : StatedSurfaceTangle I S),
        IsFibreHeightChange I Φ₁ ∧ IsFibreHeightChange I Φ₂ ∧
        (∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k, ∀ s' ∈ coreDom (n := n) (m := m) k',
          (core c a k s).1 ∈ W → (core c a k' s').1 ∈ W →
          connectedComponentIn W (core c a k s).1 = connectedComponentIn W (core c a k' s').1 →
          (core c a k s).2 < (core c a k' s').2 →
          (heightMap Φ₁ (core c a k s)).2 < (heightMap Φ₁ (core c a k' s')).2) ∧
        (∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k, ∀ s' ∈ coreDom (n := n) (m := m) k',
          (core c a k s).1 ∈ W → (core c a k' s').1 ∈ W →
          connectedComponentIn W (core c a k s).1 = connectedComponentIn W (core c a k' s').1 →
          (core c a k s).2 < (core c a k' s').2 →
          ¬(SameParam k k₂ s s₂ ∧ SameParam k' k₁ s' s₁) →
          (heightMap Φ₂ (core c a k s)).2 < (heightMap Φ₂ (core c a k' s')).2) ∧
        (heightMap Φ₂ (core c a k₁ s₁)).2 < (heightMap Φ₂ (core c a k₂ s₂)).2 ∧
        IsVerticalRealisation I W (fun i q => heightMap Φ₁ (c i q))
          (fun j q => heightMap Φ₁ (a j q)) σ T₁ ∧
        IsVerticalRealisation I W (fun i q => heightMap Φ₂ (c i q))
          (fun j q => heightMap Φ₂ (a j q)) σ T₂ ∧
        StatedTangle.IsWallHeightExchange o W T₁ T₂)
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I (I.boundary S) C A)
    {u₀ : ℝ} {k₁ k₂ : Fin n ⊕ Fin m} {σ₁ σ₂ : ℝ → ℝ}
    (hev : IsWallHeightExchange o W C A u₀ k₁ k₂ σ₁ σ₂)
    (hvert : ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u))
    (hD : deriv (fun u => (core (C u) (A u) k₁ (σ₁ u)).2 - (core (C u) (A u) k₂ (σ₂ u)).2) u₀ < 0)
    (σ : Fin m → Bool → ℤˣ) :
    ∃ (c₀ c₁ : Fin n → ℝ × ℝ → S × ℝ) (a₀ a₁ : Fin m → ℝ × ℝ → S × ℝ)
      (T₁ T₂ : StatedSurfaceTangle I S),
      IsChain (fun K L => IsTangleGermFamily I (I.boundary S) K L ∧
          (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (K u) (L u)) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (K u) (L u)) (C 0) c₀ (A 0) a₀ ∧
      IsChain (fun K L => IsTangleGermFamily I (I.boundary S) K L ∧
          (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (K u) (L u)) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (K u) (L u)) c₁ (C 1) a₁ (A 1) ∧
      IsVerticalRealisation I W c₀ a₀ σ T₁ ∧ IsVerticalRealisation I W c₁ a₁ σ T₂ ∧
      StatedTangle.IsWallHeightExchange o W T₁ T₂ := by
  obtain ⟨b, η, τ, hη, hτ, hb, hb0, hb1, hb2, hN⟩ := hev.exists_bump hE hW hG
  have hu₀ : u₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hev.mem
  have hg₀ : IsTangleGerm I (I.boundary S) (C u₀) (A u₀) := hG.isTangleGerm hu₀
  obtain ⟨hs₁, hs₂, hw₁, hw₂⟩ := hev.wall u₀ hu₀
  have hz : (core (C u₀) (A u₀) k₁ (σ₁ u₀)).2 = (core (C u₀) (A u₀) k₂ (σ₂ u₀)).2 :=
    hev.height_eq
  -- the wall points of the germ at the time of the event are finitely many
  have hfin : (wallParams W (C u₀) (A u₀)).Finite :=
    hev.transverse.finite_wallParams hW.isClosed (hW.exists_isWallChart hE o) hg₀
  have hrep : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core (C u₀) (A u₀) k s).1 ∈ W →
      ∃ p ∈ wallParams W (C u₀) (A u₀), core (C u₀) (A u₀) k s = core (C u₀) (A u₀) p.1 p.2 := by
    intro k s hs hw
    obtain ⟨p, hp⟩ := hg₀.exists_wallParams_sameParam hs hw
    exact ⟨p.1, p.2, hp.core_eq hg₀⟩
  -- the gap `γ` of their heights and a bound `B` of the bump function at their base points
  obtain ⟨γ, hγ, hgap₀⟩ := exists_pos_forall_le_abs_sub_of_finite
    (hfin.image fun p => (core (C u₀) (A u₀) p.1 p.2).2)
  obtain ⟨B₀, hB₀⟩ := (hfin.image fun p => |b (core (C u₀) (A u₀) p.1 p.2).1|).bddAbove
  have hgap : ∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k, ∀ s' ∈ coreDom (n := n) (m := m) k',
      (core (C u₀) (A u₀) k s).1 ∈ W → (core (C u₀) (A u₀) k' s').1 ∈ W →
      (core (C u₀) (A u₀) k s).2 ≠ (core (C u₀) (A u₀) k' s').2 →
      γ ≤ |(core (C u₀) (A u₀) k s).2 - (core (C u₀) (A u₀) k' s').2| := by
    intro k k' s hs s' hs' hw hw' hne
    obtain ⟨p, hp, hpe⟩ := hrep k s hs hw
    obtain ⟨p', hp', hpe'⟩ := hrep k' s' hs' hw'
    rw [hpe, hpe'] at hne ⊢
    exact hgap₀ _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ hne
  obtain ⟨B, hB, hbB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (core (C u₀) (A u₀) k s).1 ∈ W → |b (core (C u₀) (A u₀) k s).1| ≤ B := by
    refine ⟨max B₀ 0, le_max_right _ _, fun k s hs hw => ?_⟩
    obtain ⟨p, hp, hpe⟩ := hrep k s hs hw
    rw [hpe]
    exact (hB₀ ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  -- the shift `θ`, small against the gap
  obtain ⟨θ, hθ, hθτ, hθγ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ τ ∧ 33 * θ + 2 * (θ * B) < γ := by
    have h2 : 0 < 34 + 2 * B := by linarith
    refine ⟨min τ (γ / (34 + 2 * B)), lt_min hτ (div_pos hγ h2), min_le_left _ _, ?_⟩
    have h1 : min τ (γ / (34 + 2 * B)) ≤ γ / (34 + 2 * B) := min_le_right _ _
    have h3 : 0 < γ / (34 + 2 * B) := div_pos hγ h2
    have h4 : γ / (34 + 2 * B) * (34 + 2 * B) = γ := div_mul_cancel₀ _ h2.ne'
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 33 + 2 * B)]
  have hθB : 0 ≤ θ * B := mul_nonneg hθ.le hB
  have hV : IsFibreHeightChange I fun x z => z + θ * b x := isFibreHeightChange_add_mul hb hb0 θ
  -- the shift keeps the order of the wall points with different heights
  have hVord : ∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k, ∀ s' ∈ coreDom (n := n) (m := m) k',
      (core (C u₀) (A u₀) k s).1 ∈ W → (core (C u₀) (A u₀) k' s').1 ∈ W →
      (core (C u₀) (A u₀) k s).2 < (core (C u₀) (A u₀) k' s').2 →
      (core (C u₀) (A u₀) k s).2 + θ * b (core (C u₀) (A u₀) k s).1 <
        (core (C u₀) (A u₀) k' s').2 + θ * b (core (C u₀) (A u₀) k' s').1 := by
    intro k k' s hs s' hs' hw hw' hlt
    have h1 := hgap k k' s hs s' hs' hw hw' hlt.ne
    rw [abs_of_neg (sub_neg.2 hlt)] at h1
    have h2 : θ * b (core (C u₀) (A u₀) k s).1 ≤ θ * B :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbB k s hs hw)) hθ.le
    have h3 : θ * -B ≤ θ * b (core (C u₀) (A u₀) k' s').1 :=
      mul_le_mul_of_nonneg_left (abs_le.1 (hbB k' s' hs' hw')).1 hθ.le
    linarith
  -- the shifted germ: in good position, vertical at the wall, with a vertical realisation
  have hBg : IsTangleGerm I (I.boundary S)
      (fun i q => heightMap (fun x z => z + θ * b x) (C u₀ i q))
      fun j q => heightMap (fun x z => z + θ * b x) (A u₀ j q) := hV.isTangleGerm hg₀
  have hBgood : IsCoreGood o W (fun i q => heightMap (fun x z => z + θ * b x) (C u₀ i q))
      fun j q => heightMap (fun x z => z + θ * b x) (A u₀ j q) :=
    ⟨hev.transverse.heightMap _, hN u₀ hu₀ (by simpa using hη.le) θ
      (by rwa [abs_of_pos hθ]) (by rw [← hz, sub_self]; exact hθ.ne')⟩
  obtain ⟨T₀, hT₀⟩ := hfrm hBg hBgood (IsVerticalAtWall.heightMap hg₀ (hvert u₀ hu₀) hV) σ
  -- its two wall points `p₁` above `p₂` are close and isolated in height
  have hXB := hX hBg hBgood hT₀ (k₁ := k₁) (k₂ := k₂) (s₁ := σ₁ u₀) (s₂ := σ₂ u₀)
    (L := 32 * θ) hs₁ hs₂
  simp only [core_heightMap, heightMap_fst, heightMap_snd] at hXB
  have hlt : (core (C u₀) (A u₀) k₂ (σ₂ u₀)).2 + θ * b (core (C u₀) (A u₀) k₂ (σ₂ u₀)).1 <
      (core (C u₀) (A u₀) k₁ (σ₁ u₀)).2 + θ * b (core (C u₀) (A u₀) k₁ (σ₁ u₀)).1 := by
    rw [hb1, hb2, hz]
    linarith
  obtain ⟨Φ₁, Φ₂, T₁, T₂, hΦ₁, hΦ₂, hord₁, hord₂, hrev, hT₁, hT₂, hex⟩ :=
    hXB hw₁ hw₂ hev.component
      (fun h => by
        have h1 := hb1
        rw [h, hb2] at h1
        exact zero_ne_one h1)
      hlt
      (by
        rw [hb1, hb2, hz]
        linarith)
      (by
        intro k s hs hw hc habs
        by_contra hcon
        have hne : (core (C u₀) (A u₀) k s).2 ≠ (core (C u₀) (A u₀) k₂ (σ₂ u₀)).2 := by
          intro heq
          rcases hev.unique k k₂ s hs (σ₂ u₀) hs₂ hw hw₂ hc heq with h | ⟨h, -⟩ | ⟨h, -⟩
          · exact hcon (Or.inr h)
          · exact hcon (Or.inl h)
          · exact hcon (Or.inr h)
        have h1 := hgap k k₂ s hs (σ₂ u₀) hs₂ hw hw₂ hne
        have h2 : |θ * b (core (C u₀) (A u₀) k s).1| ≤ θ * B := by
          rw [abs_mul, abs_of_pos hθ]
          exact mul_le_mul_of_nonneg_left (hbB k s hs hw) hθ.le
        rw [hb2, mul_zero, add_zero] at habs
        have h3 : |(core (C u₀) (A u₀) k s).2 - (core (C u₀) (A u₀) k₂ (σ₂ u₀)).2| ≤
            |(core (C u₀) (A u₀) k s).2 + θ * b (core (C u₀) (A u₀) k s).1 -
              (core (C u₀) (A u₀) k₂ (σ₂ u₀)).2| + |θ * b (core (C u₀) (A u₀) k s).1| := by
          have h4 : (core (C u₀) (A u₀) k s).2 - (core (C u₀) (A u₀) k₂ (σ₂ u₀)).2 =
              (core (C u₀) (A u₀) k s).2 + θ * b (core (C u₀) (A u₀) k s).1 -
                (core (C u₀) (A u₀) k₂ (σ₂ u₀)).2 - θ * b (core (C u₀) (A u₀) k s).1 := by
            ring
          rw [h4]
          exact abs_sub _ _
        linarith)
  -- the two changes of heights of the germ at the time of the event
  have hL := hev.isChain_left hE hW hG hvert (hΦ₁.comp hV)
    (fun k k' s hs s' hs' hw hw' hc h =>
      hord₁ k k' s hs s' hs' hw hw' hc (hVord k k' s hs s' hs' hw hw' h))
    (mul_neg_of_pos_of_neg
      (sub_pos.2 (hord₁ k₂ k₁ (σ₂ u₀) hs₂ (σ₁ u₀) hs₁ hw₂ hw₁ hev.component.symm hlt)) hD)
  have hR := hev.isChain_right hE hW hG hvert (hΦ₂.comp hV)
    (fun k k' s hs s' hs' hw hw' hc h =>
      hord₂ k k' s hs s' hs' hw hw' hc (hVord k k' s hs s' hs' hw hw' h) fun hsame => by
        rw [hsame.1.core_eq hg₀, hsame.2.core_eq hg₀] at h
        exact h.ne hz.symm)
    (mul_pos_of_neg_of_neg (sub_neg.2 hrev) hD)
  exact ⟨_, _, _, _, T₁, T₂, hL, hR, hT₁, hT₂, hex⟩

/-- **A coincidence of heights is a height exchange, for germs.**  A family of germs of
tangles, vertical at the wall, with one transversal coincidence of heights on the wall: there
are germs `(c₀, a₀)` and `(c₁, a₁)`, joined to the two ends of the family by chains of families
in good position and vertical at the wall, with vertical realisations `T₁`, `T₂` such that `T₂`
is `T₁` with the heights of two crossings exchanged on the wall, or `T₁` is `T₂` with them
exchanged.  The hypothesis `hfrm` says that a germ in good position which is vertical at the
wall has a vertical realisation.  The germ at the time of the event is shifted by a small
multiple of a bump function around the base point of one of the two wall points, and the
exchange of two close wall points of the shifted germ
(`Skein.KRel.exists_isWallHeightExchange_of_isCoreGood`) is joined to the two ends of the
family. -/
theorem IsWallHeightExchange.exists_isWallHeightExchange [T2Space S]
    (hE : Module.finrank ℝ E = 2) {o : Manifold.Orientation I S} {W : Set S}
    (hW : IsWallCurve I W)
    (hfrm : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → IsCoreGood o W c a → IsVerticalAtWall o W c a →
      ∀ σ : Fin m → Bool → ℤˣ, ∃ T, IsVerticalRealisation I W c a σ T)
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I (I.boundary S) C A)
    {u₀ : ℝ} {k₁ k₂ : Fin n ⊕ Fin m} {σ₁ σ₂ : ℝ → ℝ}
    (hev : IsWallHeightExchange o W C A u₀ k₁ k₂ σ₁ σ₂)
    (hvert : ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u))
    (σ : Fin m → Bool → ℤˣ) :
    ∃ (c₀ c₁ : Fin n → ℝ × ℝ → S × ℝ) (a₀ a₁ : Fin m → ℝ × ℝ → S × ℝ)
      (T₁ T₂ : StatedSurfaceTangle I S),
      IsChain (fun K L => IsTangleGermFamily I (I.boundary S) K L ∧
          (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (K u) (L u)) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (K u) (L u)) (C 0) c₀ (A 0) a₀ ∧
      IsChain (fun K L => IsTangleGermFamily I (I.boundary S) K L ∧
          (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (K u) (L u)) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (K u) (L u)) c₁ (C 1) a₁ (A 1) ∧
      IsVerticalRealisation I W c₀ a₀ σ T₁ ∧ IsVerticalRealisation I W c₁ a₁ σ T₂ ∧
      (StatedTangle.IsWallHeightExchange o W T₁ T₂ ∨
        StatedTangle.IsWallHeightExchange o W T₂ T₁) := by
  have hX : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → IsCoreGood o W c a →
      ∀ {σ : Fin m → Bool → ℤˣ} {T₀ : StatedSurfaceTangle I S},
      IsVerticalRealisation I W c a σ T₀ → ∀ {k₁ k₂ : Fin n ⊕ Fin m} {s₁ s₂ L : ℝ},
      s₁ ∈ coreDom (n := n) (m := m) k₁ → s₂ ∈ coreDom (n := n) (m := m) k₂ →
      (core c a k₁ s₁).1 ∈ W → (core c a k₂ s₂).1 ∈ W →
      connectedComponentIn W (core c a k₁ s₁).1 = connectedComponentIn W (core c a k₂ s₂).1 →
      (core c a k₁ s₁).1 ≠ (core c a k₂ s₂).1 → (core c a k₂ s₂).2 < (core c a k₁ s₁).2 →
      32 * ((core c a k₁ s₁).2 - (core c a k₂ s₂).2) ≤ L →
      (∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c a k s).1 ∈ W →
        connectedComponentIn W (core c a k s).1 = connectedComponentIn W (core c a k₂ s₂).1 →
        |(core c a k s).2 - (core c a k₂ s₂).2| ≤ L →
        SameParam k k₁ s s₁ ∨ SameParam k k₂ s s₂) → _ :=
    fun hg hgood _ _ hT₀ _ _ _ _ _ hs₁ hs₂ hw₁ hw₂ hcomp hne hlt hclose hiso =>
      exists_isWallHeightExchange_of_isCoreGood hE hW hg hgood hT₀ hs₁ hs₂ hw₁ hw₂ hcomp hne hlt
        hclose hiso
  rcases hev.speed.lt_or_gt with hD | hD
  · obtain ⟨c₀, c₁, a₀, a₁, T₁, T₂, h1, h2, h3, h4, h5⟩ :=
      hev.exists_isWallHeightExchange_of_deriv_neg hE hW hfrm hX hG hvert hD σ
    exact ⟨c₀, c₁, a₀, a₁, T₁, T₂, h1, h2, h3, h4, Or.inl h5⟩
  · have hD' : deriv (fun u => (core (C u) (A u) k₂ (σ₂ u)).2 -
        (core (C u) (A u) k₁ (σ₁ u)).2) u₀ < 0 := by
      have h : (fun u => (core (C u) (A u) k₂ (σ₂ u)).2 - (core (C u) (A u) k₁ (σ₁ u)).2) =
          fun u => -((core (C u) (A u) k₁ (σ₁ u)).2 - (core (C u) (A u) k₂ (σ₂ u)).2) := by
        funext u
        ring
      rw [h, deriv.fun_neg]
      exact neg_lt_zero.2 hD
    obtain ⟨c₀, c₁, a₀, a₁, T₁, T₂, h1, h2, h3, h4, h5⟩ :=
      hev.swap.exists_isWallHeightExchange_of_deriv_neg hE hW hfrm hX hG hvert hD' σ
    exact ⟨c₀, c₁, a₀, a₁, T₁, T₂, h1, h2, h3, h4, Or.inl h5⟩

/-- **The two ends of a family with one exchange of heights on the wall.**  The two ends of a
family of germs of tangles which is vertical at the wall and has one exchange of heights on the
wall have vertical realisations, with any given states, which are equivalent under the moves of
the wall presentation.  The two facts used besides the germ form are hypotheses: the two ends of
a family in good position and vertical at the wall at all times have equivalent vertical
realisations (`hiso`), and two vertical realisations of one germ are equivalent (`huniq`). -/
theorem exists_wallEquiv_of_isWallHeightExchange [T2Space S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {W : Set S}
    (hW : IsWallCurve I W)
    (hiso : ∀ {K : ℝ → Fin n → ℝ × ℝ → S × ℝ} {L : ℝ → Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGermFamily I (I.boundary S) K L →
      (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (K u) (L u)) →
      (∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (K u) (L u)) → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (K 0) (L 0) σ T ∧
        IsVerticalRealisation I W (K 1) (L 1) σ T' ∧ WallEquiv o W T T')
    (huniq : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
      {σ : Fin m → Bool → ℤˣ} {T T' : StatedSurfaceTangle I S},
      IsVerticalRealisation I W c a σ T → IsVerticalRealisation I W c a σ T' →
      WallEquiv o W T T')
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I (I.boundary S) C A)
    {u₀ : ℝ} {k₁ k₂ : Fin n ⊕ Fin m} {σ₁ σ₂ : ℝ → ℝ}
    (hev : IsWallHeightExchange o W C A u₀ k₁ k₂ σ₁ σ₂)
    (hvert : ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u)) (σ : Fin m → Bool → ℤˣ) :
    ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (C 0) (A 0) σ T ∧
      IsVerticalRealisation I W (C 1) (A 1) σ T' ∧ WallEquiv o W T T' := by
  -- a germ in good position which is vertical at the wall has a vertical realisation
  have hfrm : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → IsCoreGood o W c a → IsVerticalAtWall o W c a →
      ∀ σ : Fin m → Bool → ℤˣ, ∃ T, IsVerticalRealisation I W c a σ T := by
    intro c a hg hgood hv σ
    obtain ⟨T, -, hT, -⟩ := hiso hg.isTangleGermFamily_const (fun _ _ => hgood) (fun _ _ => hv) σ
    exact ⟨T, hT⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨T, hT⟩ := hfrm (hG.isTangleGerm h0) (hev.good 0 h0 hev.mem.1.ne) (hvert 0 h0) σ
  obtain ⟨T', hT'⟩ := hfrm (hG.isTangleGerm h1) (hev.good 1 h1 hev.mem.2.ne') (hvert 1 h1) σ
  obtain ⟨c₀, c₁, a₀, a₁, T₁, T₂, hch₀, hch₁, hT₁, hT₂, hex⟩ :=
    hev.exists_isWallHeightExchange hE hW hfrm hG hvert σ
  have htrans : ∀ x y z : StatedSurfaceTangle I S, WallEquiv o W x y → WallEquiv o W y z →
      WallEquiv o W x z := fun _ _ _ h h' => h.trans h'
  have hstep : ∀ (K : ℝ → Fin n → ℝ × ℝ → S × ℝ) (L : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      (IsTangleGermFamily I (I.boundary S) K L ∧
        (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (K u) (L u)) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (K u) (L u)) →
      ∃ t t' : StatedSurfaceTangle I S, IsVerticalRealisation I W (K 0) (L 0) σ t ∧
        IsVerticalRealisation I W (K 1) (L 1) σ t' ∧ WallEquiv o W t t' :=
    fun K L h => hiso h.1 h.2.1 h.2.2 σ
  have e₀ : WallEquiv o W T T₁ :=
    hch₀.rel_of_realisations (V := fun c a t => IsVerticalRealisation I W c a σ t) htrans
      (fun _ _ _ _ h h' => huniq h h') hstep hT hT₁
  have e₁ : WallEquiv o W T₂ T' :=
    hch₁.rel_of_realisations (V := fun c a t => IsVerticalRealisation I W c a σ t) htrans
      (fun _ _ _ _ h h' => huniq h h') hstep hT₂ hT'
  have e : WallEquiv o W T₁ T₂ := by
    rcases hex with hex | hex
    · exact wallEquiv_of_isWallHeightExchange hT₁.isWallTransverse hT₂.isWallTransverse hex
    · exact (wallEquiv_of_isWallHeightExchange hT₂.isWallTransverse hT₁.isWallTransverse hex).symm
  exact ⟨T, T', hT, hT', (e₀.trans e).trans e₁⟩

end Skein.KRel
