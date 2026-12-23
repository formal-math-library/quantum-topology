/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TwistImplant
import Canon.Lemmas.Skein.Wall.OffWallArc
import Canon.Lemmas.Skein.Wall.WallTrace

/-!
# Thin bands of an implanted family

A smooth family of germs given in the coordinates of a wall chart, along a window of a core,
is implanted into a family of germs of tangles.  If the cores of the family stay off the wall
along the window, the family keeps its cores in good position and stays exactly vertical at the
wall, so that the thin bands of its two ends are equivalent under the moves of the wall
presentation.

## Main results

* `Skein.KRel.exists_thinWallEquiv_of_implant_family`: a germ of a tangle which is the first
  member `ψ ∘ M 0` of the family along the window has thin bands equivalent to those of a germ
  which is its last member `ψ ∘ M 1` there; the new germ has all the properties asked of the
  given one, so that the statement can be applied again to it.
* `Skein.KRel.thinWallEquiv_of_implant_family`: two germs of tangles which are the two ends of
  the family along the window, and coincide off the window, have equivalent thin bands.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

/-- **A stage of an implanted family.**  Let the germ of a tangle `(c, a)`, with cores in good
position and exactly vertical at the wall, be `ψ ∘ M 0` along a window of the component `k₀`:
at the parameter `s₀ + ℓ x`, `x₁ ≤ x ≤ x₂`, and for `|t| ≤ τ`; let `Q` be a set of the chart off
the plane `x = 0` of the wall which contains no other point of the cores; and let `M u` be a
jointly smooth family of maps of the plane into `ℝ³` which coincide with `M 0` off the inner
window `(y₁, y₂)` and which, for the times of `[0, 1]`, are immersions along the first axis whose
cores are injective on the window and stay in `Q`.  Then there is a germ of a tangle which is
`ψ ∘ M 1` along the window, for `|t| ≤ τ / 3`, and `(c, a)` off the inner window, whose thin
bands are equivalent to those of `(c, a)`; its cores are in good position, it is exactly vertical
at the wall, and `Q` contains no other point of its cores. -/
theorem exists_thinWallEquiv_of_implant_family [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I (I.boundary S) c a) (hgood : IsCoreGood o W c a) {τe : ℝ}
    (hτe : 0 < τe) (hex : IsExactAtWall W c a τe)
    {s₀ ℓ x₁ x₂ y₁ y₂ τ : ℝ} (hℓ : 0 < ℓ) (hlt : ℓ * (x₂ - x₁) < 1) (hτ : 0 < τ)
    (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂)
    (hwin : Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) ⊆ interior (coreDom (n := n) (m := m) k₀))
    {M : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hM : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => M q.1 q.2)
    (hstd : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ →
      Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ (M 0 (x, t)))
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : ∀ q ∈ Q, q 0 ≠ 0)
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ ψ '' Q →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x))
    (hMstd : ∀ u x t, x ∉ Ioo y₁ y₂ → M u (x, t) = M 0 (x, t))
    (hMimm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc y₁ y₂, Injective (fderiv ℝ (M u) (x, 0)))
    (hMinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun x => M u (x, 0)) (Icc x₁ x₂))
    (hMbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₁ x₂, M u (x, 0) ∈ Q) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGerm I (I.boundary S) c' a' ∧ IsCoreGood o W c' a' ∧ IsExactAtWall W c' a' τe ∧
      EqOffArc c' c a' a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂) ∧
      (∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ / 3 →
        Sum.elim c' a' k₀ (s₀ + ℓ * x, t) = ψ (M 1 (x, t))) ∧
      (∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c' a' k s ∈ ψ '' Q →
        ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x)) ∧
      ThinWallEquiv o W c c' a a' := by
  have hM₀ : ContDiff ℝ ∞ (M 0) := hM.comp (contDiff_prodMk_right (0 : ℝ))
  obtain ⟨C, A, hG, hoff, hform, hconst⟩ := exists_implant_germ_family hψ hg hℓ hlt hτ hy hwin
    hM₀ hstd hfree hM hMstd hMimm hMinj hMbox
  obtain ⟨hC0, hA0⟩ := hconst 0 fun _ _ => rfl
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hyx : Icc y₁ y₂ ⊆ Icc x₁ x₂ := Icc_subset_Icc hy.1.le hy.2.2.le
  -- the parameters of the inner window
  have hpar : ∀ s ∈ Icc (s₀ + ℓ * y₁) (s₀ + ℓ * y₂),
      ∃ x ∈ Icc y₁ y₂, s = s₀ + ℓ * x := fun s hs => by
    refine ⟨(s - s₀) / ℓ, ⟨?_, ?_⟩, by field_simp; ring⟩
    · rw [le_div_iff₀ hℓ]
      linarith [hs.1]
    · rw [div_le_iff₀ hℓ]
      linarith [hs.2]
  -- the moving arc does not meet the wall
  have hno : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (s₀ + ℓ * y₁) (s₀ + ℓ * y₂),
      (core (C u) (A u) k₀ s).1 ∉ W := by
    intro u hu s hs hmem
    obtain ⟨x, hx, rfl⟩ := hpar s hs
    rw [core_eq_sumElim, hform u x (hyx hx) 0 (by simpa using (div_pos hτ three_pos).le),
      hψ.fst_mem_wall_iff] at hmem
    exact hQ _ (hMbox u hu x (hyx hx)) hmem
  have hiso : ThinWallEquiv o W (C 0) (C 1) (A 0) (A 1) :=
    hG.thinWallEquiv_of_eqOffArc hE o hW hgood hτe hex (fun u _ => hoff u) hno
  rw [hC0, hA0] at hiso
  refine ⟨C 1, A 1, hG.isTangleGerm h11, hgood.of_eqOffArc (hG.isTangleGerm h11) (hoff 1)
    (hno 1 h11), isExactAtWall_of_eqOffArc_of_core_notMem (hG.isTangleGerm h11) hex (hoff 1)
    (hno 1 h11), hoff 1, hform 1, fun k s hs hmem => ?_, hiso⟩
  by_cases hin : ∃ s' ∈ Icc (s₀ + ℓ * y₁) (s₀ + ℓ * y₂), SameParam k k₀ s s'
  · obtain ⟨s', hs', hp⟩ := hin
    obtain ⟨x, hx, rfl⟩ := hpar s' hs'
    exact ⟨x, hyx hx, hp⟩
  · refine hfree k s hs ?_
    rw [core_eq_sumElim] at hmem ⊢
    rwa [← hoff 1 k s hs hin 0]

/-- **The two ends of an implanted family.**  With a germ `(c, a)` and a family `M u` as in
`Skein.KRel.exists_thinWallEquiv_of_implant_family`: a germ of a tangle which is `(c, a)` off
the window and `ψ ∘ M 1` along the window, for small `t`, has thin bands equivalent to those of
`(c, a)`. -/
theorem thinWallEquiv_of_implant_family [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {c₂ : Fin n → ℝ × ℝ → S × ℝ} {a₂ : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I (I.boundary S) c a) (hgood : IsCoreGood o W c a) {τe : ℝ}
    (hτe : 0 < τe) (hex : IsExactAtWall W c a τe)
    {s₀ ℓ x₁ x₂ y₁ y₂ τ τ₂ : ℝ} (hℓ : 0 < ℓ) (hlt : ℓ * (x₂ - x₁) < 1) (hτ : 0 < τ)
    (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂)
    (hwin : Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) ⊆ interior (coreDom (n := n) (m := m) k₀))
    {M : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hM : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => M q.1 q.2)
    (hstd : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ →
      Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ (M 0 (x, t)))
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : ∀ q ∈ Q, q 0 ≠ 0)
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ ψ '' Q →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x))
    (hMstd : ∀ u x t, x ∉ Ioo y₁ y₂ → M u (x, t) = M 0 (x, t))
    (hMimm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc y₁ y₂, Injective (fderiv ℝ (M u) (x, 0)))
    (hMinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun x => M u (x, 0)) (Icc x₁ x₂))
    (hMbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₁ x₂, M u (x, 0) ∈ Q)
    (hg₂ : IsTangleGerm I (I.boundary S) c₂ a₂)
    (hoff₂ : EqOffArc c₂ c a₂ a k₀ (s₀ + ℓ * x₁) (s₀ + ℓ * x₂)) (hτ₂ : 0 < τ₂)
    (h₂ : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ₂ →
      Sum.elim c₂ a₂ k₀ (s₀ + ℓ * x, t) = ψ (M 1 (x, t))) :
    ThinWallEquiv o W c c₂ a a₂ := by
  obtain ⟨c₃, a₃, hg₃, -, -, hoff₃, h₃, -, hequiv⟩ := exists_thinWallEquiv_of_implant_family hE
    o hW hψ hg hgood hτe hex hℓ hlt hτ hy hwin hM hstd hQ hfree hMstd hMimm hMinj hMbox
  refine hequiv.trans hg₃ (thinWallEquiv_of_eqOffArc o W hg₃ hg₂
    (hoff₃.mono (by nlinarith [hy.1]) (by nlinarith [hy.2.2])) hoff₂
    (lt_min (div_pos hτ three_pos) hτ₂) fun s hs t ht => ?_)
  have hx : (s - s₀) / ℓ ∈ Icc x₁ x₂ := by
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hℓ]
      linarith [hs.1]
    · rw [div_le_iff₀ hℓ]
      linarith [hs.2]
  have hs' : s = s₀ + ℓ * ((s - s₀) / ℓ) := by field_simp; ring
  rw [hs', h₃ _ hx t (ht.trans (min_le_left _ _)), h₂ _ hx t (ht.trans (min_le_right _ _))]

end Skein.KRel
