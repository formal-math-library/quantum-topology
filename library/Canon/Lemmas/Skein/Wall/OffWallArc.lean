/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ExactEquiv
import Canon.Lemmas.Skein.Wall.ConvexFraming
import Canon.Lemmas.Skein.Wall.ExactVertical

/-!
# Germs which differ along an arc off the wall

Two germs of tangles which coincide near the cores have the same thin bands.  A germ of a tangle
which coincides with a given germ off an arc of one core, the new position of the arc not
meeting the wall, has the wall points of the given germ: good position of the cores and exact
verticality at the wall pass to it.  Hence a family of germs of tangles which moves only along
an arc of a core which stays off the wall has ends with equivalent thin bands.

## Main results

* `Skein.KRel.thinWallEquiv_of_eqOffArc`: two germs of tangles which coincide off an arc of a
  core and, near the core, along the arc, have equivalent thin bands.
* `Skein.KRel.IsCoreGood.of_eqOffArc`, `Skein.KRel.isExactAtWall_of_eqOffArc_of_core_notMem`:
  good position of the cores and exact verticality at the wall pass to a germ which differs only
  along an arc of a core whose new position does not meet the wall.
* `Skein.KRel.IsTangleGermFamily.thinWallEquiv_of_eqOffArc`: the ends of a family which moves
  only along an arc off the wall have equivalent thin bands.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

/-! ### Germs which agree near the cores -/

/-- Germs which agree near the cores have the same thin bands of small widths. -/
theorem thinWallEquiv_of_forall_eq (o : Manifold.Orientation I S) (W : Set S) {τ : ℝ}
    (hτ : 0 < τ)
    (h : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t, |t| ≤ τ →
      Sum.elim c a k (s, t) = Sum.elim c' a' k (s, t)) : ThinWallEquiv o W c c' a a' := by
  refine ⟨τ, hτ, fun w hw hwτ σ T T' hT hT' => ?_⟩
  have hTT : T = T' := Subtype.ext (hT.trans ((thinBand_sets_congr hw hwτ h σ).trans hT'.symm))
  rw [hTT]
  exact WallEquiv.refl o W T'

/-- Two germs of tangles which coincide with a third germ off an arc of a core, and with each
other near the core along the arc, have the same thin bands of small widths. -/
theorem thinWallEquiv_of_eqOffArc (o : Manifold.Orientation I S) (W : Set S) {X : Set S}
    {c₁ c₂ : Fin n → ℝ × ℝ → S × ℝ} {a₁ a₂ : Fin m → ℝ × ℝ → S × ℝ}
    (hg₁ : IsTangleGerm I X c₁ a₁) (hg₂ : IsTangleGerm I X c₂ a₂) {s₁ s₂ τ : ℝ}
    (hoff₁ : EqOffArc c₁ c a₁ a k₀ s₁ s₂) (hoff₂ : EqOffArc c₂ c a₂ a k₀ s₁ s₂) (hτ : 0 < τ)
    (h : ∀ s ∈ Icc s₁ s₂, ∀ t, |t| ≤ τ →
      Sum.elim c₁ a₁ k₀ (s, t) = Sum.elim c₂ a₂ k₀ (s, t)) : ThinWallEquiv o W c₁ c₂ a₁ a₂ := by
  refine thinWallEquiv_of_forall_eq o W hτ fun k s hs t ht => ?_
  by_cases hin : ∃ s' ∈ Icc s₁ s₂, SameParam k k₀ s s'
  · obtain ⟨s', hs', hp⟩ := hin
    rw [hp.sumElim_eq hg₁ t, hp.sumElim_eq hg₂ t]
    exact h s' hs' t ht
  · rw [hoff₁ k s hs hin t, hoff₂ k s hs hin t]

/-! ### Arcs off the wall -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The parameters of the cores which are not points of an arc of one core form an open set. -/
theorem eventually_not_exists_sameParam {k : Fin n ⊕ Fin m} {s s₁ s₂ : ℝ}
    (h : ¬∃ s' ∈ Icc s₁ s₂, SameParam k k₀ s s') :
    ∀ᶠ r in 𝓝 s, ¬∃ s' ∈ Icc s₁ s₂, SameParam k k₀ r s' := by
  by_cases hk : k = k₀
  · subst hk
    by_cases hl : k.isLeft
    · have hz : ∀ z : ℤ, s + z ∉ Icc s₁ s₂ := fun z hz =>
        h ⟨s + z, hz, Eq.refl k, Or.inr ⟨hl, z, Eq.refl _⟩⟩
      have h1 : s₁ ≤ s + (⌈s₁ - s⌉ : ℤ) := by linarith [Int.le_ceil (s₁ - s)]
      have h2 : s + (⌈s₁ - s⌉ : ℤ) - 1 < s₁ := by linarith [Int.ceil_lt_add_one (s₁ - s)]
      have h3 : s₂ < s + (⌈s₁ - s⌉ : ℤ) := by
        by_contra hcon
        exact hz _ ⟨h1, not_lt.1 hcon⟩
      have hε : 0 < min (s + (⌈s₁ - s⌉ : ℤ) - s₂) (s₁ - (s + (⌈s₁ - s⌉ : ℤ) - 1)) :=
        lt_min (by linarith) (by linarith)
      filter_upwards [Metric.ball_mem_nhds s hε] with r hr
      rw [Metric.mem_ball, Real.dist_eq, lt_min_iff, abs_lt, abs_lt] at hr
      rintro ⟨s', hs', hp⟩
      obtain ⟨z, rfl⟩ : ∃ z : ℤ, s' = r + z := by
        rcases hp.2 with rfl | ⟨-, z, rfl⟩
        · exact ⟨0, by simp⟩
        · exact ⟨z, Eq.refl _⟩
      rcases le_or_gt ⌈s₁ - s⌉ z with hzz | hzz
      · have : ((⌈s₁ - s⌉ : ℤ) : ℝ) ≤ z := by exact_mod_cast hzz
        linarith [hs'.2, hr.1.1]
      · have : (z : ℝ) ≤ (⌈s₁ - s⌉ : ℤ) - 1 := by
          have : z ≤ ⌈s₁ - s⌉ - 1 := by omega
          exact_mod_cast this
        linarith [hs'.1, hr.2.2]
    · have hs : s ∉ Icc s₁ s₂ := fun hs => h ⟨s, hs, SameParam.rfl⟩
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with r hr
      rintro ⟨s', hs', -, rfl | ⟨hl', -⟩⟩
      · exact hr hs'
      · exact hl hl'
  · exact Filter.Eventually.of_forall fun r ⟨_, _, hp⟩ => hk hp.1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A parameter of a core of a germ of a tangle whose point lies over the wall is not a point of
an arc of a core which does not meet the wall. -/
theorem not_exists_sameParam_of_mem_wall {W X : Set S} (hg : IsTangleGerm I X c a)
    {s₁ s₂ : ℝ} (hno : ∀ s ∈ Icc s₁ s₂, (core c a k₀ s).1 ∉ W) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hW : (core c a k s).1 ∈ W) : ¬∃ s' ∈ Icc s₁ s₂, SameParam k k₀ s s' := by
  rintro ⟨s', hs', hp⟩
  exact hno s' hs' (by rw [← hp.core_eq hg]; exact hW)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A germ of a tangle which coincides with a germ exactly vertical at the wall off an arc of a
core, the arc of the new core not meeting the wall, is exactly vertical at the wall. -/
theorem isExactAtWall_of_eqOffArc_of_core_notMem {W X : Set S} (hg' : IsTangleGerm I X c' a')
    {τ : ℝ} (hex : IsExactAtWall W c a τ) {s₁ s₂ : ℝ} (hoff : EqOffArc c' c a' a k₀ s₁ s₂)
    (hno : ∀ s ∈ Icc s₁ s₂, (core c' a' k₀ s).1 ∉ W) : IsExactAtWall W c' a' τ := by
  intro k s hs hW
  have heq : ∀ t, Sum.elim c' a' k (s, t) = Sum.elim c a k (s, t) :=
    hoff k s hs (not_exists_sameParam_of_mem_wall hg' hno hW)
  have hcs : core c' a' k s = core c a k s := by
    rw [core_eq_sumElim, core_eq_sumElim]
    exact heq 0
  rw [hcs] at hW ⊢
  obtain ⟨h1, h2⟩ := hex k s hs hW
  refine ⟨fun t ht => by rw [heq]; exact h1 t ht, ?_⟩
  have : (fun t => (Sum.elim c' a' k (s, t)).2) = fun t => (Sum.elim c a k (s, t)).2 :=
    funext fun t => by rw [heq]
  rw [this]
  exact h2

/-- A germ of a tangle which coincides with a germ with cores in good position off an arc of a
core, the arc of the new core not meeting the wall, has its cores in good position. -/
theorem IsCoreGood.of_eqOffArc {o : Manifold.Orientation I S} {W X : Set S}
    (hgood : IsCoreGood o W c a) (hg' : IsTangleGerm I X c' a') {s₁ s₂ : ℝ}
    (hoff : EqOffArc c' c a' a k₀ s₁ s₂)
    (hno : ∀ s ∈ Icc s₁ s₂, (core c' a' k₀ s).1 ∉ W) : IsCoreGood o W c' a' := by
  have hcore : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (¬∃ s' ∈ Icc s₁ s₂, SameParam k k₀ s s') → core c' a' k s = core c a k s :=
    fun k s hs hin => by
      rw [core_eq_sumElim, core_eq_sumElim]
      exact hoff k s hs hin 0
  refine ⟨fun e ψ hψ k s hs hsrc h0 => ?_, fun k k' s hs s' hs' hw hw' hcomp hh => ?_⟩
  · have hin := not_exists_sameParam_of_mem_wall hg' hno ((hψ.mem_wall_iff _ hsrc).2 h0)
    have hev : (fun r => e (core c' a' k r).1 0) =ᶠ[𝓝 s] fun r => e (core c a k r).1 0 := by
      filter_upwards [mem_interior_iff_mem_nhds.1 (hψ.mem_interior_coreDom hg' hs hsrc),
        eventually_not_exists_sameParam hin] with r hr hr'
      rw [hcore k r hr hr']
    rw [hev.deriv_eq]
    rw [hcore k s hs hin] at hsrc h0
    exact hgood.1 e ψ hψ k s hs hsrc h0
  · have e1 := hcore k s hs (not_exists_sameParam_of_mem_wall hg' hno hw)
    have e2 := hcore k' s' hs' (not_exists_sameParam_of_mem_wall hg' hno hw')
    rw [e1] at hw hcomp hh
    rw [e2] at hw' hcomp hh
    exact hgood.2 k k' s hs s' hs' hw hw' hcomp hh

/-! ### Families which move along an arc off the wall -/

/-- **A family which moves along an arc off the wall.**  Let a family of germs of tangles
coincide, at all times of `[0, 1]`, with a germ `(c, a)` off an arc of the component `k₀`, the
arc of the moving core never meeting the wall, and let `(c, a)` have its cores in good position
and be exactly vertical at the wall.  Then the thin bands of the two ends of the family are
equivalent under the moves of the wall presentation. -/
theorem IsTangleGermFamily.thinWallEquiv_of_eqOffArc [T2Space S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {W : Set S}
    (hW : IsWallCurve I W) {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I (I.boundary S) C A) (hgood : IsCoreGood o W c a) {τ : ℝ}
    (hτ : 0 < τ) (hex : IsExactAtWall W c a τ) {s₁ s₂ : ℝ}
    (hoff : ∀ u ∈ Icc (0 : ℝ) 1, EqOffArc (C u) c (A u) a k₀ s₁ s₂)
    (hno : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc s₁ s₂, (core (C u) (A u) k₀ s).1 ∉ W) :
    ThinWallEquiv o W (C 0) (C 1) (A 0) (A 1) :=
  hG.thinWallEquiv hE o hW
    (fun u hu => hgood.of_eqOffArc (hG.isTangleGerm hu) (hoff u hu) (hno u hu)) hτ
    fun u hu => isExactAtWall_of_eqOffArc_of_core_notMem (hG.isTangleGerm hu) hex (hoff u hu)
      (hno u hu)

end Skein.KRel
