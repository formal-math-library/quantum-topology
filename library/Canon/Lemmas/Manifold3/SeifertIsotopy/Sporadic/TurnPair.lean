/-
A low and a high turn of a knot with foot curves of their bridges.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BridgePair

/-!
# Two turns and their foot curves

A stretch of the knot below a slab and one above it form a turn pair along two curves of a level
when they can be made bridges along these curves, which join the feet of their ends and are
regular at the outer ends. A low and a high arc of the band give such a pair along their
projections; other pairs come from stretches moved across several columns of the band.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsTurnPair`

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsKnotFlow.levelProj_arc`
* `Manifold3.SeifertIsotopy.Thin.isTurnPair_of_sideArc`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- The stretch `[A₁, B₁]` below the level `t₀` and `[A₂, B₂]` above `t₁` can be made bridges
along the curves `W` and `W'` of the level `T`, which join the feet of their ends and are regular
at the outer ends. -/
structure IsTurnPair {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (h : M → ℝ) (γ : ℝ → M) (Θ : ℝ → M → M) (t₀ t₁ T A₁ B₁ A₂ B₂ : ℝ) (W W' : ℝ → M) : Prop where
  bridges : HasBridgePairs h γ Θ t₀ t₁ T A₁ B₁ A₂ B₂ W W'
  lt_low : A₁ < B₁
  lt_high : A₂ < B₂
  ends_low : h (γ A₁) = t₀ ∧ h (γ B₁) = t₀
  ends_high : h (γ A₂) = t₁ ∧ h (γ B₂) = t₁
  below : ∀ u ∈ Ioo A₁ B₁, h (γ u) < t₀
  above : ∀ u ∈ Ioo A₂ B₂, t₁ < h (γ u)
  smooth_low : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W
  smooth_high : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W'
  level_low : ∀ r ∈ Icc (-1 : ℝ) 1, h (W r) = T
  level_high : ∀ r ∈ Icc (-1 : ℝ) 1, h (W' r) = T
  left_low : W (-1) = levelProj h Θ T (γ A₁)
  right_low : W 1 = levelProj h Θ T (γ B₁)
  left_high : W' (-1) = levelProj h Θ T (γ A₂)
  right_high : W' 1 = levelProj h Θ T (γ B₂)
  regular_low : curveVelocity W (-1) ≠ 0
  regular_high : curveVelocity W' 1 ≠ 0

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]
  {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ} {Θ : ℝ → M → M} {t₀ t₁ T c d : ℝ}

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] in
/-- The projection of a regular curve is regular where the height along it is stationary. -/
theorem IsKnotFlow.curveVelocity_levelProj_ne_zero (hΘ : IsKnotFlow h γ Θ c d)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {g : ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ g) {u : ℝ}
    (hgv : curveVelocity g u ≠ 0) (hd : deriv (h ∘ g) u = 0) :
    curveVelocity (fun v => levelProj h Θ T (g v)) u ≠ 0 := by
  intro h0
  set e := T - h (g u)
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) g u := hg.mdifferentiableAt (by simp)
  set Γ : ℝ × ℝ → M := fun p => Θ p.1 (g p.2)
  have hΓ : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Γ p := fun p =>
    ((hΘ.smooth.comp ((contDiff_fst.contMDiff).prodMk
      (hg.comp contDiff_snd.contMDiff))).mdifferentiableAt (by simp))
  have h1 : HasDerivAt (fun v => (T - h (g v), v)) ((0 : ℝ), (1 : ℝ)) u := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_id u)
    have := (((hh.comp hg).contDiff.differentiable (by simp)) u).hasDerivAt.const_sub T
    rwa [hd, neg_zero] at this
  have h2 : HasDerivAt (fun v : ℝ => (e, v)) ((0 : ℝ), (1 : ℝ)) u :=
    (hasDerivAt_const u e).prodMk (hasDerivAt_id u)
  have e1 := curveVelocity_comp (Φ := Γ) (k := fun v => (T - h (g v), v)) (hΓ _) h1
  have e2 := curveVelocity_comp (Φ := Γ) (k := fun v => (e, v)) (hΓ _) h2
  have h3 : curveVelocity (fun v => Θ e (g v)) u = 0 := (e2.trans e1.symm).trans h0
  have hΨ : ∀ (r : ℝ) (x : M), MDifferentiableAt (𝓡 3) (𝓡 3) (fun y => Θ r y) x := fun r x =>
    ((hΘ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt).mdifferentiableAt
      (by simp)
  have hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun v => Θ e (g v)) u = 0 :=
    ContinuousLinearMap.ext_ring (h3.trans rfl)
  refine hgv ?_
  have hcomp := (hΨ (-e) (Θ e (g u))).hasMFDerivAt.comp u
    ((hΨ e (g u)).comp u hgd).hasMFDerivAt
  rw [show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((fun x => Θ e x) ∘ g) u = 0 from hz,
    ContinuousLinearMap.comp_zero] at hcomp
  have he : ((fun x => Θ (-e) x) ∘ (fun x => Θ e x) ∘ g) = g :=
    funext fun v => by simp [← hΘ.map_add, hΘ.map_zero]
  show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g u (1 : ℝ) = 0
  rw [← he, hcomp.mfderiv]
  rfl

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] in
/-- The projection of an arc of the band is a smooth curve of the level, regular at its ends. -/
theorem IsKnotFlow.levelProj_arc {γ₁ : ℝ → M} (hΘ : IsKnotFlow h γ₁ Θ c d)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (B : IsBandMap γ α a) {t : ℝ} {w : ℝ → ℝ × ℝ}
    (hw : IsBandArc (h ∘ a) t w) (ht : t ∈ Icc c d) (hT : T ∈ Icc c d) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun r => levelProj h Θ T (a (w r))) ∧
      (∀ r ∈ Icc (-1 : ℝ) 1, h (levelProj h Θ T (a (w r))) = T) ∧
      ∀ r ∈ Icc (-1 : ℝ) 1, curveVelocity (fun r => levelProj h Θ T (a (w r))) r ≠ 0 := by
  have hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun r => a (w r)) := B.smooth.comp hw.smooth.contMDiff
  refine ⟨(hΘ.smooth.comp ((contMDiff_const.sub hh).prodMk contMDiff_id)).comp hg,
    fun r hr => hΘ.height_levelProj hT (by rw [show h (a (w r)) = t from hw.level r hr]; exact ht),
    fun r hr => ?_⟩
  refine hΘ.curveVelocity_levelProj_ne_zero hh hg ?_ ?_
  · have hstrip : |(w r).1| ≤ 1 := by
      rcases hr.1.eq_or_lt with he | he
      · rw [← he, hw.start]
      rcases hr.2.eq_or_lt with he' | he'
      · rw [he', hw.finish]
      · exact (hw.inside r ⟨he, he'⟩).le
    rw [curveVelocity_comp (Φ := a) (B.smooth.mdifferentiableAt (by simp))
      (hw.smooth.differentiable (by simp) r).hasDerivAt]
    intro h0
    exact hw.velocity r hr (B.immersed _ hstrip (h0.trans
      (_root_.map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) a (w r))).symm))
  · exact (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) r hr).eq_deriv _
      ((hh.comp hg).contDiff.differentiable (by simp) r).hasDerivAt.hasDerivWithinAt
      ((hasDerivWithinAt_const r (Icc (-1 : ℝ) 1) t).congr (fun v hv => hw.level v hv)
        (hw.level r hr))

/-- **A low and a high arc give a turn pair.** -/
theorem isTurnPair_of_sideArc (o : Manifold.Orientation (𝓡 3) M) (B : IsBandMap γ α a)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg₀ : IsRegularLevel (h ∘ a) t₀)
    (hreg₁ : IsRegularLevel (h ∘ a) t₁) (hΘ : IsKnotFlow h γ Θ c d)
    (hfin : ∀ v ∈ Icc c d, (range γ ∩ h ⁻¹' {v}).Finite)
    {e e' μ μ' A₁ B₁ A₂ B₂ : ℝ} {w w' : ℝ → ℝ × ℝ}
    (hμ : ∀ u : ℝ, a (e, (α : ℝ)⁻¹ * u + μ) = γ u)
    (hμ' : ∀ u : ℝ, a (e', (α : ℝ)⁻¹ * u + μ') = γ u)
    (hlow : IsSideArc (h ∘ a) t₀ e ((α : ℝ)⁻¹ * A₁ + μ) ((α : ℝ)⁻¹ * B₁ + μ) w)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e'
      ((α : ℝ)⁻¹ * A₂ + μ') ((α : ℝ)⁻¹ * B₂ + μ') w')
    (hc : c ≤ t₀) (ht : t₀ < t₁) (hd : t₁ ≤ d) (hT : T ∈ Icc c d) :
    IsTurnPair h γ Θ t₀ t₁ T A₁ B₁ A₂ B₂ (fun r => levelProj h Θ T (a (w r)))
      fun r => levelProj h Θ T (a (w' r)) := by
  have hwlev : IsBandArc (h ∘ a) t₁ w' := by simpa [comp_def] using hhigh.arc.neg
  obtain ⟨hWs, hWt, hWv⟩ := hΘ.levelProj_arc hh B hlow.arc ⟨hc, ht.le.trans hd⟩ hT
  obtain ⟨hW's, hW't, hW'v⟩ := hΘ.levelProj_arc hh B hwlev ⟨hc.trans ht.le, hd⟩ hT
  have hlam : 0 < (α : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (by have := B.two_le; omega))
  exact {
    bridges := hasBridgePairs_of_sideArc o B hh hreg₀ hreg₁ hΘ hfin hμ hμ' hlow hhigh hc hd
    lt_low := (hlow.edge_slopes hreg₀ hlam rfl rfl).1
    lt_high := (hhigh.edge_slopes hreg₁.neg hlam rfl rfl).1
    ends_low := ⟨by rw [← hμ A₁]; exact hlow.apply_ends.1, by rw [← hμ B₁]; exact hlow.apply_ends.2⟩
    ends_high := ⟨by rw [← hμ' A₂]; exact neg_inj.1 hhigh.apply_ends.1,
      by rw [← hμ' B₂]; exact neg_inj.1 hhigh.apply_ends.2⟩
    below := fun u hu => by
      rw [← hμ u]
      exact hlow.below _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    above := fun u hu => by
      rw [← hμ' u]
      exact neg_lt_neg_iff.1 (hhigh.below _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩)
    smooth_low := hWs
    smooth_high := hW's
    level_low := hWt
    level_high := hW't
    left_low := by rw [hlow.left, hμ]
    right_low := by rw [hlow.right, hμ]
    left_high := by rw [hhigh.left, hμ']
    right_high := by rw [hhigh.right, hμ']
    regular_low := hWv _ (left_mem_Icc.2 (by norm_num))
    regular_high := hW'v _ (right_mem_Icc.2 (by norm_num)) }

end Manifold3.SeifertIsotopy.Thin
