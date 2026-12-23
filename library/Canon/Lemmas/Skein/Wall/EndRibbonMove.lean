/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.EndRibbon

/-!
# End windows of a boundary tangle moving in a smooth family of ribbons

Let `(c, a)` be a parametrisation of a boundary tangle some of whose arcs leave their ends along
vertical ribbons over plane curves in a chart at the boundary
(`Skein.KRel.IsEndRibbonSystem`).  If these ribbons are the time `0` of a smooth family of such
ribbons whose ends slide along the boundary at fixed heights, then the replacement of the end
windows by the ribbons of the time `u` (`Skein.KRel.replaceEndWindows`) is an isotopy of stated
tangles.

## Main result

* `Skein.KRel.IsTangleParam.exists_isotopicB_endWindows`: the isotopy, with the windows of the
  new parametrisation.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **End windows moving in a smooth family: an isotopy.**  `(c, a)` a parametrisation; for
`k : ι` the arc `j k` leaves its end `e k` along the ribbon `(X k 0, Y k 0, Z k 0)` of the chart
`ψ × f` as far as the distance `w k` (`hwin`).  The families `X k u τ`, `Y k u τ`, `Z k u τ` are
jointly smooth in the time `u` and `τ`; at the times `u ∈ [0, 1]` the ribbons agree with those
of the time `0` from the distance `v k` on, start on the boundary face and leave it at once,
are immersed, lie in the box, are pairwise disjoint and embedded, and sweep only points of the
tangle that lie in the windows; the ends slide along the boundary at fixed heights (`hZ0`), so
no hypothesis on the other ends is needed.  Then the stated tangles of `a` and of a new
parametrisation `a₁`, with any labelling of the ends, are isotopic; the windows of `a₁` are the
ribbons of the time `1`, lengthwise, with the vertical transversals run upwards, and `a₁` is
`a` off the moving parts of the windows. -/
theorem IsTangleParam.exists_isotopicB_endWindows (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) (hp : IsTangleParam I (I.boundary S) c a) {ι : Type*} [Finite ι]
    {j : ι → Fin m} {e : ι → Bool} {w v : ι → ℝ} {X Y Z : ι → ℝ → ℝ → ℝ}
    (hje : Injective fun k => (j k, e k)) (hvw : ∀ k, 0 ≤ v k ∧ v k < w k ∧ w k < 1)
    (hsep : ∀ k k', k ≠ k' → j k = j k' → w k + w k' < 1)
    (hwin : ∀ k, ∀ τ ∈ Icc (0 : ℝ) (w k), ∀ s ∈ Icc (-1 : ℝ) 1,
      a (j k) (fromEnd (e k) τ, s) =
        halfChart ψ f (curveRibbon (X k 0) (Y k 0) (Z k 0) (τ, s)))
    (hX : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => X k q.1 q.2)
    (hY : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => Y k q.1 q.2)
    (hZ : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => Z k q.1 q.2)
    (hfix : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (v k) (w k),
      X k u τ = X k 0 τ ∧ Y k u τ = Y k 0 τ ∧ Z k u τ = Z k 0 τ)
    (hX0 : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, X k u 0 = 0)
    (hXpos : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) (w k), 0 < X k u τ)
    (hZ0 : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, Z k u 0 = Z k 0 0)
    (himm : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) (w k),
      deriv (X k u) τ ≠ 0 ∨ deriv (Y k u) τ ≠ 0)
    (hbox : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) (w k), ∀ s ∈ Icc (-1 : ℝ) 1,
      curveRibbon (X k u) (Y k u) (Z k u) (τ, s) ∈ halfBox)
    (hemb : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k k', ∀ τ ∈ Icc (0 : ℝ) (w k), ∀ τ' ∈ Icc (0 : ℝ) (w k'),
      X k u τ = X k' u τ' → Y k u τ = Y k' u τ' → |Z k u τ - Z k' u τ'| ≤ 1 / 2 →
      k = k' ∧ τ = τ')
    (hfree : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ τ ∈ Icc (0 : ℝ) (w k), ∀ s ∈ Icc (-1 : ℝ) 1,
      halfChart ψ f (curveRibbon (X k u) (Y k u) (Z k u) (τ, s)) ∈ bandSystemSet c a →
      ∃ k' τ' s', τ' ∈ Icc (0 : ℝ) (w k') ∧ s' ∈ Icc (-1 : ℝ) 1 ∧
        halfChart ψ f (curveRibbon (X k u) (Y k u) (Z k u) (τ, s)) =
          a (j k') (fromEnd (e k') τ', s')) :
    ∃ (a₁ : Fin m → ℝ × ℝ → S × ℝ) (h₁ : IsTangleParam I (I.boundary S) c a₁),
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h₁ σ)) ∧
      (∀ k, ∀ τ ∈ Icc (0 : ℝ) (w k), ∀ s ∈ Icc (-1 : ℝ) 1, a₁ (j k) (fromEnd (e k) τ, s) =
        halfChart ψ f (curveRibbon (X k 1) (Y k 1) (Z k 1) (τ, s))) ∧
      ∀ j' p, (∀ k, j k = j' → fromEnd (e k) p.1 ∉ Icc (0 : ℝ) (v k)) → a₁ j' p = a j' p := by
  -- the times are clamped to `[0, 1]`
  set θ : ℝ → ℝ := Real.smoothTransition with hθ
  have hθmem : ∀ u, θ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hθ0 : θ 0 = 0 := Real.smoothTransition.zero
  have hθ1 : θ 1 = 1 := Real.smoothTransition.one
  have hθc : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((θ q.1, q.2) : ℝ × ℝ) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the ends of the windows: boundary points of the tangle over the component of the chart
  have hend0 : ∀ k, ∀ s ∈ Icc (-1 : ℝ) 1, a (j k) (fromEnd (e k) 0, s) =
      halfChart ψ f ((0, Y k 0 0), Z k 0 0 + s / 4) := by
    intro k s hs
    rw [hwin k 0 ⟨le_rfl, (hvw k).1.trans (hvw k).2.1.le⟩ s hs, curveRibbon, hX0 k 0 h01]
  have hendR : ∀ k, ∀ s ∈ Icc (-1 : ℝ) 1, ((fromEnd (e k) 0, s) : ℝ × ℝ) ∈ bandRect :=
    fun k s hs => ⟨fromEnd_mem_Icc (e k) h01, hs⟩
  have hendmem : ∀ k, ∀ s ∈ Icc (-1 : ℝ) 1,
      a (j k) (fromEnd (e k) 0, s) ∈ bandSystemSet c a :=
    fun k s hs => Or.inr (mem_iUnion.2 ⟨j k, _, hendR k s hs, rfl⟩)
  have hendb : ∀ k, ∀ s ∈ Icc (-1 : ℝ) 1,
      a (j k) (fromEnd (e k) 0, s) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
    intro k s hs
    rw [hend0 k s hs, TangleStack.mem_boundary_prod_real_iff]
    change ψ (halfPlanePt 0 (Y k 0 0)) ∈ I.boundary S
    rw [hψ.2.2.2, halfPlanePt_val_zero, max_self]
  have hendc : ∀ k, ∀ s ∈ Icc (-1 : ℝ) 1,
      connectedComponentIn (I.boundary S) (a (j k) (fromEnd (e k) 0, s)).1 =
        connectedComponentIn (I.boundary S) (ψ 0) := by
    intro k s hs
    rw [hend0 k s hs]
    exact (connectedComponentIn_eq (hψ.mem_connectedComponentIn_boundary
      (x := halfPlanePt 0 (Y k 0 0)) (by rw [halfPlanePt_val_zero, max_self]))).symm
  have hendh : ∀ k, ∀ s ∈ Icc (-1 : ℝ) 1,
      (a (j k) (fromEnd (e k) 0, s)).2 = f (Z k 0 0 + s / 4) := by
    intro k s hs
    rw [hend0 k s hs]
    rfl
  -- the hypotheses of the replacement at each time
  have hsys : ∀ u ∈ Icc (0 : ℝ) 1, IsEndRibbonSystem I ψ f c a j e w v (fun k => X k 0)
      (fun k => Y k 0) (fun k => Z k 0) (fun k => X k u) (fun k => Y k u) (fun k => Z k u) := by
    intro u hu
    refine ⟨hje, hvw, hsep, hwin, fun k => ⟨?_, ?_, ?_⟩, fun k => hfix k u hu,
      fun k => hX0 k u hu, fun k => hXpos k u hu, fun k => himm k u hu, fun k => hbox k u hu,
      hemb u hu, hfree u hu, ?_, ?_⟩
    · exact (hX k).comp (contDiff_const.prodMk contDiff_id)
    · exact (hY k).comp (contDiff_const.prodMk contDiff_id)
    · exact (hZ k).comp (contDiff_const.prodMk contDiff_id)
    · -- the ends keep their heights, which are different
      intro k k' hkk
      have hkk' : |Z k 0 0 - Z k' 0 0| ≤ 1 / 2 := by
        rw [← hZ0 k u hu, ← hZ0 k' u hu]
        exact hkk
      have hd := abs_le.1 hkk'
      have hs : -2 * (Z k 0 0 - Z k' 0 0) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hs' : 2 * (Z k 0 0 - Z k' 0 0) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hheq : (a (j k) (fromEnd (e k) 0, -2 * (Z k 0 0 - Z k' 0 0))).2 =
          (a (j k') (fromEnd (e k') 0, 2 * (Z k 0 0 - Z k' 0 0))).2 := by
        rw [hendh k _ hs, hendh k' _ hs']
        congr 1
        ring
      have heq := hp.2.2.2 _ (hendmem k _ hs) _ (hendmem k' _ hs') (hendb k _ hs)
        (hendb k' _ hs') ((hendc k _ hs).trans (hendc k' _ hs').symm) hheq
      obtain ⟨hjj, hpp⟩ := hp.1.2.2.2.1 _ _ _ (hendR k _ hs) _ (hendR k' _ hs') heq
      have h1 : fromEnd (e k) 0 = fromEnd (e k') 0 := congrArg Prod.fst hpp
      have hee : e k = e k' := by
        cases hk1 : e k <;> cases hk2 : e k' <;> simp [hk1, hk2] at h1 ⊢
      exact hje (Prod.ext hjj hee)
    · -- no other end has the height of a point of these ends
      intro k s hs y hy hyb hyc hyh
      refine ⟨k, s, hs, hp.2.2.2 y hy _ (hendmem k s hs) hyb (hendb k s hs)
        (hyc.trans (hendc k s hs).symm) ?_⟩
      rw [hyh, hendh k s hs]
      exact congrArg (fun z => f (z + s / 4)) (hZ0 k u hu)
  -- the family of parametrisations
  set A : ℝ → Fin m → ℝ × ℝ → S × ℝ := fun u => replaceEndWindows j e w
    (fun k => halfChart ψ f ∘ curveRibbon (X k (θ u)) (Y k (θ u)) (Z k (θ u))) a with hA
  have hAT : ∀ u, IsTangleParam I (I.boundary S) c (A u) := fun u =>
    (hsys (θ u) (hθmem u)).isTangleParam hψ hf hp
  have hA0 : A 0 = a := by
    have h0 : A 0 = replaceEndWindows j e w
        (fun k => halfChart ψ f ∘ curveRibbon (X k 0) (Y k 0) (Z k 0)) a := by
      simp only [hA, hθ0]
    rw [h0]
    refine replaceEndWindows_eq_self hje hsep fun k q hq hk => ?_
    have h1 := hwin k _ ⟨fromEnd_nonneg (e k) hq.1, hk⟩ q.2 hq.2
    rw [fromEnd_fromEnd] at h1
    exact h1.symm
  have hsmooth : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) (fun _ : ℝ => c) A := by
    refine ⟨fun i => (hp.1.1.1 i).comp contDiff_snd.contMDiff, fun j' => ?_⟩
    have hF : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × ℝ × ℝ =>
          (halfChart ψ f ∘ curveRibbon (X k (θ z.1)) (Y k (θ z.1)) (Z k (θ z.1)))
            (fromEnd (e k) z.2.1, z.2.2))
        (univ ×ˢ (bandRect ∩ {q | fromEnd (e k) q.1 < w k})) := fun k =>
      contMDiffOn_halfChart_curveRibbon_fromEnd hψ.1 hf.1 (X := fun u => X k (θ u))
        (Y := fun u => Y k (θ u)) (Z := fun u => Z k (θ u)) ((hX k).comp hθc)
        ((hY k).comp hθc) ((hZ k).comp hθc) (e k)
        (fun z hz => (hsys (θ z.1) (hθmem z.1)).fst_nonneg k
          ⟨fromEnd_nonneg (e k) hz.2.1.1, le_of_lt hz.2.2⟩)
    exact contMDiffOn_replaceEndWindows (I := I) hje hsep (P := ℝ) (fun k => (hvw k).2.1)
      (F := fun u k => halfChart ψ f ∘ curveRibbon (X k (θ u)) (Y k (θ u)) (Z k (θ u)))
      (a := a) j' hF (fun u k q hq hv hw => (hsys (θ u) (hθmem u)).apply_fixed k hq hv hw)
      (hp.1.2.1 j')
  refine ⟨A 1, hAT 1, fun {L} σ => ?_, ?_, ?_⟩
  · refine ⟨n, m, fun _ => c, A, σ, hsmooth, fun u _ => hAT u, ?_, rfl⟩
    rw [hA0]
    rfl
  · intro k τ hτ s hs
    have h1 : A 1 (j k) (fromEnd (e k) τ, s) =
        halfChart ψ f (curveRibbon (X k (θ 1)) (Y k (θ 1)) (Z k (θ 1)) (τ, s)) :=
      replaceEndWindows_window hje hsep _ a k hτ (hvw k).2.2.le hs
    rw [h1, hθ1]
  · intro j' p hp'
    exact (hsys (θ 1) (hθmem 1)).replaceEndWindows_eq hp'

end Skein.KRel
