/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerPosition.EndChart
import Canon.Lemmas.Skein.EndNormal.Window
import Canon.Lemmas.Skein.Wall.ThinIsotopic

/-!
# Pushing the velocities of the shadows at the ends of arcs

A germ of a tangle which is a vertical ribbon near the ends of its arcs is moved by an isotopy,
at fixed heights and in small windows at the ends, so that the velocity of the shadow at every
end changes by a given vector which does not point outwards and is killed by a coordinate that
does not vanish on the old velocity.  In each window this coordinate stays monotone, so the
windows stay embedded whatever the size of the vector; distinct ends are distinct points of
`S × ℝ`, so small windows do not meet.

## Main definitions and results

* `Skein.KRel.pushCoord`: the pushed coordinates of the shadow of an end window.
* `Skein.KRel.pushShadow`: the shadows with both end windows replaced.
* `Skein.KRel.IsTangleGerm.exists_thinIsotopic_pushEnds`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- The two ends of a parameter of the unit interval are not both near. -/
theorem end_unique {b b' : Bool} {t w w' : ℝ} (h : fromEnd b t ≤ w) (h' : fromEnd b' t ≤ w')
    (hww : w + w' < 1) : b = b' := by
  cases b <;> cases b' <;> simp only [fromEnd_false, fromEnd_true] at h h' <;>
    first | rfl | linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {n m : ℕ}

/-- The coordinates of the shadow of an end window pushed by the vector `δ`: at the distance `τ`
from the end the push is `u * (τ * β τ)` times `δ`. -/
def pushCoord (a : Fin m → ℝ × ℝ → S × ℝ) (β : ℝ → ℝ) (δ : EuclideanSpace ℝ (Fin 2))
    (j : Fin m) (b : Bool) (u τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  endCoord a j b τ + (Real.smoothTransition u * (τ * β τ)) • δ

/-- The shadows of the arcs with the two end windows of length `w` pushed. -/
def pushShadow (a : Fin m → ℝ × ℝ → S × ℝ) (w : Fin m × Bool → ℝ)
    (D : Fin m × Bool → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ) (j : Fin m) (q : ℝ × ℝ) : S :=
  if q.1 < w (j, false) then
    (extChartAt (𝓡∂ 2) (endShadow a j false 0)).symm (D (j, false) u q.1)
  else if 1 - q.1 < w (j, true) then
    (extChartAt (𝓡∂ 2) (endShadow a j true 0)).symm (D (j, true) u (1 - q.1))
  else (a j q).1

/-- Off the windows the pushed shadow is the shadow. -/
theorem pushShadow_of_le (a : Fin m → ℝ × ℝ → S × ℝ) {w : Fin m × Bool → ℝ}
    (D : Fin m × Bool → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ) {j : Fin m} {q : ℝ × ℝ}
    (h : ∀ b, w (j, b) ≤ fromEnd b q.1) : pushShadow a w D u j q = (a j q).1 := by
  have h0 := h false
  have h1 := h true
  simp only [fromEnd_false, fromEnd_true] at h0 h1
  rw [pushShadow, if_neg (not_lt.2 h0), if_neg (not_lt.2 h1)]

/-- In a window the pushed shadow is given by the coordinates. -/
theorem pushShadow_of_lt (a : Fin m → ℝ × ℝ → S × ℝ) {w : Fin m × Bool → ℝ}
    (hw : ∀ k, w k ≤ 1 / 4) (D : Fin m × Bool → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ)
    {j : Fin m} {b : Bool} {q : ℝ × ℝ} (h : fromEnd b q.1 < w (j, b)) :
    pushShadow a w D u j q =
      (extChartAt (𝓡∂ 2) (endShadow a j b 0)).symm (D (j, b) u (fromEnd b q.1)) := by
  cases b <;> simp only [fromEnd_false, fromEnd_true] at h ⊢
  · rw [pushShadow, if_pos h]
  · rw [pushShadow, if_neg (by linarith [hw (j, false), hw (j, true)]), if_pos h]

variable [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ}
  {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **Pushed velocities at the ends.**  Let a germ of a tangle be, near the ends of its arcs, the
vertical ribbon of unit speed over its cores, and let `δ k` be, for every end `k`, a vector with
nonnegative first coordinate whose coordinate `i k` is zero, where the coordinate `i k` of the
velocity of the shadow is not zero.  Then the germ has thin bands isotopic to those of a germ
with the same closed components and the same end points and heights, again vertical near the
ends, whose velocities at the ends are those of the given germ plus the vectors `δ k`. -/
theorem IsTangleGerm.exists_thinIsotopic_pushEnds (hg : IsTangleGerm (𝓡∂ 2) X c a) {w₀ : ℝ}
    (hw₀ : 0 < w₀)
    (hvert : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ w₀ ∨ 1 - w₀ ≤ t → ∀ s,
      a j (t, s) = ((a j (t, 0)).1, (a j (t, 0)).2 + s))
    (δ : Fin m × Bool → EuclideanSpace ℝ (Fin 2)) (i : Fin m × Bool → Fin 2)
    (hδ0 : ∀ k, 0 ≤ δ k 0) (hδi : ∀ k, δ k (i k) = 0)
    (hi : ∀ k, endVelocity a k.1 k.2 (i k) ≠ 0) (L : Type*) :
    ∃ (a' : Fin m → ℝ × ℝ → S × ℝ) (w : ℝ), IsTangleGerm (𝓡∂ 2) X c a' ∧ 0 < w ∧ w ≤ 1 / 4 ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ w ∨ 1 - w ≤ t → ∀ s,
        a' j (t, s) = ((a' j (t, 0)).1, (a' j (t, 0)).2 + s)) ∧
      (∀ j b, endShadow a' j b 0 = endShadow a j b 0) ∧
      (∀ j b, endVelocity a' j b = endVelocity a j b + δ (j, b)) ∧
      ThinIsotopic (𝓡∂ 2) X L c c a a' := by
  classical
  choose w₁ hw₁ hw₁₀ hw₁4 hsrc hsm hX0 hvel hder using
    fun k : Fin m × Bool => hg.exists_coord_window k.1 k.2 (hi k) hw₀
  set φ : Fin m × Bool → PartialEquiv S (EuclideanSpace ℝ (Fin 2)) :=
    fun k => extChartAt (𝓡∂ 2) (endShadow a k.1 k.2 0) with hφ
  set H : Fin m × Bool → ℝ → ℝ := fun k τ => (a k.1 (fromEnd k.2 τ, 0)).2 with hH
  have hsub : ∀ k, Icc (0 : ℝ) (w₁ k) ⊆ Icc 0 1 := fun k =>
    Icc_subset_Icc le_rfl (by linarith [hw₁4 k])
  -- the end points are different points of `S × ℝ`
  set pt : Fin m × Bool → S × ℝ := fun k => (endShadow a k.1 k.2 0, H k 0) with hpt
  have hend : ∀ b : Bool, fromEnd b 0 ∈ ({0, 1} : Set ℝ) := fun b => by cases b <;> simp
  have hptinj : Injective pt := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨rfl, hbb⟩ := hg.end_height j j' _ (hend b) _ (hend b')
      (congrArg (connectedComponentIn X) h1) h2
    have : b = b' := by cases b <;> cases b' <;> simp at hbb ⊢
    rw [this]
  obtain ⟨V, hV, hVd⟩ := (Set.finite_range pt).t2_separation
  -- the points of the cores away from an end
  set K : Fin m × Bool → Set (S × ℝ) := fun k => (⋃ i, (fun s => c i (s, 0)) '' Icc (0 : ℝ) 1) ∪
    ⋃ j, (fun τ => a j (fromEnd k.2 τ, 0)) ''
      (if j = k.1 then Icc (w₁ k) 1 else Icc 0 1) with hK
  have hKc : ∀ k, IsClosed (K k) := by
    intro k
    refine ((isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn ?_).union
      (isCompact_iUnion fun j => ?_)).isClosed
    · exact ((hg.closed.1 i).continuous.comp (by fun_prop)).continuousOn
    · have hcont : ContinuousOn (fun τ => a j (fromEnd k.2 τ, 0)) (Icc 0 1) :=
        (hg.contMDiffOn j).continuousOn.comp
          (((contDiff_fromEnd k.2).continuous.prodMk continuous_const).continuousOn)
          fun τ hτ => ⟨fromEnd_mem_Icc k.2 hτ, mem_univ _⟩
      split_ifs
      · exact isCompact_Icc.image_of_continuousOn
          (hcont.mono (Icc_subset_Icc (hw₁ k).le le_rfl))
      · exact isCompact_Icc.image_of_continuousOn hcont
  have hKpt : ∀ k, pt k ∉ K k := by
    intro k hk
    have hpk : pt k = a k.1 (fromEnd k.2 0, 0) := rfl
    rw [hpk] at hk
    rcases hk with hk | hk
    · obtain ⟨i, s, -, hs⟩ := mem_iUnion.1 hk
      exact hg.closed_ne_arc i s k.1 _ (fromEnd_mem_Icc k.2 ⟨le_rfl, zero_le_one⟩) hs
    · obtain ⟨j, τ, hτ, hs⟩ := mem_iUnion.1 hk
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := by
        split_ifs at hτ
        exacts [⟨(hw₁ k).le.trans hτ.1, hτ.2⟩, hτ]
      obtain ⟨rfl, he⟩ := hg.arc_injective j k.1 _ (fromEnd_mem_Icc k.2 hτ') _
        (fromEnd_mem_Icc k.2 ⟨le_rfl, zero_le_one⟩) hs
      rw [if_pos rfl] at hτ
      have h0 : τ = 0 := by
        have h1 := congrArg (fromEnd k.2) he
        rwa [fromEnd_fromEnd, fromEnd_fromEnd] at h1
      linarith [hw₁ k, hτ.1]
  set N : Fin m × Bool → Set (S × ℝ) := fun k => V (pt k) ∩ (K k)ᶜ with hN
  have hNmem : ∀ k, N k ∈ 𝓝 (pt k) := fun k =>
    ((hV (pt k)).2.inter (hKc k).isOpen_compl).mem_nhds ⟨(hV (pt k)).1, hKpt k⟩
  have hNd : ∀ k k' x, x ∈ N k → x ∈ N k' → k = k' := fun k k' x h h' => by
    by_contra hne
    exact Set.disjoint_left.1 (hVd (mem_range_self k) (mem_range_self k') fun e => hne (hptinj e))
      h.1 h'.1
  -- small windows stay in the charts and in these neighbourhoods
  have hsmall : ∀ k, ∃ v : ℝ, 0 < v ∧ v < w₁ k ∧ ∀ τ ∈ Icc (0 : ℝ) v, ∀ r ∈ Icc (0 : ℝ) 1,
      endCoord a k.1 k.2 τ + (r * τ) • δ k ∈ (φ k).target ∧
      ((φ k).symm (endCoord a k.1 k.2 τ + (r * τ) • δ k), H k τ) ∈ N k := by
    intro k
    obtain ⟨Op, hOp, Oh, hOh, hN'⟩ := mem_nhds_prod_iff.1 (hNmem k)
    set p := endShadow a k.1 k.2 0 with hp
    have hpv : endCoord a k.1 k.2 0 = φ k p := rfl
    have hO : (φ k).target ∩ (φ k).symm ⁻¹' Op ∈ 𝓝[range (𝓡∂ 2)] (φ k p) :=
      Filter.inter_mem (extChartAt_target_mem_nhdsWithin p) (mem_nhdsWithin_of_mem_nhds
        ((continuousAt_extChartAt_symm p).preimage_mem_nhds (by rwa [extChartAt_to_inv])))
    obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhdsWithin_iff.1 hO
    have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) (w₁ k) := ⟨le_rfl, (hw₁ k).le⟩
    have hHc : ContinuousOn (H k) (Icc (0 : ℝ) (w₁ k)) :=
      continuous_snd.comp_continuousOn ((hg.contMDiffOn k.1).continuousOn.comp
        (((contDiff_fromEnd k.2).continuous.prodMk continuous_const).continuousOn)
        fun τ hτ => ⟨fromEnd_mem_Icc k.2 (hsub k hτ), mem_univ _⟩)
    have hnc : ContinuousOn (fun τ => dist (endCoord a k.1 k.2 τ) (φ k p) + |τ| * ‖δ k‖)
        (Icc (0 : ℝ) (w₁ k)) :=
      ((continuous_id.dist continuous_const).comp_continuousOn (hsm k).continuousOn).add
        (continuous_abs.mul continuous_const).continuousOn
    have hev : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) (w₁ k)] 0,
        dist (endCoord a k.1 k.2 τ) (φ k p) + |τ| * ‖δ k‖ < r₀ ∧ H k τ ∈ Oh :=
      ((hnc 0 h00).eventually (gt_mem_nhds (by simp [hpv, hr₀]))).and ((hHc 0 h00).eventually hOh)
    obtain ⟨ε, hε, hball'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    refine ⟨min (ε / 2) (w₁ k / 2), lt_min (half_pos hε) (half_pos (hw₁ k)),
      (min_le_right _ _).trans_lt (half_lt_self (hw₁ k)), fun τ hτ r hr => ?_⟩
    have hτ' : τ ∈ Icc (0 : ℝ) (w₁ k) :=
      ⟨hτ.1, hτ.2.trans ((min_le_right _ _).trans (half_le_self (hw₁ k).le))⟩
    obtain ⟨h1, h2⟩ := hball' (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
      exact (hτ.2.trans (min_le_left _ _)).trans_lt (half_lt_self hε)) hτ'
    obtain ⟨h3, h4⟩ := hball (show endCoord a k.1 k.2 τ + (r * τ) • δ k ∈
        Metric.ball (φ k p) r₀ ∩ range (𝓡∂ 2) from ⟨by
      rw [Metric.mem_ball]
      refine lt_of_le_of_lt ((dist_triangle _ (endCoord a k.1 k.2 τ) _).trans ?_) h1
      rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr.1, add_comm]
      gcongr
      exact mul_le_of_le_one_left (abs_nonneg τ) hr.2, by
      rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ (endCoord a k.1 k.2 τ + (r * τ) • δ k) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (hX0 k τ hτ').1 (mul_nonneg (mul_nonneg hr.1 hτ.1) (hδ0 k))⟩)
    exact ⟨h3, hN' (mk_mem_prod h4 h2)⟩
  choose v hv hvw hvN using hsmall
  choose β hβ hβ01 hβ1 hβ0 using fun k => exists_contDiff_cutoff (hv k)
  set D : Fin m × Bool → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun k => pushCoord a (β k) (δ k) k.1 k.2 with hD
  set A : ℝ → Fin m → ℝ × ℝ → S × ℝ := fun u j q => (pushShadow a w₁ D u j q, (a j q).2) with hA
  have hDeq : ∀ k u, ∀ τ, v k ≤ τ → D k u τ = endCoord a k.1 k.2 τ := fun k u τ hτ => by
    simp [hD, pushCoord, hβ0 k τ hτ]
  have hDN : ∀ k u, ∀ τ ∈ Icc (0 : ℝ) (v k),
      D k u τ ∈ (φ k).target ∧ ((φ k).symm (D k u τ), H k τ) ∈ N k := fun k u τ hτ => by
    have e : D k u τ = endCoord a k.1 k.2 τ + ((Real.smoothTransition u * β k τ) * τ) • δ k := by
      simp only [hD, pushCoord]
      congr 2
      ring
    rw [e]
    exact hvN k τ hτ _ ⟨mul_nonneg (Real.smoothTransition.nonneg u) (hβ01 k τ).1,
      mul_le_one₀ (Real.smoothTransition.le_one u) (hβ01 k τ).1 (hβ01 k τ).2⟩
  have hDt : ∀ k u, ∀ τ ∈ Icc (0 : ℝ) (w₁ k), D k u τ ∈ (φ k).target := fun k u τ hτ => by
    rcases le_total τ (v k) with h | h
    · exact (hDN k u τ ⟨hτ.1, h⟩).1
    · rw [hDeq k u τ h]
      exact (φ k).map_source (hsrc k τ hτ)
  have hD0 : ∀ k u, ∀ τ ∈ Icc (0 : ℝ) (w₁ k), D k u τ 0 ≤ 0 ↔ τ = 0 := fun k u τ hτ => by
    obtain ⟨h0, hiff⟩ := hX0 k τ hτ
    have h2 : 0 ≤ Real.smoothTransition u * (τ * β k τ) * δ k 0 :=
      mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg u) (mul_nonneg hτ.1 (hβ01 k τ).1))
        (hδ0 k)
    simp only [hD, pushCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨fun h => hiff.1 (by linarith), fun h => ?_⟩
    rw [hiff.2 h, h]
    simp
  have hDi : ∀ k u τ, D k u τ (i k) = endCoord a k.1 k.2 τ (i k) := fun k u τ => by
    simp [hD, pushCoord, hδi k]
  have hDinj : ∀ k u, InjOn (D k u) (Icc 0 (w₁ k)) := fun k u x hx y hy hxy => by
    refine injOn_Icc_of_hasDerivWithinAt_ne_zero
      (f := fun τ => endCoord a k.1 k.2 τ (i k)) (fun τ hτ =>
        ((EuclideanSpace.proj (i k) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
          ).comp_hasDerivWithinAt τ
          (((hsm k).differentiableOn (by simp) τ hτ).hasDerivWithinAt)) (hder k) hx hy ?_
    show endCoord a k.1 k.2 x (i k) = endCoord a k.1 k.2 y (i k)
    rw [← hDi k u, ← hDi k u, hxy]
  have hDsm : ∀ k, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => D k q.1 q.2) (univ ×ˢ Icc 0 (w₁ k)) :=
    fun k => ((hsm k).comp contDiff_snd.contDiffOn fun q hq => hq.2).add
      ((((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (contDiff_snd.mul ((hβ k).comp contDiff_snd))).smul contDiff_const).contDiffOn)
  -- the values in a window and off the moving parts
  have hwin : ∀ (j : Fin m) (b : Bool) (u t s : ℝ), t ∈ Icc (0 : ℝ) 1 →
      fromEnd b t ≤ w₁ (j, b) → A u j (t, s) =
        ((φ (j, b)).symm (D (j, b) u (fromEnd b t)), (a j (t, 0)).2 + s) := by
    intro j b u t s ht hle
    have hv' : a j (t, s) = ((a j (t, 0)).1, (a j (t, 0)).2 + s) := by
      refine hvert j t ht ?_ s
      cases b <;> simp only [fromEnd_false, fromEnd_true] at hle
      · exact Or.inl (hle.trans (hw₁₀ _))
      · exact Or.inr (by linarith [hw₁₀ (j, true)])
    refine Prod.ext ?_ ((congrArg Prod.snd hv' :))
    show pushShadow a w₁ D u j (t, s) = _
    rcases hle.lt_or_eq with hlt | he
    · exact pushShadow_of_lt a hw₁4 D u hlt
    · have hoth : ∀ b', w₁ (j, b') ≤ fromEnd b' t := fun b' => by
        rcases eq_or_ne b' b with rfl | hne
        · exact he.ge
        · by_contra hlt
          exact hne (end_unique (not_le.1 hlt).le hle (by linarith [hw₁4 (j, b'), hw₁4 (j, b)]))
      rw [pushShadow_of_le a D u hoth, congrArg Prod.fst hv', he,
        hDeq (j, b) u _ (hvw (j, b)).le]
      show (a j (t, 0)).1 = (φ (j, b)).symm (φ (j, b) (endShadow a j b (w₁ (j, b))))
      rw [(φ (j, b)).left_inv (hsrc (j, b) _ ⟨(hw₁ (j, b)).le, le_rfl⟩), endShadow, ← he,
        fromEnd_fromEnd]
  have hoff : ∀ (j : Fin m) (u t s : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (∀ b, v (j, b) ≤ fromEnd b t) → A u j (t, s) = a j (t, s) := by
    intro j u t s ht hh
    by_cases hc : ∃ b, fromEnd b t < w₁ (j, b)
    · obtain ⟨b, hb⟩ := hc
      have hτ : fromEnd b t ∈ Icc (0 : ℝ) (w₁ (j, b)) := ⟨(fromEnd_mem_Icc b ht).1, hb.le⟩
      rw [hwin j b u t s ht hb.le, hDeq (j, b) u _ (hh b)]
      show ((φ (j, b)).symm (φ (j, b) (endShadow a j b (fromEnd b t))), _) = _
      rw [(φ (j, b)).left_inv (hsrc (j, b) _ hτ), endShadow, fromEnd_fromEnd]
      refine (hvert j t ht ?_ s).symm
      cases b <;> simp only [fromEnd_false, fromEnd_true] at hb
      · exact Or.inl (hb.le.trans (hw₁₀ _))
      · exact Or.inr (by linarith [hw₁₀ (j, true)])
    · push Not at hc
      exact Prod.ext (pushShadow_of_le a D u hc) rfl
  have hA0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, A 0 j (t, s) = a j (t, s) := by
    intro j t ht s
    by_cases hc : ∃ b, fromEnd b t < w₁ (j, b)
    · obtain ⟨b, hb⟩ := hc
      have hτ : fromEnd b t ∈ Icc (0 : ℝ) (w₁ (j, b)) := ⟨(fromEnd_mem_Icc b ht).1, hb.le⟩
      rw [hwin j b 0 t s ht hb.le]
      have e : D (j, b) 0 (fromEnd b t) = φ (j, b) (endShadow a j b (fromEnd b t)) := by
        simp [hD, hφ, pushCoord, endCoord, Real.smoothTransition.zero]
      rw [e, (φ (j, b)).left_inv (hsrc (j, b) _ hτ), endShadow, fromEnd_fromEnd]
      refine (hvert j t ht ?_ s).symm
      cases b <;> simp only [fromEnd_false, fromEnd_true] at hb
      · exact Or.inl (hb.le.trans (hw₁₀ _))
      · exact Or.inr (by linarith [hw₁₀ (j, true)])
    · push Not at hc
      exact Prod.ext (pushShadow_of_le a D 0 hc) rfl
  -- the ends do not move
  have hA00 : ∀ (j : Fin m) u, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s,
      A u j (t, s) = a j (t, s) := by
    intro j u t ht s
    obtain ⟨b, rfl⟩ : ∃ b, fromEnd b 0 = t := by
      rcases ht with rfl | rfl
      exacts [⟨false, by simp⟩, ⟨true, by simp⟩]
    have ht' := fromEnd_mem_Icc b (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    have e : D (j, b) u 0 = D (j, b) 0 0 := by simp [hD, pushCoord]
    have hle : fromEnd b (fromEnd b 0) ≤ w₁ (j, b) := by
      rw [fromEnd_fromEnd]
      exact (hw₁ _).le
    rw [← hA0 j _ ht' s, hwin j b u _ s ht' hle, hwin j b 0 _ s ht' hle, fromEnd_fromEnd, e]
  -- every member is a germ
  have hsmooth : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => A q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
    intro j
    have ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × ℝ × ℝ => a j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
      (hg.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
    refine contMDiffOn_of_locally_contMDiffOn fun q hq => ?_
    by_cases hc : ∃ b, fromEnd b q.2.1 < w₁ (j, b)
    · obtain ⟨b, hb⟩ := hc
      have hτc : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => fromEnd b q.2.1 :=
        (contDiff_fromEnd b).comp (contDiff_fst.comp contDiff_snd)
      refine ⟨{q | fromEnd b q.2.1 < w₁ (j, b)}, isOpen_lt hτc.continuous continuous_const, hb, ?_⟩
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞
          (fun q : ℝ × ℝ × ℝ => (φ (j, b)).symm (D (j, b) q.1 (fromEnd b q.2.1)))
          ((univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) ∩ {q | fromEnd b q.2.1 < w₁ (j, b)}) :=
        (contMDiffOn_extChartAt_symm _).comp
          ((hDsm (j, b)).comp (contDiff_fst.prodMk hτc).contDiffOn fun q hq =>
            ⟨mem_univ _, (fromEnd_mem_Icc b hq.1.2.1).1, le_of_lt hq.2⟩).contMDiffOn
          fun q hq => hDt (j, b) q.1 _ ⟨(fromEnd_mem_Icc b hq.1.2.1).1, le_of_lt hq.2⟩
      refine (h1.prodMk ((contMDiff_snd.comp_contMDiffOn ha).mono inter_subset_left)).congr
        fun q hq => ?_
      exact Prod.ext ((congrArg Prod.fst (hwin j b q.1 q.2.1 q.2.2 hq.1.2.1 (le_of_lt hq.2)) :)) rfl
    · push Not at hc
      refine ⟨⋂ b, {q | v (j, b) < fromEnd b q.2.1}, isOpen_iInter_of_finite fun b =>
        isOpen_lt continuous_const ((contDiff_fromEnd b).continuous.comp (by fun_prop)),
        mem_iInter.2 fun b => lt_of_lt_of_le (hvw (j, b)) (hc b), ?_⟩
      exact (ha.mono inter_subset_left).congr fun q hq =>
        hoff j q.1 q.2.1 q.2.2 hq.1.2.1 fun b => le_of_lt (mem_iInter.1 hq.2 b)
  have hinW : ∀ (j : Fin m) (b : Bool) u t, t ∈ Icc (0 : ℝ) 1 → fromEnd b t ≤ v (j, b) →
      A u j (t, 0) ∈ N (j, b) := by
    intro j b u t ht hle
    rw [hwin j b u t 0 ht (hle.trans (hvw (j, b)).le), add_zero]
    have := (hDN (j, b) u _ ⟨(fromEnd_mem_Icc b ht).1, hle⟩).2
    simp only [hH, fromEnd_fromEnd] at this
    exact this
  have hnotN : ∀ k (i : Fin n) s, c i (s, 0) ∉ N k := fun k i s hs => hs.2 <| Or.inl <| by
    have hper : Function.Periodic (fun s => c i (s, 0)) 1 := fun s => hg.closed.2.1 i s 0
    refine mem_iUnion.2 ⟨i, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    have h2 := hper.int_mul ⌊s⌋ (Int.fract s)
    simp only [mul_one, Int.fract_add_floor] at h2
    exact h2.symm
  have hgerm : ∀ u, IsTangleGerm (𝓡∂ 2) X c (A u) := by
    intro u
    have hsm_u : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (A u j)
        (Icc (0 : ℝ) 1 ×ˢ univ) := fun j =>
      (hsmooth j).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
        fun q hq => ⟨mem_univ _, hq⟩
    have hsame : ∀ (j : Fin m) (b : Bool) (t t' : ℝ), t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
        fromEnd b t ≤ w₁ (j, b) → fromEnd b t' ≤ w₁ (j, b) →
        A u j (t, 0) = A u j (t', 0) → t = t' := by
      intro j b t t' ht ht' hle hle' he
      rw [hwin j b u t 0 ht hle, hwin j b u t' 0 ht' hle'] at he
      have h1 : fromEnd b t ∈ Icc (0 : ℝ) (w₁ (j, b)) := ⟨(fromEnd_mem_Icc b ht).1, hle⟩
      have h2 : fromEnd b t' ∈ Icc (0 : ℝ) (w₁ (j, b)) := ⟨(fromEnd_mem_Icc b ht').1, hle'⟩
      have h3 := hDinj (j, b) u h1 h2
        ((φ (j, b)).symm.injOn (hDt _ u _ h1) (hDt _ u _ h2) (congrArg Prod.fst he))
      have h4 := congrArg (fromEnd b) h3
      rwa [fromEnd_fromEnd, fromEnd_fromEnd] at h4
    -- a fixed point meets a moving one only at the same parameter
    have hmixed : ∀ (j : Fin m) (b : Bool) (j' : Fin m) (t t' : ℝ), t ∈ Icc (0 : ℝ) 1 →
        t' ∈ Icc (0 : ℝ) 1 → fromEnd b t ≤ v (j, b) → (∀ b', v (j', b') ≤ fromEnd b' t') →
        A u j (t, 0) = A u j' (t', 0) → j = j' ∧ t = t' := by
      intro j b j' t t' ht ht' hle hh he
      have hmem : a j' (t', 0) ∈ N (j, b) := by
        rw [← hoff j' u t' 0 ht' hh, ← he]
        exact hinW j b u t ht hle
      have hnK : ∀ τ ∈ (if j' = j then Icc (w₁ (j, b)) 1 else Icc (0 : ℝ) 1),
          a j' (fromEnd b τ, 0) ≠ a j' (t', 0) := fun τ hτ e => hmem.2 <| Or.inr <|
        mem_iUnion.2 ⟨j', τ, hτ, e⟩
      by_cases hj : j' = j
      · subst hj
        refine ⟨rfl, hsame j' b t t' ht ht' (hle.trans (hvw _).le) (le_of_not_gt fun hlt => ?_) he⟩
        exact hnK (fromEnd b t') (by rw [if_pos rfl]; exact ⟨hlt.le, (fromEnd_mem_Icc b ht').2⟩)
          (by rw [fromEnd_fromEnd])
      · exact absurd (by rw [fromEnd_fromEnd]) (hnK (fromEnd b t')
          (by rw [if_neg hj]; exact fromEnd_mem_Icc b ht'))
    refine ⟨hg.closed, hsm_u, fun j t ht => ?_, fun j j' t ht t' ht' he => ?_,
      fun i s j t ht he => ?_, fun j t ht s => ?_, fun j t ht s => ?_, fun j t ht => ?_,
      fun j j' t ht t' ht' hX' hh => ?_⟩
    · by_cases hc : ∃ b, fromEnd b t < w₁ (j, b)
      · obtain ⟨b, hb⟩ := hc
        set U : Set (ℝ × ℝ) := {q | fromEnd b q.1 < w₁ (j, b)} with hU
        have hUo : IsOpen U :=
          isOpen_lt ((contDiff_fromEnd b).continuous.comp continuous_fst) continuous_const
        set T : Set ℝ := Icc (0 : ℝ) 1 ∩ {t | fromEnd b t < w₁ (j, b)} with hT
        have hTo : {t : ℝ | fromEnd b t < w₁ (j, b)} ∈ 𝓝 t :=
          (isOpen_lt (contDiff_fromEnd b).continuous continuous_const).mem_nhds hb
        have hTu : UniqueDiffOn ℝ T := (uniqueDiffOn_Icc zero_lt_one).inter
          (isOpen_lt (contDiff_fromEnd b).continuous continuous_const)
        have hTD : (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∩ U = T ×ˢ univ := by
          ext q
          simp only [hT, hU, mem_inter_iff, mem_prod, mem_univ, and_true, mem_ofPred_eq]
        have heq : EqOn (A u j)
            (fun q : ℝ × ℝ =>
              ((φ (j, b)).symm (D (j, b) u (fromEnd b q.1)), (a j (q.1, 0)).2 + q.2))
            (T ×ˢ univ) := fun q hq => hwin j b u q.1 q.2 hq.1.1 (le_of_lt hq.1.2)
        rw [← mfderivWithin_inter (hUo.mem_nhds (show ((t, 0) : ℝ × ℝ) ∈ U from hb)), hTD,
          mfderivWithin_congr_of_mem heq
            (show ((t, 0) : ℝ × ℝ) ∈ T ×ˢ univ from ⟨⟨ht, hb⟩, mem_univ _⟩)]
        have hτmem : ∀ t ∈ T, fromEnd b t ∈ Icc (0 : ℝ) (w₁ (j, b)) := fun t ht =>
          ⟨(fromEnd_mem_Icc b ht.1).1, le_of_lt ht.2⟩
        have hDd : DifferentiableWithinAt ℝ (fun t => D (j, b) u (fromEnd b t)) T t :=
          (((hDsm (j, b)).comp (contDiff_const.prodMk (contDiff_fromEnd b)).contDiffOn
            fun t ht => ⟨mem_univ u, hτmem t ht⟩).differentiableOn (by simp)) t ⟨ht, hb⟩
        refine injective_mfderivWithin_verticalRibbon
          (P := fun t => (φ (j, b)).symm (D (j, b) u (fromEnd b t)))
          (h := fun t => (a j (t, 0)).2) ⟨ht, hb⟩ hTu ?_ ?_ ?_
        · exact ((contMDiffOn_extChartAt_symm (n := ∞) _ _ (hDt _ u _ (hτmem t ⟨ht, hb⟩))
            ).mdifferentiableWithinAt (by simp)).comp t hDd.mdifferentiableWithinAt
            fun t ht => hDt _ u _ (hτmem t ht)
        · have : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => (a j (t, 0)).2) T :=
            contMDiff_snd.comp_contMDiffOn ((hg.contMDiffOn j).comp
              (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
              fun t ht => ⟨ht.1, mem_univ _⟩)
          exact this.contDiffOn.differentiableOn (by simp) t ⟨ht, hb⟩
        · obtain ⟨σ, hσ, hσd⟩ := exists_hasDerivAt_fromEnd b
          have hDi' : HasDerivWithinAt (fun t => D (j, b) u (fromEnd b t) (i (j, b)))
              (σ • derivWithin (endCoord a j b) (Icc 0 (w₁ (j, b))) (fromEnd b t) (i (j, b)))
              T t := by
            simp only [hDi]
            exact (((EuclideanSpace.proj (i (j, b)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
              ).comp_hasDerivWithinAt _ (((hsm (j, b)).differentiableOn (by simp) _
                (hτmem t ⟨ht, hb⟩)).hasDerivWithinAt)).scomp t (hσd t).hasDerivWithinAt hτmem
          have hne : derivWithin (fun t => D (j, b) u (fromEnd b t)) T t ≠ 0 := by
            intro h0
            have h1 := ((EuclideanSpace.proj (i (j, b)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ
              ).hasFDerivAt).comp_hasDerivWithinAt t hDd.hasDerivWithinAt
            have h2 := (hTu t ⟨ht, hb⟩).eq_deriv _ hDi' h1
            rw [h0, map_zero] at h2
            exact hder (j, b) _ (hτmem t ⟨ht, hb⟩) ((smul_eq_zero.1 h2).resolve_left hσ)
          have hinj := injective_mfderivWithin_extChartAt_symm_comp (I := 𝓡∂ 2)
            (x₀ := endShadow a j b 0) hTu ⟨ht, hb⟩ hDd (fun t ht => hDt _ u _ (hτmem t ht))
            ((injective_iff_map_eq_zero _).2 fun x hx => by
              by_contra hx0
              refine hne ?_
              rw [derivWithin]
              have : (x : ℝ) = x • (1 : ℝ) := by simp
              rw [this, map_smul] at hx
              exact (smul_eq_zero.1 hx).resolve_left hx0)
          intro h0
          exact one_ne_zero (α := ℝ) (hinj (h0.trans (map_zero _).symm))
      · push Not at hc
        set U : Set (ℝ × ℝ) := ⋂ b, {q | v (j, b) < fromEnd b q.1} with hU
        have hUp : U ∈ 𝓝 ((t, 0) : ℝ × ℝ) :=
          (isOpen_iInter_of_finite fun b => isOpen_lt continuous_const
            ((contDiff_fromEnd b).continuous.comp continuous_fst)).mem_nhds
            (mem_iInter.2 fun b => lt_of_lt_of_le (hvw (j, b)) (hc b))
        have heq : EqOn (A u j) (a j) ((Icc (0 : ℝ) 1 ×ˢ univ) ∩ U) := fun q hq =>
          hoff j u q.1 q.2 hq.1.1 fun b => le_of_lt (mem_iInter.1 hq.2 b)
        rw [← mfderivWithin_inter hUp, mfderivWithin_congr_of_mem heq
          ⟨⟨ht, mem_univ _⟩, mem_of_mem_nhds hUp⟩, mfderivWithin_inter hUp]
        exact hg.injective_mfderivWithin j t ht
    · by_cases hc : ∃ b, fromEnd b t ≤ v (j, b)
      · obtain ⟨b, hb⟩ := hc
        by_cases hc' : ∃ b', fromEnd b' t' ≤ v (j', b')
        · obtain ⟨b', hb'⟩ := hc'
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hNd (j, b) (j', b') _ (hinW j b u t ht hb)
            (by rw [he]; exact hinW j' b' u t' ht' hb'))
          exact ⟨rfl, hsame j b t t' ht ht' (hb.trans (hvw _).le) (hb'.trans (hvw _).le) he⟩
        · push Not at hc'
          exact hmixed j b j' t t' ht ht' hb (fun b' => (hc' b').le) he
      · push Not at hc
        by_cases hc' : ∃ b', fromEnd b' t' ≤ v (j', b')
        · obtain ⟨b', hb'⟩ := hc'
          obtain ⟨h1, h2⟩ := hmixed j' b' j t' t ht' ht hb' (fun b => (hc b).le) he.symm
          exact ⟨h1.symm, h2.symm⟩
        · push Not at hc'
          rw [hoff j u t 0 ht fun b => (hc b).le, hoff j' u t' 0 ht' fun b => (hc' b).le] at he
          exact hg.arc_injective j j' t ht t' ht' he
    · by_cases hc : ∃ b, fromEnd b t ≤ v (j, b)
      · obtain ⟨b, hb⟩ := hc
        exact hnotN (j, b) i s (he ▸ hinW j b u t ht hb)
      · push Not at hc
        rw [hoff j u t 0 ht fun b => (hc b).le] at he
        exact hg.closed_ne_arc i s j t ht he
    · by_cases hc : ∃ b, fromEnd b t < w₁ (j, b)
      · obtain ⟨b, hb⟩ := hc
        have hτ : fromEnd b t ∈ Icc (0 : ℝ) (w₁ (j, b)) := ⟨(fromEnd_mem_Icc b ht).1, hb.le⟩
        rw [hwin j b u t s ht hb.le, TangleStack.mem_boundary_prod_real_iff]
        show (φ (j, b)).symm _ ∈ _ ↔ _
        rw [extChartAt_symm_mem_boundary_iff (hDt _ u _ hτ),
          interior_range_modelWithCornersEuclideanHalfSpace,
          ← fromEnd_eq_zero_iff b (by linarith [hτ.2, hw₁4 (j, b)]), ← hD0 (j, b) u _ hτ]
        exact ⟨fun h => not_lt.1 h, fun h => not_lt.2 h⟩
      · push Not at hc
        rw [hoff j u t s ht fun b => (hvw (j, b)).le.trans (hc b)]
        exact hg.mem_boundary_iff j t ht s
    · rw [hA00 j u t ht s, hA00 j u t ht 0]
      exact hg.end_vertical j t ht s
    · exact hg.end_upward j t ht
    · rw [hA00 j u t ht 0, hA00 j' u t' ht' 0] at hX' hh
      exact hg.end_height j j' t ht t' ht' hX' hh
  have hfam : IsTangleGermFamily (𝓡∂ 2) X (fun _ => c) A :=
    ⟨fun i => (hg.closed.1 i).comp contDiff_snd.contMDiff, hsmooth, fun u _ => hgerm u⟩
  -- one width for all windows
  obtain ⟨w, hw, hw4, hwk⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 4 ∧ ∀ k, w ≤ w₁ k := by
    rcases isEmpty_or_nonempty (Fin m × Bool) with he | he
    · exact ⟨1 / 4, by norm_num, le_rfl, fun k => (he.false k).elim⟩
    · obtain ⟨k₀, hk₀⟩ := Finite.exists_min w₁
      exact ⟨w₁ k₀, hw₁ k₀, hw₁4 k₀, hk₀⟩
  refine ⟨A 1, w, hgerm 1, hw, hw4, fun j t ht hn s => ?_, fun j b => ?_, fun j b => ?_, ?_⟩
  · obtain ⟨b, hb⟩ : ∃ b, fromEnd b t ≤ w₁ (j, b) := by
      rcases hn with h | h
      · exact ⟨false, by rw [fromEnd_false]; exact h.trans (hwk _)⟩
      · exact ⟨true, by rw [fromEnd_true]; linarith [hwk (j, true)]⟩
    rw [hwin j b 1 t s ht hb, hwin j b 1 t 0 ht hb, add_zero]
  · exact congrArg Prod.fst (hA00 j 1 _ (hend b) 0)
  · have hw1 : w₁ (j, b) ≤ 1 := by linarith [hw₁4 (j, b)]
    have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) (w₁ (j, b)) := ⟨le_rfl, (hw₁ _).le⟩
    rw [endVelocity_eq_derivWithin (a := A 1) (hw₁ (j, b)) hw1
      (((hgerm 1).contMDiffOn_endShadow j b 0 ⟨le_rfl, zero_le_one⟩).mdifferentiableWithinAt
        (by simp))]
    have e0 : endShadow (A 1) j b 0 = endShadow a j b 0 :=
      congrArg Prod.fst (hA00 j 1 _ (hend b) 0)
    have hev : EqOn (fun τ => extChartAt (𝓡∂ 2) (endShadow (A 1) j b 0) (endShadow (A 1) j b τ))
        (D (j, b) 1) (Icc 0 (w₁ (j, b))) := fun τ hτ => by
      show extChartAt (𝓡∂ 2) (endShadow (A 1) j b 0) (A 1 j (fromEnd b τ, 0)).1 = _
      rw [hwin j b 1 _ 0 (fromEnd_mem_Icc b (hsub (j, b) hτ)) (by rw [fromEnd_fromEnd]; exact hτ.2),
        fromEnd_fromEnd, e0]
      exact (φ (j, b)).right_inv (hDt _ 1 τ hτ)
    rw [derivWithin_congr hev (hev h00), ← hvel (j, b)]
    have h1 : HasDerivWithinAt (fun τ => τ * β (j, b) τ) 1 (Icc 0 (w₁ (j, b))) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).mul
        (((hβ (j, b)).differentiable (by simp) 0).hasDerivAt)
      simp only [id, hβ1 (j, b) 0 (by linarith [hv (j, b)]), one_mul, zero_mul, add_zero] at h
      exact h.hasDerivWithinAt
    have h2 : HasDerivWithinAt (D (j, b) 1)
        (derivWithin (endCoord a j b) (Icc 0 (w₁ (j, b))) 0 + δ (j, b)) (Icc 0 (w₁ (j, b))) 0 := by
      have h := ((hsm (j, b)).differentiableOn (by simp) 0 h00).hasDerivWithinAt.add
        ((h1.const_mul (Real.smoothTransition 1)).smul_const (δ (j, b)))
      rw [Real.smoothTransition.one, one_mul, one_smul] at h
      refine h.congr (fun y _ => ?_) ?_ <;>
        simp [hD, pushCoord, Real.smoothTransition.one]
    exact h2.derivWithin (uniqueDiffOn_Icc (hw₁ _) 0 h00)
  · refine (thinIsotopic_of_eq_near one_pos (fun k s hs t _ => ?_)).trans (hgerm 0)
      hfam.thinIsotopic
    rcases k with i' | j
    · rfl
    · exact hA0 j s hs t

end Skein.KRel
