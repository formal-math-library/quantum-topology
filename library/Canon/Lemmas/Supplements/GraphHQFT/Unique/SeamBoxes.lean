/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.GluingBordism
import Canon.Lemmas.Supplements.GraphHQFT.Unique.BentCollar
import Canon.Lemmas.Supplements.GraphHQFT.Unique.BoxCrossing
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Collars of a seam along given boxes

Two cobordisms are glued along a surface.  At some points of this surface boxes are given that it
divides at half their height.  There are collars of both cobordisms that fit together smoothly and
run along the vertical lines of the boxes.

## Main results

* `Supplements.GraphHQFT.exists_seamCollars`: the collars.
-/

open Set Topology Filter Function Manifold StableMappingClass HQFT ShortProofs.SurgeryHQFT
open scoped Manifold ContDiff

universe v

noncomputable section

namespace Supplements.GraphHQFT

/-- A map that crosses the zero level is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_crossesAt {m : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N] {E : ℝ × N → ℝ × N}
    (hE : ∀ p, CrossesAt (𝓡 m) E p) (y : N) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 m)) (𝓘(ℝ).prod (𝓡 m)) ∞ E (0, y) := by
  let L : ℝ × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin m) :=
    mfderiv (𝓘(ℝ).prod (𝓡 m)) (𝓘(ℝ).prod (𝓡 m)) E (0, y)
  have hL : HasMFDerivAt (𝓘(ℝ).prod (𝓡 m)) (𝓘(ℝ).prod (𝓡 m)) E (0, y) L :=
    ((hE (0, y)).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h₁ : ∀ v, L (0, v) = (0, v) := fun v => by
    have h₂ : HasMFDerivAt (𝓡 m) (𝓘(ℝ).prod (𝓡 m)) (fun y : N => ((0 : ℝ), y)) y
        ((0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))) :=
      (hasMFDerivAt_const (0 : ℝ) y).prodMk (hasMFDerivAt_id y)
    have h₃ := HasMFDerivAt.comp y (g := E) hL h₂
    rw [show E ∘ (fun y : N => ((0 : ℝ), y)) = fun y => (0, y) from
      funext fun y => (hE (0, y)).zero rfl] at h₃
    exact DFunLike.congr_fun (hasMFDerivAt_unique h₃ h₂) v
  have h₂ : 0 < (L (1, 0)).1 := by
    have h₃ : HasMFDerivAt (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ) (fun p => (E p).1) (0, y)
        ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp L) :=
      (hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓡 m) (E (0, y))).comp (0, y) hL
    have h₄ : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod (𝓡 m)) (fun t : ℝ => (t, y)) 0
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m))) :=
      (hasMFDerivAt_id (0 : ℝ)).prodMk (hasMFDerivAt_const y (0 : ℝ))
    have h₅ : HasFDerivAt (fun t => (E (t, y)).1)
        (((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp L).comp
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m)))) 0 :=
      (HasMFDerivAt.comp (0 : ℝ) (g := fun p => (E p).1) h₃ h₄).hasFDerivAt
    exact ((hE (0, y)).deriv_pos rfl).trans_eq h₅.hasDerivAt.deriv
  have hi : Injective L := (injective_iff_map_eq_zero L).2 fun p hp => by
    obtain ⟨t, v⟩ := p
    have h₃ : L (t, v) = t • L (1, 0) + (0, v) := by
      rw [← h₁ v, ← map_smul, ← map_add]
      simp
    rw [h₃] at hp
    have h₄ : t * (L (1, 0)).1 = 0 := by simpa using congrArg Prod.fst hp
    obtain rfl : t = 0 := (mul_eq_zero.1 h₄).resolve_right h₂.ne'
    simpa using hp
  exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun p => (hE p).contMDiffAt)
    ⟨hi, LinearMap.injective_iff_surjective (f := L.toLinearMap) |>.1 hi⟩

variable {X : Type v} [TopologicalSpace X] {x : X} {W₀ W₁ W : XCobordism.{0} X x 2}
  {f : W₀.xBase₁.XHomeomorph W₁.xBase₀}

/-- The two-sided collar of a seam that is made of collars of both pieces. -/
def seamMap (g : XCobordism.Gluing W₀ W₁ W f) (c₀ : EuclideanHalfSpace 1 × W₀.xBase₁.M → W₀.W)
    (c₁ : EuclideanHalfSpace 1 × W₀.xBase₁.M → W₁.W) (p : ℝ × W₀.xBase₁.M) : W.W :=
  if p.1 ≤ 0 then g.j₀ (c₀ (halfLineMk (-p.1), p.2)) else g.j₁ (c₁ (halfLineMk p.1, p.2))

variable {g : XCobordism.Gluing W₀ W₁ W f} {c₀ : EuclideanHalfSpace 1 × W₀.xBase₁.M → W₀.W}
  {c₁ : EuclideanHalfSpace 1 × W₀.xBase₁.M → W₁.W}

theorem seamMap_of_nonneg (h₀ : ∀ y, c₀ (halfLineMk 0, y) = W₀.incl₁ y)
    (h₁ : ∀ y, c₁ (halfLineMk 0, y) = W₁.incl₀ (f.toDiffeomorph y)) {p : ℝ × W₀.xBase₁.M}
    (hp : 0 ≤ p.1) : seamMap g c₀ c₁ p = g.j₁ (c₁ (halfLineMk p.1, p.2)) := by
  rcases hp.eq_or_lt with h | h
  · rw [seamMap, if_pos h.ge, ← h, neg_zero, h₀, h₁]
    exact g.glue p.2
  · exact if_neg h.not_ge

/-- The sides of the seam. -/
theorem seamMap_mem_range (hi₀ : Injective c₀) (hi₁ : Injective c₁)
    (h₀ : ∀ y, c₀ (halfLineMk 0, y) = W₀.incl₁ y)
    (h₁ : ∀ y, c₁ (halfLineMk 0, y) = W₁.incl₀ (f.toDiffeomorph y)) (p : ℝ × W₀.xBase₁.M) :
    (seamMap g c₀ c₁ p ∈ range g.j₀ ↔ p.1 ≤ 0) ∧ (seamMap g c₀ c₁ p ∈ range g.j₁ ↔ 0 ≤ p.1) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
  · by_contra hp
    have h₂ := seamMap_of_nonneg (g := g) h₀ h₁ (not_le.1 hp).le
    obtain ⟨m, hm⟩ := g.range_inter.subset ⟨h, ⟨_, h₂.symm⟩⟩
    have h₃ : c₁ (halfLineMk p.1, p.2) = c₁ (halfLineMk 0, m) :=
      (g.isClosedEmbedding₁.injective (h₂.symm.trans (hm.symm.trans (g.glue m)))).trans (h₁ m).symm
    have h₄ := congrArg (fun p => halfLineCoord p.1) (hi₁ h₃)
    dsimp only at h₄
    rw [halfLineCoord_mk_of_nonneg (not_le.1 hp).le, halfLineCoord_mk_of_nonneg le_rfl] at h₄
    exact hp h₄.le
  · exact ⟨_, (if_pos h).symm⟩
  · by_contra hp
    have h₂ : seamMap g c₀ c₁ p = g.j₀ (c₀ (halfLineMk (-p.1), p.2)) := if_pos (not_le.1 hp).le
    obtain ⟨m, hm⟩ := g.range_inter.subset ⟨⟨_, h₂.symm⟩, h⟩
    have h₃ : c₀ (halfLineMk (-p.1), p.2) = c₀ (halfLineMk 0, m) :=
      (g.isClosedEmbedding₀.injective (h₂.symm.trans hm.symm)).trans (h₀ m).symm
    have h₄ := congrArg (fun p => halfLineCoord p.1) (hi₀ h₃)
    dsimp only at h₄
    rw [halfLineCoord_mk_of_nonneg (by linarith), halfLineCoord_mk_of_nonneg le_rfl] at h₄
    linarith
  · exact ⟨_, (seamMap_of_nonneg h₀ h₁ h).symm⟩

/-- **Collars of a seam along given boxes.** -/
theorem exists_seamCollars (g : XCobordism.Gluing W₀ W₁ W f) {A : Set W₀.xBase₁.M} (hA : A.Finite)
    {D : W₀.xBase₁.M → ℝ × ℝ × ℝ → W.W}
    (hD : ∀ n ∈ A, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (D n) (1 / 2, 1 / 2, 0))
    (hDn : ∀ n ∈ A, D n (1 / 2, 1 / 2, 0) = g.j₀ (W₀.incl₁ n))
    (hr : ∀ n ∈ A, ∀ᶠ p in 𝓝 ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ),
      (D n p ∈ range g.j₀ ↔ p.2.1 ≤ 1 / 2) ∧ (D n p ∈ range g.j₁ ↔ 1 / 2 ≤ p.2.1)) :
    ∃ (c₀ : EuclideanHalfSpace 1 × W₀.xBase₁.M → W₀.W)
      (c₁ : EuclideanHalfSpace 1 × W₀.xBase₁.M → W₁.W),
      (IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c₀ ∧ Injective c₀ ∧
        ∀ y, c₀ (halfLineMk 0, y) = W₀.incl₁ y) ∧
      (IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c₁ ∧ Injective c₁ ∧
        ∀ y, c₁ (halfLineMk 0, y) = W₁.incl₀ (f.toDiffeomorph y)) ∧
      (∀ y, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (seamMap g c₀ c₁) (0, y)) ∧
      ∀ n ∈ A, ∃ q : W₀.xBase₁.M → ℝ × ℝ, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ q n ∧
        q n = (1 / 2, 0) ∧ ∀ᶠ p in 𝓝 ((0 : ℝ), n),
          seamMap g c₀ c₁ p = D n ((q p.2).1, 1 / 2 + p.1, (q p.2).2) := by
  obtain ⟨c₀, c₁, ⟨hc₀, hi₀, h₀⟩, ⟨hc₁, hi₁, h₁⟩, hb⟩ := exists_fitting_collars g
  change ∀ y, IsLocalDiffeomorphAt _ _ ∞ (seamMap g c₀ c₁) (0, y) at hb
  have hn : ∀ n : W₀.xBase₁.M, seamMap g c₀ c₁ (0, n) = g.j₀ (W₀.incl₁ n) := fun n => by
    rw [seamMap, if_pos le_rfl, neg_zero, h₀]
  choose! e q he hq hqn heD using fun n hn' => exists_crossing (J := 𝓡 2) (hb n) (hD n hn')
    ((hDn n hn').trans (hn n).symm) (seamMap_mem_range hi₀ hi₁ h₀ h₁) (hr n hn')
  -- all lines together
  obtain ⟨U, hU, hUd⟩ := hA.t2_separation
  classical
  let e' : ℝ × W₀.xBase₁.M → ℝ × W₀.xBase₁.M := fun p =>
    if h : ∃ n ∈ A, p.2 ∈ U n then e h.choose p else p
  have he' : ∀ n ∈ A, e' =ᶠ[𝓝 (0, n)] e n := fun n hn => by
    filter_upwards [((hU n).2.preimage continuous_snd).mem_nhds (x := ((0 : ℝ), n)) (hU n).1]
      with p hp
    have h : ∃ n ∈ A, p.2 ∈ U n := ⟨n, hn, hp⟩
    have h' : h.choose = n := hUd.elim_set h.choose_spec.1 hn p.2 h.choose_spec.2 hp
    exact (dif_pos h).trans (by rw [h'])
  obtain ⟨E, hE, hEA⟩ := exists_bend (J := 𝓡 2) (e := e') hA.isClosed fun n hn =>
    ((he n hn).and (he' n hn).eventually_nhds).mono fun p h => h.1.congr h.2
  obtain ⟨c₀', ε₀, hε₀, hc₀', hi₀', hcE₀⟩ := exists_bentCollar hE (s := -1) (by norm_num) hc₀ hi₀
  obtain ⟨c₁', ε₁, hε₁, hc₁', hi₁', hcE₁⟩ := exists_bentCollar hE (s := 1) (by norm_num) hc₁ hi₁
  have h0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have h₀' : ∀ y, c₀' (halfLineMk 0, y) = W₀.incl₁ y := fun y => by
    rw [hcE₀ _ (h0.trans_lt hε₀), side_zero hE, h₀]
  have h₁' : ∀ y, c₁' (halfLineMk 0, y) = W₁.incl₀ (f.toDiffeomorph y) := fun y => by
    rw [hcE₁ _ (h0.trans_lt hε₁), side_zero hE, h₁]
  have hbE : ∀ p : ℝ × W₀.xBase₁.M, |p.1| < min ε₀ ε₁ →
      seamMap g c₀' c₁' p = seamMap g c₀ c₁ (E p) := fun p hp => by
    rcases le_total p.1 0 with h | h
    · have h₂ : halfLineCoord (halfLineMk (-p.1)) = -p.1 := halfLineCoord_mk_of_nonneg (by linarith)
      have h₃ := side_nonneg hE (s := -1) (halfLineMk (-p.1), p.2)
      simp only [h₂, neg_mul, one_mul, neg_neg, neg_nonneg] at h₃
      rw [seamMap, if_pos h, seamMap, if_pos h₃, hcE₀ _ (by
        rw [h₂, ← abs_of_nonpos h]
        exact hp.trans_le (min_le_left _ _))]
      simp only [side, h₂, neg_mul, one_mul, neg_neg]
    · have h₂ : halfLineCoord (halfLineMk p.1) = p.1 := halfLineCoord_mk_of_nonneg h
      have h₃ := side_nonneg hE (s := 1) (halfLineMk p.1, p.2)
      simp only [h₂, one_mul] at h₃
      rw [seamMap_of_nonneg h₀' h₁' h, seamMap_of_nonneg h₀ h₁ h₃, hcE₁ _ (by
        rw [h₂, ← abs_of_nonneg h]
        exact hp.trans_le (min_le_right _ _))]
      simp only [side, h₂, one_mul]
  have hev : ∀ n, seamMap g c₀' c₁' =ᶠ[𝓝 (0, n)] seamMap g c₀ c₁ ∘ E := fun n =>
    (((continuous_abs.comp continuous_fst).continuousAt (x := ((0 : ℝ), n))).eventually_lt_const
      (by simp [hε₀, hε₁])).mono hbE
  refine ⟨c₀', c₁', ⟨hc₀', hi₀', h₀'⟩, ⟨hc₁', hi₁', h₁'⟩, fun y => ?_, fun n hn =>
    ⟨q n, hq n hn, hqn n hn, ?_⟩⟩
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _
      (isLocalDiffeomorphAt_of_crossesAt hE y) ?_) (hev y).symm
    rw [(hE (0, y)).zero rfl]
    exact hb y
  · filter_upwards [hev n, hEA n hn, he' n hn, heD n hn] with p h₂ h₃ h₄ h₅
    rw [h₂, comp_apply, h₃, h₄, h₅]

end Supplements.GraphHQFT
