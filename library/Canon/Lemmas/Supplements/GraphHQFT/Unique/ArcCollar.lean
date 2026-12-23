/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ThickCone
import Canon.Lemmas.Supplements.GraphHQFT.Unique.CollarGerm
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Framing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Piece
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.HeightChange

/-!
# Collars that run along the arcs of a ribbon graph

## Main results

* `Supplements.GraphHQFT.eventually_carriesAt_arc`: near the end of an arc.
-/

open Set Topology Filter Function Manifold StableMappingClass RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT (RibbonGraph IsThick velocity within)
open FurtherTheorems.GraphHQFT (IsPiece)
open FieldTheoryResults.SurgeryHQFT (box)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {j : V.W → W.W}
  {c : EuclideanHalfSpace 1 × N → V.W} {ι : N → V.W}

/-- The vectors tangent to a surface in the direction of the framing. -/
def endFraming (ι : N → V.W) (Γ : RibbonGraph V) (n : N) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) ι n : EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin (2 + 1))) v ∈ framing Γ (ι n)}

theorem mfderiv_right {p : EuclideanHalfSpace 1 × N}
    (hc : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c p) :
    HasMFDerivAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (p.1, y)) p.2
      ((mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c p : EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))).comp
          ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))))) :=
  HasMFDerivAt.comp (I' := (𝓡∂ 1).prod (𝓡 2)) (f := fun y : N => (p.1, y)) p.2 hc.hasMFDerivAt
    ((hasMFDerivAt_const p.1 p.2).prodMk (hasMFDerivAt_id p.2))

/-- The differential of a collar along its levels, in the coordinates of a box. -/
theorem mfderiv_collar_box {p : EuclideanHalfSpace 1 × N} {q : N → ℝ × ℝ} {D : ℝ × ℝ × ℝ → W.W}
    {t : ℝ} (hc : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c p)
    (hj : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (c p))
    (hq : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) q p.2)
    (hD : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D ((q p.2).1, t, (q p.2).2))
    (h : ∀ᶠ y in 𝓝 p.2, j (c (p.1, y)) = D ((q y).1, t, (q y).2)) (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (c p) : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (2 + 1)))
      ((mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c p : EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) (0, v)) =
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D ((q p.2).1, t, (q p.2).2) :
      ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)))
        (((mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) q p.2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) v).1, 0,
          ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) q p.2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) v).2) := by
  have h₁ := HasMFDerivAt.comp (f := fun y => c (p.1, y)) p.2 hj.hasMFDerivAt (mfderiv_right hc)
  have hA : HasFDerivAt (fun a : ℝ × ℝ => (a.1, t, a.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((0 : ℝ × ℝ →L[ℝ] ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ))) (q p.2) :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_const _ _).prodMk hasFDerivAt_snd)
  have h₂ := HasMFDerivAt.comp (f := fun y => ((q y).1, t, (q y).2)) p.2 hD.hasMFDerivAt
    (HasMFDerivAt.comp (f := q) (g := fun a : ℝ × ℝ => (a.1, t, a.2)) p.2 hA.hasMFDerivAt
      hq.hasMFDerivAt)
  exact DFunLike.congr_fun (hasMFDerivAt_unique (h₂.congr_of_eventuallyEq h) h₁).symm v

/-- **The framing of an arc in a collar** that runs along it: in the coordinates of a box around the
arc it has everywhere the same direction in the levels of the collar. -/
theorem framing_collar (H : IsPiece j) {p : EuclideanHalfSpace 1 × N}
    (hc : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c p) {q : N → ℝ × ℝ}
    (hq : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) q p.2) (hqp : q p.2 = (1 / 2, 0))
    {D : ℝ × ℝ × ℝ → W.W} {t : ℝ}
    (hD : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ D (1 / 2, t, 0))
    (h : ∀ᶠ y in 𝓝 p.2, j (c (p.1, y)) = D ((q y).1, t, (q y).2)) {r : Fin Γ.arcs} {t' : ℝ}
    (ht' : t' ∈ Icc (0 : ℝ) 1) (hr : c p = Γ.arc r (1 / 2, t', 0))
    (hv : SameRay ℝ (velocity fun z => j (Γ.arc r (1 / 2, t', z)))
      (velocity fun z => D (1 / 2, t, z))) :
    framing Γ (c p) = (fun v => (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c p :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin (2 + 1))) (0, v)) ''
      {v | v ≠ 0 ∧ SameRay ℝ ((0, 1) : ℝ × ℝ)
        ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) q p.2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) v)} := by
  let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c p
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) q p.2
  let J : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (c p)
  let B : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D (1 / 2, t, 0)
  have hJ : Injective J := (FurtherTheorems.GraphHQFT.bijective_mfderiv_of_isPreserving
    H.isPreserving (c p)).1
  have hB : Injective B := (hD.mfderivToContinuousLinearEquiv (by simp)).injective
  have hL : Injective L := (hc.mfderivToContinuousLinearEquiv (by simp)).injective
  have hDt : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D (1 / 2, t, 0) :=
    hD.mdifferentiableAt (by simp)
  have key : ∀ v, J (L (0, v)) = B ((T v).1, 0, (T v).2) := fun v => by
    have h₁ := mfderiv_collar_box (hc.mdifferentiableAt (by simp))
      (H.contMDiff.mdifferentiable (by simp) (c p)) hq (by rw [hqp]; exact hDt) h v
    rw [hqp] at h₁
    exact h₁
  have hT : Injective T := (injective_iff_map_eq_zero T).2 fun v hv => by
    have h₁ := key v
    rw [hv] at h₁
    have h₂ : L (0, v) = 0 := hJ (h₁.trans ((map_zero B).trans (map_zero J).symm))
    exact congrArg Prod.snd (hL (h₂.trans (map_zero L).symm))
  have hTs : Surjective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := T.toLinearMap) (by simp)).1 hT
  -- the framing in the coordinates of the box
  have hvJ : (velocity fun z => j (Γ.arc r (1 / 2, t', z))) =
      J (velocity fun z => Γ.arc r (1 / 2, t', z)) := by
    have h₁ := (HasMFDerivAt.comp (0 : ℝ) (g := j)
      (H.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt
      ((Γ.isThick_arc r).mdifferentiableAt_line
        (a := (1 / 2, t')) (mem_box ht')).hasMFDerivAt).mfderiv
    refine (congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => D 1) h₁).trans ?_
    show (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Γ.arc r (1 / 2, t', 0)) :
      EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) _ = _
    rw [← hr]
    rfl
  have hvB : (velocity fun z => D (1 / 2, t, z)) = B (0, 0, 1) := by
    have hl : HasFDerivAt (fun z : ℝ => ((1 / 2, t, z) : ℝ × ℝ × ℝ))
        (ContinuousLinearMap.toSpanSingleton ℝ ((0, 0, 1) : ℝ × ℝ × ℝ)) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 / 2)).prodMk ((hasDerivAt_const (0 : ℝ) t).prodMk
        (hasDerivAt_id (0 : ℝ)))).hasFDerivAt
    have h₁ := HasMFDerivAt.comp (0 : ℝ) (g := D) hDt.hasMFDerivAt hl.hasMFDerivAt
    exact (congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => D 1) h₁.mfderiv).trans
      (congrArg B (ContinuousLinearMap.toSpanSingleton_apply_one ℝ ((0, 0, 1) : ℝ × ℝ × ℝ)))
  set a := velocity fun z => Γ.arc r (1 / 2, t', z)
  have ha : a ≠ 0 := (Γ.isThick_arc r).velocity_ne_zero (a := (1 / 2, t')) (mem_box ht')
  rw [hvJ, hvB] at hv
  have hJa : J a ≠ 0 := fun h₀ => ha (hJ (h₀.trans (map_zero J).symm))
  have hB1 : B (0, 0, 1) ≠ 0 := fun h₀ => by simpa using hB (h₀.trans (map_zero B).symm)
  have hmem : ∀ w, w ∈ framing Γ (c p) ↔ w ≠ 0 ∧ SameRay ℝ (B (0, 0, 1)) (J w) := fun w => by
    rw [hr, mem_framing_arc ht', ← hJ.sameRay_map_iff (f := J)]
    exact and_congr_right fun _ => ⟨fun h₁ => hv.symm.trans h₁ fun h₀ => (hJa h₀).elim,
      fun h₁ => hv.trans h₁ fun h₀ => (hB1 h₀).elim⟩
  have hray : ∀ v, SameRay ℝ (B (0, 0, 1)) (B ((T v).1, 0, (T v).2)) ↔
      SameRay ℝ ((0, 1) : ℝ × ℝ) (T v) := fun v => by
    let A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ := (LinearMap.fst ℝ ℝ ℝ).prod ((0 : ℝ × ℝ →ₗ[ℝ] ℝ).prod
      (LinearMap.snd ℝ ℝ ℝ))
    have hA : Injective A := fun x y h => Prod.ext (congrArg (·.1) h) (congrArg (·.2.2) h)
    rw [hB.sameRay_map_iff (f := B)]
    exact hA.sameRay_map_iff (f := A) (x := (0, 1)) (y := T v)
  refine Subset.antisymm (fun w hw => ?_) ?_
  · obtain ⟨hw, h₁⟩ := (hmem w).1 hw
    obtain ⟨l, hl, h₂⟩ := h₁.exists_pos_left hB1 fun h₀ => hw (hJ (h₀.trans (map_zero J).symm))
    obtain ⟨v, hv⟩ := hTs (0, l)
    have h₃ : L (0, v) = w := hJ (by
      rw [key, hv, ← h₂, ← map_smul]
      simp)
    have h₄ : SameRay ℝ ((0, 1) : ℝ × ℝ) (T v) := by
      rw [hv, show ((0, l) : ℝ × ℝ) = l • (0, 1) by simp]
      exact SameRay.sameRay_pos_smul_right _ hl
    refine ⟨v, ⟨fun h₀ => ?_, h₄⟩, h₃⟩
    rw [h₀, map_zero] at hv
    exact hl.ne (congrArg Prod.snd hv)
  · rintro _ ⟨v, ⟨hv, h₁⟩, rfl⟩
    refine (hmem (L (0, v))).2
      ⟨fun h₀ => hv (congrArg Prod.snd (hL (h₀.trans (map_zero L).symm))), ?_⟩
    rw [key]
    exact (hray v).2 h₁

/-- **A collar runs along an arc** if it does so in the coordinates of a box around the arc. -/
theorem eventually_carriesAt_arc (H : IsPiece j)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hci : Injective c)
    (hι : ∀ y, c (halfLineMk 0, y) = ι y) {n : N} {q : N → ℝ × ℝ}
    (hq : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) q n) (hqn : q n = (1 / 2, 0))
    {D : ℝ × ℝ × ℝ → W.W} (hD : IsThick W ∅ D) {σ : ℝ} (hσ : |σ| = 1)
    (hcD : ∀ᶠ p : EuclideanHalfSpace 1 × N in 𝓝 (halfLineMk 0, n),
      j (c p) = D ((q p.2).1, 1 / 2 + σ * halfLineCoord p.1, (q p.2).2))
    {r : Fin Γ.arcs} {e : Bool} (hr : Γ.arc r (1 / 2, level e, 0) = ι n)
    (hl : ∀ u ∈ Icc (0 : ℝ) (1 / 2), ∃ t ∈ Icc (0 : ℝ) 1,
      j (Γ.arc r (1 / 2, t, 0)) = D (1 / 2, 1 / 2 + σ * u, 0) ∧
        SameRay ℝ (velocity fun z => j (Γ.arc r (1 / 2, t, z)))
          (velocity fun z => D (1 / 2, 1 / 2 + σ * u, z))) :
    ∀ᶠ p in 𝓝 (halfLineMk 0, n),
      CarriesAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) (levelwise (endFraming ι Γ)) (framing Γ) c p := by
  obtain ⟨O, hO, hbO, hDi, hDl⟩ := FurtherTheorems.GraphHQFT.exists_isLocalDiffeomorphAt hD
  have h0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hmid : ∀ u ∈ Icc (0 : ℝ) (1 / 2), ((1 / 2, 1 / 2 + σ * u, 0) : ℝ × ℝ × ℝ) ∈ O := fun u hu =>
    hbO _ (mem_box (by
      rcases (abs_eq zero_le_one).1 hσ with rfl | rfl <;> constructor <;> linarith [hu.1, hu.2]))
      fun _ h => h.elim
  -- near its end the arc is the middle line of the box
  have hcn := hcD.self_of_nhds
  rw [h0, hqn, hι, ← hr] at hcn
  have hline := eventually_exists_line (Γ := Γ) H.isClosedEmbedding.continuous
    H.isClosedEmbedding.injective (r := r) (e := e) (d := fun u => D (1 / 2, 1 / 2 + σ * u, 0))
    (isPreconnected_Icc (a := (0 : ℝ)) (b := 1 / 2)) (fun u hu =>
      (ContinuousAt.comp (g := D) (f := fun u : ℝ => ((1 / 2, 1 / 2 + σ * u, 0) : ℝ × ℝ × ℝ))
        (hDl _ (hmid u hu)).contMDiffAt.continuousAt (by fun_prop)).continuousWithinAt)
    (fun u hu => (hl u hu).imp fun t h => ⟨h.1, h.2.1⟩) (u₀ := 0) (u₁ := 1 / 2) (by norm_num)
    (by norm_num) (fun h => by
      have h₁ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
        (hDi (hmid _ (by norm_num)) (hmid _ (by norm_num)) h)
      have h₂ : σ = 0 := by simpa using h₁
      rw [h₂, abs_zero] at hσ
      exact zero_ne_one hσ) hcn
  let A : EuclideanHalfSpace 1 × N → Prop := fun p =>
    (∀ r', ∀ t ∈ Icc (0 : ℝ) 1, Γ.arc r' (1 / 2, t, 0) = c p → ∃ u ∈ Icc (0 : ℝ) (1 / 2),
      j (c p) = D (1 / 2, 1 / 2 + σ * u, 0)) ∧
    j (c p) = D ((q p.2).1, 1 / 2 + σ * halfLineCoord p.1, (q p.2).2) ∧
    ((q p.2).1, 1 / 2 + σ * halfLineCoord p.1, (q p.2).2) ∈ O
  have hA : ∀ᶠ p in 𝓝 (halfLineMk 0, n), A p := by
    have h₁ : Tendsto c (𝓝 (halfLineMk 0, n)) (𝓝 (Γ.arc r (1 / 2, level e, 0))) := by
      rw [hr, ← hι]
      exact hc.contMDiff.continuous.continuousAt
    refine (h₁.eventually hline).and (hcD.and ?_)
    have h₂ : ContinuousAt (fun p : EuclideanHalfSpace 1 × N =>
        (((q p.2).1, 1 / 2 + σ * halfLineCoord p.1, (q p.2).2) : ℝ × ℝ × ℝ)) (halfLineMk 0, n) := by
      have h₃ : ContinuousAt (fun p : EuclideanHalfSpace 1 × N => q p.2) (halfLineMk 0, n) :=
        ContinuousAt.comp (f := Prod.snd) hq.continuousAt continuousAt_snd
      have h₄ : Continuous fun p : EuclideanHalfSpace 1 × N => halfLineCoord p.1 :=
        continuous_halfLineCoord.comp continuous_fst
      exact h₃.fst.prodMk ((continuousAt_const.add (continuousAt_const.mul h₄.continuousAt)).prodMk
        h₃.snd)
    refine h₂.eventually_mem (hO.mem_nhds ?_)
    dsimp only
    rw [hqn, h0]
    exact hmid 0 (by norm_num)
  have hA₁ : ∀ᶠ p : EuclideanHalfSpace 1 × N in 𝓝 (halfLineMk 0, n), A (p.1, n) := by
    have h₁ : Continuous fun p : EuclideanHalfSpace 1 × N => (p.1, n) := by fun_prop
    exact (h₁.tendsto (halfLineMk 0, n)).eventually hA
  have hA₂ : ∀ᶠ p : EuclideanHalfSpace 1 × N in 𝓝 (halfLineMk 0, n), A (halfLineMk 0, p.2) := by
    have h₁ : Continuous fun p : EuclideanHalfSpace 1 × N => (halfLineMk 0, p.2) := by fun_prop
    exact (h₁.tendsto (halfLineMk 0, n)).eventually hA
  -- off the line there is no arc
  have hoff : ∀ p : EuclideanHalfSpace 1 × N, A p → A (p.1, n) → (framing Γ (c p)).Nonempty →
      p.2 = n := by
    rintro p ⟨h₁, h₂, h₃⟩ ⟨-, h₄, -⟩ ⟨v, -, r', t, ht, h₅, -⟩
    obtain ⟨u, hu, h₆⟩ := h₁ r' t ht h₅
    have h₇ := hDi h₃ (hmid u hu) (h₂.symm.trans h₆)
    have h₈ : halfLineCoord p.1 = u := by
      have h₉ : σ * halfLineCoord p.1 = σ * u := by simpa using congrArg (fun p => p.2.1) h₇
      refine mul_left_cancel₀ (fun h => ?_) h₉
      rw [h, abs_zero] at hσ
      exact zero_ne_one hσ
    refine congrArg Prod.snd (hci (H.isClosedEmbedding.injective (h₆.trans ?_)) : p = (p.1, n))
    rw [h₄, hqn, h₈]
  -- on the line the framing has the same direction everywhere
  let f₀ : Set (EuclideanSpace ℝ (Fin 2)) := {v | v ≠ 0 ∧ SameRay ℝ ((0, 1) : ℝ × ℝ)
    ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) q n : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) v)}
  have hon : ∀ u : EuclideanHalfSpace 1, (∀ᶠ p in 𝓝 (u, n), A p) → halfLineCoord u ≤ 1 / 2 →
      framing Γ (c (u, n)) = (fun v => (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c (u, n) :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin (2 + 1))) (0, v)) '' f₀ := by
    intro u hu hu'
    obtain ⟨t, ht, h₁, h₂⟩ := hl _ ⟨halfLineCoord_nonneg u, hu'⟩
    have h₃ := hu.self_of_nhds.2.1
    dsimp only at h₃
    rw [hqn] at h₃
    have h₄ : Tendsto (fun y : N => (u, y)) (𝓝 n) (𝓝 (u, n)) :=
      (Continuous.prodMk_right u).tendsto n
    exact framing_collar H (p := (u, n)) (hc _) hq hqn
      (hDl _ (hmid _ ⟨halfLineCoord_nonneg u, hu'⟩)) ((h₄.eventually hu).mono fun y h => h.2.1) ht
      (H.isClosedEmbedding.injective (h₃.trans h₁.symm)) h₂
  have hcoord : ∀ᶠ p : EuclideanHalfSpace 1 × N in 𝓝 (halfLineMk 0, n),
      halfLineCoord p.1 < 1 / 2 :=
    (continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually_lt_const
      (by rw [comp_apply, h0]; norm_num)
  have htr : endFraming ι Γ n = f₀ := by
    obtain rfl : (fun y => c (halfLineMk 0, y)) = ι := funext hι
    have h₁ := hon (halfLineMk 0) hA (by rw [h0]; norm_num)
    let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c (halfLineMk 0, n)
    have hL : Injective L := ((hc (halfLineMk 0, n)).mfderivToContinuousLinearEquiv
      (by simp)).injective
    have h₂ : ∀ v, (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (halfLineMk 0, y)) n :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) v = L (0, v) := fun v =>
      DFunLike.congr_fun (mfderiv_right (p := (halfLineMk 0, n))
        ((hc _).mdifferentiableAt (by simp))).mfderiv v
    ext v
    refine (iff_of_eq (congrArg₂ (· ∈ ·) (h₂ v) h₁)).trans ⟨?_, fun h => ⟨v, h, rfl⟩⟩
    rintro ⟨v', h, h₃⟩
    obtain rfl : v' = v := congrArg Prod.snd (hL h₃)
    exact h
  filter_upwards [hA, hA₁, hA₂, hA.eventually_nhds, hcoord] with p h₁ h₂ h₃ h₄ h₅
  by_cases hp : p.2 = n
  · obtain ⟨u, n'⟩ := p
    obtain rfl : n' = n := hp
    refine Eq.trans ?_ (hon u h₄ h₅.le).symm
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨v₁, v⟩, ⟨rfl : v₁ = 0, hv⟩, rfl⟩
      exact ⟨v, htr.subset hv, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨(0, v), ⟨rfl, htr.superset hv⟩, rfl⟩
  · have h₆ : framing Γ (c p) = ∅ := not_nonempty_iff_eq_empty.1 fun h => hp (hoff p h₁ h₂ h)
    have h₇ : levelwise (endFraming ι Γ) p = ∅ := not_nonempty_iff_eq_empty.1 fun ⟨v, _, hv⟩ =>
      hp (hoff (halfLineMk 0, p.2) h₃ hA.self_of_nhds ⟨_, by rw [hι]; exact hv⟩)
    exact (congrArg _ h₇).trans ((image_empty _).trans h₆.symm)

end Supplements.GraphHQFT
