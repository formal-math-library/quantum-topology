/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallParams
import Canon.Lemmas.Skein.Wall.GenericShift
import Canon.Lemmas.Skein.Wall.BumpSum
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Skein.Wall.IsChain

/-!
# Exchanges of heights on the wall by vertical shifts

A germ of a tangle whose cores have finitely many wall points is shifted vertically in a wall
chart (`Skein.KRel.vertShift`).  The heights of its wall points over the chart are moved
independently of each other by displacements which are constant near them; the heights of the
wall points off the chart do not change.

## Main results

* `Skein.KRel.exists_isShiftDisp_hasDistinctWallHeights`: if the wall points off the chart have
  distinct heights over each component of the wall, a vertical shift gives distinct heights to
  all wall points over each component.
* `Skein.KRel.exists_chain_isWallStep_segDisp`: along the segment between two displacements the
  heights of the wall points move linearly; if both ends have distinct heights and two different
  pairs of wall points never have equal heights at the same parameter, the two shifted germs are
  joined by a chain of wall steps, each in good position throughout or with one exchange of
  heights.
* `Skein.KRel.exists_chain_isWallStep_vertShift`: two vertical shifts of a germ with cores
  transverse to the wall, both with distinct heights on the wall, are joined by a chain of wall
  steps: the segments from the two displacements to a generic third one satisfy the condition
  above.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **Prescribed shifts of the wall points over the chart.**  For a germ with finitely many wall
points there is `ε > 0` such that every family of numbers of absolute value less than `ε`,
indexed by the wall parameters and zero at those whose point is not over the chart, is the
family of the amounts by which an admissible vertical shift raises the wall points; the
displacement is constant near the points of the chart carried to the wall points. -/
theorem exists_pos_forall_exists_isShiftDisp_shiftAt (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) (hfin : (wallParams W c a).Finite) :
    ∃ ε > 0, ∀ cc : wallParams W c a → ℝ, (∀ p, |cc p| < ε) →
      (∀ p, (core c a p.1.1 p.1.2).1 ∉ e.source → cc p = 0) →
      ∃ D, IsShiftDisp D ∧ (∀ p, shiftAt ψ D (core c a p.1.1 p.1.2) = cc p) ∧
        ∀ p : wallParams W c a, (core c a p.1.1 p.1.2).1 ∈ e.source →
          ∀ᶠ q in 𝓝 (Fibred.fibreInv ψ (core c a p.1.1 p.1.2)), D q = cc p := by
  have : Finite (wallParams W c a) := hfin.to_subtype
  let z : {p : wallParams W c a // (core c a p.1.1 p.1.2).1 ∈ e.source} →
      EuclideanSpace ℝ (Fin 3) := fun p => Fibred.fibreInv ψ (core c a p.1.1.1 p.1.1.2)
  have hz : Injective z := fun p p' h =>
    Subtype.ext (Subtype.ext (hψ.eq_of_fibreInv_core_eq hg p.1.2 p'.1.2 p.2 p'.2 h))
  obtain ⟨ε, hε, hbump⟩ := exists_pos_forall_exists_bump_sum hz
  refine ⟨ε, hε, fun cc hcc hc0 => ?_⟩
  obtain ⟨D, hD1, hD2, hD3, hD4⟩ := hbump (fun p => cc p.1) fun p => hcc p.1
  refine ⟨D, ⟨hD1, hD2, hD3⟩, fun p => ?_, fun p hp => hD4 ⟨p, hp⟩⟩
  by_cases hp : (core c a p.1.1 p.1.2).1 ∈ e.source
  · rw [shiftAt_of_mem (hψ.mem_range_iff.2 hp)]
    exact (hD4 ⟨p, hp⟩).self_of_nhds
  · rw [shiftAt_of_notMem fun h => hp (hψ.mem_range_iff.1 h), hc0 p hp]

/-- **Distinct heights on the wall by a vertical shift.**  A germ of a tangle with finitely many
wall points, whose wall points which do not lie over the chart have distinct heights over each
component of the wall, gets distinct heights on the wall by an admissible vertical shift in the
chart whose displacement is constant near the points of the chart carried to the wall points. -/
theorem exists_isShiftDisp_hasDistinctWallHeights (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) (hfin : (wallParams W c a).Finite)
    (hN : ∀ k k' : Fin n ⊕ Fin m, ∀ s ∈ coreDom (n := n) (m := m) k,
      ∀ s' ∈ coreDom (n := n) (m := m) k', (core c a k s).1 ∈ W → (core c a k' s').1 ∈ W →
      (core c a k s).1 ∉ e.source → (core c a k' s').1 ∉ e.source →
      connectedComponentIn W (core c a k s).1 = connectedComponentIn W (core c a k' s').1 →
      (core c a k s).2 = (core c a k' s').2 → SameParam k k' s s') :
    ∃ D, IsShiftDisp D ∧
      HasDistinctWallHeights W (fun i q => vertShift ψ D (c i q))
        (fun j q => vertShift ψ D (a j q)) ∧
      ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c a k s).1 ∈ W →
        (core c a k s).1 ∈ e.source →
        ∃ c₀ : ℝ, ∀ᶠ q in 𝓝 (Fibred.fibreInv ψ (core c a k s)), D q = c₀ := by
  have : Finite (wallParams W c a) := hfin.to_subtype
  obtain ⟨ε, hε, hbump⟩ := exists_pos_forall_exists_isShiftDisp_shiftAt hψ hg hfin
  obtain ⟨cc, hcε, hc0, hcne⟩ := exists_shift_forall_ne
    (fun p p' : wallParams W c a => connectedComponentIn W (core c a p.1.1 p.1.2).1 =
      connectedComponentIn W (core c a p'.1.1 p'.1.2).1)
    (fun p : wallParams W c a => (core c a p.1.1 p.1.2).1 ∈ e.source)
    (fun p : wallParams W c a => (core c a p.1.1 p.1.2).2)
    (fun p p' hne hR hp hp' hh => hne (Subtype.ext (eq_of_sameParam_of_mem_wallParams p.2 p'.2
      (hN p.1.1 p'.1.1 p.1.2 (mem_coreDom_of_mem_wallParams p.2) p'.1.2
        (mem_coreDom_of_mem_wallParams p'.2) p.2.2.2 p'.2.2.2 hp hp' hR hh)))) hε
  obtain ⟨D, hD, hshift, hconst⟩ := hbump cc hcε hc0
  refine ⟨D, hD, ?_, fun k s hs hw hsrc => ?_⟩
  · rw [hg.hasDistinctWallHeights_vertShift_iff ψ D]
    intro p p' hne hR
    rw [hshift, hshift]
    exact hcne p p' hne hR
  · obtain ⟨p, hp⟩ := hg.exists_wallParams_sameParam hs hw
    have hcore : core c a k s = core c a p.1.1 p.1.2 := hp.core_eq hg
    rw [hcore] at hsrc ⊢
    exact ⟨cc p, hconst p hsrc⟩

/-- **The segment between two vertical shifts.**  Let two admissible vertical shifts of a germ
with cores transverse to the wall both give distinct heights on the wall.  Along the segment
between the two displacements the heights of the wall points move linearly.  If two different
pairs of wall points over one component never have equal heights at the same parameter of the
segment, the two shifted germs are joined by a chain of wall steps. -/
theorem exists_chain_isWallStep_segDisp [T2Space S] (o : Manifold.Orientation I S)
    (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a) (htr : IsCoreTransverse o W c a)
    (hfin : (wallParams W c a).Finite) {D₀ D₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₀ : IsShiftDisp D₀) (h₁ : IsShiftDisp D₁)
    (hd₀ : HasDistinctWallHeights W (fun i q => vertShift ψ D₀ (c i q))
      (fun j q => vertShift ψ D₀ (a j q)))
    (hd₁ : HasDistinctWallHeights W (fun i q => vertShift ψ D₁ (c i q))
      (fun j q => vertShift ψ D₁ (a j q)))
    (hone : ∀ (v : ℝ) (p q p' q' : wallParams W c a), p ≠ q → p' ≠ q' →
      connectedComponentIn W (core c a p.1.1 p.1.2).1 =
        connectedComponentIn W (core c a q.1.1 q.1.2).1 →
      connectedComponentIn W (core c a p'.1.1 p'.1.2).1 =
        connectedComponentIn W (core c a q'.1.1 q'.1.2).1 →
      (1 - v) * ((core c a p.1.1 p.1.2).2 + shiftAt ψ D₀ (core c a p.1.1 p.1.2)) +
          v * ((core c a p.1.1 p.1.2).2 + shiftAt ψ D₁ (core c a p.1.1 p.1.2)) =
        (1 - v) * ((core c a q.1.1 q.1.2).2 + shiftAt ψ D₀ (core c a q.1.1 q.1.2)) +
          v * ((core c a q.1.1 q.1.2).2 + shiftAt ψ D₁ (core c a q.1.1 q.1.2)) →
      (1 - v) * ((core c a p'.1.1 p'.1.2).2 + shiftAt ψ D₀ (core c a p'.1.1 p'.1.2)) +
          v * ((core c a p'.1.1 p'.1.2).2 + shiftAt ψ D₁ (core c a p'.1.1 p'.1.2)) =
        (1 - v) * ((core c a q'.1.1 q'.1.2).2 + shiftAt ψ D₀ (core c a q'.1.1 q'.1.2)) +
          v * ((core c a q'.1.1 q'.1.2).2 + shiftAt ψ D₁ (core c a q'.1.1 q'.1.2)) →
      (p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p)) :
    IsChain (IsWallStep o W X) (fun i q => vertShift ψ D₀ (c i q))
      (fun i q => vertShift ψ D₁ (c i q)) (fun j q => vertShift ψ D₀ (a j q))
      (fun j q => vertShift ψ D₁ (a j q)) := by
  have : Finite (wallParams W c a) := hfin.to_subtype
  -- the points, the relation and the heights at the two ends
  set pt : wallParams W c a → S × ℝ := fun p => core c a p.1.1 p.1.2 with hpt
  set R : wallParams W c a → wallParams W c a → Prop := fun p q =>
    connectedComponentIn W (pt p).1 = connectedComponentIn W (pt q).1 with hR
  set y₀ : wallParams W c a → ℝ := fun p => (pt p).2 + shiftAt ψ D₀ (pt p) with hy₀
  set y₁ : wallParams W c a → ℝ := fun p => (pt p).2 + shiftAt ψ D₁ (pt p) with hy₁
  have hgood₀ : ∀ p q, p ≠ q → R p q → y₀ p ≠ y₀ q :=
    (hg.hasDistinctWallHeights_vertShift_iff ψ D₀).1 hd₀
  have hgood₁ : ∀ p q, p ≠ q → R p q → y₁ p ≠ y₁ q :=
    (hg.hasDistinctWallHeights_vertShift_iff ψ D₁).1 hd₁
  obtain ⟨M, v, hv0, hvM, hvlt, hpiece⟩ := exists_cuts_forall_coincidence R y₀ y₁ hgood₀ hgood₁
  -- the cuts lie in `[0, 1]`
  have hvmono : ∀ k ≤ M, ∀ j ≤ k, v j ≤ v k := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      rw [Nat.le_zero.1 hj]
    | succ k ih =>
      intro hk j hj
      rcases Nat.of_le_succ hj with hj' | rfl
      · exact (ih (Nat.le_of_succ_le hk) j hj').trans (hvlt k hk).le
      · exact le_rfl
  have hv01 : ∀ k ≤ M, v k ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨hv0 ▸ hvmono k hk 0 (Nat.zero_le k), hvM ▸ hvmono M le_rfl k hk⟩
  -- the heights along the segment
  have hheight : ∀ w ∈ Icc (0 : ℝ) 1, ∀ p,
      (pt p).2 + shiftAt ψ (segDisp D₀ D₁ w) (pt p) = (1 - w) * y₀ p + w * y₁ p := by
    intro w hw p
    rw [segDisp_of_mem_Icc D₀ D₁ hw, shiftAt_combo, hy₀, hy₁]
    ring
  have hgoodw : ∀ w ∈ Icc (0 : ℝ) 1,
      (∀ p q, p ≠ q → R p q → (1 - w) * y₀ p + w * y₁ p ≠ (1 - w) * y₀ q + w * y₁ q) →
      IsCoreGood o W (fun i q => vertShift ψ (segDisp D₀ D₁ w) (c i q))
        (fun j q => vertShift ψ (segDisp D₀ D₁ w) (a j q)) := by
    intro w hw h
    refine ⟨isCoreTransverse_vertShift_iff.2 htr,
      (hg.hasDistinctWallHeights_vertShift_iff ψ _).2 fun p q hne hRpq => ?_⟩
    have e1 := hheight w hw p
    have e2 := hheight w hw q
    rw [hpt] at e1 e2
    rw [e1, e2]
    exact h p q hne hRpq
  have hfam : IsTangleGermFamily I X (fun v i q => vertShift ψ (segDisp D₀ D₁ v) (c i q))
      (fun v j q => vertShift ψ (segDisp D₀ D₁ v) (a j q)) :=
    hg.isTangleGermFamily_segDisp hψ h₀ h₁
  -- the chain up to the `k`-th cut
  have key : ∀ k ≤ M, IsChain (IsWallStep o W X) (fun i q => vertShift ψ D₀ (c i q))
      (fun i q => vertShift ψ (segDisp D₀ D₁ (v k)) (c i q)) (fun j q => vertShift ψ D₀ (a j q))
      (fun j q => vertShift ψ (segDisp D₀ D₁ (v k)) (a j q)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hv0, segDisp_zero]
      exact IsChain.refl _ _ _
    | succ k ih =>
      intro hk
      have hk' : k < M := hk
      have ih' := ih hk'.le
      have hd : 0 < v (k + 1) - v k := sub_pos.2 (hvlt k hk')
      have hvk := hv01 k hk'.le
      have hvk1 := hv01 (k + 1) hk
      set τ : ℝ → ℝ := fun u => v k + u * (v (k + 1) - v k) with hτ
      have hτ0 : τ 0 = v k := by simp [hτ]
      have hτ1 : τ 1 = v (k + 1) := by simp [hτ]
      have hτmem : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Icc (v k) (v (k + 1)) := by
        intro u hu
        constructor
        · have : 0 ≤ u * (v (k + 1) - v k) := mul_nonneg hu.1 hd.le
          simp only [hτ]
          linarith
        · have : u * (v (k + 1) - v k) ≤ 1 * (v (k + 1) - v k) :=
            mul_le_mul_of_nonneg_right hu.2 hd.le
          simp only [hτ]
          linarith
      have hτmaps : MapsTo τ (Icc 0 1) (Icc 0 1) := fun u hu =>
        ⟨hvk.1.trans (hτmem u hu).1, (hτmem u hu).2.trans hvk1.2⟩
      have hτsm : ContDiff ℝ ∞ τ := contDiff_const.add (contDiff_id.mul contDiff_const)
      have hτinj : ∀ u u', τ u = τ u' → u = u' := by
        intro u u' h
        simp only [hτ] at h
        have h2 : u * (v (k + 1) - v k) = u' * (v (k + 1) - v k) := by linarith
        exact mul_right_cancel₀ hd.ne' h2
      have hstep : IsWallStep o W X
          (fun u i q => vertShift ψ (segDisp D₀ D₁ (τ u)) (c i q))
          (fun u j q => vertShift ψ (segDisp D₀ D₁ (τ u)) (a j q)) := by
        refine ⟨hfam.comp hτsm hτmaps, ?_⟩
        rcases hpiece k hk' with hgd | ⟨w₀, hw₀, p, q, hpq, hRpq, hco, hsp, hgd⟩
        · exact Or.inl fun u hu => hgoodw (τ u) (hτmaps hu) (hgd (τ u) (hτmem u hu))
        · refine Or.inr (Or.inr ⟨(w₀ - v k) / (v (k + 1) - v k), p.1.1, q.1.1, fun _ => p.1.2,
            fun _ => q.1.2, ?_⟩)
          set u₀ : ℝ := (w₀ - v k) / (v (k + 1) - v k) with hu₀
          have hτu₀ : τ u₀ = w₀ := by
            simp only [hτ, hu₀]
            field_simp
            ring
          have hu₀mem : u₀ ∈ Ioo (0 : ℝ) 1 :=
            ⟨div_pos (sub_pos.2 hw₀.1) hd, (div_lt_one hd).2 (by linarith [hw₀.2])⟩
          have hw₀01 : w₀ ∈ Icc (0 : ℝ) 1 :=
            ⟨hvk.1.trans hw₀.1.le, hw₀.2.le.trans hvk1.2⟩
          refine ⟨hu₀mem, fun u hu hne => ?_, isCoreTransverse_vertShift_iff.2 htr,
            ⟨contDiff_const, contDiff_const⟩, fun u _ => ?_, fun h => ?_, ?_, ?_, ?_, ?_⟩
          · exact hgoodw (τ u) (hτmaps hu)
              (hgd (τ u) (hτmem u hu) fun h => hne (hτinj u u₀ (h.trans hτu₀.symm)))
          · refine ⟨mem_coreDom_of_mem_wallParams p.2, mem_coreDom_of_mem_wallParams q.2, ?_, ?_⟩
            · rw [core_vertShift_fst]
              exact p.2.2.2
            · rw [core_vertShift_fst]
              exact q.2.2.2
          · exact hpq (Subtype.ext (eq_of_sameParam_of_mem_wallParams p.2 q.2 h))
          · rw [core_vertShift_fst, core_vertShift_fst]
            exact hRpq
          · have e1 := hheight w₀ hw₀01 p
            have e2 := hheight w₀ hw₀01 q
            rw [hpt] at e1 e2
            rw [core_vertShift_snd, core_vertShift_snd, hτu₀, e1, e2]
            exact hco
          · -- the heights cross with nonzero speed
            have hev : (fun u => (core (fun i q => vertShift ψ (segDisp D₀ D₁ (τ u)) (c i q))
                  (fun j q => vertShift ψ (segDisp D₀ D₁ (τ u)) (a j q)) p.1.1 p.1.2).2 -
                (core (fun i q => vertShift ψ (segDisp D₀ D₁ (τ u)) (c i q))
                  (fun j q => vertShift ψ (segDisp D₀ D₁ (τ u)) (a j q)) q.1.1 q.1.2).2) =ᶠ[𝓝 u₀]
                fun u => (y₀ p - y₀ q + v k * (y₁ p - y₀ p - (y₁ q - y₀ q))) +
                  u * ((v (k + 1) - v k) * (y₁ p - y₀ p - (y₁ q - y₀ q))) := by
              filter_upwards [Icc_mem_nhds hu₀mem.1 hu₀mem.2] with u hu
              have e1 := hheight (τ u) (hτmaps hu) p
              have e2 := hheight (τ u) (hτmaps hu) q
              rw [hpt] at e1 e2
              rw [core_vertShift_snd, core_vertShift_snd, e1, e2]
              simp only [hτ]
              ring
            rw [hev.deriv_eq]
            have hder : HasDerivAt (fun u : ℝ => (y₀ p - y₀ q +
                v k * (y₁ p - y₀ p - (y₁ q - y₀ q))) +
                  u * ((v (k + 1) - v k) * (y₁ p - y₀ p - (y₁ q - y₀ q))))
                (1 * ((v (k + 1) - v k) * (y₁ p - y₀ p - (y₁ q - y₀ q)))) u₀ :=
              ((hasDerivAt_id u₀).mul_const _).const_add _
            rw [hder.deriv, one_mul]
            exact mul_ne_zero hd.ne' (sub_ne_zero.2 hsp)
          · -- no other coincidence at the time of the exchange
            intro k₁ k₂ s₁ hs₁ s₂ hs₂ hw₁ hw₂ hcomp hheq
            rw [core_vertShift_fst] at hw₁ hw₂ hcomp
            rw [core_vertShift_fst] at hcomp
            obtain ⟨r, hr⟩ := hg.exists_wallParams_sameParam hs₁ hw₁
            obtain ⟨r', hr'⟩ := hg.exists_wallParams_sameParam hs₂ hw₂
            have hc₁ : core c a k₁ s₁ = pt r := hr.core_eq hg
            have hc₂ : core c a k₂ s₂ = pt r' := hr'.core_eq hg
            by_cases hrr : r = r'
            · exact Or.inl (hr.trans (hrr ▸ hr'.symm))
            · have hRrr : R r r' := by
                simp only [hR]
                rw [← hc₁, ← hc₂]
                exact hcomp
              have hco' : (1 - w₀) * y₀ r + w₀ * y₁ r = (1 - w₀) * y₀ r' + w₀ * y₁ r' := by
                rw [core_vertShift_snd, core_vertShift_snd, hc₁, hc₂, hτu₀,
                  hheight w₀ hw₀01 r, hheight w₀ hw₀01 r'] at hheq
                exact hheq
              rcases hone w₀ p q r r' hpq hrr hRpq hRrr hco hco' with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · exact Or.inr (Or.inl ⟨e1 ▸ hr, e2 ▸ hr'⟩)
              · exact Or.inr (Or.inr ⟨e1 ▸ hr, e2 ▸ hr'⟩)
      have ih'' : IsChain (IsWallStep o W X) (fun i q => vertShift ψ D₀ (c i q))
          ((fun u i q => vertShift ψ (segDisp D₀ D₁ (τ u)) (c i q)) 0)
          (fun j q => vertShift ψ D₀ (a j q))
          ((fun u j q => vertShift ψ (segDisp D₀ D₁ (τ u)) (a j q)) 0) := by
        show IsChain (IsWallStep o W X) (fun i q => vertShift ψ D₀ (c i q))
          (fun i q => vertShift ψ (segDisp D₀ D₁ (τ 0)) (c i q))
          (fun j q => vertShift ψ D₀ (a j q))
          (fun j q => vertShift ψ (segDisp D₀ D₁ (τ 0)) (a j q))
        rw [hτ0]
        exact ih'
      have hres := ih''.snoc hstep
      have hres' : IsChain (IsWallStep o W X) (fun i q => vertShift ψ D₀ (c i q))
          (fun i q => vertShift ψ (segDisp D₀ D₁ (τ 1)) (c i q))
          (fun j q => vertShift ψ D₀ (a j q))
          (fun j q => vertShift ψ (segDisp D₀ D₁ (τ 1)) (a j q)) := hres
      rw [hτ1] at hres'
      exact hres'
  have hfinal := key M le_rfl
  rw [hvM, segDisp_one] at hfinal
  exact hfinal

/-- **Two vertical shifts of a germ are joined by height exchanges.**  Two admissible vertical
shifts of one germ of a tangle with cores transverse to the wall, both with distinct heights on
the wall, the wall points off the chart having distinct heights, are joined by a chain of wall
steps. -/
theorem exists_chain_isWallStep_vertShift [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (hW : IsWallCurve I W) (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) (htr : IsCoreTransverse o W c a)
    {D₀ D₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (h₀ : IsShiftDisp D₀) (h₁ : IsShiftDisp D₁)
    (hd₀ : HasDistinctWallHeights W (fun i q => vertShift ψ D₀ (c i q))
      (fun j q => vertShift ψ D₀ (a j q)))
    (hd₁ : HasDistinctWallHeights W (fun i q => vertShift ψ D₁ (c i q))
      (fun j q => vertShift ψ D₁ (a j q))) :
    IsChain (IsWallStep o W X) (fun i q => vertShift ψ D₀ (c i q))
      (fun i q => vertShift ψ D₁ (c i q)) (fun j q => vertShift ψ D₀ (a j q))
      (fun j q => vertShift ψ D₁ (a j q)) := by
  have hfin : (wallParams W c a).Finite :=
    htr.finite_wallParams hW.isClosed (hW.exists_isWallChart hE o) hg
  have : Finite (wallParams W c a) := hfin.to_subtype
  set pt : wallParams W c a → S × ℝ := fun p => core c a p.1.1 p.1.2 with hpt
  set R : wallParams W c a → wallParams W c a → Prop := fun p q =>
    connectedComponentIn W (pt p).1 = connectedComponentIn W (pt q).1 with hR
  set mov : wallParams W c a → Prop := fun p => (pt p).1 ∈ e.source with hmov
  set y : Bool → wallParams W c a → ℝ := fun t p =>
    (pt p).2 + shiftAt ψ (cond t D₁ D₀) (pt p) with hy
  have hyfix : ∀ t p, ¬mov p → y t p = (pt p).2 := by
    intro t p hp
    simp only [hy]
    rw [shiftAt_of_notMem fun h => hp (hψ.mem_range_iff.1 h), add_zero]
  have hgood : ∀ t p q, p ≠ q → R p q → y t p ≠ y t q := by
    intro t
    cases t
    · exact (hg.hasDistinctWallHeights_vertShift_iff ψ D₀).1 hd₀
    · exact (hg.hasDistinctWallHeights_vertShift_iff ψ D₁).1 hd₁
  obtain ⟨ε, hε, hbump⟩ := exists_pos_forall_exists_isShiftDisp_shiftAt hψ hg hfin
  obtain ⟨cc, hcε, hc0, hcne, hcone⟩ := exists_shift_forall_coincidence_unique R
    (fun _ _ h => h.symm) (fun _ _ _ h h' => h.trans h') mov (fun p => (pt p).2) y hyfix hgood hε
  obtain ⟨D₂, h₂, hshift, -⟩ := hbump cc hcε hc0
  have hd₂ : HasDistinctWallHeights W (fun i q => vertShift ψ D₂ (c i q))
      (fun j q => vertShift ψ D₂ (a j q)) := by
    rw [hg.hasDistinctWallHeights_vertShift_iff ψ D₂]
    intro p q hne hRpq
    rw [hshift, hshift]
    exact hcne p q hne hRpq
  refine (exists_chain_isWallStep_segDisp o hψ hg htr hfin h₀ h₂ hd₀ hd₂ ?_).trans
    (exists_chain_isWallStep_segDisp o hψ hg htr hfin h₂ h₁ hd₂ hd₁ ?_)
  · intro v p q p' q' hpq hpq' hRpq hRpq' e1 e2
    rw [hshift, hshift] at e1 e2
    exact hcone false v p q p' q' hpq hpq' hRpq hRpq' e1 e2
  · intro v p q p' q' hpq hpq' hRpq hRpq' e1 e2
    rw [hshift, hshift] at e1 e2
    refine hcone true (1 - v) p q p' q' hpq hpq' hRpq hRpq' ?_ ?_
    · show (1 - (1 - v)) * ((pt p).2 + shiftAt ψ D₁ (pt p)) + (1 - v) * ((pt p).2 + cc p) =
        (1 - (1 - v)) * ((pt q).2 + shiftAt ψ D₁ (pt q)) + (1 - v) * ((pt q).2 + cc q)
      rw [hpt]
      linarith
    · show (1 - (1 - v)) * ((pt p').2 + shiftAt ψ D₁ (pt p')) + (1 - v) * ((pt p').2 + cc p') =
        (1 - (1 - v)) * ((pt q').2 + shiftAt ψ D₁ (pt q')) + (1 - v) * ((pt q').2 + cc q')
      rw [hpt]
      linarith

end Skein.KRel
