/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.HeightSwitch
import Canon.Lemmas.Skein.Wall.LocalFamilyTime
import Canon.Lemmas.Skein.Wall.WallOpen
import Mathlib.Topology.UnitInterval

/-!
# Chains of wall steps along a run of transverse times

Let `C`, `A` be a family of germs of tangles and `ψ` a wall chart.  Over an interval `[a, b]` of
times at which the cores cross the wall transversally, the wall points of the cores over one
component of the wall need not have distinct heights.  They do after a vertical shift in the
chart, and the shift which works at one time works at the nearby times, good position being an
open condition (`Skein.KRel.IsTangleGermFamily.eventually_isCoreGood`).  So `[a, b]` is cut into
finitely many intervals, on each of which the family shifted by one displacement is in good
position at all times, hence a wall step; at the cuts the displacement is changed, which is a
chain of wall steps (exchanges of heights).

## Main results

* `Skein.KRel.IsChain.snoc_of_eq`: a chain followed by a family, the ends being given by
  equalities.
* `Skein.KRel.exists_chain_isWallStep_of_forall_isCoreTransverse_of`: the chain of wall steps
  over `[a, b]`, from the existence of a shift with distinct heights and the chain between two
  such shifts at every time of `[a, b]`.
* `Skein.KRel.exists_chain_isWallStep_of_forall_isCoreTransverse`: the chain of wall steps over
  `[a, b]` for a family which moves only over the unit disc of the wall chart and begins with
  distinct heights on the wall.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

omit [TopologicalSpace S] [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A chain followed by one more family, whose beginning is the end of the chain and whose end
is given. -/
theorem IsChain.snoc_of_eq
    {P : (ℝ → Fin n → ℝ × ℝ → S × ℝ) → (ℝ → Fin m → ℝ × ℝ → S × ℝ) → Prop}
    {c c' c'' : Fin n → ℝ × ℝ → S × ℝ} {a a' a'' : Fin m → ℝ × ℝ → S × ℝ}
    {K : ℝ → Fin n → ℝ × ℝ → S × ℝ} {L : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsChain P c c' a a') (hKL : P K L) (hK0 : K 0 = c') (hL0 : L 0 = a') (hK1 : K 1 = c'')
    (hL1 : L 1 = a'') : IsChain P c c'' a a'' := by
  subst hK0 hL0 hK1 hL1
  exact h.snoc hKL

/-- **Chains of wall steps along a run of transverse times.**  Let the cores of a family of
germs of tangles cross the wall transversally at the times of `[a, b]`.  Suppose that at every
time of `[a, b]` some vertical shift of the germ, in a wall chart, has distinct heights on the
wall, and that two such shifts of the germ are always joined by a chain of wall steps.  Then a
shift of the germ of the time `a` and a shift of the germ of the time `b`, both with distinct
heights on the wall, are joined by a chain of wall steps. -/
theorem exists_chain_isWallStep_of_forall_isCoreTransverse_of [T2Space S] (hW : IsClosed W)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (htr : ∀ u ∈ Icc a b, IsCoreTransverse o W (C u) (A u))
    (hchoice : ∀ u ∈ Icc a b, ∃ D, IsShiftDisp D ∧
      HasDistinctWallHeights W (fun i q => vertShift ψ D (C u i q))
        (fun j q => vertShift ψ D (A u j q)))
    (hswitch : ∀ u ∈ Icc a b, ∀ D₀ D₁, IsShiftDisp D₀ → IsShiftDisp D₁ →
      HasDistinctWallHeights W (fun i q => vertShift ψ D₀ (C u i q))
        (fun j q => vertShift ψ D₀ (A u j q)) →
      HasDistinctWallHeights W (fun i q => vertShift ψ D₁ (C u i q))
        (fun j q => vertShift ψ D₁ (A u j q)) →
      IsChain (IsWallStep o W X) (fun i q => vertShift ψ D₀ (C u i q))
        (fun i q => vertShift ψ D₁ (C u i q)) (fun j q => vertShift ψ D₀ (A u j q))
        (fun j q => vertShift ψ D₁ (A u j q)))
    {Da Db : EuclideanSpace ℝ (Fin 3) → ℝ} (hDa : IsShiftDisp Da) (hDb : IsShiftDisp Db)
    (hda : HasDistinctWallHeights W (fun i q => vertShift ψ Da (C a i q))
      (fun j q => vertShift ψ Da (A a j q)))
    (hdb : HasDistinctWallHeights W (fun i q => vertShift ψ Db (C b i q))
      (fun j q => vertShift ψ Db (A b j q))) :
    IsChain (IsWallStep o W X) (fun i q => vertShift ψ Da (C a i q))
      (fun i q => vertShift ψ Db (C b i q)) (fun j q => vertShift ψ Da (A a j q))
      (fun j q => vertShift ψ Db (A b j q)) := by
  have hI : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  -- a shift for every time, which works at the nearby times
  choose! D hD hDh using hchoice
  have hev : ∀ t ∈ Icc a b, ∃ δ > 0, ∀ u ∈ Metric.ball t δ, u ∈ Icc (0 : ℝ) 1 →
      IsCoreGood o W (fun i q => vertShift ψ (D t) (C u i q))
        (fun j q => vertShift ψ (D t) (A u j q)) := fun t ht =>
    Metric.eventually_nhds_iff_ball.1
      ((hG.comp_vertShift hψ (hD t ht)).eventually_isCoreGood hW hchart (hI ht)
        ⟨isCoreTransverse_vertShift_iff.2 (htr t ht), hDh t ht⟩)
  choose! δ hδ hgood using hev
  -- the interval is cut into pieces, each inside one of the balls
  obtain ⟨t, ht0, htmono, ⟨N, htN⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun s : Icc a b => {u : Icc a b | (u : ℝ) ∈ Metric.ball (s : ℝ) (δ s)})
    (fun s => Metric.isOpen_ball.preimage continuous_subtype_val)
    (fun u _ => mem_iUnion.2 ⟨u, Metric.mem_ball_self (hδ u u.2)⟩)
  -- along the cuts
  have key : ∀ k : ℕ, ∀ D', IsShiftDisp D' →
      HasDistinctWallHeights W (fun i q => vertShift ψ D' (C (t k) i q))
        (fun j q => vertShift ψ D' (A (t k) j q)) →
      IsChain (IsWallStep o W X) (fun i q => vertShift ψ Da (C a i q))
        (fun i q => vertShift ψ D' (C (t k) i q)) (fun j q => vertShift ψ Da (A a j q))
        (fun j q => vertShift ψ D' (A (t k) j q)) := by
    intro k
    induction k with
    | zero =>
      intro D' hD' hh'
      rw [ht0] at hh' ⊢
      exact hswitch a ⟨le_rfl, hab⟩ Da D' hDa hD' hda hh'
    | succ k ih =>
      intro D' hD' hh'
      obtain ⟨s, hs⟩ := hsub k
      have hle : (t k : ℝ) ≤ t (k + 1) := htmono k.le_succ
      have hk1 : (t k : ℝ) ∈ Metric.ball (s : ℝ) (δ s) := hs ⟨le_rfl, htmono k.le_succ⟩
      have hk2 : (t (k + 1) : ℝ) ∈ Metric.ball (s : ℝ) (δ s) := hs ⟨htmono k.le_succ, le_rfl⟩
      have h1 := ih (D s) (hD s s.2) (hgood s s.2 _ hk1 (hI (t k).2)).2
      have hτ : ContDiff ℝ ∞ fun u : ℝ => (t k : ℝ) + u * ((t (k + 1) : ℝ) - t k) := by fun_prop
      have hmaps : MapsTo (fun u : ℝ => (t k : ℝ) + u * ((t (k + 1) : ℝ) - t k)) (Icc 0 1)
          (Icc (t k : ℝ) (t (k + 1))) := by
        intro u hu
        constructor
        · nlinarith [hu.1, hu.2]
        · nlinarith [hu.1, hu.2]
      have hsubI : Icc (t k : ℝ) (t (k + 1)) ⊆ Icc (0 : ℝ) 1 := fun u hu =>
        hI ⟨(t k).2.1.trans hu.1, hu.2.trans (t (k + 1)).2.2⟩
      have hstep : IsWallStep o W X
          (fun u i q => vertShift ψ (D s) (C ((t k : ℝ) + u * ((t (k + 1) : ℝ) - t k)) i q))
          (fun u j q => vertShift ψ (D s) (A ((t k : ℝ) + u * ((t (k + 1) : ℝ) - t k)) j q)) := by
        refine isWallStep_of_forall_isCoreGood
          ((hG.comp_vertShift hψ (hD s s.2)).comp hτ fun u hu => hsubI (hmaps hu)) fun u hu => ?_
        have hmem := hmaps hu
        refine hgood s s.2 _ ?_ (hsubI hmem)
        rw [Real.ball_eq_Ioo] at hk1 hk2 ⊢
        exact ⟨hk1.1.trans_le hmem.1, hmem.2.trans_lt hk2.2⟩
      have h2 := h1.snoc_of_eq hstep (c'' := fun i q => vertShift ψ (D s) (C (t (k + 1)) i q))
        (a'' := fun j q => vertShift ψ (D s) (A (t (k + 1)) j q)) (by simp) (by simp) (by simp)
        (by simp)
      exact h2.trans (hswitch _ (t (k + 1)).2 (D s) D' (hD s s.2) hD'
        (hgood s s.2 _ hk2 (hI (t (k + 1)).2)).2 hh')
  have hfin := key N Db hDb (by rw [htN N le_rfl]; exact hdb)
  rwa [htN N le_rfl] at hfin

/-- **Chains of wall steps along a run of transverse times, in a wall chart.**  Let a family of
germs of tangles move only over the unit disc of a wall chart and begin with distinct heights on
the wall, and let its cores cross the wall transversally at the times of `[a, b]`.  Then
vertical shifts, in the chart, of its germs of the times `a` and `b`, both with distinct heights
on the wall, are joined by a chain of wall steps. -/
theorem exists_chain_isWallStep_of_forall_isCoreTransverse [T2Space S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) (hW : IsWallCurve I W)
    (hψ : IsWallChart o W e ψ) (hG : IsTangleGermFamily I X C A)
    (hloc : IsLocalTangleFamily e C A) (h0 : HasDistinctWallHeights W (C 0) (A 0)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (htr : ∀ u ∈ Icc a b, IsCoreTransverse o W (C u) (A u))
    {Da Db : EuclideanSpace ℝ (Fin 3) → ℝ} (hDa : IsShiftDisp Da) (hDb : IsShiftDisp Db)
    (hda : HasDistinctWallHeights W (fun i q => vertShift ψ Da (C a i q))
      (fun j q => vertShift ψ Da (A a j q)))
    (hdb : HasDistinctWallHeights W (fun i q => vertShift ψ Db (C b i q))
      (fun j q => vertShift ψ Db (A b j q))) :
    IsChain (IsWallStep o W X) (fun i q => vertShift ψ Da (C a i q))
      (fun i q => vertShift ψ Db (C b i q)) (fun j q => vertShift ψ Da (A a j q))
      (fun j q => vertShift ψ Db (A b j q)) := by
  have hI : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  refine exists_chain_isWallStep_of_forall_isCoreTransverse_of hW.isClosed
    (hW.exists_isWallChart hE o) hψ hG ha hab hb htr (fun u hu => ?_)
    (fun u hu D₀ D₁ h₀ h₁ hd₀ hd₁ => exists_chain_isWallStep_vertShift hE o hW hψ
      (hG.isTangleGerm (hI hu)) (htr u hu) h₀ h₁ hd₀ hd₁) hDa hDb hda hdb
  obtain ⟨D, hD, hh, -⟩ := exists_isShiftDisp_hasDistinctWallHeights hψ (hG.isTangleGerm (hI hu))
    ((htr u hu).finite_wallParams hW.isClosed (hW.exists_isWallChart hE o)
      (hG.isTangleGerm (hI hu)))
    fun k k' s hs s' hs' hw hw' hsrc hsrc' hcomp hh =>
      hloc.sameParam_of_notMem_source hψ h0 (hI hu) hs hs' hw hw' hsrc hsrc' hcomp hh
  exact ⟨D, hD, hh⟩

end Skein.KRel
