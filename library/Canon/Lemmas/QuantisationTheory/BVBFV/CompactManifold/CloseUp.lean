/-
Points of a compactified configuration that come together, seen from near.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.Space

/-!
# Points that come together, seen from near

In a chart the points of a set in a compactified configuration are one of them plus a factor times
relative positions, which are smooth and do not all vanish.  The relative positions determine the
normalised cluster of the set.

## Main definitions

* `QuantisationTheory.BVBFV.CompactifiedConfigurations.CloseUp`: the relative positions.

## Main results

* `QuantisationTheory.BVBFV.CompactifiedConfigurations.nonempty_closeUp`: they exist in every chart.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- A normalised cluster is the normalised cluster of its positions. -/
theorem IsBlowupLimit.blowupMap_snd {D m : ℕ} {z : BlowupSpace D m} (hz : IsBlowupLimit z)
    {A : Finset (Fin m)} (hA : 1 < A.card) : (blowupMap (z.2 A)).2 A = z.2 A := by
  have h : clusterScale (z.2 A) A = 1 := by
    rw [clusterScale, Finset.sum_congr rfl fun i _ => by rw [hz.centred A i], hz.norm_one A hA,
      Real.sqrt_one]
  funext i
  show (clusterScale (z.2 A) A)⁻¹ • centredPositions (z.2 A) A i = z.2 A i
  rw [h, inv_one, one_smul, hz.centred A i]

variable {n m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {e : EuclideanEmbedding n N}

namespace CompactifiedConfigurations

theorem isBlowupLimit (z : CompactifiedConfigurations e m) : IsBlowupLimit z.1 := by
  refine isBlowupLimit_of_mem_closure (closure_mono ?_ z.2)
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨_, e.isEmbedding.injective.comp hy, rfl⟩

variable [IsManifold (𝓡 n) ∞ N] [CompactSpace N]

/-- **The points of a set seen from near**, in the chart at `c`: the points of the set `A` are the
point `k` plus the scale of their cluster times relative positions. -/
structure CloseUp (e : EuclideanEmbedding n N) (A : Finset (Fin m)) (k : Fin m) (c : N) where
  /-- The domain. -/
  domain : Set (EuclideanSpace ℝ (Fin e.dim))
  /-- The relative positions. -/
  rel : BlowupSpace e.dim m → Fin m → EuclideanSpace ℝ (Fin n)
  /-- The relative positions in the embedding, from the point `k`, the scale and a relative
  position in the chart. -/
  back : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin e.dim)
  isOpen_domain : IsOpen domain
  mem_domain : e.toFun c ∈ domain
  contDiff_rel : ContDiff ℝ ∞ rel
  contDiff_back : ContDiff ℝ ∞ back
  /-- The points of the set in the chart. -/
  points_eq (z : CompactifiedConfigurations e m) (hz : ∀ i ∈ A, z.1.1 i ∈ domain) (i : Fin m)
    (hi : i ∈ A) : points z i ∈ (extChartAt (𝓡 n) c).source ∧
      extChartAt (𝓡 n) c (points z i) = extChartAt (𝓡 n) c (points z k) +
        clusterPairing z.1.1 (z.1.2 A) A • rel z.1 i
  rel_self (z : CompactifiedConfigurations e m) (hz : ∀ i ∈ A, z.1.1 i ∈ domain) : rel z.1 k = 0
  /-- The relative positions do not all vanish. -/
  exists_rel_ne_zero (z : CompactifiedConfigurations e m) (hz : ∀ i ∈ A, z.1.1 i ∈ domain) :
    ∃ i ∈ A, rel z.1 i ≠ 0
  /-- The relative positions give the normalised cluster, in any unit of length `r`. -/
  snd_eq (z : CompactifiedConfigurations e m) (hz : ∀ i ∈ A, z.1.1 i ∈ domain) (r : ℝ)
    (hr : 0 < r) : z.1.2 A = (blowupMap fun i => back (extChartAt (𝓡 n) c (points z k),
      clusterPairing z.1.1 (z.1.2 A) A * r, r⁻¹ • rel z.1 i)).2 A

variable [T2Space N]

/-- **The points of a set can be seen from near** in every chart. -/
theorem nonempty_closeUp (e : EuclideanEmbedding n N) {A : Finset (Fin m)} (hA : 1 < A.card)
    {k : Fin m} (hk : k ∈ A) (c : N) : Nonempty (CloseUp e A k c) := by
  obtain ⟨P, O, W, HP, H, hO, hcO, hP, hW, -, hHP, hH, hPe, hPW, hP1, hg1, hP2, hg2⟩ :=
    exists_localData e.contMDiff e.isEmbedding e.injective_mfderiv c
  let s (z : BlowupSpace e.dim m) : ℝ := clusterPairing z.1 (z.2 A) A
  have hs : ContDiff ℝ ∞ s := contDiff_clusterPairing contDiff_fst
    ((contDiff_apply ℝ (Fin m → EuclideanSpace ℝ (Fin e.dim)) A).comp contDiff_snd) A
  let v (z : BlowupSpace e.dim m) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
    HP (z.1 k, s z, z.2 A i - z.2 A k)
  have hfst (i : Fin m) : ContDiff ℝ ∞ fun z : BlowupSpace e.dim m => z.1 i :=
    (contDiff_apply ℝ (EuclideanSpace ℝ (Fin e.dim)) i).comp contDiff_fst
  have hsnd (i : Fin m) : ContDiff ℝ ∞ fun z : BlowupSpace e.dim m => z.2 A i - z.2 A k :=
    (contDiff_apply_apply ℝ (EuclideanSpace ℝ (Fin e.dim)) A i).comp contDiff_snd |>.sub
      ((contDiff_apply_apply ℝ (EuclideanSpace ℝ (Fin e.dim)) A k).comp contDiff_snd)
  have hv : ContDiff ℝ ∞ v := contDiff_pi.2 fun i =>
    hHP.comp ((hfst k).prodMk (hs.prodMk (hsnd i)))
  suffices h : ∀ z : CompactifiedConfigurations e m, (∀ i ∈ A, z.1.1 i ∈ O) →
      (∀ i ∈ A, points z i ∈ (extChartAt (𝓡 n) c).source ∧
        extChartAt (𝓡 n) c (points z i) = extChartAt (𝓡 n) c (points z k) + s z.1 • v z.1 i) ∧
      v z.1 k = 0 ∧ (∃ i ∈ A, v z.1 i ≠ 0) ∧ ∀ r : ℝ, 0 < r → z.1.2 A = (blowupMap fun i =>
        H (extChartAt (𝓡 n) c (points z k), s z.1 * r, r⁻¹ • v z.1 i)).2 A from
    ⟨⟨O, v, H, hO, hcO, hv, hH, fun z hz => (h z hz).1, fun z hz => (h z hz).2.1,
      fun z hz => (h z hz).2.2.1, fun z hz => (h z hz).2.2.2⟩⟩
  intro z hz
  -- the points in the chart
  have hlim := isBlowupLimit z
  have hpt (i : Fin m) (hi : i ∈ A) : points z i ∈ (extChartAt (𝓡 n) c).source ∧
      P (z.1.1 i) = extChartAt (𝓡 n) c (points z i) := by
    rw [← toFun_points]
    exact hPe _ (by rw [toFun_points]; exact hz i hi)
  have hadd {z : BlowupSpace e.dim m} (hlim : IsBlowupLimit z) (hz : ∀ i ∈ A, z.1 i ∈ O)
      {i : Fin m} (hi : i ∈ A) : P (z.1 i) = P (z.1 k) + s z • v z i := by
    have h := add_smul_sub_of_mem_closure hlim hA hk hi
    exact h ▸ hP1 _ _ _ (hz k hk) (h.symm ▸ hz i hi)
  -- the normalised cluster
  have hd (i : Fin m) (hi : i ∈ A) :
      z.1.2 A i - z.1.2 A k = H (P (z.1.1 k), s z.1, v z.1 i) := by
    let V : Set (BlowupSpace e.dim m) := {z | ∀ i ∈ A, z.1 i ∈ O}
    have hV : IsOpen V := by
      simp only [V, ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
        hO.preimage (hfst i).continuous
    refine eq_of_mem_closure_image z.2 hV hz (F := fun z => z.2 A i - z.2 A k)
      (G := fun z => H (P (z.1 k), s z, v z i)) (hsnd i).continuous.continuousOn
      (hH.continuous.comp_continuousOn ((hP.continuousOn.comp (hfst k).continuous.continuousOn
        (show MapsTo (fun z : BlowupSpace e.dim m => z.1 k) V O from fun z hz => hz k hk)).prodMk
          (hs.continuous.continuousOn.prodMk (contDiff_pi.1 hv i).continuous.continuousOn)))
      fun y hy hyV => ?_
    have hx : Injective (e.toFun ∘ y) := e.isEmbedding.injective.comp hy
    have hy' := isBlowupLimit_blowupMap hx
    have him (j : Fin m) (hj : j ∈ A) :
        chartImmersion e.toFun c (P (e.toFun (y j))) = e.toFun (y j) := by
      obtain ⟨h1, h2⟩ := hPe (y j) (hyV j hj)
      rw [h2, chartImmersion, comp_apply, (extChartAt (𝓡 n) c).left_inv h1]
    have h := hadd hy' hyV hi
    have hg := hg1 _ (s (blowupMap (e.toFun ∘ y))) (v (blowupMap (e.toFun ∘ y)) i)
      (hPW (hyV k hk)) (h ▸ hPW (hyV i hi))
    rw [← h] at hg
    have hpos : 0 < s (blowupMap (e.toFun ∘ y)) := by
      rw [show s (blowupMap (e.toFun ∘ y)) = clusterScale (e.toFun ∘ y) A from
        clusterPairing_blowupMap hx hA]
      exact clusterScale_pos hA hx
    refine smul_right_injective _ hpos.ne' ?_
    have h' := add_smul_sub_of_mem_closure hy' hA hk hi
    exact add_left_cancel (h'.trans ((him i hi).symm.trans (hg.trans
      (congrArg (· + _) (him k hk)))))
  have hscale (i : Fin m) (hi : i ∈ A) {r : ℝ} (hr : 0 < r) :
      H (P (z.1.1 k), s z.1, v z.1 i) =
        r • H (P (z.1.1 k), s z.1 * r, r⁻¹ • v z.1 i) := by
    rcases eq_or_ne (s z.1) 0 with h0 | h0
    · rw [h0, zero_mul, hg2 _ _ (hPW (hz k hk)), hg2 _ _ (hPW (hz k hk)), map_smul, smul_smul,
        mul_inv_cancel₀ hr.ne', one_smul]
    · have h1 := hadd hlim hz hi
      have h2 : (s z.1 * r) • r⁻¹ • v z.1 i = s z.1 • v z.1 i := by
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
      have h3 := hg1 _ (s z.1) (v z.1 i) (hPW (hz k hk)) (h1 ▸ hPW (hz i hi))
      have h4 := hg1 _ (s z.1 * r) (r⁻¹ • v z.1 i) (hPW (hz k hk)) (h2.symm ▸ h1 ▸ hPW (hz i hi))
      rw [h2, h3, mul_smul] at h4
      exact smul_right_injective _ h0 (add_left_cancel h4)
  refine ⟨fun i hi => ⟨(hpt i hi).1, ?_⟩, ?_, ?_, fun r hr => ?_⟩
  · rw [← (hpt i hi).2, ← (hpt k hk).2]
    exact hadd hlim hz hi
  · show HP (z.1.1 k, s z.1, z.1.2 A k - z.1.2 A k) = 0
    rw [sub_self]
    rcases eq_or_ne (s z.1) 0 with h0 | h0
    · rw [h0, hP2 _ _ (hz k hk), map_zero]
    · have h := hP1 _ (s z.1) 0 (hz k hk) (by simpa using hz k hk)
      simpa [h0] using h
  · by_contra hcon
    push Not at hcon
    have h0 : H (P (z.1.1 k), s z.1, 0) = 0 := by
      rcases eq_or_ne (s z.1) 0 with h0 | h0
      · rw [h0, hg2 _ _ (hPW (hz k hk)), map_zero]
      · have h := hg1 _ (s z.1) 0 (hPW (hz k hk)) (by simpa using hPW (hz k hk))
        simpa [h0] using h
    obtain ⟨i, hi, j, hj, hij⟩ := hlim.exists_ne hA
    have hk' (i : Fin m) (hi : i ∈ A) : z.1.2 A i = z.1.2 A k :=
      sub_eq_zero.1 ((hd i hi).trans ((hcon i hi).symm ▸ h0))
    exact hij ((hk' i hi).trans (hk' j hj).symm)
  · refine (hlim.blowupMap_snd hA).symm.trans (funext fun i => ?_)
    rw [← (hpt k hk).2]
    refine normalisedCluster_affine (c := z.1.2 A k) hr (fun i hi => ?_) i
    exact (add_sub_cancel _ _).symm.trans
      (congrArg (z.1.2 A k + ·) ((hd i hi).trans (hscale i hi hr)))

end CompactifiedConfigurations

end QuantisationTheory.BVBFV

end
