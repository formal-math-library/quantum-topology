/-
Normalised clusters from the directions in the blow-ups of diagonals.
-/
import Canon.Lemmas.ComplementaryLemmas.Manifold.Pi
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.Lifts

/-!
# Normalised clusters from directions

The normalised clusters of a compactified configuration are smooth functions of its points and of
their directions in the real blow-ups of the diagonals.

## Main results

* `QuantisationTheory.BVBFV.CompactifiedConfigurations.eq_of_toBlowUp_eq`: points and directions
  determine the configuration.
* `QuantisationTheory.BVBFV.CompactifiedConfigurations.exists_snd_eq`: the normalised clusters are
  smooth functions on the blow-ups.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV _root_.Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CompactifiedConfigurations

variable {n m d : ℕ} {A : Finset (Fin m)} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {e : EuclideanEmbedding n N} [IsManifold (𝓡 n) ∞ N]
  [CompactSpace N]

namespace CloseUp

variable {k : ↥A} {c : N} (K : CloseUp e A k.1 c)
  (L : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] ({i : ↥A // i ≠ k} → EuclideanSpace ℝ (Fin n)))

/-- The relative positions in the embedding of points in a direction. -/
def placed (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) (w : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin m) :
    EuclideanSpace ℝ (Fin e.dim) :=
  if h : i ∈ A then K.back (u, t, offset L w ⟨i, h⟩) else 0

omit [IsManifold (𝓡 n) ∞ N] in
/-- The normalised cluster from the direction. -/
theorem snd_eq_placed {z : CompactifiedConfigurations e m} (hz : ∀ i ∈ A, z.1.1 i ∈ K.domain)
    (hv : K.direction L z ≠ 0) :
    z.1.2 A = (blowupMap (K.placed L (extChartAt (𝓡 n) c (points z k))
      (clusterPairing z.1.1 (z.1.2 A) A * ‖K.direction L z‖)
        (‖K.direction L z‖⁻¹ • K.direction L z))).2 A := by
  refine (K.snd_eq z hz _ (norm_pos_iff.2 hv)).trans (funext fun i =>
    normalisedCluster_affine (c := 0) one_pos (fun i hi => ?_) i)
  rw [zero_add, one_smul, placed, dif_pos hi]
  congr 3
  rw [offset]
  split_ifs with hik
  · rw [show i = k.1 from congrArg Subtype.val hik, K.rel_self z hz, smul_zero]
  · rw [map_smul, Pi.smul_apply]
    exact congrArg (_ • ·)
      (congrFun (L.apply_symm_apply fun i => K.rel z.1 i.1.1) ⟨⟨i, hi⟩, hik⟩).symm

omit [IsManifold (𝓡 n) ∞ N] in
/-- The relative positions are smooth in the point, the scale and the direction. -/
theorem contDiff_placed : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
    EuclideanSpace ℝ (Fin (d + 1)) => K.placed L q.1 q.2.1 q.2.2 := by
  refine contDiff_pi.2 fun i => ?_
  by_cases hi : i ∈ A
  · simp only [placed, dif_pos hi]
    exact K.contDiff_back.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_offset L ⟨i, hi⟩).comp (contDiff_snd.comp contDiff_snd))))
  · simp only [placed, dif_neg hi]
    exact contDiff_const

end CloseUp

omit [IsManifold (𝓡 n) ∞ N] [CompactSpace N] in
/-- Sets of at most one point have no normalised cluster. -/
theorem snd_eq_zero (hA : A.card ≤ 1) (z : CompactifiedConfigurations e m) : z.1.2 A = 0 := by
  funext i
  rw [← (isBlowupLimit z).centred A i, centredPositions]
  split_ifs with hi
  · obtain rfl : A = {i} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hi, fun j hj => Finset.card_le_one.1 hA j hj i hi⟩
    simp
  · rfl

omit [IsManifold (𝓡 n) ∞ N] [CompactSpace N] in
/-- The normalised cluster of points that are not all equal. -/
theorem snd_eq_of_ne (z : CompactifiedConfigurations e m) (hA : 1 < A.card) {i j : Fin m}
    (hi : i ∈ A) (hj : j ∈ A) (h : z.1.1 i ≠ z.1.1 j) : z.1.2 A = (blowupMap z.1.1).2 A := by
  have hz := isBlowupLimit z
  have hadd := fun l (hl : l ∈ A) => add_smul_sub_of_mem_closure hz hA hj hl
  have hs : 0 < clusterPairing z.1.1 (z.1.2 A) A := by
    refine lt_of_le_of_ne (hz.position A hA).1 fun h0 => h ?_
    rw [← hadd i hi, ← h0, zero_smul, add_zero]
  refine (hz.blowupMap_snd hA).symm.trans (funext fun l => (normalisedCluster_affine
    (c := z.1.1 j - clusterPairing z.1.1 (z.1.2 A) A • z.1.2 A j) hs (fun l hl => ?_) l).symm)
  rw [← hadd l hl, smul_sub]
  abel

variable [T2Space N]

/-- **Points and directions determine the configuration.** -/
theorem eq_of_toBlowUp_eq {E' : {A : Finset (Fin m) // 2 ≤ A.card} → Type*}
    [∀ A, NormedAddCommGroup (E' A)] [∀ A, NormedSpace ℝ (E' A)]
    {H' : {A : Finset (Fin m) // 2 ≤ A.card} → Type*} [∀ A, TopologicalSpace (H' A)]
    {I' : ∀ A, ModelWithCorners ℝ (E' A) (H' A)}
    (B : ∀ A : {A : Finset (Fin m) // 2 ≤ A.card}, RealBlowUp
      (ModelWithCorners.pi fun _ : ↥A.1 => 𝓡 n) (I' A) (𝓡 n) fun (p : N) (_ : ↥A.1) => p)
    {z z' : CompactifiedConfigurations e m} (hp : points z = points z')
    (hb : ∀ A, toBlowUp (B A) A.2 z = toBlowUp (B A) A.2 z') : z = z' := by
  have hfst : z.1.1 = z'.1.1 := funext fun i => by
    rw [← toFun_points, ← toFun_points, hp]
  refine Subtype.ext (Prod.ext hfst (funext fun A => ?_))
  rcases le_or_gt A.card 1 with hA | hA
  · exact (snd_eq_zero hA z).trans (snd_eq_zero hA z').symm
  by_cases h : ∀ i ∈ A, ∀ j ∈ A, z.1.1 i = z.1.1 j
  · obtain ⟨k, hk⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
    have hz (i : Fin m) (hi : i ∈ A) : points z i = points z k := e.isEmbedding.injective
      ((toFun_points z i).trans ((h i hi k hk).trans (toFun_points z k).symm))
    have hz' (i : Fin m) (hi : i ∈ A) : points z' i = points z k := hp ▸ hz i hi
    obtain ⟨K⟩ := nonempty_closeUp e hA hk (points z k)
    obtain ⟨d, ⟨L⟩⟩ := exists_offsetCoordinates (pos_dim hA hz) hA ⟨k, hk⟩
    have hn := isNormalAt_diagonal (S := ↥A) (mem_extChartAt_source (I := 𝓡 n) (points z k)) L
    have ha := K.approachesAt (k := ⟨k, hk⟩) L hA hz
    have ha' := K.approachesAt (k := ⟨k, hk⟩) L hA hz'
    have h1 := (B ⟨A, hA⟩).eq_normalRay_of_approachesAt (dense_notMem_range_diagonal hA) hn ha
      (contMDiff_toBlowUp _ hA z) (.of_forall (blowDown_toBlowUp _ hA))
    have h2 := (B ⟨A, hA⟩).eq_normalRay_of_approachesAt (dense_notMem_range_diagonal hA) hn ha'
      (contMDiff_toBlowUp _ hA z') (.of_forall (blowDown_toBlowUp _ hA))
    have h3 := congrArg Subtype.val (RealBlowUp.injective_normalRay _
      ((B ⟨A, hA⟩).sphereEquiv.symm.injective
        (Subtype.ext (h1.symm.trans ((hb ⟨A, hA⟩).trans h2)))))
    rw [Schoenflies.coe_sphereRetraction ha.ne_zero, Schoenflies.coe_sphereRetraction ha'.ne_zero]
      at h3
    have h4 := K.snd_eq_placed (k := ⟨k, hk⟩) L (K.eventually_mem_domain hz).self_of_nhds ha.ne_zero
    have h5 := K.snd_eq_placed (k := ⟨k, hk⟩) L (K.eventually_mem_domain hz').self_of_nhds
      ha'.ne_zero
    rw [h3, clusterPairing_eq_zero h, zero_mul] at h4
    rw [clusterPairing_eq_zero (hfst ▸ h), zero_mul, hz' k hk] at h5
    exact h4.trans h5.symm
  · push Not at h
    obtain ⟨i, hi, j, hj, hij⟩ := h
    rw [snd_eq_of_ne z hA hi hj hij, snd_eq_of_ne z' hA hi hj (hfst ▸ hij), hfst]

/-- Normalised clusters depend on the points of the set alone. -/
theorem blowupMap_snd_congr {D : ℕ} {x y : Fin m → EuclideanSpace ℝ (Fin D)}
    (h : ∀ i ∈ A, x i = y i) : (blowupMap x).2 A = (blowupMap y).2 A :=
  funext fun i => normalisedCluster_affine (c := 0) one_pos
    (fun i hi => by rw [zero_add, one_smul, h i hi]) i

omit [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N] in
/-- Positions with the normalised cluster of a compactified configuration have a scale. -/
theorem clusterScale_pos_of_snd_eq (hA : 1 < A.card) {z : CompactifiedConfigurations e m}
    {x : Fin m → EuclideanSpace ℝ (Fin e.dim)} (h : z.1.2 A = (blowupMap x).2 A) :
    0 < clusterScale x A := by
  refine (Real.sqrt_nonneg _).lt_of_ne' fun h0 => ?_
  obtain ⟨i, -, j, -, hij⟩ := (isBlowupLimit z).exists_ne hA
  have h1 (i : Fin m) : (blowupMap x).2 A i = 0 := by
    show (clusterScale x A)⁻¹ • _ = _
    rw [show clusterScale x A = 0 from h0, inv_zero, zero_smul]
  exact hij (by rw [h, h1, h1])

/-- **The normalised clusters are smooth functions on the blow-ups** of the diagonals. -/
theorem exists_snd_eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    (B : RealBlowUp (ModelWithCorners.pi fun _ : ↥A => 𝓡 n) I' (𝓡 n) fun (p : N) (_ : ↥A) => p)
    (hA : 2 ≤ A.card) (z₀ : CompactifiedConfigurations e m) :
    ∃ V : B.carrier → Fin m → EuclideanSpace ℝ (Fin e.dim),
      ContMDiffAt I' 𝓘(ℝ, Fin m → EuclideanSpace ℝ (Fin e.dim)) ∞ V (toBlowUp B hA z₀) ∧
        ∀ᶠ z in 𝓝 z₀, z.1.2 A = V (toBlowUp B hA z) := by
  by_cases h : ∀ i ∈ A, ∀ j ∈ A, z₀.1.1 i = z₀.1.1 j
  · obtain ⟨k, hk⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
    have hz (i : Fin m) (hi : i ∈ A) : points z₀ i = points z₀ k := e.isEmbedding.injective
      ((toFun_points z₀ i).trans ((h i hi k hk).trans (toFun_points z₀ k).symm))
    obtain ⟨K⟩ := nonempty_closeUp e hA hk (points z₀ k)
    obtain ⟨d, ⟨L⟩⟩ := exists_offsetCoordinates (pos_dim hA hz) hA ⟨k, hk⟩
    have ha := K.approachesAt (k := ⟨k, hk⟩) L hA hz
    obtain ⟨δ, hδ, hδv⟩ := B.exists_direction (dense_notMem_range_diagonal hA)
      (isNormalAt_diagonal (mem_extChartAt_source _) L) ha
      (contMDiff_toBlowUp B hA z₀) (.of_forall (blowDown_toBlowUp B hA))
    -- the points in the chart
    let u (b : B.carrier) (i : ↥A) : EuclideanSpace ℝ (Fin n) :=
      extChartAt (𝓡 n) (points z₀ k) (B.blowDown b i)
    have huz (z : CompactifiedConfigurations e m) (i : ↥A) :
        u (toBlowUp B hA z) i = extChartAt (𝓡 n) (points z₀ k) (points z i) :=
      congrArg _ (congrFun (blowDown_toBlowUp B hA z) i)
    have hu (i : ↥A) : ContMDiffAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun b => u b i)
        (toBlowUp B hA z₀) := by
      refine ContMDiffAt.comp _ (contMDiffAt_extChartAt' ?_)
        (ComplementaryLemmas.contMDiff_pi.1 B.contMDiff_blowDown i _)
      rw [blowDown_toBlowUp]
      exact (hz i i.2).symm ▸ mem_chart_source _ _
    -- their distance
    let t (b : B.carrier) : ℝ :=
      inner ℝ (L.symm fun i => u b i.1 - u b ⟨k, hk⟩) (δ b)
    have ht : ContMDiffAt I' 𝓘(ℝ) ∞ t (toBlowUp B hA z₀) :=
      (contDiff_inner (𝕜 := ℝ)).contMDiff.contMDiffAt.comp _ (ContMDiffAt.prodMk_space
        (L.symm.contDiff.contMDiff.contMDiffAt.comp _ (contMDiffAt_pi_space.2 fun i =>
          (hu i.1).sub (hu ⟨k, hk⟩))) hδ)
    let x (b : B.carrier) : Fin m → EuclideanSpace ℝ (Fin e.dim) :=
      K.placed (k := ⟨k, hk⟩) L (u b ⟨k, hk⟩) (t b) (δ b)
    have hx : ContMDiffAt I' 𝓘(ℝ, Fin m → EuclideanSpace ℝ (Fin e.dim)) ∞ x (toBlowUp B hA z₀) :=
      (K.contDiff_placed (k := ⟨k, hk⟩) L).contMDiff.contMDiffAt.comp _
        (ContMDiffAt.prodMk_space (hu ⟨k, hk⟩) (ContMDiffAt.prodMk_space ht hδ))
    have hev : ∀ᶠ z in 𝓝 z₀, z.1.2 A = (blowupMap (x (toBlowUp B hA z))).2 A := by
      filter_upwards [hδv, K.eventually_mem_domain hz,
        ha.contMDiffAt.continuousAt.eventually_ne ha.ne_zero] with z h1 h2 h3
      have h4 : t (toBlowUp B hA z) = clusterPairing z.1.1 (z.1.2 A) A *
          ‖K.direction (k := ⟨k, hk⟩) L z‖ := by
        have h5 : (fun i : {i : ↥A // i ≠ ⟨k, hk⟩} => u (toBlowUp B hA z) i.1 -
            u (toBlowUp B hA z) ⟨k, hk⟩) =
              clusterPairing z.1.1 (z.1.2 A) A • fun i => K.rel z.1 i.1.1 := funext fun i => by
          rw [huz, huz, (K.points_eq z h2 i.1 i.1.2).2, add_sub_cancel_left]
          rfl
        show inner ℝ (L.symm _) _ = _
        rw [h5, map_smul, h1, real_inner_smul_left, real_inner_smul_right]
        show _ * (_ * inner ℝ (K.direction (k := ⟨k, hk⟩) L z) _) = _
        rw [real_inner_self_eq_norm_sq]
        field_simp
      show _ = (blowupMap (K.placed (k := ⟨k, hk⟩) L _ _ _)).2 A
      rw [h4, h1, huz]
      exact K.snd_eq_placed (k := ⟨k, hk⟩) L h2 h3
    exact ⟨fun b => (blowupMap (x b)).2 A, ContMDiffAt.comp _ (contDiffAt_blowupMap_snd fun _ =>
      clusterScale_pos_of_snd_eq hA hev.self_of_nhds).contMDiffAt hx, hev⟩
  · push Not at h
    obtain ⟨i, hi, j, hj, hij⟩ := h
    let x (b : B.carrier) (l : Fin m) : EuclideanSpace ℝ (Fin e.dim) :=
      if h : l ∈ A then e.toFun (B.blowDown b ⟨l, h⟩) else 0
    have hx : ContMDiff I' 𝓘(ℝ, Fin m → EuclideanSpace ℝ (Fin e.dim)) ∞ x :=
      contMDiff_pi_space.2 fun l => by
        by_cases hl : l ∈ A
        · simp only [x, dif_pos hl]
          exact e.contMDiff.comp (ComplementaryLemmas.contMDiff_pi.1 B.contMDiff_blowDown ⟨l, hl⟩)
        · simp only [x, dif_neg hl]
          exact contMDiff_const
    have hxz (z : CompactifiedConfigurations e m) (l : Fin m) (hl : l ∈ A) :
        x (toBlowUp B hA z) l = z.1.1 l := by
      simp only [x, dif_pos hl, blowDown_toBlowUp, toFun_points]
    refine ⟨fun b => (blowupMap (x b)).2 A, ContMDiffAt.comp _ (contDiffAt_blowupMap_snd fun _ =>
      clusterScale_pos_of_ne hi hj (by rwa [hxz z₀ i hi, hxz z₀ j hj])).contMDiffAt (hx _), ?_⟩
    have hc (l : Fin m) : Continuous fun z : CompactifiedConfigurations e m => z.1.1 l :=
      (continuous_apply l).comp (continuous_fst.comp contMDiff_val.continuous)
    filter_upwards [(isOpen_ne_fun (hc i) (hc j)).mem_nhds hij] with z hz
    exact (snd_eq_of_ne z hA hi hj hz).trans (blowupMap_snd_congr fun l hl => (hxz z l hl).symm)

end QuantisationTheory.BVBFV.CompactifiedConfigurations

end
