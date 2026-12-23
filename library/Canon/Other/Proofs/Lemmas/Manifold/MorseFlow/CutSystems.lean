import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CutSystems.Planar
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleBands
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Basic

/-!
# The cut system of a middle surface

The cores of the bands of the saddles of index one are the sets of feet of the orbits leaving
these saddles, and any of them together are a cut system: their complement contains the dense
planar part over the source.

## Main definitions and results

* `HeegaardFlow.MiddleSurface.SaddleBands.core`: the cores, with `range_core`;
* `HeegaardFlow.MiddleSurface.SaddleBands.isCutSystem_core`.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} {m : H.MiddleSurface}

namespace SaddleBands

variable (B : m.SaddleBands) (q : H.zeros 1)

/-- The band of a saddle. -/
def band (p : ℝ × ℝ) : m.surface.carrier :=
  m.chartFoot (B.chart q) (saddleTube (B.radius q) B.thickness p)

/-- The core of the band of a saddle. -/
def core : SimpleClosedCurve (𝓡 2) m.surface.carrier where
  toFun t := B.band q (t, 0)
  contMDiff_toFun := (B.isAnnularBand q).contMDiff.comp
    (contDiff_id.prodMk contDiff_const).contMDiff
  periodic t := (B.isAnnularBand q).periodic t 0
  injective_mod _ _ h := ((B.isAnnularBand q).injective_mod _ _ h).2
  immersion t h0 := by
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun u => B.band q (u, 0)) t
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (B.band q) (t, 0)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prod 0)) :=
      (((B.isAnnularBand q).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).comp t
        (((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℝ) t)).hasMFDerivAt)
    rw [hc.mfderiv] at h0
    exact one_ne_zero (congrArg Prod.fst
      (((B.isAnnularBand q).bijective_mfderiv (t, 0)).1 (h0.trans (map_zero _).symm)))

/-- The core of a band is the set of feet of the orbits leaving its saddle. -/
theorem range_core : (B.core q).range = m.comingFrom q.1 := by
  have hc := B.isLinearChart q
  have hr := B.radius_pos q
  have hsub := B.box_subset q
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨t, rfl⟩
    exact (m.foot_mem_comingFrom_iff (B.tube_mem q (t, 0)).2).2
      (tendsto_atBot_symm_of_mem_saddleRing hc hr hsub (saddleTube_zero_mem t))
  have hz' : Tendsto (fun t => H.flow t (m.collar (z, 0))) atBot (𝓝 q.1) := by
    rw [← funext (m.collar_eq_flow z)]; exact hz
  obtain ⟨t, h1, h2, h3⟩ := (hc.tendsto_atBot_iff H.isFlow H.contMDiff_field
    (half_pos (half_pos hr)) fun y hy => hsub fun l => (hy l).trans (by linarith)).1 hz'
  set y := B.chart q (H.flow t (m.collar (z, 0)))
  have hx : H.flow t (m.collar (z, 0)) ∈ range m.collar := m.flow_mem_range (mem_range_self _) t
  have hy0 : y 0 = 0 := h3 0 (morseSign_eq_neg_one_iff.2 (by norm_num))
  have hR : 0 < radialSq y := by
    refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) fun e => ?_
    obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 e.symm
    have hy : y = 0 := by
      ext l; fin_cases l
      · exact hy0
      · simpa using e1
      · simpa using e2
    have h : H.flow t (m.collar (z, 0)) = q.1 :=
      (B.chart q).injOn h1 hc.mem_source (hy.trans hc.map_center.symm)
    refine (m.mem_range_iff.1 (h ▸ hx)).1 (.inr ⟨q.1, q.2, ?_⟩)
    exact tendsto_const_nhds.congr fun s => (H.toLinearZeroFlow.flow_zero_eq q.2 s).symm
  set s := log (B.radius q / 2 / √(radialSq y))
  have hy' : linFlow 1 s y ∈ saddleRing (B.radius q) := by
    refine ⟨by simp [hy0], ?_⟩
    have e : exp s = B.radius q / 2 / √(radialSq y) := exp_log (by positivity)
    have hsq : radialSq (linFlow 1 s y) = exp s ^ 2 * radialSq y := by
      simp [radialSq, morseSign]
      ring
    rw [hsq, e, div_pow, sq_sqrt hR.le, div_mul_cancel₀ _ hR.ne']
  have hfl := hc.flow_eq H.isFlow H.contMDiff_field hsub h1 (t := s)
    (fun l => (h2 l).trans (by linarith)) (saddleRing_subset_coordBox hr hy')
  obtain ⟨x, hx'⟩ := exists_saddleTube_eq (η := B.thickness) hr hy'
  refine ⟨x, ?_⟩
  change m.foot ((B.chart q).symm (saddleTube (B.radius q) B.thickness (x, 0))) = z
  rw [hx', ← hfl, m.foot_flow hx, m.foot_flow (mem_range_self _), foot, coords_collar]

/-- Different cores are disjoint. -/
theorem disjoint_range_core : Pairwise fun q q' => Disjoint (B.core q).range (B.core q').range :=
  fun q q' h => (B.disjoint h).mono (range_comp_subset_range (fun t : ℝ => (t, (0 : ℝ))) (B.band q))
    (range_comp_subset_range (fun t : ℝ => (t, (0 : ℝ))) (B.band q'))

/-- The complement of all cores is the part over the source. -/
theorem compl_iUnion_core {p : M.carrier} (hp : p ∈ H.zeros 0) :
    (⋃ q, (B.core q).range)ᶜ = m.comingFrom p := by
  ext z
  simp only [range_core, mem_compl_iff, mem_iUnion, not_exists]
  constructor
  · intro h
    obtain ⟨p', hp' | hp', hlim⟩ := LinearZeroFlow.exists_tendsto_atBot_of_notMem_highGraph
      (H := H.toLinearZeroFlow) (x := m.collar (z, 0))
      (m.mem_range_iff.1 (mem_range_self _)).2
    · rw [← funext (m.collar_eq_flow z)] at hlim
      rwa [Finset.card_le_one.1 H.card_zeros_zero.le p hp p' hp']
    · rw [← funext (m.collar_eq_flow z)] at hlim
      exact absurd hlim (h ⟨p', hp'⟩)
  · exact fun h q hq => LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one q.2
      (tendsto_nhds_unique h hq ▸ hp)

/-- Any cores of saddle bands are a cut system. -/
theorem isCutSystem_core {n : ℕ} (e : Fin n → H.zeros 1) (he : Injective e) :
    IsCutSystem fun i => B.core (e i) := by
  refine ⟨fun i j h => B.disjoint_range_core (he.ne h), ?_⟩
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (H.card_zeros_zero.symm ▸ Nat.one_pos)
  set K := ⋃ q, (B.core q).range
  obtain ⟨f, hf, hfin⟩ := m.exists_isEmbedding_sphere hp
  have := m.connectedSpace
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : PreconnectedSpace (UnitSphere 2) := Subtype.preconnectedSpace (isPreconnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  -- The planar part is connected.
  have hpre : IsPreconnected Kᶜ := by
    rw [B.compl_iUnion_core hp]
    have hU : IsPreconnected (univ : Set (m.comingFrom p)) := by
      rw [← hf.toIsInducing.isPreconnected_image, image_univ, ← compl_compl (range f),
        compl_eq_univ_sdiff]
      exact isPreconnected_diff_finite (E := EuclideanSpace ℝ (Fin 2))
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) isOpen_univ
        isPreconnected_univ hfin
    simpa using hU.image _ continuous_subtype_val.continuousOn
  -- It is dense.
  have hdense : Dense Kᶜ := interior_eq_empty_iff_dense_compl.1 <|
    interior_eq_empty_of_subset_curves (I := 𝓡 2) (γ := fun q => (B.core q).toFun)
      (s := fun _ => univ) (by simp)
      (fun q t _ => ((B.core q).contMDiff_toFun t).of_le (by simp))
      (by simp only [K, SimpleClosedCurve.range, image_univ]; exact Subset.rfl)
  refine ⟨?_, hpre.subset_closure
    (compl_subset_compl.2 (iUnion_subset fun i => subset_iUnion (fun q => (B.core q).range) (e i)))
    fun z _ => hdense z⟩
  obtain ⟨z, hz⟩ := hdense.nonempty
  exact ⟨z, fun h => hz
    (iUnion_subset (fun i => subset_iUnion (fun q => (B.core q).range) (e i)) h)⟩

end SaddleBands

end Canon.HeegaardFlow.MiddleSurface
