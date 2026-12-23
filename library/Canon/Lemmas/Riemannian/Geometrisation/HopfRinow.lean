/-
Closed balls of complete Riemannian metrics are compact.
-/
import Canon.Lemmas.Riemannian.LipschitzComplete
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# The Hopf–Rinow theorem, compactness of closed balls

* `Riemannian.isCompact_setOf_riemannianEDist_le`: in a manifold with a complete metric the
  closed balls of the Riemannian distance are compact.
* `Riemannian.compactSpace_of_riemannianEDist_le`: so a complete manifold of finite diameter is
  compact.

The radii of the compact closed balls about a point form an open and closed set of half lines:
paths of almost minimal length give points of a smaller closed ball close to those of a larger
one.
-/

open Set Filter Bundle Metric
open scoped Manifold ContDiff Topology ENNReal

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Between `p` and a point `y` at distance at most `R + δ` lies a point at distance at most `R`
from `p` and less than `δ + η` from `y`, for every `η > 0`. -/
theorem exists_riemannianEDist_le_of_le_add
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [RegularSpace M]
    {p y : M} {R δ η : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hy : Manifold.riemannianEDist 𝓘(ℝ, E) p y ≤ ENNReal.ofReal (R + δ)) :
    ∃ z, Manifold.riemannianEDist 𝓘(ℝ, E) p z ≤ ENNReal.ofReal R ∧
      Manifold.riemannianEDist 𝓘(ℝ, E) z y < ENNReal.ofReal (δ + η) := by
  let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
  by_cases hyR : Manifold.riemannianEDist 𝓘(ℝ, E) p y ≤ ENNReal.ofReal R
  · exact ⟨y, hyR, by rw [Manifold.riemannianEDist_self]; exact ENNReal.ofReal_pos.2 (by linarith)⟩
  obtain ⟨γ, hγ0, hγ1, hγ, hγL⟩ := Manifold.exists_lt_of_riemannianEDist_lt (hy.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (show R + δ < R + δ + η by linarith)))
  have hc : ContinuousOn (fun t => edist p (γ t)) (Icc 0 1) :=
    (continuous_const.edist continuous_id).comp_continuousOn hγ.continuousOn
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc zero_le_one hc
    (show ENNReal.ofReal R ∈ Icc (edist p (γ 0)) (edist p (γ 1)) from
      ⟨by rw [hγ0, edist_self]; exact zero_le, by rw [hγ1]; exact (not_le.1 hyR).le⟩)
  refine ⟨γ t, hte.le, ?_⟩
  have h1 : ENNReal.ofReal R ≤ Manifold.pathELength 𝓘(ℝ, E) γ 0 t :=
    hte.ge.trans (Manifold.riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hγ0 rfl ht.1)
  have h2 : Manifold.riemannianEDist 𝓘(ℝ, E) (γ t) y ≤ Manifold.pathELength 𝓘(ℝ, E) γ t 1 :=
    Manifold.riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc ht.1 le_rfl)) rfl hγ1 ht.2
  have h3 : ENNReal.ofReal R + Manifold.riemannianEDist 𝓘(ℝ, E) (γ t) y <
      ENNReal.ofReal R + ENNReal.ofReal (δ + η) := by
    rw [← ENNReal.ofReal_add hR (by linarith)]
    refine lt_of_le_of_lt ?_ ((show R + (δ + η) = R + δ + η by ring) ▸ hγL)
    exact (add_le_add h1 h2).trans_eq (Manifold.pathELength_add ht.1 ht.2)
  exact lt_of_add_lt_add_left h3

variable [FiniteDimensional ℝ E] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- **The Hopf–Rinow theorem, compact balls.** In a complete Riemannian manifold the closed balls
of the Riemannian distance are compact. -/
theorem isCompact_setOf_riemannianEDist_le (hg : IsComplete g) (p : M) (R : ℝ) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    IsCompact {y | Manifold.riemannianEDist 𝓘(ℝ, E) p y ≤ ENNReal.ofReal R} := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    isContinuousRiemannianBundle g
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
  change IsCompact {y | edist p y ≤ ENNReal.ofReal R}
  set B : ℝ → Set M := fun r => {y | edist p y ≤ ENNReal.ofReal r}
  have hBclosed : ∀ r, IsClosed (B r) := fun r =>
    isClosed_le (continuous_const.edist continuous_id) continuous_const
  have hmono : ∀ r s, r ≤ s → B r ⊆ B s := fun r s h y hy =>
    le_trans hy (ENNReal.ofReal_le_ofReal h)
  have hcs : CompleteSpace M := by
    refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
    obtain ⟨x, hx⟩ := hg u fun ε hε =>
      EMetric.cauchySeq_iff.1 hu _ (ENNReal.ofReal_pos.2 hε)
    exact ⟨x, tendsto_of_tendsto_riemannianEDist g hx⟩
  -- a compact ball has a compact ball of larger radius around it
  have hstep : ∀ r, 0 ≤ r → IsCompact (B r) → ∃ δ > 0, IsCompact (B (r + δ)) := by
    intro r hr hc
    obtain ⟨K, hK, hrK⟩ := exists_compact_superset hc
    obtain ⟨δ, hδ, hsub⟩ := hc.exists_cthickening_subset_open isOpen_interior hrK
    refine ⟨δ / 2, half_pos hδ, hK.of_isClosed_subset (hBclosed _) fun y hy => ?_⟩
    obtain ⟨z, hz, hzy⟩ := exists_riemannianEDist_le_of_le_add hr (half_pos hδ).le (half_pos hδ) hy
    refine interior_subset (hsub (mem_cthickening_of_edist_le y z δ _ hz ?_))
    rw [add_halves] at hzy
    exact (edist_comm y z).trans_le hzy.le
  -- a limit of compact balls is compact
  have hlim : ∀ r, 0 < r → (∀ s < r, IsCompact (B s)) → IsCompact (B r) := by
    intro r hr hs
    refine TotallyBounded.isCompact_of_isClosed ?_ (hBclosed r)
    refine EMetric.totallyBounded_iff.2 fun ε hε => ?_
    obtain ⟨e, he0, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e < ε := by
      obtain ⟨q, hq0, hq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
      exact ⟨q, by exact_mod_cast hq0, by rwa [ENNReal.ofReal_coe_nnreal]⟩
    set d := min (e / 4) (r / 2)
    have hd : 0 < d := lt_min (by linarith) (half_pos hr)
    have hd1 : d ≤ e / 4 := min_le_left _ _
    have hd2 : d ≤ r / 2 := min_le_right _ _
    obtain ⟨t, -, htf, hcov⟩ := EMetric.totallyBounded_iff'.1
      (hs (r - d) (by linarith)).totallyBounded (ENNReal.ofReal (e / 4))
      (ENNReal.ofReal_pos.2 (by linarith))
    refine ⟨t, htf, fun y hy => ?_⟩
    obtain ⟨z, hz, hzy⟩ := exists_riemannianEDist_le_of_le_add (R := r - d) (δ := d) (η := e / 4)
      (p := p) (y := y) (by linarith) hd.le (by linarith) (by rwa [sub_add_cancel])
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (hcov hz)
    refine mem_iUnion₂.2 ⟨c, hc, ?_⟩
    rw [mem_eball] at hzc ⊢
    calc edist y c ≤ edist y z + edist z c := edist_triangle _ _ _
      _ ≤ ENNReal.ofReal (d + e / 4) + ENNReal.ofReal (e / 4) := by
          refine add_le_add ?_ hzc.le
          exact (edist_comm y z).trans_le hzy.le
      _ ≤ ENNReal.ofReal e := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ < ε := heε
  -- small balls are compact
  have h0 : ∃ r > 0, IsCompact (B r) := by
    obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds p
    obtain ⟨c, hc, hcK⟩ := EMetric.mem_nhds_iff.1 hKn
    obtain ⟨q, hq0, hq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    refine ⟨q, by exact_mod_cast hq0, hK.of_isClosed_subset (hBclosed _) fun y hy => hcK ?_⟩
    rw [mem_eball, edist_comm]
    exact lt_of_le_of_lt hy (by rwa [ENNReal.ofReal_coe_nnreal])
  by_contra hR
  obtain ⟨r₀, hr₀, hr₀c⟩ := h0
  set S : Set ℝ := {r | IsCompact (B r)} with hS
  have hbdd : BddAbove S := ⟨R, fun r hr => le_of_not_gt fun hlt =>
    hR (IsCompact.of_isClosed_subset hr (hBclosed R) (hmono R r hlt.le))⟩
  have hpos : 0 < sSup S := hr₀.trans_le (le_csSup hbdd hr₀c)
  have hsup : IsCompact (B (sSup S)) := hlim _ hpos fun s hs => by
    obtain ⟨r, hr, hsr⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀c⟩ hs
    exact IsCompact.of_isClosed_subset hr (hBclosed s) (hmono s r hsr.le)
  obtain ⟨δ, hδ, hδc⟩ := hstep _ hpos.le hsup
  linarith [le_csSup hbdd hδc]

/-- **A complete manifold of finite diameter is compact.** -/
theorem compactSpace_of_riemannianEDist_le (hg : IsComplete g) (p : M) {R : ℝ}
    (h : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ y, Manifold.riemannianEDist 𝓘(ℝ, E) p y ≤ ENNReal.ofReal R) : CompactSpace M :=
  ⟨(isCompact_setOf_riemannianEDist_le g hg p R).of_isClosed_subset isClosed_univ
    fun y _ => h y⟩

end Riemannian
