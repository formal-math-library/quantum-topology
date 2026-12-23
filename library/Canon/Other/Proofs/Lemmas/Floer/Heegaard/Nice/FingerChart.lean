import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerBox
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerRegions
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.SegmentChart
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected

/-!
# A chart for a finger between two edges of a region

A beta edge and an alpha edge on the boundary of a region, each with the side on which the region
lies, give a chart for a finger between them that approaches each edge from the given side and
avoids the base points: the chart along an arc between boxes at the two edges, across the region
less its base points.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_fingerChart`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard

open Examples (E2)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : ManifoldOrientation (𝓡 2) S}

namespace CurveSystem.CurveFrame

open Nice

variable [T2Space S] {m k : ℕ} {H : CurveSystem S m k} (F : H.CurveFrame o)

/-- Between a beta edge and an alpha edge on chosen sides of a region there is a chart for a
finger, free of the base points: it meets the two edges at points joined to the given ones without
crossings, its strip is in the region and it approaches both edges from the given sides. -/
theorem exists_fingerChart {i j : Fin m} {u u' : ℝ} {v v' : Bool} {R : H.Region}
    (hu : u ∉ F.times false i) (hu' : u' ∉ F.times true j) (hv : F.SideMem false i u v R)
    (hv' : F.SideMem true j u' v' R)
    (hw : ∀ l, H.base l ∈ H.complement) :
    ∃ (c : H.FingerChart o) (u₁ u₂ : ℝ), c.stripRegion = R ∧
      (∀ x ∈ uIcc u u₁, x ∉ F.times false i) ∧ (∀ x ∈ uIcc u' u₂, x ∉ F.times true j) ∧
      c.chart.symm !₂[0, 0] = F.core false i u₁ ∧ c.chart.symm !₂[0, 1] = F.core true j u₂ ∧
      (∀ᶠ w in 𝓝[>] 0, F.band false i (u₁, sgn v * w) ∈ c.chart.source ∧
        0 < c.chart (F.band false i (u₁, sgn v * w)) 1) ∧
      ∀ᶠ w in 𝓝[>] 0, F.band true j (u₂, sgn v' * w) ∈ c.chart.source ∧
        c.chart (F.band true j (u₂, sgn v' * w)) 1 < 1 := by
  have hlc := ChartedSpace.locallyConnectedSpace E2 S
  have hco : IsOpen H.complement :=
    ((F.isClosed_circleUnion true).union (F.isClosed_circleUnion false)).isOpen_compl
  obtain ⟨z₀, hz₀⟩ : (H.regionSet R).Nonempty := hv.exists.imp' _ fun _ h => h
  have hRo : IsOpen (H.regionSet R) := by
    rw [regionSet_eq_connectedComponentIn hz₀]; exact hco.connectedComponentIn
  have hRc : IsPreconnected (H.regionSet R) := by
    rw [regionSet_eq_connectedComponentIn hz₀]; exact isPreconnected_connectedComponentIn
  set R' := H.regionSet R \ range H.base
  have hR'o : IsOpen R' := hRo.sdiff (finite_range H.base).isClosed
  have hR'c : IsPreconnected R' :=
    isPreconnected_diff_finite (E := E2) (by rw [← Module.finrank_eq_rank]; simp) hRo hRc
      (finite_range H.base)
  have hbn : ∀ {a : Bool} {i : Fin m} {u : ℝ}, F.core a i u ∈ (range H.base)ᶜ := by
    rintro a i u ⟨l, hl⟩
    exact ((mem_complement_iff a).1 (hl ▸ hw l)).1 (F.core_mem_circleUnion a i u)
  obtain ⟨ε', cq, hε', -, hcqp, hcqt, hcqU, hcqc, hcqs, hcqR⟩ := F.exists_boxChart hu' hv'
    (finite_range H.base).isClosed.isOpen_compl hbn one_pos
  set K := cq.symm '' {w : E2 | |w 0| ≤ ε' / 2 ∧ -(ε' / 2) ≤ w 1 ∧ w 1 ≤ 0}
  have hKt : {w : E2 | |w 0| ≤ ε' / 2 ∧ -(ε' / 2) ≤ w 1 ∧ w 1 ≤ 0} ⊆ cq.target :=
    fun w ⟨h0, h1, h2⟩ => by
      rw [hcqt]; exact ⟨by linarith, by rw [abs_lt]; constructor <;> linarith⟩
  have hbd : Bornology.IsBounded {w : E2 | |w 0| ≤ ε' / 2 ∧ -(ε' / 2) ≤ w 1 ∧ w 1 ≤ 0} :=
    (isBounded_closedBall (x := (0 : E2)) (r := ε')).subset fun w hw => by
      obtain ⟨h0, h1, h2⟩ := hw
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sqrt_le_left hε'.le, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos h2]
      nlinarith [abs_nonneg (w 0)]
  have hKc : IsClosed K := (IsCompact.image_of_continuousOn (isCompact_of_isClosed_isBounded
    ((isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const))) hbd)
    (cq.continuousOn_symm.mono hKt)).isClosed
  have hcoreK : F.core false i u ∈ (range H.base)ᶜ ∩ Kᶜ := ⟨hbn, fun ⟨w, hw, e⟩ =>
    (hcqc _ (e ▸ cq.map_target (hKt hw))).2 (F.core_mem_circleUnion false i u)⟩
  obtain ⟨ε, cp, hε, -, hcpp, hcpt, hcpU, hcpc, hcps, hcpR⟩ := F.exists_boxChart hu hv
    ((finite_range H.base).isClosed.isOpen_compl.inter hKc.isOpen_compl) hcoreK one_pos
  have hcompl : (H.alphaUnion ∪ H.betaUnion ∪ range H.base)ᶜ ⊆ H.complement :=
    fun z hz h => hz (Or.inl h)
  obtain ⟨c₀, x₀, x₁, hcp, hct, hc, hstrip, hx₀, hx₁, h₀, h₁, hn₀, hn₁⟩ :=
    exists_segmentChart (A := H.alphaUnion) (B := H.betaUnion) (Z := range H.base) (R := R')
      (F.isClosed_circleUnion true) hR'o hR'c
      (fun z hz h => h.elim (regionSet_subset_complement R hz.1) hz.2)
      (fun T hT hsub ⟨z, hzT, hzR⟩ y hy =>
        ⟨subset_regionSet_of_isPreconnected hT (hsub.trans hcompl) hzT hzR.1 hy,
          fun h => hsub hy (Or.inr h)⟩)
      hε' hcqp hcqt (fun z hz => ⟨(hcqc z hz).1, (hcqc z hz).2, fun h => hcqU hz h⟩)
      (fun z hz h => ⟨hcqR z hz h, hcqU hz⟩)
      hε hcpp hcpt (fun z hz => ⟨(hcpc z hz).1, (hcpc z hz).2, fun h => (hcpU hz).1 h⟩)
      (fun z hz h => ⟨hcpR z hz h, (hcpU hz).1⟩) fun z hz => (hcpU hz).2
  let c : H.FingerChart o :=
    { chart := c₀
      isPositive := hcp
      target_eq := hct
      base_notMem := fun l hl => (hc _ hl).1 (mem_range_self l)
      alpha_iff := fun z hz => (hc z hz).2.1
      beta_iff := fun z hz => (hc z hz).2.2 }
  have hfree : ∀ {a : Bool} {i : Fin m} {u : ℝ} {v : Bool} {e : ℝ} {d : OpenPartialHomeomorph S E2},
      d.target = {w | |w 0| < e ∧ |w 1| < e} → 0 < e →
      (∀ z ∈ d.source, z ∉ H.circleUnion !a) →
      (∀ w ∈ d.target, d.symm w = F.band a i (u + sgn v * w 0, sgn v * w 1)) →
      ∀ x₁, |x₁| < e → ∀ x ∈ uIcc u (u + sgn v * x₁), x ∉ F.times a i := by
    intro a i u v e d ht he hav hs x₁ hx₁ x hx hxt
    have hb : |sgn v * (x - u)| < e := by
      refine lt_of_le_of_lt ?_ hx₁
      rw [abs_mul, show |sgn v| = 1 by cases v <;> simp, one_mul]
      refine (abs_sub_left_of_mem_uIcc hx).trans ?_
      rw [add_sub_cancel_left, abs_mul, show |sgn v| = 1 by cases v <;> simp, one_mul]
    have hm : (!₂[sgn v * (x - u), 0] : E2) ∈ d.target := by
      rw [ht]; exact ⟨by simpa using hb, by simpa using he⟩
    have := hav _ (d.map_target hm)
    rw [hs _ hm] at this
    simp [← mul_assoc, sgn_mul_self] at this
    exact this ((mem_crossings_iff a).1 hxt).2
  have hcps' : ∀ {w : ℝ}, |w| < ε →
      cp.symm !₂[x₀, w] = F.band false i (u + sgn v * x₀, sgn v * w) := fun hw => by
    rw [hcps _ (by rw [hcpt]; exact ⟨by simpa using hx₀, by simpa using hw⟩)]
    simp
  have hcqs' : ∀ {w : ℝ}, |w| < ε' →
      cq.symm !₂[x₁, w] = F.band true j (u' + sgn v' * x₁, sgn v' * w) := fun hw => by
    rw [hcqs _ (by rw [hcqt]; exact ⟨by simpa using hx₁, by simpa using hw⟩)]
    simp
  refine ⟨c, u + sgn v * x₀, u' + sgn v' * x₁, ?_,
    hfree hcpt hε (fun z hz => (hcpc z hz).2) hcps x₀ hx₀,
    hfree hcqt hε' (fun z hz => (hcqc z hz).2) hcqs x₁ hx₁,
    h₀.trans ((hcps' (by simpa using hε)).trans (by rw [mul_zero])),
    h₁.trans ((hcqs' (by simpa using hε')).trans (by rw [mul_zero])), ?_, ?_⟩
  · exact eq_of_mem_regionSet (c.symm_mem_stripRegion (v := !₂[0, 1 / 2]) (by norm_num))
      (hstrip _ (by norm_num)).1
  · filter_upwards [hn₀, Ioo_mem_nhdsGT hε] with w hw hw'
    rwa [← hcps' (by rw [abs_of_pos hw'.1]; exact hw'.2)]
  · filter_upwards [hn₁, Ioo_mem_nhdsGT hε'] with w hw hw'
    rwa [← hcqs' (by rw [abs_of_pos hw'.1]; exact hw'.2)]

end CurveSystem.CurveFrame

end Canon.Floer.Heegaard

end
