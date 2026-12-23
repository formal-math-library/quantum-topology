/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.FrameSigns
import Canon.Lemmas.Triangulation.BoundarySigns
import Canon.Lemmas.Triangulation.EdgeFrame

/-!
# The sign of a top simplex at every point of it

The sign of a top simplex in a fundamental chain is the sign of its frame of edge vectors at its
inner points (`TriangulationB.IsOfClass.sign_mul_det_pos`).  By continuity it is so in the chart
at every point of the closed simplex, the points on the boundary of the manifold included.

## Main results

* `TriangulationB.IsOfClass.mul_edgeFrameDet_pos`: the sign is the sign of the frame in the chart
  at any point of the simplex.
-/

open Set Filter Topology Module AlgebraicTopology AbstractSimplicialComplex
open scoped Manifold

noncomputable section

universe u

namespace TriangulationB

variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (d + 1))) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {T : TriangulationB M}

/-- **The sign of a top simplex is the sign of its frame.**  At every point of a top simplex, read
in the chart at that point, the sign of the simplex in a fundamental chain, the sign of the
orientation and the determinant of the frame of edge vectors have a positive product. -/
theorem IsOfClass.mul_edgeFrameDet_pos (hT : T.IsOfClass I 1) (o : HQFT.ManifoldOrientation I M)
    {ε : T.Simplex (d + 1) → ℤˣ}
    (hε : Manifold.IsFundamentalCycle o.toOrientation (T.signedChain ε)) (s : T.Simplex (d + 1))
    (x : T.complex.stdRealization) (hx : (x : Fin T.numVertices → ℝ) ∈ closedFace s.1)
    {G : (Fin T.numVertices → ℝ) → EuclideanSpace ℝ (Fin (d + 1))}
    {L : (Fin T.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    (hGeq : ∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace s.1 →
      G y = extChartAt I (T.toHomeomorph x) (T.toHomeomorph y))
    (hGd : HasFDerivWithinAt G L (closedFace s.1) x) :
    0 < ((ε s : ℤ) : ℝ) * ((o.sign (T.toHomeomorph x) : ℤ) : ℝ) * edgeFrameDet L s.vertex := by
  classical
  set X : Fin T.numVertices → ℝ := (x : Fin T.numVertices → ℝ)
  set p := T.toHomeomorph x
  obtain ⟨G₁, L₁, δ, hδ, hsrc, hG₁, hsm, hd₁, hinj⟩ := hT.exists_chartFun x s.2.1 hx
  -- the edge vectors, and the parametrisation of the simplex
  let w : Fin (d + 1) → Fin T.numVertices → ℝ := fun k =>
    Pi.single (s.vertex k.succ) 1 - Pi.single (s.vertex 0) 1
  let A : (Fin (d + 1) → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
    ∑ k, (ContinuousLinearMap.proj k : (Fin (d + 1) → ℝ) →L[ℝ] ℝ).smulRight (w k)
  let P : (Fin (d + 1) → ℝ) → Fin T.numVertices → ℝ := fun c => Pi.single (s.vertex 0) 1 + A c
  have hAs : ∀ k, A (Pi.single k 1) = w k := fun k => by
    simp only [A, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
      fun h => absurd (Finset.mem_univ k) h, Pi.single_eq_same, one_smul]
  have hmap : ∀ t : stdSimplex ℝ (Fin (d + 2)),
      P (fun i => t i.succ) = (stdSimplex.map s.vertex t : Fin T.numVertices → ℝ) := fun t => by
    funext i
    simp only [P, A, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.add_apply,
      Pi.smul_apply, w, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
      Fin.sum_univ_succ (f := fun a => if s.vertex a = i then t a else 0)]
    have h := t.2.2
    rw [Fin.sum_univ_succ] at h
    have h' : t 0 + ∑ j : Fin (d + 1), t j.succ = 1 := h
    by_cases hi : i = s.vertex 0
    · subst hi
      have hne : ∀ j : Fin (d + 1), s.vertex j.succ ≠ s.vertex 0 := fun j e =>
        Fin.succ_ne_zero j (s.vertex.injective e)
      simp [hne]
      linarith
    · simp only [Pi.single_eq_of_ne hi, if_neg (Ne.symm hi), mul_zero,
        sub_zero, zero_add]
      exact Finset.sum_congr rfl fun j _ => by simp [Pi.single_apply, eq_comm]
  let D : Set (Fin (d + 1) → ℝ) := {c | (∀ i, 0 ≤ c i) ∧ ∑ i, c i ≤ 1}
  let U : Set (Fin (d + 1) → ℝ) := {c | (∀ i, 0 < c i) ∧ ∑ i, c i < 1}
  have hUo : IsOpen U := by
    simp only [U, Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (continuous_apply i)).inter (isOpen_lt (continuous_finsetSum _ fun i _ =>
        continuous_apply i) continuous_const)
  have hUD : U ⊆ D := fun c hc => ⟨fun i => (hc.1 i).le, hc.2.le⟩
  let q : D → stdSimplex ℝ (Fin (d + 2)) := fun c =>
    ⟨Fin.cons (1 - ∑ i, c.1 i) c.1, fun i => Fin.cases (sub_nonneg.2 c.2.2) c.2.1 i, by
      simp [Fin.sum_univ_succ]⟩
  have hPq : ∀ c (h : c ∈ D),
      P c = (stdSimplex.map s.vertex (q ⟨c, h⟩) : Fin T.numVertices → ℝ) := fun c h => by
    rw [← hmap]
    rfl
  have hPmem : MapsTo P D (closedFace s.1) := fun c h => by
    rw [hPq c h]
    exact map_mem_closedFace s.vertex (Finset.orderEmbOfFin_mem _ _) _
  let g : (Fin (d + 1) → ℝ) → M := fun c => if h : c ∈ D then s.toSingular (q ⟨c, h⟩) else p
  have htail : ∀ t : stdSimplex ℝ (Fin (d + 2)), (fun i : Fin (d + 1) => t i.succ) ∈ D := by
    refine fun t => ⟨fun i => t.2.1 _, ?_⟩
    have h := t.2.2
    rw [Fin.sum_univ_succ] at h
    have h0 : (0 : ℝ) ≤ t.1 0 := t.2.1 0
    show ∑ i : Fin (d + 1), t.1 i.succ ≤ 1
    linarith
  have hqtail : ∀ t : stdSimplex ℝ (Fin (d + 2)), q ⟨_, htail t⟩ = t := fun t => by
    refine Subtype.ext (funext (Fin.cases ?_ fun i => rfl))
    have h := t.2.2
    rw [Fin.sum_univ_succ] at h
    show (1 : ℝ) - ∑ i : Fin (d + 1), t.1 i.succ = t.1 0
    linarith
  have hg : ∀ t, g (fun i => t i.succ) = s.toSingular t := fun t => by
    rw [show g _ = s.toSingular (q ⟨_, htail t⟩) from dif_pos (htail t), hqtail]
  -- the point of the parameters over the given point
  obtain ⟨t₀, ht₀⟩ : ∃ t : stdSimplex ℝ (Fin (d + 2)),
      (stdSimplex.map s.vertex t : Fin T.numVertices → ℝ) = X := by
    have him : Finset.univ.image s.vertex = s.1 := Finset.image_orderEmbOfFin_univ _ _
    refine ⟨⟨fun j => X (s.vertex j), fun j => hx.1.1 _, ?_⟩, funext fun i => ?_⟩
    · rw [← Finset.sum_image (f := fun i => X i) fun a _ b _ h => s.vertex.injective h, him,
        Finset.sum_subset (Finset.subset_univ s.1) fun i _ hi => hx.2 i hi]
      exact hx.1.2
    · by_cases hi : i ∈ s.1
      · rw [← him, Finset.mem_image] at hi
        obtain ⟨j, -, rfl⟩ := hi
        exact s.map_vertex_apply _ j
      · exact ((map_mem_closedFace s.vertex (Finset.orderEmbOfFin_mem _ _) _).2 i hi).trans
          (hx.2 i hi).symm
  let c₀ : Fin (d + 1) → ℝ := fun i => t₀ i.succ
  have hPc₀ : P c₀ = X := (hmap t₀).trans ht₀
  -- the convex neighbourhood on which the simplex is `C¹` in the chart
  let D' : Set (Fin (d + 1) → ℝ) := D ∩ P ⁻¹' Metric.ball X δ
  have hP : Continuous P := continuous_const.add A.continuous
  have hc₀ : c₀ ∈ D' := ⟨htail t₀, by rw [mem_preimage, hPc₀]; exact Metric.mem_ball_self hδ⟩
  have hDc : Convex ℝ D := by
    intro a ha b hb α β hα hβ hab
    refine ⟨fun i => add_nonneg (mul_nonneg hα (ha.1 i)) (mul_nonneg hβ (hb.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc α * ∑ i, a i + β * ∑ i, b i ≤ α * 1 + β * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left ha.2 hα) (mul_le_mul_of_nonneg_left hb.2 hβ)
      _ = 1 := by rw [mul_one, mul_one, hab]
  have hD'c : Convex ℝ D' := hDc.inter
    (((convex_ball X δ).translate_preimage_right (Pi.single (s.vertex 0) 1)).linear_preimage
      A.toLinearMap)
  -- points of the interior tend to the given point
  let cb : Fin (d + 1) → ℝ := fun _ => 1 / (((d + 1 : ℕ) : ℝ) + 1)
  have hcb : cb ∈ U := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [cb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  let γ : ℝ → Fin (d + 1) → ℝ := fun r => c₀ + r • (cb - c₀)
  have hγU : ∀ r ∈ Ioc (0 : ℝ) 1, γ r ∈ U := by
    intro r hr
    refine ⟨fun i => ?_, ?_⟩
    · have h1 : 0 ≤ c₀ i := hc₀.1.1 i
      have h2 : 0 < cb i := hcb.1 i
      simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      nlinarith [hr.1, hr.2, mul_nonneg (sub_nonneg.2 hr.2) h1, mul_pos hr.1 h2]
    · have h1 : ∑ i, c₀ i ≤ 1 := hc₀.1.2
      simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      nlinarith [hr.1, hr.2, mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hr.2),
        mul_lt_mul_of_pos_left hcb.2 hr.1]
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 c₀) := by
    have : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    simpa [γ] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hball : ∀ᶠ c in 𝓝 c₀, P c ∈ Metric.ball X δ :=
    hP.continuousAt.eventually (hPc₀.symm ▸ Metric.ball_mem_nhds X hδ)
  have hIoc : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT zero_lt_one
  have hγD : ∀ᶠ r in 𝓝[>] (0 : ℝ), γ r ∈ U ∩ D' := by
    filter_upwards [hIoc, hγ.eventually hball] with r hr hr'
    exact ⟨hγU r hr, hUD (hγU r hr), hr'⟩
  have hD'ne : (interior D').Nonempty := by
    obtain ⟨r, hr⟩ := hγD.exists
    exact ⟨γ r, mem_interior_iff_mem_nhds.2 (mem_of_superset (inter_mem (hUo.mem_nhds hr.1)
      (hP.continuousAt (Metric.isOpen_ball.mem_nhds hr.2.2))) fun c hc => ⟨hUD hc.1, hc.2⟩)⟩
  have hu : UniqueDiffOn ℝ D' := uniqueDiffOn_convex hD'c hD'ne
  let F : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin (d + 1)) := G₁ ∘ P
  have hF : ContDiffOn ℝ 1 F D' := hsm.comp (contDiff_const.add A.contDiff).contDiffOn
    fun c hc => ⟨hPmem hc.1, hc.2⟩
  let Φ := fderivWithin ℝ F D'
  let Δ : (Fin (d + 1) → ℝ) → ℝ := fun c => (Matrix.of fun i k => Φ c (Pi.single k 1) i).det
  -- the determinant at the given point
  have hΦ₀ : Φ c₀ = L₁.comp A := by
    refine HasFDerivWithinAt.fderivWithin ?_ (hu c₀ hc₀)
    have h : HasFDerivWithinAt G₁ L₁ (closedFace s.1) (P c₀) := by rw [hPc₀]; exact hd₁
    exact h.comp c₀ (A.hasFDerivAt.const_add _).hasFDerivWithinAt fun c hc => hPmem hc.1
  have hLL : ∀ k, L (w k) = L₁ (w k) := by
    intro k
    have hv : ∀ j, (Pi.single (s.vertex j) 1 : Fin T.numVertices → ℝ) ∈ closedFace s.1 := by
      intro j
      refine ⟨single_mem_stdSimplex ℝ _, fun i hi => Pi.single_eq_of_ne (fun h => hi ?_) _⟩
      exact h ▸ Finset.orderEmbOfFin_mem _ _ _
    have key : ∀ j, L (Pi.single (s.vertex j) 1 - X) = L₁ (Pi.single (s.vertex j) 1 - X) :=
      fun j => fderiv_eq_on_common hGd hd₁ (fun y hy => by
        rw [hGeq ⟨y, mem_biUnion s.2.1 hy.1⟩ hy.1, ← hG₁ ⟨y, mem_biUnion s.2.1 hy.1⟩ hy.1])
        hx hx (by rw [add_sub_cancel]; exact hv j) (by rw [add_sub_cancel]; exact hv j)
    have e : w k = (Pi.single (s.vertex k.succ) 1 - X) - (Pi.single (s.vertex 0) 1 - X) := by
      simp [w]
    rw [e, map_sub L, map_sub L₁, key, key]
  have hΔ₀ : Δ c₀ = edgeFrameDet L s.vertex := by
    simp only [Δ, hΦ₀, ContinuousLinearMap.comp_apply, hAs, ← hLL]
    rfl
  have hne : Δ c₀ ≠ 0 := by
    intro h0
    obtain ⟨c, hc, hc'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hsum : ∀ c : Fin (d + 1) → ℝ, A c = ∑ k, c k • w k := fun c => by
      simp [A]
    have hLA : L₁ (A c) = 0 := by
      rw [hsum, map_sum]
      ext i
      have hi := congrFun hc' i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, hΦ₀,
        ContinuousLinearMap.comp_apply, hAs] at hi
      simpa [map_smul, mul_comm] using hi
    have hoff : ∀ i, i ∉ s.1 → A c i = 0 := fun i hi => by
      have : ∀ j, i ≠ s.vertex j := fun j h => hi (h ▸ Finset.orderEmbOfFin_mem _ _ _)
      simp [hsum, w, Finset.sum_apply, Pi.single_eq_of_ne (this _)]
    have hz := hinj (A c) hoff (by
      rw [hsum]
      simp only [Finset.sum_apply, Pi.smul_apply, w, Pi.sub_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum]) hLA
    refine hc (funext fun k => ?_)
    have hk := congrFun hz (s.vertex k.succ)
    simpa [hsum, w, Pi.single_apply, s.vertex.injective.eq_iff, Fin.succ_ne_zero,
      Finset.sum_apply] using hk
  -- an interior point near it
  have hΔc : ContinuousWithinAt Δ D' c₀ := by
    have hcont : ContinuousOn Φ D' := hF.continuousOn_fderivWithin hu le_rfl
    have hm : Continuous fun φ : (Fin (d + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) =>
        (Matrix.of fun i k => φ (Pi.single k 1) i).det := by fun_prop
    exact (hm.comp_continuousOn hcont) c₀ hc₀
  have hgc : ContinuousWithinAt g D c₀ := by
    refine (continuousOn_iff_continuous_domRestrict.2 ((s.toSingular.continuous.comp
      (Continuous.subtype_mk (continuous_pi (Fin.cases ?_ fun i => ?_)) _)).congr fun c =>
        (dif_pos c.2 : g c = _).symm)) c₀ hc₀.1
    · simp only [Fin.cons_zero]
      fun_prop
    · simp only [Fin.cons_succ]
      exact (continuous_apply i).comp continuous_subtype_val
  have hgT : ∀ c (h : c ∈ D),
      g c = T.toHomeomorph ⟨P c, mem_biUnion s.2.1 (hPmem h)⟩ := fun c h => by
    rw [show g c = s.toSingular (q ⟨c, h⟩) from dif_pos h]
    exact congrArg T.toHomeomorph (Subtype.ext (hPq c h).symm)
  have hgp : g c₀ = p := by
    rw [hgT c₀ hc₀.1]
    exact congrArg T.toHomeomorph (Subtype.ext hPc₀)
  have hev : ∀ᶠ c in 𝓝[D'] c₀, 0 < Δ c * Δ c₀ ∧
      0 < (((o.sign p * o.sign (g c) : ℤˣ) : ℤ) : ℝ) *
        LinearMap.det (tangentCoordChange I p (g c) (g c)).toLinearMap := by
    have h₁ : ∀ᶠ u in 𝓝 (Δ c₀), 0 < u * Δ c₀ :=
      ((continuous_id.mul continuous_const).tendsto (Δ c₀)).eventually
        (Ioi_mem_nhds (mul_self_pos.2 hne))
    have h₂ : ∀ᶠ y in 𝓝 (g c₀), 0 < (((o.sign p * o.sign y : ℤˣ) : ℤ) : ℝ) *
        LinearMap.det (tangentCoordChange I p y y).toLinearMap := by
      rw [hgp]
      exact o.eventually_coherent p
    exact (hΔc.eventually h₁).and ((hgc.mono inter_subset_left).eventually h₂)
  have hγ' : Tendsto γ (𝓝[>] 0) (𝓝[D'] c₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ, hγD.mono fun r hr => hr.2⟩
  obtain ⟨r, ⟨hrU, hrD'⟩, hsame, hcoh⟩ := (hγD.and (hγ'.eventually hev)).exists
  generalize γ r = c at hrU hrD' hsame hcoh
  -- the chart at the interior point
  have hcb : ∀ i, q ⟨c, hrD'.1⟩ i ≠ 0 := Fin.cases (sub_pos.2 hrU.2).ne' fun i => (hrU.1 i).ne'
  set b := q ⟨c, hrD'.1⟩
  have hgb : g c = s.toSingular b := dif_pos hrD'.1
  have hsrc' : ∀ c' ∈ D', g c' ∈ (chartAt H p).source := fun c' hc' => by
    rw [hgT c' hc'.1]
    exact hsrc _ ⟨hPmem hc'.1, hc'.2⟩
  have hFg : ∀ c' ∈ D', F c' = extChartAt I p (g c') := fun c' hc' => by
    rw [hgT c' hc'.1]
    exact hG₁ ⟨P c', mem_biUnion s.2.1 (hPmem hc'.1)⟩ (hPmem hc'.1)
  have hy : g c ∈ (extChartAt I p).source ∩ (extChartAt I (g c)).source :=
    ⟨by rw [extChartAt_source]; exact hsrc' c hrD', mem_extChartAt_source _⟩
  have hD'n : D' ∈ 𝓝 c := mem_of_superset (inter_mem (hUo.mem_nhds hrU)
    (hP.continuousAt (Metric.isOpen_ball.mem_nhds hrD'.2))) fun c hc => ⟨hUD hc.1, hc.2⟩
  have hcomp : HasFDerivAt (fun c' => extChartAt I (g c) (g c'))
      ((tangentCoordChange I p (g c) (g c) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (d + 1))).comp (Φ c)) c := by
    have hτ := hasFDerivWithinAt_tangentCoordChange (I := I) hy
    rw [← hFg c hrD'] at hτ
    refine ((hτ.comp c ((hF.differentiableOn one_ne_zero) c hrD').hasFDerivWithinAt
      fun c' hc' => ?_).hasFDerivAt hD'n).congr_of_eventuallyEq ?_
    · rw [hFg c' hc']
      exact extChartAt_target_subset_range p ((extChartAt I p).map_source
        (by rw [extChartAt_source]; exact hsrc' c' hc'))
    · filter_upwards [hD'n] with c' hc'
      show _ = extChartAt I (g c) ((extChartAt I p).symm (F c'))
      rw [hFg c' hc', (extChartAt I p).left_inv (by rw [extChartAt_source]; exact hsrc' c' hc')]
  set τ : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    tangentCoordChange I p (g c) (g c)
  have hdet : (Matrix.of fun i k => τ (Φ c (Pi.single k 1)) i).det =
      LinearMap.det τ.toLinearMap * Δ c := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis,
      ← Matrix.det_mul]
    congr 1
    ext i k
    simp only [Matrix.mul_apply, Matrix.of_apply, LinearMap.toMatrix_apply]
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).sum_repr (Φ c (Pi.single k 1))]
    simp [map_sum, map_smul, mul_comm]
  have hne' : LinearMap.det τ.toLinearMap * Δ c ≠ 0 :=
    mul_ne_zero (fun h => by rw [h, mul_zero] at hcoh; exact lt_irrefl _ hcoh)
      (fun h => by rw [h, zero_mul] at hsame; exact lt_irrefl _ hsame)
  -- the frame at the interior point
  let xb : T.complex.stdRealization := ⟨P c, mem_biUnion s.2.1 (hPmem hrD'.1)⟩
  have hxb : T.toHomeomorph xb = s.toSingular b := (hgT c hrD'.1).symm.trans hgb
  obtain ⟨G₂, L₂, δ₂, -, -, hG₂, -, hd₂, -⟩ := hT.exists_chartFun xb s.2.1 (hPmem hrD'.1)
  have hd₂' : HasFDerivAt (fun c' => extChartAt I (g c) (g c')) (L₂.comp A) c := by
    refine ((hd₂.comp c (A.hasFDerivAt.const_add _).hasFDerivWithinAt
      fun c' hc' => hPmem hc'.1).hasFDerivAt hD'n).congr_of_eventuallyEq ?_
    filter_upwards [hD'n] with c' hc'
    show _ = G₂ (P c')
    rw [hG₂ ⟨P c', mem_biUnion s.2.1 (hPmem hc'.1)⟩ (hPmem hc'.1), hxb, ← hgb, hgT c' hc'.1]
  have hL₂ : ∀ k, L₂ (w k) = τ (Φ c (Pi.single k 1)) := fun k => by
    rw [← hAs, ← ContinuousLinearMap.comp_apply, hd₂'.unique hcomp]
    rfl
  have hmat : (Matrix.of fun i (k : Fin (d + 1)) =>
      L₂ (Pi.single (s.vertex k.succ) 1 - Pi.single (s.vertex 0) 1) i).det =
      LinearMap.det τ.toLinearMap * Δ c := by
    rw [← hdet]
    congr 1
    ext i k
    exact congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v i) (hL₂ k)
  have h := hT.sign_mul_det_pos o hε s hcb (G := G₂) (L := L₂)
    (fun y hy => by rw [hG₂ y hy, hxb]) (hPq c hrD'.1 ▸ hd₂) (hmat ▸ hne')
  rw [hmat, ← hgb, Units.val_mul, Int.cast_mul, ← mul_assoc] at h
  rw [← hΔ₀]
  rw [Units.val_mul, Int.cast_mul] at hcoh
  refine pos_of_mul_pos_left
    (b := (((o.sign (g c) : ℤ) : ℝ) * LinearMap.det τ.toLinearMap * Δ c) ^ 2) ?_ (sq_nonneg _)
  have hall := mul_pos (mul_pos h hsame) hcoh
  convert hall using 1
  ring

end TriangulationB

end
