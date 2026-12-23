import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.PictureParameter
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Meridians along a strand and along a strand covering it

The axis of a meridian can be shortened to any neighbourhood of its middle without changing the
loop. So a meridian along a strand of a graph whose cores lie, with their colours and directions,
on those of another graph is a meridian along the strand covering it there.

## Main results

* `Canon.IsMeridianLoop.exists_strand_covering`
* `Canon.IsMeridianLoop.exists_strand_of_coresLie`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

universe u v

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The third coordinate compressed into an interval of length `ε * π` about zero. -/
private def squeezeLine (ε : ℝ) (x : E3) : E3 :=
  x + (ε * Real.arctan (x 2 / ε) - x 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private lemma squeezeLine_apply (ε : ℝ) (x : E3) :
    squeezeLine ε x 0 = x 0 ∧ squeezeLine ε x 1 = x 1 ∧
      squeezeLine ε x 2 = ε * Real.arctan (x 2 / ε) := by
  simp [squeezeLine]

private lemma hasFDerivAt_squeezeLine {ε : ℝ} (hε : ε ≠ 0) (x : E3) :
    HasFDerivAt (squeezeLine ε)
      (ContinuousLinearMap.id ℝ E3 + (((1 + (x 2 / ε) ^ 2)⁻¹ - 1) •
        (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) x := by
  have hp : HasFDerivAt (fun y : E3 => y 2) (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
  have hq : HasFDerivAt (fun y : E3 => y 2 / ε)
      (ε⁻¹ • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)) x := by
    simpa [div_eq_mul_inv] using hp.mul_const ε⁻¹
  have h := ((Real.hasDerivAt_arctan (x 2 / ε)).comp_hasFDerivAt x hq).const_mul ε
  refine (hasFDerivAt_id x).add (((h.sub hp).congr_fderiv ?_).smul_const _)
  ext v
  simp
  field_simp

private lemma isLocalDiffeomorph_squeezeLine {ε : ℝ} (hε : ε ≠ 0) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (squeezeLine ε) := fun x => by
  have hp : ContDiff ℝ ∞ fun y : E3 => y 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have hs : ContDiff ℝ ∞ (squeezeLine ε) := contDiff_id.add
    (((contDiff_const.mul (Real.contDiff_arctan.comp (hp.div_const ε))).sub hp).smul contDiff_const)
  refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hs.contMDiff.contMDiffOn
    (mem_univ x) ?_
  rw [mfderiv_eq_fderiv, (hasFDerivAt_squeezeLine hε x).fderiv]
  have hi : Injective (ContinuousLinearMap.id ℝ E3 + (((1 + (x 2 / ε) ^ 2)⁻¹ - 1) •
      (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h2 : (1 + (x 2 / ε) ^ 2)⁻¹ * v 2 = 0 := by
      have := congrArg (fun w : E3 => w 2) hv
      simp at this
      linarith
    have h2' : v 2 = 0 := (mul_eq_zero.1 h2).resolve_left (by positivity)
    simpa [h2'] using hv
  exact ⟨hi, LinearMap.surjective_of_injective (f := (ContinuousLinearMap.id ℝ E3 +
    (((1 + (x 2 / ε) ^ 2)⁻¹ - 1) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).toLinearMap) hi⟩

private lemma isOrientationPreserving_squeezeLine {ε : ℝ} (hε : ε ≠ 0) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (squeezeLine ε) := by
  have hl := isLocalDiffeomorph_squeezeLine hε
  have h0 : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (squeezeLine ε) 0 := by
    show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
    rw [preservesOrientation_self_iff_det_pos, differential, mfderiv_eq_fderiv,
      (hasFDerivAt_squeezeLine hε 0).fderiv]
    simp
  exact fun v => h0.of_isPreconnected isPreconnected_univ
    (fun y _ => (hl y).contMDiffAt.of_le (by simp))
    (fun y _ => bijective_differential (hl y) (by simp)) (mem_univ 0) (mem_univ v)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G T : EmbeddedRibbonGraph κ Coupon I M} {o : ManifoldOrientation I M}

/-- A meridian along parameters of a strand over which another graph has points with the same
colour and direction is a meridian along a strand of the other graph with that colour, over the
points of those parameters. -/
theorem IsMeridianLoop.exists_strand_covering_along {K : Set M} {e : G.Strand} {D : Set ℝ}
    (hD : D ⊆ G.domain e) (h : ∀ t ∈ D, ∃ (e' : T.Strand) (t' : ℝ), t' ∈ T.domain e' ∧
      T.curve e' t' = G.curve e t ∧ T.strandColour e' = G.strandColour e ∧
      ∃ r : ℝ, 0 < r ∧ (G.velocity e t : E) = r • T.velocity e' t')
    {γ : C(Circle, ↥Kᶜ)} (hγ : IsMeridianLoop o K (G.curve e) D γ) :
    ∃ e' : T.Strand, T.strandColour e' = G.strandColour e ∧
      IsMeridianLoop o K (T.curve e')
        {u | u ∈ T.domain e' ∧ T.curve e' u ∈ G.curve e '' D} γ := by
  obtain ⟨φ, hloc, hinj, hor, hK, ⟨s, hs, hsc, ha⟩, hw⟩ := hγ
  set u₀ := s 0
  obtain ⟨e', t₀, ht₀, hc₀, hcol, -⟩ := h u₀ (ha 0).1
  obtain ⟨L, N, hN, hmN, hL, -, honly⟩ := T.exists_localParameter e' ht₀
  rw [hc₀] at hmN
  have hdom : Ioo (s (-1)) (s 1) ⊆ G.domain e := by
    have : OrdConnected (G.domain e) := by
      rcases e with i | i
      exacts [ordConnected_univ, ordConnected_Icc]
    exact Ioo_subset_Icc_self.trans (this.out (hD (ha (-1)).1) (hD (ha 1).1))
  have hmid : Ioo (s (-1)) (s 1) ⊆ D := fun u hu => by
    obtain ⟨z, -, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hsc.continuousOn
      (Ioo_subset_Icc_self hu)
    exact (ha z).1
  have hu₀ : u₀ ∈ Ioo (s (-1)) (s 1) := ⟨hs (by norm_num), hs (by norm_num)⟩
  have hcont : ContinuousOn (G.curve e) (Ioo (s (-1)) (s 1)) :=
    (G.contMDiffOn_curve e).continuousOn.mono hdom
  obtain ⟨a, b, hab, hsub⟩ : ∃ a b, u₀ ∈ Ioo a b ∧
      Ioo a b ⊆ Ioo (s (-1)) (s 1) ∩ G.curve e ⁻¹' N := by
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (inter_mem (isOpen_Ioo.mem_nhds hu₀) ((hcont.continuousAt
        (isOpen_Ioo.mem_nhds hu₀)).preimage_mem_nhds (hN.mem_nhds hmN)))
    exact ⟨a, b, hab, hsub⟩
  have hd : ∀ u ∈ Ioo a b, u ∈ G.domain e := fun u hu => hdom (hsub hu).1
  have hv : ∀ u ∈ Ioo a b, L (G.curve e u) ∈ T.domain e' ∧
      T.curve e' (L (G.curve e u)) = G.curve e u := fun u hu => by
    obtain ⟨e₁, t₁, ht₁, hc₁, -⟩ := h u (hmid (hsub hu).1)
    obtain ⟨rfl, hL₁, hb₁⟩ := honly e₁ t₁ ht₁ (hc₁ ▸ (hsub hu).2)
    rw [hc₁] at hL₁ hb₁
    exact ⟨hL₁, (congrArg (fun z : TangentBundle I M => z.proj) hb₁).trans hc₁⟩
  set ψ : ℝ → ℝ := fun u => L (G.curve e u)
  have hψs : ContDiffOn ℝ ∞ ψ (Ioo a b) :=
    (hL.comp ((G.contMDiffOn_curve e).mono hd) fun u hu => (hsub hu).2).contDiffOn
  have hψd : ∀ u ∈ Ioo a b, 0 < deriv ψ u := fun u hu => by
    have hnhds : G.domain e ∈ 𝓝 u := mem_of_superset (isOpen_Ioo.mem_nhds hu) hd
    have hdiff : DifferentiableAt ℝ ψ u :=
      (hψs.contDiffAt (isOpen_Ioo.mem_nhds hu)).differentiableAt (by simp)
    obtain ⟨e₁, t₁, ht₁, hc₁, -, r, hr, hvel⟩ := h u (hmid (hsub hu).1)
    replace hvel : (G.velocity e u : E) = r • (T.velocity e' (ψ u) : E) := hvel.trans
      (congrArg (r • ·) (T.velocity_eq_of_curve_eq ht₁ (hv u hu).1 (hc₁.trans (hv u hu).2.symm)))
    have heq : (G.velocity e u : E) =
        derivWithin ψ (G.domain e) u • (T.velocity e' (ψ u) : E) :=
      mfderivWithin_curve_of_eventuallyEq
        (((T.contMDiffOn_curve e') _ (hv u hu).1).mdifferentiableWithinAt (by simp))
        hdiff.differentiableWithinAt (G.uniqueMDiffOn_domain e u (hd u hu)).uniqueDiffWithinAt
        (hd u hu) (mem_nhdsWithin_of_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds hu)
          fun x hx => ⟨(hv x hx).1, (hv x hx).2.symm⟩))
    have hne : (T.velocity e' (ψ u) : E) ≠ 0 :=
      (T.linearIndependent_band e' (hv u hu).1).ne_zero (0 : Fin 2)
    rw [← derivWithin_of_mem_nhds hnhds]
    exact (smul_left_injective ℝ hne (heq.symm.trans hvel)).symm ▸ hr
  have hψm : StrictMonoOn ψ (Ioo a b) :=
    strictMonoOn_of_deriv_pos (convex_Ioo a b) hψs.continuousOn fun u hu =>
      hψd u (interior_subset hu)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (hsc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hab))
  set ε := δ / 2 with hε
  have hεpos : 0 < ε := half_pos hδ
  have hz : ∀ z, s (ε * Real.arctan (z / ε)) ∈ Ioo a b := fun z => hball <| by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hεpos]
    have h1 : |Real.arctan (z / ε)| < 2 := lt_of_lt_of_le
      (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩)
      (by linarith [Real.pi_le_four])
    calc ε * |Real.arctan (z / ε)| < ε * 2 := mul_lt_mul_of_pos_left h1 hεpos
      _ = δ := by rw [hε]; ring
  refine ⟨e', hcol, φ ∘ squeezeLine ε,
    fun x => (isLocalDiffeomorph_squeezeLine hεpos.ne' x).comp _ _ (hloc _),
    hinj.comp fun x y hxy => ?_,
    IsOrientationPreserving.comp (fun x => hor x) (isOrientationPreserving_squeezeLine hεpos.ne')
      (fun y => (hloc y).mdifferentiableAt (by simp))
      (fun y => (isLocalDiffeomorph_squeezeLine hεpos.ne' y).mdifferentiableAt (by simp)),
    fun x => by rw [comp_apply, hK, (squeezeLine_apply ε x).1, (squeezeLine_apply ε x).2.1],
    ⟨fun z => ψ (s (ε * Real.arctan (z / ε))), fun x y hxy => hψm (hz x) (hz y) (hs ?_), ?_,
      fun z => ⟨⟨(hv _ (hz z)).1, _, (ha _).1, (hv _ (hz z)).2.symm⟩, ?_⟩⟩, fun w => ?_⟩
  · obtain ⟨x0, x1, x2⟩ := squeezeLine_apply ε x
    obtain ⟨y0, y1, y2⟩ := squeezeLine_apply ε y
    ext i
    fin_cases i
    · exact x0.symm.trans ((congrArg (fun z : E3 => z 0) hxy).trans y0)
    · exact x1.symm.trans ((congrArg (fun z : E3 => z 1) hxy).trans y1)
    · have := x2.symm.trans ((congrArg (fun z : E3 => z 2) hxy).trans y2)
      have h2 := Real.arctan_strictMono.injective (mul_left_cancel₀ hεpos.ne' this)
      exact (div_left_inj' hεpos.ne').1 h2
  · exact mul_lt_mul_of_pos_left (Real.arctan_strictMono (div_lt_div_of_pos_right hxy hεpos)) hεpos
  · exact hψs.continuousOn.comp_continuous (hsc.comp (by fun_prop)) hz
  · rw [(hv _ (hz z)).2, ← (ha _).2, comp_apply]
    refine congrArg φ ?_
    ext i; fin_cases i <;> simp [squeezeLine]
  · rw [hw, comp_apply]
    refine congrArg φ ?_
    ext i; fin_cases i <;> simp [squeezeLine]

/-- A meridian along parameters of a strand over which another graph has points with the same
colour and direction is a meridian along a strand of the other graph with that colour. -/
theorem IsMeridianLoop.exists_strand_covering {K : Set M} {e : G.Strand} {D : Set ℝ}
    (hD : D ⊆ G.domain e) (h : ∀ t ∈ D, ∃ (e' : T.Strand) (t' : ℝ), t' ∈ T.domain e' ∧
      T.curve e' t' = G.curve e t ∧ T.strandColour e' = G.strandColour e ∧
      ∃ r : ℝ, 0 < r ∧ (G.velocity e t : E) = r • T.velocity e' t')
    {γ : C(Circle, ↥Kᶜ)} (hγ : IsMeridianLoop o K (G.curve e) D γ) :
    ∃ e' : T.Strand, T.strandColour e' = G.strandColour e ∧
      IsMeridianLoop o K (T.curve e') (T.domain e') γ := by
  obtain ⟨e', hc, φ, h1, h2, h3, h4, ⟨s, hs, hsc, hsa⟩, h5⟩ :=
    hγ.exists_strand_covering_along hD h
  exact ⟨e', hc, φ, h1, h2, h3, h4, ⟨s, hs, hsc, fun z => ⟨(hsa z).1.1, (hsa z).2⟩⟩, h5⟩

/-- A meridian along a strand of a graph with cores on those of another is a meridian along a
strand of the other graph with the same colour. -/
theorem IsMeridianLoop.exists_strand_of_coresLie {K : Set M} (h : G.CoresLie T) {e : G.Strand}
    {γ : C(Circle, ↥Kᶜ)} (hγ : IsMeridianLoop o K (G.curve e) (G.domain e) γ) :
    ∃ e' : T.Strand, T.strandColour e' = G.strandColour e ∧
      IsMeridianLoop o K (T.curve e') (T.domain e') γ :=
  hγ.exists_strand_covering Subset.rfl (h e)

end Canon

end
