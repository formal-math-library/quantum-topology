import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.NormalSystem.Basic
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.StraightDisc
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.InteriorDiscArcs

/-!
# Crossing arcs in a straightened face

In a face straightened along all three sides an arc that crosses each edge along a graph over the
height lifts to an arc across the disc that is smooth inside and moves away from the circle at
both ends.

## Main result

* `Canon.IdealTriangulation.StraightDisc.exists_interiorDiscArc`
-/

noncomputable section

open Set Filter Metric Function Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

/-- A curve that, read in coordinates straightening the circle, leaves the axis with nonzero speed
moves away from the circle near that time. -/
lemma eventually_deriv_normSq_ne_zero {G : ℂ → ℝ × ℝ} {ζ : ℂ} (hG : ContDiffAt ℝ ∞ G ζ)
    (hGb : Bijective (fderiv ℝ G ζ))
    (htan : ∀ v : ℂ, (v * conj ζ).re = 0 → (fderiv ℝ G ζ v).2 = 0) {χ : ℝ → ℝ × ℝ}
    (hχ : ContDiff ℝ ∞ χ) {t₀ : ℝ} (h0 : χ t₀ = G ζ) (hd : (deriv χ t₀).2 ≠ 0) {U : Set ℝ}
    (hU : IsOpen U) {w : ℝ → ℂ} (hw : Tendsto w (𝓝[U] t₀) (𝓝 ζ))
    (hGw : ∀ᶠ t in 𝓝[U] t₀, G (w t) = χ t) :
    ∀ᶠ t in 𝓝[U] t₀, deriv (fun x => Complex.normSq (w x)) t ≠ 0 := by
  set L := ContinuousLinearEquiv.ofBijective (fderiv ℝ G ζ) (LinearMap.ker_eq_bot.2 hGb.1)
    (LinearMap.range_eq_top.2 hGb.2)
  have hGd : HasFDerivAt G (L : ℂ →L[ℝ] ℝ × ℝ) ζ := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (hG.differentiableAt (by simp)).hasFDerivAt
  set P := hG.toOpenPartialHomeomorph G hGd (by simp)
  have hPG : ∀ z, P z = G z := fun _ => rfl
  have hsrc : ζ ∈ P.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ hGd (by simp)
  have htgt : χ t₀ ∈ P.target := h0 ▸ P.map_source hsrc
  have hP0 : P.symm (χ t₀) = ζ := by rw [h0]; exact P.left_inv hsrc
  set g : ℝ → ℂ := P.symm ∘ χ
  have hg : ContDiffAt ℝ ∞ g t₀ :=
    (P.contDiffAt_symm htgt (f₀' := L) (hP0.symm ▸ hGd) (hP0.symm ▸ hG)).comp t₀ hχ.contDiffAt
  have hg0 : g t₀ = ζ := hP0
  set N : ℝ → ℝ := fun x => Complex.normSq (g x) with hN_def
  have hgd := (hg.differentiableAt (by simp)).hasDerivAt
  set v := deriv g t₀
  have hχd : HasDerivAt χ (fderiv ℝ G ζ v) t₀ := by
    refine (((hg0.symm ▸ (hG.differentiableAt (by simp)).hasFDerivAt :
      HasFDerivAt G (fderiv ℝ G ζ) (g t₀))).comp_hasDerivAt t₀ hgd).congr_of_eventuallyEq ?_
    filter_upwards [hχ.continuous.continuousAt.eventually_mem (P.open_target.mem_nhds htgt)]
      with t ht using (P.right_inv ht).symm
  have hnt : (v * conj ζ).re ≠ 0 := fun hv => hd <| by
    rw [hχd.deriv]
    exact htan v hv
  have hNd : deriv N t₀ ≠ 0 := by
    have hre : HasDerivAt (fun t => (g t).re) v.re t₀ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hgd
    have him : HasDerivAt (fun t => (g t).im) v.im t₀ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hgd
    have hn : HasDerivAt N (2 * (v * conj ζ).re) t₀ := by
      simp only [hN_def, Complex.normSq_apply]
      refine ((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_deriv ?_
      rw [hg0]
      simp [Complex.mul_re]
      ring
    rw [hn.deriv]
    exact mul_ne_zero two_ne_zero hnt
  have hN : ContDiffAt ℝ 1 N t₀ := by
    simp only [hN_def, Complex.normSq_eq_norm_sq]
    exact ((contDiff_norm_sq ℝ).contDiffAt.comp t₀ hg).of_le (by simp)
  have hne : ∀ᶠ t in 𝓝 t₀, deriv N t ≠ 0 := by
    have hc : ContinuousAt (fun t => fderiv ℝ N t 1) t₀ :=
      (hN.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
    exact (hc.eventually_ne (by rwa [fderiv_apply_one_eq_deriv])).mono fun t ht => by
      rwa [← fderiv_apply_one_eq_deriv]
  have heq : ∀ᶠ t in 𝓝[U] t₀, w t = g t := by
    filter_upwards [hGw, hw.eventually_mem (P.open_source.mem_nhds hsrc)] with t ht hts
    show w t = P.symm (χ t)
    rw [← ht]
    exact (P.left_inv hts).symm
  filter_upwards [eventually_eventually_nhdsWithin.2 heq, hne.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht htN htU
  rw [hU.nhdsWithin_eq htU] at ht
  rw [Filter.EventuallyEq.deriv_eq (f₁ := fun x => Complex.normSq (w x)) (f := N)
    (ht.mono fun x hx => congrArg Complex.normSq hx)]
  exact htN

namespace IdealTriangulation.StraightDisc

open PlaneCurves

variable {S : MarkedSurface} {T : IdealTriangulation S} {f : Fin T.numFaces}
  (D : T.StraightDisc f) (E : ∀ m, T.EdgeChart (T.side f m))
  (hband : ∀ m s ζ, ‖ζ‖ = 1 → D.toFun ζ = ((E m).halfBand (f, m) rfl).lift (s, 0) →
    ∃ G : ℂ → ℝ × ℝ, (∀ᶠ w in 𝓝 ζ, ContDiffAt ℝ ∞ G w) ∧ G ζ = (s, 0) ∧
      Bijective (fderiv ℝ G ζ) ∧ ∀ᶠ w in 𝓝[closedBall 0 1] ζ,
        0 ≤ (G w).2 ∧ ((E m).halfBand (f, m) rfl).lift (G w) = D.toFun w)
  {X : Set S.punctured}
  (hgraph : ∀ m (x : ℝ), (E m).toFun (x, 0) ∈ X → ∃ (g : ℝ → ℝ) (W : Set ℝ), IsOpen W ∧
    (0 : ℝ) ∈ W ∧ ContDiffOn ℝ ∞ g W ∧ g 0 = x ∧
    ∀ᶠ z in 𝓝[univ ×ˢ (E m).heights] (x, 0), ((E m).toFun z ∈ X ↔ z.1 = g z.2))
  {γ : ℝ → S.punctured} (hγ : T.IsCrossingArc f γ) (hγX : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ X)
include hband hgraph hγ hγX

/-- The lift of a crossing arc to the disc comes to the point over its end on the circle and moves
away from the circle near there. -/
lemma exists_end_of_crossingArc {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {k : Fin 3}
    (hk : (γ t₀ : S.carrier) ∈ (T.edge (T.side f k)).inner)
    (hsec : ∀ᶠ t in 𝓝[Ioo 0 1] t₀, (γ t : S.carrier) ∈ T.face f '' stdTriangleSector k) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ D.toFun ζ ∈ stdTriangleSide k ∧ D.disc ζ = γ t₀ ∧
      Tendsto (fun t => invFunOn D.disc (ball 0 1) (γ t)) (𝓝[Ioo 0 1] t₀) (𝓝 ζ) ∧
      ∀ᶠ t in 𝓝[Ioo 0 1] t₀,
        deriv (fun x => Complex.normSq (invFunOn D.disc (ball 0 1) (γ x))) t ≠ 0 := by
  set B := (E k).halfBand (f, k) rfl
  set σ := (E k).sign (f, k)
  have hσ : σ = 1 ∨ σ = -1 := (E k).sign_eq (f, k)
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  obtain ⟨s, hs⟩ := (E k).exists_axis hk
  have hB0 : B.toFun (σ * s, 0) = γ t₀ := by
    rw [(E k).halfBand_eq (f, k) rfl (σ * s, 0) le_rfl, Prod.smul_mk, smul_eq_mul, smul_zero,
      ← mul_assoc, hσ2, one_mul, hs]
  -- the point of the circle over the end
  obtain ⟨ζ, hζ, hζl⟩ := D.image_closedBall.superset
    (stdTriangleSide_subset k (B.lift_mem_side (σ * s)))
  have hζk : D.toFun ζ ∈ stdTriangleSide k := hζl ▸ B.lift_mem_side (σ * s)
  have hζ1 : ‖ζ‖ = 1 := D.norm_eq_one hζ hζk
  obtain ⟨G, hGev, hGζ, hGb, hev⟩ := hband k (σ * s) ζ hζ1 hζl
  -- the coordinates of the arc, continued past the end
  set c : ℝ → ℝ × ℝ := fun t => (E k).coord (γ t)
  have hc : ∀ᶠ t in 𝓝[Icc 0 1] t₀, (E k).toFun (c t) = γ t ∧ c t ∈ univ ×ˢ (E k).heights := by
    have h := ((E k).eventually_nhds_iff (P := fun y => (E k).toFun ((E k).coord y) = y ∧
        (E k).coord y ∈ univ ×ˢ (E k).heights) ((E k).axis_mem s)).2 <|
      eventually_nhdsWithin_of_forall fun w hw => by
        rw [(E k).coord_toFun hw]
        exact ⟨rfl, hw⟩
    rw [hs] at h
    exact (hγ.contMDiffOn.continuousOn t₀ ht₀).tendsto.eventually h
  obtain ⟨η, hη, hηc⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall _).eventually_iff.1 hc
  set a := max 0 (t₀ - η)
  set b := min 1 (t₀ + η)
  have hab : a < b := max_lt (lt_min zero_lt_one (by linarith [ht₀.1]))
    (lt_min (by linarith [ht₀.2]) (by linarith))
  have hJ : Icc a b = closedBall t₀ η ∩ Icc 0 1 := by
    rw [Real.closedBall_eq_Icc, Icc_inter_Icc, max_comm (t₀ - η), min_comm (t₀ + η)]
  have ht₀J : t₀ ∈ Icc a b := hJ ▸ ⟨mem_closedBall_self hη.le, ht₀⟩
  have hcJ : ∀ t ∈ Icc a b, (E k).toFun (c t) = γ t ∧ c t ∈ univ ×ˢ (E k).heights :=
    fun t ht => hηc (hJ ▸ ht)
  have hcs : ContDiffOn ℝ ∞ c (Icc a b) := fun t ht => by
    obtain ⟨htc, htd⟩ := hcJ t ht
    have h := (E k).contMDiffAt_coord _ htd
    rw [htc] at h
    exact contMDiffWithinAt_iff_contDiffWithinAt.1
      (h.comp_contMDiffWithinAt t ((hγ.contMDiffOn t (hJ.subset ht).2).mono
        fun u hu => (hJ.subset hu).2))
  obtain ⟨q, hq, hqc⟩ := exists_contDiff_eqOn_Icc hab hcs
  have hnhds : 𝓝[Icc a b] t₀ = 𝓝[Icc 0 1] t₀ := by
    rw [hJ, inter_comm,
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds t₀ hη))]
  have hq0 : q t₀ = (s, 0) :=
    (hqc ht₀J).trans ((congrArg (E k).coord hs.symm).trans ((E k).coord_toFun ((E k).axis_mem s)))
  have hqd : HasDerivWithinAt c (deriv q t₀) (Icc 0 1) t₀ := by
    rw [HasDerivWithinAt, ← hnhds]
    exact (hq.differentiable (by simp) t₀).hasDerivAt.hasDerivWithinAt.congr
      (fun t ht => (hqc ht).symm) (hqc ht₀J).symm
  -- it leaves the axis with nonzero speed, being on a graph
  obtain ⟨g, W, hW, hW0, hg, -, hgev⟩ := hgraph k s (hs.symm ▸ hγX t₀ ht₀)
  have hne : (deriv q t₀).2 ≠ 0 := by
    intro h2
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t₀ := uniqueDiffOn_Icc zero_lt_one t₀ ht₀
    have hq1 : derivWithin ((E k).coord ∘ γ) (Icc 0 1) t₀ ≠ 0 :=
      (E k).derivWithin_coord_ne_zero ((E k).axis_mem s) hs.symm hu
        ((hγ.contMDiffOn t₀ ht₀).mdifferentiableWithinAt (by simp)) (hγ.velocity_ne t₀ ht₀)
    rw [show derivWithin ((E k).coord ∘ γ) (Icc 0 1) t₀ = deriv q t₀ from
      hqd.derivWithin hu] at hq1
    refine hq1 (Prod.ext ?_ h2)
    have hc0 : c t₀ = (s, 0) := (hqc ht₀J).symm.trans hq0
    have hgd : HasDerivAt g (deriv g 0) 0 :=
      (((hg 0 hW0).contDiffAt (hW.mem_nhds hW0)).differentiableAt (by simp)).hasDerivAt
    have h1 : HasDerivWithinAt (fun t => (c t).1) (deriv q t₀).1 (Icc 0 1) t₀ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t₀ hqd
    have h2' : HasDerivWithinAt (fun t => g (c t).2) (deriv g 0 * (deriv q t₀).2) (Icc 0 1) t₀ :=
      hgd.comp_hasDerivWithinAt_of_eq t₀
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t₀ hqd)
        (by rw [hc0])
    have hon : ∀ᶠ t in 𝓝[Icc 0 1] t₀, (c t).1 = g (c t).2 := by
      have ht : Tendsto c (𝓝[Icc 0 1] t₀) (𝓝[univ ×ˢ (E k).heights] (s, 0)) :=
        tendsto_nhdsWithin_iff.2 ⟨hc0 ▸ hqd.continuousWithinAt.tendsto,
          hc.mono fun t h => h.2⟩
      filter_upwards [ht.eventually hgev, hc, self_mem_nhdsWithin] with t htg htc htI
      exact htg.1 (htc.1.symm ▸ hγX t htI)
    have hon0 : (c t₀).1 = g (c t₀).2 := hon.self_of_nhdsWithin ht₀
    rw [hu.eq_deriv _ h1 (h2'.congr_of_eventuallyEq hon hon0), h2, mul_zero]
    rfl
  -- read in the band the lift is the coordinate curve
  set χ : ℝ → ℝ × ℝ := fun t => σ • q t
  have hχ : ContDiff ℝ ∞ χ := hq.const_smul σ
  have hχ0 : χ t₀ = (σ * s, 0) := by simp [χ, hq0]
  set l := 𝓝[Ioo (0 : ℝ) 1] t₀
  set w : ℝ → ℂ := fun t => invFunOn D.disc (ball 0 1) (γ t)
  have hkey : ∀ᶠ t in l, 0 < (χ t).2 ∧ w t ∈ ball (0 : ℂ) 1 ∧ D.toFun (w t) = B.lift (χ t) := by
    have hJl : ∀ᶠ t in l, t ∈ Icc a b :=
      nhdsWithin_mono t₀ Ioo_subset_Icc_self (hnhds ▸ self_mem_nhdsWithin)
    filter_upwards [hsec, hJl] with t ht htJ
    obtain ⟨htc, htd⟩ := hcJ t htJ
    have hpos : 0 < σ * (c t).2 := ((E k).side_of_mem_sector (q := (f, k)) htd (htc.symm ▸ ht)).2
    have hχt : χ t = σ • c t := congrArg (σ • ·) (hqc htJ)
    have hpos' : 0 < (χ t).2 := by rwa [hχt]
    have hBt : B.toFun (χ t) = γ t := by
      rw [(E k).halfBand_eq (f, k) rfl (χ t) hpos'.le, hχt, smul_smul, hσ2, one_smul, htc]
    obtain ⟨v, hv, hvl⟩ := D.image_ball.superset (B.lift_mem_sector hpos').1
    have hwv : w t = v := by
      show invFunOn D.disc (ball 0 1) (γ t) = v
      rw [show (γ t : S.carrier) = D.disc v from
        hBt.symm.trans ((B.face_lift hpos'.le).symm.trans (congrArg (T.face f) hvl.symm))]
      exact D.injOn_disc.leftInvOn_invFunOn hv
    exact ⟨hpos', hwv.symm ▸ hv, hwv.symm ▸ hvl⟩
  have hlift : Tendsto (fun t => D.toFun (w t)) l (𝓝 (D.toFun ζ)) := by
    refine Tendsto.congr' (hkey.mono fun t ht => ht.2.2.symm) ?_
    rw [hζl, ← hχ0]
    exact ((B.continuousOn_lift (χ t₀) (by rw [hχ0]; exact le_refl (0 : ℝ))).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hχ.continuous.continuousWithinAt.tendsto,
        hkey.mono fun t ht => ht.1.le⟩))
  have hwt : Tendsto w l (𝓝 ζ) := by
    set F : ℂ → ℂ := fun x => planeToComplex (D.toFun x)
    have hFi : InjOn F (closedBall 0 1) := planeToComplex.injective.comp_injOn D.injOn
    have hinv := continuousOn_invFunOn_of_isCompact (isCompact_closedBall (0 : ℂ) 1)
      (planeToComplex.continuous.comp_continuousOn D.continuousOn) hFi
    have hF : Tendsto (fun t => F (w t)) l (𝓝[F '' closedBall 0 1] (F ζ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(planeToComplex.continuous.tendsto _).comp hlift,
        hkey.mono fun t ht => mem_image_of_mem F (ball_subset_closedBall ht.2.1)⟩
    refine (hFi.leftInvOn_invFunOn hζ ▸ (hinv (F ζ) ⟨ζ, hζ, rfl⟩).tendsto.comp hF).congr' ?_
    exact hkey.mono fun t ht => hFi.leftInvOn_invFunOn (ball_subset_closedBall ht.2.1)
  refine ⟨ζ, hζ1, hζk, ?_, hwt, ?_⟩
  · show T.face f (D.toFun ζ) = γ t₀
    rw [hζl, B.face_lift (z := (σ * s, 0)) le_rfl, hB0]
  · refine eventually_deriv_normSq_ne_zero hGev.self_of_nhds hGb
      (fun v hv => D.snd_fderiv_eq_zero B hζ1 (hGev.self_of_nhds.differentiableAt (by simp)) hev hv)
      hχ (hχ0.trans hGζ.symm) ?_ isOpen_Ioo hwt ?_
    · rw [show deriv χ t₀ = σ • deriv q t₀ from
        ((hq.differentiable (by simp) t₀).hasDerivAt.const_smul σ).deriv]
      exact mul_ne_zero (by rcases hσ with h | h <;> simp [h]) hne
    · have hw' : Tendsto w l (𝓝[closedBall 0 1] ζ) :=
        tendsto_nhdsWithin_iff.2 ⟨hwt, hkey.mono fun t ht => ball_subset_closedBall ht.2.1⟩
      filter_upwards [hw'.eventually hev, hkey] with t hG ht
      exact B.injOn_lift hG.1 ht.1.le (hG.2.trans ht.2.2)

/-- A crossing arc along graphs at its ends lifts to an arc across the disc, smooth inside and
moving away from the circle at both ends, between two different sides. -/
theorem exists_interiorDiscArc :
    ∃ u : ℝ → ℂ, IsInteriorSmoothDiscArc u ∧
      (∃ k l, k ≠ l ∧ D.toFun (u 0) ∈ stdTriangleSide k ∧ D.toFun (u 1) ∈ stdTriangleSide l) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, D.disc (u t) = γ t := by
  obtain ⟨k, l, hkl, hk, hl, hks, hls⟩ := hγ.exists_sides
  obtain ⟨ζ₀, hζ₀, hζ₀k, hd₀, ht₀, hn₀⟩ := D.exists_end_of_crossingArc E hband hgraph hγ hγX
    (left_mem_Icc.2 zero_le_one) hk (by rwa [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one])
  obtain ⟨ζ₁, hζ₁, hζ₁l, hd₁, ht₁, hn₁⟩ := D.exists_end_of_crossingArc E hband hgraph hγ hγX
    (right_mem_Icc.2 zero_le_one) hl (by rwa [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one])
  set w : ℝ → ℂ := fun t => invFunOn D.disc (ball 0 1) (γ t)
  set u : ℝ → ℂ := fun t => if t = 0 then ζ₀ else if t = 1 then ζ₁ else w t
  have hu0 : u 0 = ζ₀ := if_pos rfl
  have hu1 : u 1 = ζ₁ := (if_neg one_ne_zero).trans (if_pos rfl)
  have huw : ∀ t ∈ Ioo (0 : ℝ) 1, u t = w t := fun t ht => by
    simp only [u, if_neg ht.1.ne', if_neg ht.2.ne]
  have hev : ∀ t ∈ Ioo (0 : ℝ) 1, u =ᶠ[𝓝 t] w := fun t ht =>
    eventually_of_mem (isOpen_Ioo.mem_nhds ht) huw
  have hex : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ ball (0 : ℂ) 1, D.disc v = γ t := fun t ht => by
    obtain ⟨y, hy, hye⟩ := hγ.mapsTo t ht
    obtain ⟨v, hv, rfl⟩ := D.image_ball.superset hy
    exact ⟨v, hv, hye⟩
  have hball : ∀ t ∈ Ioo (0 : ℝ) 1, u t ∈ ball (0 : ℂ) 1 ∧ D.disc (u t) = γ t := fun t ht => by
    rw [huw t ht]
    exact ⟨invFunOn_mem (hex t ht), invFunOn_eq (hex t ht)⟩
  have hmid : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ u t ∧ deriv u t ≠ 0 := fun t ht => by
    have hI : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hγt : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ γ t := hγ.contMDiffOn.contMDiffAt hI
    have hv : curveVelocity (𝓡∂ 2) (fun x => (γ x : S.carrier)) t ≠ 0 := fun h0 => by
      refine hγ.velocity_ne t (Ioo_subset_Icc_self ht) ?_
      rw [curveVelocity, show (fun x => (γ x : S.carrier)) = Subtype.val ∘ γ from rfl,
        mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
          (hγt.mdifferentiableAt (by simp)), mfderiv_subtypeVal_opens] at h0
      rw [mfderivWithin_of_mem_nhds hI]
      exact h0
    obtain ⟨h1, h2⟩ := D.contDiffAt_of_disc (γ := fun x => (γ x : S.carrier)) (u := u)
      (contMDiff_subtype_val.contMDiffAt.comp t hγt)
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => (hball s hs).1)
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => (hball s hs).2)
    exact ⟨h1, h2 hv⟩
  have hdisc : ∀ t ∈ Icc (0 : ℝ) 1, D.disc (u t) = γ t := fun t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    exacts [hu0.symm ▸ hd₀, hu1.symm ▸ hd₁, (hball t h).2]
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (0 : ℝ) 1 ↔ ‖u t‖ < 1 := fun t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · simp [hu0, hζ₀]
    · simp [hu1, hζ₁]
    · exact iff_of_true h (mem_ball_zero_iff.1 (hball t h).1)
  refine ⟨u, ⟨⟨fun t ht => ?_, fun a ha b hb hab => ?_, by rw [hu0, hζ₀], by rw [hu1, hζ₁],
    fun t ht => (hball t ht).1⟩, fun t ht => (hmid t ht).1.contDiffWithinAt,
    fun t ht => (hmid t ht).2, fun t₀ h => ?_⟩,
    ⟨k, l, hkl, hu0.symm ▸ hζ₀k, hu1.symm ▸ hζ₁l⟩, hdisc⟩
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · refine ((continuousWithinAt_Ioi_iff_Ici (f := u)).1 ?_).mono Icc_subset_Ici_self
      rw [ContinuousWithinAt, hu0, ← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
      exact ht₀.congr' (eventually_nhdsWithin_of_forall fun s hs => (huw s hs).symm)
    · refine ((continuousWithinAt_Iio_iff_Iic (f := u)).1 ?_).mono Icc_subset_Iic_self
      rw [ContinuousWithinAt, hu1, ← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
      exact ht₁.congr' (eventually_nhdsWithin_of_forall fun s hs => (huw s hs).symm)
    · exact (hmid t h).1.continuousAt.continuousWithinAt
  · have hside : ∀ {x : ℂ}, D.toFun x ∈ stdTriangleSide k → D.toFun x ∈ stdTriangleSide l →
        False := fun h1 h2 => (disjoint_stdTriangleSide hkl).notMem_of_mem_left h1 h2
    have hIoo : a ∈ Ioo (0 : ℝ) 1 ↔ b ∈ Ioo (0 : ℝ) 1 := by rw [hnorm a ha, hnorm b hb, hab]
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ha with rfl | rfl | h
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hb with rfl | rfl | h'
      · rfl
      · exact (hside (hu0.symm ▸ hζ₀k) (hab.symm ▸ hu1.symm ▸ hζ₁l)).elim
      · exact absurd (hIoo.2 h') (by simp)
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hb with rfl | rfl | h'
      · exact (hside (hu0.symm ▸ hζ₀k) (hab ▸ hu1.symm ▸ hζ₁l)).elim
      · rfl
      · exact absurd (hIoo.2 h') (by simp)
    · refine hγ.injOn h (hIoo.1 h) (Subtype.ext ?_)
      rw [← (hball a h).2, ← (hball b (hIoo.1 h)).2, hab]
  · have hn : ∀ {t₀ : ℝ}, (∀ᶠ t in 𝓝[Ioo 0 1] t₀,
        deriv (fun x => Complex.normSq (w x)) t ≠ 0) →
        ∀ᶠ t in 𝓝[Ioo 0 1] t₀, deriv (fun x => Complex.normSq (u x)) t ≠ 0 := fun h' => by
      filter_upwards [h', self_mem_nhdsWithin] with t ht htI
      rwa [Filter.EventuallyEq.deriv_eq (f₁ := fun x => Complex.normSq (u x))
        (f := fun x => Complex.normSq (w x))
        ((hev t htI).mono fun x hx => congrArg Complex.normSq hx)]
    rcases h with rfl | rfl
    exacts [hn hn₀, hn hn₁]

end IdealTriangulation.StraightDisc

end Canon

end
