/-
A smooth triangulation of a punctured surface has cusp discs.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Lemmas.Skein.RogerYang.Poisson.CuspDiscs
import Canon.Lemmas.Surface.FlatComparison.Diffeomorph
import Canon.Lemmas.Surface.IdealRealization.CuspLimit
import Canon.Lemmas.Surface.IdealRealization.Separated
import Canon.Lemmas.Surface.IdealTriangulation.CongrDiffeomorph
import Canon.Lemmas.Surface.TypeCompact
import Canon.Manifold.Orientation.ModelChange
import Canon.Surface.Punctured

/-!
# Existence of cusp discs

A smoothly triangulated punctured surface is, face by face, the glued space of its triangles with
the affine smooth structure.  In this glued space every cusp carries the flat chart which opens
the cone round it up to a disc; the inverse of this chart, extended by the puncture, is a cusp
disc.

## Main statements

* `Skein.RogerYang.Poisson.exists_isCuspDiscs`.
* `Skein.RogerYang.Poisson.exists_diffeomorph_opens`: the comparison with the glued space, and
  every side is glued.
-/

open Complex Function Topology Set Metric Filter Surface Surface.IdealRealization
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RogerYang.Poisson

/-- The model chart of a cusp at the real number one quarter. -/
private theorem cuspModel_quarter {m : ℕ} (j : ℕ) :
    cuspModel m j (1 / 4) = exp (((2 * Real.pi * j / m : ℝ) : ℂ) * I) * (1 / 4) := by
  have h := cuspModel_polar m j (r := 1 / 4) (θ := 0) (by norm_num) le_rfl
    (by linarith [Real.pi_pos])
  simpa using h

open Classical in
/-- The point of a corner at the radius `r / 4` and the angle `θ π / 3`. -/
private def sectorPoint (i : Fin 3) (q : ℝ × ℝ) : idealTriangle :=
  if h : cornerPoint i (((q.1 / 4 : ℝ) : ℂ) * exp (((Real.pi * q.2 / 3 : ℝ) : ℂ) * I)) ∈
      idealTriangle then ⟨_, h⟩ else centre

private theorem sectorPoint_spec (i : Fin 3) {r θ : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (sectorPoint i (r, θ) : Fin 3 → ℝ) =
        cornerPoint i (((r / 4 : ℝ) : ℂ) * exp (((Real.pi * θ / 3 : ℝ) : ℂ) * I)) ∧
      cornerCoord i (sectorPoint i (r, θ) : Fin 3 → ℝ) =
        ((r / 4 : ℝ) : ℂ) * exp (((Real.pi * θ / 3 : ℝ) : ℂ) * I) := by
  obtain ⟨hr0, hr1⟩ := hr
  have h0 : 0 ≤ Real.pi * θ / 3 := by have := hθ.1; positivity
  have h1 : Real.pi * θ / 3 ≤ Real.pi / 3 := by nlinarith [Real.pi_pos, hθ.2]
  have hn : ‖((r / 4 : ℝ) : ℂ) * exp (((Real.pi * θ / 3 : ℝ) : ℂ) * I)‖ = r / 4 := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have harg : arg (((r / 4 : ℝ) : ℂ) * exp (((Real.pi * θ / 3 : ℝ) : ℂ) * I)) =
      Real.pi * θ / 3 := by
    rw [Complex.exp_mul_I]
    exact arg_mul_cos_add_sin_mul_I (by positivity)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmem := cornerPoint_mem_idealTriangle i
    (u := ((r / 4 : ℝ) : ℂ) * exp (((Real.pi * θ / 3 : ℝ) : ℂ) * I))
    (norm_pos_iff.1 (by rw [hn]; positivity)) (by rw [harg]; exact h0) (by rw [harg]; exact h1)
    (by rw [hn]; linarith)
  rw [sectorPoint, dif_pos hmem]
  exact ⟨rfl, cornerCoord_cornerPoint _ _⟩

private theorem continuousOn_sectorPoint (i : Fin 3) :
    ContinuousOn (sectorPoint i) (Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have h : ContinuousOn (fun q : ℝ × ℝ =>
      cornerPoint i (((q.1 / 4 : ℝ) : ℂ) * exp (((Real.pi * q.2 / 3 : ℝ) : ℂ) * I)))
      (Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    refine (continuous_pi fun j => ?_).continuousOn
    unfold cornerPoint
    split_ifs <;> fun_prop
  exact IsEmbedding.subtypeVal.continuousOn_iff.2
    (h.congr fun q hq => (sectorPoint_spec i hq.1 hq.2).1)

/-- The successor of a corner of a triangulation without boundary sides is the permutation of
the corners of its glued space. -/
theorem cornerSucc_eq {S F E : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S F E) (hb : ∀ f k, ¬ IsBoundarySide T.side f k) :
    Teichmuller.cornerSucc T = ⇑(cornerPerm T.sideLeTwo hb) := by
  funext p
  obtain ⟨h1, h2⟩ := partner_spec (hb p.1 (p.2 + 2))
  have hex : ∃ q, CornerGlued T.side q p := ⟨partner T.side p.1 (p.2 + 2), h1, h2⟩
  rw [Teichmuller.cornerSucc, dif_pos hex, cornerPerm_apply]
  exact eq_partner T.sideLeTwo hex.choose_spec.1 hex.choose_spec.2

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {U : TopologicalSpace.Opens Sbar} {F E : Type*}
  {T : Surface.IdealTriangulation U F E}

/-- A smoothly triangulated open set of a surface is the glued space of its triangles, face by
face, and in it every side is glued to another. -/
theorem exists_diffeomorph_opens [hs : Fact (SideLeTwo T.side)]
    {oU : Manifold.Orientation (𝓡 2) U} (hT : T.IsSmooth (𝓡 2) oU) :
    ∃ Θ : IdealRealization T.side ≃ₘ^∞⟮𝓡∂ 2, 𝓡 2⟯ U,
      (orientation (side := T.side)).Preserves oU Θ ∧
      (∀ f k, ¬ IsBoundarySide T.side f k) ∧ ∃ κ : F → idealTriangle ≃ₜ idealTriangle,
        (∀ f x, Θ (mk T.side f x) = T.faceMap f (κ f x)) ∧
        ∀ f (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 → κ f x = x := by
  let d := Manifold.OverHalfSpace.diffeomorph 2 U ∞
  set oW := Manifold.OverHalfSpace.orientation 2 oU
  have hT₁ : (T.congr d.toHomeomorph).IsSmooth (𝓡∂ 2) oW :=
    hT.congr_diffeomorph_of_finrank_eq (by simp) d (Manifold.ModelChange.preserves_equiv _ _ oU)
  have : Fact (SideLeTwo (T.congr d.toHomeomorph).side) := hs
  obtain ⟨Θ₁, hΘo, hΘκ⟩ := hT₁.exists_diffeomorph_idealRealization_faceMap
  choose κ hκ hκfix using hΘκ
  let Θ : IdealRealization T.side ≃ₘ^∞⟮𝓡∂ 2, 𝓡 2⟯ U := Θ₁.trans d.symm
  have hΘ : ∀ f x, Θ (mk T.side f x) = T.faceMap f (κ f x) := fun f x => by
    change d.symm (Θ₁ (mk T.side f x)) = _
    rw [show Θ₁ (mk T.side f x) = d (T.faceMap f (κ f x)) from hκ f x, d.symm_apply_apply]
  have hΘU : (orientation (side := T.side)).Preserves oU Θ := fun z =>
    ((Manifold.ModelChange.preserves_equiv_symm _ _ oU) (Θ₁ z)).comp (hΘo z)
      (d.symm.mdifferentiable (by simp) _) (Θ₁.mdifferentiable (by simp) _)
  have hb : ∀ f k, ¬ IsBoundarySide T.side f k := by
    refine not_isBoundarySide_of_boundary_eq_empty (eq_empty_of_forall_notMem fun z hz => ?_)
    refine ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint z).1 hz ?_
    rw [← Θ.symm_apply_apply z]
    exact (Θ.symm.mdifferentiable (by simp) (Θ z)).isInteriorPoint_of_surjective_mfderiv
      ((Θ.symm.isLocalDiffeomorph (Θ z)).mfderivToContinuousLinearEquiv
        (by simp)).surjective BoundarylessManifold.isInteriorPoint
  exact ⟨Θ, hΘU, hb, κ, hΘ, hκfix⟩

/-- **A smooth ideal triangulation of a punctured surface has cusp discs.** -/
theorem exists_isCuspDiscs [T2Space Sbar] [Finite F] (o : Manifold.Orientation (𝓡 2) Sbar)
    {g n : ℕ} (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n)
    (oU : Manifold.Orientation (𝓡 2) U) (hoU : oU.Preserves o Subtype.val)
    (T : Surface.IdealTriangulation U F E) (hT : T.IsSmooth (𝓡 2) oU) :
    ∃ D ξ, IsCuspDiscs o T D ξ := by
  rcases isEmpty_or_nonempty F with hF | hF
  · exact ⟨fun p => isEmptyElim p.1, fun p => isEmptyElim p.1,
      { centre_notMem := fun p => isEmptyElim p.1
        mem := fun p => isEmptyElim p.1
        continuousOn := fun p => isEmptyElim p.1
        injOn := fun p => isEmptyElim p.1
        contMDiffOn := fun p => isEmptyElim p.1
        injective_mfderiv := fun p => isEmptyElim p.1
        positive := fun p => isEmptyElim p.1
        turn := fun p => isEmptyElim p.1
        disjoint := fun p => isEmptyElim p.1
        continuousOn_sector := fun p => isEmptyElim p.1
        apply_sector := fun p => isEmptyElim p.1
        sector_start := fun p => isEmptyElim p.1
        sector_end := fun p => isEmptyElim p.1 }⟩
  have hs : Fact (SideLeTwo T.side) := ⟨T.sideLeTwo⟩
  obtain ⟨Θ, hΘU, hb, κ, hΘ, hκfix⟩ := exists_diffeomorph_opens hT
  have : Nonempty (IdealRealization T.side) := ⟨mk T.side (Classical.arbitrary F) centre⟩
  have : CompactSpace Sbar := hU.1.compactSpace
  -- the glued space in the closed surface
  let ι : IdealRealization T.side → Sbar := fun z => (Θ z : Sbar)
  have hι : IsOpenEmbedding ι := U.isOpenEmbedding'.comp Θ.toHomeomorph.isOpenEmbedding
  have hrange : range ι = range (Subtype.val : U → Sbar) :=
    Θ.toEquiv.surjective.range_comp Subtype.val
  have hfin : (range ι)ᶜ.Finite := by rw [hrange]; exact hU.2.2.1
  have hιsm : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ ι := contMDiff_subtype_val.comp Θ.contMDiff
  have hιo : (orientation (side := T.side)).Preserves o ι := fun z =>
    (hoU (Θ z)).comp (hΘU z) (contMDiff_subtype_val.mdifferentiable
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) _) (Θ.mdifferentiable (by simp) _)
  -- centres and turns
  set σ := cornerPerm hs.out hb with hσ
  have hsucc : Teichmuller.cornerSucc T = ⇑σ := cornerSucc_eq T hb
  set G := invFunOn (cuspMapC hs.out hb) (cuspDomain T.side) with hG
  let a : F × Fin 3 → ℂ := fun p => cuspCentre (CuspCycle.label σ p)
  let c : F × Fin 3 → ℂ := fun p =>
    cuspModel (CuspCycle.per σ p) (CuspCycle.idx σ p) (1 / 4)
  have hcn : ∀ p, ‖c p‖ = 1 / 4 := fun p => by rw [norm_cuspModel]; norm_num
  have hc0 : ∀ p, c p ≠ 0 := fun p => norm_pos_iff.1 (by rw [hcn]; norm_num)
  choose v hv hlim using exists_tendsto_invFunOn_cuspMapC hb hι hfin
  let D : F × Fin 3 → ℂ → Sbar := fun p z => if z = 0 then v p else ι (G (a p + c p * z))
  have hD0 : ∀ p, D p 0 = v p := fun p => if_pos rfl
  have hD : ∀ p {z : ℂ}, z ≠ 0 → D p z = ι (G (a p + c p * z)) := fun p z hz => if_neg hz
  have hinv : ∀ p {z : ℂ}, z ≠ 0 → ‖z‖ < 1 → G (a p + c p * z) ∈ cuspDomain T.side ∧
      cuspMapC hs.out hb (G (a p + c p * z)) = a p + c p * z := fun p z hz hz1 =>
    exists_invFunOn_cuspMapC hb p (fun h => mul_ne_zero (hc0 p) hz (add_eq_left.1 h))
      (by rw [add_sub_cancel_left, norm_mul, hcn]; linarith)
  have hsep : ∀ p q {z z' : ℂ}, ‖z‖ < 1 → ‖z'‖ < 1 → a p + c p * z = a q + c q * z' →
      CuspCycle.label σ p = CuspCycle.label σ q := fun p q z z' hz hz' h => by
    by_contra hl
    have h3 := three_le_norm_cuspCentre_sub hl
    rw [show cuspCentre (CuspCycle.label σ p) - cuspCentre (CuspCycle.label σ q) =
      c q * z' - c p * z by linear_combination h] at h3
    have h4 := norm_sub_le (c q * z') (c p * z)
    rw [norm_mul, norm_mul, hcn, hcn] at h4
    linarith
  have hlimeq : ∀ p q, CuspCycle.label σ p = CuspCycle.label σ q → v p = v q := fun p q h => by
    have h1 := hlim p
    rw [h] at h1
    exact tendsto_nhds_unique h1 (hlim q)
  have hmem : ∀ p {z : ℂ}, z ≠ 0 → D p z ∈ U := fun p z hz => by
    rw [hD p hz]
    exact (Θ _).2
  -- smoothness and sign off the centre
  have hsm : ∀ p, ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (D p) z ∧
        (Manifold.Orientation.euclidean 2).PreservesAt o (D p ∘ planeC) (planeC.symm z) := by
    intro p z hz hz0
    have hu : planeC.symm z ≠ 0 := fun h => hz0 (by simpa using congrArg planeC h)
    obtain ⟨hl, hlo⟩ := isLocalDiffeomorphAt_invFunOn_cuspMapC hb p (hcn p) hu
      (by change ‖planeC (planeC.symm z)‖ < 1
          rw [planeC.apply_symm_apply]; exact mem_ball_zero_iff.1 hz)
    have hev : ι ∘ (fun u => G (a p + c p * Complex.orthonormalBasisOneI.repr.symm u))
        =ᶠ[𝓝 (planeC.symm z)] D p ∘ planeC := by
      filter_upwards [isOpen_ne.mem_nhds hu] with u hu'
      exact (hD p fun h => hu' (planeC.injective (h.trans (map_zero planeC).symm))).symm
    have hpre := ((hιo _).comp hlo (hιsm.mdifferentiable (by simp) _)
      (hl.contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev
    have hcm : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (D p ∘ planeC) (planeC.symm z) :=
      (hιsm.contMDiffAt.comp _ hl.contMDiffAt).congr_of_eventuallyEq hev.symm
    refine ⟨?_, hpre⟩
    have h := hcm.comp z planeC.symm.contDiff.contMDiff.contMDiffAt
    rwa [show (D p ∘ planeC) ∘ planeC.symm = D p from
      funext fun y => congrArg (D p) (planeC.apply_symm_apply y)] at h
  refine ⟨D, fun p q => κ p.1 (sectorPoint p.2 q), ⟨fun p => ?_, fun p z _ hz => hmem p hz,
    fun p => ?_, fun p => ?_, fun p z hz => (hsm p z hz.1 hz.2).1.contMDiffWithinAt,
    fun p z hz hz0 => ?_, fun p z hz hz0 => (hsm p z hz hz0).2, fun p z _ => ?_,
    fun p q hpq => ?_, fun p => ?_, fun p r hr θ hθ => ?_, fun p r hr => ?_, fun p r hr => ?_⟩⟩
  · rw [hD0]
    exact fun h => hv p (hrange.symm ▸ ⟨⟨v p, h⟩, rfl⟩)
  · -- continuity
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hz0 : z = 0
    · subst hz0
      rw [continuousAt_iff_punctured_nhds, hD0]
      have h1 : Tendsto (fun z => a p + c p * z) (𝓝[≠] 0) (𝓝[≠] a p) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · refine (Continuous.tendsto' (by fun_prop) _ _ ?_).mono_left nhdsWithin_le_nhds
          simp
        · filter_upwards [self_mem_nhdsWithin] with y hy h
          exact mul_ne_zero (hc0 p) hy (add_eq_left.1 h)
      refine ((hlim p).comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hD p hy).symm
    · exact (hsm p z hz hz0).1.continuousAt
  · -- injectivity
    intro z hz z' hz' h
    by_cases hz0 : z = 0 <;> by_cases hz0' : z' = 0
    · rw [hz0, hz0']
    · rw [hz0, hD0] at h
      exact absurd (hrange.symm ▸ ⟨⟨v p, h ▸ hmem p hz0'⟩, rfl⟩) (hv p)
    · rw [hz0', hD0] at h
      exact absurd (hrange.symm ▸ ⟨⟨v p, h ▸ hmem p hz0⟩, rfl⟩) (hv p)
    · rw [hD p hz0, hD p hz0'] at h
      have h' := congrArg (cuspMapC hs.out hb) (hι.injective h)
      rw [(hinv p hz0 (mem_ball_zero_iff.1 hz)).2, (hinv p hz0' (mem_ball_zero_iff.1 hz')).2] at h'
      exact mul_left_cancel₀ (hc0 p) (add_left_cancel h')
  · -- injectivity of the differential
    obtain ⟨h1, A, hA, -⟩ := hsm p z hz hz0
    have h2 : ∀ u, A u = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (D p) z (planeC u) := fun u => by
      rw [hA, mfderiv_comp _ (by rw [planeC.apply_symm_apply]; exact h1.mdifferentiableAt (by simp))
        planeC.differentiableAt.mdifferentiableAt,
        planeC.hasFDerivAt.hasMFDerivAt.mfderiv, planeC.apply_symm_apply]
      rfl
    intro s t hst
    have h3 : A (planeC.symm s) = A (planeC.symm t) :=
      ((h2 _).trans (congrArg _ (planeC.apply_symm_apply s))).trans
        (hst.trans ((h2 _).trans (congrArg _ (planeC.apply_symm_apply t))).symm)
    exact planeC.symm.injective (A.injective h3)
  · -- turning
    rw [hsucc]
    change D (σ p) z = D p (exp (((2 * Real.pi / CuspCycle.per σ p : ℝ) : ℂ) * I) * z)
    have hc : c (σ p) = c p * exp (((2 * Real.pi / CuspCycle.per σ p : ℝ) : ℂ) * I) := by
      change cuspModel (CuspCycle.per σ (σ p)) (CuspCycle.idx σ (σ p)) (1 / 4) = _
      rw [CuspCycle.per_apply,
        cuspModel_eq_of_modEq (CuspCycle.per_pos σ p) (CuspCycle.idx_apply_modEq σ p)]
      change _ = cuspModel _ _ _ * _
      rw [cuspModel_quarter, cuspModel_quarter, mul_right_comm (exp _), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    by_cases hz0 : z = 0
    · rw [hz0, mul_zero, hD0, hD0]
      exact hlimeq _ _ (CuspCycle.label_apply σ p)
    · rw [hD _ hz0, hD _ (mul_ne_zero (exp_ne_zero _) hz0),
        show a (σ p) = a p from congrArg cuspCentre (CuspCycle.label_apply σ p), hc, mul_assoc]
  · -- disjointness
    have hl : CuspCycle.label σ p ≠ CuspCycle.label σ q := fun h => by
      obtain ⟨m, hm⟩ := ((CuspCycle.label_eq_iff σ).1 h).exists_nat_pow_eq
      exact hpq ⟨m, by rw [hsucc, Equiv.Perm.iterate_eq_pow, hm]⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
    by_cases hz0 : z = 0 <;> by_cases hz0' : z' = 0
    · rw [hz0, hz0', hD0, hD0] at h
      refine ne_of_tendsto_invFunOn_cuspMapC hb hι hfin (fun x _ O hO => ?_) hl (hv p) (hlim p)
        (hlim q) h.symm
      exact Manifold.exists_isOpen_isPreconnected_diff_singleton (I := 𝓡 2)
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
        BoundarylessManifold.isInteriorPoint hO
    · rw [hz0, hD0] at h
      exact absurd (hrange.symm ▸ ⟨⟨v p, h ▸ hmem q hz0'⟩, rfl⟩) (hv p)
    · rw [hz0', hD0] at h
      exact absurd (hrange.symm ▸ ⟨⟨v q, h ▸ hmem p hz0⟩, rfl⟩) (hv q)
    · rw [hD p hz0, hD q hz0'] at h
      have h' := congrArg (cuspMapC hs.out hb) (hι.injective h)
      rw [(hinv p hz0 (mem_ball_zero_iff.1 hz)).2, (hinv q hz0' (mem_ball_zero_iff.1 hz')).2] at h'
      exact hl (hsep p q (mem_ball_zero_iff.1 hz) (mem_ball_zero_iff.1 hz') h'.symm)
  · exact (κ p.1).continuous.comp_continuousOn (continuousOn_sectorPoint p.2)
  · -- the sectors
    obtain ⟨-, hcoord⟩ := sectorPoint_spec p.2 hr hθ
    set x := sectorPoint p.2 (r, θ) with hx
    have hn : ‖cornerCoord p.2 (x : Fin 3 → ℝ)‖ < 1 / 4 := by
      rw [hcoord, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hr.1])]
      linarith [hr.2]
    rw [hsucc]
    change D p ((r : ℂ) * exp (((2 * Real.pi * θ / CuspCycle.per σ p : ℝ) : ℂ) * I)) =
      (T.faceMap p.1 (κ p.1 x) : Sbar)
    rw [hD p (mul_ne_zero (ofReal_ne_zero.2 hr.1.ne') (exp_ne_zero _)), ← hΘ]
    refine congrArg ι ?_
    have hmodel : cuspMapC hs.out hb (mk T.side p.1 x) = a p + c p *
        ((r : ℂ) * exp (((2 * Real.pi * θ / CuspCycle.per σ p : ℝ) : ℂ) * I)) := by
      have hm : (CuspCycle.per σ p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (CuspCycle.per_pos σ p).ne'
      rw [cuspMapC_mk, cuspFun_of_norm_lt hs.out hb hn, hcoord]
      refine congrArg (a p + ·) ?_
      rw [cuspModel_polar _ _ (by linarith [hr.1]) (by have := hθ.1; positivity)
        (by nlinarith [Real.pi_pos, hθ.2]), show c p = _ from cuspModel_quarter _]
      rw [show (6 * (Real.pi * θ / 3) / (CuspCycle.per σ p : ℝ)) =
        2 * Real.pi * θ / CuspCycle.per σ p by ring]
      push_cast
      ring
    rw [← hmodel]
    exact injOn_cuspMapC hs.out hb (invFunOn_mem ⟨_, mk_mem_cuspDomain_iff.2 ⟨_, hn⟩, rfl⟩)
      (mk_mem_cuspDomain_iff.2 ⟨_, hn⟩)
      (invFunOn_eq (f := cuspMapC hs.out hb) ⟨_, mk_mem_cuspDomain_iff.2 ⟨_, hn⟩, rfl⟩)
  · -- the first side
    obtain ⟨hpt, -⟩ := sectorPoint_spec p.2 hr (left_mem_Icc.2 zero_le_one)
    have h2 : (sectorPoint p.2 (r, 0) : Fin 3 → ℝ) (p.2 + 2) = 0 := by
      rw [hpt, cornerPoint_add_two]; simp
    change (κ p.1 (sectorPoint p.2 (r, 0)) : Fin 3 → ℝ) (p.2 + 1) = r / 4 ∧ _
    rw [hκfix p.1 _ _ h2]
    refine ⟨?_, h2⟩
    rw [hpt, cornerPoint_add_one]; simp
  · -- the second side
    obtain ⟨hpt, -⟩ := sectorPoint_spec p.2 hr (right_mem_Icc.2 zero_le_one)
    have hw : ((r / 4 : ℝ) : ℂ) * exp (((Real.pi * 1 / 3 : ℝ) : ℂ) * I) =
        ((r / 4 : ℝ) : ℂ) * cornerUnit := by rw [cornerUnit_eq_exp, mul_one]
    have h3 := sqrt_three_pos
    have h1 : (sectorPoint p.2 (r, 1) : Fin 3 → ℝ) (p.2 + 1) = 0 := by
      rw [hpt, hw, cornerPoint_add_one, re_ofReal_mul, im_ofReal_mul, cornerUnit_re,
        cornerUnit_im]
      field_simp
      ring
    change (κ p.1 (sectorPoint p.2 (r, 1)) : Fin 3 → ℝ) (p.2 + 1) = 0 ∧ _
    rw [hκfix p.1 _ _ h1]
    refine ⟨h1, ?_⟩
    rw [hpt, hw, cornerPoint_add_two, im_ofReal_mul, cornerUnit_im]
    field_simp

end Skein.RogerYang.Poisson

end
