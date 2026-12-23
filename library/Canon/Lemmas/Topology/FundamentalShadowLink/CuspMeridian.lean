/-
The meridians of a fundamental shadow link in coordinates about its points.
-/
import Canon.Lemmas.Hyperbolic.Branched.AxisCoordinates
import Canon.Lemmas.Hyperbolic.ConjugacyTrace
import Canon.Lemmas.Topology.FundamentalShadowLink.MeridianTurn

/-!
# Meridians in coordinates

A point of a fundamental shadow link has a neighbourhood `ℂ × ℝ` in which the link is `0 × ℝ`.  In
logarithmic coordinates the complement of the link unrolls to the universal cover, one turn being
the meridian of an edge.  In a block model the holonomy of this meridian is a translation where the
parameter is `0`.

## Main results

* `FundamentalShadowLink.exists_coordinates`.
* `FundamentalShadowLink.BlockModel.exists_cusp_holonomy`.
-/

noncomputable section

open Set Topology Filter Hyperbolic Hyperbolic.Branched
open Hyperbolic.InfiniteCone (punctured shift)
open UniformSpace (Completion)

/-- An element of trace `±2` is conjugate to a translation. -/
theorem Hyperbolic.exists_moebius_eq_conj_translation
    {B : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (h : (B : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 ∨ (B : Matrix (Fin 2) (Fin 2) ℂ).trace = -2) :
    ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (c : ℂ),
      moebius B = moebius A * moebius (affineMatrix 0 c) * (moebius A)⁻¹ := by
  by_cases h1 : moebius B = 1
  · refine ⟨1, 0, ?_⟩
    have : affineMatrix 0 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [affineMatrix]
    rw [h1, this, map_one]
    simp
  · obtain ⟨A, hA⟩ := (exists_moebius_eq_conj_translation_iff B).2 ⟨h1, h⟩
    exact ⟨A, 1, hA⟩

namespace FundamentalShadowLink

variable {g : ℕ} {D : FundamentalShadowLink g} {E : Type*} [TopologicalSpace E]
  [SimplyConnectedSpace E] {p : E → D.Complement} (hp : IsCoveringMap p)
  (hsurj : Function.Surjective p)

include hsurj in
/-- **Coordinates about a point of the link** that unroll to the covering: one turn is the
meridian of an edge. -/
theorem exists_coordinates {y : D.Space} (hy : y ∈ D.link) :
    ∃ (φ : OpenPartialHomeomorph D.Space (ℂ × ℝ)) (F : ℂ × ℝ → E) (L : D.PieceLift p)
      (σ : Equiv.Perm (Fin 4)),
      y ∈ φ.source ∧ φ.target = univ ∧ (∀ x ∈ φ.source, x ∈ D.link ↔ (φ x).1 = 0) ∧
        Continuous F ∧ (∀ w t, φ.symm (Complex.exp w, t) = p (F (w, t))) ∧
          D.strand L.vertex (strandBetween (σ 2) (σ 3)) = ConnectedComponents.mk ⟨y, hy⟩ ∧
            ∀ w t, F (w + 2 * Real.pi * Complex.I, t) =
              (PieceLift.meridian hp L (σ 0) (σ 1)).1 (F (w, t)) := by
  obtain ⟨a, hirr, -, ⟨B⟩⟩ := D.exists_irrational_blockModel one_pos
  have hcusp : deformedLinkVolume.cusps D.link a = ∅ :=
    eq_empty_of_forall_notMem fun z ⟨_, h0⟩ => (hirr _).ne_zero h0
  have := hp.locallyPathConnectedSpace
  have h := isLiftCover B.toSpace (hasSmoothChart_smoothInclusion B.toSpace B.isConeManifold_space)
    hp hsurj
  have hrange := range_smoothInclusion_comp B.toSpace hsurj
  have hle : deckTransformations p ≤ deckTransformations (smoothInclusion B.toSpace ∘ p) :=
    fun φ hφ => congrArg (smoothInclusion B.toSpace ∘ ·) hφ
  have hfree := B.not_isOfFinOrder_meridian hp hirr h
  let e : D.Space ≃ₜ B.Space := ((Homeomorph.Set.univ D.Space).symm.trans
    (Homeomorph.setCongr (by rw [hcusp, compl_empty]))).trans B.toSpace
  have hes : ∀ z, e z ∈ FundamentalShadowLink.singularSet B.toSpace ↔ z ∈ D.link := fun z =>
    B.toSpace.injective.mem_set_image
  have hye := (hes y).2 hy
  obtain ⟨v, q, k, l, hkl, hk, hl, hqy⟩ := exists_blockPoint_eq B.toSpace hye
  obtain ⟨σ, rfl, rfl⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ σ 1 = l := by
    revert hkl; clear hk hl; revert k l; decide
  obtain ⟨e₀, he₀⟩ := hsurj (D.pieceMap v false (hexCentre 0))
  obtain ⟨L, rfl, hLb, -⟩ := PieceLift.exists_lift hp v false (hexCentre 0) he₀
  have hproj := proj_extendPiece B.toSpace B.isConeManifold_space hp h hrange hfree L q
  rw [hLb, hqy] at hproj
  have hμ := B.isTurn_meridian hp hirr h hrange hle L σ q hk hl
  set μ := PieceLift.meridian hp L (σ 0) (σ 1)
  obtain ⟨C, -⟩ := exists_axisChart_singular B.toSpace B.isConeManifold_space hye
  have hC := meridianFree B.toSpace hp h hrange hfree hye C
  obtain ⟨Φ, s, hb⟩ := exists_isAxisBall hrange hC hproj
  obtain ⟨τ, hτ, hτs⟩ := exists_isTurn_shift hrange hC hb
  have hR := C.radius_pos
  obtain ⟨φ, v, hyφ, htar, hS, hvc, hv, hvs, hφv⟩ :=
    C.exists_coordinates (ρ := C.radius / 8) (by linarith) (by linarith)
  have hv' : ∀ q, v q ∈ punctured C.radius := fun q =>
    ⟨Metric.ball_subset_ball (by linarith) (hv q).1, (hv q).2⟩
  have hturn : ∀ w t, s (v (w + 2 * Real.pi * Complex.I, t)) = τ.1 (s (v (w, t))) := fun w t => by
    have h1 := hτs (v (w, t)) (hv _).1
    rw [← hvs, hb.eq_coe _ (hv _), hb.eq_coe _ (hv _), deckAction_coe] at h1
    exact ((Completion.coe_isometry (α := LiftedSpace h)).injective h1).symm
  have hτμ := (Subgroup.zpowers_eq_zpowers_iff fun hfin => by
    obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_zpow_eq_one.1 hfin
    exact hn (hτ.2 n hn')).1 (Subgroup.ext fun ψ =>
      (hτ.mem_zpowers_iff ψ).symm.trans (hμ.mem_zpowers_iff ψ))
  obtain ⟨σ', h2, h3, hσ'⟩ : ∃ σ' : Equiv.Perm (Fin 4), σ' 2 = σ 2 ∧ σ' 3 = σ 3 ∧
      τ.1 = (PieceLift.meridian hp L (σ' 0) (σ' 1)).1 := by
    rcases hτμ with e | e
    · exact ⟨σ, rfl, rfl, congrArg Subtype.val e⟩
    · refine ⟨σ * Equiv.swap 0 1, rfl, rfl, ?_⟩
      rw [inv_eq_iff_eq_inv.1 e, ← map_inv, PieceLift.meridian_inv]
      rfl
  have hem : ∀ x : D.Complement, e.symm (smoothInclusion B.toSpace x) = x.1 := fun x =>
    e.symm_apply_apply x.1
  refine ⟨e.transOpenPartialHomeomorph φ, fun q => s (v q), L, σ', hyφ, htar,
    fun x hx => (hes x).symm.trans (hS _ hx), hb.isAxisSheet.continuousOn.comp_continuous hvc hv',
    fun w t => ?_, ?_, fun w t => (hturn w t).trans (by rw [hσ'])⟩
  · rw [← hem]
    exact congrArg e.symm ((hφv w t).trans (hb.isAxisSheet.proj_eq _ (hv' _)).symm)
  · have hy' : ((B.toSpace.symm (e y) : ↥(deformedLinkVolume.cusps D.link a)ᶜ) : D.Space) = y :=
      congrArg Subtype.val (B.toSpace.symm_apply_apply _)
    have hmem : ((B.toSpace.symm (blockPoint B.toSpace L.vertex false q) :
      ↥(deformedLinkVolume.cusps D.link a)ᶜ) : D.Space) ∈ D.link := by rwa [hqy, hy']
    rw [h2, h3, ← B.component_blockPoint q σ hk hl hmem]
    exact congrArg _ (Subtype.ext (by simp only [hqy, hy']))

/-- **The holonomy of a meridian at a cusp** is a translation. -/
theorem BlockModel.exists_cusp_holonomy {a : ConnectedComponents D.link → ℝ} (B : D.BlockModel a)
    {y : D.Space} (hy : y ∈ D.link) (h0 : a (ConnectedComponents.mk ⟨y, hy⟩) = 0)
    (m : MetricSpace D.Complement) (hm : ∀ x : D.Complement, ∃ U ∈ 𝓝 x, ∀ z ∈ U, ∀ z' ∈ U,
      m.dist z z' = B.metric.dist (toPunctured z) (toPunctured z')) :
    ∃ (φ : OpenPartialHomeomorph D.Space (ℂ × ℝ)) (dev : ℂ × ℝ → Hyperbolic.UpperHalfSpace)
      (c : ℂ),
      y ∈ φ.source ∧ φ.target = univ ∧ (∀ x ∈ φ.source, x ∈ D.link ↔ (φ x).1 = 0) ∧
        (∀ q, ∃ U ∈ 𝓝 q, ∀ r ∈ U, ∀ r' ∈ U, ∀ x x' : D.Complement,
          φ.symm (Complex.exp r.1, r.2) = x → φ.symm (Complex.exp r'.1, r'.2) = x' →
            dist (dev r) (dev r') = m.dist x x') ∧
          ∀ w t, dev (w + 2 * Real.pi * Complex.I, t) =
            moebius (affineMatrix 0 c) (dev (w, t)) := by
  have hsm := hasSmoothChart_smoothInclusion B.toSpace B.isConeManifold_space
  obtain ⟨E, _, p, hp, hsurj, _⟩ := exists_universalCover B.toSpace hsm
  have := hp.locallyPathConnectedSpace
  have h := isLiftCover B.toSpace hsm hp hsurj
  obtain ⟨φ, F, L, σ, hyφ, htar, hS, hF, hpF, hcomp, hturn⟩ := exists_coordinates hp hsurj hy
  obtain ⟨dev, hdev⟩ := exists_dev h
  obtain ⟨ψ, hψ⟩ := BlockModel.exists_develop (Y := B) hp hdev L
  set μ := PieceLift.meridian hp L (σ 0) (σ 1)
  have hμ : ∀ x, (smoothInclusion B.toSpace ∘ p) (μ.1 x) = (smoothInclusion B.toSpace ∘ p) x :=
    fun x => congrArg (smoothInclusion B.toSpace) (congrFun μ.2 x)
  obtain ⟨G, hG⟩ := exists_isometry_dev_eq h hdev (dev' := fun x => dev (μ.1 x)) fun x => by
    obtain ⟨U, hU, hd⟩ := hdev (μ.1 x)
    exact ⟨μ.1 ⁻¹' U, μ.1.continuous.continuousAt.preimage_mem_nhds hU,
      fun q hq q' hq' => by rw [hd _ hq _ hq', hμ, hμ]⟩
  have hol := BlockModel.holonomy_meridian hp hdev hψ _ _ hG
  obtain ⟨i, j, -, hi, hj⟩ := UpperHalfSpace.TruncatedTetrahedron.exists_edge_of_faces
    (σ.injective.ne (by decide : (0 : Fin 4) ≠ 1))
  have htr := (UpperHalfSpace.TruncatedTetrahedron.edgeRotation_trace
    (B.tet L.vertex).minkowskiPairing_unitNormal_self i j).1
  rw [Hyperbolic.Turnover.normalCos, hi, hj, BlockModel.minkowskiPairing_unitNormal_edge, hcomp, h0,
    abs_zero, mul_zero, Real.cos_zero, Complex.ofReal_one, mul_one] at htr
  obtain ⟨A, c, hA⟩ := exists_moebius_eq_conj_translation (Or.inl htr)
  rw [(B.tet L.vertex).moebius_edgeRotation, hi, hj] at hA
  refine ⟨φ, fun q => ((moebius A)⁻¹ * ψ⁻¹) (dev (F q)), c, hyφ, htar, hS, fun q => ?_,
    fun w t => ?_⟩
  · obtain ⟨U, hU, hd⟩ := hdev (F q)
    obtain ⟨V, hV, hV'⟩ := hm (p (F q))
    refine ⟨_, inter_mem (hF.continuousAt.preimage_mem_nhds hU)
      ((hp.continuous.comp hF).continuousAt.preimage_mem_nhds hV),
      fun r hr r' hr' x x' hx hx' => ?_⟩
    obtain rfl : p (F r) = x := Subtype.ext ((hpF r.1 r.2).symm.trans hx)
    obtain rfl : p (F r') = x' := Subtype.ext ((hpF r'.1 r'.2).symm.trans hx')
    rw [IsometryEquiv.dist_eq, hd _ hr.1 _ hr'.1]
    exact (hV' _ hr.2 _ hr'.2).symm
  · show ((moebius A)⁻¹ * ψ⁻¹) (dev (F _)) = _
    rw [hturn, hG, hol, hA]
    simp only [← IsometryEquiv.mul_apply]
    congr 1
    group

end FundamentalShadowLink
