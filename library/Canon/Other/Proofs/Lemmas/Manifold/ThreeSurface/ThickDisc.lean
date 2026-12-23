import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSlab
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.LevelDisc
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SmoothDiscChart
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Isometry

/-!
# Thick discs from null loops

A loop in a regular level of a smooth function on a closed 3-manifold which is null in the side
above it but not after a map of the level gives a thick disc: an open embedding of `ℂ × ℝ` in
which that side is the solid cylinder `|w| ≤ 1` and the level its boundary, the rim still not
null after the map.

## Main results

* `Canon.exists_thickDisc_regularMiddle`, `Canon.exists_thickDisc`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

/-- The plane as the open disc of radius two, the unit circle going isometrically to itself. -/
theorem exists_homeomorph_ball_two :
    ∃ ψ : ℂ ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 2,
      (∀ w, ‖(ψ w : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔ ‖w‖ = 1) ∧
      (∀ w, ‖(ψ w : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 ↔ ‖w‖ ≤ 1) ∧
      ∀ w, ‖w‖ = 1 → (ψ w : EuclideanSpace ℝ (Fin 2)) = Complex.orthonormalBasisOneI.repr w := by
  let L := Complex.orthonormalBasisOneI.repr
  have hpos : ∀ w : ℂ, 0 < 1 + ‖w‖ := fun w => by positivity
  have hnorm : ∀ w : ℂ, ‖(2 / (1 + ‖w‖)) • L w‖ = 2 * ‖w‖ / (1 + ‖w‖) := fun w => by
    rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
      abs_of_pos (div_pos two_pos (hpos w)), div_mul_eq_mul_div]
  have hlt : ∀ v : ball (0 : EuclideanSpace ℝ (Fin 2)) 2,
      0 < 2 - ‖(v : EuclideanSpace ℝ (Fin 2))‖ := fun v => sub_pos.2 (mem_ball_zero_iff.1 v.2)
  let ψ : ℂ ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
    { toFun := fun w => ⟨(2 / (1 + ‖w‖)) • L w, mem_ball_zero_iff.2 (by
        rw [hnorm, div_lt_iff₀ (hpos w)]; linarith)⟩
      invFun := fun v => (2 - ‖(v : EuclideanSpace ℝ (Fin 2))‖)⁻¹ • L.symm v
      left_inv := fun w => by
        show (2 - ‖(2 / (1 + ‖w‖)) • L w‖)⁻¹ • L.symm ((2 / (1 + ‖w‖)) • L w) = w
        rw [map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul, hnorm]
        have h := hpos w
        rw [show (2 - 2 * ‖w‖ / (1 + ‖w‖))⁻¹ * (2 / (1 + ‖w‖)) = 1 by field_simp; ring, one_smul]
      right_inv := fun v => Subtype.ext (by
        show (2 / (1 + ‖(2 - ‖(v : EuclideanSpace ℝ (Fin 2))‖)⁻¹ • L.symm v‖)) •
          L ((2 - ‖(v : EuclideanSpace ℝ (Fin 2))‖)⁻¹ • L.symm v) = v
        have h := hlt v
        rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, norm_smul,
          LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h)]
        convert one_smul ℝ (v : EuclideanSpace ℝ (Fin 2)) using 2
        field_simp
        ring)
      continuous_toFun := ((continuous_const.div (continuous_const.add continuous_norm)
        fun w => (hpos w).ne').smul L.continuous).subtype_mk _
      continuous_invFun := ((continuous_const.sub
        (continuous_norm.comp continuous_subtype_val)).inv₀ fun v => (hlt v).ne').smul
          (L.symm.continuous.comp continuous_subtype_val) }
  have hψ : ∀ w, ‖(ψ w : EuclideanSpace ℝ (Fin 2))‖ = 2 * ‖w‖ / (1 + ‖w‖) := hnorm
  refine ⟨ψ, fun w => ?_, fun w => ?_, fun w hw => ?_⟩
  · rw [hψ, div_eq_one_iff_eq (hpos w).ne']
    constructor <;> intro h <;> linarith
  · rw [hψ, div_le_one (hpos w)]
    constructor <;> intro h <;> linarith
  · show (2 / (1 + ‖w‖)) • L w = L w
    rw [hw]
    norm_num

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- A loop in a regular zero level of a smooth function on an open part of a closed 3-manifold
which bounds a disc in the side `0 ≤ H` and is not null-homotopic after a map `ρ` of the level
gives a thick disc of that side in the open part, with rim not null-homotopic after `ρ`; inside
the rim, the middle of the thick disc is the regular zero set of a smooth function. -/
theorem exists_thickDisc_regularMiddle {W : Set M} (hW : IsOpen W) {H : M → ℝ}
    (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W)
    (hreg : ∀ x ∈ W, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0)
    {F : EuclideanSpace ℝ (Fin 2) → M} (hF : ContinuousOn F (closedBall 0 1))
    (hFW : MapsTo F (closedBall 0 1) {x | x ∈ W ∧ 0 ≤ H x})
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ W ∧ H x = 0}))
    (hγ : ∀ p, (γ p : M) = F p) {Y : Type*} [TopologicalSpace Y]
    (ρ : C({x // x ∈ W ∧ H x = 0}, Y)) (hnull : ¬ (ρ.comp γ).Nullhomotopic) :
    ∃ (d : ℂ × ℝ → M) (δ : C(Circle, {x // x ∈ W ∧ H x = 0})), IsOpenEmbedding d ∧
      range d ⊆ W ∧ (∀ p, H (d p) = 0 ↔ ‖p.1‖ = 1) ∧ (∀ p, 0 ≤ H (d p) ↔ ‖p.1‖ ≤ 1) ∧
      (∀ z : Circle, (δ z : M) = d ((z : ℂ), 0)) ∧ ¬ (ρ.comp δ).Nullhomotopic ∧
      ∃ (O : Set M) (G : M → ℝ), IsOpen O ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G O ∧
        (∀ y ∈ O, G y = 0 → (∃ w, y = d (w, 0)) ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y ≠ 0) ∧
        ∀ w : ℂ, ‖w‖ < 1 → d (w, 0) ∈ O ∧ G (d (w, 0)) = 0 := by
  classical
  let := spaceHalfCharts M
  have := isManifold_spaceHalfCharts M
  have hbd : (𝓡∂ 3).boundary M = ∅ := boundary_halfSpaceChartedSpace (𝓡 3) _
  have hint : (𝓡∂ 3).interior M = univ := by
    rw [← (𝓡∂ 3).compl_boundary, hbd, compl_empty]
  obtain ⟨O, G, φ, δ, hO, hOW, hG, hφ, hφi, hrange, hrim, hdG, hind, hδφ, hδ⟩ :=
    exists_smooth_levelDisc_of_map hW hH hreg hF hFW γ hγ ρ hnull
  have hHO : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H O := hH.mono hOW
  have hφO : ∀ y ∈ range φ, y ∈ O := fun y hy => (hrange.le hy).1
  obtain ⟨c, f, hc, -, hcφ, hcH, hcO⟩ := exists_compressionChart_of_levelDisc
    (S := {x | x ∈ W ∧ H x = 0}) hO (hint ▸ subset_univ _) (contMDiffOn_spaceHalfCharts hG)
    (contMDiffOn_spaceHalfCharts hHO)
    (fun x hx => ⟨fun hs => hs.2, fun h0 => ⟨hOW hx, h0⟩⟩) hφ hφi hrange hrim
    (fun y hy => by
      obtain ⟨v, hv⟩ := hdG y hy
      exact ⟨_, fun h0 => hv ((mfderiv_spaceHalfCharts_apply hO hG (hφO y hy) v).trans h0)⟩)
    (fun y hy h0 => by
      obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v ≠ (0 : ℝ) := by
        by_contra! hall
        exact hreg y (hOW (hφO y hy)) h0 (ContinuousLinearMap.ext hall)
      exact ⟨_, fun h1 => hv ((mfderiv_spaceHalfCharts_apply hO hHO (hφO y hy) v).trans h1)⟩)
    (fun y hy h0 => by
      obtain ⟨v, hv0, hv⟩ := hind y hy h0
      exact ⟨_, (mfderiv_spaceHalfCharts_apply hO hHO (hφO y hy) v).symm.trans hv0,
        fun h1 => hv ((mfderiv_spaceHalfCharts_apply hO hG (hφO y hy) v).trans h1)⟩)
  obtain ⟨ψ, hψ1, hψle, hψiso⟩ := exists_homeomorph_ball_two
  let g : ℝ → ℝ := fun t => (orderIsoIooNegOneOne ℝ t : Ioo (-1 : ℝ) 1)
  have hg0 : g 0 = 0 := by simp [g, orderIsoIooNegOneOne, Set.codRestrict]
  let ι : ℂ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun p => ((ψ p.1 : EuclideanSpace ℝ (Fin 2)), g p.2)
  have hι : IsOpenEmbedding ι :=
    (isOpen_ball.isOpenEmbedding_subtypeVal.comp ψ.isOpenEmbedding).prodMap
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
        (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)
  have hsrc : ∀ p, ι p ∈ c.source := fun p => by
    rw [hc.source_eq]
    exact ⟨(ψ p.1).2, (orderIsoIooNegOneOne ℝ p.2).2⟩
  let d : ℂ × ℝ → M := fun p => c (ι p)
  have hd : IsOpenEmbedding d :=
    ((hι.toOpenPartialHomeomorph ι).trans c).isOpenEmbedding (by ext p; simp [hsrc p])
  refine ⟨d, δ.comp ⟨fun z => ⟨Complex.orthonormalBasisOneI.repr (z : ℂ),
    mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe z))⟩,
    by fun_prop⟩, hd,
    range_subset_iff.2 fun p => hOW (hcO (c.map_source (hsrc p))), fun p => ?_, fun p => ?_,
    fun z => ?_, fun hn => ?_, ?_⟩
  · refine Iff.trans ?_ (hψ1 p.1)
    rw [← hc.mem_iff _ (hsrc p)]
    exact ⟨fun h => ⟨hOW (hcO (c.map_source (hsrc p))), h⟩, And.right⟩
  · exact (hcH _ (hsrc p)).trans (hψle p.1)
  · refine (hδφ _).trans ((hcφ _).symm.trans (congrArg c (Prod.ext ?_ hg0.symm)))
    exact (hψiso z (Circle.norm_coe z)).symm
  · let back : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
      ⟨fun u => ⟨Complex.orthonormalBasisOneI.repr.symm u, mem_sphere_zero_iff_norm.2 (by
        rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 u.2)⟩, by fun_prop⟩
    refine hδ ?_
    convert hn.comp_left back using 1
    exact ContinuousMap.ext fun u => congrArg (ρ.comp δ) (Subtype.ext
      (Complex.orthonormalBasisOneI.repr.apply_symm_apply u).symm)
  · have hgd : ∀ w, d (w, 0) = c ((ψ w : EuclideanSpace ℝ (Fin 2)), 0) := fun w =>
      congrArg c (Prod.ext rfl hg0)
    refine ⟨O ∩ H ⁻¹' Ioi 0, G,
      hHO.continuousOn.isOpen_inter_preimage hO isOpen_Ioi, hG.mono inter_subset_left,
      fun y hy h0 => ?_, fun w hw => ?_⟩
    · have hr : y ∈ range φ := hrange.ge ⟨hy.1, h0, le_of_lt hy.2⟩
      refine ⟨?_, fun hd0 => ?_⟩
      · obtain ⟨q, rfl⟩ := hr
        refine ⟨ψ.symm ⟨q.1, mem_ball_zero_iff.2
          ((mem_closedBall_zero_iff.1 q.2).trans_lt one_lt_two)⟩, ?_⟩
        rw [hgd, ψ.apply_symm_apply]
        exact (hcφ q).symm
      · obtain ⟨v, hv⟩ := hdG y hr
        rw [hd0] at hv
        exact hv rfl
    · let q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        ⟨ψ w, mem_closedBall_zero_iff.2 ((hψle w).2 hw.le)⟩
      have hq : d (w, 0) = φ q := (hgd w).trans (hcφ q)
      obtain ⟨h1, h2, h3⟩ := hrange.le ⟨q, hq.symm⟩
      refine ⟨⟨h1, lt_of_le_of_ne h3 fun h => hw.ne ((hψ1 w).1 ?_)⟩, h2⟩
      rw [hq] at h
      exact (hrim q).1 h.symm

/-- A loop in a regular zero level of a smooth function on an open part of a closed 3-manifold
which bounds a disc in the side `0 ≤ H` and is not null-homotopic after a map `ρ` of the level
gives a thick disc of that side in the open part, with rim not null-homotopic after `ρ`. -/
theorem exists_thickDisc {W : Set M} (hW : IsOpen W) {H : M → ℝ}
    (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W)
    (hreg : ∀ x ∈ W, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0)
    {F : EuclideanSpace ℝ (Fin 2) → M} (hF : ContinuousOn F (closedBall 0 1))
    (hFW : MapsTo F (closedBall 0 1) {x | x ∈ W ∧ 0 ≤ H x})
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ W ∧ H x = 0}))
    (hγ : ∀ p, (γ p : M) = F p) {Y : Type*} [TopologicalSpace Y]
    (ρ : C({x // x ∈ W ∧ H x = 0}, Y)) (hnull : ¬ (ρ.comp γ).Nullhomotopic) :
    ∃ (d : ℂ × ℝ → M) (δ : C(Circle, {x // x ∈ W ∧ H x = 0})), IsOpenEmbedding d ∧
      range d ⊆ W ∧ (∀ p, H (d p) = 0 ↔ ‖p.1‖ = 1) ∧ (∀ p, 0 ≤ H (d p) ↔ ‖p.1‖ ≤ 1) ∧
      (∀ z : Circle, (δ z : M) = d ((z : ℂ), 0)) ∧ ¬ (ρ.comp δ).Nullhomotopic := by
  obtain ⟨d, δ, h1, h2, h3, h4, h5, h6, -⟩ :=
    exists_thickDisc_regularMiddle hW hH hreg hF hFW γ hγ ρ hnull
  exact ⟨d, δ, h1, h2, h3, h4, h5, h6⟩

end Canon

end
