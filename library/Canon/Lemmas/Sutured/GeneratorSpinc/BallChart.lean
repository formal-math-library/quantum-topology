/-
Interior balls read in flat charts; fields that differ in one ball are homologous.
-/
import Canon.Lemmas.Manifold.InteriorFlatChart
import Canon.Lemmas.Sutured.Spinc.PunctureMove
import Canon.Sutured.GeneratorSpinc

/-!
# Fields that differ inside a ball

An interior ball of a sutured manifold is the preimage of a round ball by a flat chart of the
interior.  Two compatible fields that agree outside such a ball are homologous: off the centre
both are pushed radially to their common values on the sphere.

## Main results

* `Sutured.BalancedDiagram.IsInteriorBall.exists_flat`,
  `Sutured.BalancedDiagram.isInteriorBall_of_flat`: interior balls are round balls of flat charts.
* `Sutured.SuturedManifold.areHomologousFields_of_eqOn_compl_ball`: fields that differ in a ball.
-/

open scoped Manifold ContDiff Topology
open Set Metric Manifold

noncomputable section

namespace Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- An interior ball is a round ball of a flat chart. -/
theorem BalancedDiagram.IsInteriorBall.exists_flat {B : Set M}
    (h : BalancedDiagram.IsInteriorBall B) :
    ∃ (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞) (c : E3) (r : ℝ),
      0 < r ∧ closedBall c r ⊆ Φ.target ∧ B = Φ.symm '' closedBall c r := by
  obtain ⟨e, he, c, r, hr, hrc, hsub, rfl⟩ := h
  have hpos : ∀ z ∈ closedBall c.1 r, 0 < z 0 := fun z hz => by
    have h1 : ‖z 0 - c.1 0‖ ≤ ‖z - c.1‖ := PiLp.norm_apply_le (z - c.1) 0
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [Real.norm_eq_abs, abs_le] at h1
    linarith [h1.1]
  refine ⟨interiorFlatChart e he, c.1, r, hr, fun z hz => ?_, Set.ext fun q => ⟨?_, ?_⟩⟩
  · exact (mem_interiorFlatChart_target he).2 ⟨⟨z, (hpos z hz).le⟩,
      hsub (show dist z c.1 ≤ r from hz), hpos z hz, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.1, hy, interiorFlatChart_symm_apply he (hpos _ hy)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, (hpos z hz).le⟩, hz,
      (interiorFlatChart_symm_apply he (y := ⟨z, (hpos z hz).le⟩) (hpos z hz)).symm⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The flat chart `Φ` followed by the translation by `t`, where the values are in `U`. -/
private def translated (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞) {U : Set E3} (hU : IsOpen U)
    (t : E3) : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞ where
  toFun q := Φ q + t
  invFun z := Φ.symm (z - t)
  source := Φ.source ∩ Φ ⁻¹' U
  target := {z | z - t ∈ U ∧ z - t ∈ Φ.target}
  map_source' q hq := ⟨(add_sub_cancel_right (Φ q) t).symm ▸ hq.2,
    (add_sub_cancel_right (Φ q) t).symm ▸ Φ.map_source' hq.1⟩
  map_target' z hz := ⟨Φ.map_target' hz.2, by
    show Φ (Φ.symm (z - t)) ∈ U
    rw [show Φ (Φ.symm (z - t)) = z - t from Φ.right_inv' hz.2]
    exact hz.1⟩
  left_inv' q hq := by
    show Φ.symm (Φ q + t - t) = q
    rw [add_sub_cancel_right]
    exact Φ.left_inv' hq.1
  right_inv' z hz := by
    show Φ (Φ.symm (z - t)) + t = z
    rw [show Φ (Φ.symm (z - t)) = z - t from Φ.right_inv' hz.2, sub_add_cancel]
  open_source := Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source hU
  open_target := (hU.inter Φ.open_target).preimage (f := fun z : E3 => z - t) (by fun_prop)
  contMDiffOn_toFun := (Φ.contMDiffOn.mono inter_subset_left).add contMDiffOn_const
  contMDiffOn_invFun := Φ.symm.contMDiffOn.comp
    (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) fun z hz => hz.2

/-- A round ball of a flat chart is an interior ball. -/
theorem BalancedDiagram.isInteriorBall_of_flat (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞)
    {c : E3} {r : ℝ} (hr : 0 < r) (hsub : closedBall c r ⊆ Φ.target) :
    BalancedDiagram.IsInteriorBall (Φ.symm '' closedBall c r) := by
  set t : E3 := EuclideanSpace.single 0 (r + 1 - c 0)
  have ht : t 0 = r + 1 - c 0 := by simp [t]
  let Ψ := translated Φ (U := ball c (r + 1)) isOpen_ball t
  have hpos : ∀ z ∈ Ψ.target, 0 < z 0 := fun z hz => by
    have h0 : z - t ∈ ball c (r + 1) := hz.1
    rw [mem_ball, dist_eq_norm] at h0
    have h1 : ‖(z - t) 0 - c 0‖ ≤ ‖z - t - c‖ := PiLp.norm_apply_le (z - t - c) 0
    rw [Real.norm_eq_abs, abs_le, PiLp.sub_apply, ht] at h1
    linarith [h1.1]
  obtain ⟨e, he, -, -, htgt, hsymm⟩ := exists_mem_maximalAtlas_of_flat Ψ hpos
  have hc : 0 ≤ (c + t) 0 := by rw [PiLp.add_apply, ht]; linarith
  have hsphere : ∀ y : EuclideanHalfSpace 3, dist y.1 (c + t) ≤ r ↔ y.1 - t ∈ closedBall c r :=
    fun y => by rw [mem_closedBall, dist_eq_norm, dist_eq_norm, sub_sub, add_comm t c]
  refine ⟨e, he, ⟨c + t, hc⟩, r, hr, by
    show r < (c + t) 0
    rw [PiLp.add_apply, ht]; linarith, fun y hy => htgt.ge ?_, Set.ext fun q => ⟨?_, ?_⟩⟩
  · have h := (hsphere y).1 hy
    exact show y.1 ∈ Ψ.target from ⟨closedBall_subset_ball (by linarith) h, hsub h⟩
  · rintro ⟨z, hz, rfl⟩
    have h0 : 0 ≤ (z + t) 0 := by
      rw [mem_closedBall, dist_eq_norm] at hz
      have h1 : ‖z 0 - c 0‖ ≤ ‖z - c‖ := PiLp.norm_apply_le (z - c) 0
      rw [Real.norm_eq_abs, abs_le] at h1
      rw [PiLp.add_apply, ht]
      linarith [h1.1]
    refine ⟨⟨z + t, h0⟩, (hsphere _).2 (by simpa using hz), ?_⟩
    rw [hsymm]
    exact congrArg Φ.symm (add_sub_cancel_right z t)
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.1 - t, (hsphere y).1 hy, (hsymm y).symm⟩

namespace SuturedManifold

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {u v : ∀ q : M, TangentSpace (𝓡∂ 3) q}

/-- Compatible fields that agree outside a ball of a flat chart are homologous. -/
theorem areHomologousFields_of_eqOn_compl_ball (hu : γ.IsBoundaryCompatible u)
    (hv : γ.IsBoundaryCompatible v) (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞) {c : E3}
    {r : ℝ} (hr : 0 < r) (hsub : closedBall c r ⊆ Φ.target)
    (h : ∀ q ∉ Φ.symm '' closedBall c r, u q = v q) : γ.AreHomologousFields u v := by
  classical
  set B : Set M := Φ.symm '' closedBall c r
  have hΦc : ContinuousOn Φ.symm Φ.target := Φ.symm.contMDiffOn.continuousOn
  have hBK : IsCompact B := (isCompact_closedBall c r).image_of_continuousOn (hΦc.mono hsub)
  have hBsrc : B ⊆ Φ.source := by rintro _ ⟨z, hz, rfl⟩; exact Φ.map_target' (hsub hz)
  have hBc : B ⊆ connectedComponent (Φ.symm c) :=
    ((convex_closedBall c r).isPreconnected.image _ (hΦc.mono hsub)).subset_connectedComponent
      ⟨c, mem_closedBall_self hr.le, rfl⟩
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  refine areHomologousFields_of_homotopy_off_point hu hv fun x => ?_
  by_cases hx : Φ.symm c ∈ connectedComponent x
  swap
  · obtain ⟨a, hax, hai⟩ := ((𝓡∂ 3).dense_interior (M := M)).inter_open_nonempty
      (connectedComponent x) isOpen_connectedComponent ⟨x, mem_connectedComponent⟩
    refine ⟨a, hai, hax, fun _ => u, (hu.1.comp continuous_snd).continuousOn,
      fun _ _ y _ => ⟨hu.2.1 y, hu.2.2.1 y⟩, fun y hy => ⟨rfl, h y fun hyB => hx ?_⟩⟩
    rw [connectedComponent_eq hy.1, ← connectedComponent_eq (hBc hyB)]
    exact mem_connectedComponent
  set D : Set M := connectedComponent x \ {Φ.symm c}
  refine ⟨Φ.symm c, isInteriorPoint_of_mem_flat_source (Φ.map_target' (hsub
    (mem_closedBall_self hr.le))), hx, ?_⟩
  -- on the sphere the two fields agree
  have hsphere : ∀ z ∈ sphere c r, flatRead Φ u z = flatRead Φ v z := fun z hz => by
    have hzt := hsub (sphere_subset_closedBall hz)
    rw [mem_sphere, dist_eq_norm] at hz
    have hlim : Filter.Tendsto (fun k : ℕ => c + (1 + 1 / ((k : ℝ) + 1)) • (z - c)) Filter.atTop
        (𝓝 z) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using (tendsto_const_nhds (x := c)).add (h1.smul_const (z - c))
    have hev : ∀ᶠ k : ℕ in Filter.atTop,
        flatRead Φ u (c + (1 + 1 / ((k : ℝ) + 1)) • (z - c)) =
          flatRead Φ v (c + (1 + 1 / ((k : ℝ) + 1)) • (z - c)) := by
      filter_upwards [hlim.eventually (Φ.open_target.mem_nhds hzt)] with k hk
      simp only [flatRead]
      rw [h _ ?_]
      rintro ⟨y, hy, hye⟩
      rw [Φ.symm.injOn (hsub hy) hk hye, mem_closedBall, dist_eq_norm, add_sub_cancel_left,
        norm_smul, hz, Real.norm_of_nonneg (by positivity)] at hy
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      nlinarith
    have hlim' : Filter.Tendsto (fun k : ℕ => c + (1 + 1 / ((k : ℝ) + 1)) • (z - c)) Filter.atTop
        (𝓝[Φ.target] z) := tendsto_nhdsWithin_iff.2
      ⟨hlim, hlim.eventually (Φ.open_target.mem_nhds hzt)⟩
    have hread : ∀ w, γ.IsBoundaryCompatible w → ContinuousWithinAt (flatRead Φ w) Φ.target z :=
      fun w hw => ((continuousOn_flatRead subset_rfl hw.1.continuousOn).mono
        fun y hy => ⟨hy, Φ.map_target' hy⟩) z hzt
    exact tendsto_nhds_unique (((hread u hu).tendsto.comp hlim').congr' hev)
      ((hread v hv).tendsto.comp hlim')
  -- the radial push
  let P : ℝ → E3 → E3 := fun σ z => c + ((1 - σ) + σ * r / ‖z - c‖) • (z - c)
  have hPball : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall c r, z ≠ c →
      P σ z ∈ closedBall c r ∧ (σ = 1 ∨ z ∈ sphere c r → P σ z ∈ sphere c r) := by
    intro σ hσ z hz hzc
    rw [mem_closedBall, dist_eq_norm] at hz
    have h0 : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc)
    have hn : ‖P σ z - c‖ = (1 - σ) * ‖z - c‖ + σ * r := by
      simp only [P, add_sub_cancel_left, norm_smul]
      rw [Real.norm_of_nonneg (add_nonneg (sub_nonneg.2 hσ.2)
        (div_nonneg (mul_nonneg hσ.1 hr.le) h0.le))]
      field_simp
    refine ⟨by rw [mem_closedBall, dist_eq_norm, hn]; nlinarith [hσ.1, hσ.2], fun h' => ?_⟩
    rw [mem_sphere, dist_eq_norm, hn]
    rcases h' with rfl | h'
    · ring
    · rw [mem_sphere, dist_eq_norm] at h'; rw [h']; ring
  have hPfix : ∀ σ, ∀ z ∈ sphere c r, P σ z = z := fun σ z hz => by
    rw [mem_sphere, dist_eq_norm] at hz
    simp only [P, hz, mul_div_cancel_right₀ _ hr.ne', sub_add_cancel, one_smul, add_sub_cancel]
  let G : ℝ → E3 → E3 := fun s z =>
    if s ≤ 1 / 2 then flatRead Φ u (P (2 * s) z) else flatRead Φ v (P (2 - 2 * s) z)
  let F : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y := fun s y =>
    if y ∈ B then flatLift Φ y (G s (Φ y)) else u y
  have hΦB : ∀ y ∈ B, y ≠ Φ.symm c → Φ y ∈ closedBall c r ∧ Φ y ≠ c := by
    rintro _ ⟨z, hz, rfl⟩ hne
    rw [show Φ (Φ.symm z) = z from Φ.right_inv' (hsub hz)]
    exact ⟨hz, fun hzc => hne (hzc ▸ rfl)⟩
  have hG0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall c r, z ≠ c → G s z ≠ 0 := by
    intro s hs z hz hzc
    simp only [G]
    split_ifs with hs'
    · have hP := hsub (hPball (2 * s) ⟨by linarith [hs.1], by linarith⟩ z hz hzc).1
      exact flatRead_ne_zero hP (hu.2.1 _)
    · have hP := hsub (hPball (2 - 2 * s) ⟨by linarith [hs.2], by linarith⟩ z hz hzc).1
      exact flatRead_ne_zero hP (hv.2.1 _)
  have hGsphere : ∀ s, ∀ z ∈ sphere c r, G s z = flatRead Φ u z := fun s z hz => by
    simp only [G, hPfix _ z hz, hsphere z hz, ite_self]
  have hGc : ContinuousOn (fun q : ℝ × E3 => G q.1 q.2) (Icc 0 1 ×ˢ (closedBall c r \ {c})) := by
    have hread : ∀ w, γ.IsBoundaryCompatible w →
        ContinuousOn (flatRead Φ w) (closedBall c r) := fun w hw =>
      (continuousOn_flatRead subset_rfl hw.1.continuousOn).mono fun z hz =>
        ⟨hsub hz, Φ.map_target' (hsub hz)⟩
    have hP : ∀ g : ℝ → ℝ, Continuous g →
        ContinuousOn (fun q : ℝ × E3 => P (g q.1) q.2) (univ ×ˢ (closedBall c r \ {c})) :=
      fun g hg => continuousOn_const.add
        (((continuous_const.sub (hg.comp continuous_fst)).continuousOn.add
          (((hg.comp continuous_fst).mul continuous_const).continuousOn.div
            (continuous_snd.sub continuous_const).norm.continuousOn
            fun q hq => norm_ne_zero_iff.2 (sub_ne_zero.2 hq.2.2))).smul
          (continuous_snd.sub continuous_const).continuousOn)
    refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have hs : q.1 = 1 / 2 := frontier_le_subset_eq (f := fun q : ℝ × E3 => q.1)
        (g := fun _ => (1 / 2 : ℝ)) continuous_fst continuous_const hq.2
      rw [show 2 * q.1 = 1 by linarith, show (2 : ℝ) - 1 = 1 by norm_num]
      exact hsphere _ ((hPball 1 ⟨zero_le_one, le_rfl⟩ _ hq.1.2.1 hq.1.2.2).2 (Or.inl rfl))
    · refine (hread u hu).comp ((hP (fun t => 2 * t) (by fun_prop)).mono fun q hq =>
        ⟨mem_univ _, hq.1.2⟩) fun q hq => ?_
      have hq' : q.1 ≤ 1 / 2 := (isClosed_le continuous_fst continuous_const).closure_subset hq.2
      exact (hPball (2 * q.1) ⟨by linarith [hq.1.1.1], by linarith⟩ _ hq.1.2.1 hq.1.2.2).1
    · refine (hread v hv).comp ((hP (fun t => 2 - 2 * t) (by fun_prop)).mono fun q hq =>
        ⟨mem_univ _, hq.1.2⟩) fun q hq => ?_
      have hq' : 1 / 2 ≤ q.1 := (isClosed_le continuous_const continuous_fst).closure_subset
        (closure_mono (fun z hz => (not_le.1 hz).le) hq.2 :
          q ∈ closure {z : ℝ × E3 | 1 / 2 ≤ z.1})
      exact (hPball (2 - 2 * q.1) ⟨by linarith [hq.1.1.2], by linarith⟩ _ hq.1.2.1 hq.1.2.2).1
  refine ⟨F, ?_, fun s hs y hy => ?_, fun y hy => ?_⟩
  · have hball : IsOpen (Φ.symm '' ball c r) :=
      Φ.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans hsub)
    have heq : (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M)) = fun p =>
        if p.2 ∈ B then ⟨p.2, flatLift Φ p.2 (G p.1 (Φ p.2))⟩ else ⟨p.2, u p.2⟩ :=
      funext fun p => by simp only [F]; split_ifs <;> rfl
    rw [heq]
    refine ContinuousOn.if (fun p hp => ?_) ?_ (hu.1.comp continuous_snd).continuousOn
    · have h1 : p.2 ∈ B := (hBK.isClosed.preimage continuous_snd).closure_subset hp.2.1
      obtain ⟨z, hz, hzp⟩ := h1
      have h2 : p.2 ∉ Φ.symm '' ball c r := fun hb => hp.2.2
        ((hball.preimage continuous_snd).subset_interior_iff.2
          (fun q (hq : q.2 ∈ Φ.symm '' ball c r) =>
            show q.2 ∈ B from image_mono ball_subset_closedBall hq) hb)
      have hzs : z ∈ sphere c r := by
        rw [mem_sphere]
        refine le_antisymm hz (not_lt.1 fun hlt => h2 ⟨z, hlt, hzp⟩)
      rw [← hzp, show Φ (Φ.symm z) = z from Φ.right_inv' (hsub hz), hGsphere _ z hzs]
      refine congrArg _ ?_
      exact (congrArg (fun w => flatLift Φ (Φ.symm z) (flatRead Φ u w))
        (Φ.right_inv' (hsub hz)).symm).trans (flatLift_flatRead u (Φ.map_target' (hsub hz)))
    · have hsub' : Icc (0 : ℝ) 1 ×ˢ D ∩ closure {p : ℝ × M | p.2 ∈ B} ⊆
          Icc (0 : ℝ) 1 ×ˢ (B \ {Φ.symm c}) := fun p hp => ⟨hp.1.1,
        (hBK.isClosed.preimage continuous_snd).closure_subset hp.2, hp.1.2.2⟩
      refine (continuousOn_flatLift continuous_snd.continuousOn (fun p hp => hBsrc hp.2.1)
        (hGc.comp (f := fun p : ℝ × M => (p.1, Φ p.2)) (continuousOn_fst.prodMk
          (Φ.contMDiffOn.continuousOn.comp continuous_snd.continuousOn fun p hp => hBsrc hp.2.1))
          fun p hp => ⟨hp.1, hΦB _ hp.2.1 hp.2.2⟩)).mono hsub'
  · simp only [F]
    split_ifs with hyB
    · exact ⟨flatLift_ne_zero (hBsrc hyB) (hG0 s hs _ (hΦB y hyB hy.2).1 (hΦB y hyB hy.2).2),
        isBoundaryVector_of_isInteriorPoint (isInteriorPoint_of_mem_flat_source (hBsrc hyB)) _⟩
    · exact ⟨hu.2.1 y, hu.2.2.1 y⟩
  · simp only [F]
    split_ifs with hyB
    · have hP0 : P 0 (Φ y) = Φ y := by simp [P]
      constructor
      · rw [show G 0 (Φ y) = flatRead Φ u (Φ y) by simp [G, hP0]]
        exact flatLift_flatRead u (hBsrc hyB)
      · rw [show G 1 (Φ y) = flatRead Φ v (Φ y) by norm_num [G, hP0]]
        exact flatLift_flatRead v (hBsrc hyB)
    · exact ⟨rfl, h y hyB⟩

end SuturedManifold

end Sutured
