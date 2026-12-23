/-
The sphere in the trace of a slice knot.
-/
import Canon.Lemmas.Kirby.KnotTraceData
import Canon.Lemmas.Kirby.ZeroTrace.HandleGerm
import Canon.Lemmas.TopologicalFour.Lasagna.MatchedDisc
import Canon.Lemmas.TopologicalFour.Lasagna.StereoCoord

/-!
# The sphere in the trace of a slice knot

The core of the handle and a slice disc, matched to it along the seam, form a smoothly embedded
2-sphere in the interior of the trace, which generates the second homology; so does its image
under a diffeomorphism.

## Main results

* `TopologicalFour.exists_sphere_of_isKnotTrace`: the sphere, for any framing.
* `TopologicalFour.exists_sphere_of_diffeomorph`: it is carried by diffeomorphisms.
-/

open scoped Manifold ContDiff Topology
open Metric CategoryTheory AlgebraicTopology Set Function Filter

noncomputable section

namespace TopologicalFour

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- A map which is a local diffeomorphism within a neighbourhood of the point is smooth there with
bijective differential, and reaches an interior point. -/
theorem facts_of_diffeoWithin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → W} {s : Set E} {p : E} (hs : s ∈ 𝓝 p)
    (h : Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ 4) f s p) :
    ContMDiffAt 𝓘(ℝ, E) (𝓡∂ 4) ∞ f p ∧ Bijective (mfderiv 𝓘(ℝ, E) (𝓡∂ 4) f p) ∧
      (𝓡∂ 4).IsInteriorPoint (f p) := by
  obtain ⟨h1, A, hA, hAb⟩ := h
  have hb : Bijective (mfderiv 𝓘(ℝ, E) (𝓡∂ 4) f p) := by
    rw [(hA.hasMFDerivAt hs).mfderiv]
    exact hAb
  exact ⟨h1.contMDiffAt hs, hb, ((h1.contMDiffAt hs).mdifferentiableAt
    (by simp)).isInteriorPoint_of_surjective_mfderiv hb.2 BoundarylessManifold.isInteriorPoint⟩

/-- The composite of a smooth map of the plane with such a map. -/
theorem smooth_injective_plane {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → W} {d : ℂ → E} {z : ℂ}
    (hf : ContMDiffAt 𝓘(ℝ, E) (𝓡∂ 4) ∞ f (d z) ∧
      Injective (mfderiv 𝓘(ℝ, E) (𝓡∂ 4) f (d z)))
    (hd : ContDiffAt ℝ ∞ d z) (hdi : Injective (fderiv ℝ d z)) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (f ∘ d) z ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (f ∘ d) z) := by
  refine ⟨hf.1.comp z hd.contMDiffAt, ?_⟩
  rw [mfderiv_comp z (hf.1.mdifferentiableAt (by simp))
    (hd.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact hf.2.comp hdi

/-- A functor's map of a morphism followed by an isomorphism is surjective with the morphism's. -/
theorem surjective_map_comp_iso {C : Type*} [Category C] (F : C ⥤ ModuleCat ℤ) {X Y Z : C}
    (f : X ⟶ Y) (e : Y ≅ Z) (h : Surjective (F.map f)) : Surjective (F.map (f ≫ e.hom)) := by
  rw [F.map_comp]
  exact (F.mapIso e).toLinearEquiv.surjective.comp h

variable [IsManifold (𝓡∂ 4) ∞ W]

/-- **The sphere made of a slice disc and the core.** -/
theorem exists_sphere_of_traceGluing (G : Kirby.TraceGluing T W) (hK : Knot.IsSlice K)
    (hW : Nonempty ((singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] ℤ)) :
    ∃ f : C(S2, W), ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f ∧ Injective f ∧
      (∀ p, Injective (mfderiv (𝓡 2) (𝓡∂ 4) f p)) ∧
      (∀ p, (𝓡∂ 4).IsInteriorPoint (f p)) ∧
      Surjective ((singularHomologyB ℤ 2).map (TopCat.ofHom f)) := by
  obtain ⟨L, O, hL, hO, -, -, hLd, hseam, hLg, hout⟩ :=
    G.exists_seamInverse (r := 1 / 2) (by norm_num)
  obtain ⟨Λ, U, hU, hΛ, hΛU, hΛeq, hΛT, hΛd⟩ :=
    G.exists_handleGerm (by norm_num) hL hO hLd hseam hLg hout
  obtain ⟨d, hd, hdi, hdd, hdin, hdT, hdev⟩ := exists_matchedDisc T hK (r := 1 / 2) one_half_pos
    hΛ (fun a b hb => hΛT a b (hΛU a b hb) (hb.trans (by norm_num)))
    (fun a => (hΛd a 0 (by norm_num)).2)
  let c : S2 → ℝ := fun x => (x : EuclideanSpace ℝ (Fin 3)) 2
  have hc : Continuous c := by fun_prop
  have hdle : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖d z‖ ≤ 1 := fun z hz => by
    rcases hz.lt_or_eq with h | h
    · exact (hdin z h).le
    · have := hdT ⟨z, mem_sphere_zero_iff_norm.2 h⟩
      rw [show d z = _ from this, Kirby.norm_tubePoint]
  -- the two hemispheres
  have hu : ∀ x : S2, 0 ≤ c x → ‖upperCoord x‖ ≤ 1 := fun x hx => norm_upperCoord_le hx
  have hl : ∀ x : S2, c x ≤ 0 → ‖lowerCoord x‖ ≤ 1 := fun x hx => by
    have h := (lowerCoord_facts x (by linarith)).1
    rw [← sq_le_one_iff₀ (norm_nonneg _), h, div_le_one (by linarith)]
    linarith
  have hl' : ∀ x : S2, c x < 0 → ‖lowerCoord x‖ < 1 := fun x hx => by
    have h := (lowerCoord_facts x (by linarith)).1
    rw [← sq_lt_one_iff₀ (norm_nonneg _), h, div_lt_one (by linarith)]
    linarith
  have hu' : ∀ x : S2, 0 < c x → ‖upperCoord x‖ < 1 := fun x hx => by
    have h := (upperCoord_facts x (by linarith)).1
    rw [← sq_lt_one_iff₀ (norm_nonneg _), h, div_lt_one (by linarith)]
    linarith
  have heq : ∀ x : S2, c x = 0 → upperCoord x = lowerCoord x ∧ ‖upperCoord x‖ = 1 := fun x hx => by
    have h := (upperCoord_facts x (by linarith)).1
    rw [show (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 from hx] at h
    exact ⟨by simp [upperCoord, lowerCoord, show (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 from hx],
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa using h)⟩
  let e : S2 → W := fun x =>
    if 0 ≤ c x then G.handle (upperCoord x, 0) else G.ball (d (lowerCoord x))
  have hjoin : ∀ x : S2, c x = 0 →
      G.handle (upperCoord x, 0) = G.ball (d (lowerCoord x)) := fun x hx => by
    obtain ⟨h1, h2⟩ := heq x hx
    rw [← h1, show d (upperCoord x) = _ from hdT ⟨_, mem_sphere_zero_iff_norm.2 h2⟩]
    exact (G.ball_tubePoint (a := ⟨upperCoord x, mem_sphere_zero_iff_norm.2 h2⟩) (b := 0) (by simp)).symm
  have hec : Continuous e := by
    refine continuous_if_le continuous_const hc ?_ ?_ fun x hx => hjoin x hx.symm
    · refine G.continuousOn_handle.comp (fun x hx => ?_) fun x hx =>
        ⟨mem_closedBall_zero_iff.2 (hu x hx), mem_closedBall_self zero_le_one⟩
      have h0 : (0 : ℝ) ≤ c x := hx
      exact (((contDiffAt_upperCoord (ne_of_gt (show (0 : ℝ) < 1 +
        (x : EuclideanSpace ℝ (Fin 3)) 2 by linarith))).continuousAt.comp
          continuous_subtype_val.continuousAt).prodMk continuousAt_const).continuousWithinAt
    · refine G.continuousOn_ball.comp (fun x hx => ?_) fun x hx =>
        mem_closedBall_zero_iff.2 (hdle _ (hl x hx))
      have h0 : c x ≤ 0 := hx
      exact (hd.continuous.continuousAt.comp ((contDiffAt_lowerCoord (ne_of_gt
        (show (0 : ℝ) < 1 - (x : EuclideanSpace ℝ (Fin 3)) 2 by linarith))).continuousAt.comp
          continuous_subtype_val.continuousAt)).continuousWithinAt
  have hup : ∀ x : S2, 0 ≤ c x → e x = G.handle (upperCoord x, 0) := fun x hx => if_pos hx
  have hlow : ∀ x : S2, c x ≤ 0 → e x = G.ball (d (lowerCoord x)) := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · exact if_neg h.not_ge
    · rw [hup x h.ge, hjoin x h]
  -- the coordinates
  have huf : ∀ x : S2, 0 < 1 + c x →
      ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun y : S2 => upperCoord y) x ∧
        Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y : S2 => upperCoord y) x) := fun x hx => by
    refine smooth_injective_of_leftInverse (contDiffAt_upperCoord hx.ne') (contDiff_stereoPoint 1) ?_
    filter_upwards [continuousAt_const.eventually_lt (continuous_const.add hc).continuousAt hx]
      with y hy using (upperCoord_facts y hy).2
  have hlf : ∀ x : S2, 0 < 1 - c x →
      ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun y : S2 => lowerCoord y) x ∧
        Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y : S2 => lowerCoord y) x) := fun x hx => by
    refine smooth_injective_of_leftInverse (contDiffAt_lowerCoord hx.ne')
      (contDiff_stereoPoint (-1)) ?_
    filter_upwards [continuousAt_const.eventually_lt (continuous_const.sub hc).continuousAt hx]
      with y hy using (lowerCoord_facts y hy).2
  have hinl : ∀ w : ℂ, HasFDerivAt (fun w : ℂ => (w, (0 : ℂ))) (ContinuousLinearMap.inl ℝ ℂ ℂ) w :=
    fun w => (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt
  have hinli : ∀ w : ℂ, Injective (fderiv ℝ (fun w : ℂ => (w, (0 : ℂ))) w) := fun w => by
    rw [(hinl w).fderiv]
    exact fun a b h => congrArg Prod.fst h
  have hgood : ∀ x : S2, ContMDiffAt (𝓡 2) (𝓡∂ 4) ∞ e x ∧
      Injective (mfderiv (𝓡 2) (𝓡∂ 4) e x) ∧ (𝓡∂ 4).IsInteriorPoint (e x) := by
    intro x
    rcases lt_trichotomy (c x) 0 with hx | hx | hx
    · have hn := hdin _ (hl' x hx)
      have hb : Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ 4) G.ball (closedBall 0 1) (d (lowerCoord x)) :=
        G.ball_diffeo _ ⟨mem_closedBall_zero_iff.2 hn.le, by
          rintro ⟨z, -, h⟩
          exact hn.ne (h ▸ norm_eq_of_mem_sphere z)⟩
      obtain ⟨h1, h2, h3⟩ := facts_of_diffeoWithin
        (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn)) ball_subset_closedBall) hb
      have hev : e =ᶠ[𝓝 x] (G.ball ∘ d) ∘ fun y : S2 => lowerCoord y := by
        filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hx] with y hy
          using hlow y hy.le
      obtain ⟨h4, h5⟩ := smooth_injective_comp (hlf x (by linarith))
        (smooth_injective_plane (d := d) ⟨h1, h2.1⟩ hd.contDiffAt
          (hdd _ (mem_closedBall_zero_iff.2 (hl' x hx).le))) hev
      exact ⟨h4, h5, hlow x hx.le ▸ h3⟩
    · obtain ⟨heq1, heq2⟩ := heq x hx
      set a : Circle := ⟨upperCoord x, mem_sphere_zero_iff_norm.2 heq2⟩
      have hex : e x = G.ball (Kirby.tubePoint T (a, 0)) := by
        rw [hlow x hx.le, ← heq1, show d (upperCoord x) = _ from hdT a]
      have hexO : e x ∈ O :=
        hex ▸ hseam _ ⟨(a, 0), ⟨mem_univ _, mem_closedBall_self (by norm_num)⟩, rfl⟩
      have huc : ContinuousAt (fun y : S2 => upperCoord y) x :=
        (huf x (by linarith)).1.continuousAt
      have hLe : (fun y => L (e y)) =ᶠ[𝓝 x] fun y : S2 => Λ (upperCoord y, 0) := by
        filter_upwards [hec.continuousAt.preimage_mem_nhds (hO.mem_nhds hexO),
          (huc.prodMk continuousAt_const).preimage_mem_nhds (hU.mem_nhds (hΛU a 0 (by norm_num))),
          huc.eventually (eventually_nhdsSet_iff_forall.1 hdev _
            (mem_sphere_zero_iff_norm.2 heq2)),
          continuousAt_const.eventually_lt hc.continuousAt (show (-1 / 2 : ℝ) < c x by linarith),
          hc.continuousAt.eventually_lt continuousAt_const (show c x < (1 / 2 : ℝ) by linarith)]
          with y hyO hyU hyd hy1 hy2
        rcases le_total 0 (c y) with hy | hy
        · rw [hup y hy]
          exact (hΛeq _ hyU (hu y hy) (by simp)).2.symm
        · rw [hlow y hy]
          have hyO' : G.ball (d (lowerCoord y)) ∈ O := hlow y hy ▸ hyO
          rw [hLg _ (mem_closedBall_zero_iff.2 (hdle _ (hl y hy))) hyO', ← hyd,
            (upperCoord_facts y (by linarith)).1]
          congr 1
          rw [upperCoord, lowerCoord, smul_smul]
          congr 1
          have h1 : (1 : ℝ) + (y : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := by linarith
          have h2 : (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := by linarith
          field_simp
      obtain ⟨Φ, hxΦ, hΦ⟩ := hLd _ hexO
      have hev : e =ᶠ[𝓝 x]
          (Φ.symm ∘ fun w : ℂ => Λ (w, 0)) ∘ fun y : S2 => upperCoord y := by
        filter_upwards [hLe, hec.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hxΦ)]
          with y hy hyΦ
        show e y = Φ.symm (Λ (upperCoord y, 0))
        rw [← show L (e y) = Λ (upperCoord y, 0) from hy, hΦ hyΦ]
        exact (Φ.left_inv hyΦ).symm
      have hval : Λ (upperCoord x, 0) = Φ (e x) := hLe.self_of_nhds.symm.trans (hΦ hxΦ)
      have htgt : Λ (upperCoord x, 0) ∈ Φ.target := hval ▸ Φ.map_source hxΦ
      have hgs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞
          (Φ.symm ∘ fun w : ℂ => Λ (w, 0)) (upperCoord x) :=
        ContMDiffAt.comp (g := Φ.symm) (f := fun w : ℂ => Λ (w, 0)) _
          (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds htgt))
          (hΛ.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      have hgi : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4)
          (Φ.symm ∘ fun w : ℂ => Λ (w, 0)) (upperCoord x)) := by
        have hev' : L ∘ (Φ.symm ∘ fun w : ℂ => Λ (w, 0)) =ᶠ[𝓝 (upperCoord x)]
            fun w : ℂ => Λ (w, 0) := by
          filter_upwards [(hΛ.continuous.comp (continuous_id.prodMk continuous_const :
            Continuous fun w : ℂ => (w, (0 : ℂ)))).continuousAt.preimage_mem_nhds
              (Φ.open_target.mem_nhds htgt)] with w hw
          exact (hΦ (Φ.symm.map_source hw)).trans (Φ.right_inv hw)
        have h := mfderiv_comp (upperCoord x) (hL.contMDiffAt.mdifferentiableAt (by simp))
          (hgs.mdifferentiableAt (by simp))
        rw [hev'.mfderiv_eq, mfderiv_eq_fderiv] at h
        intro v w hvw
        have hi : Injective (fderiv ℝ (fun w : ℂ => Λ (w, 0)) (upperCoord x)) := by
          rw [show (fun w : ℂ => Λ (w, 0)) = Λ ∘ fun w => (w, 0) from rfl,
            fderiv_comp _ (hΛ.differentiable (by simp) _) (hinl _).differentiableAt]
          exact (hΛd a 0 (by norm_num)).1.1.comp (hinli _)
        refine hi ?_
        rw [h]
        exact congrArg (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) L _) hvw
      obtain ⟨h4, h5⟩ := smooth_injective_comp (huf x (by linarith)) ⟨hgs, hgi⟩ hev
      exact ⟨h4, h5, hex ▸ G.isInteriorPoint_seam a (by simp)⟩
    · have hn : ((upperCoord x, 0) : ℂ × ℂ) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 :=
        ⟨mem_ball_zero_iff.2 (hu' x hx), mem_ball_self one_pos⟩
      have hD : closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 ∈ 𝓝 ((upperCoord x, 0) : ℂ × ℂ) :=
        mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds hn)
          (prod_mono ball_subset_closedBall ball_subset_closedBall)
      obtain ⟨h1, h2, h3⟩ := facts_of_diffeoWithin hD (G.handle_diffeo _ ⟨mem_of_mem_nhds hD,
        fun h => by simpa using mem_sphere_zero_iff_norm.1 h.2⟩)
      have hev : e =ᶠ[𝓝 x]
          (G.handle ∘ fun w : ℂ => (w, (0 : ℂ))) ∘ fun y : S2 => upperCoord y := by
        filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hx] with y hy
          using hup y hy.le
      obtain ⟨h4, h5⟩ := smooth_injective_comp (huf x (by linarith))
        (smooth_injective_plane (d := fun w : ℂ => (w, (0 : ℂ))) ⟨h1, h2.1⟩
          (contDiff_id.prodMk contDiff_const).contDiffAt (hinli _)) hev
      exact ⟨h4, h5, hup x hx.le ▸ h3⟩
  have hinj : Injective e := fun x y h => Subtype.ext (by
    have hmix : ∀ x y : S2, 0 ≤ c x → c y < 0 → e x ≠ e y := fun x y hx hy h => by
      rw [hup x hx, hlow y hy.le] at h
      obtain ⟨a, -, ha⟩ := (G.ball_eq_handle_iff (hdle _ (hl y hy.le)) (hu x hx) (by simp)).1 h.symm
      exact (hdin _ (hl' y hy)).ne (ha ▸ Kirby.norm_tubePoint T _)
    rcases le_or_gt 0 (c x) with hx | hx <;> rcases le_or_gt 0 (c y) with hy | hy
    · rw [hup x hx, hup y hy] at h
      rw [← (upperCoord_facts x (by linarith)).2, ← (upperCoord_facts y (by linarith)).2,
        show upperCoord x = upperCoord y from congrArg Prod.fst (G.injOn_handle
          ⟨mem_closedBall_zero_iff.2 (hu x hx), mem_closedBall_self zero_le_one⟩
          ⟨mem_closedBall_zero_iff.2 (hu y hy), mem_closedBall_self zero_le_one⟩ h)]
    · exact absurd h (hmix x y hx hy)
    · exact absurd h.symm (hmix y x hy hx)
    · rw [hlow x hx.le, hlow y hy.le] at h
      rw [← (lowerCoord_facts x (by linarith)).2, ← (lowerCoord_facts y (by linarith)).2,
        hdi (mem_closedBall_zero_iff.2 (hl x hx.le)) (mem_closedBall_zero_iff.2 (hl y hy.le))
          (G.injOn_ball (mem_closedBall_zero_iff.2 (hdle _ (hl x hx.le)))
            (mem_closedBall_zero_iff.2 (hdle _ (hl y hy.le))) h)])
  exact ⟨⟨e, hec⟩, fun x => (hgood x).1, hinj, fun x => (hgood x).2.1, fun x => (hgood x).2.2,
    surjective_homologyTwo_of_coreHemisphere G hW ⟨e, hec⟩ hup fun x hx =>
      ⟨_, mem_closedBall_zero_iff.2 (hdle _ (hl x hx)), (hlow x hx).symm⟩⟩

/-- **The trace of a slice knot has a sphere generating its second homology.** -/
theorem exists_sphere_of_isKnotTrace {n : ℤ} {o : Manifold.Orientation (𝓡∂ 4) W}
    (h : Kirby.IsKnotTrace K n W o) (hK : Knot.IsSlice K) :
    ∃ f : C(S2, W), ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f ∧ Injective f ∧
      (∀ p, Injective (mfderiv (𝓡 2) (𝓡∂ 4) f p)) ∧
      (∀ p, (𝓡∂ 4).IsInteriorPoint (f p)) ∧
      Surjective ((singularHomologyB ℤ 2).map (TopCat.ofHom f)) := by
  obtain ⟨l⟩ := Kirby.nonempty_homologyTwo_twoHandlebody h
  obtain ⟨-, T, -, φ, g, η, hg, hη, hgd, hηd, -⟩ := Kirby.isKnotTrace_iff.1 h
  exact exists_sphere_of_traceGluing ⟨φ, g, η, hg, hη, hgd, hηd⟩ hK
    ⟨l.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)⟩

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- **The image of such a sphere under a diffeomorphism is another.** -/
theorem exists_sphere_of_diffeomorph {W' : Type} [TopologicalSpace W']
    [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W]
    [IsManifold (𝓡∂ 4) ∞ W'] (Φ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W')
    (h : ∃ f : C(S2, W), ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f ∧ Injective f ∧
      (∀ p, Injective (mfderiv (𝓡 2) (𝓡∂ 4) f p)) ∧
      (∀ p, (𝓡∂ 4).IsInteriorPoint (f p)) ∧
      Surjective ((singularHomologyB ℤ 2).map (TopCat.ofHom f))) :
    ∃ f : C(S2, W'), ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f ∧ Injective f ∧
      (∀ p, Injective (mfderiv (𝓡 2) (𝓡∂ 4) f p)) ∧
      (∀ p, (𝓡∂ 4).IsInteriorPoint (f p)) ∧
      Surjective ((singularHomologyB ℤ 2).map (TopCat.ofHom f)) := by
  obtain ⟨f, hf, hfi, hfd, hfin, hfs⟩ := h
  let g : C(W, W') := ⟨Φ, Φ.continuous⟩
  refine ⟨g.comp f, Φ.contMDiff.comp hf, Φ.injective.comp hfi, fun p => ?_, fun p => ?_, ?_⟩
  · rw [show ⇑(g.comp f) = Φ ∘ f from rfl, mfderiv_comp p
      (Φ.contMDiff.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
    exact ((Φ.mfderivToContinuousLinearEquiv (by simp) (f p)).injective).comp (hfd p)
  · exact ((Φ.isLocalDiffeomorph (f p)).isInteriorPoint_iff (by simp)).1 (hfin p)
  · rw [show TopCat.ofHom (g.comp f) = TopCat.ofHom f ≫
        (TopCat.isoOfHomeo Φ.toHomeomorph).hom from TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)]
    exact surjective_map_comp_iso _ _ _ hfs

end TopologicalFour
