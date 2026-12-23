import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.MinimalSphere.LoopArc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Segment
import Canon.Other.Proofs.Lemmas.Topology.SphereSeparation

/-!
# Coordinates of a good level about a loop arc

The lower half circle of a loop arc runs on one meridian circle. The level less a point off the
disc of the arc is a plane, with a collar, in which that meridian disc is straight.

## Main results

* `Canon.PropertyR.SurgerySphere.GoodLevel.IsLoopArc.exists_vertex`
* `Canon.PropertyR.SurgerySphere.GoodLevel.IsLoopArc.exists_plane`
-/

noncomputable section

open Set Metric Function Topology Filter Canon.Sphere2
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The inverse of a stereographic projection is a local diffeomorphism of the plane. -/
theorem isLocalDiffeomorph_complexChart_symm (v : Sphere2) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (complexChart v).symm := by
  have hatlas : stereographic' 2 v ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sphere2 := by
    have h := IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) (n := ∞) (-v)
    rwa [show chartAt (EuclideanSpace ℝ (Fin 2)) (-v) = stereographic' 2 (- -v) from rfl,
      neg_neg] at h
  intro z
  set j := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have h1 : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (stereographic' 2 v) (stereographic' 2 v).source :=
    contMDiffOn_of_mem_maximalAtlas hatlas
  have h2 : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (stereographic' 2 v).symm (stereographic' 2 v).target :=
    contMDiffOn_symm_of_mem_maximalAtlas hatlas
  refine ⟨{ toPartialEquiv := (complexChart v).symm.toPartialEquiv
            open_source := (complexChart v).open_target
            open_target := (complexChart v).open_source
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, ?_, fun _ _ => rfl⟩
  · refine (h2.comp j.symm.contDiff.contMDiff.contMDiffOn fun w _ => ?_)
    simp
  · exact (j.contDiff.contMDiff.comp_contMDiffOn h1).mono fun x hx => by simpa [complexChart] using hx
  · simp [complexChart_target]

/-- A point of the lower half circle is the exponential of an angle between zero and minus a half
turn. -/
theorem exists_exp_eq_of_im_nonpos {w : ℂ} (hw : ‖w‖ = 1) (hwi : w.im ≤ 0) :
    ∃ s ∈ Icc (0 : ℝ) 1, w = Complex.exp ((-(π * s) : ℝ) * Complex.I) := by
  have hs : Real.arccos w.re / π ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_nonneg,
      (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩
  refine ⟨_, hs, ?_⟩
  have hsq : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
  refine Complex.ext ?_ ?_
  · rw [show (Complex.exp _).re = Real.cos (-(π * _)) from Complex.exp_ofReal_mul_I_re _,
      Real.cos_neg,
      mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos (by nlinarith) (by nlinarith)]
  · rw [show (Complex.exp _).im = Real.sin (-(π * _)) from Complex.exp_ofReal_mul_I_im _,
      Real.sin_neg,
      mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arccos,
      show 1 - w.re ^ 2 = (-w.im) ^ 2 by nlinarith, Real.sqrt_sq (neg_nonneg.2 hwi), neg_neg]

namespace SurgerySphere.GoodLevel.IsLoopArc

variable {K : Knot} {S : SurgerySphere K} {L : S.GoodLevel} {D : ℂ → Sphere2}

/-- The lower half circle of a loop arc runs on the meridian circle of one point of the knot. -/
theorem exists_vertex (h : L.IsLoopArc D) :
    ∃ z₀ ∈ L.points, ∀ w : ℂ, ‖w‖ = 1 → w.im ≤ 0 →
      ∃ v : ℂ, ‖v‖ ≤ 1 / 2 ∧ L.collar (D w, 0) = S.tube (z₀, v) := by
  set f := S.tube
  have hf : IsOpenEmbedding f := S.seifert.1.isOpenEmbedding
  set lam : ℝ → ℂ := fun s => Complex.exp ((-(π * s) : ℝ) * Complex.I)
  have hlam : ∀ s : Icc (0 : ℝ) 1, ‖lam s‖ = 1 ∧ (lam s).im ≤ 0 := fun s => by
    refine ⟨Complex.norm_exp_ofReal_mul_I _, ?_⟩
    rw [show (lam s).im = Real.sin (-(π * s)) from Complex.exp_ofReal_mul_I_im _, Real.sin_neg]
    exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_nonneg s.2.1)
      (mul_le_of_le_one_right Real.pi_nonneg s.2.2))
  have hmem : ∀ s : Icc (0 : ℝ) 1, L.collar (D (lam s), 0) ∈ range f := fun s => by
    obtain ⟨q, -, hq⟩ := (h.mem_tube_iff _ (mem_closedBall_zero_iff.2 (hlam s).1.le)).2 (hlam s)
    exact ⟨q, hq⟩
  have hpt : ∀ w : ℂ, ‖w‖ = 1 → w.im ≤ 0 → ∃ z ∈ L.points, ∃ v : ℂ, ‖v‖ ≤ 1 / 2 ∧
      L.collar (D w, 0) = f (z, v) := fun w hw hwi => by
    obtain ⟨⟨z, v⟩, ⟨-, hv⟩, hq⟩ := (h.mem_tube_iff w (mem_closedBall_zero_iff.2 hw.le)).2 ⟨hw, hwi⟩
    have hv' : ‖v‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hv
    refine ⟨z, ?_, v, hv', hq.symm⟩
    refine (L.tube_mem_iff z v (hv'.trans (by norm_num))).1 ?_
    rw [hq, L.side_eq_zero_iff]
    exact mem_range_self _
  let k : Icc (0 : ℝ) 1 → Circle := fun s =>
    (hf.isEmbedding.toHomeomorph.symm ⟨_, hmem s⟩).1
  have hkc : Continuous k := by
    refine continuous_fst.comp (hf.isEmbedding.toHomeomorph.symm.continuous.comp ?_)
    refine Continuous.subtype_mk ?_ _
    exact L.collar_isOpenEmbedding.continuous.comp
      ((h.continuousOn.comp_continuous ((by fun_prop : Continuous lam).comp continuous_subtype_val)
        fun s => mem_closedBall_zero_iff.2 (hlam s).1.le).prodMk continuous_const)
  have hkeq : ∀ (s : Icc (0 : ℝ) 1) z v, L.collar (D (lam s), 0) = f (z, v) → k s = z :=
    fun s z v hs => by
      show (hf.isEmbedding.toHomeomorph.symm ⟨_, hmem s⟩).1 = z
      rw [show (⟨_, hmem s⟩ : range f) = hf.isEmbedding.toHomeomorph (z, v) from Subtype.ext hs,
        Homeomorph.symm_apply_apply]
  have hkP : ∀ s, k s ∈ L.points := fun s => by
    obtain ⟨z, hz, v, -, hv⟩ := hpt _ (hlam s).1 (hlam s).2
    rwa [hkeq s z v hv]
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  let k' : Icc (0 : ℝ) 1 → L.points := fun s => ⟨k s, hkP s⟩
  have hk' : Continuous k' := hkc.subtype_mk _
  refine ⟨k ⟨0, by simp⟩, hkP _, fun w hw hwi => ?_⟩
  obtain ⟨z, hz, v, hv, hwv⟩ := hpt w hw hwi
  refine ⟨v, hv, ?_⟩
  obtain ⟨t, hs, hwl⟩ := exists_exp_eq_of_im_nonpos hw hwi
  rw [hwv]
  have hc := PreconnectedSpace.constant (f := k') inferInstance hk' (x := ⟨0, by simp⟩)
    (y := ⟨t, hs⟩)
  rw [show k ⟨0, by simp⟩ = k ⟨t, hs⟩ from congrArg Subtype.val hc,
    hkeq ⟨t, hs⟩ z v (by rw [show lam t = w from hwl.symm]; exact hwv)]

/-- Some point of the meridian circle of the vertex is off the disc of a loop arc. -/
theorem exists_circle_point (h : L.IsLoopArc D) (z₀ : Circle) :
    ∃ u : Circle, S.tube (z₀, (1 / 2 : ℂ) * u) ∉
      (fun w => L.collar (D w, 0)) '' closedBall 0 1 := by
  by_contra! hall
  set e : ℂ → SphereThree := fun w => L.collar (D w, 0)
  set Λ : Set ℂ := {w | ‖w‖ = 1 ∧ w.im ≤ 0}
  have hball : closedBall (0 : ℂ) 1 ⊇ Λ := fun w hw => mem_closedBall_zero_iff.2 hw.1.le
  have hΛ : IsCompact Λ := (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset
    ((isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le Complex.continuous_im continuous_const))
    fun w hw => mem_sphere_zero_iff_norm.2 hw.1
  have hec : ContinuousOn e (closedBall 0 1) :=
    L.collar_isOpenEmbedding.continuous.comp_continuousOn
    (h.continuousOn.prodMk continuousOn_const)
  have hei : InjOn e (closedBall 0 1) := fun a ha b hb hab =>
    h.injOn ha hb (congrArg Prod.fst (L.collar_isOpenEmbedding.injective hab))
  have : CompactSpace Λ := isCompact_iff_compactSpace.1 hΛ
  have hemb : IsClosedEmbedding (Λ.domRestrict e) :=
    ((hec.mono hball).domRestrict).isClosedEmbedding fun a b hab =>
      Subtype.ext (hei (hball a.2) (hball b.2) hab)
  have hm : ∀ t : ℝ, S.tube (z₀, (1 / 2 : ℂ) * Circle.exp t) ∈ range (Λ.domRestrict e) :=
    fun t => by
    obtain ⟨w, hw, hwe⟩ := hall (Circle.exp t)
    refine ⟨⟨w, (h.mem_tube_iff w hw).1 ?_⟩, hwe⟩
    show e w ∈ _
    rw [hwe]
    exact mem_image_of_mem _ ⟨mem_univ _, mem_closedBall_zero_iff.2 (by simp)⟩
  let k : ℝ → ℝ := fun t => (hemb.isEmbedding.toHomeomorph.symm ⟨_, hm t⟩ : ℂ).re
  have hk : Continuous k := Complex.continuous_re.comp (continuous_subtype_val.comp
    (hemb.isEmbedding.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk
      (S.seifert.1.isOpenEmbedding.continuous.comp (by fun_prop)) _)))
  have hinj : ∀ s t, k s = k t → Circle.exp s = Circle.exp t := fun s t hst => by
    set a := hemb.isEmbedding.toHomeomorph.symm ⟨_, hm s⟩ with ha
    set b := hemb.isEmbedding.toHomeomorph.symm ⟨_, hm t⟩ with hb
    have hab : a = b := Subtype.ext <| Complex.ext hst <| by
      have h1 : (a : ℂ).re * (a : ℂ).re + (a : ℂ).im * (a : ℂ).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, a.2.1, one_pow]
      have h2 : (b : ℂ).re * (b : ℂ).re + (b : ℂ).im * (b : ℂ).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, b.2.1, one_pow]
      rw [show (a : ℂ).re = (b : ℂ).re from hst] at h1
      nlinarith [a.2.2, b.2.2]
    have := congrArg Subtype.val (hemb.isEmbedding.toHomeomorph.symm.injective hab)
    have h3 := congrArg Prod.snd (S.seifert.1.isOpenEmbedding.injective this)
    exact Circle.ext (mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) h3)
  have hper : ∀ t, k (t + 2 * π) = k t := fun t => by simp only [k, Circle.exp_add_two_pi]
  set d : ℝ → ℝ := fun t => k t - k (t + π)
  have hd : Continuous d := hk.sub (hk.comp (continuous_id.add continuous_const))
  have hdπ : d π = -d 0 := by
    simp only [d]
    rw [show π + π = 0 + 2 * π by ring, hper, zero_add]
    ring
  obtain ⟨t, -, ht⟩ : ∃ t ∈ uIcc 0 π, d t = 0 := by
    refine intermediate_value_uIcc hd.continuousOn ?_
    rw [hdπ, mem_uIcc]
    rcases le_total (d 0) 0 with h0 | h0
    · exact .inl ⟨h0, by linarith⟩
    · exact .inr ⟨by linarith, h0⟩
  have := hinj t (t + π) (sub_eq_zero.1 ht)
  rw [Circle.exp_add] at this
  have h1 : Circle.exp π = 1 := mul_eq_left.1 this.symm
  have h2 := congrArg (fun c : Circle => (c : ℂ)) h1
  simp [Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- The level less a point is a collared plane in which the meridian disc of the vertex is
straight and which holds the disc of the loop arc. -/
theorem exists_plane (h : L.IsLoopArc D) {z₀ : Circle} (hz₀ : z₀ ∈ L.points) :
    ∃ P : ℂ × ℝ → SphereThree, IsOpenEmbedding P ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ P ∧ (∀ v, L.side (P (v, 0)) = 0) ∧
      (∀ v : ℂ, ‖v‖ ≤ 1 / 2 → P (v, 0) = S.tube (z₀, v)) ∧
      ∀ w ∈ closedBall (0 : ℂ) 1, L.collar (D w, 0) ∈ range fun v : ℂ => P (v, 0) := by
  obtain ⟨u, hu⟩ := h.exists_circle_point z₀
  set E := (fun w => L.collar (D w, 0)) '' closedBall (0 : ℂ) 1
  have hE : IsClosed E := ((isCompact_closedBall 0 1).image_of_continuousOn
    (L.collar_isOpenEmbedding.continuous.comp_continuousOn
      (h.continuousOn.prodMk continuousOn_const))).isClosed
  have hf : IsOpenEmbedding S.tube := S.seifert.1.isOpenEmbedding
  have hfl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ S.tube :=
    S.seifert.1.isLocalDiffeomorph
  obtain ⟨R, hR, hR1, hRE⟩ : ∃ R : ℝ, 1 / 2 < R ∧ R < 1 ∧ S.tube (z₀, (R : ℂ) * u) ∉ E := by
    have hT : Tendsto (fun R : ℝ => S.tube (z₀, (R : ℂ) * u)) (𝓝[>] (1 / 2))
        (𝓝 (S.tube (z₀, (1 / 2 : ℂ) * u))) :=
      ((hf.continuous.comp (by fun_prop)).tendsto' _ _ (by norm_num)).mono_left nhdsWithin_le_nhds
    obtain ⟨R, ⟨hR1, hR2⟩, hR : (1 / 2 : ℝ) < R⟩ := ((hT.eventually (hE.isOpen_compl.mem_nhds hu)
      ).and (nhdsWithin_le_nhds (gt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))
        |>.and eventually_mem_nhdsWithin).exists
    exact ⟨R, hR, hR2, hR1⟩
  have hz : ∀ v : ℂ, ‖v‖ ≤ 1 → S.tube (z₀, v) ∈ range fun y => L.collar (y, 0) := fun v hv =>
    (L.side_eq_zero_iff _).1 ((L.tube_mem_iff z₀ v hv).2 hz₀)
  have hRn : ‖(R : ℂ) * u‖ = R := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  obtain ⟨p₁, hp₁⟩ := hz _ (hRn.le.trans hR1.le)
  set γ := complexChart p₁
  have hγ : ∀ y : Sphere2, y ≠ p₁ → ∃ v, γ.symm v = y := fun y hy =>
    ⟨γ y, γ.left_inv (by rw [complexChart_source]; exact hy)⟩
  have hγi : Injective γ.symm := fun a b hab => γ.symm.injOn
    (by simp [γ, complexChart_target]) (by simp [γ, complexChart_target]) hab
  set P₀ : ℂ × ℝ → SphereThree := fun q => L.collar (γ.symm q.1, q.2)
  have hl₀ : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ P₀ := by
    intro q
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map γ.symm id) q := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact (isLocalDiffeomorph_complexChart_symm p₁ q.1).prodMap
        ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q.2)
    exact h1.comp _ _ (L.collar_isLocalDiffeomorph _)
  have hi₀ : Injective P₀ := fun a b hab => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (L.collar_isOpenEmbedding.injective hab)
    exact Prod.ext (hγi h1) h2
  have hinv : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (invFun P₀) (range P₀) :=
    contMDiffOn_invFun_of_isLocalDiffeomorph hl₀ hi₀
  -- the meridian disc in the plane
  set g : ℂ → ℂ := fun v => (invFun P₀ (S.tube (z₀, v))).1
  have hg : ∀ v : ℂ, ‖v‖ < R → P₀ (g v, 0) = S.tube (z₀, v) := fun v hv => by
    obtain ⟨y, hy⟩ := hz v (hv.le.trans hR1.le)
    obtain ⟨a, rfl⟩ := hγ y fun hyp => by
      subst hyp
      have : v = (R : ℂ) * u := congrArg Prod.snd (hf.injective (hy.symm.trans hp₁))
      rw [this, hRn] at hv
      exact lt_irrefl _ hv
    have hy' : P₀ (a, 0) = S.tube (z₀, v) := hy
    simp only [g, ← hy', leftInverse_invFun hi₀ _]
  have hslice : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ fun v : ℂ => S.tube (z₀, v) :=
    hfl.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hgs : ContDiffOn ℝ ∞ g (ball 0 R) := fun v hv => by
    refine (contMDiffAt_iff_contDiffAt.1 ?_).contDiffWithinAt
    have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (invFun P₀) (S.tube (z₀, v)) :=
      hinv.contMDiffAt ((hl₀.isOpenMap.isOpen_range).mem_nhds
        ⟨_, hg v (mem_ball_zero_iff.1 hv)⟩)
    exact contDiff_fst.contMDiff.contMDiffAt.comp v (h1.comp v (hslice v))
  have hgi : InjOn g (ball 0 R) := fun a ha b hb hab => by
    have := hg a (mem_ball_zero_iff.1 ha)
    rw [hab, hg b (mem_ball_zero_iff.1 hb)] at this
    exact (congrArg Prod.snd (hf.injective this)).symm
  obtain ⟨J, hJ⟩ := PlaneCurves.exists_diffeomorph_eqOn_disc one_half_pos hR hgs hgi fun v hv => by
    intro x y hxy
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hd : HasFDerivAt (fun v => (g v, (0 : ℝ))) ((fderiv ℝ g v).prod 0) v :=
      ((hgs.contDiffAt (isOpen_ball.mem_nhds hv)).differentiableAt hn).hasFDerivAt.prodMk
        (hasFDerivAt_const 0 v)
    have h1 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun v : ℂ => S.tube (z₀, v)) v =
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) P₀ (g v, 0)).comp ((fderiv ℝ g v).prod 0) := by
      rw [← (show P₀ ∘ (fun v => (g v, (0 : ℝ))) =ᶠ[𝓝 v] fun v : ℂ => S.tube (z₀, v) from
        eventually_of_mem (isOpen_ball.mem_nhds hv)
          fun w hw => hg w (mem_ball_zero_iff.1 hw)).mfderiv_eq,
        mfderiv_comp v (hl₀.mdifferentiable hn _) hd.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, hd.fderiv]
      rfl
    have h2 : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun v : ℂ => S.tube (z₀, v)) v) := by
      rw [show (fun v : ℂ => S.tube (z₀, v)) = S.tube ∘ fun v => (z₀, v) from rfl,
        mfderiv_comp v (f := fun v : ℂ => (z₀, v)) (hfl.mdifferentiable hn _)
          (mdifferentiableAt_const.prodMk mdifferentiableAt_id)]
      refine ((hfl _).mfderivToContinuousLinearEquiv hn).injective.comp ?_
      rw [mfderiv_prodMk (f := fun _ : ℂ => z₀) (g := fun v : ℂ => v) mdifferentiableAt_const
        mdifferentiableAt_id, mfderiv_const]
      erw [mfderiv_id]
      exact fun a b hab => congrArg Prod.snd hab
    refine h2 ?_
    rw [h1]
    exact congrArg (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) P₀ (g v, 0)) (Prod.ext hxy rfl)
  refine ⟨fun q => P₀ (J q.1, q.2), ?_, ?_, fun v => ?_, fun v hv => ?_, fun w hw => ?_⟩
  · exact hl₀.isLocalHomeomorph.isOpenEmbedding_of_injective hi₀ |>.comp
      (J.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  · intro q
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (Prod.map J id) q := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact (J.isLocalDiffeomorph q.1).prodMap
        ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q.2)
    exact h1.comp _ _ (hl₀ _)
  · exact (L.side_eq_zero_iff _).2 ⟨γ.symm (J v), rfl⟩
  · show P₀ (J v, 0) = _
    rw [hJ (mem_closedBall_zero_iff.2 hv), hg v (hv.trans_lt hR)]
  · obtain ⟨a, ha⟩ := hγ (D w) fun e => hRE ⟨w, hw, by
      show L.collar (D w, 0) = _
      rw [e]
      exact hp₁⟩
    refine ⟨J.symm a, ?_⟩
    show L.collar (γ.symm (J (J.symm a)), 0) = _
    rw [J.apply_symm_apply, ha]

end SurgerySphere.GoodLevel.IsLoopArc

end Canon.PropertyR

end
