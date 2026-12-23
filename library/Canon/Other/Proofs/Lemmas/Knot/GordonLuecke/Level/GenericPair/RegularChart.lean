import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Window
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction

/-!
# Coordinates completing the two heights

About a point off the core that is no tangency the two heights are two of three coordinates. On a
torus about the core over level intervals the third can be the distance to the core, as there the
heights do not change along the radii.

## Main results

* `Canon.GordonLuecke.SurgeryPair.exists_chart_of_notMem_tangencies`
* `Canon.GordonLuecke.SurgeryPair.exists_chart_torus`
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

variable {S : SurgeryPair}

/-- The differential of the two heights with a third function. -/
private theorem mfderiv_heights_prod {x : SphereThree} (hx : x ∉ coreCircle S.tube)
    {r : SphereThree → ℝ} {r' : TangentSpace (𝓡 3) x →L[ℝ] ℝ}
    (hr : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) r x r') :
    mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => (S.heights y, r y)) x =
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights x).prod r' := by
  have h := ((S.contMDiffOn_heights.contMDiffAt
    (S.isReciprocalGluing.isOpen_compl.mem_nhds hx)).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
  exact (show HasMFDerivAt (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => (S.heights y, r y)) x
    ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights x).prod r') from
    ⟨h.1.prodMk hr.1, h.2.prodMk hr.2⟩).mfderiv

/-- The heights and a third function form coordinates where their joint differential is onto. -/
private theorem exists_chart_of_surjective {x : SphereThree} {U : Set SphereThree} (hU : IsOpen U)
    (hUc : U ⊆ (coreCircle S.tube)ᶜ) (hx : x ∈ U) {r : SphereThree → ℝ}
    (hr : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ r U)
    (hsurj : Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => (S.heights y, r y)) x)) :
    ∃ e : OpenPartialHomeomorph SphereThree ((ℝ × ℝ) × ℝ),
      x ∈ e.source ∧ e.source ⊆ U ∧ ∀ y ∈ e.source, e y = (S.heights y, r y) := by
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => (S.heights y, r y)) x
  have hbij : Bijective D := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp)).2 hsurj, hsurj⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv hU
    ((S.contMDiffOn_heights.mono hUc).prodMk_space hr) hx hbij
  exact ⟨Φ.toOpenPartialHomeomorph.restrOpen U hU, ⟨hxΦ, hx⟩, fun y hy => hy.2,
    fun y hy => (hΦ hy.1).symm⟩

/-- About a point off the core that is no tangency there are coordinates that begin with the two
heights. -/
theorem exists_chart_of_notMem_tangencies {x : SphereThree} (hx : x ∉ coreCircle S.tube)
    (ht : x ∉ S.tangencies) :
    ∃ e : OpenPartialHomeomorph SphereThree ((ℝ × ℝ) × ℝ),
      x ∈ e.source ∧ e.source ⊆ (coreCircle S.tube)ᶜ ∧ ∀ y ∈ e.source, (e y).1 = S.heights y := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hopen := S.isReciprocalGluing.isOpen_compl
  have hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights x) :=
    not_not.1 fun h => ht ⟨hx, h⟩
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights x
  obtain ⟨k, hk, hk0⟩ : ∃ k, D k = 0 ∧ k ≠ 0 := by
    by_contra! h
    have := LinearMap.finrank_le_finrank_of_injective (f := D.toLinearMap)
      ((injective_iff_map_eq_zero _).2 h)
    simp at this
  obtain ⟨l, hl⟩ : ∃ l : Fin 4, mvfderiv (𝓡 3) (Subtype.val : SphereThree → _) x k l ≠ 0 := by
    by_contra! h
    exact hk0 (injective_mvfderiv_subtypeVal_sphere x
      (((PiLp.ext h : mvfderiv (𝓡 3) Subtype.val x k = 0)).trans (map_zero _).symm))
  let pr : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj l
  have hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y : SphereThree => pr y.1 :=
    ContMDiff.comp (g := fun v => pr v) pr.contMDiff contMDiff_coe_sphere
  have hd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y : SphereThree => pr y.1) x
      (pr.comp (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val x)) :=
    HasMFDerivAt.comp x (g := pr) pr.hasFDerivAt.hasMFDerivAt
      ((contMDiff_coe_sphere (n := 3) x).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hF := mfderiv_heights_prod hx hd
  obtain ⟨e, hxe, hec, he⟩ := exists_chart_of_surjective (x := x) hopen Subset.rfl hx
    hr.contMDiffOn (by
      rw [hF]
      rintro ⟨v, t⟩
      obtain ⟨u, rfl⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), D u = v := hsurj v
      set a := mvfderiv (𝓡 3) (Subtype.val : SphereThree → _) x k l
      set c := (t - mvfderiv (𝓡 3) (Subtype.val : SphereThree → _) x u l) / a
      refine ⟨u + c • k, Prod.ext ?_ ?_⟩
      · show D (u + c • k) = _
        rw [map_add, map_smul, hk, smul_zero, add_zero]
      · let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
          mvfderiv (𝓡 3) (Subtype.val : SphereThree → _) x
        show L (u + c • k) l = t
        rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        show L u l + c * a = t
        rw [div_mul_cancel₀ _ hl]
        exact add_sub_cancel _ _)
  exact ⟨e, hxe, hec, fun y hy => by rw [he y hy]⟩

/-- About a point of a torus about the core over level intervals of the two knots that is no
tangency there are coordinates that begin with the two heights and end with the distance past
the torus. -/
theorem exists_chart_torus {lo hi lo' hi' : ℝ} (h : IsLevelInterval S.tube lo hi)
    (h' : IsLevelInterval S.dualTube lo' hi') {z : Circle} {w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ < 1)
    (ht : S.tube (z, w) ∉ S.tangencies)
    (hmem : S.heights (S.tube (z, w)) ∈ Icc lo hi ×ˢ Icc lo' hi') :
    ∃ e : OpenPartialHomeomorph SphereThree ((ℝ × ℝ) × ℝ),
      S.tube (z, w) ∈ e.source ∧ (∀ y ∈ e.source, (e y).1 = S.heights y) ∧
      ∀ y ∈ e.source, y ∈ (S.tube '' (univ ×ˢ ball (0 : ℂ) ‖w‖))ᶜ ↔ 0 ≤ (e y).2 := by
  have hinj := S.seifert.1.isOpenEmbedding.injective
  have hoff : ∀ {z : Circle} {v : ℂ}, v ≠ 0 → S.tube (z, v) ∉ coreCircle S.tube :=
    fun hv ⟨u, hu⟩ => hv (congrArg Prod.snd (hinj hu)).symm
  set T := invFun S.tube
  have hT : ∀ q, T (S.tube q) = q := leftInverse_invFun hinj
  set U := range S.tube ∩ (coreCircle S.tube)ᶜ
  have hU : IsOpen U :=
    S.seifert.1.isOpenEmbedding.isOpen_range.inter S.isReciprocalGluing.isOpen_compl
  have hTU : ∀ y ∈ U, (T y).2 ≠ 0 := by
    rintro _ ⟨⟨⟨u, v⟩, rfl⟩, hy⟩ h0
    rw [hT] at h0
    exact hy ⟨u, by rw [show v = 0 from h0]⟩
  set r : SphereThree → ℝ := fun y => ‖(T y).2‖ - ‖w‖
  have hr : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ r U := fun y hy => by
    have h1 : ContMDiffWithinAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y => (T y).2) U y :=
      contMDiffWithinAt_snd.comp y (((PropertyR.contMDiffOn_invFun_range
        S.seifert.1.isLocalDiffeomorph hinj) y hy.1).mono inter_subset_left) (mapsTo_univ _ _)
    exact ((((contDiffAt_norm ℝ (hTU y hy)).sub contDiffAt_const :
      ContDiffAt ℝ ∞ (fun v : ℂ => ‖v‖ - ‖w‖) (T y).2).contMDiffAt).comp_contMDiffWithinAt y h1)
  have hxU : S.tube (z, w) ∈ U := ⟨⟨_, rfl⟩, hoff hw⟩
  have hFd := (((S.contMDiffOn_heights.mono inter_subset_right).prodMk_space hr).contMDiffAt
    (hU.mem_nhds hxU)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => S.tube (z, (1 + s) • w)) 0 :=
    (S.seifert.1.isLocalDiffeomorph.contMDiff.comp (contMDiff_const.prodMk
      ((contDiff_const.add contDiff_id).smul contDiff_const).contMDiff)).mdifferentiableAt
        (by simp)
  have h0 : S.tube (z, (1 + (0 : ℝ)) • w) = S.tube (z, w) := by simp
  -- the heights do not change along the radius
  have hev : (fun s : ℝ => (S.heights (S.tube (z, (1 + s) • w)), r (S.tube (z, (1 + s) • w))))
      =ᶠ[𝓝 0] fun s => (S.heights (S.tube (z, w)), s * ‖w‖) := by
    have hw' : ∀ᶠ s in 𝓝 (0 : ℝ), ‖(1 + s) • w‖ < 1 :=
      (by fun_prop : Continuous fun s : ℝ => ‖(1 + s) • w‖).continuousAt.eventually_lt
        continuousAt_const (by simpa using hw1)
    filter_upwards [hw', eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs hs1
    have hne : (1 + s) • w ≠ 0 := smul_ne_zero (by linarith) hw
    have harg : Circle.exp ((1 + s) • w).arg = Circle.exp w.arg := by
      rw [Complex.real_smul, Complex.arg_real_mul _ (by linarith : (0 : ℝ) < 1 + s)]
    have e1 := h.straight z _ hw1.le (.inl hmem.1)
    have hm := S.map_tube z w hw
    have hb : (S.dualTube (z * Circle.exp w.arg ^ (-S.framing), w)).1 3 ∈ Icc lo' hi' := by
      rw [← hm]; exact hmem.2
    have e3 := h'.straight _ _ hw1.le (.inl hb)
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · show (S.tube (z, (1 + s) • w)).1 3 = (S.tube (z, w)).1 3
      rw [e1]
      exact h.straight z _ hs.le (.inr (e1 ▸ hmem.1))
    · show (S.map (S.tube (z, (1 + s) • w))).1 3 = (S.map (S.tube (z, w))).1 3
      rw [hm, S.map_tube _ _ hne, harg, e3]
      exact h'.straight _ _ hs.le (.inr (e3 ▸ hb))
    · show ‖(T (S.tube (z, (1 + s) • w))).2‖ - ‖w‖ = s * ‖w‖
      rw [hT, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + s)]
      ring
  obtain ⟨e, hxe, heU, he⟩ := exists_chart_of_surjective hU inter_subset_right hxU hr (by
    have hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights (S.tube (z, w))) :=
      not_not.1 fun h => ht ⟨hoff hw, h⟩
    have hcomp := (HasMFDerivAt.comp (g := fun y => (S.heights y, r y)) (0 : ℝ)
      (show HasMFDerivAt (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) _ (S.tube (z, (1 + (0 : ℝ)) • w))
        (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => (S.heights y, r y)) (S.tube (z, w))) from
        h0.symm ▸ hFd.hasMFDerivAt) hγ.hasMFDerivAt).mfderiv
    have hprod := mfderiv_heights_prod (hoff hw)
      ((hr.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ :=
      mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => (S.heights y, r y)) (S.tube (z, w))
    let K : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => S.tube (z, (1 + s) • w)) 0
    have hK : D (K 1) = (0, ‖w‖) := by
      have hl : HasFDerivAt (fun s : ℝ => (S.heights (S.tube (z, w)), s * ‖w‖))
          ((0 : ℝ →L[ℝ] ℝ × ℝ).prod ((1 : ℝ →L[ℝ] ℝ).smulRight ‖w‖)) 0 :=
        (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id (0 : ℝ)).mul_const' ‖w‖)
      refine (DFunLike.congr_fun (hcomp.symm.trans
        ((hl.congr_of_eventuallyEq hev).hasMFDerivAt.mfderiv)) (1 : ℝ)).trans ?_
      exact Prod.ext rfl (one_mul ‖w‖)
    rintro ⟨v, t⟩
    obtain ⟨u, rfl⟩ : ∃ u : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights (S.tube (z, w)) u = v := hsurj v
    refine ⟨u + ((t - (D u).2) / ‖w‖) • K 1, ?_⟩
    show D (u + ((t - (D u).2) / ‖w‖) • K 1) = _
    rw [map_add, map_smul, hK]
    refine Prod.ext ?_ ?_
    · show (D u).1 + _ = _
      rw [Prod.smul_fst, smul_zero, add_zero]
      have hu := DFunLike.congr_fun hprod u
      exact (congrArg Prod.fst hu :)
    · show (D u).2 + (t - (D u).2) / ‖w‖ * ‖w‖ = t
      rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw), add_sub_cancel])
  refine ⟨e, hxe, fun y hy => by rw [he y hy], fun y hy => ?_⟩
  rw [he y hy]
  obtain ⟨⟨q, rfl⟩, -⟩ := heU hy
  show _ ↔ 0 ≤ ‖(T (S.tube q)).2‖ - ‖w‖
  rw [hT, sub_nonneg, mem_compl_iff, hinj.mem_set_image, mem_prod, mem_ball_zero_iff]
  simp

end Canon.GordonLuecke.SurgeryPair

end
