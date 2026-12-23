import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.MinimalSphere.Marks
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.SphereBlowup

/-!
# The planar surface of a surgery sphere as a domain of the plane

The sphere minus the open meridian discs over the marks, seen from a point inside one of them, is
a compact domain of the plane. Shrinking a collar of each hole to the puncture gives a map of the
domain to the three-sphere: its interior goes homeomorphically onto the trace of the sphere, and
each boundary circle goes once along the knot. Along a rim the map is `(z, r) ↦ f (z, r u)` for
the tube `f` and the mark `u`.

## Main definitions

* `Canon.PropertyR.SurgerySphere.Blowup`

## Main results

* `Canon.PropertyR.SurgerySphere.exists_blowup`
* `Canon.PropertyR.SurgerySphere.Blowup.exists_extend`
-/

noncomputable section

open Set Metric Topology Filter
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR

namespace SurgerySphere

variable {K : Knot} (S : SurgerySphere K)

/-- The planar surface of a surgery sphere spread out as a domain of the plane. -/
abbrev Blowup := SphereBlowup S.tube S.planar S.marks fun u p => (p.1, p.2 * (u : ℂ))

variable {S} in
/-- The interior of a blown-up domain goes to the planar surface. -/
theorem Blowup.mapsTo_planar (B : S.Blowup) : MapsTo B.toSphere (interior B.domain) S.planar :=
  B.mapsTo_trace

variable {S} in
/-- The interior of a blown-up domain covers the planar surface. -/
theorem Blowup.surjOn_planar (B : S.Blowup) : SurjOn B.toSphere (interior B.domain) S.planar :=
  B.surjOn_trace

variable {S} in
/-- Along a rim the map is the meridian disc over the mark. -/
theorem Blowup.toSphere_rim (B : S.Blowup) : ∀ u ∈ S.marks, ∀ z, ∀ r ∈ Ico (0 : ℝ) 1,
    B.toSphere (B.rim u (z, r)) = S.tube (z, (r : ℂ) * u) :=
  B.toSphere_wrap

variable {S} in
/-- A sphere with a blown-up domain meets the new core: the plane is not compact. -/
theorem Blowup.marks_nonempty (B : S.Blowup) : S.marks.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have := B.compl_domain
  simp only [h, Finset.notMem_empty, iUnion_false, iUnion_empty, compl_empty_iff] at this
  exact noncompact_univ ℂ (this ▸ B.isCompact_domain)

/-- Carried by a map that moves each rim to a rim and is an immersion off the knot, the map of a
blown-up domain is again the restriction of an immersion of a neighbourhood. -/
theorem Blowup.exists_immersion_comp (B : S.Blowup) {P : SphereThree → SphereThree}
    (hP : ∀ x ∉ coreCircle S.tube, ContMDiffAt (𝓡 3) (𝓡 3) ∞ P x ∧
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) P x))
    (hrim : ∀ u ∈ S.marks, ∃ v : Circle, ∀ z : Circle, ∀ r : ℝ, 0 ≤ r →
      P (S.tube (z, (r : ℂ) * u)) = S.tube (z, (r : ℂ) * v)) :
    ∃ (U : Set ℂ) (f : ℂ → SphereThree), IsOpen U ∧ B.domain ⊆ U ∧
      EqOn f (P ∘ B.toSphere) B.domain ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f U ∧
        ∀ w ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f w) := by
  classical
  obtain ⟨U, f, hU, hdU, hf, hfs, hfi⟩ := B.exists_immersion
  choose v hv using hrim
  -- the mark of the nearest boundary circle
  let C : Circle → Set ℂ := fun u => range fun z => B.rim u (z, 0)
  have hCc : ∀ u ∈ S.marks, IsClosed (C u) := fun u hu => by
    refine (isCompact_range ?_).isClosed
    exact ((B.rim_isOpenEmbedding u hu).continuous.comp (Continuous.subtype_mk
      (continuous_id.prodMk continuous_const) fun z => ⟨mem_univ z, by norm_num⟩))
  choose m hm hmin using fun w =>
    S.marks.exists_min_image (fun u => Metric.infDist w (C u)) B.marks_nonempty
  have hnear : ∀ u (hu : u ∈ S.marks), ∀ w ∈ C u, ∀ᶠ w' in 𝓝 w, m w' = u := fun u hu w hw => by
    have hpos : ∀ᶠ w' in 𝓝 w, ∀ u' ∈ S.marks.erase u,
        Metric.infDist w' (C u) < Metric.infDist w' (C u') := by
      refine (eventually_all_finset _).2 fun u' hu' => ?_
      obtain ⟨hne, hu'⟩ := Finset.mem_erase.1 hu'
      refine (continuous_infDist_pt _).continuousAt.eventually_lt
        (continuous_infDist_pt _).continuousAt ?_
      rw [Metric.infDist_zero_of_mem hw]
      refine ((hCc u' hu').notMem_iff_infDist_pos (range_nonempty _)).1 ?_
      rintro ⟨z', hz'⟩
      obtain ⟨z, rfl⟩ := hw
      exact hne (B.rim_inj u' hu' u hu z' z hz')
    filter_upwards [hpos] with w' hw'
    by_contra h
    exact (hw' _ (Finset.mem_erase.2 ⟨h, hm w'⟩)).not_ge (hmin w' u hu)
  -- the rotation of a rim
  let turn : Circle → Circle → Circle × ℂ → Circle × ℂ := fun u v' q =>
    (q.1, ((v' * u⁻¹ : Circle) : ℂ) * q.2)
  have hturn : ∀ u v', IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (turn u v') := fun u v' =>
    ((Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr
      (rotation (v' * u⁻¹)).toContinuousLinearEquiv.toDiffeomorph).isLocalDiffeomorph
  let f' : ℂ → SphereThree := fun w => if w ∈ interior B.domain then P (f w)
    else S.tube (turn (m w) (v (m w) (hm w)) (Function.invFun S.tube (f w)))
  refine ⟨{w | ∀ᶠ w' in 𝓝 w, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f' w' ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f' w')}, f', isOpen_setOfPred_eventually_nhds,
    fun w hw => ?_, fun w hw => ?_, fun w hw => hw.self_of_nhds.1.contMDiffWithinAt,
    fun w hw => hw.self_of_nhds.2⟩
  · by_cases hi : w ∈ interior B.domain
    · show ∀ᶠ w' in 𝓝 w, _
      filter_upwards [isOpen_interior.mem_nhds hi] with w' hw'
      have hd : w' ∈ B.domain := interior_subset hw'
      have hF : f' =ᶠ[𝓝 w'] P ∘ f := by
        filter_upwards [isOpen_interior.mem_nhds hw'] with x hx using if_pos hx
      have hfw := hfs.contMDiffAt (hU.mem_nhds (hdU hd))
      obtain ⟨hPs, hPi⟩ := hP (f w') (hf hd ▸ (B.mapsTo_planar hw').1)
      refine ⟨(hPs.comp w' hfw).congr_of_eventuallyEq hF, ?_⟩
      rw [hF.mfderiv_eq, mfderiv_comp w' (hPs.mdifferentiableAt (by simp))
        (hfw.mdifferentiableAt (by simp))]
      exact hPi.comp (hfi w' (hdU hd))
    · have hfr : w ∈ frontier B.domain := ⟨subset_closure hw, hi⟩
      rw [B.frontier_eq, mem_iUnion₂] at hfr
      obtain ⟨u, hu, z, rfl⟩ := hfr
      have hfz : f (B.rim u (z, 0)) = S.tube (z, 0) := by
        rw [hf hw, B.toSphere_rim u hu z 0 (by norm_num)]
        simp
      have ht := S.seifert.1.isLocalDiffeomorph (z, (0 : ℂ))
      let T : SphereThree → SphereThree := fun y =>
        S.tube (turn u (v u hu) (ht.localInverse y))
      have hT : ∀ y ∈ ht.localInverse.source, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ T y :=
        fun y hy => IsLocalDiffeomorphAt.comp
          (hf := IsLocalDiffeomorphAt.comp (hf := ht.localInverse.isLocalDiffeomorphAt _ _ _ hy)
            (hg := hturn u (v u hu) _))
          (hg := S.seifert.1.isLocalDiffeomorph _)
      obtain ⟨hre, hro⟩ := B.rim_isOpenEmbedding u hu
      have hstrip : ((univ : Set Circle) ×ˢ Ioo (-1 : ℝ) 1).domRestrict (B.rim u) '' univ ∈
          𝓝 (B.rim u (z, 0)) :=
        (image_univ ▸ hro).mem_nhds ⟨⟨(z, 0), mem_univ z, by norm_num⟩, mem_univ _, rfl⟩
      have hsrc : ∀ᶠ x in 𝓝 (B.rim u (z, 0)), x ∈ U ∧ f x ∈ ht.localInverse.source := by
        refine (hU.eventually_mem (hdU hw)).and ?_
        refine (hfs.contMDiffAt (hU.mem_nhds (hdU hw))).continuousAt.eventually_mem
          (ht.localInverse.open_source.mem_nhds ?_)
        rw [hfz]
        exact ht.localInverse_mem_source
      show ∀ᶠ w' in 𝓝 (B.rim u (z, 0)), _
      have hG : ∀ᶠ x in 𝓝 (B.rim u (z, 0)), f' x = T (f x) := by
        filter_upwards [hstrip, hnear u hu _ ⟨z, rfl⟩, hsrc] with x hx hmx hxU
        have hxs := hxU.2
        obtain ⟨⟨⟨z', r⟩, _, hr⟩, -, rfl⟩ := hx
        have hinv : Function.invFun S.tube (f (B.rim u (z', r))) =
            ht.localInverse (f (B.rim u (z', r))) :=
          S.seifert.1.isOpenEmbedding.injective ((Function.invFun_eq ⟨_,
            ht.localInverse_right_inv hxs⟩).trans (ht.localInverse_right_inv hxs).symm)
        simp only [domRestrict_apply] at hmx hxs ⊢
        by_cases hx' : B.rim u (z', r) ∈ interior B.domain
        · rw [show f' (B.rim u (z', r)) = P (f (B.rim u (z', r))) from if_pos hx']
          have hr0 := (B.rim_mem_interior_iff u hu z' r hr).1 hx'
          have hfx : f (B.rim u (z', r)) = S.tube (z', (r : ℂ) * u) := by
            rw [hf (interior_subset hx'), B.toSphere_rim u hu z' r ⟨hr0.le, hr.2⟩]
          show _ = S.tube (turn u (v u hu) _)
          rw [← hinv, hfx, hv u hu z' r hr0.le,
            Function.leftInverse_invFun S.seifert.1.isOpenEmbedding.injective]
          refine congrArg S.tube (Prod.ext rfl ?_)
          simp only [turn, Circle.coe_mul, Circle.coe_inv]
          field_simp [Circle.coe_ne_zero u]
        · rw [show f' (B.rim u (z', r)) = _ from if_neg hx']
          show _ = S.tube (turn u (v u hu) _)
          have : ∀ a (ha : a ∈ S.marks), a = u → turn a (v a ha) = turn u (v u hu) := by
            rintro a ha rfl
            rfl
          rw [this _ (hm _) hmx, ← hinv]
      filter_upwards [hG.eventually_nhds, hsrc] with x hx ⟨hxU, hxs⟩
      have hfx := hfs.contMDiffAt (hU.mem_nhds hxU)
      have hTx := hT _ hxs
      have hF : f' =ᶠ[𝓝 x] T ∘ f := hx
      refine ⟨(hTx.contMDiffAt.comp x hfx).congr_of_eventuallyEq hF, ?_⟩
      rw [hF.mfderiv_eq, mfderiv_comp x (hTx.mdifferentiableAt (by simp))
        (hfx.mdifferentiableAt (by simp))]
      exact (hTx.mfderivToContinuousLinearEquiv (by simp)).injective.comp (hfi x hxU)
  · by_cases hi : w ∈ interior B.domain
    · exact (if_pos hi).trans (congrArg P (hf hw))
    · have hfr : w ∈ frontier B.domain := ⟨subset_closure hw, hi⟩
      rw [B.frontier_eq, mem_iUnion₂] at hfr
      obtain ⟨u, hu, z, rfl⟩ := hfr
      have hfz : B.toSphere (B.rim u (z, 0)) = S.tube (z, 0) := by
        rw [B.toSphere_rim u hu z 0 (by norm_num)]
        simp
      rw [show f' (B.rim u (z, 0)) = _ from if_neg hi, hf hw, Function.comp_apply, hfz,
        Function.leftInverse_invFun S.seifert.1.isOpenEmbedding.injective]
      have := hv u hu z 0 le_rfl
      simp only [Complex.ofReal_zero, zero_mul] at this
      simp [turn, this]
variable {S} in
/-- A map of the planar surface that is continuous at the rims when given values there extends
continuously over the blown-up domain by those values. -/
theorem Blowup.exists_extend (B : S.Blowup) {Y : Type*} [TopologicalSpace Y]
    {pull : SphereThree → Y} {rim : Circle → Circle → Y} (hpull : ContinuousOn pull S.planar)
    (hcollar : ∀ u ∈ S.marks, ContinuousOn (fun p : Circle × ℝ =>
      if p.2 = 0 then rim u p.1 else pull (S.tube (p.1, (p.2 : ℂ) * u))) (univ ×ˢ Icc 0 1)) :
    ∃ f : ℂ → Y, ContinuousOn f B.domain ∧
      (∀ w ∈ interior B.domain, f w = pull (B.toSphere w)) ∧
      ∀ u ∈ S.marks, ∀ z, f (B.rim u (z, 0)) = rim u z := by
  classical
  set e : {u // u ∈ S.marks} × Circle → ℂ := fun p => B.rim p.1 (p.2, 0)
  have he : Function.Injective e := fun ⟨⟨u, hu⟩, z⟩ ⟨⟨u', hu'⟩, z'⟩ h => by
    obtain rfl : u = u' := B.rim_inj u hu u' hu' z z' h
    have := (B.rim_isOpenEmbedding u hu).injective (a₁ := ⟨(z, 0), trivial, by norm_num⟩)
      (a₂ := ⟨(z', 0), trivial, by norm_num⟩) h
    exact Prod.ext rfl (congrArg Prod.fst (congrArg Subtype.val this) :)
  set f : ℂ → Y := fun w => if w ∈ interior B.domain then pull (B.toSphere w)
    else Function.extend e (fun p => rim p.1 p.2) (fun _ => pull (B.toSphere w)) w
  have hin : ∀ w ∈ interior B.domain, f w = pull (B.toSphere w) := fun w hw => if_pos hw
  have hrim : ∀ u ∈ S.marks, ∀ z, f (B.rim u (z, 0)) = rim u z := fun u hu z => by
    show ite _ _ _ = _
    rw [if_neg fun h => lt_irrefl 0 ((B.rim_mem_interior_iff u hu z 0 (by norm_num)).1 h)]
    exact he.extend_apply _ _ (⟨u, hu⟩, z)
  refine ⟨f, fun w hw => ?_, hin, hrim⟩
  by_cases hi : w ∈ interior B.domain
  · obtain ⟨U, F, -, hdU, hF, hFs, -⟩ := B.exists_immersion
    have hc : ContinuousOn (pull ∘ B.toSphere) (interior B.domain) :=
      hpull.comp (((hFs.continuousOn.mono hdU).congr hF.symm).mono interior_subset)
        B.mapsTo_planar
    exact ((hc.congr hin).continuousAt (isOpen_interior.mem_nhds hi)).continuousWithinAt
  have hfr : w ∈ frontier B.domain := ⟨subset_closure hw, hi⟩
  rw [B.frontier_eq, mem_iUnion₂] at hfr
  obtain ⟨u, hu, z, rfl⟩ := hfr
  set ψ := ((univ : Set Circle) ×ˢ Ioo (-1 : ℝ) 1).domRestrict (B.rim u)
  set x₀ : ↥((univ : Set Circle) ×ˢ Ioo (-1 : ℝ) 1) := ⟨(z, 0), mem_univ z, by norm_num⟩
  set F : Circle × ℝ → Y := fun p =>
    if p.2 = 0 then rim u p.1 else pull (S.tube (p.1, (p.2 : ℂ) * u))
  show Tendsto f (𝓝[B.domain] (ψ x₀)) (𝓝 (f (ψ x₀)))
  rw [← (B.rim_isOpenEmbedding u hu).map_nhdsWithin_preimage_eq, tendsto_map'_iff]
  have heq : ∀ x ∈ ψ ⁻¹' B.domain, f (ψ x) = F x.1 := by
    rintro ⟨⟨z', t⟩, hmem⟩ hx
    have ht : t ∈ Ioo (-1 : ℝ) 1 := hmem.2
    have h0 : 0 ≤ t := (B.rim_mem_iff u hu z' t ht).1 hx
    rcases h0.eq_or_lt with rfl | hpos
    · show f (B.rim u (z', 0)) = ite _ _ _
      rw [hrim u hu, if_pos rfl]
    · show f (B.rim u (z', t)) = ite _ _ _
      rw [hin _ ((B.rim_mem_interior_iff u hu z' t ht).2 hpos), if_neg hpos.ne',
        B.toSphere_rim u hu z' t ⟨hpos.le, ht.2⟩]
  have hcol : ContinuousWithinAt F (univ ×ˢ Icc 0 1) x₀.1 :=
    hcollar u hu _ ⟨mem_univ z, by norm_num [x₀]⟩
  have hc : ContinuousWithinAt (fun x : ↥((univ : Set Circle) ×ˢ Ioo (-1 : ℝ) 1) => F x.1)
      (ψ ⁻¹' B.domain) x₀ :=
    hcol.comp continuous_subtype_val.continuousWithinAt fun x hx =>
      ⟨mem_univ _, (B.rim_mem_iff u hu x.1.1 x.1.2 x.2.2).1 hx, x.2.2.2.le⟩
  have hx₀ : x₀ ∈ ψ ⁻¹' B.domain := hw
  exact hc.congr heq (heq x₀ hx₀)

/-- A sphere that meets the new core has a blown-up domain. -/
theorem exists_blowup (hne : S.marks.Nonempty) : Nonempty S.Blowup := by
  have hcore : (⋃ _ : Unit, coreCircle S.tube) = coreCircle S.tube := iUnion_const _
  have hpush := hcore ▸ S.gluing.isOpenPush
  refine exists_sphereBlowup hne S.seifert.1.isOpenEmbedding
    S.seifert.1.isLocalDiffeomorph (S.gluing.newTube_isOpenEmbedding ())
    (S.gluing.newTube_isLocalDiffeomorph ()) S.collar_isOpenEmbedding S.collar_isLocalDiffeomorph
    S.newTube_mem_iff (fun x hx => hpush.isLocalDiffeomorphAt x hx) hpush.injOn S.image_map
    (fun u _ p => ?_)
    (fun u _ z r hr => mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero u))
    fun u _ z r hr => ?_
  · have he : (fun q : Circle × ℂ => (q.1, q.2 * (u : ℂ))) =
        (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr
          (rotation u).toContinuousLinearEquiv.toDiffeomorph :=
      funext fun q => Prod.ext rfl (mul_comm q.2 (u : ℂ))
    rw [he]
    exact Diffeomorph.isLocalDiffeomorph _ p
  · have hne : (r : ℂ) * u ≠ 0 := mul_ne_zero (mod_cast hr.ne') (Circle.coe_ne_zero u)
    exact (S.gluing.gluing () z _ hne).trans (congrArg S.newTube (by
      simp [exchangeCircles, Complex.arg_real_mul _ hr, Circle.exp_arg, abs_of_pos hr,
        Circle.norm_coe]))

end SurgerySphere

end Canon.PropertyR

end
