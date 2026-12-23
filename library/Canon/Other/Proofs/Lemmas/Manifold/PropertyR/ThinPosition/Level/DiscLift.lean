import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Blowup
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Moves
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Straighten

/-!
# Lifting the surgery sphere outside half meridian discs to the blown-up domain

Outside the meridian discs of radius one half the surgery sphere is carried into the blown-up
domain: the discs are blown up to the rims, and a motion of the three-sphere along the tube, which
takes each ray of a normal disc into a ray of the same direction, is followed.

## Main results

* `Canon.PropertyR.SurgerySphere.mem_planar_iff_of_tube`
* `Canon.PropertyR.SurgerySphere.Blowup.exists_lift`
-/

noncomputable section

open Set Metric Topology Filter Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR

namespace SurgerySphere

/-- A motion along the tube taking each ray of a normal disc into a ray of the same direction
keeps the trace of the sphere. -/
theorem mem_planar_iff_of_tube {K : Knot} (S : SurgerySphere K) {H : SphereThree → SphereThree}
    {ζ : Circle × ℂ → Circle} {c : ℂ → ℝ} (hc0 : ∀ w, 0 < c w)
    (hH : ∀ z w, H (S.tube (z, w)) = S.tube (ζ (z, w), c w • w))
    (hfix : ∀ x ∉ range S.tube, H x = x) (x : SphereThree) :
    H x ∈ S.planar ↔ x ∈ S.planar := by
  by_cases hr : x ∈ range S.tube
  swap
  · rw [hfix x hr]
  obtain ⟨⟨z, v⟩, rfl⟩ := hr
  rw [hH]
  rcases eq_or_ne v 0 with rfl | hv
  · rw [smul_zero]
    exact iff_of_false (fun h => h.1 ⟨_, rfl⟩) fun h => h.1 ⟨_, rfl⟩
  have hv' : (‖v‖ : ℂ) * (Circle.exp v.arg : Circle) = v := by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hcv : c v • v = ((c v * ‖v‖ : ℝ) : ℂ) * (Circle.exp v.arg : Circle) := by
    conv_lhs => arg 2; rw [← hv']
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  rw [hcv, S.tube_mem_planar_iff _ _ (mul_pos (hc0 v) hn)]
  conv_rhs => rw [← hv', S.tube_mem_planar_iff _ _ hn]

end SurgerySphere

namespace SurgerySphere.Blowup

local instance discLift_nonempty : Nonempty SphereThree := ⟨toSphereThree 0⟩

variable {K : Knot} {S : SurgerySphere K}

/-- The sphere outside the open discs of radius one half lifts to the blown-up domain of the
sphere moved along the tube: the bounding circles go to the frontier, the rest inside, where the
point is first pushed outwards along its ray in the tube. -/
theorem exists_lift (B : S.Blowup) {H : SphereThree → SphereThree} (hHc : Continuous H)
    (hHi : Injective H) {ζ : Circle × ℂ → Circle} {c : ℂ → ℝ} (hζ : Continuous ζ)
    (hc : Continuous c) (hc0 : ∀ w, 0 < c w) (hc1 : ∀ w, ‖w‖ ≤ 1 → c w ≤ 1)
    (hH : ∀ z w, H (S.tube (z, w)) = S.tube (ζ (z, w), c w • w))
    (hfix : ∀ x ∉ range S.tube, H x = x) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ,
      ContinuousOn Φ {y | S.collar (y, 0) ∉ S.newTube '' (univ ×ˢ ball 0 (1 / 2))} ∧
      InjOn Φ {y | S.collar (y, 0) ∉ S.newTube '' (univ ×ˢ ball 0 (1 / 2))} ∧
      ∀ y, S.collar (y, 0) ∉ S.newTube '' (univ ×ˢ ball 0 (1 / 2)) →
        (S.collar (y, 0) ∈ S.newTube '' (univ ×ˢ closedBall 0 (1 / 2)) →
          Φ y ∈ frontier B.domain) ∧
        (S.collar (y, 0) ∉ S.newTube '' (univ ×ˢ closedBall 0 (1 / 2)) →
          Φ y ∈ interior B.domain ∧
          ∀ x ∈ S.planar, S.map x = S.collar (y, 0) → ∃ x', B.toSphere (Φ y) = H x' ∧
            (x' = x ∨ ∃ (z : Circle) (v v' : ℂ), ‖v‖ ≤ 1 ∧ ‖v'‖ ≤ 1 ∧ x = S.tube (z, v) ∧
              x' = S.tube (z, v'))) := by
  classical
  have hT := S.seifert.1.isOpenEmbedding
  -- rays in the tube
  let ψ : ℂ → ℂ := fun v => (2 - 1 / ‖v‖) • v
  let dir : ℂ → Circle := fun v => Circle.exp v.arg
  have hdir : ∀ v : ℂ, (‖v‖ : ℂ) * dir v = v := fun v => by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hψ : ∀ v : ℂ, v ≠ 0 → ψ v = ((2 * ‖v‖ - 1 : ℝ) : ℂ) * dir v := fun v hv => by
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    conv_lhs => rw [show ψ v = (2 - 1 / ‖v‖) • ((‖v‖ : ℂ) * dir v) by rw [hdir]]
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    field_simp
  have hψn : ∀ v : ℂ, 1 / 2 ≤ ‖v‖ → ‖ψ v‖ = 2 * ‖v‖ - 1 := fun v hv => by
    rw [hψ v (fun h => by simp [h] at hv; linarith), norm_mul, Complex.norm_real, Circle.norm_coe,
      mul_one, Real.norm_of_nonneg (by linarith)]
  have hpl : ∀ z v, v ≠ 0 → S.tube (z, v) ∈ S.planar → dir v ∈ S.marks := fun z v hv hx => by
    rw [← hdir v] at hx
    exact (S.tube_mem_planar_iff z _ (norm_pos_iff.2 hv)).1 hx
  have hray : ∀ z v, v ≠ 0 → S.tube (z, v) ∈ S.planar → ∀ s : ℝ, 0 < s → ∀ z',
      S.tube (z', (s : ℂ) * dir v) ∈ S.planar := fun z v hv hx s hs z' =>
    (S.tube_mem_planar_iff z' _ hs).2 (hpl z v hv hx)
  have hne : ∀ z v, S.tube (z, v) ∈ S.planar → v ≠ 0 := fun z v hx h =>
    hx.1 ⟨z, by rw [h]⟩
  have hHplanar : MapsTo H S.planar S.planar := fun x hx =>
    (S.mem_planar_iff_of_tube hc0 hH hfix x).2 hx
  -- outside the discs, read in the three-sphere
  set X : Set SphereThree := {x ∈ S.planar | x ∉ S.tube '' (univ ×ˢ ball 0 (1 / 2))}
  set A : Set SphereThree := S.tube '' (univ ×ˢ sphere 0 (1 / 2))
  have hXv : ∀ z v, S.tube (z, v) ∈ X → 1 / 2 ≤ ‖v‖ := fun z v hx =>
    not_lt.1 fun h => hx.2 ⟨(z, v), ⟨mem_univ _, mem_ball_zero_iff.2 h⟩, rfl⟩
  have hAv : ∀ z v, S.tube (z, v) ∈ A ↔ ‖v‖ = 1 / 2 := fun z v =>
    ⟨fun ⟨p, hp, e⟩ => mem_sphere_zero_iff_norm.1 (hT.injective e ▸ hp.2 :),
      fun h => ⟨(z, v), ⟨mem_univ _, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩⟩
  let push : SphereThree → SphereThree := fun x =>
    if x ∈ S.tube '' (univ ×ˢ closedBall 0 1)
    then S.tube ((invFun S.tube x).1, ψ (invFun S.tube x).2) else x
  have hinv : ∀ p, invFun S.tube (S.tube p) = p := leftInverse_invFun hT.injective
  have hinvc₀ : ContinuousOn (invFun S.tube) (range S.tube) :=
    (contMDiffOn_invFun_range S.seifert.1.isLocalDiffeomorph hT.injective).continuousOn
  have hpush : ∀ z v, ‖v‖ ≤ 1 → push (S.tube (z, v)) = S.tube (z, ψ v) := fun z v hv => by
    simp only [push]
    rw [if_pos ⟨(z, v), ⟨mem_univ _, mem_closedBall_zero_iff.2 hv⟩, rfl⟩, hinv]
  have hpush' : ∀ x, x ∉ S.tube '' (univ ×ˢ ball 0 1) → push x = x := fun x hx => by
    simp only [push]
    split_ifs with h
    · obtain ⟨⟨z, v⟩, ⟨-, hv⟩, rfl⟩ := h
      have h1 : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hv)
        (not_lt.1 fun h => hx ⟨(z, v), ⟨mem_univ _, mem_ball_zero_iff.2 h⟩, rfl⟩)
      rw [hinv]
      norm_num [ψ, h1]
    · rfl
  have hpush_planar : MapsTo push (X \ A) S.planar := by
    rintro x ⟨hx, hxA⟩
    by_cases h : x ∈ S.tube '' (univ ×ˢ closedBall 0 1)
    · obtain ⟨⟨z, v⟩, ⟨-, hv⟩, rfl⟩ := h
      rw [hpush z v (mem_closedBall_zero_iff.1 hv), hψ v (hne z v hx.1)]
      exact hray z v (hne z v hx.1) hx.1 _
        (by linarith [(hXv z v hx).lt_of_ne fun e => hxA ((hAv z v).2 e.symm)]) z
    · rw [hpush' x fun h' => h (image_mono (Set.prod_mono le_rfl ball_subset_closedBall) h')]
      exact hx.1
  have hXc : ContinuousOn push X := by
    have h1 : IsClosed (S.tube '' (univ ×ˢ closedBall (0 : ℂ) 1)) :=
      ((isCompact_univ.prod (isCompact_closedBall 0 1)).image hT.continuous).isClosed
    have h2 : IsClosed (S.tube '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ :=
      (hT.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl
    have hin : ContinuousOn (fun x => S.tube ((invFun S.tube x).1, ψ (invFun S.tube x).2))
        (X ∩ S.tube '' (univ ×ˢ closedBall (0 : ℂ) 1)) := by
      refine hT.continuous.comp_continuousOn ?_
      have hi : ContinuousOn (invFun S.tube) (range S.tube) :=
        hinvc₀
      have hi' := hi.mono (s := range S.tube)
        (t := X ∩ S.tube '' (univ ×ˢ closedBall (0 : ℂ) 1))
        (fun x hx => image_subset_range _ _ hx.2)
      refine (continuous_fst.comp_continuousOn hi').prodMk ?_
      refine ContinuousOn.smul (continuousOn_const.sub (continuousOn_const.div
        (continuous_norm.comp_continuousOn (continuous_snd.comp_continuousOn hi')) ?_))
        (continuous_snd.comp_continuousOn hi')
      rintro _ ⟨hx, ⟨z, v⟩, -, rfl⟩
      simp only [comp_apply, hinv]
      linarith [hXv z v hx]
    intro x hx
    have hu : X ⊆ (X ∩ S.tube '' (univ ×ˢ closedBall (0 : ℂ) 1)) ∪
        (X ∩ (S.tube '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ) := fun x hx => by
      by_cases h : x ∈ S.tube '' (univ ×ˢ ball (0 : ℂ) 1)
      · exact .inl ⟨hx, image_mono (Set.prod_mono le_rfl ball_subset_closedBall) h⟩
      · exact .inr ⟨hx, h⟩
    refine ContinuousWithinAt.mono (ContinuousWithinAt.union ?_ ?_) hu
    · by_cases h : x ∈ S.tube '' (univ ×ˢ closedBall (0 : ℂ) 1)
      · refine (hin x ⟨hx, h⟩).congr (fun y hy => ?_) ?_
        · simp only [push]; rw [if_pos hy.2]
        · simp only [push]; rw [if_pos h]
      · exact continuousWithinAt_of_notMem_closure fun hcl =>
          h (h1.closure_subset (closure_mono inter_subset_right hcl))
    · by_cases h : x ∈ (S.tube '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ
      · exact continuousWithinAt_id.congr (fun y hy => hpush' y hy.2) (hpush' x h)
      · exact continuousWithinAt_of_notMem_closure fun hcl =>
          h (h2.closure_subset (closure_mono inter_subset_right hcl))
  -- back into the domain
  let inv : SphereThree → ℂ := invFunOn B.toSphere (interior B.domain)
  have hinv' : ∀ x ∈ S.planar, inv x ∈ interior B.domain ∧ B.toSphere (inv x) = x := fun x hx =>
    ⟨invFunOn_mem (B.surjOn_planar hx), invFunOn_eq (B.surjOn_planar hx)⟩
  have hBinj : InjOn B.toSphere (interior B.domain) := fun a ha b hb e =>
    congrArg Subtype.val (B.isEmbedding_interior.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) e)
  have hinvc : ContinuousOn inv S.planar := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : S.planar → interior B.domain := fun x => ⟨inv x, (hinv' x x.2).1⟩
    have hg : Continuous g := B.isEmbedding_interior.continuous_iff.2
      (continuous_subtype_val.congr fun x => ((hinv' x x.2).2).symm)
    exact continuous_subtype_val.comp hg
  let onRim : SphereThree → ℂ := fun x =>
    B.rim (dir (invFun S.tube x).2) (ζ ((invFun S.tube x).1, ψ (invFun S.tube x).2),
      c (ψ (invFun S.tube x).2) * (2 * ‖(invFun S.tube x).2‖ - 1))
  let lift : SphereThree → ℂ := fun x => if x ∈ A then onRim x else inv (H (push x))
  have hrad : ∀ z v, S.tube (z, v) ∈ X → ‖v‖ < 1 →
      c (ψ v) * (2 * ‖v‖ - 1) ∈ Ico (0 : ℝ) 1 := fun z v hx hv => by
    have h0 : 0 ≤ 2 * ‖v‖ - 1 := by linarith [hXv z v hx]
    refine ⟨mul_nonneg (hc0 _).le h0, ?_⟩
    have := mul_le_of_le_one_left h0 (hc1 (ψ v) (by rw [hψn v (hXv z v hx)]; linarith))
    linarith
  have hnear : ∀ z v, S.tube (z, v) ∈ X → ‖v‖ < 1 →
      lift (S.tube (z, v)) = onRim (S.tube (z, v)) := fun z v hx hv => by
    by_cases hA : S.tube (z, v) ∈ A
    · simp only [lift]; rw [if_pos hA]
    simp only [lift]
    rw [if_neg hA, hpush z v hv.le, hH]
    have hv0 := hne z v hx.1
    have hu := hpl z v hv0 hx.1
    have hpos : 0 < c (ψ v) * (2 * ‖v‖ - 1) :=
      mul_pos (hc0 _) (by linarith [(hXv z v hx).lt_of_ne fun e => hA ((hAv z v).2 e.symm)])
    have hmem : B.rim (dir v) (ζ (z, ψ v), c (ψ v) * (2 * ‖v‖ - 1)) ∈ interior B.domain :=
      (B.rim_mem_interior_iff _ hu _ _ ⟨by linarith, (hrad z v hx hv).2⟩).2 hpos
    have hval : S.tube (ζ (z, ψ v), c (ψ v) • ψ v) =
        B.toSphere (B.rim (dir v) (ζ (z, ψ v), c (ψ v) * (2 * ‖v‖ - 1))) := by
      rw [B.toSphere_rim _ hu _ _ (hrad z v hx hv), Complex.ofReal_mul, mul_assoc, ← hψ v hv0,
        Complex.real_smul]
    simp only [onRim, hinv]
    rw [hval]
    exact hBinj (hinv' _ (B.mapsTo_planar hmem)).1 hmem (hinv' _ (B.mapsTo_planar hmem)).2
  have hAclosed : IsClosed A :=
    ((isCompact_univ.prod (isCompact_sphere 0 (1 / 2))).image hT.continuous).isClosed
  have hliftc : ContinuousOn lift X := by
    intro x hx
    by_cases h : x ∈ S.tube '' (univ ×ˢ ball (0 : ℂ) 1)
    · obtain ⟨⟨z, v⟩, ⟨-, hv⟩, rfl⟩ := h
      rw [mem_ball_zero_iff] at hv
      have hnb : S.tube '' (univ ×ˢ ball (0 : ℂ) 1) ∈ 𝓝 (S.tube (z, v)) :=
        (hT.isOpenMap _ (isOpen_univ.prod isOpen_ball)).mem_nhds
          ⟨(z, v), ⟨mem_univ _, mem_ball_zero_iff.2 hv⟩, rfl⟩
      rw [← continuousWithinAt_inter hnb]
      refine ContinuousWithinAt.congr ?_ (fun y hy => ?_) (hnear z v hx hv)
      swap
      · obtain ⟨hyX, ⟨z', v'⟩, ⟨-, hv'⟩, rfl⟩ := hy
        exact hnear z' v' hyX (mem_ball_zero_iff.1 hv')
      have hv0 := hne z v hx.1
      have hi : ContinuousAt (invFun S.tube) (S.tube (z, v)) :=
        (hinvc₀).continuousAt (hT.isOpen_range.mem_nhds (mem_range_self _))
      have hi1 : ContinuousAt (fun y => (invFun S.tube y).1) (S.tube (z, v)) := hi.fst
      have hi2 : ContinuousAt (fun y => (invFun S.tube y).2) (S.tube (z, v)) := hi.snd
      have hdirc : ∀ᶠ y in 𝓝[X ∩ S.tube '' (univ ×ˢ ball 0 1)] (S.tube (z, v)),
          dir (invFun S.tube y).2 = dir v := by
        have hcd : ContinuousAt (fun y => ((dir (invFun S.tube y).2 : Circle) : ℂ))
            (S.tube (z, v)) := by
          have he : (fun y => ((dir (invFun S.tube y).2 : Circle) : ℂ)) =ᶠ[𝓝 (S.tube (z, v))]
              fun y => (invFun S.tube y).2 / (‖(invFun S.tube y).2‖ : ℂ) := by
            filter_upwards [hi2.eventually_ne (show (invFun S.tube (S.tube (z, v))).2 ≠ 0 by
              rwa [hinv])] with y hy
            rw [eq_div_iff (by simpa using hy), mul_comm, hdir]
          refine ContinuousAt.congr ?_ he.symm
          exact hi2.div (Complex.continuous_ofReal.continuousAt.comp hi2.norm)
            (by simp [hinv, hv0])
        have hF : IsClosed ((fun u : Circle => (u : ℂ)) ''
            (↑(S.marks.erase (dir v)) : Set Circle)) :=
          ((S.marks.erase _).finite_toSet.image _).isClosed
        filter_upwards [nhdsWithin_le_nhds (hcd.preimage_mem_nhds (hF.isOpen_compl.mem_nhds (by
          rintro ⟨u, hu, e⟩
          rw [hinv] at e
          exact (Finset.mem_erase.1 hu).1 (Circle.ext e)))), self_mem_nhdsWithin] with y hy hyX
        obtain ⟨hyX, ⟨z', v'⟩, -, rfl⟩ := hyX
        by_contra hd
        rw [hinv] at hd
        exact hy ⟨dir (invFun S.tube (S.tube (z', v'))).2, Finset.mem_erase.2
          (by rw [hinv]; exact ⟨hd, hpl z' v' (hne z' v' hyX.1) hyX.1⟩), rfl⟩
      have hψc : ContinuousAt (fun y => ψ (invFun S.tube y).2) (S.tube (z, v)) :=
        (continuousAt_const.sub (continuousAt_const.div hi2.norm (by simp [hinv, hv0]))).smul hi2
      have harg : ContinuousAt (fun y => (ζ ((invFun S.tube y).1, ψ (invFun S.tube y).2),
          c (ψ (invFun S.tube y).2) * (2 * ‖(invFun S.tube y).2‖ - 1))) (S.tube (z, v)) :=
        (hζ.continuousAt.comp (hi1.prodMk hψc)).prodMk
          ((hc.continuousAt.comp hψc).mul
            ((continuousAt_const.mul hi2.norm).sub continuousAt_const))
      have hr : ContinuousAt (B.rim (dir v)) (ζ (z, ψ v), c (ψ v) * (2 * ‖v‖ - 1)) := by
        have hu := hpl z v hv0 hx.1
        have hc' : ContinuousOn (B.rim (dir v)) (univ ×ˢ Ioo (-1 : ℝ) 1) :=
          continuousOn_iff_continuous_domRestrict.2 (B.rim_isOpenEmbedding _ hu).continuous
        exact hc'.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
          ⟨mem_univ _, by linarith [(hrad z v hx hv).1], (hrad z v hx hv).2⟩)
      refine ContinuousWithinAt.congr_of_eventuallyEq
        (hr.comp_of_eq harg (by simp [hinv])).continuousWithinAt ?_ (by simp [onRim, hinv])
      filter_upwards [hdirc] with y hy
      simp [onRim, hy]
    · have hxA : x ∉ A := fun hA => h <| by
        obtain ⟨⟨z, v⟩, -, rfl⟩ := id hA
        exact ⟨(z, v), ⟨mem_univ _, mem_ball_zero_iff.2 (by
          rw [(hAv z v).1 hA]; norm_num)⟩, rfl⟩
      rw [← continuousWithinAt_inter (hAclosed.isOpen_compl.mem_nhds hxA)]
      refine ContinuousWithinAt.congr ?_ (fun y hy => ?_) (by simp only [lift]; rw [if_neg hxA])
      · refine (hinvc (H (push x)) (hHplanar (hpush_planar ⟨hx, hxA⟩))).comp
          (f := fun y => H (push y)) ?_ fun y hy => hHplanar (hpush_planar hy)
        exact (hHc.continuousAt.comp_continuousWithinAt (hXc x hx)).mono inter_subset_left
      · simp only [lift]; rw [if_neg hy.2]
  have hliftA : ∀ z v, S.tube (z, v) ∈ X → ‖v‖ = 1 / 2 →
      lift (S.tube (z, v)) = B.rim (dir v) (ζ (z, 0), 0) ∧ dir v ∈ S.marks := fun z v hx hv => by
    refine ⟨?_, hpl z v (hne z v hx.1) hx.1⟩
    simp only [lift]
    rw [if_pos ((hAv z v).2 hv)]
    have h0 : ψ v = 0 := norm_eq_zero.1 (by rw [hψn v hv.ge, hv]; norm_num)
    simp [onRim, hinv, h0, hv]
  have hliftI : ∀ x ∈ X, x ∉ A → lift x ∈ interior B.domain ∧ B.toSphere (lift x) = H (push x) :=
    fun x hx hA => by
      simp only [lift]
      rw [if_neg hA]
      exact hinv' _ (hHplanar (hpush_planar ⟨hx, hA⟩))
  have hinjOn : InjOn lift X := by
    intro a ha b hb e
    have hfr : ∀ x ∈ X, x ∈ A → lift x ∉ interior B.domain := fun x hx hA => by
      obtain ⟨⟨z, v⟩, -, rfl⟩ := id hA
      obtain ⟨h₁, h₂⟩ := hliftA z v hx ((hAv z v).1 hA)
      rw [h₁, B.rim_mem_interior_iff _ h₂ _ _ ⟨by norm_num, one_pos⟩]
      exact lt_irrefl 0
    by_cases hA : a ∈ A <;> by_cases hB : b ∈ A
    · obtain ⟨⟨z, v⟩, -, rfl⟩ := id hA
      obtain ⟨⟨z', v'⟩, -, rfl⟩ := id hB
      obtain ⟨h₁, h₂⟩ := hliftA z v ha ((hAv z v).1 hA)
      obtain ⟨h₁', h₂'⟩ := hliftA z' v' hb ((hAv z' v').1 hB)
      rw [h₁, h₁'] at e
      have hd := B.rim_inj _ h₂ _ h₂' _ _ e
      rw [hd] at e
      have he := congrArg Subtype.val ((B.rim_isOpenEmbedding _ h₂').injective
        (a₁ := ⟨(ζ (z, 0), (0 : ℝ)), mem_univ _, by norm_num⟩)
        (a₂ := ⟨(ζ (z', 0), (0 : ℝ)), mem_univ _, by norm_num⟩) e)
      have he' : ζ (z, 0) = ζ (z', 0) := congrArg Prod.fst he
      have hz : H (S.tube (z, 0)) = H (S.tube (z', 0)) := by
        rw [hH, hH, smul_zero, he']
      have hz' := congrArg Prod.fst (hT.injective (hHi hz))
      simp only at hz'
      rw [hz', ← hdir v, ← hdir v', hd, (hAv z v).1 hA, (hAv z' v').1 hB]
    · exact absurd (e ▸ (hliftI b hb hB).1) (hfr a ha hA)
    · exact absurd (e ▸ (hliftI a ha hA).1) (hfr b hb hB)
    · have h := hHi (((hliftI a ha hA).2.symm.trans (congrArg B.toSphere e)).trans
        (hliftI b hb hB).2)
      -- the push is injective outside the circles
      by_cases h₁ : a ∈ S.tube '' (univ ×ˢ ball (0 : ℂ) 1) <;>
        by_cases h₂ : b ∈ S.tube '' (univ ×ˢ ball (0 : ℂ) 1)
      · obtain ⟨⟨z, v⟩, ⟨-, hv⟩, rfl⟩ := h₁
        obtain ⟨⟨z', v'⟩, ⟨-, hv'⟩, rfl⟩ := h₂
        rw [mem_ball_zero_iff] at hv hv'
        rw [hpush z v hv.le, hpush z' v' hv'.le] at h
        obtain ⟨rfl, hψe⟩ := Prod.ext_iff.1 (hT.injective h)
        have hn : ‖v‖ = ‖v'‖ := by
          have := congrArg norm hψe
          rw [hψn v (hXv z v ha), hψn v' (hXv z v' hb)] at this
          linarith
        have hne' : 2 * ‖v‖ - 1 ≠ 0 := by
          have := (hXv z v ha).lt_of_ne fun e' => hA ((hAv z v).2 e'.symm)
          linarith
        rw [hψ v (hne z v ha.1), hψ v' (hne z v' hb.1), ← hn] at hψe
        rw [show v = v' from by
          rw [← hdir v, ← hdir v', hn,
            show (dir v : ℂ) = dir v' from mul_left_cancel₀ (mod_cast hne') hψe]]
      · obtain ⟨⟨z, v⟩, ⟨-, hv⟩, rfl⟩ := h₁
        rw [mem_ball_zero_iff] at hv
        rw [hpush z v hv.le, hpush' b h₂] at h
        refine absurd ⟨(z, ψ v), ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, h⟩ h₂
        rw [hψn v (hXv z v ha)]
        linarith
      · obtain ⟨⟨z, v⟩, ⟨-, hv⟩, rfl⟩ := h₂
        rw [mem_ball_zero_iff] at hv
        rw [hpush z v hv.le, hpush' a h₁] at h
        refine absurd ⟨(z, ψ v), ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, h.symm⟩ h₁
        rw [hψn v (hXv z v hb)]
        linarith
      · rwa [hpush' a h₁, hpush' b h₂] at h
  -- read on the sphere
  set E : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    {y | S.collar (y, 0) ∉ S.newTube '' (univ ×ˢ ball 0 (1 / 2))}
  let g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → SphereThree := fun y =>
    invFunOn S.map (coreCircle S.tube)ᶜ (S.collar (y, 0))
  have hnorm : ∀ p : Circle × ℂ, ‖(exchangeCircles p).2‖ = ‖p.2‖ := fun p => by
    simp [exchangeCircles, Circle.norm_coe]
  have hdom : ∀ y ∈ E, y ∈ S.domain := fun y hy => S.mem_domain.2 fun ⟨z, hz⟩ =>
    hy ⟨(z, 0), ⟨mem_univ _, mem_ball_self (by norm_num)⟩, hz⟩
  have hgy : ∀ y ∈ E, g y ∈ S.planar ∧ S.map (g y) = S.collar (y, 0) := fun y hy =>
    ⟨S.range_param.subset ⟨⟨y, hdom y hy⟩, rfl⟩, S.map_param ⟨y, hdom y hy⟩⟩
  have hback : ∀ z v, S.tube (z, v) ∈ S.planar →
      S.map (S.tube (z, v)) = S.newTube (exchangeCircles (z, v)) := fun z v hx =>
    S.gluing.gluing () z v (hne z v hx)
  have hX : ∀ y ∈ E, g y ∈ X := fun y hy => ⟨(hgy y hy).1, fun ⟨⟨z, v⟩, hv, e⟩ => hy <| by
    refine ⟨exchangeCircles (z, v), ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, ?_⟩
    · rw [hnorm]; exact mem_ball_zero_iff.1 hv.2
    · rw [← hback z v (e ▸ (hgy y hy).1), e, (hgy y hy).2]⟩
  have hgA : ∀ y ∈ E,
      (g y ∈ A ↔ S.collar (y, 0) ∈ S.newTube '' (univ ×ˢ closedBall 0 (1 / 2))) := by
    intro y hy
    constructor
    · rintro ⟨⟨z, v⟩, hv, e⟩
      refine ⟨exchangeCircles (z, v), ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
      · rw [hnorm]; exact (mem_sphere_zero_iff_norm.1 hv.2).le
      · rw [← hback z v (e ▸ (hgy y hy).1), e, (hgy y hy).2]
    · rintro ⟨⟨z, a⟩, ⟨-, ha⟩, e⟩
      have hge : 1 / 2 ≤ ‖a‖ := not_lt.1 fun h =>
        hy ⟨(z, a), ⟨mem_univ _, mem_ball_zero_iff.2 h⟩, e⟩
      have hna : ‖a‖ = 1 / 2 := le_antisymm (mem_closedBall_zero_iff.1 ha) hge
      have he : g y = S.tube (exchangeCircles (z, a)) :=
        S.param_eq_tube (x := ⟨y, hdom y hy⟩) (fun h => by simp [h] at hna) e.symm
      exact ⟨exchangeCircles (z, a), ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (by rw [hnorm, hna])⟩,
        he.symm⟩
  have hgc : ContinuousOn g E := by
    have h : ContinuousOn g (S.domain : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
      continuousOn_iff_continuous_domRestrict.2 S.contMDiff_param.continuous
    exact h.mono hdom
  have hgi : InjOn g E := fun a ha b hb e => congrArg Subtype.val
    (S.injective_param (a₁ := ⟨a, hdom a ha⟩) (a₂ := ⟨b, hdom b hb⟩) e)
  refine ⟨lift ∘ g, hliftc.comp hgc hX, hinjOn.comp hgi hX,
    fun y hy => ⟨fun hcl => ?_, fun hcl => ?_⟩⟩
  · obtain ⟨⟨z, v⟩, hv, e⟩ := (hgA y hy).2 hcl
    obtain ⟨h₁, h₂⟩ := hliftA z v (e ▸ hX y hy) (mem_sphere_zero_iff_norm.1 hv.2)
    show lift (g y) ∈ _
    rw [← e, h₁, B.frontier_eq]
    exact mem_iUnion₂.2 ⟨_, h₂, _, rfl⟩
  · have hA : g y ∉ A := fun h => hcl ((hgA y hy).1 h)
    obtain ⟨h₁, h₂⟩ := hliftI _ (hX y hy) hA
    refine ⟨h₁, fun x hx hxy => ⟨push (g y), h₂, ?_⟩⟩
    obtain rfl : x = g y := S.injOn_map hx.1 (hgy y hy).1.1 (hxy.trans (hgy y hy).2.symm)
    by_cases h : g y ∈ S.tube '' (univ ×ˢ ball (0 : ℂ) 1)
    · obtain ⟨⟨z, v⟩, ⟨-, hv⟩, e⟩ := h
      rw [mem_ball_zero_iff] at hv
      have hX' : S.tube (z, v) ∈ X := e ▸ hX y hy
      exact .inr ⟨z, v, ψ v, hv.le, by rw [hψn v (hXv z v hX')]; linarith, e.symm,
        by rw [← e, hpush z v hv.le]⟩
    · exact .inl (hpush' _ h)

end SurgerySphere.Blowup

end Canon.PropertyR

end
