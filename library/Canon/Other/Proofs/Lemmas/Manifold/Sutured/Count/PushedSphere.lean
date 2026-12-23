import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SphereLevel
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.FaceSides.Trace
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.LevelExtension
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.WindowPush
import Canon.Other.Proofs.Lemmas.Manifold.TubePush

/-!
# The filled edge as a sphere in zero surgery

When the edge of a piece in a window is, off the filled sutures, a sphere less finitely many
points, its pull back by the push of the star closes up in zero surgery to a sphere: two meridian
discs for each filled suture, at the units on the two rays about its direction, with crossings of
opposite signs.

## Main results

* `Canon.Sutured.IsWindowPush.exists_surgerySphere`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

open SlitPush StarPush PropertyR

open BorromeanTubes (squeeze isLocalDiffeomorph_squeeze)

/-- Squeezing is a positive factor along each ray. -/
theorem exists_squeeze_eq {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) :
    ∃ t : ℝ, 0 < t ∧ squeeze ρ w = (t : ℂ) * w := by
  refine ⟨ρ * (√(1 + ‖w‖ ^ 2))⁻¹, by positivity, ?_⟩
  simp [squeeze, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul, mul_assoc]

variable {K : Knot} {W : Window K} {P : Piece SphereThree} {U : Set SphereThree}
  {points : Finset ℂ} {m ρ e : ℝ} {Φ : ℂ → ℂ}

namespace IsWindowPush

/-- The tube of the window squeezed to the radius of the push. -/
abbrev thinTube (W : Window K) (ρ : ℝ) : Circle × ℂ → SphereThree :=
  W.tube ∘ fun q => (q.1, squeeze ρ q.2)

/-- The push of the star of the window. -/
abbrev pullMap (W : Window K) (Φ : ℂ → ℂ) : SphereThree → SphereThree := tubePush W.tube Φ

variable (h : IsWindowPush W P U points m ρ e Φ)
include h

theorem isSeifertFramedTube_thinTube :
    IsSeifertFramedTube (ManifoldOrientation.sphere 3) K.1.sphereImage (thinTube W ρ) :=
  W.seifert.comp_squeeze h.pos_radius

omit h in
theorem coreCircle_thinTube : coreCircle (thinTube W ρ) = coreCircle W.tube := by
  simp [coreCircle, thinTube, BorromeanTubes.squeeze_zero]

omit h in
theorem coreCircle_eq_image {M : Type*} (τ : Circle × ℂ → M) :
    coreCircle τ = τ '' (univ ×ˢ {0}) := by
  ext x
  simp [coreCircle]

theorem bijOn_pullMap : BijOn (pullMap W Φ) (coreCircle W.tube)ᶜ
    (W.tube '' (univ ×ˢ StarPush.star points))ᶜ :=
  coreCircle_eq_image W.tube ▸ bijOn_tubePush W.seifert.1.isOpenEmbedding.injective h.bijOn

theorem isLocalDiffeomorphAt_pullMap {x : SphereThree} (hx : x ∉ coreCircle W.tube) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (pullMap W Φ) x :=
  isLocalDiffeomorphAt_tubePush W.seifert.1.isOpenEmbedding W.seifert.1.isLocalDiffeomorph h.bijOn
    h.eq_self h.contDiffAt h.bijective_fderiv (coreCircle_eq_image W.tube ▸ hx)

theorem bijOn_pullMap_edge : BijOn (pullMap W Φ)
    ((coreCircle W.tube)ᶜ ∩ pullMap W Φ ⁻¹' P.edge) (P.edge \ P.filled) := by
  rw [← h.edge_diff]
  refine ⟨fun x hx => ⟨hx.2, h.bijOn_pullMap.mapsTo hx.1⟩,
    h.bijOn_pullMap.injOn.mono inter_subset_left, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := h.bijOn_pullMap.surjOn hy.2
  exact ⟨x, ⟨hx, hy.1⟩, rfl⟩

theorem contMDiffOn_invFunOn_pullMap [Nonempty SphereThree] :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (invFunOn (pullMap W Φ) (coreCircle W.tube)ᶜ)
      (W.tube '' (univ ×ˢ StarPush.star points))ᶜ := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := h.bijOn_pullMap.surjOn hy
  have ho : IsOpen (coreCircle W.tube)ᶜ :=
    (isCompact_range (W.seifert.1.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  exact (contMDiffAt_invFunOn_of_injOn ho h.bijOn_pullMap.injOn hx
    (h.isLocalDiffeomorphAt_pullMap hx)).1.contMDiffWithinAt

/-- **The filled edge as a sphere in zero surgery.** -/
theorem exists_surgerySphere (F : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (ξ : ↥(P.edge \ P.filled) ≃ₜ ↥(F : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ) {c : ℝ}
    (hc : c ≠ 0) :
    ∃ S : SurgerySphere K, S.tube = thinTube W ρ ∧
      S.planar = (coreCircle W.tube)ᶜ ∩ pullMap W Φ ⁻¹' P.edge ∧
      (∀ u : Circle, u ∈ S.marks ↔ starFunction m points u = 0) ∧
      ∀ u : Circle, ∀ p ∈ points, rayFunction m ((u : ℂ) / p) = 0 →
        (S.markSign u = 1 ↔ 0 < c * ((u : ℂ) / p).im) := by
  classical
  have : Nonempty SphereThree := ⟨W.tube (1, 0)⟩
  set T := thinTube W ρ
  set pull := pullMap W Φ
  set k := starFunction m points
  have hTs := h.isSeifertFramedTube_thinTube
  obtain ⟨hTo, -⟩ := id hTs
  have htubes : IsFramedLinkTubes (ManifoldOrientation.sphere 3) fun _ : Unit => T :=
    ⟨fun _ => (show coreCircle T = K.1.sphereImage from hTo.range_core).symm ▸ hTo,
      Subsingleton.pairwise, inferInstance⟩
  have : CompactSpace SphereThree :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
  obtain ⟨N, ν', ψ, G'⟩ := htubes.exists_isFramedSurgery
  set ν := ν' ()
  have G : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) N.orientation
      (fun _ : Unit => T) (fun _ => ν) ψ := G'
  have hcoreT : coreCircle T = coreCircle W.tube := coreCircle_thinTube
  have hinj : InjOn ψ (coreCircle W.tube)ᶜ := by
    simpa only [iUnion_const, hcoreT] using G.injOn
  have himg : ψ '' (coreCircle W.tube)ᶜ = (coreCircle ν)ᶜ := by
    simpa only [iUnion_const, hcoreT] using G.image_compl
  have hψd : ∀ x ∉ coreCircle W.tube, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x := fun x hx =>
    G.isLocalDiffeomorphAt fun hh => hx (by simpa only [iUnion_const, hcoreT] using hh)
  have hk : ∀ w ≠ 0, ContDiffAt ℝ ∞ k w := fun w hw =>
    contDiffAt_starFunction m (fun p hp => (h.norm_points p hp).1) hw
  have hsq : ∀ w : ℂ, w ≠ 0 → squeeze ρ w ≠ 0 ∧ ‖squeeze ρ w‖ < ρ ∧ k (squeeze ρ w) = k w := by
    intro w hw
    obtain ⟨t, ht, e⟩ := exists_squeeze_eq h.pos_radius w
    exact ⟨e ▸ mul_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') hw,
      BorromeanTubes.norm_squeeze_lt h.pos_radius w, e ▸ starFunction_mul m points ht w⟩
  have hpullT : ∀ θ w, pull (T (θ, w)) = W.tube (θ, Φ (squeeze ρ w)) := fun θ w =>
    tubePush_apply W.seifert.1.isOpenEmbedding.injective θ _
  have hf : ∀ x ∉ coreCircle T, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => P.height (pull x)) x :=
    fun x hx => (P.isCompactSide.contMDiff _).comp x
      (h.isLocalDiffeomorphAt_pullMap (hcoreT ▸ hx)).contMDiffAt
  have hsignT : ∀ θ, ∀ w ≠ 0, (0 < P.height (pull (T (θ, w))) ↔ 0 < k w) ∧
      (P.height (pull (T (θ, w))) = 0 ↔ k w = 0) := by
    intro θ w hw
    obtain ⟨h1, h2, h3⟩ := hsq w hw
    simp only [hpullT]
    rw [← h3]
    exact h.height_sign θ _ h1 h2
  have hcrossT : ∀ θ, ∀ w ≠ 0, k w = 0 → ∃ v, 0 < fderiv ℝ k w v ∧
      0 < fderiv ℝ (fun z => P.height (pull (T (θ, z)))) w v := by
    intro θ w hw h0
    obtain ⟨h1, h2, h3⟩ := hsq w hw
    obtain ⟨v', hv1, hv2⟩ := h.crossing θ _ h1 h2 (h3.trans h0)
    have hd : HasFDerivAt (squeeze ρ) (fderiv ℝ (squeeze ρ) w) w :=
      ((contMDiffAt_iff_contDiffAt.1 (isLocalDiffeomorph_squeeze h.pos_radius.ne' w).contMDiffAt
        ).differentiableAt (by simp)).hasFDerivAt
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (squeeze ρ) w v = v' := by
      have := bijective_differential (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ))
        (isLocalDiffeomorph_squeeze h.pos_radius.ne' w) (by simp)
      rw [← mfderiv_eq_fderiv]
      exact this.2 v'
    refine ⟨v, ?_, ?_⟩
    · have he : k =ᶠ[𝓝 w] k ∘ squeeze ρ :=
        (eventually_ne_nhds hw).mono fun z hz => ((hsq z hz).2.2).symm
      rw [he.fderiv_eq, (((hk _ h1).differentiableAt (by simp)).hasFDerivAt.comp w hd).fderiv]
      show 0 < fderiv ℝ k _ (fderiv ℝ (squeeze ρ) w v)
      rw [hv]
      exact hv1
    · have hH : DifferentiableAt ℝ (fun z => P.height (W.tube (θ, Φ z))) (squeeze ρ w) :=
        (contMDiffAt_iff_contDiffAt.1 ((P.isCompactSide.contMDiff _).comp _
          ((W.contMDiff_tube _).comp _ (contMDiffAt_const.prodMk
            (h.contDiffAt _ h1).contMDiffAt)))).differentiableAt (by simp)
      have hcomp : HasFDerivAt (fun z => P.height (pull (T (θ, z))))
          ((fderiv ℝ (fun z => P.height (W.tube (θ, Φ z))) (squeeze ρ w)).comp
            (fderiv ℝ (squeeze ρ) w)) w := by
        simp only [hpullT]
        exact hH.hasFDerivAt.comp w hd
      rw [hcomp.fderiv]
      show 0 < fderiv ℝ _ _ (fderiv ℝ (squeeze ρ) w v)
      rw [hv]
      exact hv2
  have hregT : ∀ x ∉ coreCircle T, P.height (pull x) = 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => P.height (pull x)) x ≠ 0 := by
    intro x hx h0
    have hp := h.isLocalDiffeomorphAt_pullMap (hcoreT ▸ hx)
    rw [show (fun x => P.height (pull x)) = P.height ∘ pull from rfl,
      mfderiv_comp x ((P.isCompactSide.contMDiff _).mdifferentiableAt (by simp))
        (hp.mdifferentiableAt (by simp))]
    intro hz
    refine P.isCompactSide.regular _ h0 (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨u, hu⟩ := (bijective_differential (I := 𝓡 3) (J := 𝓡 3) hp (by simp)).2 v
    rw [← hu]
    exact DFunLike.congr_fun hz u
  obtain ⟨g₀, hg₀, hreg₀, hsign₀, hnew₀⟩ := G.exists_levelExtension hf hk
    (fun t ht w => starFunction_mul m points ht w) hsignT hcrossT hregT
  -- the function with the wanted sign
  set g : N.carrier → ℝ := fun y => -c * g₀ y
  have hgz : ∀ y, g y = 0 ↔ g₀ y = 0 := fun y => by simp [g, hc]
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g :=
    (contMDiff_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (c := -c)).smul hg₀
  have hgreg : ∀ y, g y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y ≠ 0 := fun y hy hd => by
    have he := ((hg₀ y).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul (-c)
    rw [show g = (-c) • g₀ from rfl, he.mfderiv] at hd
    exact hreg₀ y ((hgz y).1 hy) ((smul_eq_zero.1 hd).resolve_left (neg_ne_zero.2 hc))
  have hedge : ∀ x ∉ coreCircle W.tube, (g (ψ x) = 0 ↔ pull x ∈ P.edge) := fun x hx =>
    (hgz _).trans (hsign₀ x (hcoreT.symm ▸ hx)).2
  have hmem : ∀ u w, g (ν (u, w)) = 0 ↔ k u = 0 := fun u w => (hgz _).trans (hnew₀ u w).2
  have hfin := finite_setOf_starFunction_eq_zero h.pos_slope fun p hp => (h.norm_points p hp).1
  set A : Finset N.carrier := hfin.toFinset.image fun u => ν (u, 0)
  have hA : {y | g y = 0} \ (A : Set N.carrier) = {y | g y = 0} \ coreCircle ν := by
    ext y
    refine and_congr_right fun hy => not_congr ⟨fun hy' => ?_, ?_⟩
    · simp only [A, Finset.coe_image, mem_image] at hy'
      obtain ⟨u, -, rfl⟩ := hy'
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      simp only [A, Finset.coe_image, mem_image]
      exact ⟨u, hfin.mem_toFinset.2 ((hmem u 0).1 hy), rfl⟩
  set push := invFunOn pull (coreCircle W.tube)ᶜ
  have hb := h.bijOn_pullMap_edge
  have hpush : ∀ y ∈ P.edge \ P.filled, push y ∈ (coreCircle W.tube)ᶜ ∧ pull (push y) = y :=
    fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
      exact ⟨invFunOn_mem ⟨x, hx.1, rfl⟩, invFunOn_eq ⟨x, hx.1, rfl⟩⟩
  have hto : ∀ y ∈ P.edge \ P.filled,
      ψ (push y) ∈ {y | g y = 0} \ (A : Set N.carrier) := fun y hy => by
    rw [hA]
    obtain ⟨h1, h2⟩ := hpush y hy
    exact ⟨(hedge _ h1).2 (h2.symm ▸ hy.1), himg.subset (mem_image_of_mem ψ h1)⟩
  have hback : ∀ z ∈ {y | g y = 0} \ (A : Set N.carrier),
      invFunOn ψ (coreCircle W.tube)ᶜ z ∈ (coreCircle W.tube)ᶜ ∩ pull ⁻¹' P.edge ∧
        ψ (invFunOn ψ (coreCircle W.tube)ᶜ z) = z := fun z hz => by
    rw [hA] at hz
    obtain ⟨x, hx, rfl⟩ := himg.symm.subset hz.2
    rw [hinj.leftInvOn_invFunOn hx]
    exact ⟨⟨hx, (hedge x hx).1 hz.1⟩, rfl⟩
  have hpushc : ContinuousOn push (P.edge \ P.filled) :=
    h.contMDiffOn_invFunOn_pullMap.continuousOn.mono (h.edge_diff ▸ fun y hy => hy.2)
  let η : ↥({y | g y = 0} \ (A : Set N.carrier)) ≃ₜ ↥(P.edge \ P.filled) :=
    { toFun := fun z => ⟨pull (invFunOn ψ (coreCircle W.tube)ᶜ z), hb.mapsTo (hback z z.2).1⟩
      invFun := fun y => ⟨ψ (push y), hto y y.2⟩
      left_inv := fun z => Subtype.ext (by
        obtain ⟨h1, h2⟩ := hback z z.2
        show ψ (push (pull _)) = _
        rw [show push (pull _) = _ from h.bijOn_pullMap.injOn.leftInvOn_invFunOn h1.1, h2])
      right_inv := fun y => Subtype.ext (by
        obtain ⟨h1, h2⟩ := hpush y y.2
        show pull (invFunOn ψ _ (ψ (push y))) = y
        rw [hinj.leftInvOn_invFunOn h1, h2])
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun z => ?_) _
        obtain ⟨h1, h2⟩ := hback z z.2
        refine ContinuousAt.comp (h.isLocalDiffeomorphAt_pullMap h1.1).contMDiffAt.continuousAt
          (ContinuousAt.comp (f := Subtype.val) (g := invFunOn ψ (coreCircle W.tube)ᶜ) ?_
            continuous_subtype_val.continuousAt)
        have ho : IsOpen (coreCircle W.tube)ᶜ :=
          (isCompact_range (W.seifert.1.isOpenEmbedding.continuous.comp
            (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
        have := (contMDiffAt_invFunOn_of_injOn ho hinj h1.1 (hψd _ h1.1)).1.continuousAt
        rwa [h2] at this
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun y => ?_) _
        exact ContinuousAt.comp (hψd _ (hpush y y.2).1).contMDiffAt.continuousAt
          (hpushc.domRestrict.continuousAt) }
  obtain ⟨col, hcol, hcold, hrange, hpos⟩ :=
    Chartwise.exists_sphereCollar_of_punctured N.orientation hgs hgreg A F (η.trans ξ)
  let S : SurgerySphere K :=
    { surgered := N
      tube := T
      newTube := ν
      map := ψ
      seifert := hTs
      gluing := G
      collar := col
      collar_isOpenEmbedding := hcol
      collar_isLocalDiffeomorph := hcold
      marks := hfin.toFinset
      newTube_mem_iff := fun z w => by
        rw [hrange, Finite.mem_toFinset]
        exact hmem z w }
  refine ⟨S, rfl, ?_, fun u => hfin.mem_toFinset, fun u p hp hray => ?_⟩
  · ext x
    show x ∈ (coreCircle T)ᶜ ∧ ψ x ∈ range (fun u => col (u, 0)) ↔ _
    rw [hcoreT, hrange]
    exact and_congr_right fun hx => hedge x hx
  · obtain ⟨a, rfl⟩ := Circle.exp_surjective u
    have hu : Circle.exp a ∈ S.marks :=
      hfin.mem_toFinset.2 (starFunction_eq_zero_iff.2 ⟨p, hp, hray⟩)
    obtain ⟨θ, ⟨⟨hθc, hθ⟩, hθne, hθk⟩, haθ⟩ := ((((S.eventually_newTube_sign hu rfl 0).filter_mono
      nhdsWithin_le_nhds).and (eventually_starFunction_sign h.pos_slope
        (fun p hp => (h.norm_points p hp).1) (h.separated _ (Circle.coe_ne_zero _)) hp hray)).and
          (self_mem_nhdsWithin (a := a) (s := Ioi a))).exists
    obtain ⟨⟨x, t⟩, hxt⟩ := hθc
    have hcolh : Function.extend S.collar Prod.snd 0 (S.newTube (Circle.exp θ, 0)) = t := by
      rw [← hxt]
      exact hcol.injective.extend_apply _ _ _
    rw [hcolh, mul_pos_iff_of_pos_right (sub_pos.2 haθ)] at hθ
    have ht : 0 < t ↔ 0 < -c * g₀ (ν (Circle.exp θ, 0)) := by
      rw [← hpos x t]
      exact Iff.of_eq (congrArg (fun y => 0 < g y) hxt)
    have him : ((Circle.exp a : ℂ) / p).im ≠ 0 := fun h' => by
      have hre : 0 < ((Circle.exp a : ℂ) / p).re :=
        not_le.1 fun h'' => (rayFunction_neg_of_re_nonpos m h'').ne hray
      have := (rayFunction_sign h.pos_slope hre).2.1 hray
      rw [h', abs_zero] at this
      exact (mul_pos h.pos_slope hre).ne this
    obtain ⟨hk1, hk2⟩ := hnew₀ (Circle.exp θ) 0
    have hg0 : g₀ (ν (Circle.exp θ, 0)) ≠ 0 := fun h' => hθne (hk2.1 h')
    have hkey : (0 < g₀ (ν (Circle.exp θ, 0)) ↔ ((Circle.exp a : ℂ) / p).im < 0) := hk1.trans hθk
    have hs1 : S.markSign (Circle.exp a) = 1 ↔ 0 < ((S.markSign (Circle.exp a) : ℤ) : ℝ) := by
      rcases Int.units_eq_one_or (S.markSign (Circle.exp a)) with h' | h' <;> rw [h'] <;> norm_num
    rw [hs1, ← hθ, ht]
    generalize ((Circle.exp a : ℂ) / p).im = y at him hkey
    generalize g₀ (ν (Circle.exp θ, 0)) = z at hg0 hkey
    rcases hg0.lt_or_gt with hz | hz
    · have hy : 0 < y := him.lt_or_gt.resolve_left fun h' => hz.not_gt (hkey.2 h')
      constructor <;> intro h' <;> nlinarith
    · have hy : y < 0 := hkey.1 hz
      constructor <;> intro h' <;> nlinarith

end IsWindowPush

end Canon.Sutured

end
