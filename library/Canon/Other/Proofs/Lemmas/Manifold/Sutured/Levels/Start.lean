import Canon.Other.Proofs.Lemmas.Knot.Tube.SmoothSurgeryTransport
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.MinimalSphere.Squeeze
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.SurfaceExterior

/-!
# Maps to the circle that span a knot

A spanning map of a knot is a Seifert framed tube with a map of the complement of the knot to the
circle which in all of the tube is the direction in the normal disc and takes the value one
regularly; the fibre over one is a Seifert surface. The sheet of the exterior of an adapted tube
extends to one, and a diffeomorphism that keeps the orientation and the knot moves one to another.

## Main definitions

* `Canon.Sutured.SpanningMap`, `Canon.Sutured.SpanningMap.transport`

## Main results

* `Canon.Sutured.IsSurfaceExterior.exists_spanningMap`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

open BorromeanTubes (squeeze squeeze_zero)

/-- A Seifert framed tube about the knot and a map of the complement to the circle that in the
tube is the direction in the normal disc and takes the value one regularly. -/
structure SpanningMap (K : Knot) where
  /-- The tube. -/
  tube : Circle × ℂ → SphereThree
  /-- The map to the circle. -/
  angle : SphereThree → ℂ
  seifert : IsSeifertFramedTube (ManifoldOrientation.sphere 3) K.1.sphereImage tube
  contMDiffOn : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ angle K.1.sphereImageᶜ
  norm_eq_one : ∀ x ∉ K.1.sphereImage, ‖angle x‖ = 1
  angle_tube : ∀ z w, w ≠ 0 → angle (tube (z, w)) = w / (‖w‖ : ℂ)
  regular : ∀ x ∉ K.1.sphereImage, angle x = 1 →
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun p => (angle p).im) x ≠ 0

namespace SpanningMap

variable {K : Knot} (S : SpanningMap K)

theorem isOpenEmbedding : IsOpenEmbedding S.tube := S.seifert.1.isOpenEmbedding

theorem isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ S.tube :=
  S.seifert.1.isLocalDiffeomorph

theorem coreCircle_tube : coreCircle S.tube = K.1.sphereImage := S.seifert.1.range_core

theorem tube_mem_iff (z : Circle) (w : ℂ) : S.tube (z, w) ∈ K.1.sphereImage ↔ w = 0 := by
  rw [← S.seifert.1.range_core]
  exact ⟨fun ⟨z', h⟩ => (congrArg Prod.snd (S.isOpenEmbedding.injective h)).symm,
    fun h => ⟨z, by simp only [h]⟩⟩

theorem contMDiffAt_angle {x : SphereThree} (hx : x ∉ K.1.sphereImage) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ S.angle x :=
  S.contMDiffOn.contMDiffAt ((Link.isClosed_sphereImage K.1).isOpen_compl.mem_nhds hx)

/-- The spanning map moved by a diffeomorphism that keeps the orientation and the knot. -/
def transport (D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (hD : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D)
    (hK : D '' K.1.sphereImage = K.1.sphereImage) : SpanningMap K :=
  have hoff : ∀ x ∉ K.1.sphereImage, D.symm x ∉ K.1.sphereImage := fun x hx h =>
    hx (hK.subset ⟨_, h, D.apply_symm_apply x⟩)
  { tube := D ∘ S.tube
    angle := S.angle ∘ D.symm
    seifert := hK ▸ S.seifert.comp_diffeomorph D hD
    contMDiffOn := S.contMDiffOn.comp D.symm.contMDiff.contMDiffOn hoff
    norm_eq_one := fun x hx => S.norm_eq_one _ (hoff x hx)
    angle_tube := fun z w hw => by simp [S.angle_tube z w hw]
    regular := fun x hx h1 h0 => S.regular _ (hoff x hx) h1 <| ContinuousLinearMap.ext fun v => by
      obtain ⟨u, rfl⟩ :=
        (D.symm.mfderivToContinuousLinearEquiv (by simp) x).surjective v
      have h := mfderiv_comp x (g := fun p => (S.angle p).im) (f := D.symm)
        (((Complex.imCLM.contMDiff (n := ∞)).contMDiffAt.comp _
          (S.contMDiffAt_angle (hoff x hx))).mdifferentiableAt (by simp))
        ((D.symm.contMDiff x).mdifferentiableAt (by simp))
      exact DFunLike.congr_fun (h.symm.trans h0) u }

end SpanningMap

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- The meridian sheet of an adapted tube extends to a spanning map whose tube is the part of
radius less than two of that tube. -/
theorem IsSurfaceExterior.exists_spanningMap (hX : IsSurfaceExterior F τ E φ) :
    ∃ S : SpanningMap K, (∀ z w, S.tube (z, w) = toSphereThree (τ (z, squeeze 2 w))) ∧
      ∀ x ∈ E.side, S.angle x = φ x := by
  classical
  set f : Circle × ℂ → SphereThree := toSphereThree ∘ τ with hf
  have hfo : IsOpenEmbedding f := hX.isSeifertFramedTube.1.isOpenEmbedding
  have hfl := hX.isSeifertFramedTube.1.isLocalDiffeomorph
  set O : Set SphereThree := f '' (univ ×ˢ ball 0 2) with hOdef
  set R : SphereThree → ℂ := fun x => (invFun f x).2 / (‖(invFun f x).2‖ : ℂ) with hR
  set A : SphereThree → ℂ := fun x => if x ∈ O then R x else φ x with hAdef
  have hinv : ∀ p, invFun f (f p) = p := leftInverse_invFun hfo.injective
  have hAt : ∀ z w, ‖w‖ < 2 → A (f (z, w)) = w / (‖w‖ : ℂ) := fun z w hw => by
    have h : f (z, w) ∈ O := ⟨(z, w), ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩, rfl⟩
    simp [hAdef, h, hR, hinv]
  -- outside radius one the map is the sheet
  have hU : ∀ x ∉ f '' (univ ×ˢ closedBall 0 (3 / 4)), A x = φ x := fun x hx => by
    by_cases h : x ∈ O
    · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := h
      rw [mem_ball_zero_iff] at hw
      have h34 : 3 / 4 < ‖w‖ := not_le.1 fun h' =>
        hx ⟨(z, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 h'⟩, rfl⟩
      rw [hAt z w hw]
      exact (hX.angle_tube z w (by linarith) hw).symm
    · simp [hAdef, h]
  have hside : ∀ x ∈ E.side, A x = φ x := fun x hx => hU x fun h => by
    rw [hX.side_eq] at hx
    exact hx (image_mono (prod_mono_right (closedBall_subset_ball (by norm_num))) h)
  have hUo : IsOpen (f '' (univ ×ˢ closedBall 0 (3 / 4)))ᶜ :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hfo.continuous).isClosed.isOpen_compl
  have hcases : ∀ x ∉ K.1.sphereImage,
      x ∈ E.side ∨ ∃ z w, ‖w‖ < 1 ∧ w ≠ 0 ∧ x = f (z, w) := fun x hx => by
    by_cases h : x ∈ f '' (univ ×ˢ ball 0 1)
    · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := h
      refine Or.inr ⟨z, w, mem_ball_zero_iff.1 hw, fun h0 => hx ?_, rfl⟩
      rw [← hX.isSeifertFramedTube.1.range_core]
      exact ⟨z, by rw [h0]⟩
    · exact Or.inl (by rwa [hX.side_eq])
  have hRd : ∀ z w, w ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ R (f (z, w)) := fun z w hw0 => by
    have hd : ContDiffAt ℝ ∞ (fun v : ℂ => v / (‖v‖ : ℂ)) w :=
      contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp w
        (contDiffAt_norm ℝ hw0)).inv (by simpa using hw0))
    have hi := (PropertyR.contMDiffOn_invFun_range hfl hfo.injective).contMDiffAt
      (hfo.isOpen_range.mem_nhds ⟨(z, w), rfl⟩)
    refine ContMDiffAt.comp (g := fun v : ℂ => v / (‖v‖ : ℂ))
      (f := fun y => (invFun f y).2) _ ?_ (hi.snd)
    rw [show (invFun f (f (z, w))).2 = w by rw [hinv]]
    exact hd.contMDiffAt
  refine ⟨{
    tube := f ∘ fun q : Circle × ℂ => (q.1, squeeze 2 q.2)
    angle := A
    seifert := hX.isSeifertFramedTube.comp_squeeze two_pos
    contMDiffOn := fun x hx => ?_
    norm_eq_one := fun x hx => ?_
    angle_tube := fun z w hw => ?_
    regular := fun x hx h1 => ?_ }, fun z w => rfl, hside⟩
  · refine (?_ : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ A x).contMDiffWithinAt
    rcases hcases x hx with h | ⟨z, w, hw, hw0, rfl⟩
    · refine (hX.isSheet.contMDiff x).congr_of_eventuallyEq ?_
      filter_upwards [hUo.mem_nhds fun h' => by
        rw [hX.side_eq] at h
        exact h (image_mono (prod_mono_right (closedBall_subset_ball (by norm_num))) h')] with y hy
      exact hU y hy
    · have hR' : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ R (f (z, w)) := hRd z w hw0
      refine hR'.congr_of_eventuallyEq ?_
      filter_upwards [(hfo.isOpenMap _ (isOpen_univ.prod isOpen_ball)).mem_nhds
        (show f (z, w) ∈ O from ⟨(z, w), ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith)⟩, rfl⟩)]
        with y hy
      simp [hAdef, show y ∈ O from hy]
  · rcases hcases x hx with h | ⟨z, w, hw, hw0, rfl⟩
    · rw [hside x h]; exact hX.isSheet.norm_eq_one x h
    · rw [hAt z w (by linarith)]
      simp [hw0]
  · show A (f (z, squeeze 2 w)) = _
    rw [hAt _ _ (BorromeanTubes.norm_squeeze_lt two_pos w)]
    have hpos : (0 : ℝ) < 2 * (√(1 + ‖w‖ ^ 2))⁻¹ := by positivity
    have hs : squeeze 2 w = (2 * (√(1 + ‖w‖ ^ 2))⁻¹ : ℝ) • w := by
      rw [squeeze, OpenPartialHomeomorph.univUnitBall_apply, smul_smul]
    rw [hs, norm_smul, Real.norm_of_nonneg hpos.le, Complex.real_smul,
      Complex.ofReal_mul (2 * (√(1 + ‖w‖ ^ 2))⁻¹) ‖w‖, mul_div_mul_left]
    exact_mod_cast hpos.ne'
  · rcases hcases x hx with h | ⟨z, w, hw, hw0, rfl⟩
    · have hev : (fun p => (A p).im) =ᶠ[𝓝 x] fun p => (φ p).im := by
        filter_upwards [hUo.mem_nhds fun h' => by
          rw [hX.side_eq] at h
          exact h (image_mono (prod_mono_right (closedBall_subset_ball (by norm_num))) h')]
        with y hy
        rw [hU y hy]
      rw [hev.mfderiv_eq]
      exact hX.isSheet.regular x h ((hside x h).symm.trans h1)
    · intro h0
      -- along the circle through the point the imaginary part climbs at speed one
      have hdir : w / (‖w‖ : ℂ) = 1 := (hAt z w (by linarith)).symm.trans h1
      set γ : ℝ → SphereThree := fun t => f (z, (Circle.exp t : ℂ) * w) with hγ
      have hγ0 : γ 0 = f (z, w) := by simp [γ]
      have hγd : MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ 0 := by
        refine (hfl.contMDiff.mdifferentiableAt (by simp)).comp 0
          (mdifferentiableAt_const.prodMk (DifferentiableAt.mdifferentiableAt ?_))
        simp only [Circle.coe_exp]
        fun_prop
      have hsin : (fun t => ((A (γ t)).im : ℝ)) = Real.sin := funext fun t => by
        have hn : ‖(Circle.exp t : ℂ) * w‖ = ‖w‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
        rw [show A (γ t) = _ from hAt z _ (hn ▸ (by linarith)), hn, mul_div_assoc, hdir, mul_one,
          Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      have hev : A =ᶠ[𝓝 (f (z, w))] R := by
        filter_upwards [(hfo.isOpenMap _ (isOpen_univ.prod isOpen_ball)).mem_nhds
          (show f (z, w) ∈ O from
            ⟨(z, w), ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith)⟩, rfl⟩)] with y hy
        simp [hAdef, show y ∈ O from hy]
      have hAd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun p => (A p).im) (γ 0) := by
        rw [hγ0]
        have hR' : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ R (f (z, w)) := hRd z w hw0
        exact ((Complex.imCLM.contMDiff (n := ∞)).contMDiffAt.comp _
          (hR'.congr_of_eventuallyEq hev)).mdifferentiableAt (by simp)
      have h := hasDerivAt_mfderiv_curve hAd hγd
      have hu := h.unique (hsin ▸ Real.hasDerivAt_sin 0)
      rw [Real.cos_zero, hγ0, h0] at hu
      exact (zero_ne_one' ℝ) hu

end Canon.Sutured

end
