import Canon.Other.Proofs.Knot.SurfaceRatio
import Canon.Other.Proofs.Lemmas.Knot.Tube.BoundarySlopeTransport
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Manifold.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Slope

/-!
# Surfaces in the exterior of a mirror image

The reflection of the three-sphere carries a Seifert-framed tube about a knot, with its discs
reflected, to one about the mirror image, so that an essential surface of slope `r` and ratio `x`
gives one of slope `-r` and the same ratio.
-/

noncomputable section

open Set Metric Topology Filter

namespace Canon

open SphereThree Link

/-- The reflection of the three-sphere in its third coordinate. -/
def sphereFlip : SphereThree ≃ₜ SphereThree where
  toFun q := mk' !₂[q.1 0, q.1 1, -q.1 2, q.1 3] (by simpa using sq_sum_eq_one q)
  invFun q := mk' !₂[q.1 0, q.1 1, -q.1 2, q.1 3] (by simpa using sq_sum_eq_one q)
  left_inv q := Subtype.ext <| by ext i; fin_cases i <;> simp [mk']
  right_inv q := Subtype.ext <| by ext i; fin_cases i <;> simp [mk']
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop

theorem sphereFlip_toSphereThree (p : EuclideanSpace ℝ (Fin 3)) :
    sphereFlip (toSphereThree p) = toSphereThree (zReflection p) :=
  Subtype.ext <| by
    ext i
    fin_cases i <;> simp [sphereFlip, toSphereThree, mk', zReflection, sqLength, neg_div]

theorem ofSphereThree_sphereFlip (q : SphereThree) :
    ofSphereThree (sphereFlip q) = zReflection (ofSphereThree q) := by
  ext i
  fin_cases i <;> simp [sphereFlip, ofSphereThree, mk', zReflection, neg_div]

theorem sphereFlip_eq_northPole_iff (q : SphereThree) :
    sphereFlip q = northPole ↔ q = northPole := by
  rw [eq_northPole_iff, eq_northPole_iff]
  simp [sphereFlip, mk']

theorem Link.sphereImage_mirror (L : Link) :
    L.mirror.sphereImage = sphereFlip '' L.sphereImage := by
  simp only [Link.sphereImage, Link.image, image_iUnion, ← range_comp]
  exact iUnion_congr fun i => congrArg range (funext fun t =>
    (sphereFlip_toSphereThree _).symm)

/-- The reflection in the horizontal plane as linear coordinates. -/
def zReflectionEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := zReflection
      map_add' := fun u v => by ext i; fin_cases i <;> simp [zReflection, add_comm]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [zReflection]
      invFun := zReflection
      left_inv := zReflection_zReflection
      right_inv := zReflection_zReflection }

/-- The reflection of the disc factor of `S¹ × ℂ`. -/
def discFlip : Circle × ℂ ≃ₜ Circle × ℂ :=
  (Homeomorph.refl Circle).prodCongr Complex.conjCLE.toHomeomorph

/-- A tube with the sphere and its disc factor reflected. -/
def mirrorTube (τ : SolidTorus → SphereThree) (p : SolidTorus) : SphereThree :=
  sphereFlip (τ (p.1, ⟨starRingEnd ℂ (p.2 : ℂ), by
    rw [mem_closedBall_zero_iff, RCLike.norm_conj]; exact mem_closedBall_zero_iff.1 p.2.2⟩))

theorem isTube_mirrorTube {τ : SolidTorus → SphereThree} (hτ : IsTube τ) :
    IsTube (mirrorTube τ) := by
  obtain ⟨f, hf, he⟩ := hτ
  exact ⟨sphereFlip ∘ f ∘ discFlip,
    sphereFlip.isOpenEmbedding.comp (hf.comp discFlip.isOpenEmbedding),
    fun p => congrArg sphereFlip (he _)⟩

theorem isOrientationPreservingTube_mirrorTube {τ : SolidTorus → SphereThree}
    (hτ : IsOrientationPreservingTube τ) : IsOrientationPreservingTube (mirrorTube τ) := by
  obtain ⟨f, hf, he, hpos⟩ := hτ
  refine ⟨sphereFlip ∘ f ∘ discFlip,
    sphereFlip.isOpenEmbedding.comp (hf.comp discFlip.isOpenEmbedding),
    fun p => congrArg sphereFlip (he _), fun v hv => ?_⟩
  have hd : ∀ u : EuclideanSpace ℝ (Fin 3), discFlip (Circle.exp (u 0), ⟨u 1, u 2⟩) =
      (Circle.exp (zReflection u 0), ⟨zReflection u 1, zReflection u 2⟩) := fun u =>
    Prod.ext (by simp [discFlip, zReflection])
      (Complex.ext (by simp [discFlip, zReflection]) (by simp [discFlip, zReflection]))
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u =>
    ofSphereThree (f (Circle.exp (u 0), ⟨u 1, u 2⟩))
  have hFeq : (fun u : EuclideanSpace ℝ (Fin 3) =>
      ofSphereThree ((sphereFlip ∘ f ∘ discFlip) (Circle.exp (u 0), ⟨u 1, u 2⟩))) =
      zReflectionEquiv.symm ∘ F ∘ zReflectionEquiv := funext fun u => by
    simp only [Function.comp_apply, hd, ofSphereThree_sphereFlip]
    rfl
  rw [hFeq]
  set w : EuclideanSpace ℝ (Fin 3) := zReflectionEquiv v
  have hw : f (Circle.exp (w 0), ⟨w 1, w 2⟩) ≠ northPole := fun e => hv <| by
    simp only [Function.comp_apply, hd, sphereFlip_eq_northPole_iff]
    exact e
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin 3) =>
      f (Circle.exp (u 0), ⟨u 1, u 2⟩) := by
    refine hf.continuous.comp ((by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin 3) =>
      Circle.exp (u 0)).prodMk ?_)
    have : Continuous fun u : EuclideanSpace ℝ (Fin 3) =>
        ((u 1 : ℂ) + (u 2 : ℂ) * Complex.I) := by fun_prop
    refine this.congr fun u => ?_
    exact (Complex.mk_eq_add_mul_I _ _).symm
  have hnear : ∀ᶠ y in 𝓝 w, f (Circle.exp (y 0), ⟨y 1, y 2⟩) ≠ northPole :=
    hcont.continuousAt.eventually_ne hw
  refine IsOrientationPreservingAt.conj zReflectionEquiv (hpos w hw) ?_ ?_
  · filter_upwards [hnear] with y hy
    exact ContinuousAt.comp (g := ofSphereThree)
      (continuousOn_ofSphereThree.continuousAt (isOpen_compl_singleton.mem_nhds hy))
      hcont.continuousAt
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [hnear, Metric.ball_mem_nhds w Real.pi_pos] with y hy hball hne e
    have h1 : ((Circle.exp (y 0), ⟨y 1, y 2⟩) : Circle × ℂ) =
        (Circle.exp (w 0), ⟨w 1, w 2⟩) := hf.injective (by
      rw [← toSphereThree_ofSphereThree hy, ← toSphereThree_ofSphereThree hw]
      exact congrArg toSphereThree e)
    obtain ⟨h0, h12⟩ := Prod.ext_iff.1 h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h0
    have hb : |y 0 - w 0| < Real.pi := by
      have := (PiLp.norm_apply_le (y - w) 0).trans_lt (mem_ball_iff_norm.1 hball)
      simpa using this
    obtain rfl : m = 0 := by
      have hπ := Real.pi_pos
      rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hb
      by_contra hm0
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      nlinarith
    refine hne ?_
    ext i
    fin_cases i
    · simpa using hm
    · exact congrArg Complex.re h12
    · exact congrArg Complex.im h12

theorem tubeCore_mirrorTube (τ : SolidTorus → SphereThree) :
    tubeCore (mirrorTube τ) = sphereFlip '' tubeCore τ := by
  rw [tubeCore, tubeCore, ← range_comp]
  exact congrArg range (funext fun z => by simp [mirrorTube, SolidTorus.core])

/-- The exterior of a tube and of its mirror image. -/
def mirrorExterior (τ : SolidTorus → SphereThree) :
    knotExterior τ ≃ₜ knotExterior (mirrorTube τ) :=
  sphereFlip.subtype fun q => by
    simp only [tubeExterior, mem_compl_iff, mem_iUnion, mirrorTube]
    refine not_congr (exists_congr fun _ => ⟨?_, ?_⟩)
    · rintro ⟨⟨z, u⟩, hu, rfl⟩
      exact ⟨(z, ⟨starRingEnd ℂ (u : ℂ), by
        rw [mem_closedBall_zero_iff, RCLike.norm_conj]; exact mem_closedBall_zero_iff.1 u.2⟩),
        by simpa [SolidTorus.openPart] using hu,
        congrArg sphereFlip (congrArg τ (Prod.ext rfl (Subtype.ext (starRingEnd_self_apply _))))⟩
    · rintro ⟨⟨z, u⟩, hu, e⟩
      exact ⟨(z, ⟨starRingEnd ℂ (u : ℂ), by
        rw [mem_closedBall_zero_iff, RCLike.norm_conj]; exact mem_closedBall_zero_iff.1 u.2⟩),
        by simpa [SolidTorus.openPart] using hu, sphereFlip.injective e⟩

/-- The reversal of the meridian factor of the torus. -/
def meridianFlip : Torus ≃ₜ Torus :=
  (Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)

theorem boundaryTorus_mirrorTube {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (t : Torus) :
    (isTube_mirrorTube hτ).isTubeFamily.boundaryTorus () (meridianFlip t) =
      mirrorExterior τ (hτ.isTubeFamily.boundaryTorus () t) := by
  refine Subtype.ext (congrArg sphereFlip (congrArg τ ?_))
  refine Prod.ext rfl (Subtype.ext ?_)
  simp only [meridianFlip, SolidTorus.boundaryMap, Homeomorph.coe_prodCongr, Prod.map_snd,
    Homeomorph.coe_inv, Circle.coe_inv_eq_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]

theorem isSeifertFramed_mirrorTube {τ : SolidTorus → SphereThree} (hτ : IsSeifertFramed τ) :
    IsSeifertFramed (mirrorTube τ) := by
  obtain ⟨h, hn⟩ := hτ
  refine ⟨isTube_mirrorTube h, ?_⟩
  let g : C(↥(tubeCore τ)ᶜ, ↥(tubeCore (mirrorTube τ))ᶜ) :=
    ⟨fun q => ⟨sphereFlip q.1, fun hq => q.2 (by
      rw [tubeCore_mirrorTube] at hq
      obtain ⟨x, hx, e⟩ := hq
      exact sphereFlip.injective e ▸ hx)⟩, by fun_prop⟩
  have e : (isTube_mirrorTube h).longitudeLoop = g.comp h.longitudeLoop := by
    refine ContinuousMap.ext fun z => Subtype.ext (congrArg sphereFlip (congrArg τ ?_))
    exact Prod.ext rfl (Subtype.ext (map_one (starRingEnd ℂ)))
  rw [e]
  exact hn.comp g

theorem Slope.IsRepresentedBy.meridianFlip {r : ℚ} {C : Set Torus}
    (h : (Slope.ofRat (r : OnePoint ℚ)).IsRepresentedBy C) :
    (Slope.ofRat ((-r : ℚ) : OnePoint ℚ)).IsRepresentedBy (Canon.meridianFlip '' C) := by
  obtain ⟨hC, e⟩ := h
  obtain ⟨c, hc, hcr, hn⟩ := id hC
  obtain ⟨φ, ⟨F, hF, hF0, hF1⟩, hφC⟩ :
      AreAmbientIsotopic C (range (torusCurve r.num r.den)) := Quotient.exact e
  let i := Canon.meridianFlip
  have hrange : i '' range (torusCurve r.num r.den) =
      range (torusCurve (-r).num (-r).den) := by
    rw [← range_comp]
    refine congrArg range (funext fun z => ?_)
    simp [i, Canon.meridianFlip, torusCurve]
  have hinv : ∀ x, i (i x) = x := fun x => Prod.ext rfl (inv_inv x.2)
  have hiso : AreAmbientIsotopic (i '' C) (range (torusCurve (-r).num (-r).den)) := by
    refine ⟨(i.trans φ).trans i, ⟨(((Homeomorph.refl unitInterval).prodCongr i).trans F).trans
      ((Homeomorph.refl unitInterval).prodCongr i), fun x => hF _, fun x => ?_, fun x => ?_⟩, ?_⟩
    · simp [hF0, hinv]
    · simp [hF1]
    · rw [← hrange, ← hφC, ← image_comp, ← image_comp]
      exact image_congr fun x _ => by simp [hinv]
  refine ⟨⟨(i : C(Torus, Torus)).comp c, i.isEmbedding.comp hc, ?_, fun hnull => hn ?_⟩,
    Quotient.sound hiso⟩
  · rw [ContinuousMap.coe_comp, range_comp, hcr]
    rfl
  · have := hnull.comp_right (i.symm : C(Torus, Torus))
    rwa [show (i.symm : C(Torus, Torus)).comp ((i : C(Torus, Torus)).comp c) = c from
      ContinuousMap.ext fun z => i.symm_apply_apply _] at this

/-- Mirroring a link negates each finite boundary slope. -/
theorem neg_mem_boundarySlopes_mirror {L : Link} {r : ℚ}
    (h : (r : OnePoint ℚ) ∈ boundarySlopes L.sphereImage) :
    ((-r : ℚ) : OnePoint ℚ) ∈ boundarySlopes L.mirror.sphereImage := by
  obtain ⟨τ, hτ, ho, hn, hK, S, hS⟩ := h
  have hτ' := isTube_mirrorTube hτ
  exact ⟨_, hτ', isOrientationPreservingTube_mirrorTube ho, isSeifertFramed_mirrorTube hn,
    by rw [tubeCore_mirrorTube, hK, Link.sphereImage_mirror],
    mirrorExterior τ '' S, hS.image hτ' (mirrorExterior τ) (ψ := meridianFlip)
      (fun C hC => hC.meridianFlip) (boundaryTorus_mirrorTube hτ)⟩

/-- The mirror image of a surface of slope `r` and ratio `x` has slope `-r` and ratio `x`. -/
theorem HasSurfaceOfSlopeAndRatio.mirror {L : Link} {r x : ℚ}
    (h : HasSurfaceOfSlopeAndRatio L.sphereImage r x) :
    HasSurfaceOfSlopeAndRatio L.mirror.sphereImage (-r) x := by
  obtain ⟨τ, hτ, ho, hn, hK, S, hS, rfl⟩ := h
  have hτ' := isTube_mirrorTube hτ
  refine ⟨_, hτ', isOrientationPreservingTube_mirrorTube ho, isSeifertFramed_mirrorTube hn, ?_,
    mirrorExterior τ '' S, hS.image hτ' (mirrorExterior τ) (ψ := meridianFlip)
      (fun C hC => hC.meridianFlip) (boundaryTorus_mirrorTube hτ), ?_⟩
  · rw [tubeCore_mirrorTube, hK, Link.sphereImage_mirror]
  have hχ : eulerCharacteristic (mirrorExterior τ '' S) = eulerCharacteristic S :=
    (eulerCharacteristic_eq_of_homotopyEquiv
      ((mirrorExterior τ).image S).toHomotopyEquiv).symm
  have hpre : hτ'.isTubeFamily.boundaryTorus () ⁻¹' (mirrorExterior τ '' S) =
      meridianFlip '' (hτ.isTubeFamily.boundaryTorus () ⁻¹' S) := by
    ext u
    obtain ⟨t, rfl⟩ := meridianFlip.surjective u
    rw [mem_preimage, boundaryTorus_mirrorTube hτ, (mirrorExterior τ).injective.mem_set_image,
      meridianFlip.injective.mem_set_image, mem_preimage]
  let ψ := (meridianFlip.image (hτ.isTubeFamily.boundaryTorus () ⁻¹' S)).trans
    (Homeomorph.setCongr hpre.symm)
  have hcard : numBoundaryCircles hτ' (mirrorExterior τ '' S) = numBoundaryCircles hτ S :=
    (Nat.card_congr (Equiv.ofBijective ψ.continuous.connectedComponentsMap
      ⟨Function.LeftInverse.injective (g := ψ.symm.continuous.connectedComponentsMap) fun c => by
          obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
          exact congrArg ConnectedComponents.mk (ψ.symm_apply_apply y),
        Function.RightInverse.surjective (g := ψ.symm.continuous.connectedComponentsMap)
            fun c => by
          obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
          exact congrArg ConnectedComponents.mk (ψ.apply_symm_apply y)⟩)).symm
  rw [surfaceRatio, surfaceRatio, hχ, hcard, Rat.neg_den]

end Canon

end
