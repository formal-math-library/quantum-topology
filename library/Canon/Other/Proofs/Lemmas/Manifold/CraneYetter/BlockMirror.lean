import Canon.Other.Proofs.Lemmas.Knot.GridJoin.Radial
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockShadow

/-!
# The mirror image of a block

The reflection `x ↦ 64 - x` of space carries the fingers of a block to themselves in reverse
order. With the arcs traversed backwards it turns the arcs, the shadow and the picture of a
positive block into those of a negative one, with the coordinates at the ends of the fingers
mirrored and the angles round the tubes kept.

## Main results

* `Canon.CraneYetter.exists_negative_block`: a negative block from a positive one.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The reflection of space that turns the fingers of a block round. -/
def blockMirror : E ≃ₜ E where
  toFun p := !₂[64 - p 0, p 1, p 2]
  invFun p := !₂[64 - p 0, p 1, p 2]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop

theorem blockMirror_apply (p : E) : blockMirror p = !₂[64 - p 0, p 1, p 2] := rfl

/-- The reflection keeps heights. -/
theorem blockMirror_apply_one (p : E) : blockMirror p 1 = p 1 := by simp [blockMirror_apply]

/-- The reflection reverses the shadow. -/
theorem groundPoint_blockMirror (p : E) :
    groundPoint (blockMirror p) = (64 - (groundPoint p).1, (groundPoint p).2) := by
  simp [blockMirror_apply, groundPoint]

/-- At a finger the reflection is the mirror of the coordinates at the opposite finger. -/
theorem blockMirror_fingerPoint (k : Fin 5) (x : ℂ × ℝ) :
    blockMirror (fingerPoint k x) = fingerPoint k.rev (fingerMirror x) := by
  ext i
  fin_cases i <;> fin_cases k <;>
    simp [blockMirror_apply, fingerPoint, fingerMirror, Fin.rev] <;> ring

theorem cast_rev_finger (k : Fin 5) : ((k.rev : ℕ) : ℝ) = 4 - (k : ℕ) := by
  fin_cases k <;> norm_num [Fin.rev]

theorem fingerMirror_fingerMirror (x : ℂ × ℝ) : fingerMirror (fingerMirror x) = x := by
  simp [fingerMirror]

/-- The mirror of the finger coordinates keeps the distance from the axis and the height. -/
theorem norm_fingerMirror (x : ℂ × ℝ) :
    ‖(fingerMirror x).1‖ = ‖x.1‖ ∧ (fingerMirror x).2 = x.2 := by simp [fingerMirror]

/-- The reflection carries a set of finger coordinates defined by the distance from the axis and
the height to the same set at the opposite finger. -/
theorem blockMirror_image_finger (k : Fin 5) (P : ℝ → ℝ → Prop) :
    blockMirror '' (fingerPoint k '' {x | P ‖x.1‖ x.2}) =
      fingerPoint k.rev '' {x | P ‖x.1‖ x.2} := by
  rw [image_image]
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fingerMirror x, by simpa [norm_fingerMirror] using hx,
      (blockMirror_fingerPoint k x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fingerMirror x, by simpa [norm_fingerMirror] using hx, by
      simp only [blockMirror_fingerPoint, fingerMirror_fingerMirror]⟩

theorem blockMirror_modelCone (k : Fin 5) : blockMirror '' modelCone k = modelCone k.rev :=
  blockMirror_image_finger k fun r u => r < sideSign false * u - 1 / 2 ∧ sideSign false * u < 1

theorem blockMirror_modelConeBoundary (k : Fin 5) :
    blockMirror '' modelConeBoundary k = modelConeBoundary k.rev :=
  blockMirror_image_finger k fun r u =>
    r ≤ sideSign false * u - 1 / 2 ∧ sideSign false * u ≤ 1 ∧
      (r = sideSign false * u - 1 / 2 ∨ sideSign false * u = 1)

/-- A curve reflected and traversed backwards. -/
def mirrorCurve (γ : ℝ → E) (s : ℝ) : E := blockMirror (γ (1 - s))

theorem contDiff_mirrorCurve {γ : ℝ → E} (h : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (mirrorCurve γ) := by
  have h' : ContDiff ℝ ∞ fun s : ℝ => γ (1 - s) := h.comp (contDiff_const.sub contDiff_id)
  refine contDiff_piLp' 2 fun i => ?_
  have := contDiff_piLp 2 |>.1 h'
  fin_cases i <;> simp [mirrorCurve, blockMirror_apply] <;>
    first | exact contDiff_const.sub (this 0) | exact this 1 | exact this 2

/-- The velocity of the reflected curve. -/
theorem hasDerivAt_mirrorCurve {γ : ℝ → E} (h : Differentiable ℝ γ) (s : ℝ) :
    HasDerivAt (mirrorCurve γ)
      !₂[deriv γ (1 - s) 0, -deriv γ (1 - s) 1, -deriv γ (1 - s) 2] s := by
  have h0 := hasDerivAt_pi.1 ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).hasFDerivAt
    |>.comp_hasDerivAt _ (h (1 - s)).hasDerivAt)
  have h1 : ∀ i, HasDerivAt (fun r => γ (1 - r) i) (-deriv γ (1 - s) i) s := fun i => by
    simpa [Function.comp_def] using (h0 i).scomp s ((hasDerivAt_id' s).const_sub 1)
  have hp : HasDerivAt (fun r => fun i => mirrorCurve γ r i)
      ![deriv γ (1 - s) 0, -deriv γ (1 - s) 1, -deriv γ (1 - s) 2] s :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i <;> simp [mirrorCurve, blockMirror_apply]
      · simpa using (h1 0).const_sub 64
      · exact h1 1
      · exact h1 2
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt s hp

theorem deriv_mirrorCurve {γ : ℝ → E} (h : Differentiable ℝ γ) (s : ℝ) :
    deriv (mirrorCurve γ) s = !₂[deriv γ (1 - s) 0, -deriv γ (1 - s) 1, -deriv γ (1 - s) 2] :=
  (hasDerivAt_mirrorCurve h s).deriv

/-- The tube of the reflected curve is the reflection of the tube, with the same angles. -/
theorem ribbonTube_mirrorCurve {γ : ℝ → E} (h : Differentiable ℝ γ) (p : ℝ × ℂ) :
    ribbonTube (mirrorCurve γ) p = blockMirror (ribbonTube γ (1 - p.1, p.2)) := by
  ext i
  fin_cases i <;>
    simp [ribbonTube, shadowNormal, deriv_mirrorCurve h, mirrorCurve, blockMirror_apply]
  ring

/-- The derivative of a differentiable involution is bijective. -/
theorem bijective_fderiv_of_involutive {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → F} (hf : Differentiable ℝ f) (h : Function.Involutive f) (x : F) :
    Function.Bijective (fderiv ℝ f x) := by
  have key : ∀ y, (fderiv ℝ f (f y)).comp (fderiv ℝ f y) = ContinuousLinearMap.id ℝ F := fun y => by
    rw [← fderiv_comp y (hf _) (hf y), h.comp_self, fderiv_id]
  refine ⟨Function.LeftInverse.injective (g := fderiv ℝ f (f x)) fun v => ?_,
    Function.RightInverse.surjective (g := fderiv ℝ f (f x)) fun v => ?_⟩
  · exact DFunLike.congr_fun (key x) v
  · have := DFunLike.congr_fun (key (f x)) v
    rwa [h x] at this

/-- The tube of the reflected curve is immersed where the tube is. -/
theorem bijective_fderiv_ribbonTube_mirrorCurve {γ : ℝ → E} (h : Differentiable ℝ γ) (p : ℝ × ℂ)
    (hp : Function.Bijective (fderiv ℝ (ribbonTube γ) (1 - p.1, p.2))) :
    Function.Bijective (fderiv ℝ (ribbonTube (mirrorCurve γ)) p) := by
  have hd : DifferentiableAt ℝ (ribbonTube γ) (1 - p.1, p.2) := by
    by_contra hn
    obtain ⟨v, hv⟩ := hp.2 !₂[1, 0, 0]
    simp [fderiv_zero_of_not_differentiableAt hn] at hv
    simpa using congrArg (fun q : E => q 0) hv
  have hB : Differentiable ℝ blockMirror := by
    change Differentiable ℝ fun q : E => !₂[64 - q 0, q 1, q 2]
    refine (contDiff_piLp' 2 (n := 1) fun i => ?_).differentiable one_ne_zero
    fin_cases i <;> simp <;> fun_prop
  have hS : Differentiable ℝ fun q : ℝ × ℂ => (1 - q.1, q.2) := by fun_prop
  have e : ribbonTube (mirrorCurve γ) =
      (blockMirror ∘ ribbonTube γ) ∘ fun q : ℝ × ℂ => (1 - q.1, q.2) :=
    funext (ribbonTube_mirrorCurve h)
  rw [e, fderiv_comp p ((hB _).comp _ hd) (hS p), fderiv_comp _ (hB _) hd]
  exact ((bijective_fderiv_of_involutive hB blockMirror.left_inv _).comp hp).comp
    (bijective_fderiv_of_involutive hS (fun q => by simp) p)

/-- The ten arcs reflected, traversed backwards. -/
def BlockArcs.mirror (B : BlockArcs) : BlockArcs where
  arc j := mirrorCurve (B.arc j)
  endAt j e := ((B.endAt j !e).1.rev, (B.endAt j !e).2.rev)
  bijective_endAt := by
    have h1 : Function.Bijective fun p : Fin 10 × Bool => B.endAt p.1 !p.2 :=
      B.bijective_endAt.comp (Function.Involutive.bijective
        (f := fun p : Fin 10 × Bool => (p.1, !p.2)) fun p => by simp)
    exact (Fin.rev_bijective.prodMap Fin.rev_bijective).comp h1
  contDiff_arc j := contDiff_mirrorCurve (B.contDiff_arc j)
  shadow_regular j s := by
    rw [deriv_mirrorCurve ((B.contDiff_arc j).differentiable (by simp))]
    simpa using B.shadow_regular j (1 - s)
  arc_before j s hs := by
    have h := (strandPlace_rev (B.endAt j true).2)
    rw [mirrorCurve, B.arc_after j (1 - s) (by linarith)]
    ext i
    fin_cases i <;>
      simp [blockMirror_apply, h.1, h.2, cast_rev_finger, -Fin.val_rev] <;> ring
  arc_after j s hs := by
    have h := (strandPlace_rev (B.endAt j false).2)
    rw [mirrorCurve, B.arc_before j (1 - s) (by linarith)]
    ext i
    fin_cases i <;>
      simp [blockMirror_apply, h.1, h.2, cast_rev_finger, -Fin.val_rev] <;> ring
  arc_mem j s hs := by
    obtain ⟨⟨a, b⟩, c, d⟩ := B.arc_mem j (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [mirrorCurve, blockMirror_apply] <;>
      first | linarith | exact c | exact d
  ribbonTube_inj j j' p p' hp hp' e := by
    have hd := fun i => (B.contDiff_arc i).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    rw [ribbonTube_mirrorCurve (hd j), ribbonTube_mirrorCurve (hd j')] at e
    obtain ⟨h1, h2⟩ := B.ribbonTube_inj j j' (1 - p.1, p.2) (1 - p'.1, p'.2) hp hp'
      (blockMirror.injective e)
    simp only [Prod.mk.injEq] at h2
    exact ⟨h1, Prod.ext (by linarith [h2.1]) h2.2⟩
  deriv_bijective_ribbonTube j p hp :=
    bijective_fderiv_ribbonTube_mirrorCurve ((B.contDiff_arc j).differentiable (by simp)) p
      (B.deriv_bijective_ribbonTube j (1 - p.1, p.2) hp)

/-- The reflected tubes. -/
theorem BlockArcs.cutTubes_mirror (B : BlockArcs) :
    B.mirror.cutTubes = blockMirror '' B.cutTubes := by
  have hd := fun i => (B.contDiff_arc i).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  ext x
  constructor
  · rintro ⟨h1, j, p, hp, rfl⟩
    refine ⟨ribbonTube (B.arc j) (1 - p.1, p.2), ⟨?_, j, (1 - p.1, p.2), hp, rfl⟩,
      (ribbonTube_mirrorCurve (hd j) p).symm⟩
    change ribbonTube (mirrorCurve (B.arc j)) p 1 ≤ _ at h1
    rwa [ribbonTube_mirrorCurve (hd j), blockMirror_apply_one] at h1
  · rintro ⟨-, ⟨h1, j, p, hp, rfl⟩, rfl⟩
    refine ⟨by rwa [blockMirror_apply_one], j, (1 - p.1, p.2), hp, ?_⟩
    change ribbonTube (mirrorCurve (B.arc j)) _ = _
    rw [ribbonTube_mirrorCurve (hd j)]
    simp

/-- A picture reflected is a picture of the reflected block, the faces in reverse order and their
coordinates mirrored. -/
theorem BlockPicture.nonempty_mirror {B : BlockArcs} {X : Type*} [TopologicalSpace X] {R : Set X}
    {face : Fin 5 → Set X} {faceCoord : Fin 5 → X → ℂ × ℝ} {rim : Fin 10 → Set X}
    {angle : Fin 10 → X → Circle} (P : BlockPicture B R face faceCoord rim angle) :
    Nonempty (BlockPicture B.mirror R (fun k => face k.rev)
      (fun k y => fingerMirror (faceCoord k.rev y)) rim angle) := by
  obtain ⟨Ω, hΩ⟩ := SphereThree.exists_homeomorph_extend blockMirror
  have himg : ∀ A : Set E, Ω '' (toSphereThree '' A) = toSphereThree '' (blockMirror '' A) :=
    fun A => by simp only [image_image, hΩ]
  have hd := fun i => (B.contDiff_arc i).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  refine ⟨{ picture := Ω ∘ P.picture
            continuousOn_picture := Ω.continuous.comp_continuousOn P.continuousOn_picture
            injOn_picture := Ω.injective.injOn.comp P.injOn_picture (mapsTo_univ _ _)
            image_picture := ?_
            mem_face_iff := fun k y hy => ?_
            picture_face := fun k y hy => ?_
            mem_rim_iff := fun j y hy => ?_
            picture_rim := fun j y hy => ?_ }⟩
  · rw [image_comp, P.image_picture, image_compl_eq Ω.bijective, himg, image_union, image_iUnion,
      B.cutTubes_mirror]
    congr 3
    simp only [blockMirror_modelCone]
    exact (Fin.rev_surjective.iUnion_comp modelCone)
  · rw [P.mem_face_iff k.rev y hy, Function.comp_apply, ← Ω.injective.mem_set_image, himg,
      blockMirror_modelConeBoundary, Fin.rev_rev]
  · rw [Function.comp_apply, P.picture_face k.rev y hy, hΩ, blockMirror_fingerPoint, Fin.rev_rev]
  · rw [P.mem_rim_iff j y hy]
    change _ ↔ ∃ p : ℝ × ℂ, ‖p.2‖ = 1 ∧ ribbonTube (mirrorCurve (B.arc j)) p 1 ≤ 24 - 1 / 16 ∧
      Ω (P.picture y) = toSphereThree (ribbonTube (mirrorCurve (B.arc j)) p)
    constructor
    · rintro ⟨p, hp, h1, h2⟩
      refine ⟨(1 - p.1, p.2), hp, ?_, ?_⟩ <;> rw [ribbonTube_mirrorCurve (hd j)]
      · simpa [blockMirror_apply_one] using h1
      · simp [h2, hΩ]
    · rintro ⟨p, hp, h1, h2⟩
      rw [ribbonTube_mirrorCurve (hd j)] at h1 h2
      exact ⟨(1 - p.1, p.2), hp, by simpa [blockMirror_apply_one] using h1,
        Ω.injective (h2.trans (hΩ _).symm)⟩
  · obtain ⟨s, hs⟩ := P.picture_rim j y hy
    refine ⟨1 - s, ?_⟩
    change Ω (P.picture y) = toSphereThree (ribbonTube (mirrorCurve (B.arc j)) _)
    rw [ribbonTube_mirrorCurve (hd j), hs, hΩ]
    simp

/-- The reflected arcs have the shadow of the other sign. -/
theorem HasBlockShadow.mirror {b : Bool} {B : BlockArcs} (h : HasBlockShadow b B) :
    HasBlockShadow (!b) B.mirror := by
  have hg : ∀ j s, groundPoint (B.mirror.arc j s) =
      (64 - (groundPoint (B.arc j (1 - s))).1, (groundPoint (B.arc j (1 - s))).2) := fun j s =>
    groundPoint_blockMirror _
  have hinj : ∀ j j' s t, groundPoint (B.mirror.arc j s) = groundPoint (B.mirror.arc j' t) ↔
      groundPoint (B.arc j (1 - s)) = groundPoint (B.arc j' (1 - t)) := fun j j' s t => by
    simp [hg, Prod.ext_iff]
  have hd : ∀ j s, deriv (fun r => groundPoint (B.mirror.arc j r)) (1 - s) =
      ((deriv (fun r => groundPoint (B.arc j r)) s).1,
        -(deriv (fun r => groundPoint (B.arc j r)) s).2) := fun j s => by
    have h1 : DifferentiableAt ℝ (fun r => groundPoint (B.arc j r)) s := by
      have := (B.contDiff_arc j).differentiable (by simp) s
      unfold groundPoint
      fun_prop
    have h2 := h1.hasDerivAt
    rw [show s = 1 - (1 - s) by ring] at h2
    have h3 := h2.scomp (1 - s) ((hasDerivAt_id' (1 - s)).const_sub 1)
    have h4 : HasDerivAt (fun r => groundPoint (B.mirror.arc j r))
        ((deriv (fun r => groundPoint (B.arc j r)) s).1,
          -(deriv (fun r => groundPoint (B.arc j r)) s).2) (1 - s) := by
      simp only [hg]
      have e1 := (hasFDerivAt_fst.comp_hasDerivAt (1 - s) h3).const_sub 64
      have e2 := hasFDerivAt_snd.comp_hasDerivAt (1 - s) h3
      simpa using e1.prodMk e2
    exact h4.deriv
  have hcross : ∀ u v : ℝ × ℝ, Link.planeCross (u.1, -u.2) (v.1, -v.2) = -Link.planeCross u v :=
    fun u v => by simp [Link.planeCross]; ring
  refine ⟨fun c => ?_, fun j j' s t e => ?_, fun j c c' hsub i i' s s' t t' hc hc' e e' => ?_,
    fun j j' s t s' t' hj e e' => ?_⟩
  · obtain ⟨s, t, hs, ht, e, hz, hsign, hne⟩ := h.crossing c
    refine ⟨1 - s, 1 - t, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_, ?_, ?_, ?_⟩
    · rw [hinj]; simpa using e
    · simpa [BlockArcs.mirror, mirrorCurve, blockMirror_apply] using hz
    · rw [hd, hd, hcross, neg_pos]
      constructor
      · intro hlt
        have : crossingLeft b c = false := Bool.eq_false_iff.2 fun ht =>
          absurd (hsign.2 ht) (not_lt.2 hlt.le)
        revert this
        cases b <;> simp [crossingLeft]
      · intro ht
        have hf : crossingLeft b c = false := by
          revert ht
          cases b <;> simp [crossingLeft]
        exact lt_of_le_of_ne (not_lt.1 fun hp => by simp [hsign.1 hp] at hf) hne
    · rw [hd, hd, hcross, neg_ne_zero]; exact hne
  · rcases h.only j j' (1 - s) (1 - t) ((hinj j j' s t).1 e) with ⟨hj, hst⟩ | ⟨c, hc, hs⟩
    · exact .inl ⟨hj, by linarith⟩
    · exact .inr ⟨c, hc, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  · have := h.ordered j c c' hsub i i' (1 - s) (1 - s') (1 - t) (1 - t') hc hc'
      ((hinj _ _ s t).1 e) ((hinj _ _ s' t').1 e')
    cases b <;> simp at this ⊢ <;> linarith
  · obtain ⟨h1, h2⟩ := h.unique j j' _ _ _ _ hj ((hinj _ _ s t).1 e) ((hinj _ _ s' t').1 e')
    exact ⟨by linarith, by linarith⟩

/-- A negative block from a positive one, with the same chart of the faces and the same angles. -/
theorem exists_negative_block {c d : ℝ} {B : BlockArcs} (hB : B.endAt = arcEnd true)
    (hS : HasBlockShadow true B) (H : (Fin 4 → ℝ) → ℂ × ℝ) {angle : Fin 10 → (Fin 5 → ℝ) → Circle}
    (P : BlockPicture B (blockExterior (ι := Fin 5) c d) (blockFaceSet true)
      (fun k y => if fingerSign true k then H (y ∘ (fingerFace true k).succAbove)
        else fingerMirror (H (y ∘ (fingerFace true k).succAbove))) blockRim angle) :
    ∃ B' : BlockArcs, B'.endAt = arcEnd false ∧ HasBlockShadow false B' ∧
      Nonempty (BlockPicture B' (blockExterior (ι := Fin 5) c d) (blockFaceSet false)
        (fun k y => if fingerSign false k then H (y ∘ (fingerFace false k).succAbove)
          else fingerMirror (H (y ∘ (fingerFace false k).succAbove))) blockRim angle) := by
  refine ⟨B.mirror, ?_, hS.mirror, ?_⟩
  · funext j e
    simp [BlockArcs.mirror, hB, arcEnd]
  · have hface : ∀ k, fingerFace false k = fingerFace true k.rev ∧
        fingerSign false k = !fingerSign true k.rev := by decide
    have h1 : (fun k => blockFaceSet true k.rev) = blockFaceSet false := funext fun k => by
      simp only [blockFaceSet, (hface k).1]
    have h2 : (fun (k : Fin 5) (y : Fin 5 → ℝ) => fingerMirror
        (if fingerSign true k.rev then H (y ∘ (fingerFace true k.rev).succAbove)
          else fingerMirror (H (y ∘ (fingerFace true k.rev).succAbove)))) =
        fun k y => if fingerSign false k then H (y ∘ (fingerFace false k).succAbove)
          else fingerMirror (H (y ∘ (fingerFace false k).succAbove))
          := funext fun k => funext fun y => by
      rw [(hface k).1, (hface k).2]
      cases fingerSign true k.rev <;> simp [fingerMirror_fingerMirror]
    have := P.nonempty_mirror
    rwa [h1, h2] at this

end Canon.CraneYetter

end
