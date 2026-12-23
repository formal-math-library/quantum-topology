/-
The absolute signs under biholomorphisms of the surface.
-/
import Canon.Lemmas.FloerApplications.Signs.Proofs.CoordinateBiholomorph
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.DiscSigns

/-!
# Absolute signs and biholomorphisms

A biholomorphism of two surfaces carries the velocities of circles to those of their images.  So it
carries the common points of two tori with their permutations and ratios, and the rigid frames.  The
discs have the same absolute orientations as their images.

## Main results

* `RefinedNotions.SignedNaturality.crossingFrame_comp`: the frames at the common points are the same.
* `RefinedNotions.SignedNaturality.sign_discOrientation_comp`: so are the absolute orientations.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModuliTransport
open FarFloer.Signs FarFloer.Sutured FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Transport (derivFactor_ne_zero realMap symMap_mk)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  (τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') {a b c : Fin d → Circle → S} {L L' U U' : Set (Fin d → Circle → S)}

omit [Nonempty S] [Nonempty S'] in
/-- The images of disjoint embedded circles are such circles. -/
theorem isCurveFamily_comp (hc : IsCurveFamily c) : IsCurveFamily fun k => τ ∘ c k where
  injective k := τ.injective.comp (hc.injective k)
  disjoint i j hij := by
    simp only [Function.onFun, Function.comp_apply, range_comp]
    exact (disjoint_image_iff τ.injective).2 (hc.disjoint hij)
  contMDiff k := ((realMap τ).contMDiff.of_le (by simp)).comp (hc.contMDiff k)
  velocity_ne_zero k s := by
    rw [INV.velocity_comp τ (hc.continuous k) (hc.velocity_ne_zero k s)]
    exact mul_ne_zero (derivFactor_ne_zero τ _) (hc.velocity_ne_zero k s)

omit [Nonempty S] [Nonempty S'] in
/-- The images of smooth circles are smooth. -/
theorem isSmoothFamily_comp (hc : IsSmoothFamily c) : IsSmoothFamily fun k => τ ∘ c k :=
  ⟨isCurveFamily_comp τ hc.1, fun k => (realMap τ).contMDiff.comp (hc.2 k)⟩

/-- The torus of the images. -/
theorem image_torus_comp (c : Fin d → Circle → S) :
    realDiffeomorph (Transport.symMap (d := d) τ) '' torus (range ∘ c) =
      torus (range ∘ fun k => τ ∘ c k) :=
  image_torus_symMap (π := .refl _) fun k => range_comp τ (c k)

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The images cross. -/
theorem crosses_comp (ha : IsCurveFamily a) (hb : IsCurveFamily b) (h : Crosses a b) :
    Crosses (fun k => τ ∘ a k) fun k => τ ∘ b k := by
  intro i j s t hst
  have e : a i s = b j t := τ.injective hst
  rw [INV.velocity_comp τ (ha.continuous i) (ha.velocity_ne_zero i s),
    INV.velocity_comp τ (hb.continuous j) (hb.velocity_ne_zero j t), e, map_mul,
    mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul]
  exact mul_ne_zero (Complex.normSq_pos.2 (derivFactor_ne_zero τ _)).ne' (h i j s t e)

/-- A point of the torus and its image have the same parameters. -/
theorem torusParam_comp (hc : IsCurveFamily c) {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ c)) :
    torusParam (fun k => τ ∘ c k) (Transport.symMap τ x) = torusParam c x := by
  obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx
  rw [torusParam_apply hc, symMap_mk]
  exact torusParam_apply (isCurveFamily_comp τ hc) σ

section Crossing

variable (ha : IsCurveFamily a) (hb : IsCurveFamily b) {x : SymmetricProductSpace S d}
  (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
include ha hb hx

/-- The circles cross in the same pairs. -/
theorem crossingPerm_comp : crossingPerm (fun k => τ ∘ a k) (fun k => τ ∘ b k)
    (Transport.symMap τ x) = crossingPerm a b x := by
  rw [crossingPerm, torusParam_comp τ ha hx.1, torusParam_comp τ hb hx.2]
  exact congrArg Classical.epsilon (funext fun π => propext (forall_congr' fun j =>
    τ.injective.eq_iff))

/-- The velocities have the same ratios. -/
theorem crossingRatio_comp : crossingRatio (fun k => τ ∘ a k) (fun k => τ ∘ b k)
    (Transport.symMap τ x) = crossingRatio a b x := by
  funext k
  have h := crossingPerm_spec ha hb hx ((crossingPerm a b x).symm k)
  rw [Equiv.apply_symm_apply] at h
  rw [crossingRatio, crossingPerm_comp τ ha hb hx, torusParam_comp τ ha hx.1,
    torusParam_comp τ hb hx.2, INV.velocity_comp τ (ha.continuous k) (ha.velocity_ne_zero k _),
    INV.velocity_comp τ (hb.continuous _) (hb.velocity_ne_zero _ _), h]
  exact mul_div_mul_left _ _ (derivFactor_ne_zero τ _)

/-- **The frames at the common points are the same.** -/
theorem crossingFrame_comp : crossingFrame (fun k => τ ∘ a k) (fun k => τ ∘ b k)
    (Transport.symMap τ x) = crossingFrame a b x := by
  rw [crossingFrame, crossingPerm_comp τ ha hb hx, crossingRatio_comp τ ha hb hx, crossingFrame]

end Crossing

/-- A common point of the images is the image of a common point. -/
theorem exists_symMap_eq {x' : SymmetricProductSpace S' d}
    (hx : x' ∈ torus (range ∘ fun k => τ ∘ a k) ∩ torus (range ∘ fun k => τ ∘ b k)) :
    ∃ x ∈ torus (range ∘ a) ∩ torus (range ∘ b), Transport.symMap τ x = x' := by
  rw [← image_torus_comp, ← image_torus_comp] at hx
  obtain ⟨⟨x, hx, rfl⟩, y, hy, e⟩ := hx
  exact ⟨x, ⟨hx, (realDiffeomorph (Transport.symMap (d := d) τ)).injective e ▸ hy⟩, rfl⟩

/-- The matrices of a rigid frame make one for the images. -/
def RigidFrame.comp (R : RigidFrame c L U) (hc : IsCurveFamily c)
    (hL : ∀ a ∈ L, IsCurveFamily a) (hU : ∀ b ∈ U, IsCurveFamily b) :
    RigidFrame (fun k => τ ∘ c k) ((fun a k => τ ∘ a k) '' L) ((fun b k => τ ∘ b k) '' U) where
  path := R.path
  contDiff := R.contDiff
  det_ne_zero := R.det_ne_zero
  start := R.start
  lower := by
    rintro _ ⟨a, ha, rfl⟩ x' hx'
    obtain ⟨x, hx, rfl⟩ := exists_symMap_eq τ hx'
    rw [torusParam_comp τ hc hx.2, crossingFrame_comp τ (hL a ha) hc hx]
    exact R.lower a ha x hx
  upper := by
    rintro _ ⟨b, hb, rfl⟩ x' hx'
    obtain ⟨x, hx, rfl⟩ := exists_symMap_eq τ hx'
    rw [torusParam_comp τ hc hx.1, crossingFrame_comp τ hc (hU b hb) hx]
    exact R.upper b hb x hx

/-- The frame of the images is the image of the frame. -/
theorem pushDeriv_frame (hc : IsCurveFamily c) {L₁ U₁ : Set (Fin d → Circle → S')}
    {A : CrossingField c L U} {A' : CrossingField (fun k => τ ∘ c k) L₁ U₁}
    (hA : A'.matrix = A.matrix) {z : SymmetricProductSpace S d} (hz : z ∈ torus (range ∘ c))
    (v : Fin d → ℂ) : pushDeriv (symPart τ) z (A.frame z v) = A'.frame (symPart τ z) v := by
  have h := torusParam_comp τ hc hz
  obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hz
  rw [torusParam_apply hc] at h
  change pushDeriv (symPart τ) _ (torusFrame c (torusParam c _) (A.matrix (torusParam c _)) v) =
    torusFrame _ (torusParam _ (Transport.symMap τ _))
      (A'.matrix (torusParam _ (Transport.symMap τ _))) v
  rw [h, torusParam_apply hc, hA, pushDeriv,
    mfderiv_real_eq ((mdifferentiable_symPart τ).mdifferentiableAt trivial)]
  exact DFunLike.congr_fun (mfderiv_torusFrame τ hc σ _) v

variable (ha : IsSmoothFamily a) (hb : IsSmoothFamily b) (hab : Crosses a b)

/-- The frames of the images and the carried representatives are carried together. -/
theorem isCarried_pushRep (A : RigidFrame a L U) (B : RigidFrame b L' U') (hU : b ∈ U) (hL : a ∈ L')
    (hA : ∀ e ∈ L ∪ U, IsCurveFamily e) (hB : ∀ e ∈ L' ∪ U', IsCurveFamily e)
    (r : StripRep d (SymmetricProductSpace S d)) :
    IsCarried (symPart τ) (A.field.tori B.field ha hb hab hU hL)
      ((A.comp τ ha.1 (fun e he => hA e (.inl he)) fun e he => hA e (.inr he)).field.tori
        (B.comp τ hb.1 (fun e he => hB e (.inl he)) fun e he => hB e (.inr he)).field
        (isSmoothFamily_comp τ ha) (isSmoothFamily_comp τ hb) (crosses_comp τ ha.1 hb.1 hab)
        (mem_image_of_mem _ hU) (mem_image_of_mem _ hL))
      r (pushRep (realDiffeomorph (Transport.symMap τ)) r) where
  holomorphic := mdifferentiable_symPart τ
  contMDiffOn := (realDiffeomorph (Transport.symMap (d := d) τ)).contMDiff.contMDiffOn
  mem_source _ _ := trivial
  map_eq _ _ := rfl
  frame_eq _ _ := rfl
  potential_eq _ _ := rfl
  frameα_eq _ hz v := pushDeriv_frame τ ha.1 rfl hz.1 v
  frameβ_eq _ hz v := pushDeriv_frame τ hb.1 rfl hz.1 v
  angle_eq _ hz := (congrArg Prod.fst (crossingFrame_comp τ ha.1 hb.1 hz.1)).symm

variable {x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
  {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
  (hJ : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J)
  (hJ' : IsTamedPath (torus (range ∘ fun k => τ ∘ a k)) (torus (range ∘ fun k => τ ∘ b k)) J')
  (h : Intertwines (realDiffeomorph (Transport.symMap τ)) J J')
include hJ hJ' h

/-- **The absolute orientations are carried.** -/
theorem sign_discOrientation_comp {r : StripRep d (SymmetricProductSpace S d)} (hr : r.IsOver φ)
    (β : StripBorder d) :
    (discOrientation (isSmoothFamily_comp τ ha) (isSmoothFamily_comp τ hb)
      (crosses_comp τ ha.1 hb.1 hab)).sign
        (x := intersectionImage (image_torus_comp τ a) (image_torus_comp τ b) x)
        (y := intersectionImage (image_torus_comp τ a) (image_torus_comp τ b) y)
        (classImage (image_torus_comp τ a) (image_torus_comp τ b) rfl rfl φ) J'
        (pushRep (realDiffeomorph (Transport.symMap τ)) r) β =
      (discOrientation ha hb hab).sign φ J r β := by
  obtain ⟨A⟩ := nonempty_lowerFrame ha hb hab
  obtain ⟨B⟩ := nonempty_upperFrame ha hb hab
  have hr' := isOver_pushRep (image_torus_comp τ a) (image_torus_comp τ b) rfl rfl hr
  have hA : ∀ e ∈ (∅ ∪ {b} : Set (Fin d → Circle → S)), IsCurveFamily e := by simpa using hb.1
  have hB : ∀ e ∈ ({a} ∪ ∅ : Set (Fin d → Circle → S)), IsCurveFamily e := by simpa using ha.1
  have hc := isCarried_pushRep τ ha hb hab A B rfl rfl hA hB r
  have h1 := orientationSign_push_of_isTamedPath hc hr hr' hJ hJ' (fun s _ z _ v => (h s z v).symm)
    (A.field.extendsLocally_tori B.field ha hb hab rfl rfl)
    (CrossingField.extendsLocally_tori _ _ _ _ _ _ _) (isSignSystem_stripSigns d).isModelSign
    trivial trivial β
  exact (sign_discOrientation
    (x := intersectionImage (image_torus_comp τ a) (image_torus_comp τ b) x)
    (y := intersectionImage (image_torus_comp τ a) (image_torus_comp τ b) y) _ _ _ _ _ _ _ hr' hJ'
    β).trans (h1.trans (sign_discOrientation ha hb hab A B rfl rfl hr hJ β).symm)

end RefinedNotions.SignedNaturality

end
