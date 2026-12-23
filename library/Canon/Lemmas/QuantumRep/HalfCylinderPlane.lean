/-
The half-cylinder with a marked point of colour one, through the plane.
-/
import Canon.Lemmas.QuantumRep.ColourOne
import Canon.Lemmas.QuantumRep.DiscBand
import Canon.Lemmas.QuantumRep.HalfCylinderPoint
import Canon.Lemmas.QuantumRep.Invariance
import Canon.Lemmas.QuantumRep.RadicalIdeal
import Canon.Lemmas.Topology.CollarDisc

/-!
# The half-cylinder with a marked point, mapped into the plane

The map `(s, z) ↦ exp s • z - exp (1 / 2)` carries the half-cylinder `[0, ∞) × S¹` onto the
complement of the open unit disc of centre `-exp (1 / 2)` in the plane, its boundary circle onto
the unit circle of that centre, and the point `(1 / 2, 1)` to the origin.  It is smooth and
injective with bijective differentials, and it sends the relations of the operator space of the
half-cylinder with this marked point, when the boundary circle has the colour `0`, into those
of the plane with the marked point `0`.  At the level `r = 3`, where the plane with a marked
point of colour `1` has a non-zero operator space, this gives two facts on the half-cylinder
with a boundary circle of colour `0` and a marked point of colour `1`.

## Main results

* `QuantumRep.map_mem_relations_halfCylinderPlaneMap`: relations go to relations.
* `QuantumRep.OperatorSpace.mk_empty_ne_zero_halfCylinder_of_point_colour_one`: the class of the
  empty link is not zero.
* `QuantumRep.OperatorSpace.mk_levelCircle_ne_halfCylinder_of_point_colour_one`: the band over
  the level circle of height `1`, which runs around the boundary circle and the marked point,
  is not the scalar of the colour `0` times the empty link.
-/

open Set Function Metric

open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

open Manifold (halfLineCoord halfLineMk)

/-! ### The map of the half-cylinder into the plane -/

/-- The map `(s, z) ↦ exp s • z - exp (1 / 2)` of the cylinder `ℝ × S¹` into the plane. -/
def cylinderPlaneMap (p : ℝ × Circle) : ℂ :=
  Real.exp p.1 • (p.2 : ℂ) - (Real.exp (1 / 2) : ℂ)

/-- The map `(s, z) ↦ exp s • z - exp (1 / 2)` of the half-cylinder `[0, ∞) × S¹` into the plane. -/
def halfCylinderPlaneMap (p : EuclideanHalfSpace 1 × Circle) : ℂ :=
  cylinderPlaneMap (halfLineCoord p.1, p.2)

theorem norm_cylinderPlaneMap_add (p : ℝ × Circle) :
    ‖cylinderPlaneMap p + (Real.exp (1 / 2) : ℂ)‖ = Real.exp p.1 := by
  rw [cylinderPlaneMap, sub_add_cancel, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- The map of the cylinder into the plane is injective. -/
theorem injective_cylinderPlaneMap : Injective cylinderPlaneMap := by
  rintro ⟨s, z⟩ ⟨s', z'⟩ h
  have h1 : Real.exp s = Real.exp s' := by
    have := congrArg (fun w : ℂ => ‖w + (Real.exp (1 / 2) : ℂ)‖) h
    simpa only [norm_cylinderPlaneMap_add] using this
  have hs : s = s' := Real.exp_injective h1
  subst hs
  have h2 : Real.exp s • (z : ℂ) = Real.exp s • (z' : ℂ) := by
    have := congrArg (fun w : ℂ => w + (Real.exp (1 / 2) : ℂ)) h
    simpa only [cylinderPlaneMap, sub_add_cancel] using this
  have h3 : (z : ℂ) = (z' : ℂ) := smul_right_injective ℂ (Real.exp_pos s).ne' h2
  exact Prod.ext rfl (Circle.ext h3)

/-- The map of the half-cylinder into the plane is injective. -/
theorem injective_halfCylinderPlaneMap : Injective halfCylinderPlaneMap := by
  rintro ⟨x, z⟩ ⟨x', z'⟩ h
  have h' : (halfLineCoord x, z) = (halfLineCoord x', z') := injective_cylinderPlaneMap h
  exact Prod.ext (Manifold.halfLine_ext (Prod.ext_iff.1 h').1) (Prod.ext_iff.1 h').2

/-- The map of the cylinder into the plane is smooth. -/
theorem contMDiff_cylinderPlaneMap {n : WithTop ℕ∞} :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) n cylinderPlaneMap := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) n (fun p : ℝ × Circle => Real.exp p.1) :=
    (Real.contDiff_exp.of_le le_top).contMDiff.comp contMDiff_fst
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) n (fun p : ℝ × Circle => (p.2 : ℂ)) :=
    Manifold.contMDiff_circle_coe.comp contMDiff_snd
  exact (h1.smul h2).sub contMDiff_const

/-- The map of the half-cylinder into the plane is smooth. -/
theorem contMDiff_halfCylinderPlaneMap {n : WithTop ℕ∞} :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) n halfCylinderPlaneMap :=
  contMDiff_cylinderPlaneMap.comp
    ((Manifold.contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The differential of the map of the cylinder into the plane is bijective at every point: on
the universal cover the map is `w ↦ exp w - exp (1 / 2)`. -/
theorem bijective_mfderiv_cylinderPlaneMap (p : ℝ × Circle) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) cylinderPlaneMap p) := by
  obtain ⟨s, z⟩ := p
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  set Ψ : ℂ → ℝ × Circle := fun w => (w.re, Circle.exp w.im) with hΨ
  have hΨc : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 1)) 1 Ψ :=
    (Complex.reCLM.contDiff.contMDiff).prodMk
      (contMDiff_circleExp.comp Complex.imCLM.contDiff.contMDiff)
  set w₀ : ℂ := ⟨s, t⟩ with hw₀
  have hΨw : Ψ w₀ = (s, Circle.exp t) := rfl
  have hΨd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 1)) Ψ w₀ :=
    (hΨc w₀).mdifferentiableAt one_ne_zero
  have hK : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) cylinderPlaneMap (Ψ w₀) :=
    ((contMDiff_cylinderPlaneMap (n := 1)) _).mdifferentiableAt one_ne_zero
  have hcomp : cylinderPlaneMap ∘ Ψ = fun w : ℂ => Complex.exp w - (Real.exp (1 / 2) : ℂ) := by
    funext w
    change Real.exp w.re • ((Circle.exp w.im : Circle) : ℂ) - _ = _
    rw [Circle.coe_exp, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add,
      Complex.re_add_im]
  have hF : HasFDerivAt (fun w : ℂ => Complex.exp w - (Real.exp (1 / 2) : ℂ))
      (Complex.exp w₀ • (1 : ℂ →L[ℝ] ℂ)) w₀ :=
    (Complex.hasStrictFDerivAt_exp_real w₀).hasFDerivAt.sub_const _
  have hchain : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (cylinderPlaneMap ∘ Ψ) w₀ =
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) cylinderPlaneMap (Ψ w₀)).comp
        (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 1)) Ψ w₀) := mfderiv_comp w₀ hK hΨd
  rw [hcomp, mfderiv_eq_fderiv, hF.fderiv] at hchain
  have hsurj : Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) cylinderPlaneMap (Ψ w₀)) := by
    intro v
    have h1 : (Complex.exp w₀ • (1 : ℂ →L[ℝ] ℂ)) ((Complex.exp w₀)⁻¹ * (show ℂ from v)) = v := by
      change Complex.exp w₀ * ((Complex.exp w₀)⁻¹ * (show ℂ from v)) = v
      exact mul_inv_cancel_left₀ (Complex.exp_ne_zero w₀) _
    rw [hchain] at h1
    exact ⟨mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 1)) Ψ w₀ ((Complex.exp w₀)⁻¹ * (show ℂ from v)), h1⟩
  rw [← hΨw]
  have hdim : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 1)) = Module.finrank ℝ ℂ := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
      Complex.finrank_real_complex]
  let D : ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) cylinderPlaneMap (Ψ w₀)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D : ℝ × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℂ)) hdim).2 hsurj, hsurj⟩

/-- The differential of the map of the half-cylinder into the plane is bijective at every point,
at boundary points too. -/
theorem bijective_mfderiv_halfCylinderPlaneMap (p : EuclideanHalfSpace 1 × Circle) :
    Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) halfCylinderPlaneMap p) := by
  have hcomp : halfCylinderPlaneMap =
      cylinderPlaneMap ∘ Prod.map halfLineCoord (id : Circle → Circle) := rfl
  have hc : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1))
      (Prod.map halfLineCoord (id : Circle → Circle)) p :=
    ((Manifold.contMDiff_halfLineCoord (n := 1)).prodMap contMDiff_id).mdifferentiableAt
      one_ne_zero
  have hK : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) cylinderPlaneMap
      (Prod.map halfLineCoord (id : Circle → Circle) p) :=
    ((contMDiff_cylinderPlaneMap (n := 1)) _).mdifferentiableAt one_ne_zero
  rw [hcomp, mfderiv_comp p hK hc]
  exact (bijective_mfderiv_cylinderPlaneMap _).comp (Skein.bijective_mfderiv_halfCylinder_coord p)

/-- For every orientation of the half-cylinder there is an orientation of the plane to which the
map `(s, z) ↦ exp s • z - exp (1 / 2)` carries it: the half-cylinder is connected. -/
theorem exists_preserves_halfCylinderPlaneMap
    (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × Circle)) :
    ∃ o' : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ, o.Preserves o' halfCylinderPlaneMap := by
  have hC : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  set o₀ : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ := Manifold.Orientation.ofModel 𝓘(ℝ, ℂ)
    (_root_.Orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm)
      Complex.orientation) with ho₀
  have hJ1 : ContMDiffOn ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) 1 halfCylinderPlaneMap univ :=
    contMDiff_halfCylinderPlaneMap.contMDiffOn
  set x₀ : EuclideanHalfSpace 1 × Circle := (halfLineMk 1, 1) with hx₀
  rcases Manifold.Orientation.preservesAt_or_neg o o₀
      (bijective_mfderiv_halfCylinderPlaneMap x₀) with h | h
  · exact ⟨o₀, fun x => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      isOpen_univ isPreconnected_univ hJ1 (fun y _ => bijective_mfderiv_halfCylinderPlaneMap y)
      (mem_univ x₀) h (mem_univ x)⟩
  · exact ⟨-o₀, fun x => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      isOpen_univ isPreconnected_univ hJ1 (fun y _ => bijective_mfderiv_halfCylinderPlaneMap y)
      (mem_univ x₀) h (mem_univ x)⟩

/-! ### The marked point and the punctured surfaces -/

/-- The map of the half-cylinder into the plane sends the point `(1 / 2, 1)` to the origin. -/
theorem halfCylinderPlaneMap_point : halfCylinderPlaneMap halfCylinderPoint = 0 := by
  change Real.exp (halfLineCoord halfCylinderPoint.1) • ((1 : Circle) : ℂ) -
    (Real.exp (1 / 2) : ℂ) = 0
  rw [halfLineCoord_halfCylinderPoint, Circle.coe_one, Complex.real_smul, mul_one, sub_self]

/-- The norm of the value of the map of the half-cylinder, measured from the centre
`-exp (1 / 2)`, is the exponential of the height. -/
theorem norm_halfCylinderPlaneMap_add (p : EuclideanHalfSpace 1 × Circle) :
    ‖halfCylinderPlaneMap p + (Real.exp (1 / 2) : ℂ)‖ = Real.exp (halfLineCoord p.1) :=
  norm_cylinderPlaneMap_add (halfLineCoord p.1, p.2)

/-- The map of the half-cylinder into the plane sends the complement of the point `(1 / 2, 1)` into
the complement of the origin. -/
theorem halfCylinderPlaneMap_mem_punctured
    (x : punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle))) :
    halfCylinderPlaneMap x ∈ punctured ({0} : Set ℂ) := by
  have hx := mem_punctured.1 x.2
  rw [mem_punctured, closure_singleton, mem_singleton_iff]
  intro h0
  have hxq : (x : EuclideanHalfSpace 1 × Circle) = halfCylinderPoint :=
    injective_halfCylinderPlaneMap (h0.trans halfCylinderPlaneMap_point.symm)
  rw [hxq] at hx
  exact hx (subset_closure (mem_singleton _))

/-- The map of the punctured half-cylinder into the punctured plane. -/
def puncturedHalfCylinderPlaneMap
    (x : punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle))) :
    punctured ({0} : Set ℂ) :=
  ⟨halfCylinderPlaneMap x, halfCylinderPlaneMap_mem_punctured x⟩

/-- The map of the punctured half-cylinder into the punctured plane is smooth. -/
theorem contMDiff_puncturedHalfCylinderPlaneMap :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ puncturedHalfCylinderPlaneMap :=
  (ContMDiff.subtypeVal_comp_iff (punctured ({0} : Set ℂ)) puncturedHalfCylinderPlaneMap).1
    (contMDiff_halfCylinderPlaneMap.comp contMDiff_subtype_val)

/-- The map of the punctured half-cylinder into the punctured plane is injective. -/
theorem injective_puncturedHalfCylinderPlaneMap : Injective puncturedHalfCylinderPlaneMap :=
  fun _ _ h => Subtype.ext (injective_halfCylinderPlaneMap (congrArg Subtype.val h))

/-- The map of the punctured half-cylinder into the punctured plane preserves the restricted
orientations when the map of the half-cylinder preserves the orientations. -/
theorem preserves_puncturedHalfCylinderPlaneMap
    {o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × Circle)}
    {o' : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ} (ho : o.Preserves o' halfCylinderPlaneMap) :
    (o.restrictOpens
      (punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle)))).Preserves
      (o'.restrictOpens (punctured ({0} : Set ℂ))) puncturedHalfCylinderPlaneMap := by
  intro x
  obtain ⟨B, hB, hBo⟩ := ho (x : EuclideanHalfSpace 1 × Circle)
  have hd1 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) puncturedHalfCylinderPlaneMap x :=
    (contMDiff_puncturedHalfCylinderPlaneMap x).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : punctured ({0} : Set ℂ) → ℂ)
      (puncturedHalfCylinderPlaneMap x) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hd3 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1))
      (Subtype.val : punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle)) →
        EuclideanHalfSpace 1 × Circle) x :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hd4 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) halfCylinderPlaneMap
      (x : EuclideanHalfSpace 1 × Circle) :=
    ((contMDiff_halfCylinderPlaneMap (n := 1)) _).mdifferentiableAt one_ne_zero
  have h1 := mfderiv_comp x hd2 hd1
  have h2 := mfderiv_comp x hd4 hd3
  rw [Manifold.mfderiv_opens_subtype_val] at h1 h2
  have h3 : mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) puncturedHalfCylinderPlaneMap x =
      mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) halfCylinderPlaneMap
        (x : EuclideanHalfSpace 1 × Circle) := by
    have h12 : (ContinuousLinearMap.id ℝ ℂ).comp
        (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) puncturedHalfCylinderPlaneMap x) =
        (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) halfCylinderPlaneMap
          (x : EuclideanHalfSpace 1 × Circle)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :=
      h1.symm.trans h2
    exact h12
  exact ⟨B, fun v => (hB v).trans (congrArg (fun L => L v) h3.symm), hBo⟩

/-! ### The thickened map and the relations -/

section Relations

variable {o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × Circle)}
  {o' : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ} {A : ℂˣ}

/-- The map of the thickened punctured half-cylinder into the thickened punctured plane is
smooth. -/
theorem contMDiff_thickenedHalfCylinderPlaneMap :
    ContMDiff (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map puncturedHalfCylinderPlaneMap (id : ℝ → ℝ)) :=
  contMDiff_puncturedHalfCylinderPlaneMap.prodMap contMDiff_id

/-- The map of the thickened punctured half-cylinder into the thickened punctured plane is
injective. -/
theorem injective_thickenedHalfCylinderPlaneMap :
    Injective (Prod.map puncturedHalfCylinderPlaneMap (id : ℝ → ℝ)) :=
  injective_puncturedHalfCylinderPlaneMap.prodMap injective_id

/-- The map of the thickened punctured half-cylinder into the thickened punctured plane
preserves the orientations of the thickenings. -/
theorem preserves_thickenedHalfCylinderPlaneMap (ho : o.Preserves o' halfCylinderPlaneMap) :
    (Skein.thickenedOrientation (o.restrictOpens
      (punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle))))).Preserves
      (Skein.thickenedOrientation (o'.restrictOpens (punctured ({0} : Set ℂ))))
      (Prod.map puncturedHalfCylinderPlaneMap (id : ℝ → ℝ)) :=
  Manifold.Orientation.Preserves.prodMap (preserves_puncturedHalfCylinderPlaneMap ho)
    (Manifold.Orientation.Preserves.id Manifold3.realLine)
    (contMDiff_puncturedHalfCylinderPlaneMap.mdifferentiable (by simp)) mdifferentiable_id

/-- The shadow of the image of a framed link of the thickened punctured half-cylinder is the
image of its shadow. -/
theorem shadow_map_thickenedHalfCylinderPlaneMap (ho : o.Preserves o' halfCylinderPlaneMap)
    (L : Skein.FramedLink (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle)) × ℝ)) :
    shadow (L.map (Prod.map puncturedHalfCylinderPlaneMap (id : ℝ → ℝ)) :
      Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (punctured ({0} : Set ℂ) × ℝ)) =
      Prod.map halfCylinderPlaneMap (id : ℝ → ℝ) '' shadow L := by
  rw [shadow, Skein.FramedLink.coe_map contMDiff_thickenedHalfCylinderPlaneMap
    injective_thickenedHalfCylinderPlaneMap (preserves_thickenedHalfCylinderPlaneMap ho) L,
    shadow, image_image, image_image]
  rfl

/-- **The relations of the half-cylinder go to relations of the plane.**  Let `A ^ 12 = 1`, let
the boundary circle of the half-cylinder have the colour `0`, and let the marked point `(1 / 2, 1)`
have the colour of the marked point `0` of the plane.  The homomorphism of skein modules induced
by the map `(s, z) ↦ exp s • z - exp (1 / 2)` sends the relations of the half-cylinder into those of
the plane.  The radical goes to the radical; a relation around the marked point goes to a
relation around the origin; and for a relation along the boundary, the image of the collar and
the unit disc of centre `-exp (1 / 2)` make a closed disc without marked point
(`Jordan.exists_disc_of_collar`), around which a band is a trivial component. -/
theorem map_mem_relations_halfCylinderPlaneMap (hA : A ^ 12 = 1)
    (ho : o.Preserves o' halfCylinderPlaneMap)
    (c : ConnectedComponents (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle)) → ℕ)
    (d : EuclideanHalfSpace 1 × Circle → ℕ) (hc : ∀ b, c b = 0)
    (c' : ConnectedComponents (𝓘(ℝ, ℂ).boundary ℂ) → ℕ) (d' : ℂ → ℕ)
    (hd : d' 0 = d halfCylinderPoint)
    {x : Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens
      (punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle))))) ℂ A}
    (hx : x ∈ relations (Skein.thickenedOrientation (o.restrictOpens
      (punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle))))) A c d) :
    Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens
        (punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle)))))
      (Skein.thickenedOrientation (o'.restrictOpens (punctured ({0} : Set ℂ)))) ℂ A
      (Prod.map puncturedHalfCylinderPlaneMap (id : ℝ → ℝ)) x ∈
      relations (Skein.thickenedOrientation (o'.restrictOpens (punctured ({0} : Set ℂ)))) A
        c' d' := by
  have hg := contMDiff_thickenedHalfCylinderPlaneMap
  have hginj := injective_thickenedHalfCylinderPlaneMap
  have hgo := preserves_thickenedHalfCylinderPlaneMap ho
  have hκc : Continuous halfCylinderPlaneMap := (contMDiff_halfCylinderPlaneMap (n := 0)).continuous
  have hκinj : Injective (Prod.map halfCylinderPlaneMap (id : ℝ → ℝ)) :=
    injective_halfCylinderPlaneMap.prodMap injective_id
  set o₃ := Skein.thickenedOrientation (o.restrictOpens
    (punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle)))) with ho₃
  set o₃' := Skein.thickenedOrientation (o'.restrictOpens (punctured ({0} : Set ℂ))) with ho₃'
  set T := Skein.SkeinModule.map o₃ o₃' ℂ A (Prod.map puncturedHalfCylinderPlaneMap (id : ℝ → ℝ))
    with hT
  have hspan : Submodule.span ℂ (markedPointRelators o₃ A d ∪ boundaryRelators o₃ A c) ≤
      (relations o₃' A c' d').comap T := by
    refine Submodule.span_le.2 ?_
    rintro z (hz | hz)
    · -- a relation around the marked point
      obtain ⟨L, L', e, hp, hec, hei, heP, hdisj, hL', rfl⟩ := hz
      have he0 : e 0 = halfCylinderPoint := hp
      change T _ ∈ relations o₃' A c' d'
      rw [map_sub, map_smul, hT, Skein.SkeinModule.map_mk hg hginj hgo,
        Skein.SkeinModule.map_mk hg hginj hgo]
      refine Submodule.mem_sup_right (Submodule.subset_span (Or.inl
        ⟨L.map (Prod.map puncturedHalfCylinderPlaneMap (id : ℝ → ℝ)),
          L'.map (Prod.map puncturedHalfCylinderPlaneMap (id : ℝ → ℝ)),
          halfCylinderPlaneMap ∘ e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))
      · change halfCylinderPlaneMap (e 0) ∈ ({0} : Set ℂ)
        rw [he0, halfCylinderPlaneMap_point]
        exact mem_singleton 0
      · exact hκc.comp_continuousOn hec
      · exact injective_halfCylinderPlaneMap.comp_injOn hei
      · rw [closure_singleton]
        ext w
        constructor
        · rintro ⟨-, hw⟩
          rw [mem_singleton_iff] at hw ⊢
          change w = halfCylinderPlaneMap (e 0)
          rw [hw, he0, halfCylinderPlaneMap_point]
        · intro hw
          rw [mem_singleton_iff] at hw
          subst hw
          refine ⟨⟨0, mem_closedBall_self zero_le_one, rfl⟩, ?_⟩
          change halfCylinderPlaneMap (e 0) ∈ ({0} : Set ℂ)
          rw [he0, halfCylinderPlaneMap_point]
          exact mem_singleton 0
      · rw [shadow_map_thickenedHalfCylinderPlaneMap ho, image_comp, ← image_prodMap_id_prod]
        exact (disjoint_image_iff hκinj).2 hdisj
      · rw [shadow_map_thickenedHalfCylinderPlaneMap ho,
          shadow_map_thickenedHalfCylinderPlaneMap ho, hL', image_union, image_prodMap_id_prod,
          image_comp]
      · change _ = _ - peripheralValue (A : ℂ) (d' (halfCylinderPlaneMap (e 0))) • _
        rw [he0, halfCylinderPlaneMap_point, hd]
    · -- a relation along the boundary circle
      obtain ⟨L, L', e, b, hec, hei, he0, heP, hdisj, hL', rfl⟩ := hz
      change T _ ∈ relations o₃' A c' d'
      rw [map_sub, map_smul, hT, Skein.SkeinModule.map_mk hg hginj hgo,
        Skein.SkeinModule.map_mk hg hginj hgo, hc b]
      have hbd : e '' (univ ×ˢ {0}) =
          {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 0} := by
        rw [he0, val_image_boundaryComponent_halfCylinder]
      -- the collar in the plane, seen from the centre `-exp (1 / 2)`
      set f₀ : Circle × ℝ → ℂ := fun p => halfCylinderPlaneMap (e p) + (Real.exp (1 / 2) : ℂ)
        with hf₀
      have hf₀c : ContinuousOn f₀ (univ ×ˢ Icc 0 1) :=
        (hκc.comp_continuousOn hec).add continuousOn_const
      have hf₀i : InjOn f₀ (univ ×ˢ Icc 0 1) := fun p hp p' hp' h =>
        hei hp hp' (injective_halfCylinderPlaneMap (add_right_cancel h))
      have hf₀0 : f₀ '' (univ ×ˢ {0}) = sphere 0 1 := by
        ext w
        constructor
        · rintro ⟨p, hp, rfl⟩
          have hep : halfLineCoord (e p).1 = 0 := by
            have : e p ∈ e '' (univ ×ˢ {0}) := mem_image_of_mem e hp
            rw [hbd] at this
            exact this
          rw [mem_sphere_zero_iff_norm]
          change ‖halfCylinderPlaneMap (e p) + (Real.exp (1 / 2) : ℂ)‖ = 1
          rw [norm_halfCylinderPlaneMap_add, hep, Real.exp_zero]
        · intro hw
          have hmem : ((halfLineMk 0, (⟨w, hw⟩ : Circle)) : EuclideanHalfSpace 1 × Circle) ∈
              e '' (univ ×ˢ {0}) := by
            rw [hbd]
            exact Manifold.halfLineCoord_mk_of_nonneg le_rfl
          obtain ⟨p, hp, hpe⟩ := hmem
          refine ⟨p, hp, ?_⟩
          change halfCylinderPlaneMap (e p) + (Real.exp (1 / 2) : ℂ) = w
          rw [hpe]
          change Real.exp (halfLineCoord (halfLineMk 0)) • w - (Real.exp (1 / 2) : ℂ) +
            (Real.exp (1 / 2) : ℂ) = w
          rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, Real.exp_zero, one_smul, sub_add_cancel]
      have hf₀n : ∀ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, 1 ≤ ‖f₀ p‖ := fun p _ => by
        change 1 ≤ ‖halfCylinderPlaneMap (e p) + (Real.exp (1 / 2) : ℂ)‖
        rw [norm_halfCylinderPlaneMap_add]
        exact Real.one_le_exp (Manifold.halfLineCoord_nonneg _)
      obtain ⟨e₀, -, he₀c, he₀i, he₀img, he₀sph⟩ :=
        Jordan.exists_disc_of_collar hf₀c hf₀i hf₀0 hf₀n
      set e₁ : ℂ → ℂ := fun z => e₀ z - (Real.exp (1 / 2) : ℂ) with he₁
      have he₁c : ContinuousOn e₁ (closedBall 0 1) := he₀c.sub continuousOn_const
      have he₁i : InjOn e₁ (closedBall 0 1) := fun z hz z' hz' h =>
        he₀i hz hz' (sub_left_injective h)
      have hmem₁ : ∀ z ∈ closedBall (0 : ℂ) 1,
          e₀ z ∈ closedBall (0 : ℂ) 1 ∪ f₀ '' (univ ×ˢ Icc 0 1) := fun z hz =>
        he₀img ▸ mem_image_of_mem e₀ hz
      have hq : halfCylinderPoint ∉ e '' (univ ×ˢ Icc (0 : ℝ) 1) := fun h =>
        Set.disjoint_left.1 heP h (subset_closure (mem_singleton _))
      have heP₁ : Disjoint (e₁ '' closedBall 0 1) (closure ({0} : Set ℂ)) := by
        rw [closure_singleton, Set.disjoint_singleton_right]
        rintro ⟨z, hz, hz0⟩
        have hz1 : e₀ z = (Real.exp (1 / 2) : ℂ) := sub_eq_zero.1 hz0
        rcases hmem₁ z hz with h | ⟨p, hp, hpz⟩
        · rw [hz1, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos (1 / 2))] at h
          have := Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)
          linarith
        · have h0 : halfCylinderPlaneMap (e p) = 0 := by
            have h' : halfCylinderPlaneMap (e p) + (Real.exp (1 / 2) : ℂ) =
                (Real.exp (1 / 2) : ℂ) := hpz.trans hz1
            exact add_eq_right.1 h'
          exact hq ⟨p, hp,
            injective_halfCylinderPlaneMap (h0.trans halfCylinderPlaneMap_point.symm)⟩
      have hL₁ : Disjoint (shadow (L.map (Prod.map puncturedHalfCylinderPlaneMap (id : ℝ → ℝ)) :
          Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (punctured ({0} : Set ℂ) × ℝ)))
          ((e₁ '' closedBall 0 1) ×ˢ univ) := by
        rw [shadow_map_thickenedHalfCylinderPlaneMap ho, Set.disjoint_left]
        rintro ⟨w, t⟩ ⟨⟨x, t'⟩, hxL, hxw⟩ ⟨⟨z, hz, hzw⟩, -⟩
        have hw : halfCylinderPlaneMap x = w := congrArg Prod.fst hxw
        have hzw' : e₀ z - (Real.exp (1 / 2) : ℂ) = w := hzw
        have hxcol : x ∉ e '' (univ ×ˢ Icc (0 : ℝ) 1) := fun h =>
          Set.disjoint_left.1 hdisj hxL ⟨h, mem_univ _⟩
        have hez : e₀ z = halfCylinderPlaneMap x + (Real.exp (1 / 2) : ℂ) := by
          rw [hw, ← hzw', sub_add_cancel]
        rcases hmem₁ z hz with h | ⟨p, hp, hpz⟩
        · rw [hez, mem_closedBall_zero_iff, norm_halfCylinderPlaneMap_add,
            Real.exp_le_one_iff] at h
          have h0 : halfLineCoord x.1 = 0 := le_antisymm h (Manifold.halfLineCoord_nonneg _)
          have hxb : x ∈ e '' (univ ×ˢ {0}) := by
            rw [hbd]
            exact h0
          obtain ⟨p, ⟨-, hp0⟩, rfl⟩ := hxb
          have hp0' : p.2 = 0 := hp0
          exact hxcol ⟨p, ⟨mem_univ _, by rw [hp0']; exact left_mem_Icc.2 zero_le_one⟩, rfl⟩
        · have h' : halfCylinderPlaneMap (e p) = halfCylinderPlaneMap x :=
            add_right_cancel (hpz.trans hez)
          exact hxcol ⟨p, hp, injective_halfCylinderPlaneMap h'⟩
      have hsph₁ : e₁ '' sphere 0 1 = halfCylinderPlaneMap '' (e '' (univ ×ˢ {1})) := by
        have h1 : e₁ '' sphere 0 1 =
            (fun w : ℂ => w - (Real.exp (1 / 2) : ℂ)) '' (e₀ '' sphere 0 1) := by
          rw [image_image]
        rw [h1, he₀sph, image_image, image_image]
        refine image_congr fun p _ => ?_
        change halfCylinderPlaneMap (e p) + (Real.exp (1 / 2) : ℂ) - (Real.exp (1 / 2) : ℂ) = _
        rw [add_sub_cancel_right]
      have hL'₁ : shadow (L'.map (Prod.map puncturedHalfCylinderPlaneMap (id : ℝ → ℝ)) :
          Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (punctured ({0} : Set ℂ) × ℝ)) =
          shadow (L.map (Prod.map puncturedHalfCylinderPlaneMap (id : ℝ → ℝ)) :
            Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (punctured ({0} : Set ℂ) × ℝ)) ∪
            (e₁ '' sphere 0 1) ×ˢ Icc (-1) 1 := by
        rw [shadow_map_thickenedHalfCylinderPlaneMap ho,
          shadow_map_thickenedHalfCylinderPlaneMap ho, hL', image_union, image_prodMap_id_prod,
          hsph₁]
      have key := OperatorSpace.mk_band_disc_of_pow_twelve o' hA c' d' he₁c he₁i heP₁ hL₁ hL'₁
      have hpv : peripheralValue (A : ℂ) 0 =
          -((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) := by
        rw [peripheralValue, Units.val_inv_eq_inv_val]
        ring
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
        hpv, neg_smul, sub_neg_eq_add]
      exact (eq_neg_iff_add_eq_zero.1 key)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (map_mem_radical hg hginj hgo hy)) (hspan hz)

end Relations

/-- **The half-cylinder with a marked point of colour `1`.**  Let `A ^ 6 = -1`, as at the
primitive twelfth roots of unity of the level `r = 3`, whose colours are `0` and `1`.  On the
half-cylinder whose boundary circle has the colour `0`, with the marked point `(1 / 2, 1)` of
colour `1`, the class of the empty link in the operator space is not zero.  The map
`(s, z) ↦ exp s • z - exp (1 / 2)` sends the relations of this marked surface into those of the
plane with the marked point `0` of colour `1`
(`QuantumRep.map_mem_relations_halfCylinderPlaneMap`), where the empty link is not zero
(`QuantumRep.OperatorSpace.mk_empty_ne_zero_plane_of_colour_one`). -/
theorem OperatorSpace.mk_empty_ne_zero_halfCylinder_of_point_colour_one
    (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × Circle)) {A : ℂˣ}
    (hA : (A : ℂ) ^ 6 = -1)
    (c : ConnectedComponents (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle)) → ℕ)
    (d : EuclideanHalfSpace 1 × Circle → ℕ) (hc : ∀ b, c b = 0)
    (hd : d halfCylinderPoint = 1) :
    OperatorSpace.mk o ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle)) A c d ∅ ≠ 0 := by
  obtain ⟨o', ho⟩ := exists_preserves_halfCylinderPlaneMap o
  have hA12 : A ^ 12 = 1 := by
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, show 12 = 6 * 2 from rfl, pow_mul, hA]
    norm_num
  intro h0
  rw [OperatorSpace.mk_eq_zero_iff] at h0
  have h1 := map_mem_relations_halfCylinderPlaneMap hA12 ho c d hc (fun _ => 0) (fun _ => 1)
    hd.symm h0
  rw [Skein.SkeinModule.map_mk contMDiff_thickenedHalfCylinderPlaneMap
    injective_thickenedHalfCylinderPlaneMap (preserves_thickenedHalfCylinderPlaneMap ho),
    Skein.FramedLink.map_empty] at h1
  exact OperatorSpace.mk_empty_ne_zero_plane_of_colour_one o' hA (fun _ => 0) (fun _ => 1) rfl
    ((OperatorSpace.mk_eq_zero_iff o' {0} A _ _ ∅).2 h1)

/-! ### The level circle beyond the marked point -/

/-- The scalars of the colours `0` and `1` differ when `A ^ 6 = -1`. -/
theorem peripheralValue_one_ne_zero_of_pow_six {A : ℂ} (hA : A ^ 6 = -1) :
    peripheralValue A 1 ≠ peripheralValue A 0 := by
  have hA0 : A ≠ 0 := by
    rintro rfl
    norm_num at hA
  have hxy : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
  intro h
  rw [peripheralValue, peripheralValue, neg_inj] at h
  have h' : A ^ 4 + A⁻¹ ^ 4 = A ^ 2 + A⁻¹ ^ 2 := h
  have hy2 : A⁻¹ ^ 2 = -A ^ 4 := by
    linear_combination A⁻¹ ^ 2 * hA - A ^ 4 * (A * A⁻¹ + 1) * hxy
  have hy4 : A⁻¹ ^ 4 = -A ^ 2 := by
    have h4 : A⁻¹ ^ 4 = (A⁻¹ ^ 2) ^ 2 := by ring
    rw [h4, hy2]
    linear_combination A ^ 2 * hA
  rw [hy2, hy4] at h'
  have h2 : A ^ 2 * (A ^ 2 - 1) = 0 := by linear_combination (1 / 2 : ℂ) * h'
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hA0 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  · have h4 : A ^ 2 = 1 := sub_eq_zero.1 h3
    have h6 : A ^ 6 = 1 := by rw [show 6 = 2 * 3 from rfl, pow_mul, h4, one_pow]
    rw [hA] at h6
    norm_num at h6

/-- **The band beyond the marked point.**  Let `A ^ 6 = -1`, as at the primitive twelfth roots
of unity of the level `r = 3`.  On the half-cylinder whose boundary circle has the colour `0`,
with the marked point `(1 / 2, 1)` of colour `1`, the band over the level circle of height `1`,
which runs around the boundary circle and the marked point together, is not the scalar of the
colour `0` of the boundary times the empty link.  Otherwise the map
`(s, z) ↦ exp s • z - exp (1 / 2)` would carry this equation to the plane with the marked point
`0` of colour `1` (`QuantumRep.map_mem_relations_halfCylinderPlaneMap`).  There the image of the
level circle is the circle of centre `-exp (1 / 2)` and radius `exp 1`, which bounds a disc
around the origin, so that the band is the scalar of the colour `1` times the empty link; as the
two scalars differ, the empty link would be zero in the plane
(`QuantumRep.OperatorSpace.mk_empty_ne_zero_plane_of_colour_one`). -/
theorem OperatorSpace.mk_levelCircle_ne_halfCylinder_of_point_colour_one
    (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × Circle)) {A : ℂˣ}
    (hA : (A : ℂ) ^ 6 = -1)
    (c : ConnectedComponents (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle)) → ℕ)
    (d : EuclideanHalfSpace 1 × Circle → ℕ) (hc : ∀ b, c b = 0)
    (hd : d halfCylinderPoint = 1)
    (K : Skein.FramedLink (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle)) × ℝ))
    (hK : shadow K =
      {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 1} ×ˢ Icc (-1 : ℝ) 1) :
    OperatorSpace.mk o ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle)) A c d K ≠
      peripheralValue (A : ℂ) 0 •
        OperatorSpace.mk o ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle)) A c d ∅ := by
  obtain ⟨o', ho⟩ := exists_preserves_halfCylinderPlaneMap o
  have hA12 : A ^ 12 = 1 := by
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, show 12 = 6 * 2 from rfl, pow_mul, hA]
    norm_num
  have hg := contMDiff_thickenedHalfCylinderPlaneMap
  have hginj := injective_thickenedHalfCylinderPlaneMap
  have hgo := preserves_thickenedHalfCylinderPlaneMap ho
  intro h
  have hmem : Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens
        (punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle))))) ℂ A K -
      peripheralValue (A : ℂ) 0 • Skein.SkeinModule.mk (Skein.thickenedOrientation
        (o.restrictOpens (punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle)))))
        ℂ A ∅ ∈ relations (Skein.thickenedOrientation (o.restrictOpens
        (punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle))))) A c d := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
      sub_eq_zero]
    exact h
  have h1 := map_mem_relations_halfCylinderPlaneMap hA12 ho c d hc (fun _ => 0) (fun _ => 1)
    hd.symm hmem
  rw [map_sub, map_smul, Skein.SkeinModule.map_mk hg hginj hgo,
    Skein.SkeinModule.map_mk hg hginj hgo, Skein.FramedLink.map_empty] at h1
  -- the disc of the plane bounded by the image of the level circle, with centre the origin
  set e' : ℂ → ℂ := fun z => (Real.exp 1 : ℂ) *
    (z + ((1 - ‖z‖ : ℝ) : ℂ) * (Real.exp (-(1 / 2)) : ℂ)) - (Real.exp (1 / 2) : ℂ) with he'
  have he'0 : e' 0 = 0 := by
    simp only [he', norm_zero, sub_zero, Complex.ofReal_one, one_mul, zero_add]
    rw [← Complex.ofReal_mul, ← Real.exp_add, show (1 : ℝ) + -(1 / 2) = 1 / 2 by norm_num,
      sub_self]
  have he'c : Continuous e' := by
    refine (continuous_const.mul (continuous_id.add ((Complex.continuous_ofReal.comp
      (continuous_const.sub continuous_norm)).mul continuous_const))).sub continuous_const
  have ha1 : Real.exp (-(1 / 2)) < 1 := by
    have h5 := Real.exp_lt_exp.2 (show (-(1 / 2) : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at h5
  have he'i : Injective e' := by
    intro z z' hzz
    have hφ : z + ((1 - ‖z‖ : ℝ) : ℂ) * (Real.exp (-(1 / 2)) : ℂ) =
        z' + ((1 - ‖z'‖ : ℝ) : ℂ) * (Real.exp (-(1 / 2)) : ℂ) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos 1).ne') (sub_left_injective hzz)
    have hzz' : z - z' = ((‖z‖ - ‖z'‖ : ℝ) : ℂ) * (Real.exp (-(1 / 2)) : ℂ) := by
      push_cast at hφ ⊢
      linear_combination hφ
    have hn : ‖z - z'‖ ≤ ‖z - z'‖ * Real.exp (-(1 / 2)) := by
      have h5 : ‖z - z'‖ = |‖z‖ - ‖z'‖| * Real.exp (-(1 / 2)) := by
        rw [hzz', norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc ‖z - z'‖ = |‖z‖ - ‖z'‖| * Real.exp (-(1 / 2)) := h5
        _ ≤ ‖z - z'‖ * Real.exp (-(1 / 2)) :=
          mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le z z') (Real.exp_pos _).le
    have h0 : ‖z - z'‖ = 0 := by
      have hnn := norm_nonneg (z - z')
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  have hsph : e' '' sphere 0 1 =
      halfCylinderPlaneMap '' {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 1} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      refine ⟨(halfLineMk 1, ⟨z, hz⟩), Manifold.halfLineCoord_mk_of_nonneg zero_le_one, ?_⟩
      change Real.exp (halfLineCoord (halfLineMk 1)) • z - (Real.exp (1 / 2) : ℂ) = e' z
      rw [Manifold.halfLineCoord_mk_of_nonneg zero_le_one, he']
      simp only [hz1, sub_self, Complex.ofReal_zero, zero_mul, add_zero, Complex.real_smul]
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(p.2 : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe p.2), ?_⟩
      change e' p.2 = Real.exp (halfLineCoord p.1) • (p.2 : ℂ) - (Real.exp (1 / 2) : ℂ)
      rw [show halfLineCoord p.1 = 1 from hp, he']
      simp only [Circle.norm_coe, sub_self, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.real_smul]
  have hempty : shadow (∅ : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      (punctured ({0} : Set ℂ) × ℝ)) = ∅ := by
    simp [shadow, Skein.FramedLink.coe_empty]
  have h2 : Skein.SkeinModule.mk (Skein.thickenedOrientation
        (o'.restrictOpens (punctured ({0} : Set ℂ)))) ℂ A
        (K.map (Prod.map puncturedHalfCylinderPlaneMap (id : ℝ → ℝ))) -
      peripheralValue (A : ℂ) ((fun _ : ℂ => 1) (e' 0)) • Skein.SkeinModule.mk
        (Skein.thickenedOrientation (o'.restrictOpens (punctured ({0} : Set ℂ)))) ℂ A ∅ ∈
      relations (Skein.thickenedOrientation (o'.restrictOpens (punctured ({0} : Set ℂ)))) A
        (fun _ => 0) (fun _ => 1) := by
    refine Submodule.mem_sup_right (Submodule.subset_span (Or.inl
      ⟨∅, K.map (Prod.map puncturedHalfCylinderPlaneMap (id : ℝ → ℝ)), e', ?_,
        he'c.continuousOn, he'i.injOn, ?_, ?_, ?_, rfl⟩))
    · rw [he'0]
      exact mem_singleton 0
    · rw [closure_singleton, he'0]
      ext w
      constructor
      · rintro ⟨-, hw⟩
        exact hw
      · intro hw
        exact ⟨⟨0, mem_closedBall_self zero_le_one, he'0.trans hw.symm⟩, hw⟩
    · rw [hempty]
      exact empty_disjoint _
    · rw [shadow_map_thickenedHalfCylinderPlaneMap ho, hK, image_prodMap_id_prod, hempty,
        empty_union, hsph]
  have h3 : (peripheralValue (A : ℂ) 1 - peripheralValue (A : ℂ) 0) • Skein.SkeinModule.mk
        (Skein.thickenedOrientation (o'.restrictOpens (punctured ({0} : Set ℂ)))) ℂ A ∅ ∈
      relations (Skein.thickenedOrientation (o'.restrictOpens (punctured ({0} : Set ℂ)))) A
        (fun _ => 0) (fun _ => 1) := by
    have h12 := Submodule.sub_mem _ h1 h2
    rw [sub_smul]
    convert h12 using 1
    abel
  have h4 := (Submodule.smul_mem_iff _
    (sub_ne_zero.2 (peripheralValue_one_ne_zero_of_pow_six hA))).1 h3
  exact OperatorSpace.mk_empty_ne_zero_plane_of_colour_one o' hA (fun _ => 0) (fun _ => 1) rfl
    ((OperatorSpace.mk_eq_zero_iff o' {0} A _ _ ∅).2 h4)

end QuantumRep
