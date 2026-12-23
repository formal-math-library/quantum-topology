/-
The flat round annulus with a framing that turns once around.
-/
import Canon.Models.RoundAnnulus

/-!
# The round annulus with a turned framing

Between the radii `1/2` and `1` the framing `‖x‖ e₂` of the flat round annulus is turned once around
in the plane of `x₂` and `x₃`.  On the two boundary circles it is the old one.

## Main results

* `Lasagna.RoundAnnulus.exists_turned`: the annulus with the turned framing.
-/

open scoped Manifold ContDiff
open Metric Set Lasagna.FlatDisc

noncomputable section

namespace Lasagna.RoundAnnulus

/-- The rotation by the angle `a` in the plane of the coordinates `x₂` and `x₃`. -/
def rotate (a : ℝ) (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  v + (((Real.cos a - 1) * v 2 - Real.sin a * v 3) • EuclideanSpace.single 2 (1 : ℝ) +
    (Real.sin a * v 2 + (Real.cos a - 1) * v 3) • EuclideanSpace.single 3 (1 : ℝ))

/-- The points of the plane `x₂ = x₃ = 0` stay fixed. -/
theorem rotate_plane (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : rotate a (plane y) = plane y := by
  simp [rotate, plane_apply]

theorem rotate_smul (a c : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    rotate a (c • v) = c • rotate a v := by
  ext i
  fin_cases i <;> simp [rotate] <;> ring

theorem leftInverse_rotate_neg (a : ℝ) : Function.LeftInverse (rotate (-a)) (rotate a) := by
  intro v
  have h := Real.cos_sq_add_sin_sq a
  ext i
  fin_cases i <;> simp [rotate]
  · linear_combination v 2 * h
  · linear_combination v 3 * h

/-- The angle of the turn: `0` on the sphere of radius `1/2` and `2π` on the unit sphere. -/
def angle (x : EuclideanSpace ℝ (Fin 4)) : ℝ := 2 * Real.pi * ((4 * ‖x‖ ^ 2 - 1) / 3)

theorem contDiff_angle : ContDiff ℝ ∞ angle :=
  contDiff_const.mul (((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).div_const 3)

/-- On the two boundary spheres the angle is a multiple of `2π`. -/
theorem rotate_angle {x : EuclideanSpace ℝ (Fin 4)} (h : ‖x‖ = 1 ∨ ‖x‖ = 1 / 2)
    (v : EuclideanSpace ℝ (Fin 4)) : rotate (angle x) v = v := by
  have h' : Real.cos (angle x) = 1 ∧ Real.sin (angle x) = 0 := by
    rcases h with h | h
    · have : angle x = 2 * Real.pi := by
        rw [angle, h]
        ring
      simp [this]
    · have : angle x = 0 := by
        rw [angle, h]
        ring
      simp [this]
  simp [rotate, h'.1, h'.2]

theorem contDiff_rotate_angle :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => rotate (angle x) x := by
  have hc := (Real.contDiff_cos.comp contDiff_angle).sub (contDiff_const (c := (1 : ℝ)))
  have hs := Real.contDiff_sin.comp contDiff_angle
  have h (i : Fin 4) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x i :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff
  exact contDiff_id.add ((((hc.mul (h 2)).sub (hs.mul (h 3))).smul contDiff_const).add
    (((hs.mul (h 2)).add (hc.mul (h 3))).smul contDiff_const))

/-- At the points of the plane the differential of the turn is the rotation by their angle. -/
theorem fderiv_rotate_angle (y : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (fun x => rotate (angle x) x) (plane y) v = rotate (angle (plane y)) v := by
  have ha := (contDiff_angle.differentiable (by simp) (plane y)).hasFDerivAt
  have hc := ha.cos.sub_const 1
  have hs := ha.sin
  have e (i : Fin 4) : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => x i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) (plane y) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
  have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => rotate (angle x) x) _ (plane y) :=
    (hasFDerivAt_id (𝕜 := ℝ) (plane y)).add
      ((((hc.mul (e 2)).sub (hs.mul (e 3))).smul_const (EuclideanSpace.single 2 (1 : ℝ))).add
        (((hs.mul (e 2)).add (hc.mul (e 3))).smul_const (EuclideanSpace.single 3 (1 : ℝ))))
  rw [h.fderiv]
  simp [rotate, plane_apply, EuclideanSpace.proj]

theorem tangentMap_rotate_angle (y : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 4)) :
    tangentMap (𝓡 4) (𝓡 4) (fun x => rotate (angle x) x)
      (⟨plane y, v⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) =
        ⟨plane y, rotate (angle (plane y)) v⟩ := by
  refine Bundle.TotalSpace.ext (rotate_plane _ y) (heq_of_eq ?_)
  change mfderiv (𝓡 4) (𝓡 4) (fun x => rotate (angle x) x) (plane y) v = _
  rw [mfderiv_eq_fderiv]
  exact fderiv_rotate_angle y v

/-- **The round annulus with a turned framing**: the points, bases and balls of the radial diagram
of radius `1/2`, its field `‖x‖ e₂` turned once around in the plane of `x₂` and `x₃`. -/
theorem exists_turned {D : Diagram (fun _ : Unit => roundUnknot) roundUnknot} (hD : D.IsRadial)
    (hr : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D.ball ()).toFun q = (1 / 2 : ℝ) • q) :
    ∃ D' : Diagram (fun _ : Unit => roundUnknot) roundUnknot,
      D'.ball = D.ball ∧ D'.surface.carrier = D.surface.carrier ∧
      D'.surface.frames = D.surface.frames ∧
      D'.surface.normal = (fun x => (⟨x, ‖x‖ • rotate (angle x) normalVector⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' D.surface.carrier := by
  obtain ⟨hc, hf, hn⟩ := hD.surface_eq hr
  have hplane : ∀ x ∈ D.surface.carrier, ∃ y : EuclideanSpace ℝ (Fin 2), x = plane y :=
    fun x hx =>
      let ⟨y, _, _, h⟩ := exists_plane_of_mem_cone (by norm_num) (hc.subset hx)
      ⟨y, h⟩
  have hfix : ∀ x ∈ D.surface.carrier, rotate (angle x) x = x := fun x hx => by
    obtain ⟨y, rfl⟩ := hplane x hx
    exact rotate_plane _ y
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := D.surface.exists_image uniqueMDiffOn_univ (subset_univ _)
    (contMDiff_iff_contDiff.2 contDiff_rotate_angle).contMDiffOn
    (fun x hx z hz h => (hfix x hx).symm.trans (h.trans (hfix z hz)))
    (fun x hx => by
      obtain ⟨y, rfl⟩ := hplane x hx
      rw [mfderivWithin_univ, mfderiv_eq_fderiv]
      exact fun v w h => (leftInverse_rotate_neg (angle (plane y))).injective
        ((fderiv_rotate_angle y v).symm.trans (h.trans (fderiv_rotate_angle y w))))
  simp only [tangentMapWithin_univ] at hSf hSn
  have hcar : S.carrier = D.surface.carrier :=
    hSc.trans ((image_congr hfix).trans (image_id' _))
  have hbdy : S.boundary = D.surface.boundary := hSb.trans ((image_congr fun x hx =>
    hfix x (D.surface.boundary_subset_carrier hx)).trans (image_id' _))
  have hfr : S.frames = D.surface.frames := by
    rw [hSf]
    refine Eq.trans (image_congr fun w hw => ?_) (image_id _)
    obtain ⟨x, u, v, -, -, rfl⟩ := coneFrames_subset (by norm_num) (hf.subset hw)
    exact Prod.ext
      ((tangentMap_rotate_angle x _).trans
        (Bundle.TotalSpace.ext rfl (heq_of_eq (rotate_plane _ u))))
      ((tangentMap_rotate_angle x _).trans
        (Bundle.TotalSpace.ext rfl (heq_of_eq (rotate_plane _ v))))
  have hnor : S.normal = (fun x => (⟨x, ‖x‖ • rotate (angle x) normalVector⟩ :
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' D.surface.carrier := by
    have hval : ∀ w ∈ D.surface.normal,
        tangentMap (𝓡 4) (𝓡 4) (fun x => rotate (angle x) x) w =
          ⟨w.proj, ‖w.proj‖ • rotate (angle w.proj) normalVector⟩ := fun w hw => by
      obtain ⟨y, hy⟩ := hplane _ (D.surface.proj_mem_carrier_of_mem_normal hw)
      have hw' : w = (⟨plane y, ‖w.proj‖ • normalVector⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
        (coneFraming_eq (by norm_num) (hn.subset hw)).trans
          (Bundle.TotalSpace.ext hy (HEq.refl (‖w.proj‖ • normalVector)))
      refine (congrArg (tangentMap (𝓡 4) (𝓡 4) fun x => rotate (angle x) x) hw').trans ?_
      refine (tangentMap_rotate_angle y _).trans (Bundle.TotalSpace.ext hy.symm (heq_of_eq ?_))
      exact (rotate_smul _ ‖w.proj‖ normalVector).trans (by rw [← hy])
    rw [hSn, image_congr hval, ← Set.image_image
      (fun x => (⟨x, ‖x‖ • rotate (angle x) normalVector⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) Bundle.TotalSpace.proj,
      D.surface.proj_image_normal]
  have hkeep : ∀ w ∈ D.surface.normal, (‖w.proj‖ = 1 ∨ ‖w.proj‖ = 1 / 2) → w ∈ S.normal :=
    fun w hw h => by
    rw [hnor]
    refine ⟨w.proj, D.surface.proj_mem_carrier_of_mem_normal hw, ?_⟩
    conv_rhs => rw [coneFraming_eq (by norm_num) (hn.subset hw)]
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (congrArg (‖w.proj‖ • ·) (rotate_angle h _)))
  refine ⟨{ ball := D.ball
            surface := S
            disjoint' := D.disjoint'
            inter_image' := fun i => hcar ▸ D.inter_image' i
            crosses' := fun i => ⟨hcar ▸ (D.crosses' i).1, hfr ▸ (D.crosses' i).2.1, ?_⟩
            image_subset' := D.image_subset'
            carrier_subset' := hcar ▸ D.carrier_subset'
            crosses_standard' := ⟨hcar ▸ D.crosses_standard'.1, hfr ▸ D.crosses_standard'.2.1, ?_⟩
            boundary_eq' := hbdy.trans D.boundary_eq' }, rfl, hcar, hfr, hnor⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine hkeep _ ((D.crosses' i).2.2 (mem_image_of_mem _ hv)) (Or.inr ?_)
    change ‖(D.ball i).toFun v.proj‖ = 1 / 2
    rw [hr _ (sphere_subset_closedBall v.proj.2), norm_smul, norm_eq_of_mem_sphere]
    norm_num
  · rintro _ ⟨v, hv, rfl⟩
    exact hkeep _ (D.crosses_standard'.2.2 (mem_image_of_mem _ hv))
      (Or.inl (norm_eq_of_mem_sphere v.proj))

end Lasagna.RoundAnnulus

end
