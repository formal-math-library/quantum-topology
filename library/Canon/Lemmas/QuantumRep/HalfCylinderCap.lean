/-
The thickened half-cylinder in three-space with a cap on its boundary circle.
-/
import Canon.Lemmas.QuantumRep.HalfCylinder
import Canon.Lemmas.Skein.CylinderLinking

/-!
# A cap of the thickened half-cylinder in three-space

The map of the thickened half-cylinder `([0, ∞) × S¹) × ℝ` through the thickened torus into
`ℝ³` sends the point `((s, ζ), t)` to the point with meridian angle `arctan s`, longitude `ζ`
and tube radius `ρ = Skein.TorusChart.radius t` of the solid torus of revolution about the first
coordinate axis with core radius `4`.  Its image lies in the closed half space where the first
coordinate is not negative, and the boundary circle `s = 0` at the height `t` goes to the circle
of radius `4 + ρ` about the origin in the plane where the first coordinate vanishes.

These circles bound the lower hemispheres of the spheres of radius `4 + ρ` about the origin.
Together they form a solid cylinder in `ℝ³` which meets the image of the thickened half-cylinder
only along the boundary circles: a cap.  A band above a circle parallel to the boundary of the
half-cylinder thus lies on the side of an embedded solid cylinder, made of a collar and the
cap, which is what the linking functional needs to see that band as a trivial component.

## Main results

* `QuantumRep.halfCylinderCap`: the map `(z, t) ↦ (-(4 + ρ) √(1 - ‖z‖²), (4 + ρ) Im z,
  (4 + ρ) Re z)` of the solid cylinder onto the lower hemispheres, with its continuity and
  injectivity.
* `QuantumRep.exists_sign_embedding_thickened_halfCylinder`: for every orientation of the
  half-cylinder the map of its thickening into `ℝ³`, or its point reflection, is smooth,
  injective and orientation preserving.
* `QuantumRep.cap_thickTorusEmbedding_halfCylinder`: the cap of the boundary circle.
* `QuantumRep.exists_embedding_thickened_halfCylinder_cap`: for every orientation of the
  half-cylinder there is a smooth injective orientation-preserving map of its thickening into
  `ℝ³` together with a cap on its boundary circle.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

open Manifold (halfLineCoord halfLineMk)
open Skein.TorusChart (radius thickTorusEmbedding)

/-- The cap of the thickened half-cylinder in `ℝ³`: the disc of the points `z` with `‖z‖ ≤ 1`
at the height `t` goes onto the lower hemisphere, where the first coordinate is not positive,
of the sphere of radius `4 + ρ` about the origin, `ρ` being the tube radius of the height
`t`. -/
def halfCylinderCap (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-((4 + radius p.2) * √(1 - ‖p.1‖ ^ 2)), (4 + radius p.2) * p.1.im,
    (4 + radius p.2) * p.1.re]

/-- The cap is continuous. -/
theorem continuous_halfCylinderCap : Continuous halfCylinderCap := by
  have hρ : Continuous fun p : ℂ × ℝ => 4 + radius p.2 :=
    continuous_const.add (Skein.TorusChart.contDiff_radius.continuous.comp continuous_snd)
  have h0 : Continuous fun p : ℂ × ℝ => -((4 + radius p.2) * √(1 - ‖p.1‖ ^ 2)) :=
    (hρ.mul (continuous_const.sub (continuous_fst.norm.pow 2)).sqrt).neg
  have h1 : Continuous fun p : ℂ × ℝ => (4 + radius p.2) * p.1.im :=
    hρ.mul (Complex.continuous_im.comp continuous_fst)
  have h2 : Continuous fun p : ℂ × ℝ => (4 + radius p.2) * p.1.re :=
    hρ.mul (Complex.continuous_re.comp continuous_fst)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The cap is injective on the solid cylinder. -/
theorem injOn_halfCylinderCap : InjOn halfCylinderCap Skein.solidCylinder := by
  rintro ⟨z, t⟩ ⟨hz, -⟩ ⟨z', t'⟩ ⟨hz', -⟩ h
  have hz1 : ‖z‖ ≤ 1 := by simpa using hz
  have hz1' : ‖z'‖ ≤ 1 := by simpa using hz'
  have e0 : -((4 + radius t) * √(1 - ‖z‖ ^ 2)) = -((4 + radius t') * √(1 - ‖z'‖ ^ 2)) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have e1 : (4 + radius t) * z.im = (4 + radius t') * z'.im :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have e2 : (4 + radius t) * z.re = (4 + radius t') * z'.re :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  have hn : ∀ w : ℂ, ‖w‖ ≤ 1 → √(1 - ‖w‖ ^ 2) ^ 2 = 1 - (w.re ^ 2 + w.im ^ 2) := by
    intro w hw
    have hw2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [Real.sq_sqrt (by nlinarith [norm_nonneg w]), hw2]
  have hpos : 0 < 4 + radius t := by linarith [Skein.TorusChart.radius_pos t]
  have hpos' : 0 < 4 + radius t' := by linarith [Skein.TorusChart.radius_pos t']
  -- the squared distance to the origin gives the radius
  have hsq : (4 + radius t) ^ 2 = (4 + radius t') ^ 2 := by
    have h3 : (4 + radius t) ^ 2 = ((4 + radius t) * √(1 - ‖z‖ ^ 2)) ^ 2 +
        ((4 + radius t) * z.im) ^ 2 + ((4 + radius t) * z.re) ^ 2 := by
      rw [mul_pow, hn z hz1]
      ring
    have h4 : (4 + radius t') ^ 2 = ((4 + radius t') * √(1 - ‖z'‖ ^ 2)) ^ 2 +
        ((4 + radius t') * z'.im) ^ 2 + ((4 + radius t') * z'.re) ^ 2 := by
      rw [mul_pow, hn z' hz1']
      ring
    rw [h3, h4, e1, e2, neg_inj.1 e0]
  have hρ : 4 + radius t = 4 + radius t' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h5 | h5
    · exact h5
    · linarith
  have ht : t = t' := Skein.TorusChart.radius_injective (add_left_cancel hρ)
  rw [hρ] at e1 e2
  have hz2 : z = z' :=
    Complex.ext (mul_left_cancel₀ hpos'.ne' e2) (mul_left_cancel₀ hpos'.ne' e1)
  rw [hz2, ht]

/-- On the unit circle the cap is the image of the boundary circle of the thickened
half-cylinder. -/
theorem halfCylinderCap_circle (ζ : Circle) (t : ℝ) :
    halfCylinderCap ((ζ : ℂ), t) =
      thickTorusEmbedding (halfCylinderTorusMap (halfCylinderCollar (ζ, 0)), t) := by
  have h0 : halfLineCoord (halfLineMk 0) = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  unfold halfCylinderCap thickTorusEmbedding halfCylinderTorusMap halfCylinderCollar
  simp only [h0, Real.arctan_zero, Circle.exp_zero, Circle.coe_one, Complex.one_re,
    Complex.one_im, Circle.norm_coe, one_pow, sub_self, Real.sqrt_zero, mul_zero, mul_one,
    neg_zero]

/-- Inside the unit circle the first coordinate of the cap is negative. -/
theorem halfCylinderCap_apply_zero_neg {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) :
    halfCylinderCap (z, t) 0 < 0 := by
  have hpos : 0 < 4 + radius t := by linarith [Skein.TorusChart.radius_pos t]
  have hs : 0 < √(1 - ‖z‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg z])
  change -((4 + radius t) * √(1 - ‖z‖ ^ 2)) < 0
  exact neg_neg_of_pos (mul_pos hpos hs)

/-- On the image of the thickened half-cylinder the first coordinate is not negative. -/
theorem thickTorusEmbedding_halfCylinder_apply_zero_nonneg
    (q : (EuclideanHalfSpace 1 × Circle) × ℝ) :
    0 ≤ (thickTorusEmbedding ∘ Prod.map halfCylinderTorusMap (id : ℝ → ℝ)) q 0 := by
  change 0 ≤ radius q.2 * (Circle.exp (Real.arctan (halfLineCoord q.1.1)) : ℂ).im
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arctan]
  exact mul_nonneg (Skein.TorusChart.radius_pos _).le
    (div_nonneg (Manifold.halfLineCoord_nonneg _) (Real.sqrt_nonneg _))

/-- **The thickened half-cylinder in `ℝ³`, up to the point reflection.**  For every orientation
of the half-cylinder, the map of its thickening through the thickened torus into `ℝ³`, or the
composite of this map with the point reflection of `ℝ³`, is smooth, injective and orientation
preserving: the map is multiplied by a sign `ε`. -/
theorem exists_sign_embedding_thickened_halfCylinder
    (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × Circle)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ContMDiff (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (fun q => ε • (thickTorusEmbedding ∘ Prod.map halfCylinderTorusMap (id : ℝ → ℝ)) q) ∧
      Injective
        (fun q => ε • (thickTorusEmbedding ∘ Prod.map halfCylinderTorusMap (id : ℝ → ℝ)) q) ∧
      (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3)
        (fun q => ε • (thickTorusEmbedding ∘ Prod.map halfCylinderTorusMap (id : ℝ → ℝ)) q) := by
  have hC : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  set J : (EuclideanHalfSpace 1 × Circle) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    thickTorusEmbedding ∘ Prod.map halfCylinderTorusMap (id : ℝ → ℝ) with hJdef
  have hJ : ContMDiff (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ J :=
    contMDiff_thickTorusEmbedding_comp_halfCylinder
  have hinj : Injective J := Skein.TorusChart.injective_thickTorusEmbedding.comp
    (injective_halfCylinderTorusMap.prodMap injective_id)
  rcases preserves_or_preserves_neg (o.prod Manifold3.realLine) hJ
    bijective_mfderiv_thickTorusEmbedding_comp_halfCylinder with h | h
  · have e : (fun q => (1 : ℝ) • J q) = J := funext fun q => one_smul ℝ (J q)
    exact ⟨1, Or.inl rfl, by rw [e]; exact hJ, by rw [e]; exact hinj, by rw [e]; exact h⟩
  · -- the reflected map
    have hneg : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun v : EuclideanSpace ℝ (Fin 3) => -v) :=
      contDiff_neg.contMDiff
    have e : (fun q => (-1 : ℝ) • J q) = (fun v : EuclideanSpace ℝ (Fin 3) => -v) ∘ J :=
      funext fun q => neg_one_smul ℝ (J q)
    refine ⟨-1, Or.inr rfl, by rw [e]; exact hneg.comp hJ,
      by rw [e]; exact neg_injective.comp hinj, ?_⟩
    rw [e]
    intro x
    exact Manifold.Orientation.PreservesAt.comp (preserves_neg_euclidean_three (J x)) (h x)
      (hneg.mdifferentiableAt (by simp)) (hJ.mdifferentiableAt (by simp))

/-- **The cap of the boundary circle.**  The boundary circle of the half-cylinder is the image
of the circle under `ζ ↦ (0, ζ)`, and the map `halfCylinderCap`, multiplied by a sign `ε` as the
map of the thickened half-cylinder into `ℝ³`, is a cap of it: continuous and injective on the
solid cylinder, equal to the map of the thickened half-cylinder above the boundary circle on
the side of the cylinder, and outside the image of that map over the open disc. -/
theorem cap_thickTorusEmbedding_halfCylinder {ε : ℝ} (hε : ε ≠ 0)
    (b : ConnectedComponents (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle))) :
    Continuous (fun ζ : Circle => halfCylinderCollar (ζ, 0)) ∧
      Injective (fun ζ : Circle => halfCylinderCollar (ζ, 0)) ∧
      Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}) ⊆
        range (fun ζ : Circle => halfCylinderCollar (ζ, 0)) ∧
      ContinuousOn (fun p : ℂ × ℝ => ε • halfCylinderCap p) Skein.solidCylinder ∧
      InjOn (fun p : ℂ × ℝ => ε • halfCylinderCap p) Skein.solidCylinder ∧
      (∀ (ζ : Circle) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 → ε • halfCylinderCap ((ζ : ℂ), t) =
        ε • (thickTorusEmbedding ∘ Prod.map halfCylinderTorusMap (id : ℝ → ℝ))
          (halfCylinderCollar (ζ, 0), t)) ∧
      ∀ (z : ℂ) (t : ℝ), ‖z‖ < 1 → t ∈ Icc (-1 : ℝ) 1 → ε • halfCylinderCap (z, t) ∉
        range fun q =>
          ε • (thickTorusEmbedding ∘ Prod.map halfCylinderTorusMap (id : ℝ → ℝ)) q := by
  refine ⟨continuous_halfCylinderCollar.comp (continuous_id.prodMk continuous_const),
    fun ζ ζ' h => congrArg Prod.snd h, ?_, (continuous_halfCylinderCap.const_smul ε).continuousOn,
    fun p hp p' hp' hpp => injOn_halfCylinderCap hp hp' (smul_right_injective _ hε hpp),
    fun ζ t _ => congrArg (ε • ·) (halfCylinderCap_circle ζ t), ?_⟩
  · rw [val_image_boundaryComponent_halfCylinder, ← image_halfCylinderCollar_level le_rfl]
    rintro p ⟨⟨ζ, s⟩, ⟨-, rfl⟩, rfl⟩
    exact ⟨ζ, rfl⟩
  · rintro z t hz - ⟨q, hq⟩
    have h1 := halfCylinderCap_apply_zero_neg hz t
    rw [← smul_right_injective _ hε hq] at h1
    exact absurd (thickTorusEmbedding_halfCylinder_apply_zero_nonneg q) (not_le.2 h1)

/-- **The thickened half-cylinder in `ℝ³` with a cap.**  For every orientation of the
half-cylinder its thickening has a smooth injective orientation-preserving map `j` into `ℝ³`
such that the boundary circle has a cap: a parametrisation `g` of the boundary circle and a
continuous injective map `κ` of the solid cylinder into `ℝ³` which on the side of the cylinder
is `j` above the boundary circle and which, inside, misses the image of `j`.  This is the
hypothesis of `QuantumRep.OperatorSpace.mk_empty_ne_zero_of_pow_twelve_of_cap`. -/
theorem exists_embedding_thickened_halfCylinder_cap
    (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × Circle)) :
    ∃ j : (EuclideanHalfSpace 1 × Circle) × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j ∧ Injective j ∧
        (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j ∧
        ∀ b : ConnectedComponents
            (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle)),
          ∃ (g : Circle → EuclideanHalfSpace 1 × Circle)
            (κ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)),
            Continuous g ∧ Injective g ∧
            Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}) ⊆ range g ∧
            ContinuousOn κ Skein.solidCylinder ∧ InjOn κ Skein.solidCylinder ∧
            (∀ (ζ : Circle) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 → κ ((ζ : ℂ), t) = j (g ζ, t)) ∧
            ∀ (z : ℂ) (t : ℝ), ‖z‖ < 1 → t ∈ Icc (-1 : ℝ) 1 → κ (z, t) ∉ range j := by
  obtain ⟨ε, hε, hj, hinj, ho⟩ := exists_sign_embedding_thickened_halfCylinder o
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  exact ⟨_, hj, hinj, ho, fun b => ⟨fun ζ => halfCylinderCollar (ζ, 0),
    fun p => ε • halfCylinderCap p, cap_thickTorusEmbedding_halfCylinder hε0 b⟩⟩

end QuantumRep
