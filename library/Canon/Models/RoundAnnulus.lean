/-
The flat round annulus as a radial lasagna diagram, in coordinates.
-/
import Canon.Lasagna.Cable
import Canon.Lemmas.Lasagna.FlatDisc
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Lasagna.UnitBall.Image
import Canon.Lemmas.Lasagna.UnitBall.Split
import Canon.Lemmas.Lasagna.UnitBall.StraightFrames
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Models.RingDiagram

/-!
# The round annulus

The radial diagram over the round unknot is the flat annulus `r ≤ ‖x‖ ≤ 1` of the plane
`x₂ = x₃ = 0`, oriented like the plane and framed by `‖x‖ e₂`.

## Main results

* `Lasagna.Diagram.IsRadial.surface_eq`: points, positive bases and framing of a radial diagram.
* `Lasagna.RoundAnnulus.exists_diagram`: the round annulus.
* `Lasagna.RoundAnnulus.exists_stretched`: the same annulus with a stretched framing.
* `Lasagna.RoundAnnulus.flip`: the reflection of one coordinate, on `ℝ⁴` and on the sphere.
-/

open scoped Manifold ContDiff
open Metric Module Set Knot Lasagna.FlatDisc

noncomputable section

namespace Lasagna

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- **The surface of a radial diagram** over the ball of radius `r`: the product of the link with
`[r, 1]`, oriented by (outwards, along the link) and framed by the scaled field. -/
theorem Diagram.IsRadial.surface_eq {K : SphereLink} {D : Diagram (fun _ : Unit => K) K}
    (h : D.IsRadial) {r : ℝ}
    (hr : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (D.ball ()).toFun q = r • q) :
    D.surface.carrier = K.cone r ∧ D.surface.frames = K.coneFrames r ∧
      D.surface.normal = K.coneFraming r := by
  obtain ⟨s, hs, hball⟩ := h.exists_isStraight
  obtain ⟨r', h0, -, hball', hcar, -⟩ := h
  have e : ∀ a : ℝ, (∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D.ball ()).toFun q = a • q) → a = r := fun a ha => by
    let q : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    have hq : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp [q]
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0) ((ha q hq).symm.trans (hr q hq))
    simpa [q] using this
  have es := e s hball
  have er := e r' hball'
  subst es er
  have hsub : D.surface.carrier ⊆ {x | r' ≤ ‖x‖} := by
    rw [hcar]
    rintro _ ⟨p, -, t, ht, rfl⟩
    change r' ≤ ‖t • (p : EuclideanSpace ℝ (Fin 4))‖
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (h0.le.trans ht.1)]
    exact ht.1
  refine ⟨hcar, ?_, ?_⟩
  · rw [← hs.frames_inter]
    exact (inter_eq_left.2 fun w hw => show r' ≤ ‖w.1.proj‖ from
      @hsub w.1.proj (D.surface.proj_mem_carrier_of_mem_frames hw).1).symm
  · rw [← hs.normal_inter]
    exact (inter_eq_left.2 fun w hw => show r' ≤ ‖w.proj‖ from
      @hsub w.proj (D.surface.proj_mem_carrier_of_mem_normal hw)).symm

/-- The boundary of a surface lies on it. -/
theorem Surface.boundary_subset_carrier (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :
    S.boundary ⊆ S.carrier := by
  obtain ⟨X, _, _, _, _, _, _, i, _, -, -, -, -, -, -, hc, hb, -, -⟩ := S.exists_parametrization'
  rw [hc, hb]
  exact image_subset_range _ _

/-- The base points of the framing are the points of the surface. -/
theorem Surface.proj_image_normal (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :
    Bundle.TotalSpace.proj '' S.normal = S.carrier := by
  obtain ⟨X, _, _, _, _, _, _, i, ν, -, -, -, -, hp, -, hc, -, -, hn⟩ := S.exists_parametrization'
  rw [hc, hn, ← range_comp]
  exact congrArg range (funext hp)

namespace RoundAnnulus

/-- The point at the angle `t` of the unit circle of the plane. -/
def circle (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos t, Real.sin t]

/-- The unit tangent at the angle `t`. -/
def circle' (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[-Real.sin t, Real.cos t]

theorem norm_circle (t : ℝ) : ‖circle t‖ = 1 := by
  simp [circle, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

theorem sphereVec_tangent (t c : ℝ) :
    sphereVec ⟨SphereTube.greatCircle 0 t,
      c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (SphereTube.greatCircle 0) t (1 : ℝ)⟩ = plane (c • circle' t) :=
  mfderiv_coe_greatCircle t c

theorem sphereVec_coreField (t : ℝ) :
    sphereVec ((SphereTube.tube 0).coreField 1 0 t) = normalVector :=
  congrArg (fun v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) =>
    (v.2 : EuclideanSpace ℝ (Fin 4))) (tangentMap_coe_coreField t)

theorem coe_coreField (t : ℝ) :
    (((SphereTube.tube 0).coreField 1 0 t).proj : EuclideanSpace ℝ (Fin 4)) = plane (circle t) :=
  congrArg Bundle.TotalSpace.proj (tangentMap_coe_coreField t)

/-- The points of the product over the round unknot lie in the plane, between the two radii. -/
theorem exists_plane_of_mem_cone {r : ℝ} (hr : 0 ≤ r) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ roundUnknot.cone r) :
    ∃ y : EuclideanSpace ℝ (Fin 2), r ≤ ‖y‖ ∧ ‖y‖ ≤ 1 ∧ x = plane y := by
  obtain ⟨p, ⟨v, ⟨t, c, -, rfl⟩, rfl⟩, s, hs, rfl⟩ := hx
  have hn : ‖s • circle t‖ = s := by
    rw [norm_smul, norm_circle, mul_one, Real.norm_of_nonneg (hr.trans hs.1)]
  exact ⟨s • circle t, hn.symm ▸ hs.1, hn.symm ▸ hs.2, by
    rw [map_smul]; exact congrArg (s • ·) (coe_greatCircle_eq_plane t)⟩

/-- The positive bases of the product over the round unknot are positive in the plane. -/
theorem coneFrames_subset {r : ℝ} (hr : 0 ≤ r) : roundUnknot.coneFrames r ⊆ discFrames := by
  rintro _ ⟨v, ⟨t, c, hc, rfl⟩, s, hs, α, β, γ, δ, hd, rfl⟩
  refine ⟨s • circle t, α • circle t + (β * c) • circle' t,
    γ • circle t + (δ * c) • circle' t, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_circle, mul_one, Real.norm_of_nonneg (hr.trans hs.1)]
    exact hs.2
  · have e : (α * δ - β * γ) * c = (α * δ - β * γ) * c * (Real.cos t ^ 2 + Real.sin t ^ 2) := by
      rw [Real.cos_sq_add_sin_sq, mul_one]
    have := mul_pos hd hc
    simp [circle, circle']
    nlinarith [e]
  · refine Prod.ext ?_ ?_ <;>
      refine Bundle.TotalSpace.ext ((congrArg (s • ·) (coe_greatCircle_eq_plane t)).trans
        (map_smul plane s _).symm) (heq_of_eq ?_) <;>
      · rw [sphereVec_tangent]
        simp only [map_add, map_smul, smul_smul, coe_greatCircle_eq_plane t, circle]
        rfl

/-- The framing of the product over the round unknot is `‖x‖ e₂`. -/
theorem coneFraming_eq {r : ℝ} (hr : 0 ≤ r) {w : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    (hw : w ∈ roundUnknot.coneFraming r) :
    w = ⟨w.proj, ‖w.proj‖ • normalVector⟩ := by
  obtain ⟨v, ⟨t, rfl⟩, s, hs, rfl⟩ := hw
  rw [sphereVec_coreField]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change s • normalVector = ‖s • (_ : EuclideanSpace ℝ (Fin 4))‖ • normalVector
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (hr.trans hs.1)]

/-- The annulus between the radii `1/2` and `1` over the round unknot, with its surface in
coordinates, is a radial diagram. -/
theorem exists_diagram :
    ∃ D : Diagram (fun _ : Unit => roundUnknot) roundUnknot, D.IsRadial ∧
      (∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (D.ball ()).toFun q = (1 / 2 : ℝ) • q) ∧
      D.surface.carrier = roundUnknot.cone (1 / 2) ∧ D.surface.frames ⊆ discFrames ∧
      D.surface.normal = roundUnknot.coneFraming (1 / 2) := by
  let T := SphereTube.tube 0
  have hd : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (SphereTube.greatCircle 0) t (1 : ℝ) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) (t, (0 : ℂ)) ((1 : ℝ), (0 : ℂ)) := fun t => by
    rw [show (SphereTube.greatCircle 0 : ℝ → _) = fun s => T 0 ((1 : ℝ) * s, (0 : ℂ)) from
        funext fun s => by rw [one_mul]; exact (T.core 0 s).symm,
      T.mfderiv_parallel_apply 0 0 1 t, one_mul]
  have hK : roundUnknot.tangents = {v | ∃ (t l : ℝ), 0 < l ∧ v = ⟨T 0 (t, (0 : ℂ)),
      l • mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) (t, (0 : ℂ)) ((1 : ℝ), (0 : ℂ))⟩} := by
    ext v
    constructor
    · rintro ⟨t, l, hl, rfl⟩
      exact ⟨t, l, hl, Bundle.TotalSpace.ext (T.core 0 t).symm
        (heq_of_eq (congrArg (l • ·) (hd t)))⟩
    · rintro ⟨t, l, hl, rfl⟩
      exact ⟨t, l, hl, Bundle.TotalSpace.ext (T.core 0 t)
        (heq_of_eq (congrArg (l • ·) (hd t).symm))⟩
  obtain ⟨D, hb, hcar, hnor⟩ := Ring.exists_diagram T 0 0 1 roundUnknot one_ne_zero hK rfl
  have hc : D.surface.carrier = roundUnknot.cone (1 / 2) := by
    rw [hcar]
    ext x
    constructor
    · rintro ⟨t, ρ, hρ, rfl⟩
      exact ⟨_, ⟨_, ⟨t, 1, one_pos, rfl⟩, rfl⟩, ρ, hρ,
        congrArg (ρ • ·) (congrArg Subtype.val (T.core 0 t))⟩
    · rintro ⟨q, ⟨_, ⟨t, l, -, rfl⟩, rfl⟩, ρ, hρ, rfl⟩
      exact ⟨t, ρ, hρ, congrArg (ρ • ·) (congrArg Subtype.val (T.core 0 t)).symm⟩
  have hn : D.surface.normal = roundUnknot.coneFraming (1 / 2) := by
    rw [hnor]
    ext x
    constructor
    · rintro ⟨t, ρ, hρ, rfl⟩
      exact ⟨_, ⟨t, rfl⟩, ρ, hρ, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, ρ, hρ, rfl⟩
      exact ⟨t, ρ, hρ, rfl⟩
  have hD : D.IsRadial := by
    refine ⟨1 / 2, by norm_num, by norm_num, fun q _ => hb q, hc, ?_⟩
    rw [hn]
    ext x
    simp only [SphereLink.coneFraming, Set.mem_ofPred_eq]
    exact exists_congr fun v => and_congr_right fun _ => exists_congr fun t =>
      and_congr_right fun _ => by
        rw [tangentMap_smul_apply]
        rfl
  exact ⟨D, hD, fun q _ => hb q, hc,
    (hD.surface_eq fun q _ => hb q).2.1.trans_subset (coneFrames_subset (by norm_num)), hn⟩

/-- The product over the round unknot is not empty. -/
theorem cone_nonempty {r : ℝ} (h1 : r ≤ 1) :
    plane (circle 0) ∈ roundUnknot.cone r :=
  ⟨SphereTube.greatCircle 0 0, ⟨_, ⟨0, 1, one_pos, rfl⟩, rfl⟩, 1, ⟨h1, le_rfl⟩,
    (coe_greatCircle_eq_plane 0).symm.trans (one_smul ℝ _).symm⟩

/-- The reflection of the `j`-th coordinate. -/
def flip (j : Fin 4) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem flip_apply (j : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    flip j x i = if i = j then -x i else x i := by
  by_cases h : i = j <;> simp [flip, h]

/-- The reflection on the sphere moves the vectors by the reflection. -/
theorem sphereVec_flip (j : Fin 4)
    (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    sphereVec (tangentMap (𝓡 3) (𝓡 3) (Manifold.sphereDiffeomorph (n := 3) (flip j)) v) =
      flip j (sphereVec v) := by
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) (Manifold.sphereDiffeomorph (n := 3) (flip j)) v.proj :=
    (Manifold.sphereDiffeomorph (n := 3) (flip j)).mdifferentiable (by simp) _
  have h := mfderiv_comp v.proj (Manifold.mdifferentiableAt_coe_sphere (n := 3)
    (Manifold.sphereDiffeomorph (n := 3) (flip j) v.proj)) h1
  have hA : HasFDerivAt (⇑(flip j))
      ((flip j).toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 4) →L[ℝ] _) (v.proj : _) :=
    (flip j).toContinuousLinearEquiv.hasFDerivAt
  have h2 := Manifold.mfderiv_comp_coe_sphere (n := 3) (⇑(flip j)) v.proj hA.differentiableAt
  rw [hA.fderiv] at h2
  exact (congrArg (fun φ => φ v.2) h).symm.trans (congrArg (fun φ => φ v.2) h2)

/-- A vector of the sphere is known by its point and its vector of `ℝ⁴`. -/
theorem ext_sphereVec {v w : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h1 : v.proj = w.proj) (h2 : sphereVec v = sphereVec w) : v = w := by
  obtain ⟨p, a⟩ := v
  obtain ⟨q, b⟩ := w
  obtain rfl : p = q := h1
  exact Bundle.TotalSpace.ext rfl
    (heq_of_eq (injective_mvfderiv_subtypeVal_sphere (n := 3) p h2))

/-- The factor by which the stretch lengthens `e₂` in excess of `1`: zero on the two spheres of
radii `1/2` and `1`, positive between them. -/
def bump (x : EuclideanSpace ℝ (Fin 4)) : ℝ := (‖x‖ ^ 2 - 1 / 4) * (1 - ‖x‖ ^ 2)

/-- The map which stretches the coordinate `x₂` between the two spheres. -/
def stretch (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  x + (bump x * x 2) • normalVector

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  ((contDiff_norm_sq ℝ).sub contDiff_const).mul (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem contDiff_stretch : ContDiff ℝ ∞ stretch :=
  contDiff_id.add ((contDiff_bump.mul (EuclideanSpace.proj (2 : Fin 4)).contDiff).smul
    contDiff_const)

theorem fderiv_stretch {x : EuclideanSpace ℝ (Fin 4)} (hx : x 2 = 0)
    (v : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ stretch x v = v + (bump x * v 2) • normalVector := by
  have hb := (contDiff_bump.differentiable (by simp) x).hasFDerivAt
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).add
    ((hb.mul (EuclideanSpace.proj (2 : Fin 4)).hasFDerivAt).smul_const normalVector)
  have h' : HasFDerivAt stretch _ x := h
  rw [h'.fderiv]
  simp [hx, EuclideanSpace.proj]

theorem bump_nonneg {x : EuclideanSpace ℝ (Fin 4)} (h : 1 / 2 ≤ ‖x‖) (h' : ‖x‖ ≤ 1) :
    0 ≤ bump x :=
  mul_nonneg (by nlinarith) (by nlinarith)

theorem plane_two (y : EuclideanSpace ℝ (Fin 2)) : (plane y) 2 = 0 := by simp [plane_apply]

theorem tangentMap_stretch {y : EuclideanSpace ℝ (Fin 2)} (v : EuclideanSpace ℝ (Fin 4)) :
    tangentMap (𝓡 4) (𝓡 4) stretch (⟨plane y, v⟩ : TangentBundle (𝓡 4) _) =
      ⟨plane y, v + (bump (plane y) * v 2) • normalVector⟩ := by
  refine Bundle.TotalSpace.ext (by simp [tangentMap, stretch, plane_two]) (heq_of_eq ?_)
  change mfderiv (𝓡 4) (𝓡 4) stretch (plane y) v = _
  rw [mfderiv_eq_fderiv]
  exact fderiv_stretch (plane_two y) v

/-- **The round annulus with a stretched framing**: the points, bases and balls of the radial
diagram of radius `1/2`, its field `‖x‖ e₂` multiplied by `1 + bump`. -/
theorem exists_stretched {D : Diagram (fun _ : Unit => roundUnknot) roundUnknot}
    (hD : D.IsRadial)
    (hr : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D.ball ()).toFun q = (1 / 2 : ℝ) • q) :
    ∃ D' : Diagram (fun _ : Unit => roundUnknot) roundUnknot,
      D'.ball = D.ball ∧ D'.surface.carrier = D.surface.carrier ∧
      D'.surface.boundary = D.surface.boundary ∧ D'.surface.frames = D.surface.frames ∧
      D'.surface.normal = (fun x => (⟨x, ((1 + bump x) * ‖x‖) • normalVector⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' D.surface.carrier := by
  obtain ⟨hc, hf, hn⟩ := hD.surface_eq hr
  have hplane : ∀ x ∈ D.surface.carrier, ∃ y : EuclideanSpace ℝ (Fin 2),
      1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1 ∧ x = plane y :=
    fun x hx => exists_plane_of_mem_cone (by norm_num) (hc.subset hx)
  have hfix : ∀ x ∈ D.surface.carrier, stretch x = x := fun x hx => by
    obtain ⟨y, -, -, rfl⟩ := hplane x hx
    simp [stretch, plane_two]
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := D.surface.exists_image uniqueMDiffOn_univ (subset_univ _)
    (contMDiff_iff_contDiff.2 contDiff_stretch).contMDiffOn
    (fun x hx z hz h => by rwa [hfix x hx, hfix z hz] at h)
    (fun x hx => by
      obtain ⟨y, hy, hy', rfl⟩ := hplane x hx
      rw [mfderivWithin_univ, mfderiv_eq_fderiv]
      intro (v : EuclideanSpace ℝ (Fin 4)) (w : EuclideanSpace ℝ (Fin 4)) h
      have h' : v + (bump (plane y) * v 2) • normalVector =
          w + (bump (plane y) * w 2) • normalVector :=
        (fderiv_stretch (plane_two y) v).symm.trans (h.trans (fderiv_stretch (plane_two y) w))
      have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 4) => u 2) h'
      have hb : 0 ≤ bump (plane y) := bump_nonneg (by rwa [norm_plane]) (by rwa [norm_plane])
      simp [normalVector] at h2
      have e2 : v 2 = w 2 := by
        have : (1 + bump (plane y)) * (v 2 - w 2) = 0 := by linear_combination h2
        linarith [(mul_eq_zero.1 this).resolve_left (by linarith)]
      rw [e2] at h'
      exact add_right_cancel (G := EuclideanSpace ℝ (Fin 4)) h')
  simp only [tangentMapWithin_univ] at hSf hSn
  have hcar : S.carrier = D.surface.carrier :=
    hSc.trans ((image_congr hfix).trans (image_id' _))
  have hbd : D.surface.boundary ⊆ D.surface.carrier := D.surface.boundary_subset_carrier
  have hbdy : S.boundary = D.surface.boundary :=
    hSb.trans ((image_congr fun x hx => hfix x (hbd hx)).trans (image_id' _))
  have hfr : S.frames = D.surface.frames := by
    rw [hSf]
    refine Eq.trans (image_congr fun w hw => ?_) (image_id _)
    obtain ⟨x, u, v, -, -, rfl⟩ := coneFrames_subset (by norm_num) (hf.subset hw)
    have hz : ∀ y z : EuclideanSpace ℝ (Fin 2),
        plane z + (bump (plane y) * (plane z) 2) • normalVector = plane z := fun y z => by
      simp [plane_two]
    exact Prod.ext
      ((tangentMap_stretch _).trans (Bundle.TotalSpace.ext rfl (heq_of_eq (hz x u))))
      ((tangentMap_stretch _).trans (Bundle.TotalSpace.ext rfl (heq_of_eq (hz x v))))
  have hnor : S.normal = (fun x => (⟨x, ((1 + bump x) * ‖x‖) • normalVector⟩ :
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' D.surface.carrier := by
    have hval : ∀ w ∈ D.surface.normal, tangentMap (𝓡 4) (𝓡 4) stretch w =
        ⟨w.proj, ((1 + bump w.proj) * ‖w.proj‖) • normalVector⟩ := fun w hw => by
      obtain ⟨y, -, -, hy⟩ := hplane _ (D.surface.proj_mem_carrier_of_mem_normal hw)
      have e : ∀ c : ℝ, c • normalVector + (bump (plane y) * (c • normalVector) 2) • normalVector =
          ((1 + bump (plane y)) * c) • normalVector := fun c => by
        ext i
        fin_cases i <;> simp [normalVector]
        ring
      have hw' : w = (⟨plane y, ‖w.proj‖ • normalVector⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
        (coneFraming_eq (by norm_num) (hn.subset hw)).trans
          (Bundle.TotalSpace.ext hy (HEq.refl (‖w.proj‖ • normalVector)))
      refine (congrArg (tangentMap (𝓡 4) (𝓡 4) stretch) hw').trans ?_
      refine (tangentMap_stretch _).trans (Bundle.TotalSpace.ext hy.symm (heq_of_eq ?_))
      exact (e ‖w.proj‖).trans (by rw [← hy])
    rw [hSn, image_congr hval, ← Set.image_image
      (fun x => (⟨x, ((1 + bump x) * ‖x‖) • normalVector⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) Bundle.TotalSpace.proj,
      D.surface.proj_image_normal]
  have hzero : ∀ x : EuclideanSpace ℝ (Fin 4), (‖x‖ = 1 ∨ ‖x‖ = 1 / 2) → bump x = 0 := by
    rintro x (h | h) <;> simp [bump, h] <;> norm_num
  have hkeep : ∀ w ∈ D.surface.normal, (‖w.proj‖ = 1 ∨ ‖w.proj‖ = 1 / 2) → w ∈ S.normal :=
    fun w hw h => by
    rw [hnor]
    refine ⟨w.proj, D.surface.proj_mem_carrier_of_mem_normal hw, ?_⟩
    conv_rhs => rw [coneFraming_eq (by norm_num) (hn.subset hw)]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show ((1 + bump w.proj) * ‖w.proj‖) • normalVector = ‖w.proj‖ • normalVector
    rw [hzero _ h, add_zero, one_mul]
  refine ⟨{ ball := D.ball
            surface := S
            disjoint' := D.disjoint'
            inter_image' := fun i => hcar ▸ D.inter_image' i
            crosses' := fun i => ⟨hcar ▸ (D.crosses' i).1, hfr ▸ (D.crosses' i).2.1, ?_⟩
            image_subset' := D.image_subset'
            carrier_subset' := hcar ▸ D.carrier_subset'
            crosses_standard' := ⟨hcar ▸ D.crosses_standard'.1, hfr ▸ D.crosses_standard'.2.1, ?_⟩
            boundary_eq' := hbdy.trans D.boundary_eq' }, rfl, hcar, hbdy, hfr, hnor⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine hkeep _ ((D.crosses' i).2.2 (mem_image_of_mem _ hv)) (Or.inr ?_)
    change ‖(D.ball i).toFun v.proj‖ = 1 / 2
    rw [hr _ (sphere_subset_closedBall v.proj.2), norm_smul, norm_eq_of_mem_sphere]
    norm_num
  · rintro _ ⟨v, hv, rfl⟩
    exact hkeep _ (D.crosses_standard'.2.2 (mem_image_of_mem _ hv))
      (Or.inl (norm_eq_of_mem_sphere v.proj))

/-- The stretch is genuine at the middle of the annulus. -/
theorem bump_ne_zero {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 3 / 4) : bump x ≠ 0 := by
  simp [bump, hx]
  norm_num

end RoundAnnulus

end Lasagna

end
