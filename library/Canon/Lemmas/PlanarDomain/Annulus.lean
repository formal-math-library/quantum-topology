/-
The radial map of the cylinder `[0, 1] × S¹` onto a round annulus of the plane.
-/
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.PlanarDomain.AnnulusProfile
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.HalfLineProd
import Canon.Lemmas.Bordism.CylinderOrientation
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# The cylinder as a round annulus

For an increasing radial profile `ρ`, positive at `0`, the map `(u, w) ↦ ρ(u) w` carries the
cylinder `[0, 1] × S¹` onto the closed annulus between the radii `ρ 0` and `ρ 1`.  This file
shows that the map realises the cylinder as a smooth domain of the plane, that it preserves
orientation, and that it carries the collars of the two ends of the cylinder to polar collars
when the profile is the one of `PlanarDomain.exists_annulusProfile`.

## Main definitions and results

* `PlanarDomain.annulusMap ρ`: the radial map.
* `PlanarDomain.isSmoothDomain_annulusMap`, `PlanarDomain.range_annulusMap`: it is a smooth
  domain, with image the annulus.
* `PlanarDomain.annulusMap_cylinderInCollar`, `PlanarDomain.annulusMap_cylinderOutCollar`: the
  collars.
* `PlanarDomain.preservesAt_radial`, `PlanarDomain.preservesAt_neg_radial`: the sign of a radial
  map of the half-infinite cylinder `[0, ∞) × S¹`.
* `PlanarDomain.preserves_annulusMap`: the radial map preserves orientation.
-/

open Set Filter Function
open scoped ContDiff Topology Manifold

noncomputable section

namespace PlanarDomain

/-- The radial map `(u, w) ↦ ρ(u) w` of the cylinder `[0, 1] × S¹` into the plane, for a radial
profile `ρ`. -/
def annulusMap (ρ : ℝ → ℝ) (q : Icc (0 : ℝ) 1 × Circle) : ℂ :=
  ((ρ q.1 : ℝ) : ℂ) * (q.2 : ℂ)

variable {ρ : ℝ → ℝ}

/-- A positive increasing profile is positive on the segment. -/
theorem annulusProfile_pos (hd : ∀ u, 0 < deriv ρ u) (h0 : 0 < ρ 0) (u : Icc (0 : ℝ) 1) :
    0 < ρ u :=
  lt_of_lt_of_le h0 ((strictMono_of_deriv_pos hd).monotone u.2.1)

/-- The norm of a point of the annulus is the value of the profile. -/
theorem norm_annulusMap (hd : ∀ u, 0 < deriv ρ u) (h0 : 0 < ρ 0) (q : Icc (0 : ℝ) 1 × Circle) :
    ‖annulusMap ρ q‖ = ρ q.1 := by
  rw [annulusMap, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (annulusProfile_pos hd h0 q.1).le]

/-- The direction of a point of the annulus is its angular coordinate. -/
theorem dir_annulusMap (hd : ∀ u, 0 < deriv ρ u) (h0 : 0 < ρ 0) (q : Icc (0 : ℝ) 1 × Circle) :
    dir (annulusMap ρ q) = q.2 :=
  dir_mul_coe (annulusProfile_pos hd h0 q.1) q.2

/-- The points of the annulus are not the origin. -/
theorem annulusMap_ne_zero (hd : ∀ u, 0 < deriv ρ u) (h0 : 0 < ρ 0)
    (q : Icc (0 : ℝ) 1 × Circle) : annulusMap ρ q ≠ 0 := by
  rw [← norm_pos_iff, norm_annulusMap hd h0]
  exact annulusProfile_pos hd h0 q.1

/-- The radial map of the cylinder is injective. -/
theorem injective_annulusMap (hd : ∀ u, 0 < deriv ρ u) (h0 : 0 < ρ 0) :
    Injective (annulusMap ρ) := by
  intro q q' h
  have h1 : ρ q.1 = ρ q'.1 := by rw [← norm_annulusMap hd h0, ← norm_annulusMap hd h0, h]
  have h2 : q.2 = q'.2 := by rw [← dir_annulusMap hd h0 q, ← dir_annulusMap hd h0 q', h]
  exact Prod.ext (Subtype.ext ((strictMono_of_deriv_pos hd).injective h1)) h2

/-- The radial map of the cylinder is smooth. -/
theorem contMDiff_annulusMap (hρ : ContDiff ℝ ∞ ρ) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (annulusMap ρ) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × ℂ => ((ρ q.1 : ℝ) : ℂ) * q.2) := by
    rw [contMDiff_iff]
    refine ⟨?_, fun x y => ContDiff.contDiffOn ?_⟩
    · have : Continuous ρ := hρ.continuous
      fun_prop
    · have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℂ => ((ρ q.1 : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hρ.comp contDiff_fst)
      exact h1.mul contDiff_snd
  have h2 : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun q : Icc (0 : ℝ) 1 × Circle => ((q.1 : ℝ), (q.2 : ℂ))) :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk
      (contMDiff_coe_circle.comp contMDiff_snd)
  exact h1.comp h2

/-- The radial map of the cylinder realises it as a smooth domain of the plane. -/
theorem isSmoothDomain_annulusMap (hρ : ContDiff ℝ ∞ ρ) (hd : ∀ u, 0 < deriv ρ u)
    (h0 : 0 < ρ 0) : Manifold.IsSmoothDomain ((𝓡∂ 1).prod (𝓡 1)) (annulusMap ρ) where
  injective := injective_annulusMap hd h0
  contMDiff := contMDiff_annulusMap hρ
  lift := by
    intro E' _ _ H' _ J X _ _ f x hf
    have hne : (annulusMap ρ ∘ f) x ≠ 0 := annulusMap_ne_zero hd h0 (f x)
    -- the radial coordinate
    have h1 : ContMDiffAt J 𝓘(ℝ) ∞ (fun y => (((f y).1 : Icc (0 : ℝ) 1) : ℝ)) x := by
      have hn : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun z : ℂ => ‖z‖) ((annulusMap ρ ∘ f) x) :=
        (contDiffAt_norm ℝ hne).contMDiffAt
      have hi : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (invFun ρ) ‖(annulusMap ρ ∘ f) x‖ := by
        refine (MonotoneInterpolation.contDiffAt_invFun hρ hd ?_).contMDiffAt
        exact ⟨_, (norm_annulusMap hd h0 (f x)).symm⟩
      have h := hi.comp x (hn.comp x hf)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      change ((f y).1 : ℝ) = invFun ρ ‖annulusMap ρ (f y)‖
      rw [norm_annulusMap hd h0, MonotoneInterpolation.invFun_apply hd]
    have h1c : ContinuousAt (fun y => (f y).1) x := by
      have h : ContinuousAt (fun y => projIcc (0 : ℝ) 1 zero_le_one (((f y).1 : Icc (0 : ℝ) 1) : ℝ))
          x := continuous_projIcc.continuousAt.comp h1.continuousAt
      refine h.congr (Eventually.of_forall fun y => ?_)
      exact projIcc_val zero_le_one (f y).1
    have h1' : ContMDiffAt J (𝓡∂ 1) ∞ (fun y => (f y).1) x :=
      Manifold.isRealCoord_Icc.contMDiffAt_of_coord J (fun y => (f y).1) x h1c h1
    -- the angular coordinate
    have h2 : ContMDiffAt J (𝓡 1) ∞ (fun y => (f y).2) x := by
      have h := (contMDiffAt_dir hne).comp x hf
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      exact (dir_annulusMap hd h0 (f y)).symm
    exact h1'.prodMk h2

/-- The image of the radial map is the closed annulus between the radii `ρ 0` and `ρ 1`. -/
theorem range_annulusMap (hρ : ContDiff ℝ ∞ ρ) (hd : ∀ u, 0 < deriv ρ u) (h0 : 0 < ρ 0) :
    range (annulusMap ρ) = {z : ℂ | ρ 0 ≤ ‖z‖ ∧ ‖z‖ ≤ ρ 1} := by
  have hmono := (strictMono_of_deriv_pos hd).monotone
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    change ρ 0 ≤ ‖annulusMap ρ q‖ ∧ ‖annulusMap ρ q‖ ≤ ρ 1
    rw [norm_annulusMap hd h0]
    exact ⟨hmono q.1.2.1, hmono q.1.2.2⟩
  · rintro ⟨h1, h2⟩
    have hz : z ≠ 0 := by
      rw [← norm_pos_iff]
      exact lt_of_lt_of_le h0 h1
    obtain ⟨u, hu, hu'⟩ : ∃ u ∈ Icc (0 : ℝ) 1, ρ u = ‖z‖ :=
      intermediate_value_Icc zero_le_one hρ.continuous.continuousOn ⟨h1, h2⟩
    refine ⟨(⟨u, hu⟩, dir z), ?_⟩
    change ((ρ u : ℝ) : ℂ) * (dir z : ℂ) = z
    rw [hu']
    exact norm_mul_dir hz

/-- The image of the radial map is closed. -/
theorem isClosed_range_annulusMap (hρ : ContDiff ℝ ∞ ρ) :
    IsClosed (range (annulusMap ρ)) :=
  (isCompact_range (contMDiff_annulusMap hρ).continuous).isClosed

/-! ### The collars -/

/-- Near the end `{0} × S¹`, the radial map carries the collar of the cylinder to the polar
collar of the inner circle. -/
theorem annulusMap_cylinderInCollar {ρ₀ : ℝ}
    (hin : ∀ u, u ≤ 1 / 4 → ρ u = ρ₀ * kappa (BordismB.collarProfileInv u))
    (p : EuclideanHalfSpace 1 × Circle) (hp : Manifold.halfLineCoord p.1 ≤ 1 / 2) :
    annulusMap ρ (BordismB.cylinderInCollar Circle p) =
      polar 0 ρ₀ (Manifold.halfLineCoord p.1, p.2) := by
  have ht := Manifold.halfLineCoord_nonneg p.1
  have hle : BordismB.collarProfile (Manifold.halfLineCoord p.1) ≤ 1 / 4 := by
    unfold BordismB.collarProfile
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  change ((ρ ((BordismB.cylinderInCollar Circle p).1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ) = _
  rw [BordismB.cylinderInCollar_fst, hin _ hle,
    BordismB.collarProfileInv_collarProfile (by linarith)]
  simp [polar]

/-- Near the end `{1} × S¹`, the radial map carries the collar of the cylinder to the reflected
polar collar of the unit circle. -/
theorem annulusMap_cylinderOutCollar
    (hout : ∀ u, 3 / 4 ≤ u → ρ u = kappa (-BordismB.collarProfileInv (1 - u)))
    (p : EuclideanHalfSpace 1 × Circle) (hp : Manifold.halfLineCoord p.1 ≤ 1 / 2) :
    annulusMap ρ (BordismB.cylinderOutCollar Circle p) =
      polar 0 1 (-Manifold.halfLineCoord p.1, p.2) := by
  have ht := Manifold.halfLineCoord_nonneg p.1
  have hle : BordismB.collarProfile (Manifold.halfLineCoord p.1) ≤ 1 / 4 := by
    unfold BordismB.collarProfile
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  change ((ρ ((BordismB.cylinderOutCollar Circle p).1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ) = _
  rw [BordismB.cylinderOutCollar_fst, hout _ (by linarith), sub_sub_cancel,
    BordismB.collarProfileInv_collarProfile (by linarith)]
  simp [polar]

/-! ### Orientation -/

/-- The derivative of a radial map in angular coordinates, `(t, θ) ↦ f(t) exp (θ * I)`: the
radial vector `f'(t) exp (θ * I)` in the first direction and the tangential vector
`f(t) I exp (θ * I)` in the second. -/
theorem hasFDerivAt_radialExp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) (θ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => ((f p.1 : ℝ) : ℂ) * Complex.exp (p.2 * Complex.I))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((f' : ℂ) * Complex.exp (θ * Complex.I)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (((f t : ℝ) : ℂ) * Complex.I * Complex.exp (θ * Complex.I)))
      (t, θ) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => ((f p.1 : ℝ) : ℂ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (f' : ℂ)) (t, θ) := by
    have hc : HasDerivAt (fun t : ℝ => ((f t : ℝ) : ℂ)) (f' : ℂ) t := hf.ofReal_comp
    have h := hc.hasFDerivAt.comp (t, θ) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t, θ)))
    refine h.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    simp
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => Complex.exp ((p.2 : ℂ) * Complex.I))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Complex.I * Complex.exp (θ * Complex.I)))
      (t, θ) := by
    have hc : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
        (Complex.I * Complex.exp (θ * Complex.I)) θ := by
      have h := ((hasDerivAt_id (θ : ℂ)).mul_const Complex.I).cexp
      have h' := h.comp_ofReal
      simpa [mul_comm] using h'
    have h := hc.hasFDerivAt.comp (t, θ) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t, θ)))
    refine h.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    simp
  have h3 := h1.mul h2
  refine h3.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  simp
  ring

/-- A radial map `(s, w) ↦ f(t) w` of the half-infinite cylinder `[0, ∞) × S¹` into the plane,
`t` the coordinate of `s`, preserves the orientation at the points where `f' f > 0`. -/
theorem preservesAt_radial {K : EuclideanHalfSpace 1 × Circle → ℂ} {f : ℝ → ℝ} {f' : ℝ}
    (p : EuclideanHalfSpace 1 × Circle)
    (hK : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) K p)
    (hKf : ∀ q : EuclideanHalfSpace 1 × Circle,
      K q = ((f (Manifold.halfLineCoord q.1) : ℝ) : ℂ) * (q.2 : ℂ))
    (hf : HasDerivAt f f' (Manifold.halfLineCoord p.1))
    (h : 0 < f' * f (Manifold.halfLineCoord p.1)) :
    (BordismB.halfLine.prod Surface.circleOrientation).PreservesAt planeOrientation K p := by
  obtain ⟨s, w⟩ := p
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  refine preservesAt_of_im_pos
    (G := fun p : ℝ × ℝ => ((f p.1 : ℝ) : ℂ) * Complex.exp (p.2 * Complex.I)) s θ hK
    (fun q => by rw [hKf]; rfl) (hasFDerivAt_radialExp hf θ) ?_
  rw [im_conj_radial_mul_tangential]
  exact h

/-- A radial map `(s, w) ↦ f(t) w` of the half-infinite cylinder `[0, ∞) × S¹` into the plane,
`t` the coordinate of `s`, reverses the orientation at the points where `f' f < 0`. -/
theorem preservesAt_neg_radial {K : EuclideanHalfSpace 1 × Circle → ℂ} {f : ℝ → ℝ} {f' : ℝ}
    (p : EuclideanHalfSpace 1 × Circle)
    (hK : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) K p)
    (hKf : ∀ q : EuclideanHalfSpace 1 × Circle,
      K q = ((f (Manifold.halfLineCoord q.1) : ℝ) : ℂ) * (q.2 : ℂ))
    (hf : HasDerivAt f f' (Manifold.halfLineCoord p.1))
    (h : f' * f (Manifold.halfLineCoord p.1) < 0) :
    (BordismB.halfLine.prod Surface.circleOrientation).PreservesAt (-planeOrientation) K p := by
  obtain ⟨s, w⟩ := p
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  refine preservesAt_neg_of_im_neg
    (G := fun p : ℝ × ℝ => ((f p.1 : ℝ) : ℂ) * Complex.exp (p.2 * Complex.I)) s θ hK
    (fun q => by rw [hKf]; rfl) (hasFDerivAt_radialExp hf θ) ?_
  rw [im_conj_radial_mul_tangential]
  exact h

/-- The radial map of the cylinder preserves the orientation, for the product orientation of
`[0, 1] × S¹`, segment first, and the orientation of the plane. -/
theorem preserves_annulusMap (hρ : ContDiff ℝ ∞ ρ) (hd : ∀ u, 0 < deriv ρ u) (h0 : 0 < ρ 0) :
    ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation).Preserves planeOrientation
      (annulusMap ρ) := by
  intro q
  have hAd : MDifferentiable ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) (annulusMap ρ) :=
    (contMDiff_annulusMap hρ).mdifferentiable (by simp)
  have hρd : ∀ t, HasDerivAt ρ (deriv ρ t) t := MonotoneInterpolation.hasDerivAt_of_contDiff hρ
  by_cases hq : ((q.1 : Icc (0 : ℝ) 1) : ℝ) < 1
  · -- the points off the end `{1} × S¹` lie in the chart `(t, w) ↦ (t / (1 + t), w)`
    have hu0 : 0 ≤ ((q.1 : Icc (0 : ℝ) 1) : ℝ) := q.1.2.1
    set t₀ : ℝ := (q.1 : ℝ) / (1 - (q.1 : ℝ)) with ht₀def
    have ht₀ : 0 ≤ t₀ := div_nonneg hu0 (by linarith)
    let φ : ℝ → ℝ := fun t => t / (1 + t)
    let c : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1 := fun s =>
      projIcc 0 1 zero_le_one (φ (Manifold.halfLineCoord s))
    have hφmem : ∀ t, 0 ≤ t → φ t ∈ Icc (0 : ℝ) 1 := by
      intro t ht
      refine ⟨div_nonneg ht (by linarith), ?_⟩
      change t / (1 + t) ≤ 1
      rw [div_le_one (by linarith)]
      linarith
    have hc : ∀ s, (c s : ℝ) = φ (Manifold.halfLineCoord s) := by
      intro s
      change ((projIcc (0 : ℝ) 1 zero_le_one (φ (Manifold.halfLineCoord s)) : Icc (0 : ℝ) 1) : ℝ)
        = _
      rw [projIcc_of_mem zero_le_one (hφmem _ (Manifold.halfLineCoord_nonneg s))]
    have hφ : ∀ t, 0 ≤ t → HasDerivAt φ (1 / (1 + t) ^ 2) t := by
      intro t ht
      have hne : (1 : ℝ) + t ≠ 0 := by linarith
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      have h2 : HasDerivAt φ ((1 * (1 + t) - t * 1) / (1 + t) ^ 2) t :=
        HasDerivAt.div (hasDerivAt_id t) h1 hne
      convert h2 using 1
      ring
    let p : EuclideanHalfSpace 1 × Circle := (Manifold.halfLineMk t₀, q.2)
    have hp : Manifold.halfLineCoord p.1 = t₀ := Manifold.halfLineCoord_mk_of_nonneg ht₀
    have hcp : Prod.map c id p = q := by
      refine Prod.ext (Subtype.ext ?_) rfl
      change (c p.1 : ℝ) = (q.1 : ℝ)
      rw [hc, hp]
      change t₀ / (1 + t₀) = _
      have h1 : (1 : ℝ) - (q.1 : ℝ) ≠ 0 := by linarith
      rw [ht₀def]
      field_simp
      ring
    have hcd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) c p.1 :=
      Manifold.mdifferentiableAt_halfLine_icc hc (hφ _ (Manifold.halfLineCoord_nonneg p.1))
    have hmapd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) (Prod.map c id) p :=
      MDifferentiableAt.prodMap hcd mdifferentiableAt_id
    have h1 : (BordismB.halfLine.prod Surface.circleOrientation).PreservesAt
        ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation) (Prod.map c id) p :=
      Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preservesAt_icc_of_hasDerivAt_pos hc
          (hφ _ (Manifold.halfLineCoord_nonneg p.1)) (by
            have := Manifold.halfLineCoord_nonneg p.1
            positivity))
        (Surface.circleOrientation.preservesAt_id _) hcd mdifferentiableAt_id
    have h2 : (BordismB.halfLine.prod Surface.circleOrientation).PreservesAt planeOrientation
        (annulusMap ρ ∘ Prod.map c id) p := by
      refine preservesAt_radial (f := fun t => ρ (φ t)) p
        ((hAd _).comp p hmapd) (fun q => ?_)
        (HasDerivAt.comp (h₂ := ρ) (h := φ) _ (hρd _)
          (hφ _ (Manifold.halfLineCoord_nonneg p.1))) ?_
      · change ((ρ (c q.1 : ℝ) : ℝ) : ℂ) * (q.2 : ℂ) = _
        rw [hc]
      · have h3 := hd (φ (Manifold.halfLineCoord p.1))
        have h4 : 0 < ρ (φ (Manifold.halfLineCoord p.1)) :=
          annulusProfile_pos hd h0 ⟨_, hφmem _ (Manifold.halfLineCoord_nonneg p.1)⟩
        have := Manifold.halfLineCoord_nonneg p.1
        positivity
    have h3 := Manifold.Orientation.PreservesAt.of_comp_right h1 h2 (hAd _) hmapd
    rwa [hcp] at h3
  · -- the end `{1} × S¹` lies in the collar of the cylinder
    have hq1 : ((q.1 : Icc (0 : ℝ) 1) : ℝ) = 1 := le_antisymm q.1.2.2 (not_lt.1 hq)
    let p : EuclideanHalfSpace 1 × Circle := (Manifold.halfLineMk 0, q.2)
    have hp : Manifold.halfLineCoord p.1 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
    have hcp : BordismB.cylinderOutCollar Circle p = q := by
      refine Prod.ext (Subtype.ext ?_) rfl
      rw [BordismB.cylinderOutCollar_fst, hp, BordismB.collarProfile_zero, hq1]
      norm_num
    have hcd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1))
        (BordismB.cylinderOutCollar Circle) p :=
      (BordismB.isLocalDiffeomorph_cylinderOutCollar (I := 𝓡 1) (X := Circle)).mdifferentiable
        (by simp) p
    have h1 : (BordismB.halfLine.prod Surface.circleOrientation).PreservesAt
        (-((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation))
        (BordismB.cylinderOutCollar Circle) p :=
      BordismB.reverses_cylinderOutCollar Surface.circleOrientation p
    obtain ⟨d, hd0, hcpd⟩ := BordismB.exists_hasDerivAt_collarProfile
      (Manifold.halfLineCoord_nonneg p.1)
    have h2 : (BordismB.halfLine.prod Surface.circleOrientation).PreservesAt (-planeOrientation)
        (annulusMap ρ ∘ BordismB.cylinderOutCollar Circle) p := by
      refine preservesAt_neg_radial (f := fun t => ρ (1 - BordismB.collarProfile t)) p
        ((hAd _).comp p hcd) (fun q => ?_)
        (HasDerivAt.comp (h₂ := ρ) (h := fun t => 1 - BordismB.collarProfile t) _ (hρd _)
          (hcpd.const_sub 1)) ?_
      · change ((ρ ((BordismB.cylinderOutCollar Circle q).1 : ℝ) : ℝ) : ℂ) * (q.2 : ℂ) = _
        rw [BordismB.cylinderOutCollar_fst]
      · have h3 := hd (1 - BordismB.collarProfile (Manifold.halfLineCoord p.1))
        have h4 : 0 < ρ (1 - BordismB.collarProfile (Manifold.halfLineCoord p.1)) := by
          rw [hp, BordismB.collarProfile_zero, sub_zero]
          exact annulusProfile_pos hd h0 ⟨1, by norm_num, le_rfl⟩
        have h5 : deriv ρ (1 - BordismB.collarProfile (Manifold.halfLineCoord p.1)) * -d < 0 := by
          nlinarith
        exact mul_neg_of_neg_of_pos h5 h4
    have h3 := Manifold.Orientation.PreservesAt.of_comp_right h1 h2 (hAd _) hcd
    rw [hcp] at h3
    exact Manifold.Orientation.preservesAt_neg_neg_iff.1 h3

end PlanarDomain
