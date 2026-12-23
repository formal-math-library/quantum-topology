/-
The end collar of the complement of a knot of the 3-sphere given by a tube of the knot.
-/
import Canon.Knot.Complement
import Canon.Knot.Tube
import Canon.Skein.CollarAction
import Canon.Surface.Torus
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Torus.Covering
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The collar of a knot complement given by a tube

A tube `T` of a knot `K` of the 3-sphere parametrises a neighbourhood of the knot by the open
solid torus `S¹ × ℂ`.  Off the core it gives a collar of the end of the complement of `K`: the
point `((a, b), t)` of the thickened torus goes to `T 0 (arg b, exp (-t) a)`.  The first circle
runs around the knot, in the direction of the meridian, the second one along the knot, and the
height `t` grows towards the knot: the torus of height `t` is the boundary of the solid torus of
radius `exp (-t)`.

## Main definitions and results

* `Skein.tubeCollar T`: the collar.
* `Skein.isLocalDiffeomorph_tubeCollar`, `Skein.injective_tubeCollar`,
  `Skein.isClosed_image_tubeCollar`: it is an injective local diffeomorphism, and the part at the
  nonnegative heights is closed in the complement.
* `Skein.isCollarOfEnd_tubeCollar_or_neg`: for each orientation of the complement it is an end
  collar for this orientation or for the opposite one, the torus carrying its standard
  orientation.
* `Skein.val_image_tubeCollar_annulus`: the annulus around the curve of slope `(1, 0)` at the
  height `ℓ` goes to the band around the meridian circle of radius `exp (-ℓ)`.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A point of a solid torus of a tube lies on the link exactly if it lies on the core. -/
theorem apply_mem_carrier_iff (T : Tube L) (i : Fin n) (t : ℝ) (w : ℂ) :
    T i (t, w) ∈ L.carrier ↔ w = 0 := by
  constructor
  · intro h
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
    have h1 : T j (s, 0) = T i (t, w) := (T.core j s).trans hs
    exact (T.injective h1).2.1.symm
  · rintro rfl
    rw [T.core]
    exact L.apply_mem_carrier i t

end Knot.Tube

namespace Skein

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The collar of the complement of a knot given by a tube `T`: the point `((a, b), t)` of the
thickened torus goes to `T 0 (arg b, exp (-t) a)`. -/
def tubeCollar (T : Knot.Tube K) (p : (Circle × Circle) × ℝ) : K.complement :=
  ⟨T 0 (Complex.arg (p.1.2 : ℂ), (Real.exp (-p.2) : ℂ) * (p.1.1 : ℂ)), by
    show _ ∉ K.carrier
    rw [T.apply_mem_carrier_iff]
    exact mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') (Circle.coe_ne_zero _)⟩

/-- The point of the collar in the 3-sphere. -/
theorem coe_tubeCollar (T : Knot.Tube K) (p : (Circle × Circle) × ℝ) :
    (tubeCollar T p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (Complex.arg (p.1.2 : ℂ), (Real.exp (-p.2) : ℂ) * (p.1.1 : ℂ)) := rfl

/-- The collar in the angular coordinates of the two circles. -/
theorem coe_tubeCollar_exp (T : Knot.Tube K) (x y t : ℝ) :
    (tubeCollar T ((Circle.exp x, Circle.exp y), t) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (y, (Real.exp (-t) : ℂ) * Complex.exp (x * Complex.I)) := by
  rw [coe_tubeCollar]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp y))
  show T 0 (Complex.arg (Circle.exp y : ℂ), (Real.exp (-t) : ℂ) * (Circle.exp x : ℂ)) = _
  rw [hk, T.apply_add_int_mul, Circle.coe_exp]

/-- Every point of the solid torus off the core is a point of the collar. -/
theorem coe_tubeCollar_arg_log (T : Knot.Tube K) (s : ℝ) {w : ℂ} (hw : w ≠ 0) :
    (tubeCollar T ((Circle.exp (Complex.arg w), Circle.exp s), -Real.log ‖w‖) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 (s, w) := by
  rw [coe_tubeCollar_exp, neg_neg, Real.exp_log (norm_pos_iff.2 hw),
    Complex.norm_mul_exp_arg_mul_I]

/-- The collar is injective. -/
theorem injective_tubeCollar (T : Knot.Tube K) : Injective (tubeCollar T) := by
  rintro ⟨⟨a, b⟩, t⟩ ⟨⟨a', b'⟩, t'⟩ h
  have h1 := congrArg Subtype.val h
  rw [coe_tubeCollar, coe_tubeCollar] at h1
  obtain ⟨-, hw, k, hk⟩ := T.injective h1
  simp only at hw hk
  have hn := congrArg norm hw
  rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at hn
  have ht : t = t' := neg_injective (Real.exp_injective hn)
  subst ht
  have ha : a = a' := Circle.ext
    (mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos (-t)).ne') hw)
  have hb : b = b' := by
    rw [← Circle.exp_arg b, ← Circle.exp_arg b', Circle.exp_eq_exp]
    exact ⟨k, by linarith⟩
  rw [ha, hb]

/-- A point of the collar at the height `t` lies in the solid torus of radius `r` of the tube
exactly if `exp (-t) ≤ r`. -/
theorem coe_tubeCollar_mem_image_closedBall_iff (T : Knot.Tube K) (p : (Circle × Circle) × ℝ)
    (r : ℝ) :
    (tubeCollar T p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      T 0 '' (univ ×ˢ closedBall (0 : ℂ) r) ↔ Real.exp (-p.2) ≤ r := by
  have hnorm : ‖(Real.exp (-p.2) : ℂ) * (p.1.1 : ℂ)‖ = Real.exp (-p.2) := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  rw [coe_tubeCollar]
  constructor
  · rintro ⟨⟨s, w⟩, ⟨-, hw⟩, h⟩
    have hw' : w = (Real.exp (-p.2) : ℂ) * (p.1.1 : ℂ) := (T.injective h).2.1
    rw [mem_closedBall_zero_iff, hw', hnorm] at hw
    exact hw
  · intro h
    exact ⟨_, ⟨mem_univ _, by rw [mem_closedBall_zero_iff, hnorm]; exact h⟩, rfl⟩

/-- The part of the collar at the nonnegative heights is closed in the complement of the knot:
it is the part of the closed tube off the knot. -/
theorem isClosed_image_tubeCollar (T : Knot.Tube K) :
    IsClosed (tubeCollar T '' {p | 0 ≤ p.2}) := by
  have h : tubeCollar T '' {p | 0 ≤ p.2} =
      Subtype.val ⁻¹' (T 0 '' (univ ×ˢ closedBall (0 : ℂ) 1)) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : (0 : ℝ) ≤ p.2 := hp
      exact (coe_tubeCollar_mem_image_closedBall_iff T p 1).2
        (Real.exp_le_one_iff.2 (by linarith))
    · rintro ⟨⟨s, w⟩, ⟨-, hw⟩, hx⟩
      have hw0 : w ≠ 0 := by
        intro h0
        have hx' : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ K.carrier := x.2
        rw [← hx, T.apply_mem_carrier_iff] at hx'
        exact hx' h0
      refine ⟨((Circle.exp (Complex.arg w), Circle.exp s), -Real.log ‖w‖), ?_,
        Subtype.ext ((coe_tubeCollar_arg_log T s hw0).trans hx)⟩
      show (0 : ℝ) ≤ -Real.log ‖w‖
      have := Real.log_nonpos (norm_nonneg w) (mem_closedBall_zero_iff.1 hw)
      linarith
  rw [h]
  exact (T.isCompact_image_closedBall 0 1).isClosed.preimage continuous_subtype_val

/-- A subset of the complement whose image misses the solid torus of radius `exp (-c)` of the
tube misses the part of the collar at the heights at least `c`. -/
theorem disjoint_image_tubeCollar (T : Knot.Tube K) {X : Set K.complement} {c : ℝ}
    (h : Disjoint (Subtype.val '' X) (T 0 '' (univ ×ˢ closedBall (0 : ℂ) (Real.exp (-c))))) :
    Disjoint (tubeCollar T '' {p | c ≤ p.2}) X := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ hX
  have hp' : c ≤ p.2 := hp
  exact disjoint_left.1 h ⟨_, hX, rfl⟩
    ((coe_tubeCollar_mem_image_closedBall_iff T p _).2 (Real.exp_le_exp.2 (by linarith)))

/-- The annulus around the curve of slope `(1, 0)` of the torus of height `ℓ` goes to the band
around the meridian circle of radius `exp (-ℓ)` of the tube. -/
theorem val_image_tubeCollar_annulus (T : Knot.Tube K) (ℓ : ℝ) :
    Subtype.val '' (tubeCollar T ''
      ((range fun x : Circle × Icc (-1 : ℝ) 1 => (x.1, Circle.exp x.2)) ×ˢ {ℓ})) =
      T 0 '' (Icc (-1 : ℝ) 1 ×ˢ sphere (0 : ℂ) (Real.exp (-ℓ))) := by
  have hπ := Real.pi_gt_three
  ext x
  constructor
  · rintro ⟨y, ⟨p, ⟨⟨⟨a, s⟩, hp1⟩, hp2⟩, rfl⟩, rfl⟩
    have hp2' : p.2 = ℓ := hp2
    have ha : p.1.1 = a := (congrArg Prod.fst hp1).symm
    have hb : p.1.2 = Circle.exp s := (congrArg Prod.snd hp1).symm
    rw [coe_tubeCollar, ha, hb, hp2',
      Circle.arg_exp (by linarith [s.2.1]) (by linarith [s.2.2])]
    refine ⟨_, ⟨s.2, ?_⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · rintro ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw' : ‖w‖ = Real.exp (-ℓ) := mem_sphere_zero_iff_norm.1 hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw'
      exact (Real.exp_pos _).ne hw'
    have h := coe_tubeCollar_arg_log T s hw0
    rw [hw', Real.log_exp, neg_neg] at h
    exact ⟨_, ⟨((Circle.exp (Complex.arg w), Circle.exp s), ℓ),
      ⟨⟨(Circle.exp (Complex.arg w), ⟨s, hs⟩), rfl⟩, mem_singleton ℓ⟩, rfl⟩, h⟩

/-! ### The collar in the coordinates of the covering of the thickened torus -/

/-- The collar read in the angular coordinates of the two circles and in the coordinates of the
tube: the point `((x, y), t)` goes to `(y, exp (-t + i x))`. -/
def tubeCollarLift (p : (ℝ × ℝ) × ℝ) : ℝ × ℂ :=
  (p.1.2, Complex.exp (-(p.2 : ℂ) + (p.1.1 : ℂ) * Complex.I))

/-- The collar composed with the covering of the thickened torus is the tube composed with the
collar in angular coordinates. -/
theorem coe_tubeCollar_thickTorus (T : Knot.Tube K) (p : (ℝ × ℝ) × ℝ) :
    (tubeCollar T (SmoothCover.thickTorus p) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (tubeCollarLift p) := by
  rw [SmoothCover.thickTorus_apply, coe_tubeCollar_exp]
  unfold tubeCollarLift
  rw [Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_neg]

/-- The covering of the thickened torus is surjective. -/
theorem surjective_thickTorus : Surjective SmoothCover.thickTorus := fun q =>
  ⟨((Complex.arg (q.1.1 : ℂ), Complex.arg (q.1.2 : ℂ)), q.2), by
    rw [SmoothCover.thickTorus_apply, Circle.exp_arg, Circle.exp_arg]⟩

/-- The collar in angular coordinates is smooth. -/
theorem contDiff_tubeCollarLift : ContDiff ℝ ∞ tubeCollarLift := by
  unfold tubeCollarLift
  refine (contDiff_snd.comp contDiff_fst).prodMk (Complex.contDiff_exp.comp ?_)
  exact (Complex.ofRealCLM.contDiff.comp contDiff_snd).neg.add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)).mul contDiff_const)

/-- The differential of the collar in angular coordinates is injective. -/
theorem fderiv_tubeCollarLift_injective (p : (ℝ × ℝ) × ℝ) :
    Injective (fderiv ℝ tubeCollarLift p) := by
  set ℓ : (ℝ × ℝ) × ℝ →L[ℝ] ℂ :=
    -(Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)) +
      ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp
        (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))) with hℓ
  have h1 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => -(q.2 : ℂ) + (q.1.1 : ℂ) * Complex.I) ℓ p :=
    ℓ.hasFDerivAt
  have h2 := h1.cexp
  have h3 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => q.1.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) p :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt
  have h : HasFDerivAt tubeCollarLift _ p := h3.prodMk h2
  rw [h.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
  obtain ⟨hv1, hv2⟩ := hv
  have hv3 : ℓ v = 0 := by
    have : Complex.exp (-(p.2 : ℂ) + (p.1.1 : ℂ) * Complex.I) • ℓ v = 0 := hv2
    rwa [smul_eq_zero, or_iff_right (Complex.exp_ne_zero _)] at this
  have hv4 : -(v.2 : ℂ) + (v.1.1 : ℂ) * Complex.I = 0 := hv3
  have hre := congrArg Complex.re hv4
  have him := congrArg Complex.im hv4
  simp at hre him
  have hv1' : v.1.2 = 0 := hv1
  exact Prod.ext (Prod.ext him hv1') hre

/-- The tube composed with the collar in angular coordinates is a local diffeomorphism. -/
theorem isLocalDiffeomorph_tube_comp_lift (T : Knot.Tube K) :
    IsLocalDiffeomorph ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (fun p : (ℝ × ℝ) × ℝ => T 0 (tubeCollarLift p)) := by
  intro p
  have hl : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℂ) ∞ tubeCollarLift :=
    contDiff_tubeCollarLift.contMDiff
  have hG : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ (fun p : (ℝ × ℝ) × ℝ => T 0 (tubeCollarLift p)) :=
    (T.contMDiff_self 0).comp hl
  have hinj : Injective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3)
      (fun p : (ℝ × ℝ) × ℝ => T 0 (tubeCollarLift p)) p) := by
    have hc : mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (T 0 ∘ tubeCollarLift) p =
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (tubeCollarLift p)).comp
          (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℂ) tubeCollarLift p) :=
      mfderiv_comp p ((T.contMDiff_self 0).mdifferentiableAt (by simp))
        (hl.mdifferentiableAt (by simp))
    have hc' : (fun p : (ℝ × ℝ) × ℝ => T 0 (tubeCollarLift p)) = T 0 ∘ tubeCollarLift := rfl
    rw [hc', hc, mfderiv_eq_fderiv]
    exact (T.mfderiv_self_injective 0 _).comp (fderiv_tubeCollarLift_injective p)
  have hfin : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  have hbij : Bijective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3)
      (fun p : (ℝ × ℝ) × ℝ => T 0 (tubeCollarLift p)) p) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3)
        (fun p : (ℝ × ℝ) × ℝ => T 0 (tubeCollarLift p)) p).toLinearMap) hfin).mp hinj⟩
  have h := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hG y) hbij
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, modelWithCornersSelf_prod,
    ← chartedSpaceSelf_prod] at h
  exact h

/-- The collar given by a tube is a local diffeomorphism. -/
theorem isLocalDiffeomorph_tubeCollar (T : Knot.Tube K) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (tubeCollar T) := by
  intro q
  obtain ⟨p, rfl⟩ := surjective_thickTorus q
  have hthick : IsLocalDiffeomorph ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ SmoothCover.thickTorus :=
    IsLocalDiffeomorph.prodMap
      (IsLocalDiffeomorph.prodMap Manifold.isLocalDiffeomorph_circleExp
        Manifold.isLocalDiffeomorph_circleExp)
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  refine Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
    (Manifold.isLocalDiffeomorph_subtype_val K.complement _) ?_
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (hthick p) ?_
  have he : (Subtype.val ∘ tubeCollar T) ∘ SmoothCover.thickTorus =
      fun p : (ℝ × ℝ) × ℝ => T 0 (tubeCollarLift p) := funext (coe_tubeCollar_thickTorus T)
  rw [he]
  exact isLocalDiffeomorph_tube_comp_lift T p

/-- **The collar of a tube is an end collar.**  For each orientation of the complement of the
knot, the collar given by a tube is an end collar for this orientation or for the opposite one,
the torus carrying its standard orientation. -/
theorem isCollarOfEnd_tubeCollar_or_neg (T : Knot.Tube K)
    (o : Manifold.Orientation (𝓡 3) K.complement) :
    IsCollarOfEnd Surface.torusOrientation o (tubeCollar T) ∨
      IsCollarOfEnd Surface.torusOrientation (-o) (tubeCollar T) := by
  have hloc := isLocalDiffeomorph_tubeCollar T
  have hconn : IsPreconnected (univ : Set ((Circle × Circle) × ℝ)) := by
    have h := (isPreconnected_univ (α := (ℝ × ℝ) × ℝ)).image SmoothCover.thickTorus
      (SmoothCover.contMDiff_thickTorus (n := ∞)).continuous.continuousOn
    rwa [image_univ_of_surjective surjective_thickTorus] at h
  set x₀ : (Circle × Circle) × ℝ := ((1, 1), 0) with hx₀
  have hbij : Bijective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (tubeCollar T) x₀) :=
    ((hloc x₀).mfderivToContinuousLinearEquiv (by simp)).bijective
  rcases Manifold.Orientation.preservesAt_or_neg
    (thickenedOrientation Surface.torusOrientation) o hbij with h | h
  · exact Or.inl ⟨hloc, injective_tubeCollar T, fun x =>
      h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hconn (fun y _ => hloc y)
        (mem_univ x₀) (mem_univ x), isClosed_image_tubeCollar T⟩
  · exact Or.inr ⟨hloc, injective_tubeCollar T, fun x =>
      h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hconn (fun y _ => hloc y)
        (mem_univ x₀) (mem_univ x), isClosed_image_tubeCollar T⟩

end Skein
