/-
The curves of slopes `(1, 1)` and `(1, 0)` of the collar torus of the great circle have isotopic
cores in the complement.
-/
import Canon.Lemmas.Skein.CoreTwist
import Canon.Lemmas.Skein.TorusShellTwist
import Canon.Lemmas.Skein.UnknotComplement.Meridian

/-!
# The curves of slopes `(1, 1)` and `(1, 0)` in the complement of the great circle

Let `e` be the collar of the standard tube of the great circle `w = 0` of the 3-sphere.  In the
solid torus chart `(φ, x) ↦ (x, e^{iφ}) / √(1 + |x|²)` of the complement it sends the point
`((e^{iθ}, b), t)` of the thickened torus to the point `(θ, e^t b)`.  So the curve of slope
`(1, 0)` of the torus goes to the curve `s ↦ (2π s, 1)`, and the curve of slope `(1, 1)` to the
curve `s ↦ (2π s, e^{2π i s})`, which winds once around the core of the solid torus while it runs
along it.  The curves `s ↦ (2π s, (1 - u) e^{2π i s} + u)` join one to the other; each of them is
a graph over the circle coordinate, so the bands
`(s, t) ↦ (2π s, (1 - u) e^{2π i s} + u + t / 2)` are an isotopy of bands.

Hence the framed knots which are the images of the two curves, with the framings of the torus,
have isotopic cores, and their classes in the Kauffman bracket skein module of the complement
differ by a power of `-A³` (`Skein.exists_zpow_smul_mk_eq_of_core_eq`).

## Main results

* `Skein.UnknotComplement.twistBand`, `Skein.UnknotComplement.isBandFamily_twistBand`: the
  bands of the isotopy.
* `Skein.UnknotComplement.exists_map_torusThreaded_one_one`: the image of `(1, 1)_T` is a power
  of `-A³` times the image of `(1, 0)_T`.
-/

open Set Function Polynomial
open scoped Manifold ContDiff Real

noncomputable section

namespace Skein.UnknotComplement

open Knot.SphereTube (greatCircle zCoord wCoord tubeFun rho)
open Kirby (coTubeFun)
open Manifold3.UnknotSurgery (S3)

/-- The solid torus chart depends on its circle coordinate `φ` only through `e^{iφ}`. -/
theorem solidChart_congr {φ φ' : ℝ}
    (h : Complex.exp (φ * Complex.I) = Complex.exp (φ' * Complex.I)) (x : ℂ) :
    solidChart (φ, x) = solidChart (φ', x) := by
  refine eq_solidChart (Kirby.ext_zCoord_wCoord ?_ ?_)
  · rw [coe_solidChart, Kirby.zCoord_coTubeFun, Kirby.zCoord_coTubeFun, rho_mk, rho_mk]
  · rw [coe_solidChart, Kirby.wCoord_coTubeFun, Kirby.wCoord_coTubeFun, rho_mk, rho_mk, h]

/-- The collar in the solid torus chart, over the point `e^{iθ}` of the first circle. -/
theorem apply_exp_eq_solidChart {e : (Circle × Circle) × ℝ → greatCircle.complement}
    (he : ∀ p, ((e p : S3) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 0 (Complex.arg (p.1.2 : ℂ), (Real.exp (-p.2) : ℂ) * (p.1.1 : ℂ)))
    (θ : ℝ) (b : Circle) (t : ℝ) :
    e ((Circle.exp θ, b), t) = solidChart (θ, (Real.exp t : ℂ) * (b : ℂ)) := by
  rw [eq_solidChart_of_tubeFun he]
  refine solidChart_congr ?_ _
  have h := Complex.norm_mul_exp_arg_mul_I (Circle.exp θ : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  rw [h, Circle.coe_exp]

/-! ### The bands of the isotopy -/

/-- The coordinates in the solid torus chart of the bands of the isotopy: the point `(s, t)` of
the band of parameter `u` has circle coordinate `2π s` and disc coordinate
`(1 - u) e^{2π i s} + u + t / 2`. -/
def twistCoord (p : ℝ × ℝ × ℝ) : ℝ × ℂ :=
  (2 * π * p.2.1, (1 - (p.1 : ℂ)) * Complex.exp ((2 * π * p.2.1 : ℝ) * Complex.I) + (p.1 : ℂ) +
    ((p.2.2 / 2 : ℝ) : ℂ))

/-- A left inverse of the coordinates of the band of parameter `u`. -/
def twistCoordInv (u : ℝ) (q : ℝ × ℂ) : ℝ × ℝ :=
  (q.1 / (2 * π), 2 * (q.2 - (1 - (u : ℂ)) * Complex.exp ((q.1 : ℝ) * Complex.I) - (u : ℂ)).re)

/-- The coordinates of the band of parameter `u` are recovered by their left inverse. -/
theorem twistCoordInv_twistCoord (u : ℝ) (q : ℝ × ℝ) :
    twistCoordInv u (twistCoord (u, q)) = q := by
  refine Prod.ext ?_ ?_
  · change 2 * π * q.1 / (2 * π) = q.1
    field_simp
  · change 2 * ((1 - (u : ℂ)) * Complex.exp ((2 * π * q.1 : ℝ) * Complex.I) + (u : ℂ) +
      ((q.2 / 2 : ℝ) : ℂ) - (1 - (u : ℂ)) * Complex.exp ((2 * π * q.1 : ℝ) * Complex.I) -
      (u : ℂ)).re = q.2
    have e1 : (1 - (u : ℂ)) * Complex.exp ((2 * π * q.1 : ℝ) * Complex.I) + (u : ℂ) +
        ((q.2 / 2 : ℝ) : ℂ) - (1 - (u : ℂ)) * Complex.exp ((2 * π * q.1 : ℝ) * Complex.I) -
        (u : ℂ) = ((q.2 / 2 : ℝ) : ℂ) := by ring
    rw [e1, Complex.ofReal_re]
    ring

/-- The coordinates of the bands are smooth in the parameter and the point together. -/
theorem contDiff_twistCoord : ContDiff ℝ ∞ twistCoord := by
  have hof : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 2 * π * p.2.1 := by fun_prop
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1 : ℂ) := hof.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((2 * π * p.2.1 : ℝ) : ℂ) := hof.comp h1
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((p.2.2 / 2 : ℝ) : ℂ) :=
    hof.comp (f := fun p : ℝ × ℝ × ℝ => p.2.2 / 2) (by fun_prop)
  exact h1.prodMk ((((contDiff_const.sub hu).mul
    (Complex.contDiff_exp.comp (h2.mul contDiff_const))).add hu).add h3)

/-- The left inverse of the coordinates of a band is smooth. -/
theorem contDiff_twistCoordInv (u : ℝ) : ContDiff ℝ ∞ (twistCoordInv u) := by
  have hof : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => ((q.1 : ℝ) : ℂ) := hof.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ =>
      q.2 - (1 - (u : ℂ)) * Complex.exp ((q.1 : ℝ) * Complex.I) - (u : ℂ) :=
    (contDiff_snd.sub (contDiff_const.mul
      (Complex.contDiff_exp.comp (h1.mul contDiff_const)))).sub contDiff_const
  exact (contDiff_fst.div_const _).prodMk
    (contDiff_const.mul (Complex.reCLM.contDiff.comp h2))

/-- The band of parameter `u` of the isotopy, in the complement of the great circle. -/
def twistBand (u : ℝ) (q : ℝ × ℝ) : greatCircle.complement :=
  solidChart (twistCoord (u, q))

/-- The bands of the isotopy depend smoothly on the parameter. -/
theorem contMDiff_twistBand :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ × ℝ => twistBand p.1 p.2 :=
  contMDiff_solidChart_comp contDiff_twistCoord

/-- Each band of the isotopy is a band of the complement of the great circle. -/
theorem isBandFamily_twistBand (u : ℝ) :
    IsBandFamily (𝓡 3) fun _ : Fin 1 => twistBand u := by
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => twistCoord (u, q) :=
    contDiff_twistCoord.comp (contDiff_const.prodMk contDiff_id)
  have hper' : ∀ (s : ℝ) (m : ℤ), Complex.exp ((2 * π * (s + (m : ℝ)) : ℝ) * Complex.I) =
      Complex.exp ((2 * π * s : ℝ) * Complex.I) := by
    intro s m
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨m, ?_⟩
    push_cast
    ring
  have hper : ∀ s : ℝ, Complex.exp ((2 * π * (s + 1) : ℝ) * Complex.I) =
      Complex.exp ((2 * π * s : ℝ) * Complex.I) := by
    intro s
    have h := hper' s 1
    rwa [Int.cast_one] at h
  refine ⟨fun _ => contMDiff_solidChart_comp hg, fun _ s t => ?_, fun _ s t _ => ?_,
    fun i j s t s' t' _ _ h => ?_, fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · change solidChart (2 * π * (s + 1), _) = solidChart (2 * π * s, _)
    rw [hper s, mul_add, mul_one]
    exact solidChart_add_two_pi _ _
  · refine injective_mfderiv_solidChart_comp hg (s, t) ?_
    exact injective_fderiv_of_leftInverse (hg.differentiable (by simp) _)
      ((contDiff_twistCoordInv u).differentiable (by simp) _) (twistCoordInv_twistCoord u)
  · obtain ⟨hx, m, hm⟩ := solidChart_eq h
    have hs : s' = s + ((-m : ℤ) : ℝ) := by
      have h2 : 2 * π * s - 2 * π * s' = m * (2 * π) := hm
      have hpi : (2 * π) ≠ 0 := by positivity
      have h3 : (2 * π) * (s - s') = (2 * π) * m := by linarith
      have h4 := mul_left_cancel₀ hpi h3
      push_cast
      linarith
    refine ⟨Subsingleton.elim i j, ?_, -m, hs⟩
    have hexp : Complex.exp ((2 * π * s' : ℝ) * Complex.I) =
        Complex.exp ((2 * π * s : ℝ) * Complex.I) := by
      rw [hs, hper' s (-m)]
    have hx' : (twistCoord (u, (s', t'))).2 = (twistCoord (u, (s, t'))).2 := by
      change (1 - (u : ℂ)) * Complex.exp ((2 * π * s' : ℝ) * Complex.I) + (u : ℂ) +
        ((t' / 2 : ℝ) : ℂ) = (1 - (u : ℂ)) * Complex.exp ((2 * π * s : ℝ) * Complex.I) + (u : ℂ) +
        ((t' / 2 : ℝ) : ℂ)
      rw [hexp]
    have h1 : twistCoord (u, (s, t)) = twistCoord (u, (s, t')) := Prod.ext rfl (hx.trans hx')
    have h2 := congrArg (twistCoordInv u) h1
    rw [twistCoordInv_twistCoord, twistCoordInv_twistCoord] at h2
    exact congrArg Prod.snd h2

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **The curves of slopes `(1, 1)` and `(1, 0)` have isotopic cores.**  The homomorphism of
skein modules induced by the collar of the standard tube of the great circle sends `(1, 1)_T` to
a power of `-A³` times the image of `(1, 0)_T`. -/
theorem exists_map_torusThreaded_one_one {o : Manifold.Orientation (𝓡 3) greatCircle.complement}
    {e : (Circle × Circle) × ℝ → greatCircle.complement}
    (hj : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e) (hinj : Injective e)
    (ho : (thickenedOrientation Surface.torusOrientation).Preserves o e)
    (he : ∀ p, ((e p : S3) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 0 (Complex.arg (p.1.2 : ℂ), (Real.exp (-p.2) : ℂ) * (p.1.1 : ℂ))) :
    ∃ k : ℤ, SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A e
        (torusThreaded R A (1, 1)) =
      (((-(A ^ 3)) ^ k : Rˣ) : R) •
        SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A e
          (torusThreaded R A (1, 0)) := by
  have h11 : IsCoprime (1 : ℤ) 1 := isCoprime_one_left
  have h10 : IsCoprime (1 : ℤ) 0 := isCoprime_one_left
  have hb11 := (isBandFamily_torusSlopeBand h11).comp_of_preserves hj hinj ho
  have hb10 := (isBandFamily_torusSlopeBand h10).comp_of_preserves hj hinj ho
  -- the images of the two curves, and the two ends of the isotopy, as framed knots
  set K11 : FramedLink (𝓡 3) greatCircle.complement := ⟨_, 1, _, hb11, rfl⟩ with hK11
  set K10 : FramedLink (𝓡 3) greatCircle.complement := ⟨_, 1, _, hb10, rfl⟩ with hK10
  set J0 : FramedLink (𝓡 3) greatCircle.complement :=
    ⟨_, 1, _, isBandFamily_twistBand 0, rfl⟩ with hJ0
  set J1 : FramedLink (𝓡 3) greatCircle.complement :=
    ⟨_, 1, _, isBandFamily_twistBand 1, rfl⟩ with hJ1
  have hT11 : SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A e
      (torusThreaded R A (1, 1)) = SkeinModule.mk o R A K11 := by
    have h1 := thread_torusSlopeBand (R := R) A h11 1
    rw [Nat.cast_one, Chebyshev.C_one, one_mul] at h1
    rw [← h1, SkeinModule.map_thread_comp hj hinj ho _ (isBandFamily_torusSlopeBand h11)]
    exact thread_X o A hb11 K11 rfl
  have hT10 : SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A e
      (torusThreaded R A (1, 0)) = SkeinModule.mk o R A K10 := by
    have h1 := thread_torusSlopeBand (R := R) A h10 1
    rw [Nat.cast_one, Chebyshev.C_one, one_mul, one_mul] at h1
    rw [← h1, SkeinModule.map_thread_comp hj hinj ho _ (isBandFamily_torusSlopeBand h10)]
    exact thread_X o A hb10 K10 rfl
  -- the cores of the images are the cores of the ends of the isotopy
  have hc11 : ∀ s : ℝ, e (torusSlopeBand 1 1 (s, 0)) = twistBand 0 (s, 0) := by
    intro s
    change e ((Circle.exp (2 * π * ((1 : ℤ) : ℝ) * s), Circle.exp (2 * π * ((1 : ℤ) : ℝ) * s)), 0) =
      solidChart (2 * π * s, _)
    rw [apply_exp_eq_solidChart he, Int.cast_one, mul_one]
    refine congrArg solidChart (Prod.ext rfl ?_)
    change (Real.exp 0 : ℂ) * (Circle.exp (2 * π * s) : ℂ) =
      (1 - ((0 : ℝ) : ℂ)) * Complex.exp ((2 * π * s : ℝ) * Complex.I) + ((0 : ℝ) : ℂ) +
        ((0 / 2 : ℝ) : ℂ)
    rw [Real.exp_zero, Circle.coe_exp]
    simp
  have hc10 : ∀ s : ℝ, e (torusSlopeBand 1 0 (s, 0)) = twistBand 1 (s, 0) := by
    intro s
    change e ((Circle.exp (2 * π * ((1 : ℤ) : ℝ) * s), Circle.exp (2 * π * ((0 : ℤ) : ℝ) * s)), 0) =
      solidChart (2 * π * s, _)
    rw [apply_exp_eq_solidChart he, Int.cast_one, mul_one]
    refine congrArg solidChart (Prod.ext rfl ?_)
    change (Real.exp 0 : ℂ) * (Circle.exp (2 * π * ((0 : ℤ) : ℝ) * s) : ℂ) =
      (1 - ((1 : ℝ) : ℂ)) * Complex.exp ((2 * π * s : ℝ) * Complex.I) + ((1 : ℝ) : ℂ) +
        ((0 / 2 : ℝ) : ℂ)
    simp
  obtain ⟨k₁, hk₁⟩ := exists_zpow_smul_mk_eq_of_core_eq o finrank_euclideanSpace_fin R A
    (isBandFamily_twistBand 0) hb11 (fun _ s => hc11 s) (L := J0) (L' := K11) rfl rfl
  obtain ⟨k₂, hk₂⟩ := exists_zpow_smul_mk_eq_of_core_eq o finrank_euclideanSpace_fin R A
    hb10 (isBandFamily_twistBand 1) (fun _ s => (hc10 s).symm) (L := K10) (L' := J1) rfl rfl
  have hiso : SkeinModule.mk o R A J0 = SkeinModule.mk o R A J1 :=
    SkeinModule.mk_eq_of_isotopic o R A (FramedLink.BandIsotopic.isotopic
      ⟨1, fun u _ => twistBand u, fun _ => contMDiff_twistBand,
        fun u _ => isBandFamily_twistBand u, rfl, rfl⟩)
  refine ⟨k₁ + k₂, ?_⟩
  rw [hT11, hT10, hk₁, hiso, hk₂, smul_smul, zpow_add, Units.val_mul]

end Skein.UnknotComplement
