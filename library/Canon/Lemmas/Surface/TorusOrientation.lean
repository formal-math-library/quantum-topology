/-
Properties of the standard orientations of the circle and of the torus.
-/
import Canon.Surface.Torus
import Canon.Lemmas.Manifold.Orientation.TorusCover
import Canon.Lemmas.Torus.Automorphism

/-!
# The standard orientations of the circle and of the torus

The counterclockwise orientation `Surface.circleOrientation` of the circle is the one for which
`t ↦ exp (i t)` preserves orientation, the real line being oriented by the vector `1`; the
orientation `Surface.torusOrientation` of the torus `Circle × Circle` is the one for which the
covering `(s, t) ↦ (exp (i s), exp (i t))` preserves orientation, the plane being oriented as
the product of two such lines.  From this the file deduces which of the standard self-maps of
the circle and of the torus preserve orientation:

* the positive tangent vector of the circle at `x` is `i * x`, the parametrisation
  `t ↦ (cos t, sin t)` preserves orientation, and the velocity of any curve which preserves
  orientation at a time is there a positive multiple of `i` times its position;
* rotations and the power maps `z ↦ z ^ n`, `n > 0`, preserve the orientation of the circle;
  inversion `z ↦ z⁻¹`, which is complex conjugation, and the power maps with `n < 0` reverse it;
* a self-map of the torus that lifts to a linear map of the plane preserves or reverses
  orientation according to the sign of the determinant; in particular the monomial map
  `Torus.linMap a b c d : (z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` preserves orientation when
  `a * d - b * c > 0` and reverses it when `a * d - b * c < 0`, and exchanging the two factors
  reverses orientation.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Surface

/-! ### The circle -/

/-- Pushed into the complex plane by the differential of the inclusion, the tangent vector
`circleTangent x` is `i * x`: the position vector `x` turned counterclockwise by a right
angle. -/
theorem mfderiv_coe_circleTangent (x : Circle) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) x (circleTangent x) =
      Complex.I * (x : ℂ) := by
  have hcurve : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => x * Circle.exp t) 0 :=
    ((contMDiff_mul_left (I := 𝓡 1) (n := 1) (a := x)).comp
      (contMDiff_circleExp (m := 1))).mdifferentiableAt one_ne_zero
  have hx : (fun t : ℝ => x * Circle.exp t) 0 = x := by simp
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) x :=
    (Manifold.contMDiff_circle_coe (n := 1)).mdifferentiableAt one_ne_zero
  have hcomp := mfderiv_comp_of_eq hcoe hcurve hx
  have hfun : (fun z : Circle => (z : ℂ)) ∘ (fun t : ℝ => x * Circle.exp t) =
      fun t : ℝ => (x : ℂ) * Complex.exp (t * Complex.I) := by
    funext t
    simp [Circle.coe_exp]
  have hderiv : HasDerivAt (fun t : ℝ => (x : ℂ) * Complex.exp (t * Complex.I))
      ((x : ℂ) * Complex.I) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * Complex.I) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
      simpa using this
    simpa using h1.const_mul (x : ℂ)
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      ((fun z : Circle => (z : ℂ)) ∘ (fun t : ℝ => x * Circle.exp t)) 0 (1 : ℝ) =
      (x : ℂ) * Complex.I := by
    rw [hfun]
    have h := congrArg (fun L : ℝ →L[ℝ] ℂ => L (1 : ℝ)) hderiv.hasFDerivAt.hasMFDerivAt.mfderiv
    exact h.trans (by simp)
  have h3 := congrArg (fun L : ℝ →L[ℝ] ℂ => L (1 : ℝ)) hcomp
  have hx' : x * Circle.exp 0 = x := by simp
  let F : Circle → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ := fun y =>
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) y
  have h4 : F (x * Circle.exp 0) = F x := congrArg F hx'
  have h5 := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ => L (circleTangent x)) h4
  rw [mul_comm]
  exact h5.symm.trans (h3.symm.trans h2)

/-- The curve `t ↦ exp (i t)` preserves orientation from the real line, oriented by the
vector `1`, to the circle with its counterclockwise orientation. -/
theorem preserves_circleExp :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).Preserves circleOrientation Circle.exp :=
  fun s => Manifold.Orientation.preservesAt_circleExp_of_pos rfl (circleFrame (Circle.exp s)) rfl
    ((circleFrame_apply _ 0).trans (circleTangent_exp s)) one_pos

/-- A parametrisation `γ` of the circle with `γ t = (cos t, sin t)` preserves orientation from
the real line to the circle. -/
theorem preserves_cos_sin (γ : ℝ → Circle)
    (hγ : ∀ t, (γ t : ℂ) = ⟨Real.cos t, Real.sin t⟩) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).Preserves circleOrientation γ := by
  have h : γ = Circle.exp := by
    funext t
    apply Circle.ext
    rw [hγ, Circle.coe_exp]
    apply Complex.ext
    · exact (Complex.exp_ofReal_mul_I_re t).symm
    · exact (Complex.exp_ofReal_mul_I_im t).symm
  rw [h]
  exact preserves_circleExp

/-- Along a curve on the circle which preserves orientation at time `t`, from the real line
oriented by the vector `1`, the velocity in the complex plane is a positive multiple of
`i * γ t`: the curve runs counterclockwise. -/
theorem deriv_coe_of_preservesAt {γ : ℝ → Circle} {t : ℝ}
    (hγ : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).PreservesAt circleOrientation γ t) :
    ∃ c : ℝ, 0 < c ∧ deriv (fun s : ℝ => (γ s : ℂ)) t = c • (Complex.I * (γ t : ℂ)) := by
  obtain ⟨A, hA, hor⟩ := hγ
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) γ t := by
    by_contra h
    have h0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t = 0 := mfderiv_zero_of_not_mdifferentiableAt h
    have h1 : A (1 : ℝ) = 0 := (hA (1 : ℝ)).trans
      (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => L (1 : ℝ)) h0)
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (A.map_eq_zero_iff.1 h1)
  let b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) (γ t)) := circleFrame (γ t)
  have hdet : 0 < b.det fun i => A (Basis.singleton (Fin 1) ℝ i) :=
    (Manifold.reindex_map_orientation_eq_iff (finrank_self ℝ) finrank_euclideanSpace_fin _
      (Basis.singleton (Fin 1) ℝ) b A).1 hor
  have hb0 : b 0 = circleTangent (γ t) := circleFrame_apply _ 0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, A (1 : ℝ) = c • b 0 :=
    ⟨b.repr (A (1 : ℝ)) 0, by
      have h := b.sum_repr (A (1 : ℝ))
      rw [Fin.sum_univ_one] at h
      exact h.symm⟩
  have hcdet : (b.det fun i => A (Basis.singleton (Fin 1) ℝ i)) = c :=
    Manifold.basis_det_fin_one b c _ (by rw [Basis.singleton_apply]; exact hc)
  have hcpos : 0 < c := hcdet ▸ hdet
  refine ⟨c, hcpos, ?_⟩
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (γ t) :=
    (Manifold.contMDiff_circle_coe (n := 1)).mdifferentiableAt one_ne_zero
  have hcomp := mfderiv_comp t hcoe hmd
  have h1 : deriv (fun s : ℝ => (γ s : ℂ)) t =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((fun z : Circle => (z : ℂ)) ∘ γ) t (1 : ℝ) := by
    rw [mfderiv_eq_fderiv]
    rfl
  have h2 := congrArg (fun L : ℝ →L[ℝ] ℂ => L (1 : ℝ)) hcomp
  have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t (1 : ℝ) = c • circleTangent (γ t) :=
    (hA (1 : ℝ)).symm.trans (hc.trans (congrArg (fun v => c • v) hb0))
  let F : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ :=
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (γ t)
  have h4 : F (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t (1 : ℝ)) = F (c • circleTangent (γ t)) :=
    congrArg F h3
  have h5 : F (c • circleTangent (γ t)) = c • F (circleTangent (γ t)) := F.map_smul c _
  have h6 : F (circleTangent (γ t)) = Complex.I * (γ t : ℂ) := mfderiv_coe_circleTangent (γ t)
  exact h1.trans (h2.trans (h4.trans (h5.trans (congrArg (fun z : ℂ => c • z) h6))))

/-- The counterclockwise orientation is the only orientation of the circle for which
`t ↦ exp (i t)` preserves orientation. -/
theorem eq_circleOrientation_of_preserves_circleExp {o : Manifold.Orientation (𝓡 1) Circle}
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).Preserves o Circle.exp) :
    o = circleOrientation :=
  Manifold.Orientation.eq_of_preserves_circleExp h preserves_circleExp

/-- A self-map `f` of the circle with `f (exp (i t)) = exp (i g(t))` preserves the orientation
of the circle at `exp (i s)` when `g'(s) > 0`. -/
theorem preservesAt_circleOrientation_of_lift_pos {f : Circle → Circle} {g : ℝ → ℝ} {s : ℝ}
    (hfg : ∀ t, f (Circle.exp t) = Circle.exp (g t)) (hg : 0 < deriv g s)
    (hf : MDifferentiableAt (𝓡 1) (𝓡 1) f (Circle.exp s)) :
    circleOrientation.PreservesAt circleOrientation f (Circle.exp s) :=
  Manifold.Orientation.preservesAt_circle_of_lift_pos (fun _ => rfl) preserves_circleExp
    preserves_circleExp hfg hg hf

/-- A self-map `f` of the circle with `f (exp (i t)) = exp (i g(t))` reverses the orientation
of the circle at `exp (i s)` when `g'(s) < 0`. -/
theorem preservesAt_neg_circleOrientation_of_lift_neg {f : Circle → Circle} {g : ℝ → ℝ} {s : ℝ}
    (hfg : ∀ t, f (Circle.exp t) = Circle.exp (g t)) (hg : deriv g s < 0)
    (hf : MDifferentiableAt (𝓡 1) (𝓡 1) f (Circle.exp s)) :
    circleOrientation.PreservesAt (-circleOrientation) f (Circle.exp s) :=
  Manifold.Orientation.preservesAt_neg_circle_of_lift_neg (fun _ => rfl) preserves_circleExp
    preserves_circleExp hfg hg hf

/-- Rotations preserve the orientation of the circle. -/
theorem preserves_circleOrientation_mul_left (a : Circle) :
    circleOrientation.Preserves circleOrientation fun z => a * z := by
  obtain ⟨α, rfl⟩ := Circle.exp_surjective a
  intro x
  obtain ⟨s, rfl⟩ := Circle.exp_surjective x
  refine preservesAt_circleOrientation_of_lift_pos (g := fun t => α + t)
    (fun t => (Circle.exp_add α t).symm) ?_
    ((contMDiff_mul_left (I := 𝓡 1) (n := 1)).mdifferentiableAt one_ne_zero)
  simp

/-- Inversion `z ↦ z⁻¹` of the circle, which is complex conjugation, reverses its
orientation. -/
theorem reverses_circleOrientation_inv :
    circleOrientation.Reverses circleOrientation fun z : Circle => z⁻¹ := by
  intro x
  obtain ⟨s, rfl⟩ := Circle.exp_surjective x
  refine preservesAt_neg_circleOrientation_of_lift_neg (g := fun t => -t)
    (fun t => (Circle.exp_neg t).symm) ?_
    ((contMDiff_inv (𝓡 1) 1).mdifferentiableAt one_ne_zero)
  simp

/-- The power map `z ↦ z ^ n` of the circle preserves orientation when `n > 0`. -/
theorem preserves_circleOrientation_zpow {n : ℤ} (hn : 0 < n) :
    circleOrientation.Preserves circleOrientation fun z : Circle => z ^ n := by
  intro x
  obtain ⟨s, rfl⟩ := Circle.exp_surjective x
  refine preservesAt_circleOrientation_of_lift_pos (g := fun t => (n : ℝ) * t)
    (fun t => (Circle.exp_intCast_mul t n).symm) ?_
    ((Torus.contMDiff_circle_zpow n).mdifferentiableAt (by simp))
  simpa using hn

/-- The power map `z ↦ z ^ n` of the circle reverses orientation when `n < 0`. -/
theorem reverses_circleOrientation_zpow {n : ℤ} (hn : n < 0) :
    circleOrientation.Reverses circleOrientation fun z : Circle => z ^ n := by
  intro x
  obtain ⟨s, rfl⟩ := Circle.exp_surjective x
  refine preservesAt_neg_circleOrientation_of_lift_neg (g := fun t => (n : ℝ) * t)
    (fun t => (Circle.exp_intCast_mul t n).symm) ?_
    ((Torus.contMDiff_circle_zpow n).mdifferentiableAt (by simp))
  simpa using hn

/-! ### The torus -/

/-- The covering `(s, t) ↦ (exp (i s), exp (i t))` preserves orientation from the plane, oriented
as the product of two real lines, to the torus with its standard orientation. -/
theorem preserves_torusCover :
    ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).prod
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
        (finCongr (finrank_self ℝ).symm)).orientation)).Preserves torusOrientation
      (Prod.map Circle.exp Circle.exp) :=
  Manifold.Orientation.Preserves.prodMap preserves_circleExp preserves_circleExp
    (fun s => Manifold.mdifferentiableAt_circleExp s)
    (fun s => Manifold.mdifferentiableAt_circleExp s)

/-- The standard orientation is the only orientation of the torus for which the covering
`(s, t) ↦ (exp (i s), exp (i t))` preserves orientation. -/
theorem eq_torusOrientation_of_preserves_torusCover
    {o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    (h : ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).prod
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
        (finCongr (finrank_self ℝ).symm)).orientation)).Preserves o
      (Prod.map Circle.exp Circle.exp)) :
    o = torusOrientation :=
  Manifold.Orientation.eq_of_preserves_torusCover h preserves_torusCover

/-- A differentiable self-map `F` of the torus that lifts to the linear map
`(s, t) ↦ (a s + b t, c s + d t)` of the plane with `a * d - b * c > 0` preserves the standard
orientation of the torus. -/
theorem preserves_torusOrientation_of_linear_lift {F : Circle × Circle → Circle × Circle}
    {a b c d : ℝ}
    (hFG : ∀ q : ℝ × ℝ, F (Prod.map Circle.exp Circle.exp q) =
      Prod.map Circle.exp Circle.exp (a * q.1 + b * q.2, c * q.1 + d * q.2))
    (hdet : 0 < a * d - b * c)
    (hF : MDifferentiable ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) F) :
    torusOrientation.Preserves torusOrientation F :=
  Manifold.Orientation.preserves_torus_of_linear_lift_pos
    (w := _root_.Orientation.prod
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
    (fun _ => rfl) preserves_torusCover preserves_torusCover hFG hdet hF

/-- A differentiable self-map `F` of the torus that lifts to the linear map
`(s, t) ↦ (a s + b t, c s + d t)` of the plane with `a * d - b * c < 0` reverses the standard
orientation of the torus. -/
theorem reverses_torusOrientation_of_linear_lift {F : Circle × Circle → Circle × Circle}
    {a b c d : ℝ}
    (hFG : ∀ q : ℝ × ℝ, F (Prod.map Circle.exp Circle.exp q) =
      Prod.map Circle.exp Circle.exp (a * q.1 + b * q.2, c * q.1 + d * q.2))
    (hdet : a * d - b * c < 0)
    (hF : MDifferentiable ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) F) :
    torusOrientation.Reverses torusOrientation F :=
  Manifold.Orientation.preserves_neg_torus_of_linear_lift_neg
    (w := _root_.Orientation.prod
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
    (fun _ => rfl) preserves_torusCover preserves_torusCover hFG hdet hF

/-- The monomial map `(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` of the torus lifts to the linear
map `(s, t) ↦ (a s + b t, c s + d t)` of the plane. -/
theorem linMap_torusCover (a b c d : ℤ) (q : ℝ × ℝ) :
    Torus.linMap a b c d (Prod.map Circle.exp Circle.exp q) =
      Prod.map Circle.exp Circle.exp
        ((a : ℝ) * q.1 + (b : ℝ) * q.2, (c : ℝ) * q.1 + (d : ℝ) * q.2) := by
  simp [Torus.linMap, Circle.exp_add]

/-- The monomial map `(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` of the torus preserves the
standard orientation when `a * d - b * c > 0`; this holds in particular for the matrices of
`SL(2, ℤ)`. -/
theorem preserves_torusOrientation_linMap {a b c d : ℤ} (h : 0 < a * d - b * c) :
    torusOrientation.Preserves torusOrientation (Torus.linMap a b c d) :=
  preserves_torusOrientation_of_linear_lift (linMap_torusCover a b c d) (by exact_mod_cast h)
    ((Torus.contMDiff_linMap a b c d).mdifferentiable (by simp))

/-- The monomial map `(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` of the torus reverses the
standard orientation when `a * d - b * c < 0`. -/
theorem reverses_torusOrientation_linMap {a b c d : ℤ} (h : a * d - b * c < 0) :
    torusOrientation.Reverses torusOrientation (Torus.linMap a b c d) :=
  reverses_torusOrientation_of_linear_lift (linMap_torusCover a b c d) (by exact_mod_cast h)
    ((Torus.contMDiff_linMap a b c d).mdifferentiable (by simp))

/-- Exchanging the two factors reverses the standard orientation of the torus. -/
theorem reverses_torusOrientation_swap :
    torusOrientation.Reverses torusOrientation (Prod.swap : Circle × Circle → Circle × Circle) :=
  reverses_torusOrientation_of_linear_lift (a := 0) (b := 1) (c := 1) (d := 0)
    (fun q => by
      simp only [zero_mul, one_mul, zero_add, add_zero]
      rfl) (by norm_num)
    ((contMDiff_snd.prodMk contMDiff_fst : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) 1
      (Prod.swap : Circle × Circle → Circle × Circle)).mdifferentiable one_ne_zero)

end Surface
