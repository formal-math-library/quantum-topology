/-
Explicit smooth closed curves on the sphere and on the torus, and links built from a shadow
curve and a height function.  Support for the tests on links in thickened surfaces.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Explicit curves for links in thickened surfaces  It provides

* `Virtual.Witnesses.shadowLink`: the link in a product `M × N` whose `i`-th component is
  `t ↦ (c i t, h i t)`, for shadow curves `c i` in `M` and height functions `h i` in `N` such
  that at every parameter one of the two has nonzero differential;
* the circles of latitude `Virtual.Witnesses.latitude` on the unit sphere of `ℝ³`, with the facts
  needed to feed them to `shadowLink`: smoothness, period `2π`, nowhere vanishing differential,
  injectivity on a period;
* velocities of curves in a product, and two criteria for a pair of vectors of a product to be
  linearly independent.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Virtual.Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- If a composite `g ∘ f` of a curve `f` with a differentiable map `g` has nonzero differential
at `t`, then so has `f`. -/
theorem mfderiv_ne_zero_of_comp {f : ℝ → M} {g : M → M'} {t : ℝ}
    (hg : MDifferentiableAt I I' g (f t)) (hf : MDifferentiableAt 𝓘(ℝ, ℝ) I f t)
    (h : mfderiv 𝓘(ℝ, ℝ) I' (g ∘ f) t ≠ 0) : mfderiv 𝓘(ℝ, ℝ) I f t ≠ 0 := by
  intro h0
  apply h
  rw [mfderiv_comp t hg hf, h0]
  simp

/-- A curve in a normed space with nonzero velocity has nonzero differential. -/
theorem mfderiv_ne_zero_of_hasDerivAt {f : ℝ → E} {t : ℝ} {v : E}
    (h : HasDerivAt f v t) (hv : v ≠ 0) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f t ≠ 0 := by
  rw [mfderiv_eq_fderiv]
  intro h0
  have h1 : fderiv ℝ f t = 0 := h0
  apply hv
  have h2 := h.hasFDerivAt.fderiv
  rw [h1] at h2
  have h3 := congrArg (fun L : ℝ →L[ℝ] E => L 1) h2
  simpa using h3.symm

/-- A nonzero continuous linear map from the line takes a nonzero value on the unit vector. -/
theorem clm_apply_one_ne_zero {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {L : ℝ →L[ℝ] F} (h : L ≠ 0) : L 1 ≠ 0 := by
  intro h0
  apply h
  refine ContinuousLinearMap.ext_ring ?_
  rw [h0]
  rfl

/-- A nonzero differential of a curve takes a nonzero value on the unit vector of the line. -/
theorem mfderiv_apply_one_ne_zero {f : ℝ → M} {t : ℝ} (h : mfderiv 𝓘(ℝ, ℝ) I f t ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) I f t (1 : ℝ) ≠ 0 :=
  clm_apply_one_ne_zero (F := E) h

/-- The velocity of a curve `t ↦ (f t, g t)` in a product is the pair of the velocities. -/
theorem mfderiv_prodMk_apply_one {f : ℝ → M} {g : ℝ → M'} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) I f t) (hg : MDifferentiableAt 𝓘(ℝ, ℝ) I' g t) :
    mfderiv 𝓘(ℝ, ℝ) (I.prod I') (fun s => (f s, g s)) t (1 : ℝ)
      = (mfderiv 𝓘(ℝ, ℝ) I f t (1 : ℝ), mfderiv 𝓘(ℝ, ℝ) I' g t (1 : ℝ)) := by
  rw [mfderiv_prodMk hf hg]
  rfl

/-- Two vectors of a product, the first on the first axis and the second off it, are linearly
independent. -/
theorem linearIndependent_pair_fst {a b : E} {c : E'} (ha : a ≠ 0) (hc : c ≠ 0) :
    LinearIndependent ℝ ![((a, 0) : E × E'), (b, c)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h2 : t • c = 0 := by simpa using congrArg Prod.snd h
  have ht : t = 0 := (smul_eq_zero.1 h2).resolve_right hc
  subst ht
  have h1 : s • a = 0 := by simpa using congrArg Prod.fst h
  exact ⟨(smul_eq_zero.1 h1).resolve_right ha, rfl⟩

/-- Two vectors of a product, the first on the second axis and the second off it, are linearly
independent. -/
theorem linearIndependent_pair_snd {a : E'} {b : E} {c : E'} (ha : a ≠ 0) (hb : b ≠ 0) :
    LinearIndependent ℝ ![((0, a) : E × E'), (b, c)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 : t • b = 0 := by simpa using congrArg Prod.fst h
  have ht : t = 0 := (smul_eq_zero.1 h1).resolve_right hb
  subst ht
  have h2 : s • a = 0 := by simpa using congrArg Prod.snd h
  exact ⟨(smul_eq_zero.1 h2).resolve_right ha, rfl⟩

/-- A vector repeated twice is not a linearly independent pair. -/
theorem not_linearIndependent_pair_self (v : E) : ¬ LinearIndependent ℝ ![v, v] := by
  rw [LinearIndependent.pair_iff]
  intro h
  have h1 := (h 1 (-1) (by simp)).1
  exact one_ne_zero h1

/-- A vector and its opposite are not a linearly independent pair. -/
theorem not_linearIndependent_pair_neg (v : E) : ¬ LinearIndependent ℝ ![v, -v] := by
  rw [LinearIndependent.pair_iff]
  intro h
  have h1 := (h 1 1 (by simp)).1
  exact one_ne_zero h1

/-- A pair of vectors is linearly independent as soon as it is equal, entry by entry, to a
linearly independent pair. -/
theorem linearIndependent_pair_congr {u v u' v' : E} (hu : u = u') (hv : v = v')
    (h : LinearIndependent ℝ ![u', v']) : LinearIndependent ℝ ![u, v] := by
  subst hu hv
  exact h

/-- The link in `M × M'` with components `t ↦ (c i t, h i t)`: the shadow curves `c i` and the
height functions `h i` are smooth and `2π`-periodic; at every parameter the shadow or the height
has nonzero differential; and two parameters with the same shadow and the same height are the
same point of the same circle. -/
def shadowLink [IsManifold I ∞ M] [T2Space M] [IsManifold I' ∞ M'] [T2Space M'] {n : ℕ}
    (c : Fin n → ℝ → M) (h : Fin n → ℝ → M')
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c i)) (hh : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I' ∞ (h i))
    (hcper : ∀ i, Function.Periodic (c i) (2 * Real.pi))
    (hhper : ∀ i, Function.Periodic (h i) (2 * Real.pi))
    (hder : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (c i) t ≠ 0 ∨ mfderiv 𝓘(ℝ, ℝ) I' (h i) t ≠ 0)
    (hinj : ∀ i j s t, c i s = c j t → h i s = h j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    Knot.Link (I.prod I') (M × M') n where
  toFun i t := (c i t, h i t)
  contMDiff' i := (hc i).prodMk (hh i)
  periodic' i t := by simp [hcper i t, hhper i t]
  mfderiv_ne_zero' i t := by
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    rcases hder i t with hd | hd
    · exact mfderiv_ne_zero_of_comp (g := Prod.fst) (I' := I)
        ((contMDiff_fst.mdifferentiable hn) _)
        ((((hc i).prodMk (hh i)).mdifferentiable hn) t) hd
    · exact mfderiv_ne_zero_of_comp (g := Prod.snd) (I' := I')
        ((contMDiff_snd.mdifferentiable hn) _)
        ((((hc i).prodMk (hh i)).mdifferentiable hn) t) hd
  injective' i j s t hst := hinj i j s t (congrArg Prod.fst hst) (congrArg Prod.snd hst)

/-- Two real numbers with the same cosine and the same sine differ by a multiple of `2π`. -/
theorem exists_int_of_cos_eq_of_sin_eq {s t : ℝ} (hc : Real.cos s = Real.cos t)
    (hs : Real.sin s = Real.sin t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h : Circle.exp s = Circle.exp t := by
    apply Circle.ext
    rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hc, hs]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  exact ⟨m, by linarith⟩

/-- The curve `t ↦ r e^{it}` of the complex plane has velocity `r e^{it} i`. -/
theorem hasDerivAt_mul_exp (r t : ℝ) :
    HasDerivAt (fun s : ℝ => (r : ℂ) * Complex.exp (s * Complex.I))
      ((r : ℂ) * (Complex.exp (t * Complex.I) * Complex.I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
  exact ((Complex.hasDerivAt_exp _).comp t h1).const_mul _

/-- Two parameters with the same image under `t ↦ e^{it}` differ by a multiple of `2π`. -/
theorem circleExp_inj {s t : ℝ} (h : Circle.exp s = Circle.exp t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  exact ⟨m, by linarith⟩

section Sphere

/-- The dimension of `ℝ³`, in the form in which the sphere of Mathlib asks for it. -/
theorem fact_finrank_three : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_three

/-- The unit sphere of three-dimensional Euclidean space. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The curve `t ↦ (r cos t, r sin t, z)` of `ℝ³`. -/
def latitudeAux (r z : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[r * Real.cos t, r * Real.sin t, z]

theorem latitudeAux_mem {r z : ℝ} (h : r ^ 2 + z ^ 2 = 1) (t : ℝ) :
    latitudeAux r z t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [latitudeAux, Real.norm_eq_abs, sq_abs]
  simp
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem contDiff_latitudeAux (r z : ℝ) : ContDiff ℝ ∞ (latitudeAux r z) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [latitudeAux] using contDiff_const.mul Real.contDiff_cos
  · simpa [latitudeAux] using contDiff_const.mul Real.contDiff_sin
  · simpa [latitudeAux] using contDiff_const

/-- The circle of latitude at height `z` on the unit sphere: `t ↦ (r cos t, r sin t, z)` with
`r² + z² = 1`. -/
def latitude (r z : ℝ) (h : r ^ 2 + z ^ 2 = 1) (t : ℝ) : S2 :=
  ⟨latitudeAux r z t, latitudeAux_mem h t⟩

theorem latitude_coe (r z : ℝ) (h : r ^ 2 + z ^ 2 = 1) (t : ℝ) :
    (latitude r z h t : EuclideanSpace ℝ (Fin 3)) = !₂[r * Real.cos t, r * Real.sin t, z] := rfl

/-- A circle of latitude is a smooth curve on the sphere. -/
theorem contMDiff_latitude (r z : ℝ) (h : r ^ 2 + z ^ 2 = 1) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (latitude r z h) :=
  (contDiff_latitudeAux r z).contMDiff.codRestrict_sphere _

/-- A circle of latitude has period `2π`. -/
theorem periodic_latitude (r z : ℝ) (h : r ^ 2 + z ^ 2 = 1) :
    Function.Periodic (latitude r z h) (2 * Real.pi) := by
  intro t
  apply Subtype.ext
  simp [latitude, latitudeAux]

/-- The complex number `x₀ + i x₁` made from the first two coordinates of a point of `ℝ³`, as a
continuous real-linear map. -/
def planeCoord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj 0)) +
    (Complex.ofRealCLM.comp (EuclideanSpace.proj 1)).smulRight Complex.I

theorem planeCoord_latitudeAux (r z t : ℝ) :
    planeCoord (latitudeAux r z t) = (r : ℂ) * Complex.exp (t * Complex.I) := by
  simp [planeCoord, latitudeAux, Complex.exp_mul_I]
  ring

/-- The differential of a circle of latitude of nonzero radius vanishes nowhere. -/
theorem mfderiv_latitude_ne_zero (r z : ℝ) (h : r ^ 2 + z ^ 2 = 1) (hr : r ≠ 0) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (latitude r z h) t ≠ 0 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun x : S2 => planeCoord (x : EuclideanSpace ℝ (Fin 3))) :=
    planeCoord.contDiff.contMDiff.comp contMDiff_coe_sphere
  refine mfderiv_ne_zero_of_comp (g := fun x : S2 => planeCoord (x : EuclideanSpace ℝ (Fin 3)))
    (I' := 𝓘(ℝ, ℂ)) ((hg.mdifferentiable hn) _)
    (((contMDiff_latitude r z h).mdifferentiable hn) t) ?_
  have h1 : (fun x : S2 => planeCoord (x : EuclideanSpace ℝ (Fin 3))) ∘ latitude r z h
      = fun s : ℝ => (r : ℂ) * Complex.exp (s * Complex.I) := by
    ext s
    exact planeCoord_latitudeAux r z s
  rw [h1]
  exact mfderiv_ne_zero_of_hasDerivAt (hasDerivAt_mul_exp r t)
    (by simp [Complex.exp_ne_zero, hr])

/-- Two parameters with the same image on a circle of latitude of nonzero radius differ by a
multiple of `2π`. -/
theorem latitude_inj (r z : ℝ) (h : r ^ 2 + z ^ 2 = 1) (hr : r ≠ 0) {s t : ℝ}
    (hst : latitude r z h s = latitude r z h t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : latitudeAux r z s = latitudeAux r z t := congrArg Subtype.val hst
  have h1 : r * Real.cos s = r * Real.cos t := by
    simpa [latitudeAux] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
  have h2 : r * Real.sin s = r * Real.sin t := by
    simpa [latitudeAux] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
  exact exists_int_of_cos_eq_of_sin_eq (mul_left_cancel₀ hr h1) (mul_left_cancel₀ hr h2)

/-- The third coordinate is constant, equal to `z`, along the circle of latitude at height `z`. -/
theorem latitude_coord_two (r z : ℝ) (h : r ^ 2 + z ^ 2 = 1) (t : ℝ) :
    (latitude r z h t : EuclideanSpace ℝ (Fin 3)) 2 = z := by
  simp [latitude, latitudeAux]

end Sphere

end Virtual.Witnesses
