/-
The crossing of two ribbons on the thickened torus as a picture over a disc of the torus.
-/
import Canon.Skein.DiagramDegree
import Canon.Lemmas.Skein.RibbonGrid
import Canon.Lemmas.Skein.TangleDiagram.VerticalArcs
import Canon.Lemmas.Bordism.FlatTorusCircleProduct

/-!
# The crossing tangle of the torus and its smoothings are diagrams

The crossing tangle of the thickened torus and its two smoothings (`Skein.RibbonGrid.plus`,
`Skein.RibbonGrid.zero`, `Skein.RibbonGrid.infty` for the covering `Skein.RibbonGrid.torusCover`)
are vertical ribbons over closed curves of the torus, so they stand in diagram position; the
torus has no boundary, so they are positively ordered.  Over the image of the standard disc
under the chart `(x, y) ↦ (exp (2πi x / 8), exp (2πi y / 8))` they are the standard crossing of
two ribbons and its two smoothings, at the heights divided by `8`, and away from the cylinder
over this disc they coincide.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RibbonGrid

section ClosedBands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S} {n : ℕ}

/-- **Closed vertical bands in diagram position.**  Let the closed bands `c i` parametrise a
boundary tangle without rectangles, and let every band stand vertically over the curve `γ i` of
the surface.  If the curves have nonzero velocity, only finitely many points of the surface lie
on two of them or twice on one of them, and at each such point exactly two branches meet, away
from the boundary and with linearly independent velocities, then the bands stand in diagram
position. -/
theorem isDiagramPosition_closedBands {c : Fin n → ℝ × ℝ → S × ℝ}
    (a : Fin 0 → ℝ × ℝ → S × ℝ) (γ : Fin n → ℝ → S) (hparam : IsTangleParam I X c a)
    (hvert : ∀ i t, ∀ s ∈ Icc (-1 : ℝ) 1, (c i (t, s)).1 = γ i t)
    (hγ' : ∀ i, ∀ t ∈ Ico (0 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc 0 1) t (1 : ℝ) ≠ 0)
    (hfin : {z : S | ∃ i i', ∃ t ∈ Ico (0 : ℝ) 1, ∃ t' ∈ Ico (0 : ℝ) 1,
      (i, t) ≠ (i', t') ∧ γ i t = z ∧ γ i' t' = z}.Finite)
    (hgen : ∀ i i', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, (i, t) ≠ (i', t') →
      γ i t = γ i' t' → γ i t ∉ I.boundary S ∧
        LinearIndependent ℝ (![mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc 0 1) t (1 : ℝ),
          mfderivWithin 𝓘(ℝ, ℝ) I (γ i') (Icc 0 1) t' (1 : ℝ)] : Fin 2 → E) ∧
        ∀ i'', ∀ t'' ∈ Ico (0 : ℝ) 1, γ i'' t'' = γ i t →
          (i'', t'') = (i, t) ∨ (i'', t'') = (i', t')) :
    IsDiagramPosition I X c a := by
  have hshadow : ∀ i, coreShadow c a (Sum.inl i) = γ i := fun i =>
    funext fun t => hvert i t 0 ⟨by norm_num, by norm_num⟩
  have hvel : ∀ i t, coreVelocity I c a (Sum.inl i) t =
      mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc 0 1) t (1 : ℝ) := fun i t => by
    unfold coreVelocity
    rw [hshadow i]
  have hinl : ∀ {p q : Fin n × ℝ}, p = q →
      ((Sum.inl p.1 : Fin n ⊕ Fin 0), p.2) = ((Sum.inl q.1 : Fin n ⊕ Fin 0), q.2) := fun e =>
    congrArg (fun q : Fin n × ℝ => ((Sum.inl q.1 : Fin n ⊕ Fin 0), q.2)) e
  refine ⟨hparam, fun i t s hs => (hvert i t s hs).trans
    (hvert i t 0 ⟨by norm_num, by norm_num⟩).symm, fun j => j.elim0, ?_, ?_, ?_⟩
  · rintro (i | j) t ht
    · rw [hvel]
      exact hγ' i t ht
    · exact j.elim0
  · refine hfin.subset ?_
    rintro z ⟨κ, κ', t, ht, t', ht', hne, hz, hz'⟩
    rcases κ with i | j
    · rcases κ' with i' | j'
      · rw [hshadow] at hz hz'
        exact ⟨i, i', t, ht, t', ht', fun e => hne (hinl e), hz, hz'⟩
      · exact j'.elim0
    · exact j.elim0
  · rintro (i | j) (i' | j') t ht t' ht' hne heq
    · rw [hshadow, hshadow] at heq
      obtain ⟨h1, h2, h3⟩ := hgen i i' t ht t' ht' (fun e => hne (hinl e)) heq
      refine ⟨by rw [hshadow]; exact h1, by rw [hvel, hvel]; exact h2, ?_⟩
      rintro (i'' | j'') t'' ht'' h''
      · rw [hshadow, hshadow] at h''
        rcases h3 i'' t'' ht'' h'' with e | e
        · exact Or.inl (hinl e)
        · exact Or.inr (hinl e)
      · exact j''.elim0
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0

end ClosedBands

/-- The chart of the torus about its base point that winds the square `[-4, 4]²` of the plane
once around: `(x, y) ↦ (exp (2πi x / 8), exp (2πi y / 8))`. -/
def torusDisc (x : EuclideanSpace ℝ (Fin 2)) : Circle × Circle :=
  (Circle.exp (2 * Real.pi * (x 0 / 8)), Circle.exp (2 * Real.pi * (x 1 / 8)))

/-- The chart of the thickened torus given by the chart `Skein.RibbonGrid.torusDisc` and the
heights divided by `8`. -/
def torusBall (p : EuclideanSpace ℝ (Fin 3)) : (Circle × Circle) × ℝ :=
  (torusDisc !₂[p 0, p 1], p 2 / 8)

/-- The chart of the torus is the covering of the torus by the plane after the homothety of
ratio `1/8`. -/
theorem torusDisc_eq_circleCover :
    torusDisc = Manifold.FlatTorus.circleCover ∘
      fun x : EuclideanSpace ℝ (Fin 2) => (1 / 8 : ℝ) • x := by
  funext x
  simp only [torusDisc, Function.comp_apply, Manifold.FlatTorus.circleCover, PiLp.smul_apply,
    smul_eq_mul]
  congr 2 <;> ring

/-- The homothety of ratio `1/8` of the plane is smooth. -/
theorem contMDiff_smul_plane :
    ContMDiff (𝓡 2) (𝓡 2) ∞ fun x : EuclideanSpace ℝ (Fin 2) => (1 / 8 : ℝ) • x :=
  (contDiff_const_smul (1 / 8 : ℝ)).contMDiff

/-- The chart of the torus is smooth. -/
theorem contMDiff_torusDisc : ContMDiff (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ torusDisc := by
  rw [torusDisc_eq_circleCover]
  exact Manifold.FlatTorus.isLocalDiffeomorph_circleCover.contMDiff.comp contMDiff_smul_plane

/-- The chart of the torus preserves orientation. -/
theorem preserves_torusDisc :
    (Manifold.Orientation.euclidean 2).Preserves Surface.torusOrientation torusDisc := by
  intro x
  rw [torusDisc_eq_circleCover]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine Manifold.Orientation.PreservesAt.comp
    (Manifold.FlatTorus.preserves_circleCover _) ?_
    (Manifold.FlatTorus.isLocalDiffeomorph_circleCover.contMDiff.mdifferentiableAt hn)
    (contMDiff_smul_plane.mdifferentiableAt hn)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (1 / 8 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hA : mfderiv (𝓡 2) (𝓡 2) (fun x : EuclideanSpace ℝ (Fin 2) => (1 / 8 : ℝ) • x) x = A :=
    A.hasFDerivAt.hasMFDerivAt.mfderiv
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl hA ?_
  have hdet : LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (1 / 8 : ℝ) ^ 2 := by
    have : (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (1 / 8 : ℝ) • LinearMap.id := rfl
    rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  rw [hdet]
  positivity

/-- Two reals of absolute value at most `3` with the same image under `x ↦ exp (2πi x / 8)`
are equal. -/
theorem eq_of_circleExp_div_eight_eq {x y : ℝ} (hx : |x| ≤ 3) (hy : |y| ≤ 3)
    (h : Circle.exp (2 * Real.pi * (x / 8)) = Circle.exp (2 * Real.pi * (y / 8))) : x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : x / 8 = y / 8 + m := by
    have : 2 * Real.pi * (x / 8) = 2 * Real.pi * (y / 8 + m) := by rw [hm]; ring
    exact mul_left_cancel₀ hπ.ne' this
  have hm0 : m = 0 := by
    have h2 : |(m : ℝ)| < 1 := by
      have : (m : ℝ) = x / 8 - y / 8 := by linarith
      rw [this, abs_lt]
      constructor <;> linarith [abs_le.1 hx, abs_le.1 hy]
    have h3 : |m| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 h3
  rw [hm0] at h1
  simp at h1
  linarith

/-- The chart of the torus is injective on the standard disc. -/
theorem injOn_torusDisc : InjOn torusDisc {x | ∀ k, |x k| ≤ 3} := by
  intro x hx y hy h
  have h0 := eq_of_circleExp_div_eight_eq (hx 0) (hy 0) (congrArg Prod.fst h)
  have h1 := eq_of_circleExp_div_eight_eq (hx 1) (hy 1) (congrArg Prod.snd h)
  ext k
  fin_cases k
  · exact h0
  · exact h1

/-- The chart of the thickened torus is the chart of scale `1/8` of its covering. -/
theorem torusBall_eq_chart : torusBall = chart torusCover := by
  funext p
  rw [chart, torusCover_apply]
  simp only [torusBall, torusDisc, PiLp.smul_apply, smul_eq_mul]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp
    ring_nf
  · simp
    ring_nf
  · simp
    ring

/-- The boundary of the torus, which is empty, as the end locus of its stated tangles. -/
abbrev torusBoundary : Set (Circle × Circle) :=
  ((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)

/-- The torus has no boundary. -/
theorem torusBoundary_eq_empty : torusBoundary = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- Every stated tangle of the torus is positively ordered: the torus has no boundary. -/
theorem isPositivelyOrdered_torus
    (T : StatedSurfaceTangle ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    T.IsPositivelyOrdered Surface.torusOrientation := by
  rintro p - q - ⟨ψ, hψ, x, -, y, -, hx0, -, -, hxp, -⟩
  have h : ψ x ∈ torusBoundary := (hψ.2.2.2 x).2 hx0
  rw [torusBoundary_eq_empty] at h
  exact h.elim

/-! ### Curves of the torus -/

/-- The curve of the torus with the angles `2π x` and `2π y`. -/
def torusCurve (x y : ℝ → ℝ) (t : ℝ) : Circle × Circle :=
  (Circle.exp (2 * Real.pi * x t), Circle.exp (2 * Real.pi * y t))

/-- Two points of curves of the torus coincide exactly when their angles differ by integers. -/
theorem torusCurve_eq_iff {x y u v : ℝ → ℝ} {t t' : ℝ} :
    torusCurve x y t = torusCurve u v t' ↔
      (∃ m : ℤ, x t = u t' + m) ∧ ∃ k : ℤ, y t = v t' + k := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have key : ∀ a b : ℝ, Circle.exp (2 * Real.pi * a) = Circle.exp (2 * Real.pi * b) ↔
      ∃ m : ℤ, a = b + m := fun a b => by
    rw [Circle.exp_eq_exp]
    refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
    · have : 2 * Real.pi * a = 2 * Real.pi * (b + m) := by rw [h]; ring
      exact mul_left_cancel₀ hπ this
    · rw [h]
      ring
  rw [torusCurve, torusCurve, Prod.mk.injEq, key, key]

/-- A real linear function of the first coordinate of a point of the torus, seen in the complex
plane, is differentiable. -/
theorem mdifferentiableAt_fst_coe (ℓ : ℂ →L[ℝ] ℝ) (q : Circle × Circle) :
    MDifferentiableAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) (fun p : Circle × Circle => ℓ (p.1 : ℂ)) q :=
  (ℓ.contDiff.contMDiff.comp
    ((Manifold.contMDiff_circle_coe (n := ∞)).comp contMDiff_fst)).mdifferentiableAt (by simp)

/-- A real linear function of the second coordinate of a point of the torus, seen in the complex
plane, is differentiable. -/
theorem mdifferentiableAt_snd_coe (ℓ : ℂ →L[ℝ] ℝ) (q : Circle × Circle) :
    MDifferentiableAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) (fun p : Circle × Circle => ℓ (p.2 : ℂ)) q :=
  (ℓ.contDiff.contMDiff.comp
    ((Manifold.contMDiff_circle_coe (n := ∞)).comp contMDiff_snd)).mdifferentiableAt (by simp)

/-- A curve of the torus with differentiable angles is differentiable. -/
theorem mdifferentiableAt_torusCurve {x y : ℝ → ℝ} {t : ℝ} (hx : DifferentiableAt ℝ x t)
    (hy : DifferentiableAt ℝ y t) :
    MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (torusCurve x y) t :=
  ((Manifold.mdifferentiableAt_circleExp _).comp t
      (hx.const_mul (2 * Real.pi)).mdifferentiableAt).prodMk
    ((Manifold.mdifferentiableAt_circleExp _).comp t
      (hy.const_mul (2 * Real.pi)).mdifferentiableAt)

/-- The imaginary part of the first coordinate along a curve of the torus. -/
theorem im_fst_torusCurve (x y : ℝ → ℝ) :
    (fun p : Circle × Circle => Complex.imCLM (p.1 : ℂ)) ∘ torusCurve x y =
      fun s => Real.sin (2 * Real.pi * x s) := by
  funext s
  change ((Circle.exp (2 * Real.pi * x s) : Circle) : ℂ).im = _
  rw [Circle.coe_exp]
  exact Complex.exp_ofReal_mul_I_im _

/-- The real part of the first coordinate along a curve of the torus. -/
theorem re_fst_torusCurve (x y : ℝ → ℝ) :
    (fun p : Circle × Circle => Complex.reCLM (p.1 : ℂ)) ∘ torusCurve x y =
      fun s => Real.cos (2 * Real.pi * x s) := by
  funext s
  change ((Circle.exp (2 * Real.pi * x s) : Circle) : ℂ).re = _
  rw [Circle.coe_exp]
  exact Complex.exp_ofReal_mul_I_re _

/-- The imaginary part of the second coordinate along a curve of the torus. -/
theorem im_snd_torusCurve (x y : ℝ → ℝ) :
    (fun p : Circle × Circle => Complex.imCLM (p.2 : ℂ)) ∘ torusCurve x y =
      fun s => Real.sin (2 * Real.pi * y s) := by
  funext s
  change ((Circle.exp (2 * Real.pi * y s) : Circle) : ℂ).im = _
  rw [Circle.coe_exp]
  exact Complex.exp_ofReal_mul_I_im _

/-- The real part of the second coordinate along a curve of the torus. -/
theorem re_snd_torusCurve (x y : ℝ → ℝ) :
    (fun p : Circle × Circle => Complex.reCLM (p.2 : ℂ)) ∘ torusCurve x y =
      fun s => Real.cos (2 * Real.pi * y s) := by
  funext s
  change ((Circle.exp (2 * Real.pi * y s) : Circle) : ℂ).re = _
  rw [Circle.coe_exp]
  exact Complex.exp_ofReal_mul_I_re _

/-- A real number whose products with the sine and the cosine of an angle vanish is zero. -/
theorem eq_zero_of_sin_mul_of_cos_mul {θ a : ℝ} (h1 : Real.sin θ * a = 0)
    (h2 : Real.cos θ * a = 0) : a = 0 := by
  have h3 := Real.sin_sq_add_cos_sq θ
  calc a = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * a := by rw [h3, one_mul]
    _ = Real.sin θ * (Real.sin θ * a) + Real.cos θ * (Real.cos θ * a) := by ring
    _ = 0 := by rw [h1, h2]; ring

/-- A curve of the torus whose angles do not both have vanishing derivative has nonzero
velocity. -/
theorem mfderivWithin_torusCurve_ne_zero {x y : ℝ → ℝ} {t x' y' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) (hne : x' ≠ 0 ∨ y' ≠ 0) :
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (torusCurve x y) (Icc 0 1) t (1 : ℝ) ≠ 0 := by
  intro h0
  have hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (torusCurve x y) (Icc 0 1) t :=
    (mdifferentiableAt_torusCurve hx.differentiableAt hy.differentiableAt).mdifferentiableWithinAt
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc_zero_one t ht
  have key : ∀ (π : Circle × Circle → ℝ) (c : ℝ),
      MDifferentiableAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) π (torusCurve x y t) →
        HasDerivAt (π ∘ torusCurve x y) c t → c = 0 := by
    intro π c hπ hc
    have h := Manifold.mfderiv_apply_mfderivWithin_one hπ hγ hu hc.hasDerivWithinAt
    rw [h0] at h
    exact h.symm.trans (map_zero _)
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hx0 : x' = 0 := by
    have e1 := key _ _ (mdifferentiableAt_fst_coe Complex.reCLM _)
      (by rw [re_fst_torusCurve]; exact (hx.const_mul (2 * Real.pi)).cos)
    have e2 := key _ _ (mdifferentiableAt_fst_coe Complex.imCLM _)
      (by rw [im_fst_torusCurve]; exact (hx.const_mul (2 * Real.pi)).sin)
    have h := eq_zero_of_sin_mul_of_cos_mul (θ := 2 * Real.pi * x t) (a := 2 * Real.pi * x')
      (by linarith) e2
    exact (mul_eq_zero.1 h).resolve_left hπ
  have hy0 : y' = 0 := by
    have e1 := key _ _ (mdifferentiableAt_snd_coe Complex.reCLM _)
      (by rw [re_snd_torusCurve]; exact (hy.const_mul (2 * Real.pi)).cos)
    have e2 := key _ _ (mdifferentiableAt_snd_coe Complex.imCLM _)
      (by rw [im_snd_torusCurve]; exact (hy.const_mul (2 * Real.pi)).sin)
    have h := eq_zero_of_sin_mul_of_cos_mul (θ := 2 * Real.pi * y t) (a := 2 * Real.pi * y')
      (by linarith) e2
    exact (mul_eq_zero.1 h).resolve_left hπ
  exact hne.elim (fun h => h hx0) fun h => h hy0

/-- Two curves of the torus through the base point at time `0` cross transversally there when
the derivatives of their angles are linearly independent. -/
theorem linearIndependent_torusCurve_zero {x y u v : ℝ → ℝ} {x' y' u' v' : ℝ} (hx0 : x 0 = 0)
    (hy0 : y 0 = 0) (hu0 : u 0 = 0) (hv0 : v 0 = 0) (hx : HasDerivAt x x' 0)
    (hy : HasDerivAt y y' 0) (hu : HasDerivAt u u' 0) (hv : HasDerivAt v v' 0)
    (hdet : x' * v' - y' * u' ≠ 0) :
    LinearIndependent ℝ
      (![mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (torusCurve x y) (Icc 0 1) 0 (1 : ℝ),
        mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (torusCurve u v) (Icc 0 1) 0 (1 : ℝ)] :
          Fin 2 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 := uniqueDiffOn_Icc_zero_one 0 h01
  have heq : torusCurve x y 0 = torusCurve u v 0 := by
    rw [torusCurve, torusCurve, hx0, hy0, hu0, hv0]
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  refine Manifold.linearIndependent_velocities
    (π₀ := fun p : Circle × Circle => Complex.imCLM (p.1 : ℂ))
    (π₁ := fun p : Circle × Circle => Complex.imCLM (p.2 : ℂ))
    (c₀ := Real.cos (2 * Real.pi * x 0) * (2 * Real.pi * x'))
    (c₁ := Real.cos (2 * Real.pi * y 0) * (2 * Real.pi * y'))
    (c₀' := Real.cos (2 * Real.pi * u 0) * (2 * Real.pi * u'))
    (c₁' := Real.cos (2 * Real.pi * v 0) * (2 * Real.pi * v')) heq
    (mdifferentiableAt_fst_coe Complex.imCLM _) (mdifferentiableAt_snd_coe Complex.imCLM _)
    (mdifferentiableAt_torusCurve hx.differentiableAt hy.differentiableAt).mdifferentiableWithinAt
    (mdifferentiableAt_torusCurve hu.differentiableAt hv.differentiableAt).mdifferentiableWithinAt
    hud hud ?_ ?_ ?_ ?_ ?_
  · rw [im_fst_torusCurve]
    exact ((hx.const_mul (2 * Real.pi)).sin).hasDerivWithinAt
  · rw [im_snd_torusCurve]
    exact ((hy.const_mul (2 * Real.pi)).sin).hasDerivWithinAt
  · rw [im_fst_torusCurve]
    exact ((hu.const_mul (2 * Real.pi)).sin).hasDerivWithinAt
  · rw [im_snd_torusCurve]
    exact ((hv.const_mul (2 * Real.pi)).sin).hasDerivWithinAt
  · rw [hx0, hy0, hu0, hv0, mul_zero, Real.cos_zero]
    have h : 1 * (2 * Real.pi * x') * (1 * (2 * Real.pi * v')) -
        1 * (2 * Real.pi * y') * (1 * (2 * Real.pi * u')) =
        (2 * Real.pi) ^ 2 * (x' * v' - y' * u') := by ring
    rw [h]
    exact mul_ne_zero (pow_ne_zero 2 hπ.ne') hdet

/-- **Closed vertical bands over curves of the torus.**  Let the bands `b i` of `ℝ³` be bands
modulo the lattice `ℤ² × 0` that stand vertically over the plane curves `(x i, y i)`.  If these
curves are immersed and their images in the torus are in general position, the images of the
bands under the covering of the thickened torus stand in diagram position. -/
theorem isDiagramPosition_torusCover {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamilyMod gridLattice b) {x y x' y' : Fin n → ℝ → ℝ}
    (hvert : ∀ i t s, b i (t, s) 0 = x i t ∧ b i (t, s) 1 = y i t)
    (hx : ∀ i t, HasDerivAt (x i) (x' i t) t) (hy : ∀ i t, HasDerivAt (y i) (y' i t) t)
    (hne : ∀ i t, x' i t ≠ 0 ∨ y' i t ≠ 0)
    (hfin : {z | ∃ i i', ∃ t ∈ Ico (0 : ℝ) 1, ∃ t' ∈ Ico (0 : ℝ) 1, (i, t) ≠ (i', t') ∧
      torusCurve (x i) (y i) t = z ∧ torusCurve (x i') (y i') t' = z}.Finite)
    (hgen : ∀ i i', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, (i, t) ≠ (i', t') →
      torusCurve (x i) (y i) t = torusCurve (x i') (y i') t' →
        LinearIndependent ℝ
          (![mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (torusCurve (x i) (y i)) (Icc 0 1) t
              (1 : ℝ),
            mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (torusCurve (x i') (y i')) (Icc 0 1) t'
              (1 : ℝ)] : Fin 2 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ∧
        ∀ i'', ∀ t'' ∈ Ico (0 : ℝ) 1,
          torusCurve (x i'') (y i'') t'' = torusCurve (x i) (y i) t →
            (i'', t'') = (i, t) ∨ (i'', t'') = (i', t')) :
    IsDiagramPosition ((𝓡 1).prod (𝓡 1)) torusBoundary (fun i p => torusCover (b i p))
      (fun j : Fin 0 => j.elim0) := by
  refine isDiagramPosition_closedBands _ (fun i => torusCurve (x i) (y i))
    (isTangleParam_of_isBandFamily (isLatticeCover_torusCover.isBandFamily hb) _)
    (fun i t s _ => ?_)
    (fun i t ht => mfderivWithin_torusCurve_ne_zero (Ico_subset_Icc_self ht) (hx i t) (hy i t)
      (hne i t)) hfin
    (fun i i' t ht t' ht' hne' heq => ⟨?_, hgen i i' t ht t' ht' hne' heq⟩)
  · rw [torusCover_apply, (hvert i t s).1, (hvert i t s).2]
    rfl
  · have h : ((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle) = ∅ := torusBoundary_eq_empty
    rw [h]
    exact fun h' => h'

/-! ### The staircases -/

/-- The first angle of the staircase of slope `(ε, 1)`. -/
def stairX (ε t : ℝ) : ℝ :=
  ε * ((2 * t - triWave (1 / 8) (2 * t)) / 2)

/-- The second angle of a staircase. -/
def stairY (t : ℝ) : ℝ :=
  (2 * t + triWave (1 / 8) (2 * t)) / 2

/-- The ribbon over a staircase stands vertically over the plane curve of the two angles. -/
theorem stairBands_apply (ε : ℝ) (i : Fin 1) (t s : ℝ) :
    stairBands ε i (t, s) 0 = stairX ε t ∧ stairBands ε i (t, s) 1 = stairY t := by
  fin_cases i
  simp [stairBands, stairBand, stairX, stairY]

/-- The derivative of the rounded triangle wave at twice the time. -/
theorem hasDerivAt_triWave_two_mul (t : ℝ) :
    HasDerivAt (fun t : ℝ => triWave (1 / 8) (2 * t)) (deriv (triWave (1 / 8)) (2 * t) * 2) t := by
  have h1 : HasDerivAt (triWave (1 / 8)) (deriv (triWave (1 / 8)) (2 * t)) (2 * t) :=
    ((contDiff_triWave (by norm_num) (by norm_num)).differentiable (by simp)).differentiableAt
      |>.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  exact h1.comp t h2

/-- The derivative of the first angle of a staircase. -/
theorem hasDerivAt_stairX (ε t : ℝ) :
    HasDerivAt (stairX ε) (ε * ((2 - deriv (triWave (1 / 8)) (2 * t) * 2) / 2)) t := by
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  exact ((h2.sub (hasDerivAt_triWave_two_mul t)).div_const 2).const_mul ε

/-- The derivative of the second angle of a staircase. -/
theorem hasDerivAt_stairY (t : ℝ) :
    HasDerivAt stairY ((2 + deriv (triWave (1 / 8)) (2 * t) * 2) / 2) t := by
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  exact (h2.add (hasDerivAt_triWave_two_mul t)).div_const 2

/-- An integer strictly between `-1` and `1` is zero. -/
theorem int_eq_zero_of_lt {m : ℤ} (h1 : (-1 : ℝ) < m) (h2 : (m : ℝ) < 1) : m = 0 := by
  have h1' : -1 < m := by exact_mod_cast h1
  have h2' : m < 1 := by exact_mod_cast h2
  omega

/-- The closed curve of the torus under a staircase has no double point. -/
theorem eq_of_stairCurve_eq {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (ht' : t' ∈ Ico (0 : ℝ) 1)
    (h : torusCurve (stairX ε) stairY t = torusCurve (stairX ε) stairY t') : t = t' := by
  obtain ⟨⟨m, hm⟩, k, hk⟩ := torusCurve_eq_iff.1 h
  have hmem : stairBands ε 0 (t, 0) - stairBands ε 0 (t', 0) ∈ gridLattice := by
    refine ⟨⟨m, ?_⟩, ⟨k, ?_⟩, ?_⟩
    · rw [PiLp.sub_apply, (stairBands_apply ε 0 t 0).1, (stairBands_apply ε 0 t' 0).1, hm]
      ring
    · rw [PiLp.sub_apply, (stairBands_apply ε 0 t 0).2, (stairBands_apply ε 0 t' 0).2, hk]
      ring
    · simp [stairBands, stairBand]
  obtain ⟨-, -, j, hj⟩ := (isBandFamilyMod_stairBands hε).2.2.2 0 0 t 0 t' 0 (by simp) (by simp)
    hmem
  have hj0 : j = 0 :=
    int_eq_zero_of_lt (by linarith [ht.2, ht'.1]) (by linarith [ht.1, ht'.2])
  rw [hj0] at hj
  simpa using hj.symm

/-- The ribbon over a staircase, seen in the thickened torus, stands in diagram position. -/
theorem isDiagramPosition_stairBands {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsDiagramPosition ((𝓡 1).prod (𝓡 1)) torusBoundary
      (fun i p => torusCover (stairBands ε i p)) (fun j : Fin 0 => j.elim0) := by
  have hinj : ∀ (i i' : Fin 1) (t t' : ℝ), t ∈ Ico (0 : ℝ) 1 → t' ∈ Ico (0 : ℝ) 1 →
      (i, t) ≠ (i', t') →
        torusCurve (stairX ε) stairY t = torusCurve (stairX ε) stairY t' → False :=
    fun i i' t t' ht ht' hne h =>
      hne (Prod.ext (Subsingleton.elim _ _) (eq_of_stairCurve_eq hε ht ht' h))
  refine isDiagramPosition_torusCover (isBandFamilyMod_stairBands hε)
    (x := fun _ => stairX ε) (y := fun _ => stairY)
    (x' := fun _ t => ε * ((2 - deriv (triWave (1 / 8)) (2 * t) * 2) / 2))
    (y' := fun _ t => (2 + deriv (triWave (1 / 8)) (2 * t) * 2) / 2)
    (fun i t s => stairBands_apply ε i t s) (fun _ t => hasDerivAt_stairX ε t)
    (fun _ t => hasDerivAt_stairY t) (fun _ t => ?_) ?_ ?_
  · by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hD : deriv (triWave (1 / 8)) (2 * t) = -1 := by linarith
    rw [hD] at h1
    rcases hε with rfl | rfl <;> norm_num at h1
  · refine Set.finite_empty.subset ?_
    rintro z ⟨i, i', t, ht, t', ht', hne, hz, hz'⟩
    exact (hinj i i' t t' ht ht' hne (hz.trans hz'.symm)).elim
  · intro i i' t ht t' ht' hne heq
    exact (hinj i i' t t' ht ht' hne heq).elim

/-! ### The two axes -/

/-- The first angles of the two ribbons over the axes. -/
def crossX : Fin 2 → ℝ → ℝ :=
  ![fun t => t, fun _ => 0]

/-- The second angles of the two ribbons over the axes. -/
def crossY : Fin 2 → ℝ → ℝ :=
  ![fun _ => 0, fun t => t]

/-- The ribbons over the axes stand vertically over the plane curves of the two angles. -/
theorem crossBands_apply (i : Fin 2) (t s : ℝ) :
    crossBands i (t, s) 0 = crossX i t ∧ crossBands i (t, s) 1 = crossY i t := by
  fin_cases i <;> simp [crossBands, overBand, underBand, crossX, crossY]

/-- The derivatives of the first angles of the ribbons over the axes. -/
theorem hasDerivAt_crossX (i : Fin 2) (t : ℝ) :
    HasDerivAt (crossX i) ((![fun _ => 1, fun _ => 0] : Fin 2 → ℝ → ℝ) i t) t := by
  fin_cases i
  · exact hasDerivAt_id t
  · exact hasDerivAt_const t 0

/-- The derivatives of the second angles of the ribbons over the axes. -/
theorem hasDerivAt_crossY (i : Fin 2) (t : ℝ) :
    HasDerivAt (crossY i) ((![fun _ => 0, fun _ => 1] : Fin 2 → ℝ → ℝ) i t) t := by
  fin_cases i
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_id t

/-- The two axes pass through the origin at time `0`. -/
theorem crossX_zero_crossY_zero (i : Fin 2) : crossX i 0 = 0 ∧ crossY i 0 = 0 := by
  fin_cases i <;> simp [crossX, crossY]

/-- A point of an axis with integer coordinates, at a time in `[0, 1)`, is the origin. -/
theorem eq_zero_of_crossCurve_int {i : Fin 2} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {m k : ℤ}
    (hm : crossX i t = m) (hk : crossY i t = k) : t = 0 := by
  fin_cases i
  · have hm' : t = m := hm
    have h0 : m = 0 := int_eq_zero_of_lt (by linarith [ht.1]) (by linarith [ht.2])
    rw [hm', h0]
    simp
  · have hk' : t = k := hk
    have h0 : k = 0 := int_eq_zero_of_lt (by linarith [ht.1]) (by linarith [ht.2])
    rw [hk', h0]
    simp

/-- The closed curves of the torus under the two axes meet only over the base point, at the
time `0` of each of them. -/
theorem eq_zero_of_crossCurve_eq {i i' : Fin 2} {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (ht' : t' ∈ Ico (0 : ℝ) 1) (hne : (i, t) ≠ (i', t'))
    (h : torusCurve (crossX i) (crossY i) t = torusCurve (crossX i') (crossY i') t') :
    t = 0 ∧ t' = 0 ∧ i ≠ i' := by
  obtain ⟨⟨m, hm⟩, k, hk⟩ := torusCurve_eq_iff.1 h
  fin_cases i <;> fin_cases i'
  · exfalso
    have hm' : t = t' + m := hm
    have h0 : m = 0 := int_eq_zero_of_lt (by linarith [ht.1, ht'.2]) (by linarith [ht.2, ht'.1])
    rw [h0] at hm'
    exact hne (Prod.ext rfl (by simpa using hm'))
  · have hm' : t = 0 + m := hm
    have hk' : (0 : ℝ) = t' + k := hk
    have hm0 : m = 0 := int_eq_zero_of_lt (by linarith [ht.1]) (by linarith [ht.2])
    have hk0 : k = 0 := int_eq_zero_of_lt (by linarith [ht'.2]) (by linarith [ht'.1])
    rw [hm0] at hm'
    rw [hk0] at hk'
    exact ⟨by simpa using hm', by simp at hk'; linarith, by decide⟩
  · have hm' : (0 : ℝ) = t' + m := hm
    have hk' : t = 0 + k := hk
    have hm0 : m = 0 := int_eq_zero_of_lt (by linarith [ht'.2]) (by linarith [ht'.1])
    have hk0 : k = 0 := int_eq_zero_of_lt (by linarith [ht.1]) (by linarith [ht.2])
    rw [hm0] at hm'
    rw [hk0] at hk'
    exact ⟨by simpa using hk', by simp at hm'; linarith, by decide⟩
  · exfalso
    have hk' : t = t' + k := hk
    have h0 : k = 0 := int_eq_zero_of_lt (by linarith [ht.1, ht'.2]) (by linarith [ht.2, ht'.1])
    rw [h0] at hk'
    exact hne (Prod.ext rfl (by simpa using hk'))

/-- The two ribbons over the axes, seen in the thickened torus, stand in diagram position: their
shadows cross once, transversally, over the base point. -/
theorem isDiagramPosition_crossBands :
    IsDiagramPosition ((𝓡 1).prod (𝓡 1)) torusBoundary
      (fun i p => torusCover (crossBands i p)) (fun j : Fin 0 => j.elim0) := by
  refine isDiagramPosition_torusCover isBandFamilyMod_crossBands (x := crossX) (y := crossY)
    (x' := ![fun _ => 1, fun _ => 0]) (y' := ![fun _ => 0, fun _ => 1]) crossBands_apply
    hasDerivAt_crossX hasDerivAt_crossY (fun i t => ?_) ?_ ?_
  · fin_cases i
    · exact Or.inl one_ne_zero
    · exact Or.inr one_ne_zero
  · refine (Set.finite_singleton (torusCurve (fun _ => 0) (fun _ => 0) 0)).subset ?_
    rintro z ⟨i, i', t, ht, t', ht', hne, hz, hz'⟩
    obtain ⟨rfl, -, -⟩ := eq_zero_of_crossCurve_eq ht ht' hne (hz.trans hz'.symm)
    rw [mem_singleton_iff, ← hz, torusCurve, torusCurve, (crossX_zero_crossY_zero i).1,
      (crossX_zero_crossY_zero i).2]
  · intro i i' t ht t' ht' hne heq
    obtain ⟨rfl, rfl, hii⟩ := eq_zero_of_crossCurve_eq ht ht' hne heq
    refine ⟨linearIndependent_torusCurve_zero (crossX_zero_crossY_zero i).1
      (crossX_zero_crossY_zero i).2 (crossX_zero_crossY_zero i').1
      (crossX_zero_crossY_zero i').2 (hasDerivAt_crossX i 0) (hasDerivAt_crossY i 0)
      (hasDerivAt_crossX i' 0) (hasDerivAt_crossY i' 0) ?_, ?_⟩
    · fin_cases i <;> fin_cases i' <;> simp at hii ⊢
    · intro i'' t'' ht'' h''
      obtain ⟨⟨m, hm⟩, k, hk⟩ := torusCurve_eq_iff.1 h''
      rw [(crossX_zero_crossY_zero i).1, zero_add] at hm
      rw [(crossX_zero_crossY_zero i).2, zero_add] at hk
      have ht0 : t'' = 0 := eq_zero_of_crossCurve_int ht'' hm hk
      have hi : i'' = i ∨ i'' = i' := by
        have h1 : (i : ℕ) ≠ i' := fun e => hii (Fin.ext e)
        rcases Nat.lt_or_ge (i'' : ℕ) 1 with h | h
        · rcases Nat.lt_or_ge (i : ℕ) 1 with h' | h'
          · exact Or.inl (Fin.ext (by omega))
          · exact Or.inr (Fin.ext (by omega))
        · rcases Nat.lt_or_ge (i : ℕ) 1 with h' | h'
          · exact Or.inr (Fin.ext (by omega))
          · exact Or.inl (Fin.ext (by omega))
      rcases hi with e | e
      · exact Or.inl (Prod.ext e ht0)
      · exact Or.inr (Prod.ext e ht0)

variable (L : Type*)

/-- The crossing tangle of the torus stands in diagram position. -/
theorem isInDiagramPosition_plus_torusCover :
    (plus isLatticeCover_torusCover torusBoundary L).IsInDiagramPosition :=
  ⟨2, 0, fun i p => torusCover (crossBands i p), fun j => j.elim0, fun j => j.elim0,
    isDiagramPosition_crossBands,
    Prod.ext (show bandSet (fun i p => torusCover (crossBands i p)) = _ from
        (bandSystemSet_fin_zero_right _ _).symm)
      (funext fun l => (bandEnds_fin_zero _ _ l).symm)⟩

/-- The `A`-smoothing of the crossing tangle of the torus stands in diagram position. -/
theorem isInDiagramPosition_zero_torusCover :
    (zero isLatticeCover_torusCover torusBoundary L).IsInDiagramPosition :=
  ⟨1, 0, fun i p => torusCover (stairBands 1 i p), fun j => j.elim0, fun j => j.elim0,
    isDiagramPosition_stairBands (Or.inl rfl),
    Prod.ext (show bandSet (fun i p => torusCover (stairBands 1 i p)) = _ from
        (bandSystemSet_fin_zero_right _ _).symm)
      (funext fun l => (bandEnds_fin_zero _ _ l).symm)⟩

/-- The `B`-smoothing of the crossing tangle of the torus stands in diagram position. -/
theorem isInDiagramPosition_infty_torusCover :
    (infty isLatticeCover_torusCover torusBoundary L).IsInDiagramPosition :=
  ⟨1, 0, fun i p => torusCover (stairBands (-1) i p), fun j => j.elim0, fun j => j.elim0,
    isDiagramPosition_stairBands (Or.inr rfl),
    Prod.ext (show bandSet (fun i p => torusCover (stairBands (-1) i p)) = _ from
        (bandSystemSet_fin_zero_right _ _).symm)
      (funext fun l => (bandEnds_fin_zero _ _ l).symm)⟩

/-! ### The pictures over the cylinder -/

/-- The points of the crossing tangle of the torus have heights of absolute value at most
`5/32`. -/
theorem abs_snd_le_of_mem_plus {p : (Circle × Circle) × ℝ}
    (hp : p ∈ (plus isLatticeCover_torusCover torusBoundary L).1.1) : |p.2| ≤ 5 / 32 := by
  rw [coe_plus_torusCover] at hp
  obtain ⟨x, -, z, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := hp
  · rw [torusCover_apply]
    have h0 := hill_nonneg (8 * x)
    have h1 := hill_le_one (8 * x)
    have hz : (!₂[x, 0, z] : EuclideanSpace ℝ (Fin 3)) 2 = z := by simp
    rw [hz]
    rw [abs_le] at h ⊢
    constructor <;> linarith
  · rw [torusCover_apply]
    have h0 := hill_nonneg (8 * x)
    have h1 := hill_le_one (8 * x)
    have hz : (!₂[0, x, z] : EuclideanSpace ℝ (Fin 3)) 2 = z := by simp
    rw [hz]
    rw [abs_le] at h ⊢
    constructor <;> linarith

/-- The points of the `A`-smoothing of the crossing tangle of the torus have heights of absolute
value at most `1/32`. -/
theorem abs_snd_le_of_mem_zero {p : (Circle × Circle) × ℝ}
    (hp : p ∈ (zero isLatticeCover_torusCover torusBoundary L).1.1) : |p.2| ≤ 1 / 32 := by
  rw [coe_zero_torusCover] at hp
  obtain ⟨x, -, y, -, z, rfl, h, -⟩ := hp
  rw [torusCover_apply]
  have hz : (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) 2 = z := by simp
  rw [hz]
  exact h

/-- The points of the `B`-smoothing of the crossing tangle of the torus have heights of absolute
value at most `1/32`. -/
theorem abs_snd_le_of_mem_infty {p : (Circle × Circle) × ℝ}
    (hp : p ∈ (infty isLatticeCover_torusCover torusBoundary L).1.1) : |p.2| ≤ 1 / 32 := by
  rw [coe_infty_torusCover] at hp
  obtain ⟨x, -, y, -, z, rfl, h, -⟩ := hp
  rw [torusCover_apply]
  have hz : (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) 2 = z := by simp
  rw [hz]
  exact h

/-- A point of the thickened torus of height at most `3/8` in absolute value lies in the cylinder
over the image of the standard disc exactly when it lies in the image of the standard ball. -/
theorem mem_cylinder_iff_mem_torusBall {p : (Circle × Circle) × ℝ} (hp : |p.2| ≤ 3 / 8) :
    p ∈ Prod.fst ⁻¹' (torusDisc '' {x | ∀ k, |x k| ≤ 3}) ↔ p ∈ torusBall '' standardBall := by
  constructor
  · rintro ⟨x, hx, hxp⟩
    refine ⟨!₂[x 0, x 1, 8 * p.2], ?_, ?_⟩
    · intro k
      fin_cases k
      · exact hx 0
      · exact hx 1
      · change |8 * p.2| ≤ 3
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith
    · refine Prod.ext ?_ ?_
      · have hx' : (!₂[x 0, x 1] : EuclideanSpace ℝ (Fin 2)) = x := by
          ext k
          fin_cases k <;> rfl
        change torusDisc !₂[x 0, x 1] = p.1
        rw [hx']
        exact hxp
      · change 8 * p.2 / 8 = p.2
        ring
  · rintro ⟨q, hq, rfl⟩
    refine ⟨!₂[q 0, q 1], ?_, rfl⟩
    intro k
    fin_cases k
    · exact hq 0
    · exact hq 1

/-- A set of points of the thickened torus of heights at most `3/8` in absolute value meets the
cylinder over the image of the standard disc in the image of the standard ball. -/
theorem inter_cylinder_eq {T : Set ((Circle × Circle) × ℝ)} (hT : ∀ p ∈ T, |p.2| ≤ 3 / 8) :
    T ∩ Prod.fst ⁻¹' (torusDisc '' {x | ∀ k, |x k| ≤ 3}) = T ∩ torusBall '' standardBall := by
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (mem_cylinder_iff_mem_torusBall (hT p h1)).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (mem_cylinder_iff_mem_torusBall (hT p h1)).2 h2⟩

/-- A set of points of the thickened torus of heights at most `3/8` in absolute value leaves the
cylinder over the image of the standard disc where it leaves the image of the standard ball. -/
theorem diff_cylinder_eq {T : Set ((Circle × Circle) × ℝ)} (hT : ∀ p ∈ T, |p.2| ≤ 3 / 8) :
    T \ Prod.fst ⁻¹' (torusDisc '' {x | ∀ k, |x k| ≤ 3}) = T \ torusBall '' standardBall := by
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h2 ((mem_cylinder_iff_mem_torusBall (hT p h1)).2 h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h2 ((mem_cylinder_iff_mem_torusBall (hT p h1)).1 h)⟩

/-- The two ribbons of the standard crossing, seen through the chart of the thickened torus, are
pieces of the two bands of the crossing tangle, run through lengthwise. -/
theorem exists_crossStrip_torusBall :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → (Circle × Circle) × ℝ)
      (a : Fin m → ℝ × ℝ → (Circle × Circle) × ℝ),
      IsTangleParam ((𝓡 1).prod (𝓡 1)) torusBoundary c a ∧
      (plus isLatticeCover_torusCover torusBoundary L).1.1 = bandSystemSet c a ∧
      (IsCrossStrip c torusBall overRibbon ∨ IsArcCrossStrip a torusBall overRibbon) ∧
      (IsCrossStrip c torusBall underRibbon ∨ IsArcCrossStrip a torusBall underRibbon) := by
  rw [torusBall_eq_chart]
  exact ⟨2, 0, fun i p => torusCover (crossBands i p), fun j => j.elim0,
    isTangleParam_of_isBandFamily
      (isLatticeCover_torusCover.isBandFamily isBandFamilyMod_crossBands) _,
    show bandSet (fun i p => torusCover (crossBands i p)) = _ from
      (bandSystemSet_fin_zero_right _ _).symm,
    Or.inl (isCrossStrip_over torusCover), Or.inl (isCrossStrip_under torusCover)⟩

/-- Over the image of the standard disc the crossing tangle of the torus is the standard
crossing of two ribbons. -/
theorem plus_torusCover_inter_cylinder :
    (plus isLatticeCover_torusCover torusBoundary L).1.1 ∩
        Prod.fst ⁻¹' (torusDisc '' {x | ∀ k, |x k| ≤ 3}) =
      torusBall '' (ribbonCrossing ∩ standardBall) := by
  rw [inter_cylinder_eq fun p hp => (abs_snd_le_of_mem_plus L hp).trans (by norm_num),
    torusBall_eq_chart]
  exact plus_inter isLatticeCover_torusCover torusBoundary L

/-- Over the image of the standard disc the `A`-smoothing of the crossing tangle of the torus is
the standard `A`-smoothing. -/
theorem zero_torusCover_inter_cylinder :
    (zero isLatticeCover_torusCover torusBoundary L).1.1 ∩
        Prod.fst ⁻¹' (torusDisc '' {x | ∀ k, |x k| ≤ 3}) =
      torusBall '' (ribbonASmoothing ∩ standardBall) := by
  rw [inter_cylinder_eq fun p hp => (abs_snd_le_of_mem_zero L hp).trans (by norm_num),
    torusBall_eq_chart]
  exact zero_inter isLatticeCover_torusCover torusBoundary L

/-- Over the image of the standard disc the `B`-smoothing of the crossing tangle of the torus is
the standard `B`-smoothing. -/
theorem infty_torusCover_inter_cylinder :
    (infty isLatticeCover_torusCover torusBoundary L).1.1 ∩
        Prod.fst ⁻¹' (torusDisc '' {x | ∀ k, |x k| ≤ 3}) =
      torusBall '' (ribbonBSmoothing ∩ standardBall) := by
  rw [inter_cylinder_eq fun p hp => (abs_snd_le_of_mem_infty L hp).trans (by norm_num),
    torusBall_eq_chart]
  exact infty_inter isLatticeCover_torusCover torusBoundary L

/-- Away from the cylinder over the image of the standard disc the crossing tangle of the torus
and its `A`-smoothing coincide. -/
theorem plus_diff_zero_torusCover_cylinder :
    (plus isLatticeCover_torusCover torusBoundary L).1.1 \
        Prod.fst ⁻¹' (torusDisc '' {x | ∀ k, |x k| ≤ 3}) =
      (zero isLatticeCover_torusCover torusBoundary L).1.1 \
        Prod.fst ⁻¹' (torusDisc '' {x | ∀ k, |x k| ≤ 3}) := by
  rw [diff_cylinder_eq fun p hp => (abs_snd_le_of_mem_plus L hp).trans (by norm_num),
    diff_cylinder_eq fun p hp => (abs_snd_le_of_mem_zero L hp).trans (by norm_num),
    torusBall_eq_chart]
  exact plus_diff_zero isLatticeCover_torusCover torusBoundary L

/-- Away from the cylinder over the image of the standard disc the crossing tangle of the torus
and its `B`-smoothing coincide. -/
theorem plus_diff_infty_torusCover_cylinder :
    (plus isLatticeCover_torusCover torusBoundary L).1.1 \
        Prod.fst ⁻¹' (torusDisc '' {x | ∀ k, |x k| ≤ 3}) =
      (infty isLatticeCover_torusCover torusBoundary L).1.1 \
        Prod.fst ⁻¹' (torusDisc '' {x | ∀ k, |x k| ≤ 3}) := by
  rw [diff_cylinder_eq fun p hp => (abs_snd_le_of_mem_plus L hp).trans (by norm_num),
    diff_cylinder_eq fun p hp => (abs_snd_le_of_mem_infty L hp).trans (by norm_num),
    torusBall_eq_chart]
  exact plus_diff_infty isLatticeCover_torusCover torusBoundary L

end Skein.RibbonGrid
