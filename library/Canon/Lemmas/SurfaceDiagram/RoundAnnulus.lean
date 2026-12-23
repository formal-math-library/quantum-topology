/-
Annuli between concentric round circles of the half-plane, and loops from periodic families,
stated without the notions of smooth annuli and smooth primitive diagrams.
-/
import Canon.Lemmas.SurfaceDiagram.RoundCircle
import Canon.Lemmas.Skein.Cores

/-!
# Annuli between concentric round circles

The round circles about a point of the half-plane whose radii are the values of a smooth
positive function sweep out a map of the plane into the half-plane, of period `1` in the first
variable.  It is an immersion where the derivative of the radius does not vanish, and injective
modulo the period where the radius is injective.  This file collects these facts, in the form
in which they are used to build smooth annuli, without the notions of
`Canon.Surface.SmoothPrimitive`.

## Main results

* `Skein.SurfaceDiagram.exists_homotopic_of_periodic`: the two ends of a continuous family of
  closed curves are homotopic loops.
* `Skein.SurfaceDiagram.apply_eq_of_mfderiv_eq`: real functions on a surface compare the values
  of the differential of a map of the plane into it.
* `Skein.SurfaceDiagram.roundAnnulus`, with `contMDiff_roundAnnulus`, `roundAnnulus_add_one`,
  `eq_of_roundAnnulus_eq`, `range_roundAnnulus`, `injective_mfderiv_roundAnnulus`: the map swept
  out by concentric round circles.
* `Skein.SurfaceDiagram.PuncturedPlane.annulusMap`: the annulus between the round circles of
  radii `1` and `1 / 2` about the puncture of the punctured half-plane.
* `Skein.SurfaceDiagram.tangentAnnulus`: a map of the plane into the half-plane swept out by
  circles about `(1, 0)` of radii from `1` to `1 / 2`, the first of which touches the boundary;
  its differential is not injective there.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.SurfaceDiagram

/-! ### Homotopic loops from a periodic family -/

/-- The two ends of a continuous family of closed curves of period `1`, run over the circle, are
homotopic loops. -/
theorem exists_homotopic_of_periodic {X : Type*} [TopologicalSpace X] {f : ℝ × ℝ → X}
    (hf : Continuous f) (hper : ∀ s t, f (s + 1, t) = f (s, t)) :
    ∃ γ₀ γ₁ : C(Circle, X), (∀ s, γ₀ (Circle.exp (2 * Real.pi * s)) = f (s, 0)) ∧
      (∀ s, γ₁ (Circle.exp (2 * Real.pi * s)) = f (s, 1)) ∧ γ₀.Homotopic γ₁ := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hperZ : ∀ (s t : ℝ) (m : ℤ), f (s + m, t) = f (s, t) := fun s t m => by
    have h : Function.Periodic (fun s => f (s, t)) 1 := fun s => hper s t
    simpa using (h.int_mul m) s
  let g : C(unitInterval × ℝ, X) :=
    ⟨fun p => f (p.2, (p.1 : ℝ)), hf.comp (by fun_prop)⟩
  have hg : Function.FactorsThrough g stripToCylinder := by
    intro p q hpq
    simp only [stripToCylinder, ContinuousMap.coe_mk, Prod.mk.injEq, Circle.exp_eq_exp] at hpq
    obtain ⟨h1, m, hm⟩ := hpq
    have h2 : p.2 = q.2 + m := by
      have : 2 * Real.pi * p.2 = 2 * Real.pi * (q.2 + m) := by linarith
      exact mul_left_cancel₀ hpi this
    change f (p.2, (p.1 : ℝ)) = f (q.2, (q.1 : ℝ))
    rw [h1, h2]
    exact hperZ q.2 q.1 m
  let G : C(unitInterval × Circle, X) := isQuotientMap_stripToCylinder.lift g hg
  have hG : ∀ (u : unitInterval) (s : ℝ), G (u, Circle.exp (2 * Real.pi * s)) = f (s, u) :=
    fun u s => congrArg (fun k : C(unitInterval × ℝ, X) => k (u, s))
      (isQuotientMap_stripToCylinder.lift_comp g hg)
  refine ⟨⟨fun z => G (0, z), by fun_prop⟩, ⟨fun z => G (1, z), by fun_prop⟩,
    fun s => ?_, fun s => ?_, ⟨⟨G, fun z => rfl, fun z => rfl⟩⟩⟩
  · simpa using hG 0 s
  · simpa using hG 1 s

/-! ### Differentials of maps of the plane into a surface -/

/-- A real function on a surface whose composite with a map of the plane has a known derivative
compares the values of the differential of the map: two tangent vectors of the plane with the
same image have the same image under the derivative of the composite. -/
theorem apply_eq_of_mfderiv_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {f : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f p) {g : M → ℝ}
    (hg : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) g (f p)) {c : ℝ × ℝ → ℝ} {c' : ℝ × ℝ →L[ℝ] ℝ}
    (hc : ∀ q, g (f q) = c q) (hd : HasFDerivAt c c' p) {v w : ℝ × ℝ}
    (hvw : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f p v = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f p w) :
    c' v = c' w := by
  have hgc : g ∘ f = c := funext hc
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (g ∘ f) p c' := by
    rw [hgc]
    exact hasMFDerivAt_iff_hasFDerivAt.2 hd
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (g ∘ f) p
      ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g (f p)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f p)) :=
    hg.hasMFDerivAt.comp p hf.hasMFDerivAt
  have h3 := hasMFDerivAt_unique h1 h2
  have hv : c' v = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g (f p) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f p v) :=
    DFunLike.congr_fun h3 v
  have hw : c' w = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g (f p) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f p w) :=
    DFunLike.congr_fun h3 w
  rw [hv, hw, hvw]

/-- A smooth map of the plane into an open subset of the half-plane has injective differential
at a point as soon as it has, seen as a map into the half-plane. -/
theorem injective_mfderiv_of_subtype_val {U : TopologicalSpace.Opens (EuclideanHalfSpace 2)}
    {f : ℝ × ℝ → U} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f) {p : ℝ × ℝ}
    (h : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (f q).1) p)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f p) := by
  intro v w hvw
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f p := hf.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → EuclideanHalfSpace 2) (f p) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Subtype.val ∘ f) p =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → EuclideanHalfSpace 2) (f p)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f p) :=
    mfderiv_comp p h2 h1
  apply h
  change mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Subtype.val ∘ f) p v =
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Subtype.val ∘ f) p w
  rw [h3]
  exact congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → EuclideanHalfSpace 2) (f p)) hvw

/-! ### The map swept out by concentric round circles -/

section RoundAnnulus

variable (p a : ℝ) (ρ : ℝ → ℝ) (hρ : ∀ t, 0 < ρ t) (hρp : ∀ t, ρ t ≤ p)

/-- The map of the plane into the half-plane swept out by the round circles about `(p, a)` of
radii `ρ t`, for a function `ρ` with `0 < ρ t ≤ p`: the point of parameters `(s, t)` is the
point of parameter `s` of the round circle of radius `ρ t`. -/
def roundAnnulus (q : ℝ × ℝ) : EuclideanHalfSpace 2 :=
  roundParam p a (ρ q.2) (hρ q.2) (hρp q.2) q.1

/-- The point of the plane under the point of parameters `(s, t)`. -/
theorem roundAnnulus_val (q : ℝ × ℝ) :
    (roundAnnulus p a ρ hρ hρp q).1 =
      !₂[p + ρ q.2 * Real.cos (2 * Real.pi * q.1), a + ρ q.2 * Real.sin (2 * Real.pi * q.1)] :=
  rfl

/-- The point of parameters `(s, t)` is at distance `ρ t` from `(p, a)`. -/
theorem roundAnnulus_sq_add_sq (q : ℝ × ℝ) :
    ((roundAnnulus p a ρ hρ hρp q).1 0 - p) ^ 2 + ((roundAnnulus p a ρ hρ hρp q).1 1 - a) ^ 2 =
      ρ q.2 ^ 2 := by
  have h : roundAnnulus p a ρ hρ hρp q ∈
      Set.range (roundParam p a (ρ q.2) (hρ q.2) (hρp q.2)) := ⟨q.1, rfl⟩
  rw [range_roundParam] at h
  exact h

/-- The map swept out by the circles is smooth when the radius is. -/
theorem contMDiff_roundAnnulus (hsm : ContDiff ℝ ∞ ρ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (roundAnnulus p a ρ hρ hρp) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => (roundAnnulus p a ρ hρ hρp q).1 := by
    simp only [roundAnnulus_val]
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const.add ((hsm.comp contDiff_snd).mul
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)))
    · exact contDiff_const.add ((hsm.comp contDiff_snd).mul
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)))
  refine ((ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)).comp_contMDiff h.contMDiff
    fun q => ?_).congr fun q => ?_
  · exact ⟨roundAnnulus p a ρ hρ hρp q, rfl⟩
  · exact ((𝓡∂ 2).left_inv (roundAnnulus p a ρ hρ hρp q)).symm

/-- The map swept out by the circles has period `1` in the first variable. -/
theorem roundAnnulus_add_one (s t : ℝ) :
    roundAnnulus p a ρ hρ hρp (s + 1, t) = roundAnnulus p a ρ hρ hρp (s, t) :=
  roundParam_add_one p a (ρ t) (hρ t) (hρp t) s

variable {ρ} in
/-- Where the radius is injective, two points with the same image have the same second parameter
and first parameters that differ by an integer. -/
theorem eq_of_roundAnnulus_eq {T : Set ℝ} (hinj : Set.InjOn ρ T) {s s' t t' : ℝ} (ht : t ∈ T)
    (ht' : t' ∈ T) (h : roundAnnulus p a ρ hρ hρp (s, t) = roundAnnulus p a ρ hρ hρp (s', t')) :
    t = t' ∧ ∃ k : ℤ, s' = s + k := by
  have h1 := roundAnnulus_sq_add_sq p a ρ hρ hρp (s, t)
  rw [h, roundAnnulus_sq_add_sq p a ρ hρ hρp (s', t')] at h1
  have hr : ρ t = ρ t' := (sq_eq_sq₀ (hρ t).le (hρ t').le).1 h1.symm
  obtain rfl := hinj ht ht' hr
  exact ⟨rfl, exists_int_of_roundParam_eq p a (ρ t) (hρ t) (hρp t) h⟩

/-- The level `t` of the map is the round circle of radius `ρ t` about `(p, a)`. -/
theorem range_roundAnnulus (t : ℝ) :
    (Set.range fun s => roundAnnulus p a ρ hρ hρp (s, t)) =
      {x : EuclideanHalfSpace 2 | (x.1 0 - p) ^ 2 + (x.1 1 - a) ^ 2 = ρ t ^ 2} :=
  range_roundParam p a (ρ t) (hρ t) (hρp t)

variable {ρ} in
/-- The differential of the map swept out by the circles is injective at the points of a level
where the derivative of the radius does not vanish. -/
theorem injective_mfderiv_roundAnnulus (hsm : ContDiff ℝ ∞ ρ) (s : ℝ) {t d : ℝ}
    (hd : HasDerivAt ρ d t) (hd0 : d ≠ 0) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (roundAnnulus p a ρ hρ hρp) (s, t)) := by
  intro (v : ℝ × ℝ) (w : ℝ × ℝ) hvw
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (roundAnnulus p a ρ hρ hρp) (s, t) :=
    (contMDiff_roundAnnulus p a ρ hρ hρp hsm).mdifferentiableAt (by simp)
  have hg : ∀ i : Fin 2, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanHalfSpace 2 => x.1 i :=
    fun i => (EuclideanSpace.proj i).contDiff.contMDiff.comp
      (ModelWithCorners.contMDiff (I := 𝓡∂ 2))
  -- the derivatives of the two coordinates
  have hθ : HasFDerivAt (fun q : ℝ × ℝ => 2 * Real.pi * q.1)
      ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, t))).const_mul (2 * Real.pi)
  have hd' : HasDerivAt ρ d ((s, t) : ℝ × ℝ).2 := hd
  have hρ' : HasFDerivAt (fun q : ℝ × ℝ => ρ q.2) (d • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := ρ) (f := Prod.snd) (s, t) hd'
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, t)))
  have hcos := (Real.hasDerivAt_cos (2 * Real.pi * s)).comp_hasFDerivAt (s, t) hθ
  have hsin := (Real.hasDerivAt_sin (2 * Real.pi * s)).comp_hasFDerivAt (s, t) hθ
  have h0 := apply_eq_of_mfderiv_eq hf ((hg 0).mdifferentiableAt (by simp))
    (c := fun q => p + ρ q.2 * Real.cos (2 * Real.pi * q.1)) (fun q => rfl)
    ((hρ'.mul hcos).const_add p) hvw
  have h1 := apply_eq_of_mfderiv_eq hf ((hg 1).mdifferentiableAt (by simp))
    (c := fun q => a + ρ q.2 * Real.sin (2 * Real.pi * q.1)) (fun q => rfl)
    ((hρ'.mul hsin).const_add a) hvw
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Function.comp_apply] at h0 h1
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have hpos := hρ t
  have hpi := Real.pi_pos
  have e2 : d * (v.2 - w.2) = 0 := by
    linear_combination Real.cos (2 * Real.pi * s) * h0 + Real.sin (2 * Real.pi * s) * h1 -
      d * (v.2 - w.2) * hsc
  have e1 : ρ t * (2 * Real.pi) * (v.1 - w.1) = 0 := by
    linear_combination -Real.sin (2 * Real.pi * s) * h0 + Real.cos (2 * Real.pi * s) * h1 -
      ρ t * (2 * Real.pi) * (v.1 - w.1) * hsc
  have hv2 : v.2 = w.2 := sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left hd0)
  have hv1 : v.1 = w.1 :=
    sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left (by positivity))
  exact Prod.ext hv1 hv2

end RoundAnnulus

/-! ### The annulus between two circles about the puncture -/

namespace PuncturedPlane

/-- The radius of the level `t` of the annulus between the round circles of radii `1` and
`1 / 2`: a smooth function with values in `(0, 3 / 2]` that decreases from `1` to `1 / 2` on
`[0, 1]`. -/
def levelRadius (t : ℝ) : ℝ :=
  3 / (3 + 2 * t + t ^ 2)

/-- The denominator of the radius is positive. -/
theorem levelRadius_den_pos (t : ℝ) : 0 < 3 + 2 * t + t ^ 2 := by
  nlinarith [sq_nonneg (t + 1)]

/-- The radius is positive. -/
theorem levelRadius_pos (t : ℝ) : 0 < levelRadius t :=
  div_pos (by norm_num) (levelRadius_den_pos t)

/-- The radius is at most `2`, the distance of the puncture to the boundary. -/
theorem levelRadius_le_two (t : ℝ) : levelRadius t ≤ 2 := by
  unfold levelRadius
  rw [div_le_iff₀ (levelRadius_den_pos t)]
  nlinarith [sq_nonneg (t + 1)]

/-- The radius of the level `0` is `1`. -/
theorem levelRadius_zero : levelRadius 0 = 1 := by
  norm_num [levelRadius]

/-- The radius of the level `1` is `1 / 2`. -/
theorem levelRadius_one : levelRadius 1 = 1 / 2 := by
  norm_num [levelRadius]

/-- On `[0, 1]` the radius determines the level. -/
theorem injOn_levelRadius : Set.InjOn levelRadius (Set.Icc (0 : ℝ) 1) := by
  intro t ht t' ht' h
  unfold levelRadius at h
  rw [div_eq_div_iff (levelRadius_den_pos t).ne' (levelRadius_den_pos t').ne'] at h
  have h1 : (t - t') * (2 + t + t') = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · linarith
  · linarith [ht.1, ht'.1]

/-- The radius is a smooth function of the level. -/
theorem contDiff_levelRadius : ContDiff ℝ ∞ levelRadius :=
  contDiff_const.div (by fun_prop) fun t => (levelRadius_den_pos t).ne'

/-- The radius has a non-zero derivative at each level `t ≥ 0`. -/
theorem exists_hasDerivAt_levelRadius {t : ℝ} (ht : 0 ≤ t) :
    ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt levelRadius d t := by
  have hden : HasDerivAt (fun t : ℝ => 3 + 2 * t + t ^ 2) (2 + 2 * t) t := by
    have h1 : HasDerivAt (fun t : ℝ => 3 + 2 * t) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_add 3
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact h1.add h2
  have h := (hasDerivAt_const t (3 : ℝ)).div hden (levelRadius_den_pos t).ne'
  refine ⟨_, ?_, h⟩
  have hpos := levelRadius_den_pos t
  have hnum : (0 : ℝ) * (3 + 2 * t + t ^ 2) - 3 * (2 + 2 * t) ≠ 0 := by
    have : (0 : ℝ) * (3 + 2 * t + t ^ 2) - 3 * (2 + 2 * t) < 0 := by nlinarith
    exact this.ne
  exact div_ne_zero hnum (pow_ne_zero 2 hpos.ne')

/-- The points of the map swept out by the circles about the puncture are not the puncture. -/
theorem roundAnnulus_mem_surface (q : ℝ × ℝ) :
    roundAnnulus 2 0 levelRadius levelRadius_pos levelRadius_le_two q ∈ surface := by
  rw [mem_surface_iff]
  intro hc
  have h := roundAnnulus_sq_add_sq 2 0 levelRadius levelRadius_pos levelRadius_le_two q
  rw [hc] at h
  have hpos := levelRadius_pos q.2
  simp only [centre, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  nlinarith

/-- The annulus between the round circles of radii `1` and `1 / 2` about the puncture, as a map
of the plane into the punctured half-plane: the level `t` is the round circle of radius
`levelRadius t`. -/
def annulusMap (q : ℝ × ℝ) : surface :=
  ⟨roundAnnulus 2 0 levelRadius levelRadius_pos levelRadius_le_two q, roundAnnulus_mem_surface q⟩

/-- The annulus is a smooth map into the punctured half-plane. -/
theorem contMDiff_annulusMap : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ annulusMap :=
  (ContMDiff.subtypeVal_comp_iff surface _).1
    (contMDiff_roundAnnulus 2 0 levelRadius levelRadius_pos levelRadius_le_two
      contDiff_levelRadius)

/-- The annulus has period `1` in the first variable. -/
theorem annulusMap_add_one (s t : ℝ) : annulusMap (s + 1, t) = annulusMap (s, t) :=
  Subtype.ext (roundAnnulus_add_one 2 0 levelRadius levelRadius_pos levelRadius_le_two s t)

/-- On the strip `ℝ × [0, 1]` the annulus is injective modulo the period. -/
theorem eq_of_annulusMap_eq {s s' t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht' : t' ∈ Set.Icc (0 : ℝ) 1) (h : annulusMap (s, t) = annulusMap (s', t')) :
    t = t' ∧ ∃ k : ℤ, s' = s + k :=
  eq_of_roundAnnulus_eq 2 0 levelRadius_pos levelRadius_le_two injOn_levelRadius ht ht'
    (congrArg Subtype.val h)

/-- The level `t` of the annulus is the round circle of radius `levelRadius t` about the
puncture. -/
theorem range_annulusMap (t : ℝ) :
    (Set.range fun s => annulusMap (s, t)) =
      {x : surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = levelRadius t ^ 2} := by
  have hr := range_roundAnnulus 2 0 levelRadius levelRadius_pos levelRadius_le_two t
  ext x
  have hx : x.1 ∈ (Set.range fun s =>
      roundAnnulus 2 0 levelRadius levelRadius_pos levelRadius_le_two (s, t)) ↔
      (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - 0) ^ 2 = levelRadius t ^ 2 := by
    rw [hr]
    exact Iff.rfl
  rw [sub_zero] at hx
  refine Iff.trans ?_ hx
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s, rfl⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, Subtype.ext hs⟩

/-- The differential of the annulus is injective at the points of the levels `t ≥ 0`. -/
theorem injective_mfderiv_annulusMap (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) annulusMap (s, t)) := by
  obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_levelRadius ht
  exact injective_mfderiv_of_subtype_val contMDiff_annulusMap
    (injective_mfderiv_roundAnnulus 2 0 levelRadius_pos levelRadius_le_two contDiff_levelRadius
      s hd hd0)

end PuncturedPlane

/-! ### Circles shrinking from a circle that touches the boundary -/

/-- The radius `1 / (1 + t ^ 2)`: at most `1`, equal to `1` at the level `0` and to `1 / 2` at
the level `1`. -/
def tangentRadius (t : ℝ) : ℝ :=
  1 / (1 + t ^ 2)

/-- The radius is positive. -/
theorem tangentRadius_pos (t : ℝ) : 0 < tangentRadius t :=
  div_pos one_pos (by positivity)

/-- The radius is at most `1`. -/
theorem tangentRadius_le_one (t : ℝ) : tangentRadius t ≤ 1 := by
  unfold tangentRadius
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg t]

/-- On `[0, 1]` the radius determines the level. -/
theorem injOn_tangentRadius : Set.InjOn tangentRadius (Set.Icc (0 : ℝ) 1) := by
  intro t ht t' ht' h
  unfold tangentRadius at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have h1 : (t - t') * (t + t') = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · linarith
  · have h3 : t = 0 := le_antisymm (by linarith [ht'.1]) ht.1
    have h4 : t' = 0 := le_antisymm (by linarith [ht.1]) ht'.1
    rw [h3, h4]

/-- The map of the plane into the half-plane swept out by the round circles about `(1, 0)` of
radii `1 / (1 + t ^ 2)`.  The circle of the level `0` touches the boundary of the half-plane. -/
def tangentAnnulus : ℝ × ℝ → EuclideanHalfSpace 2 :=
  roundAnnulus 1 0 tangentRadius tangentRadius_pos tangentRadius_le_one

/-- The map swept out by the shrinking circles is smooth. -/
theorem contMDiff_tangentAnnulus : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ tangentAnnulus :=
  contMDiff_roundAnnulus 1 0 tangentRadius tangentRadius_pos tangentRadius_le_one
    (contDiff_const.div (by fun_prop) fun t => by positivity)

/-- The map swept out by the shrinking circles has period `1` in the first variable. -/
theorem tangentAnnulus_add_one (s t : ℝ) : tangentAnnulus (s + 1, t) = tangentAnnulus (s, t) :=
  roundAnnulus_add_one 1 0 tangentRadius tangentRadius_pos tangentRadius_le_one s t

/-- On the strip `ℝ × [0, 1]` the map swept out by the shrinking circles is injective modulo the
period. -/
theorem eq_of_tangentAnnulus_eq {s s' t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht' : t' ∈ Set.Icc (0 : ℝ) 1) (h : tangentAnnulus (s, t) = tangentAnnulus (s', t')) :
    t = t' ∧ ∃ k : ℤ, s' = s + k :=
  eq_of_roundAnnulus_eq 1 0 tangentRadius_pos tangentRadius_le_one injOn_tangentRadius ht ht' h

/-- The level `0` of the shrinking circles is the circle of radius `1` about `(1, 0)`, which
touches the boundary. -/
theorem range_tangentAnnulus_zero :
    (Set.range fun s => tangentAnnulus (s, 0)) =
      {x : EuclideanHalfSpace 2 | (x.1 0 - 1) ^ 2 + x.1 1 ^ 2 = 1} := by
  have h := range_roundAnnulus 1 0 tangentRadius tangentRadius_pos tangentRadius_le_one 0
  rw [show tangentRadius 0 = 1 by norm_num [tangentRadius]] at h
  rw [tangentAnnulus, h]
  ext x
  show (x.1 0 - 1) ^ 2 + (x.1 1 - 0) ^ 2 = 1 ^ 2 ↔ (x.1 0 - 1) ^ 2 + x.1 1 ^ 2 = 1
  rw [sub_zero, one_pow]

/-- The level `1` of the shrinking circles is the circle of radius `1 / 2` about `(1, 0)`. -/
theorem range_tangentAnnulus_one :
    (Set.range fun s => tangentAnnulus (s, 1)) =
      {x : EuclideanHalfSpace 2 | (x.1 0 - 1) ^ 2 + x.1 1 ^ 2 = 1 / 4} := by
  have h := range_roundAnnulus 1 0 tangentRadius tangentRadius_pos tangentRadius_le_one 1
  rw [show tangentRadius 1 = 1 / 2 by norm_num [tangentRadius]] at h
  rw [tangentAnnulus, h]
  ext x
  show (x.1 0 - 1) ^ 2 + (x.1 1 - 0) ^ 2 = (1 / 2) ^ 2 ↔ (x.1 0 - 1) ^ 2 + x.1 1 ^ 2 = 1 / 4
  rw [sub_zero]
  norm_num

end Skein.SurfaceDiagram
