/-
The cone over the torus, inside the plane of two complex variables.
-/
import Canon.Lemmas.Topology.ConeQuotient
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Manifold3.CircleLoop
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The cone over the torus

The pairs `(u, v)` of complex numbers with `‖u‖ = ‖v‖` form the cone over the torus
`‖u‖ = ‖v‖ = 1`, with the origin as vertex.  This file imports no definition of the library.  It
proves what is needed to see that this cone is a pseudo 3-manifold whose only singular point is
the vertex.

* `ConeQuotient.torusCone`: the cone, as a set of `ℂ × ℂ`; `ConeQuotient.torusConeVertex` is its
  vertex.
* `ConeQuotient.torusConeHomeo`: the part `‖u‖ ≤ r` of the cone is the quotient cone over
  `Circle × Circle`; the vertex of the quotient goes to the origin
  (`ConeQuotient.torusConeHomeo_vertex`), and this part is a neighbourhood of the origin
  (`ConeQuotient.torusConeBall_mem_nhds`).
* `ConeQuotient.torusConePolar`: away from the vertex the cone is `Circle × Circle × ℝ`, the
  point `(z, w, s)` going to `(e ^ s z, e ^ s w)`; this is an open embedding into the cone
  (`ConeQuotient.isOpenEmbedding_torusConePolar`).
* `ConeQuotient.not_homeomorph_torusConeVertex`: no neighbourhood of the vertex is homeomorphic
  to the quotient cone over a simply connected space with the vertex going to the vertex.  A
  small loop around one circle of the torus is not null-homotopic off the vertex.
* `ConeQuotient.chartedSpaceTorus`, `ConeQuotient.chartedSpaceTorusProdReal`: the torus is a
  surface and its product with a line is a 3-manifold, by products of charts of the circle.
-/

namespace ConeQuotient

open Set Metric Topology unitInterval

/-- The cone over the torus: the pairs of complex numbers of equal norm. -/
def torusCone : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ = ‖p.2‖}

/-- The vertex of the cone over the torus: the origin. -/
def torusConeVertex : torusCone :=
  ⟨0, by simp [torusCone]⟩

/-- The vertex of the cone over the torus is the origin of `ℂ × ℂ`. -/
theorem coe_torusConeVertex : (torusConeVertex : ℂ × ℂ) = 0 :=
  rfl

/-- On the cone over the torus the norm of a point is the norm of its first coordinate. -/
theorem norm_eq_of_mem_torusCone {p : ℂ × ℂ} (hp : p ∈ torusCone) : ‖p‖ = ‖p.1‖ := by
  have h : ‖p.1‖ = ‖p.2‖ := hp
  rw [Prod.norm_def, ← h, max_self]

/-- A point of the cone over the torus is the vertex exactly when its first coordinate is `0`. -/
theorem eq_torusConeVertex_iff (q : torusCone) :
    q = torusConeVertex ↔ (q : ℂ × ℂ).1 = 0 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    have h1 : ‖(q : ℂ × ℂ).1‖ = ‖(q : ℂ × ℂ).2‖ := q.2
    have h2 : (q : ℂ × ℂ).2 = 0 := norm_eq_zero.1 (by rw [← h1, h, norm_zero])
    exact Subtype.ext (Prod.ext h h2)

/-- The point of the unit torus given by two points of the circle. -/
def torusDir (b : Circle × Circle) : ℂ × ℂ :=
  ((b.1 : ℂ), (b.2 : ℂ))

/-- The inclusion of the torus in `ℂ × ℂ` is continuous. -/
theorem continuous_torusDir : Continuous torusDir :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)

/-- The inclusion of the torus in `ℂ × ℂ` is injective. -/
theorem torusDir_injective : Function.Injective torusDir := fun _ _ h =>
  Prod.ext (Circle.ext (congrArg Prod.fst h)) (Circle.ext (congrArg Prod.snd h))

/-- The points of the torus have norm `1` in `ℂ × ℂ`. -/
theorem norm_torusDir (b : Circle × Circle) : ‖torusDir b‖ = 1 := by
  rw [torusDir, Prod.norm_def, Circle.norm_coe, Circle.norm_coe, max_self]

/-- The radial map of the quotient cone over the torus covers the part of the cone over the
torus within the radius. -/
theorem range_radial_torusDir {r : ℝ} (hr : 0 < r) :
    range (radial torusDir 0 r) = {p | ‖p.1‖ = ‖p.2‖ ∧ ‖p.1‖ ≤ r} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Quot.ind with | _ a => ?_
    have h0 := a.2.2.1
    have h1 := a.2.2.2
    rw [radial_mk, zero_add]
    change ‖(r * (a.2 : ℝ)) • (a.1.1 : ℂ)‖ = ‖(r * (a.2 : ℝ)) • (a.1.2 : ℂ)‖ ∧
      ‖(r * (a.2 : ℝ)) • (a.1.1 : ℂ)‖ ≤ r
    simp only [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, true_and]
    rw [abs_of_nonneg (mul_nonneg hr.le h0)]
    nlinarith
  · rintro ⟨h, hle⟩
    by_cases h0 : p.1 = 0
    · have h2 : p.2 = 0 := norm_eq_zero.1 (by rw [← h, h0, norm_zero])
      refine ⟨Quot.mk _ ((1, 1), 0), ?_⟩
      rw [radial_mk]
      exact Prod.ext (by simp [h0]) (by simp [h2])
    · have hn : 0 < ‖p.1‖ := norm_pos_iff.2 h0
      have hn2 : 0 < ‖p.2‖ := h ▸ hn
      refine ⟨Quot.mk _ ((⟨(‖p.1‖⁻¹ : ℝ) • p.1, mem_sphere_zero_iff_norm.2 (by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])⟩,
          ⟨(‖p.2‖⁻¹ : ℝ) • p.2, mem_sphere_zero_iff_norm.2 (by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn2.ne'])⟩),
        ⟨‖p.1‖ / r, div_nonneg hn.le hr.le, (div_le_one hr).2 hle⟩), ?_⟩
      rw [radial_mk, zero_add]
      refine Prod.ext ?_ ?_
      · change (r * (‖p.1‖ / r)) • ((‖p.1‖⁻¹ : ℝ) • p.1) = p.1
        rw [smul_smul, mul_div_cancel₀ _ hr.ne', mul_inv_cancel₀ hn.ne', one_smul]
      · change (r * (‖p.1‖ / r)) • ((‖p.2‖⁻¹ : ℝ) • p.2) = p.2
        rw [smul_smul, mul_div_cancel₀ _ hr.ne', h, mul_inv_cancel₀ hn2.ne', one_smul]

/-- The points of the cone over the torus at distance at most `r` from the vertex. -/
def torusConeBall (r : ℝ) : Set torusCone :=
  {q | ‖(q : ℂ × ℂ).1‖ ≤ r}

/-- The points of the cone over the torus within a positive distance of the vertex form a
neighbourhood of the vertex. -/
theorem torusConeBall_mem_nhds {r : ℝ} (hr : 0 < r) : torusConeBall r ∈ 𝓝 torusConeVertex := by
  have ho : IsOpen {q : torusCone | ‖(q : ℂ × ℂ).1‖ < r} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_subtype_val))
      continuous_const
  refine Filter.mem_of_superset (ho.mem_nhds ?_)
    fun q (hq : ‖(q : ℂ × ℂ).1‖ < r) => (hq.le : ‖(q : ℂ × ℂ).1‖ ≤ r)
  change ‖(torusConeVertex : ℂ × ℂ).1‖ < r
  rw [coe_torusConeVertex]
  simpa using hr

/-- The points of the cone over the torus within the radius are the image of the radial map. -/
theorem image_val_torusConeBall {r : ℝ} (hr : 0 < r) :
    Subtype.val '' torusConeBall r = range (radial torusDir 0 r) := by
  rw [range_radial_torusDir hr]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2, hq⟩
  · rintro ⟨h, hle⟩
    exact ⟨⟨p, h⟩, hle, rfl⟩

/-- The part of the cone over the torus within a positive radius `r` is the quotient cone over
`Circle × Circle`: the class of `((z, w), t)` goes to `(r t z, r t w)`. -/
noncomputable def torusConeHomeo {r : ℝ} (hr : 0 < r) :
    (Quot fun a b : (Circle × Circle) × I => a.2 = 0 ∧ b.2 = 0) ≃ₜ torusConeBall r :=
  ((radialHomeo continuous_torusDir torusDir_injective norm_torusDir 0 hr).trans
    (Homeomorph.setCongr (image_val_torusConeBall hr).symm)).trans
      (IsEmbedding.subtypeVal.homeomorphImage (torusConeBall r)).symm

/-- The homeomorphism of the quotient cone over the torus with a part of the cone over the torus
is the radial map. -/
theorem coe_torusConeHomeo {r : ℝ} (hr : 0 < r)
    (q : Quot fun a b : (Circle × Circle) × I => a.2 = 0 ∧ b.2 = 0) :
    (((torusConeHomeo hr q : torusConeBall r) : torusCone) : ℂ × ℂ) = radial torusDir 0 r q := by
  have h := congrArg Subtype.val
    ((IsEmbedding.subtypeVal.homeomorphImage (torusConeBall r)).apply_symm_apply
      ((Homeomorph.setCongr (image_val_torusConeBall hr).symm)
        (radialHomeo continuous_torusDir torusDir_injective norm_torusDir 0 hr q)))
  exact h

/-- The homeomorphism of the quotient cone over the torus with a part of the cone over the torus
carries the vertex to the vertex. -/
theorem torusConeHomeo_vertex {r : ℝ} (hr : 0 < r) (b : Circle × Circle) :
    (torusConeHomeo hr (Quot.mk _ (b, 0)) : torusCone) = torusConeVertex := by
  apply Subtype.ext
  rw [coe_torusConeHomeo, radial_mk, coe_torusConeVertex]
  simp

/-- Away from the vertex, the cone over the torus is the product of the torus with a line: the
point `(z, w, s)` goes to `(e ^ s z, e ^ s w)`. -/
noncomputable def torusConePolar :
    Circle × Circle × ℝ ≃ₜ {q : torusCone // q ≠ torusConeVertex} where
  toFun a := ⟨⟨(Real.exp a.2.2 • (a.1 : ℂ), Real.exp a.2.2 • (a.2.1 : ℂ)), by
      change ‖Real.exp a.2.2 • (a.1 : ℂ)‖ = ‖Real.exp a.2.2 • (a.2.1 : ℂ)‖
      rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe]⟩, fun h => by
      have h1 := (eq_torusConeVertex_iff _).1 h
      simp at h1⟩
  invFun q :=
    (⟨(‖(q.1 : ℂ × ℂ).1‖⁻¹ : ℝ) • (q.1 : ℂ × ℂ).1, mem_sphere_zero_iff_norm.2 (by
        have h0 : (q.1 : ℂ × ℂ).1 ≠ 0 := fun h => q.2 ((eq_torusConeVertex_iff _).2 h)
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)])⟩,
      ⟨(‖(q.1 : ℂ × ℂ).2‖⁻¹ : ℝ) • (q.1 : ℂ × ℂ).2, mem_sphere_zero_iff_norm.2 (by
        have h0 : (q.1 : ℂ × ℂ).1 ≠ 0 := fun h => q.2 ((eq_torusConeVertex_iff _).2 h)
        have h1 : ‖(q.1 : ℂ × ℂ).1‖ = ‖(q.1 : ℂ × ℂ).2‖ := q.1.2
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h1 ▸ norm_ne_zero_iff.2 h0)])⟩,
      Real.log ‖(q.1 : ℂ × ℂ).1‖)
  left_inv a := by
    refine Prod.ext (Circle.ext ?_) (Prod.ext (Circle.ext ?_) ?_)
    · change (‖Real.exp a.2.2 • (a.1 : ℂ)‖⁻¹ : ℝ) • Real.exp a.2.2 • (a.1 : ℂ) = a.1
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le, smul_smul,
        inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
    · change (‖Real.exp a.2.2 • (a.2.1 : ℂ)‖⁻¹ : ℝ) • Real.exp a.2.2 • (a.2.1 : ℂ) = a.2.1
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le, smul_smul,
        inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
    · change Real.log ‖Real.exp a.2.2 • (a.1 : ℂ)‖ = a.2.2
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.log_exp]
  right_inv q := by
    have h0 : (q.1 : ℂ × ℂ).1 ≠ 0 := fun h => q.2 ((eq_torusConeVertex_iff _).2 h)
    have h1 : ‖(q.1 : ℂ × ℂ).1‖ = ‖(q.1 : ℂ × ℂ).2‖ := q.1.2
    have hn : 0 < ‖(q.1 : ℂ × ℂ).1‖ := norm_pos_iff.2 h0
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · change Real.exp (Real.log ‖(q.1 : ℂ × ℂ).1‖) • ((‖(q.1 : ℂ × ℂ).1‖⁻¹ : ℝ) •
        (q.1 : ℂ × ℂ).1) = (q.1 : ℂ × ℂ).1
      rw [Real.exp_log hn, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    · change Real.exp (Real.log ‖(q.1 : ℂ × ℂ).1‖) • ((‖(q.1 : ℂ × ℂ).2‖⁻¹ : ℝ) •
        (q.1 : ℂ × ℂ).2) = (q.1 : ℂ × ℂ).2
      rw [Real.exp_log hn, smul_smul, h1, mul_inv_cancel₀ (h1 ▸ hn.ne'), one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
    · exact (Real.continuous_exp.comp (continuous_snd.comp continuous_snd)).smul
        (continuous_subtype_val.comp continuous_fst)
    · exact (Real.continuous_exp.comp (continuous_snd.comp continuous_snd)).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  continuous_invFun := by
    have hc1 : Continuous fun q : {q : torusCone // q ≠ torusConeVertex} => (q.1 : ℂ × ℂ).1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hc2 : Continuous fun q : {q : torusCone // q ≠ torusConeVertex} => (q.1 : ℂ × ℂ).2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hn1 : ∀ q : {q : torusCone // q ≠ torusConeVertex}, ‖(q.1 : ℂ × ℂ).1‖ ≠ 0 := fun q =>
      norm_ne_zero_iff.2 fun h => q.2 ((eq_torusConeVertex_iff _).2 h)
    have hn2 : ∀ q : {q : torusCone // q ≠ torusConeVertex}, ‖(q.1 : ℂ × ℂ).2‖ ≠ 0 := fun q => by
      have h1 : ‖(q.1 : ℂ × ℂ).1‖ = ‖(q.1 : ℂ × ℂ).2‖ := q.1.2
      exact h1 ▸ hn1 q
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _)
      (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_)
    · exact ((continuous_norm.comp hc1).inv₀ hn1).smul hc1
    · exact ((continuous_norm.comp hc2).inv₀ hn2).smul hc2
    · exact (continuous_norm.comp hc1).log hn1

/-- The point of the cone over the torus with the polar coordinates `(z, w, s)`. -/
theorem coe_torusConePolar (a : Circle × Circle × ℝ) :
    ((torusConePolar a : torusCone) : ℂ × ℂ) =
      (Real.exp a.2.2 • (a.1 : ℂ), Real.exp a.2.2 • (a.2.1 : ℂ)) :=
  rfl

/-- The polar coordinates embed the product of the torus with a line as an open subset of the
cone over the torus. -/
theorem isOpenEmbedding_torusConePolar :
    IsOpenEmbedding fun a : Circle × Circle × ℝ => (torusConePolar a : torusCone) :=
  (isOpen_ne (x := torusConeVertex)).isOpenEmbedding_subtypeVal.comp
    torusConePolar.isOpenEmbedding

/-- Every point of the cone over the torus other than the vertex has polar coordinates. -/
theorem exists_torusConePolar_eq {q : torusCone} (hq : q ≠ torusConeVertex) :
    ∃ a : Circle × Circle × ℝ, (torusConePolar a : torusCone) = q :=
  ⟨torusConePolar.symm ⟨q, hq⟩, by rw [Homeomorph.apply_symm_apply]⟩

/-- No neighbourhood of the vertex of the cone over the torus is homeomorphic to the quotient
cone over a simply connected space with the vertex going to the vertex: a small loop around the
first circle of the torus lies in the neighbourhood, off the vertex, and is not null-homotopic
there, whereas the complement of the vertex in the cone over a simply connected space is simply
connected. -/
theorem not_homeomorph_torusConeVertex {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    {U : Set torusCone} (hU : U ∈ 𝓝 torusConeVertex)
    (e : U ≃ₜ Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0) (x : X)
    (he : e ⟨torusConeVertex, mem_of_mem_nhds hU⟩ = Quot.mk _ (x, 0)) : False := by
  -- the complement of the vertex in `U` is simply connected
  have hiff : ∀ u : U, u ≠ ⟨torusConeVertex, mem_of_mem_nhds hU⟩ ↔ height (e u) ≠ 0 := fun u => by
    rw [Ne, Ne, height_eq_zero_iff (x := x), ← he, e.injective.eq_iff]
  have hsc : SimplyConnectedSpace {u : U // u ≠ ⟨torusConeVertex, mem_of_mem_nhds hU⟩} := by
    have := contractibleSpace_ne_zero
    have : SimplyConnectedSpace (X × {t : I // t ≠ 0}) := SimplyConnectedSpace.prod
    have : SimplyConnectedSpace
        {q : (Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0) // height q ≠ 0} :=
      (puncturedHomeo (X := X)).symm.toHomotopyEquiv.simplyConnectedSpace
    exact (e.subtype (q := fun q => height q ≠ 0) hiff).toHomotopyEquiv.simplyConnectedSpace
  -- the points of the cone close to the vertex lie in `U`
  obtain ⟨ε, hε, hsub⟩ : ∃ ε > 0, ∀ q : torusCone, ‖(q : ℂ × ℂ).1‖ < ε → q ∈ U := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨ε, hε, fun q hq => hball ?_⟩
    rw [mem_ball, Subtype.dist_eq, coe_torusConeVertex, dist_zero_right,
      norm_eq_of_mem_torusCone q.2]
    exact hq
  have hc : 0 < ε / 2 := by positivity
  -- the first coordinate does not vanish off the vertex
  have hne : ∀ u : {u : U // u ≠ ⟨torusConeVertex, mem_of_mem_nhds hU⟩},
      ‖((u.1 : torusCone) : ℂ × ℂ).1‖ ≠ 0 := fun u =>
    norm_ne_zero_iff.2 fun h => u.2 (Subtype.ext ((eq_torusConeVertex_iff _).2 h))
  have hcont : Continuous fun u : {u : U // u ≠ ⟨torusConeVertex, mem_of_mem_nhds hU⟩} =>
      ((u.1 : torusCone) : ℂ × ℂ).1 :=
    continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  let ρ : C({u : U // u ≠ ⟨torusConeVertex, mem_of_mem_nhds hU⟩}, Circle) :=
    ⟨fun u => ⟨(‖((u.1 : torusCone) : ℂ × ℂ).1‖⁻¹ : ℝ) • ((u.1 : torusCone) : ℂ × ℂ).1,
        mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne u)])⟩,
      Continuous.subtype_mk (((continuous_norm.comp hcont).inv₀ hne).smul hcont) _⟩
  -- the loop
  have hmem : ∀ s : I, ((ε / 2) • (Circle.exp (2 * Real.pi * s) : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈
      torusCone := fun s => by
    change ‖(ε / 2) • (Circle.exp (2 * Real.pi * s) : ℂ)‖ = ‖((ε / 2 : ℝ) : ℂ)‖
    rw [norm_smul, Circle.norm_coe, mul_one, Complex.norm_real]
  have hnorm : ∀ s : I, ‖(ε / 2) • (Circle.exp (2 * Real.pi * s) : ℂ)‖ = ε / 2 := fun s => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hc.le]
  let γ : I → {u : U // u ≠ ⟨torusConeVertex, mem_of_mem_nhds hU⟩} := fun s =>
    ⟨⟨⟨_, hmem s⟩, hsub _ (by
      change ‖(ε / 2) • (Circle.exp (2 * Real.pi * s) : ℂ)‖ < ε
      rw [hnorm]
      linarith)⟩, fun h0 => by
      have h1 := (eq_torusConeVertex_iff _).1 (congrArg Subtype.val h0)
      have h2 := hnorm s
      rw [show (ε / 2) • (Circle.exp (2 * Real.pi * s) : ℂ) = 0 from h1, norm_zero] at h2
      linarith⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
      (Continuous.prodMk ?_ continuous_const) _) _) _
    have h1 : Continuous fun s : I => (Circle.exp (2 * Real.pi * s) : ℂ) :=
      continuous_subtype_val.comp
        (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val))
    exact h1.const_smul (ε / 2)
  let π : Path (γ 0) (γ 0) :=
    { toFun := γ
      continuous_toFun := hγ
      source' := rfl
      target' := by
        apply Subtype.ext
        apply Subtype.ext
        apply Subtype.ext
        simp [γ] }
  refine Path.not_homotopic_refl_of_circle_exp π ρ (fun s => ?_)
    (SimplyConnectedSpace.paths_homotopic _ _)
  apply Circle.ext
  change (‖(ε / 2) • (Circle.exp (2 * Real.pi * s) : ℂ)‖⁻¹ : ℝ) •
    ((ε / 2) • (Circle.exp (2 * Real.pi * s) : ℂ)) = _
  rw [hnorm, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- The torus is a surface: a chart at a point is the product of two charts of the circle, with
the two coordinates written in one vector of the plane. -/
@[reducible] noncomputable def chartedSpaceTorus :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) where
  atlas := univ
  chartAt y := ((chartAt (EuclideanSpace ℝ (Fin 1)) y.1).prod
    (chartAt (EuclideanSpace ℝ (Fin 1)) y.2)).trans
      (((PiLp.homeomorph 2 _).prodCongr (PiLp.homeomorph 2 _)).trans
        ((Fin.appendHomeomorph 1 1).trans (PiLp.homeomorph 2 _).symm)).toOpenPartialHomeomorph
  mem_chart_source y := by simp
  chart_mem_atlas _ := mem_univ _

/-- The product of the torus with a line is a 3-manifold: a chart at a point is the product of
two charts of the circle and the identity of the line, with the three coordinates written in one
vector of space. -/
@[reducible] noncomputable def chartedSpaceTorusProdReal :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Circle × Circle × ℝ) where
  atlas := univ
  chartAt a := ((chartAt (EuclideanSpace ℝ (Fin 1)) a.1).prod
    ((chartAt (EuclideanSpace ℝ (Fin 1)) a.2.1).prod (OpenPartialHomeomorph.refl ℝ))).trans
      (((PiLp.homeomorph 2 _).prodCongr ((PiLp.homeomorph 2 _).prodCongr
          (Homeomorph.funUnique (Fin 1) ℝ).symm)).trans
        (((Homeomorph.refl _).prodCongr (Fin.appendHomeomorph 1 1)).trans
          ((Fin.appendHomeomorph 1 2).trans (PiLp.homeomorph 2 _).symm))).toOpenPartialHomeomorph
  mem_chart_source a := by simp
  chart_mem_atlas _ := mem_univ _

end ConeQuotient
