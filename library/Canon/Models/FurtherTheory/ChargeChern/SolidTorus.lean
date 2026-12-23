/-
The Chern classes of Euler structures of the solid torus.
-/
import Canon.EulerStructure.Opposite.Sanity
import Canon.Lemmas.EulerStructure.IntervalField
import Canon.Lemmas.FurtherTheory.ChargeChern.ActionLaws
import Canon.Lemmas.FurtherTheory.ChargeChern.TwistExists
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.WindingHomGenerator
import Canon.Manifold.Models.ClosedBallFrame
import Canon.Manifold.Models.ClosedBallOutward
import Canon.Surface.Torus

/-!
# The Euler structures of the solid torus

The solid torus is the product of the circle and the closed disc.  The field that runs against its
core there and outwards on its boundary gives the distinguished structure of the directed solid
torus (Turaev, *Torsion invariants of Spin^c-structures on 3-manifolds*, Example 1.4).

## Main definitions

* `FurtherTheory.SolidTorusModel.longitudeClass y`: the class of the circle over `y`.
* `FurtherTheory.SolidTorusModel.standard s`: the structure of the field that is `s` times the
  direction of the core there and the outward normal on the boundary.

## Main results

* `FurtherTheory.SolidTorusModel.existsUnique_zsmul_longitudeClass`: a longitude generates the
  homology.
* `FurtherTheory.SolidTorusModel.conj_standard`: the structures of the two directions of the core
  are opposite.
* `FurtherTheory.SolidTorusModel.isEulerChernClass_standard_neg_one`: the Chern class of the
  distinguished structure.
* `FurtherTheory.SolidTorusModel.exists_isEulerChernClass_odd`: every odd multiple of the class of
  the core is a Chern class.
-/

open scoped Manifold ContDiff Topology
open Set Metric AlgebraicTopology SmoothEulerStructure Manifold

noncomputable section

namespace FurtherTheory.SolidTorusModel

/-- The tangent vector of the solid torus with the part `a` along the circle and `v` along the
disc. -/
def vec (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (x : Circle × ClosedBall 2) :
    TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x :=
  ((a • Surface.circleTangent x.1, (ClosedBall.derivEquiv x.2).symm v) :
    TangentSpace (𝓡 1) x.1 × TangentSpace (𝓡∂ 2) x.2)

theorem vec_eq_zero_iff {a : ℝ} {v : EuclideanSpace ℝ (Fin 2)} {x : Circle × ClosedBall 2} :
    vec a v x = 0 ↔ a = 0 ∧ v = 0 := by
  refine Prod.mk_eq_zero.trans (and_congr ?_ ?_)
  · exact smul_eq_zero.trans (or_iff_left (Surface.circleTangent_ne_zero x.1))
  · exact (ClosedBall.derivEquiv x.2).symm.map_eq_zero_iff

theorem neg_vec (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (x : Circle × ClosedBall 2) :
    -vec a v x = vec (-a) (-v) x :=
  Prod.ext (neg_smul _ _).symm ((ClosedBall.derivEquiv x.2).symm.map_neg v).symm

theorem vec_add (a b : ℝ) (v w : EuclideanSpace ℝ (Fin 2)) (x : Circle × ClosedBall 2) :
    vec (a + b) (v + w) x = vec a v x + vec b w x :=
  Prod.ext (add_smul _ _ _) ((ClosedBall.derivEquiv x.2).symm.map_add v w)

theorem smul_vec (c a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (x : Circle × ClosedBall 2) :
    c • vec a v x = vec (c * a) (c • v) x :=
  Prod.ext (smul_smul _ _ _) ((ClosedBall.derivEquiv x.2).symm.map_smul c v).symm

theorem continuous_vec {X : Type*} [TopologicalSpace X] {a : X → ℝ}
    {v : X → EuclideanSpace ℝ (Fin 2)} {p : X → Circle × ClosedBall 2} (ha : Continuous a)
    (hv : Continuous v) (hp : Continuous p) :
    Continuous fun s => (⟨p s, vec (a s) (v s) (p s)⟩ :
      TangentBundle ((𝓡 1).prod (𝓡∂ 2)) (Circle × ClosedBall 2)) := by
  have h1 : Continuous fun s => (⟨(p s).1, a s • Surface.circleTangent (p s).1⟩ :
      TangentBundle (𝓡 1) Circle) := by
    have h0 := Surface.continuous_circleTangent.comp (continuous_fst.comp hp)
    have h := Manifold.continuous_tangent_smul_add_smul (p := fun s => (p s).1)
      (a := a) (b := fun _ => (0 : ℝ)) h0 h0 ha continuous_const
    simpa using h
  exact (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
    (h1.prodMk ((ClosedBall.tangentHomeomorph 2).symm.continuous.comp
      ((continuous_snd.comp hp).prodMk hv)))

/-- The boundary consists of the points over the unit circle. -/
theorem mem_boundary_iff {x : Circle × ClosedBall 2} :
    x ∈ ((𝓡 1).prod (𝓡∂ 2)).boundary (Circle × ClosedBall 2) ↔ ‖x.2.val‖ = 1 := by
  rw [ModelWithCorners.boundary_of_boundaryless_left, ClosedBall.boundary_eq]
  exact and_iff_right (mem_univ _)

/-- A vector whose part along the disc increases the norm points outwards. -/
theorem isOutward_vec {x : Circle × ClosedBall 2} (hx : ‖x.2.val‖ = 1) (a : ℝ)
    {v : EuclideanSpace ℝ (Fin 2)} (h : 0 < inner ℝ v x.2.val) :
    IsOutward ((𝓡 1).prod (𝓡∂ 2)) x (vec a v x) := by
  obtain ⟨-, ε, hε, h1⟩ := (ClosedBall.isOutwardPointing_iff_inner_pos hx
    ((ClosedBall.derivEquiv x.2).symm v)).2 (by
      rw [← ClosedBall.derivEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
      exact h)
  unfold IsOutward
  rw [extChartAt_prod, ModelWithCorners.range_prod, interior_prod_eq,
    ModelWithCorners.range_eq_univ, interior_univ]
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs
  exact ⟨mem_univ _, h1 s hs.1 hs.2⟩

/-- The field with the part `A` along the circle and `B` times the position along the disc. -/
def field (A B : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Circle × ClosedBall 2) :
    TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x :=
  vec (A x.2.val) (B x.2.val • x.2.val) x

theorem field_ne_zero {A B : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Circle × ClosedBall 2}
    (h : A x.2.val = 0 → B x.2.val ≠ 0 ∧ x.2.val ≠ 0) : field A B x ≠ 0 := fun h0 => by
  obtain ⟨h1, h2⟩ := vec_eq_zero_iff.1 h0
  exact (smul_eq_zero.1 h2).elim (h h1).1 (h h1).2

theorem isOutward_field {A B : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Circle × ClosedBall 2}
    (hx : ‖x.2.val‖ = 1) (h : 0 < B x.2.val) :
    IsOutward ((𝓡 1).prod (𝓡∂ 2)) x (field A B x) :=
  isOutward_vec hx _ (by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hx]
    simpa using h)

/-- When such a field is a relative one. -/
theorem isRelativeVectorField_field {A B : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : Continuous A)
    (hB : Continuous B) (hne : ∀ y, ‖y‖ ≤ 1 → A y = 0 → B y ≠ 0 ∧ y ≠ 0)
    (hpos : ∀ y, ‖y‖ = 1 → 0 < B y) :
    IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) (field A B) := by
  have hv : Continuous fun x : Circle × ClosedBall 2 => x.2.val :=
    ClosedBall.continuous_val.comp continuous_snd
  exact ⟨continuous_vec (hA.comp hv) ((hB.comp hv).smul hv) continuous_id,
    fun x => field_ne_zero (hne _ x.2.norm_val_le),
    fun x hx => isOutward_field (mem_boundary_iff.1 hx) (hpos _ (mem_boundary_iff.1 hx))⟩

/-- Two such fields are homologous if the segment between them has no zero. -/
theorem homologous_field {A B A' B' : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : Continuous A)
    (hB : Continuous B) (hA' : Continuous A') (hB' : Continuous B')
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ‖y‖ ≤ 1 → (1 - t) * A y + t * A' y = 0 →
      (1 - t) * B y + t * B' y ≠ 0 ∧ y ≠ 0)
    (hpos : ∀ y, ‖y‖ = 1 → 0 < B y) (hpos' : ∀ y, ‖y‖ = 1 → 0 < B' y) :
    Homologous ((𝓡 1).prod (𝓡∂ 2)) (field A B) (field A' B') := by
  have hv : Continuous fun p : ℝ × (Circle × ClosedBall 2) => p.2.2.val :=
    ClosedBall.continuous_val.comp (continuous_snd.comp continuous_snd)
  refine fun x₀ => ⟨fun t => field (fun y => (1 - t) * A y + t * A' y)
    (fun y => (1 - t) * B y + t * B' y), Continuous.continuousOn ?_, fun t ht x _ =>
      ⟨field_ne_zero (hne t ht _ x.2.norm_val_le), fun hx => ?_⟩, fun x _ => ?_⟩
  · have h1 : Continuous fun p : ℝ × (Circle × ClosedBall 2) => (1 - p.1) * A p.2.2.val +
        p.1 * A' p.2.2.val := ((continuous_const.sub continuous_fst).mul (hA.comp hv)).add
      (continuous_fst.mul (hA'.comp hv))
    have h2 : Continuous fun p : ℝ × (Circle × ClosedBall 2) => (1 - p.1) * B p.2.2.val +
        p.1 * B' p.2.2.val := ((continuous_const.sub continuous_fst).mul (hB.comp hv)).add
      (continuous_fst.mul (hB'.comp hv))
    exact continuous_vec h1 (h2.smul hv) continuous_snd
  · have h1 := mem_boundary_iff.1 hx
    refine isOutward_field h1 ?_
    rcases ht.1.eq_or_lt with h | h
    · simpa [← h] using hpos _ h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) (hpos _ h1).le)
        (mul_pos h (hpos' _ h1))
  · simp

section Point

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : F → ℝ}
  {g : F → EuclideanSpace ℝ (Fin 2)}

theorem contMDiff_point (hθ : ContDiff ℝ ∞ θ) (hg : ContDiff ℝ ∞ g) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    ContMDiff 𝓘(ℝ, F) ((𝓡 1).prod (𝓡∂ 2)) ∞
      fun x => (Circle.exp (θ x), ClosedBall.mk (g x) (hg1 x)) :=
  ((contMDiff_circleExp (m := ∞)).comp hθ.contMDiff).prodMk
    (ClosedBall.contMDiff_mk (m := ⊤) hg.contMDiff hg1)

/-- The derivative of a map into the solid torus. -/
theorem mfderiv_point (hθ : ContDiff ℝ ∞ θ) (hg : ContDiff ℝ ∞ g) (hg1 : ∀ x, ‖g x‖ ≤ 1)
    (x v : F) :
    mfderiv 𝓘(ℝ, F) ((𝓡 1).prod (𝓡∂ 2))
        (fun x => (Circle.exp (θ x), ClosedBall.mk (g x) (hg1 x))) x v =
      vec (fderiv ℝ θ x v) (fderiv ℝ g x v) (Circle.exp (θ x), ClosedBall.mk (g x) (hg1 x)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, F) (𝓡 1) (fun x => Circle.exp (θ x)) x
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (θ x)).comp (fderiv ℝ θ x)) :=
    (Manifold.mdifferentiableAt_circleExp _).hasMFDerivAt.comp x
      ((hθ.differentiable (by simp)) x).hasFDerivAt.hasMFDerivAt
  have h2 := ((ClosedBall.contMDiff_mk (m := ⊤) hg.contMDiff hg1 x).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h3 := (((ClosedBall.contMDiff_val (ClosedBall.mk (g x) (hg1 x))).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp x h2).mfderiv
  rw [(h1.prodMk h2).mfderiv]
  refine Prod.ext ?_ ?_
  · refine (Manifold.mfderiv_circleExp_apply _ _).trans ?_
    exact congrArg (fderiv ℝ θ x v • ·)
      ((Surface.circleTangent_exp (θ x)).trans (one_smul _ _)).symm
  · refine (ContinuousLinearEquiv.eq_symm_apply _).2 ?_
    refine (congrArg (fun T : F →L[ℝ] EuclideanSpace ℝ (Fin 2) => T v) h3).symm.trans ?_
    exact congrArg (fun T : F →L[ℝ] EuclideanSpace ℝ (Fin 2) => T v)
      (mfderiv_eq_fderiv (𝕜 := ℝ) (f := g) (x := x))

end Point

/-- The plane of the complex numbers as the plane of the disc. -/
abbrev plane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

theorem norm_plane_circle (z : Circle) : ‖plane (z : ℂ)‖ = 1 := by
  rw [plane.norm_map, Circle.norm_coe]

/-- The boundary torus of the solid torus. -/
def boundaryTorus (p : ℝ × ℝ) : Circle × ClosedBall 2 :=
  (Circle.exp (2 * Real.pi * p.1),
    ClosedBall.mk (plane (Circle.exp (2 * Real.pi * p.2))) (norm_plane_circle _).le)

theorem fderiv_plane_exp (p v : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => plane (Circle.exp (2 * Real.pi * p.2))) p v =
      plane (v.2 • (2 * Real.pi : ℝ) • (Complex.I * Circle.exp (2 * Real.pi * p.2))) := by
  have h1 : HasDerivAt (fun t : ℝ => (Circle.exp (2 * Real.pi * t) : ℂ))
      ((2 * Real.pi : ℝ) • (Complex.I * Circle.exp (2 * Real.pi * p.2))) p.2 := by
    simp only [Circle.coe_exp]
    refine ((((hasDerivAt_id' p.2).const_mul (2 * Real.pi)).ofReal_comp.mul_const
      Complex.I).cexp).congr_deriv ?_
    rw [Complex.real_smul]
    push_cast
    ring
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => plane (Circle.exp (2 * Real.pi * p.2))) _ p :=
    plane.toContinuousLinearEquiv.hasFDerivAt.comp p
      (h1.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  rw [h2.fderiv]
  rfl

theorem contDiff_plane_exp :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => plane (Circle.exp (2 * Real.pi * p.2)) := by
  simp only [Circle.coe_exp]
  exact plane.contDiff.comp (((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_snd)).mul contDiff_const).cexp)

theorem mfderiv_boundaryTorus (p v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 2)) boundaryTorus p v =
      vec (2 * Real.pi * v.1)
        (plane (v.2 • (2 * Real.pi : ℝ) • (Complex.I * Circle.exp (2 * Real.pi * p.2))))
        (boundaryTorus p) := by
  refine (mfderiv_point (θ := fun p : ℝ × ℝ => 2 * Real.pi * p.1)
    (contDiff_const.mul contDiff_fst) contDiff_plane_exp _ p v).trans ?_
  rw [fderiv_plane_exp]
  congr 1
  have h : HasFDerivAt (fun p : ℝ × ℝ => 2 * Real.pi * p.1) _ p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (2 * Real.pi)
  rw [h.fderiv]
  rfl

theorem range_boundaryTorus :
    range boundaryTorus = ((𝓡 1).prod (𝓡∂ 2)).boundary (Circle × ClosedBall 2) := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨p, rfl⟩
    exact mem_boundary_iff.2 (norm_plane_circle _)
  · obtain ⟨p, hp⟩ := torusExp_surjective (x.1, (⟨plane.symm x.2.val,
      mem_sphere_zero_iff_norm.2 ((plane.symm.norm_map _).trans (mem_boundary_iff.1 hx))⟩ :
        Circle))
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hp
    exact ⟨p, Prod.ext h1 (ClosedBall.ext ((congrArg (fun z : Circle => plane (z : ℂ)) h2).trans
      (plane.apply_symm_apply _)))⟩

/-- The boundary torus is parametrised by its longitudes and its meridians. -/
theorem isTorusParametrisation_boundaryTorus :
    IsTorusParametrisation ((𝓡 1).prod (𝓡∂ 2)) boundaryTorus := by
  refine ⟨(contMDiff_point (contDiff_const.mul contDiff_fst) contDiff_plane_exp _).of_le
    (by simp), fun p => ?_, fun p q => ?_, fun p => range_boundaryTorus ▸ mem_range_self p,
    fun p => range_boundaryTorus ▸ self_mem_nhdsWithin⟩
  · let T : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 2)) boundaryTorus p
    refine (injective_iff_map_eq_zero T).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := vec_eq_zero_iff.1 ((mfderiv_boundaryTorus p v).symm.trans hv)
    rw [map_eq_zero_iff plane plane.injective] at h2
    refine Prod.ext ((mul_eq_zero.1 h1).resolve_left Real.two_pi_pos.ne') ?_
    refine (smul_eq_zero.1 h2).resolve_right fun h => ?_
    exact mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero _)
      ((smul_eq_zero.1 h).resolve_left Real.two_pi_pos.ne')
  · refine Iff.trans ?_ (torusExp_eq_iff p q)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun x : Circle × ClosedBall 2 => x.2.val) h
      exact Prod.ext h1 (Circle.ext (plane.injective h2))
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun z : Circle × Circle => plane (z.2 : ℂ)) h
      exact Prod.ext h1 (ClosedBall.ext h2)

/-- The direction of the longitudes is the canonical field on the boundary torus. -/
theorem isCanonicalField_vec :
    IsCanonicalField ((𝓡 1).prod (𝓡∂ 2)) fun x : Circle × ClosedBall 2 =>
      vec (2 * Real.pi) 0 x := fun x hx => by
  refine ⟨boundaryTorus, isTorusParametrisation_boundaryTorus, range_boundaryTorus ▸ hx,
    fun p => ?_⟩
  rw [mfderiv_boundaryTorus]
  simp

/-- The field which is `s` times the direction of the core there and the outward normal on the
boundary. -/
def standardField (s : ℝ) : ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x :=
  field (fun y => s * (1 - ‖y‖ ^ 2)) fun _ => 1

theorem isRelativeVectorField_standardField {s : ℝ} (hs : s ≠ 0) :
    IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) (standardField s) :=
  isRelativeVectorField_field (by fun_prop) continuous_const
    (fun y _ h => ⟨one_ne_zero, fun h0 => by
      subst h0
      exact hs (by simpa using h)⟩) fun _ _ => one_pos

/-- **The fields of the two directions of the core are opposite.** -/
theorem isOppositeField_standardField :
    IsOppositeField ((𝓡 1).prod (𝓡∂ 2)) (standardField (-1)) (standardField 1) := by
  have hv : Continuous fun p : ℝ × (Circle × ClosedBall 2) => p.2.2.val :=
    ClosedBall.continuous_val.comp (continuous_snd.comp continuous_snd)
  refine ⟨fun x => vec (2 * Real.pi) 0 x, fun t => field
    (fun y => (1 - ‖y‖ ^ 2) + 2 * Real.pi * Real.sin (Real.pi * t) * ‖y‖ ^ 2)
    fun _ => -Real.cos (Real.pi * t), isCanonicalField_vec, Continuous.continuousOn ?_,
    fun t ht x => field_ne_zero fun h => ?_, fun x => ⟨?_, ?_⟩, fun t ht x hx => ?_⟩
  · exact continuous_vec (by fun_prop) (by fun_prop) continuous_snd
  · have h1 : 0 ≤ Real.sin (Real.pi * t) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le ht.1) (mul_le_of_le_one_right Real.pi_pos.le ht.2)
    have h2 : ‖x.2.val‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) x.2.norm_val_le
    have h3 : 0 ≤ 2 * Real.pi * Real.sin (Real.pi * t) * ‖x.2.val‖ ^ 2 := by positivity
    have h4 : ‖x.2.val‖ ^ 2 = 1 := by linarith
    rw [h4] at h
    have h5 : Real.sin (Real.pi * t) = 0 := by
      have := Real.pi_pos
      simpa [this.ne'] using h
    refine ⟨neg_ne_zero.2 fun h6 => ?_, fun h6 => ?_⟩
    · have := Real.sin_sq_add_cos_sq (Real.pi * t)
      rw [h5, h6] at this
      norm_num at this
    · rw [h6] at h4
      norm_num at h4
  · refine Eq.trans ?_ (neg_vec _ _ _).symm
    simp [field]
  · simp [standardField, field]
  · have h1 := mem_boundary_iff.1 hx
    refine Eq.trans ?_ (congrArg₂ (· + ·) (smul_vec _ _ _ _) (smul_vec _ _ _ _)).symm
    rw [← vec_add]
    simp [field, h1, mul_comm]

section Tube

open OpenPartialHomeomorph IsEulerChernClass

variable {q : ℂ} {ε : ℝ} (hε : 0 < ε) (hq : ‖q‖ + ε ≤ 1)

include hε in
theorem norm_univBall_lt {r : ℝ} (hq : ‖q‖ + ε ≤ r) (w : ℂ) : ‖univBall q ε w‖ < r := by
  have h : univBall q ε w ∈ ball q ε :=
    univBall_target q hε ▸ (univBall q ε).map_source (by simp)
  have h1 := norm_le_norm_add_norm_sub' (univBall q ε w) q
  rw [mem_ball_iff_norm] at h
  linarith

/-- The plane as the open disc about `q` with the radius `ε`. -/
def disc (w : ℂ) : ClosedBall 2 :=
  ClosedBall.mk (plane (univBall q ε w))
    ((plane.norm_map _).trans_le (norm_univBall_lt hε hq w).le)

/-- The solid torus about the circle over `q` whose discs have the radius `ε`. -/
def tube (p : ℝ × ℂ) : Circle × ClosedBall 2 := (Circle.exp p.1, disc hε hq p.2)

theorem isLocalDiffeomorph_disc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (disc hε hq) := fun w => by
  have hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (disc hε hq) :=
    ClosedBall.contMDiff_mk (m := ⊤) (plane.contDiff.comp contDiff_univBall).contMDiff _
  refine ⟨⟨⟨disc hε hq, fun y => (univBall q ε).symm (plane.symm y.val), univ,
    {y | plane.symm y.val ∈ ball q ε}, fun w _ => ?_, fun _ _ => mem_univ _, fun w _ => ?_,
    fun y hy => ?_⟩, isOpen_univ, ?_, ?_, ?_⟩, mem_univ _, fun _ _ => rfl⟩
  · show plane.symm (plane (univBall q ε w)) ∈ ball q ε
    rw [plane.symm_apply_apply]
    exact univBall_target q hε ▸ (univBall q ε).map_source (by simp)
  · show (univBall q ε).symm (plane.symm (plane (univBall q ε w))) = w
    rw [plane.symm_apply_apply]
    exact (univBall q ε).left_inv (by simp)
  · refine ClosedBall.ext ?_
    show plane (univBall q ε ((univBall q ε).symm (plane.symm y.val))) = y.val
    rw [(univBall q ε).right_inv (univBall_target q hε ▸ hy), plane.apply_symm_apply]
  · exact isOpen_ball.preimage (plane.symm.continuous.comp ClosedBall.continuous_val)
  · exact hd.contMDiffOn
  · exact (contDiffOn_univBall_symm.contMDiffOn).comp
      (plane.symm.contDiff.contMDiff.comp ClosedBall.contMDiff_val).contMDiffOn fun y hy => hy

theorem contMDiff_tube :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod (𝓡∂ 2)) ∞ (tube hε hq) :=
  contMDiff_point contDiff_fst (plane.contDiff.comp (contDiff_univBall.comp contDiff_snd)) _

theorem mfderiv_tube (p v : ℝ × ℂ) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod (𝓡∂ 2)) (tube hε hq) p v =
      vec v.1 (plane (fderiv ℝ (univBall q ε) p.2 v.2)) (tube hε hq p) := by
  refine (mfderiv_point contDiff_fst
    (plane.contDiff.comp (contDiff_univBall.comp contDiff_snd)) _ p v).trans ?_
  have h : HasFDerivAt (fun p : ℝ × ℂ => plane (univBall q ε p.2)) _ p :=
    plane.toContinuousLinearEquiv.hasFDerivAt.comp p
      ((((contDiff_univBall (n := 1)).differentiable (by simp)) p.2).hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt)
  have h1 := congrArg (fun T : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => T v) h.fderiv
  have h2 : fderiv ℝ (fun p : ℝ × ℂ => p.1) p v = v.1 := by
    rw [fderiv_fst]
    rfl
  exact congrArg₂ (fun a b => vec a b (tube hε hq p)) h2 h1

/-- These are solid tori in the sense of Euler structures. -/
theorem isSolidTorus_tube : IsSolidTorus ((𝓡 1).prod (𝓡∂ 2)) (tube hε hq) := by
  refine ⟨?_, fun p p' => ?_⟩
  · have h := (Manifold.isLocalDiffeomorph_circleExp (n := ∞)).prodMap
      (isLocalDiffeomorph_disc hε hq)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  · have h1 : Circle.exp p.1 = Circle.exp p'.1 ↔ ∃ k : ℤ, p.1 - p'.1 = k * (2 * Real.pi) :=
      Circle.exp_eq_exp.trans (exists_congr fun k => by rw [sub_eq_iff_eq_add'])
    have h2 : (tube hε hq p).2 = (tube hε hq p').2 ↔ p.2 = p'.2 := by
      refine ⟨fun h => ?_, fun h => by simp only [tube, h]⟩
      have h3 := plane.injective (congrArg ClosedBall.val h)
      exact (univBall q ε).injOn (by simp) (by simp) h3
    exact Prod.ext_iff.trans ((and_congr h1 h2).trans and_comm)

end Tube

section Homology

open CategoryTheory SingularHomology

/-- The class of a loop is the image of the generator of the circle. -/
theorem map_circleGenerator_eq {X : Type} [TopologicalSpace X] (γ : C(Circle, X))
    {σ : C(stdSimplex ℝ (Fin 2), X)}
    (hσ : ∀ s, σ s = γ (Circle.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1))) :
    integralH1.map γ integralH1.circleGenerator = cycleClass ℤ (singularChainComplexB ℤ X) 1
      (singularChainComplexB.ofSimplex ℤ 1 σ) := by
  refine (integralH1.chainClass_circleSimplex γ).symm.trans ?_
  unfold Knot.IsZeroSurgeryOfLift.chainClass
  congr 1
  rw [LinearEquiv.symm_apply_eq, singularChainComplexB.ofSimplex_eq_singularSimplexChain,
    singularChainLinearEquivFinsupp_singularSimplexChain]
  congr 1
  have h : σ = ⟨fun s => γ (Circle.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1)), γ.continuous.comp
      (Circle.exp.continuous.comp (continuous_const.mul
        ((continuous_apply 1).comp continuous_subtype_val)))⟩ := ContinuousMap.ext hσ
  rw [h]
  rfl

/-- The circle over a point of the disc, as a singular simplex. -/
def longitude (y : ClosedBall 2) : C(stdSimplex ℝ (Fin 2), Circle × ClosedBall 2) where
  toFun s := (Circle.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1), y)
  continuous_toFun := (Circle.exp.continuous.comp (continuous_const.mul
    ((continuous_apply 1).comp continuous_subtype_val))).prodMk continuous_const

/-- The class of a longitude. -/
def longitudeClass (y : ClosedBall 2) : integralH1 (Circle × ClosedBall 2) :=
  cycleClass ℤ (singularChainComplexB ℤ (Circle × ClosedBall 2)) 1
    (singularChainComplexB.ofSimplex ℤ 1 (longitude y))

/-- The projection to the circle takes every longitude to the generator. -/
theorem map_fst_longitudeClass (y : ClosedBall 2) :
    integralH1.map (ContinuousMap.fst : C(Circle × ClosedBall 2, Circle)) (longitudeClass y) =
      integralH1.circleGenerator := by
  let i : C(Circle, Circle × ClosedBall 2) :=
    ⟨fun z => (z, y), continuous_id.prodMk continuous_const⟩
  refine (congrArg _ (map_circleGenerator_eq i fun _ => rfl).symm).trans ?_
  rw [← integralH1.map_comp_apply, show ContinuousMap.fst.comp i = ContinuousMap.id Circle from rfl,
    integralH1.map_id]
  rfl

/-- The projection to the circle is injective on first homology. -/
theorem map_fst_injective : Function.Injective
    (integralH1.map (ContinuousMap.fst : C(Circle × ClosedBall 2, Circle))) := by
  let i : C(Circle, Circle × ClosedBall 2) :=
    ⟨fun z => (z, ClosedBall.mk 0 (by simp)), continuous_id.prodMk continuous_const⟩
  have hle : ∀ (t : unitInterval) (y : ClosedBall 2), ‖(t : ℝ) • y.val‖ ≤ 1 := fun t y => by
    rw [norm_smul, Real.norm_of_nonneg t.2.1]
    exact mul_le_one₀ t.2.2 (norm_nonneg _) y.norm_val_le
  have hh : (i.comp ContinuousMap.fst).Homotopic (ContinuousMap.id _) :=
    ⟨{  toFun := fun p => (p.2.1, ClosedBall.mk ((p.1 : ℝ) • p.2.2.val) (hle p.1 p.2.2))
        continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
          (ClosedBall.isEmbedding_val.continuous_iff.2
            ((continuous_subtype_val.comp continuous_fst).smul
              (ClosedBall.continuous_val.comp (continuous_snd.comp continuous_snd))))
        map_zero_left := fun x => Prod.ext rfl (ClosedBall.ext (zero_smul ℝ x.2.val))
        map_one_left := fun x => Prod.ext rfl (ClosedBall.ext (one_smul ℝ x.2.val)) }⟩
  refine Function.LeftInverse.injective (g := integralH1.map i) fun c => ?_
  rw [← integralH1.map_comp_apply, integralH1.map_eq_of_homotopic hh, integralH1.map_id]
  rfl

theorem longitudeClass_eq (y y' : ClosedBall 2) : longitudeClass y = longitudeClass y' :=
  map_fst_injective ((map_fst_longitudeClass y).trans (map_fst_longitudeClass y').symm)

/-- Every class of the solid torus is one multiple of the class of a longitude. -/
theorem existsUnique_zsmul_longitudeClass (y : ClosedBall 2)
    (c : integralH1 (Circle × ClosedBall 2)) : ∃! n : ℤ, c = n • longitudeClass y := by
  have h : ∀ n : ℤ, c = n • longitudeClass y ↔
      integralH1.map ContinuousMap.fst c = n • integralH1.circleGenerator := fun n => by
    rw [← map_fst_injective.eq_iff, map_zsmul, map_fst_longitudeClass]
  obtain ⟨n, hn⟩ := integralH1.exists_zsmul_circleGenerator (integralH1.map ContinuousMap.fst c)
  refine ⟨n, (h n).2 hn, fun m hm => ?_⟩
  have h3 := congrArg (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ))
    (((h m).1 hm).symm.trans hn)
  simpa [map_zsmul, integralH1.circleHomologyOneEquiv_circleGenerator] using h3

end Homology

section Core

open OpenPartialHomeomorph IsEulerChernClass Manifold3.ZeroSurgery

/-- The solid torus about the core whose discs are the open discs. -/
abbrev coreTube : ℝ × ℂ → Circle × ClosedBall 2 :=
  tube one_pos (show ‖(0 : ℂ)‖ + 1 ≤ 1 by simp)

theorem univBall_zero_one (w : ℂ) : univBall (0 : ℂ) 1 w = (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • w := by
  rw [univBall, dif_pos one_pos]
  show (1 : ℝ) • (univUnitBall w : ℂ) + 0 = _
  rw [one_smul, add_zero, univUnitBall_apply]

theorem mfderiv_coreTube (θ c : ℝ) (w : ℂ) (a : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod (𝓡∂ 2)) coreTube (θ, w) (a, (c : ℂ) * w) =
      vec a ((c * (1 + ‖w‖ ^ 2)⁻¹) • (coreTube (θ, w)).2.val) (coreTube (θ, w)) := by
  rw [mfderiv_tube]
  congr 1
  have h1 : (univBall (0 : ℂ) 1 : ℂ → ℂ) = Knot.radialShrink 1 := funext fun w => by
    rw [univBall_zero_one, Knot.radialShrink, one_mul, Complex.normSq_eq_norm_sq]
  show plane (fderiv ℝ (univBall (0 : ℂ) 1) w ((c : ℂ) * w)) = _ • plane (univBall 0 1 w)
  rw [h1, ← Complex.real_smul, map_smul,
    FurtherTheory.ChargeChern.fderiv_radialShrink_self zero_le_one, ← map_smul, ← h1,
    univBall_zero_one, smul_smul, smul_smul]
  congr 2
  field_simp

/-- The field against the core near it. -/
def backField : ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x :=
  field (fun _ => -1) fun y => max 0 (‖y‖ ^ 2 - 1 / 2)

theorem isRelativeVectorField_backField :
    IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) backField :=
  isRelativeVectorField_field continuous_const (by fun_prop)
    (fun y _ h => absurd h (by norm_num)) fun y hy => by
      rw [hy]
      norm_num

theorem homologous_backField :
    Homologous ((𝓡 1).prod (𝓡∂ 2)) (standardField (-1)) backField := by
  refine homologous_field (by fun_prop) continuous_const continuous_const (by fun_prop)
    (fun t ht y hy h => ?_) (fun _ _ => one_pos) fun y hy => by
      rw [hy]
      norm_num
  have h1 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
  have h2 : t = 0 := by nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h1)]
  subst h2
  refine ⟨by norm_num, fun h0 => ?_⟩
  subst h0
  norm_num at h

theorem norm_sq_coreTube (p : ℝ × ℂ) :
    ‖(coreTube p).2.val‖ ^ 2 = ‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2) := by
  show ‖plane (univBall (0 : ℂ) 1 p.2)‖ ^ 2 = _
  rw [plane.norm_map, univBall_zero_one, norm_smul, norm_inv, Real.norm_eq_abs, mul_pow, inv_pow,
    sq_abs, Real.sq_sqrt (by positivity), inv_mul_eq_div]

theorem backField_tube {q : ℂ} {ε : ℝ} (hε : 0 < ε) (hq : ‖q‖ + ε ≤ 1) {p : ℝ × ℂ}
    (hp : ‖(tube hε hq p).2.val‖ ^ 2 ≤ 1 / 2) :
    backField (tube hε hq p) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod (𝓡∂ 2)) (tube hε hq) p (-1, 0) := by
  rw [mfderiv_tube, backField, field, max_eq_left (by linarith), zero_smul, map_zero, map_zero]

/-- **Turning the field against the core over** gives the field along it. -/
theorem exists_isTwist_backField :
    ∃ v : ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x,
      IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) v ∧ IsTwist coreTube backField v ∧
        Homologous ((𝓡 1).prod (𝓡∂ 2)) v (standardField 1) := by
  obtain ⟨v, hv, huv⟩ := ChargeChern.exists_isTwist (isSolidTorus_tube _ _)
    isRelativeVectorField_backField fun p hp => backField_tube _ _ (by
      rw [norm_sq_coreTube, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg p.2])
  have key : ∀ x : Circle × ClosedBall 2, ∃ a b : ℝ, v x = vec a (b • x.2.val) x ∧ 0 ≤ b ∧
      (x.2.val = 0 → 0 < a) ∧ (‖x.2.val‖ = 1 → 0 < b) := by
    intro x
    by_cases hx : ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 1 ∧ coreTube p = x
    · obtain ⟨p, hp, rfl⟩ := hx
      refine ⟨_, _, (huv.apply_eq hp).trans (mfderiv_coreTube _ _ _ _), ?_, fun h0 => ?_,
        fun h1 => absurd (mem_boundary_iff.2 h1) (huv.1.notMem_boundary p)⟩
      · refine mul_nonneg (mul_nonneg Real.pi_pos.le ?_) (by positivity)
        rcases eq_or_ne (Real.pi * ‖p.2‖) 0 with h | h
        · rw [h, Real.sinc_zero]
          exact zero_le_one
        · rw [Real.sinc_of_ne_zero h]
          have h1 : 0 ≤ Real.pi * ‖p.2‖ := by positivity
          exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h1
            (mul_le_of_le_one_right Real.pi_pos.le hp)) h1
      · have h1 := norm_sq_coreTube p
        rw [h0, norm_zero, zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at h1
        have h2 : ‖p.2‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (h1.resolve_right (by positivity))
        show 0 < Real.cos (Real.pi * ‖p.2‖)
        rw [h2]
        simp
    · refine ⟨_, _, huv.2.2 x fun p hp e => hx ⟨p, hp, e⟩, le_max_left _ _, fun h0 => ?_,
        fun h1 => ?_⟩
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective x.1
      refine absurd ⟨(θ, 0), by simp, Prod.ext hθ (ClosedBall.ext ?_)⟩ hx
      · rw [h0]
        show plane (univBall 0 1 0) = 0
        rw [univBall_apply_zero, map_zero]
      · show 0 < max 0 (‖x.2.val‖ ^ 2 - 1 / 2)
        rw [h1]
        norm_num
  refine ⟨v, hv, huv, fun x₀ => ⟨fun t x => (1 - t) • v x + t • standardField 1 x,
    Continuous.continuousOn ?_, fun t ht x _ => ?_, fun x _ => by simp⟩⟩
  · exact Manifold.continuous_tangent_smul_add_smul (p := fun q : ℝ × Circle × ClosedBall 2 => q.2)
      (hv.1.comp continuous_snd)
      ((isRelativeVectorField_standardField one_ne_zero).1.comp continuous_snd)
      (continuous_const.sub continuous_fst) continuous_fst
  · obtain ⟨a, b, hx, hb, ha, hb'⟩ := key x
    have e : (1 - t) • v x + t • standardField 1 x =
        vec ((1 - t) * a + t * (1 * (1 - ‖x.2.val‖ ^ 2))) (((1 - t) * b + t * 1) • x.2.val) x := by
      rw [hx, standardField, field, smul_vec, smul_vec, ← vec_add, smul_smul, smul_smul, ← add_smul]
    refine ⟨fun h0 => ?_, fun hx' => ?_⟩
    · obtain ⟨h1, h2⟩ := vec_eq_zero_iff.1 (e.symm.trans h0)
      rcases smul_eq_zero.1 h2 with h3 | h3
      · have ht0 : t = 0 := by nlinarith [ht.1, mul_nonneg (sub_nonneg.2 ht.2) hb]
        subst ht0
        exact hv.2.1 x (by simpa using h0)
      · have h4 := ha h3
        rw [h3, norm_zero] at h1
        nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.2) h4.le]
    · have h1 := mem_boundary_iff.1 hx'
      have h2 := hb' h1
      refine (congrArg (IsOutward ((𝓡 1).prod (𝓡∂ 2)) x) e).mpr (isOutward_vec h1 _ ?_)
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, h1]
      nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.2) h2.le]

/-- The structure of the field which runs against the core, or along it, and outwards on the
boundary. -/
def standard (s : ℝ) (hs : s ≠ 0) :
    SmoothEulerStructure ((𝓡 1).prod (𝓡∂ 2)) (Circle × ClosedBall 2) :=
  SmoothEulerStructure.mk (standardField s) (isRelativeVectorField_standardField hs)

/-- The class of the longitudes carries a field that runs against one of them to its twist. -/
theorem homologyAction_longitudeClass {q : ℂ} {ε : ℝ} {hε : 0 < ε} {hq : ‖q‖ + ε ≤ 1}
    (y : ClosedBall 2) {u v : ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x}
    (hu : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) u)
    (hv : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) v) (huv : IsTwist (tube hε hq) u v) :
    HomologyAction (longitudeClass y) (SmoothEulerStructure.mk u hu)
      (SmoothEulerStructure.mk v hv) :=
  .of_isTwist (γ := longitude (disc hε hq 0)) hu hv (fun _ => rfl)
    (longitudeClass_eq (disc hε hq 0) y) huv

/-- **The class of the core** carries the standard field against the core to the one along it. -/
theorem homologyAction_standard (y : ClosedBall 2) :
    HomologyAction (longitudeClass y) (standard (-1) (by norm_num)) (standard 1 one_ne_zero) := by
  obtain ⟨v, hv, huv, h⟩ := exists_isTwist_backField
  have h1 := homologyAction_longitudeClass y isRelativeVectorField_backField hv huv
  have e1 : standard (-1) (by norm_num) =
      SmoothEulerStructure.mk backField isRelativeVectorField_backField :=
    Quotient.sound homologous_backField
  have e2 : SmoothEulerStructure.mk v hv = standard 1 one_ne_zero := Quotient.sound h
  rwa [← e1, e2] at h1

attribute [local instance] SmoothEulerStructure.hasTorusBoundary_solidTorus

theorem conj_standard : (standard (-1) (by norm_num)).conj = standard 1 one_ne_zero :=
  conj_mk_eq_of_isOppositeField _ isOppositeField_standardField

/-- **The distinguished Euler structure of the directed solid torus** has the class of the core,
taken `-1` times, as its Chern class. -/
theorem isEulerChernClass_standard_neg_one
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 2)) (Circle × ClosedBall 2)) (y : ClosedBall 2) :
    IsEulerChernClass o (standard (-1) (by norm_num)) (-longitudeClass y) := by
  refine ⟨⟨inferInstance, by simp⟩, ?_⟩
  rw [conj_standard]
  exact (homologyAction_standard y).symm

/-- Twisting the field against the core along parallels of the core. -/
theorem exists_homologyAction_nsmul (y : ClosedBall 2) (N n : ℕ) (hn : n ≤ N) :
    ∃ (u : ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x)
      (hu : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) u),
      HomologyAction (n • longitudeClass y)
        (SmoothEulerStructure.mk backField isRelativeVectorField_backField)
        (SmoothEulerStructure.mk u hu) ∧
      ∀ x, (∀ j < n, plane.symm x.2.val ∉ ball ((j / (2 * N) : ℝ) : ℂ) (1 / (4 * N))) →
        u x = backField x := by
  induction n with
  | zero => exact ⟨_, isRelativeVectorField_backField, by rw [zero_smul]; exact .zero _,
      fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨u, hu, h1, h2⟩ := ih (by omega)
    have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hn)
    have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
    have hε : (0 : ℝ) < 1 / (4 * N) := by positivity
    have hq : ‖((n / (2 * N) : ℝ) : ℂ)‖ + 1 / (4 * N) ≤ 1 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_add_div _ _ (by positivity)
        (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hmem : ∀ p : ℝ × ℂ, univBall ((n / (2 * N) : ℝ) : ℂ) (1 / (4 * N)) p.2 ∈
        ball ((n / (2 * N) : ℝ) : ℂ) (1 / (4 * N)) := fun p =>
      univBall_target ((n / (2 * N) : ℝ) : ℂ) hε ▸
        (univBall ((n / (2 * N) : ℝ) : ℂ) (1 / (4 * N))).map_source (by simp)
    have hq1 : ‖((n / (2 * N) : ℝ) : ℂ)‖ + 1 / (4 * N) ≤ 1 := hq.trans (by norm_num)
    have hval : ∀ p, plane.symm (tube hε hq1 p).2.val =
        univBall ((n / (2 * N) : ℝ) : ℂ) (1 / (4 * N)) p.2 := fun p => plane.symm_apply_apply _
    obtain ⟨v, hv, huv⟩ := ChargeChern.exists_isTwist (isSolidTorus_tube hε hq1) hu fun p hp => by
      rw [h2 _ fun j hj hmem' => ?_]
      · refine backField_tube _ _ ?_
        rw [← plane.symm.norm_map, hval]
        have := norm_univBall_lt hε hq p.2
        nlinarith [norm_nonneg (univBall ((n / (2 * N) : ℝ) : ℂ) (1 / (4 * N)) p.2)]
      · rw [hval] at hmem'
        have h3 := dist_triangle_left ((n / (2 * N) : ℝ) : ℂ) ((j / (2 * N) : ℝ) : ℂ)
          (univBall ((n / (2 * N) : ℝ) : ℂ) (1 / (4 * N)) p.2)
        have h4 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
        have h5 : (1 : ℝ) / (4 * N) + 1 / (4 * N) ≤ n / (2 * N) - j / (2 * N) := by
          rw [← sub_div, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
        linarith [le_abs_self ((n / (2 * N) : ℝ) - j / (2 * N)), mem_ball.1 (hmem p),
          mem_ball.1 hmem']
    refine ⟨v, hv, ?_, fun x hx => ?_⟩
    · rw [succ_nsmul]
      exact h1.trans (homologyAction_longitudeClass y hu hv huv)
    · rw [huv.2.2 x fun p _ e => ?_, h2 x fun j hj => hx j (by omega)]
      exact hx n (by omega) (e ▸ hval p ▸ hmem p)

/-- **Every odd multiple of the class of the core is a Chern class.** -/
theorem exists_isEulerChernClass_odd
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 2)) (Circle × ClosedBall 2)) (y : ClosedBall 2)
    (k : ℤ) : ∃ σ, IsEulerChernClass o σ ((2 * k + 1) • longitudeClass y) := by
  have key : ∀ n : ℕ, ∃ σ, IsEulerChernClass o σ ((2 * n - 1 : ℤ) • longitudeClass y) := fun n => by
    obtain ⟨u, hu, h, -⟩ := exists_homologyAction_nsmul y n n le_rfl
    have h1 := isEulerChernClass_standard_neg_one o y
    rw [show standard (-1) (by norm_num) = SmoothEulerStructure.mk backField
      isRelativeVectorField_backField from Quotient.sound homologous_backField] at h1
    refine ⟨_, (congrArg (IsEulerChernClass o _) ?_).mp (h1.add_two_smul h)⟩
    rw [sub_zsmul, one_zsmul, mul_zsmul, natCast_zsmul]
    exact add_comm (-longitudeClass y) _
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨σ, hσ⟩ := key (k + 1).toNat
    refine ⟨σ, (congrArg (fun m : ℤ => IsEulerChernClass o σ (m • longitudeClass y)) ?_).mp hσ⟩
    omega
  · obtain ⟨σ, hσ⟩ := key (-k).toNat
    refine ⟨σ.conj, (congrArg (IsEulerChernClass o _) ?_).mp hσ.conj⟩
    rw [← neg_zsmul]
    congr 1
    omega

end Core

end FurtherTheory.SolidTorusModel
