import Canon.Models.Trefoil.S3.Statement
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.Polynomial

noncomputable section

namespace TrefoilComplement.Covering

open TrefoilComplement

/-- The map `(a, t) ↦ (a, (3 a t - t³) / (2 μ))`: it sends a pair of a parameter and a root of the
cubic to the parameters of that cubic. -/
def rootMap (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1, (3 * p.1 * p.2 - p.2 ^ 3) / (2 * (mu : ℂ)))

/-- The constant `2 μ` is not zero as a complex number. -/
theorem two_mu_ne_zero : (2 * (mu : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 mu_pos.ne')

/-- The map sends `(a, t)` to `(a, b)` exactly when `t` is a root of the cubic with parameters
`a` and `b`. -/
theorem rootMap_eq_iff (a b t : ℂ) : rootMap (a, t) = (a, b) ↔ cubic a b t = 0 := by
  simp only [rootMap, Prod.mk.injEq, true_and, cubic]
  rw [div_eq_iff two_mu_ne_zero]
  constructor <;> intro h <;> linear_combination -h

/-- The map is continuous. -/
theorem continuous_rootMap : Continuous rootMap := by
  unfold rootMap; fun_prop

/-- A bound on the image bounds the point: if both coordinates of the image have modulus at most
`R`, the root has modulus at most `1 + 3 R + 2 μ R`. -/
theorem norm_le_of_norm_rootMap_le {R : ℝ} {p : ℂ × ℂ} (h : ‖rootMap p‖ ≤ R) :
    ‖p‖ ≤ R + (1 + 3 * R + 2 * mu * R) := by
  obtain ⟨a, t⟩ := p
  set b := (rootMap (a, t)).2 with hb
  have h' : max ‖(rootMap (a, t)).1‖ ‖(rootMap (a, t)).2‖ ≤ R := by rwa [Prod.norm_def] at h
  have ha : ‖a‖ ≤ R := (le_max_left _ _).trans h'
  have hbR : ‖b‖ ≤ R := (le_max_right _ _).trans h'
  have hR : 0 ≤ R := (norm_nonneg _).trans ha
  have hc : cubic a b t = 0 := (rootMap_eq_iff a b t).1 rfl
  have ht3 : t ^ 3 = 3 * a * t - 2 * mu * b := by unfold cubic at hc; linear_combination hc
  have hmu := mu_pos
  have hn : ‖t‖ ^ 3 ≤ 3 * R * ‖t‖ + 2 * mu * R := by
    have h1 : ‖t‖ ^ 3 = ‖3 * a * t - 2 * mu * b‖ := by rw [← norm_pow, ht3]
    have h2 : ‖3 * a * t - 2 * (mu : ℂ) * b‖ ≤ 3 * ‖a‖ * ‖t‖ + 2 * mu * ‖b‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hmu.le]
    rw [h1]
    refine h2.trans ?_
    have := mul_le_mul_of_nonneg_right ha (norm_nonneg t)
    nlinarith
  have htM : ‖t‖ ≤ 1 + 3 * R + 2 * mu * R := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    set x := ‖t‖
    have hM : 1 ≤ 1 + 3 * R + 2 * mu * R := by nlinarith
    have hx1 : 1 < x := lt_of_le_of_lt hM hlt
    have hx2 : 1 + 3 * R + 2 * mu * R < x ^ 2 := by nlinarith
    have hx3 : x * (1 + 2 * mu * R) < x * (x ^ 2 - 3 * R) := by
      apply mul_lt_mul_of_pos_left _ (by linarith); linarith
    have hμR : 0 ≤ mu * R := mul_nonneg hmu.le hR
    nlinarith [mul_nonneg hμR (by linarith : (0 : ℝ) ≤ x - 1)]
  rw [Prod.norm_def, max_le_iff]
  constructor
  · nlinarith
  · linarith

/-- The map is proper: the preimage of a compact set is compact. -/
theorem isProperMap_rootMap : IsProperMap rootMap := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_rootMap, fun K hK => ?_⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage continuous_rootMap) ?_
  exact isBounded_iff_forall_norm_le.2 ⟨_, fun p hp => norm_le_of_norm_rootMap_le (hC _ hp)⟩

/-- The map is closed. -/
theorem isClosedMap_rootMap : IsClosedMap rootMap :=
  isProperMap_rootMap.isClosedMap

/-- Every fibre of the map is finite: it is a parameter paired with the roots of a cubic. -/
theorem finite_rootMap_fibre (q : ℂ × ℂ) : (rootMap ⁻¹' {q}).Finite := by
  obtain ⟨a, b⟩ := q
  set P : Polynomial ℂ :=
    Polynomial.X ^ 3 - Polynomial.C (3 * a) * Polynomial.X + Polynomial.C (2 * mu * b) with hP
  have hP0 : P ≠ 0 := by
    intro h
    have := congrArg (Polynomial.coeff · 3) h
    simp [hP] at this
  refine ((Polynomial.finite_setOfPred_isRoot hP0).image fun t => (a, t)).subset ?_
  rintro ⟨a', t⟩ hp
  have h1 : rootMap (a', t) = (a, b) := hp
  have ha : a' = a := congrArg Prod.fst h1
  subst ha
  refine ⟨t, ?_, rfl⟩
  have := (rootMap_eq_iff a' b t).1 h1
  show P.IsRoot t
  simp only [Polynomial.IsRoot, hP, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  unfold cubic at this
  linear_combination this

/-- The derivative of the map at `(a, t)`: `(u, v) ↦ (u, (3 t u + 3 (a - t²) v) / (2 μ))`. -/
def derivMap (a t : ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    ((3 * t / (2 * mu)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
      (3 * (a - t ^ 2) / (2 * mu)) • ContinuousLinearMap.snd ℂ ℂ ℂ)

/-- The map has the strict derivative `derivMap` at every point. -/
theorem hasStrictFDerivAt_rootMap (p : ℂ × ℂ) :
    HasStrictFDerivAt rootMap (derivMap p.1 p.2) p := by
  have h1 : HasStrictFDerivAt (fun q : ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p :=
    hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) p :=
    hasStrictFDerivAt_snd
  have h3 := ((((h1.const_mul (3 : ℂ)).mul h2).sub (h2.pow 3)).mul_const
    ((2 * (mu : ℂ))⁻¹))
  have h4 := h1.prodMk h3
  have e : rootMap = fun x : ℂ × ℂ =>
      (x.1, (((fun y : ℂ × ℂ => 3 * y.1) * fun q : ℂ × ℂ => q.2) -
        fun x : ℂ × ℂ => x.2 ^ 3) x *
        (2 * (mu : ℂ))⁻¹) := by
    funext q
    simp [rootMap, div_eq_mul_inv]
  rw [e]
  refine h4.congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
  obtain ⟨u, v⟩ := q
  have := two_mu_ne_zero
  simp [derivMap]
  field_simp
  ring

/-- Where `a ≠ t²` the derivative is invertible: its inverse is written out. -/
def derivEquiv (a t : ℂ) (h : a - t ^ 2 ≠ 0) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  ContinuousLinearEquiv.equivOfInverse (derivMap a t)
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod ((2 * mu / (3 * (a - t ^ 2))) •
      (ContinuousLinearMap.snd ℂ ℂ ℂ - (3 * t / (2 * mu)) • ContinuousLinearMap.fst ℂ ℂ ℂ)))
    (by
      rintro ⟨u, v⟩
      have hmu : (mu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 mu_pos.ne'
      simp [derivMap]
      field_simp)
    (by
      rintro ⟨u, v⟩
      have hmu : (mu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 mu_pos.ne'
      simp [derivMap]
      field_simp
      ring)

/-- Over `D` the map is a local homeomorphism, by the inverse function theorem: a point over `D`
has `a ≠ t²`, since a double root forces `a³ = k b²`. -/
theorem isLocalHomeomorphOn_rootMap : IsLocalHomeomorphOn rootMap (rootMap ⁻¹' D) := by
  intro p hp
  have hne : p.1 - p.2 ^ 2 ≠ 0 := by
    intro h0
    exact hp (eq_of_double_root ((rootMap_eq_iff p.1 (rootMap p).2 p.2).1 rfl)
      (by change _ = p.1; linear_combination -h0))
  have hf : HasStrictFDerivAt rootMap (derivEquiv p.1 p.2 hne : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) p :=
    hasStrictFDerivAt_rootMap p
  exact ⟨_, hf.mem_toOpenPartialHomeomorph_source, hf.toOpenPartialHomeomorph_coe.symm⟩

/-- The map is a covering map over `D`. -/
theorem isCoveringMapOn_rootMap : IsCoveringMapOn rootMap D :=
  isClosedMap_rootMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun q _ => finite_rootMap_fibre q)
    isLocalHomeomorphOn_rootMap

/-- A point of the root set is sent by the map to its point of `D`. -/
theorem rootMap_of_mem (z : ↥E) : rootMap (z.1.1.1.1, z.1.2) = z.1.1.1 :=
  (rootMap_eq_iff _ _ _).2 z.2

/-- A point `((a, b), t)` of the root set gives the point `(a, t)` over `D`. -/
theorem mem_preimage_of_mem (z : ↥E) : (z.1.1.1.1, z.1.2) ∈ rootMap ⁻¹' D := by
  show rootMap _ ∈ D
  rw [rootMap_of_mem]
  exact z.1.1.2

/-- A point `(a, t)` over `D` gives the point `((a, b), t)` of the root set, `(a, b)` its image. -/
theorem mem_E_of_mem (w : ↥(rootMap ⁻¹' D)) :
    ((⟨rootMap w.1, w.2⟩ : ↥D), w.1.2) ∈ E :=
  (rootMap_eq_iff w.1.1 (rootMap w.1).2 w.1.2).1 rfl

/-- The root set is homeomorphic to the part of `ℂ²` over `D`, by `((a, b), t) ↦ (a, t)`. -/
def rootSetHomeomorph : ↥E ≃ₜ ↥(rootMap ⁻¹' D) where
  toFun z := ⟨(z.1.1.1.1, z.1.2), mem_preimage_of_mem z⟩
  invFun w := ⟨(⟨rootMap w.1, w.2⟩, w.1.2), mem_E_of_mem w⟩
  left_inv z := Subtype.ext (Prod.ext (Subtype.ext (rootMap_of_mem z)) rfl)
  right_inv w := rfl
  continuous_toFun :=
    (by fun_prop : Continuous fun z : ↥E => (z.1.1.1.1, z.1.2)).subtype_mk mem_preimage_of_mem
  continuous_invFun :=
    ((((continuous_rootMap.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk mem_E_of_mem)

/-- The projection of the root set onto `D` is the restricted map read through the
homeomorphism. -/
theorem rootCover_eq_comp :
    rootCover = D.restrictPreimage rootMap ∘ rootSetHomeomorph := by
  funext z
  exact Subtype.ext (rootMap_of_mem z).symm

/-- The projection of the roots of the cubic onto `D` is a covering map. -/
theorem isCoveringMap_rootCover : owed_isCoveringMap_rootCover := by
  show IsCoveringMap rootCover
  rw [rootCover_eq_comp]
  exact (isCoveringMapOn_rootMap.isCoveringMap_restrictPreimage D).comp_homeomorph _

end TrefoilComplement.Covering
