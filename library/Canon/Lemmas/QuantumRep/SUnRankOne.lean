/-
The connection of the Verlinde bundle for the group SU(1).
-/
import Canon.Lemmas.QuantumRep.SUnRankOne.Moduli
import Canon.QuantumRep.SUn.Representation

/-!
# The Verlinde bundle for `n = 1`

For `n = 1` a section of the `k`-th power of the line bundle is determined by its value at one
point and the zero operators induce the connection of the projectivised bundle.

## Main definitions

* `QuantumRep.SUn.RankOne.zeroOperator`: the zero operators.
-/

noncomputable section

namespace QuantumRep.SUn.RankOne

open FlatConnection Matrix
open scoped Manifold ContDiff MatrixGroups

attribute [local instance] finrank_real_complex_fact'

variable {g : ℕ} {d : ZMod 1}

variable (Q : QuantumModuli g 1 d) {k : ℕ+}

/-- The covariant derivative of a holomorphic section vanishes, there being no directions in the
moduli space. -/
theorem cov_eq_zero {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
    {f : {p : Q.Total // Q.proj p ∈ irreducibleModuli g 1 d} → ℂ}
    {p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g 1 d}}
    (hf : Q.IsHolomorphicAt h hh k f p) (v : EuclideanSpace ℝ (Fin (moduliDim g 1 + 1))) :
    Q.cov k f p v = 0 := by
  have := subsingleton_tangent g
  have e : Q.cov k f p v = Complex.I * Q.cov k f p v := hf v v (Subsingleton.elim _ _)
  have e' : (1 - Complex.I) * Q.cov k f p v = 0 := by rw [sub_mul, one_mul, ← e, sub_self]
  refine (mul_eq_zero.1 e').resolve_left fun h0 => ?_
  simpa using congrArg Complex.re h0

/-- A holomorphic section at one point of Teichmüller space is one at every other. -/
theorem mem_verlindeFibre_of_mem {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} (hh' : IsTeichmullerPoint h')
    {f : {p : Q.Total // Q.proj p ∈ irreducibleModuli g 1 d} → ℂ}
    (hf : f ∈ Q.verlindeFibre k h hh) : f ∈ Q.verlindeFibre k h' hh' :=
  ⟨hf.1, fun p v w _ => by
    change Q.cov k f p w = Complex.I * Q.cov k f p v
    rw [cov_eq_zero Q (hf.2.1 p) w, cov_eq_zero Q (hf.2.1 p) v, mul_zero], hf.2.2⟩

/-- Two sections that are not zero are proportional: the bundle is one orbit of the circle. -/
theorem exists_eq_smul {f f' : {p : Q.Total // Q.proj p ∈ irreducibleModuli g 1 d} → ℂ}
    (hf : f ∈ Q.smoothSections k) (hf' : f' ∈ Q.smoothSections k) (hne : f ≠ 0) (hne' : f' ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ f' = a • f := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
  have key : ∀ q, f' q * f p = f' p * f q := fun q => by
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff p.1 q.1).1 (Subsingleton.elim _ _)
    have hc0 : (c : ℂ) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero c)
    have e := hf.2 c p q hc
    have e' := hf'.2 c p q hc
    apply mul_right_cancel₀ hc0
    linear_combination f p * e' - f' p * e
  have h' : f' = (f' p / f p) • f := funext fun q => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hp, key q]
  exact ⟨_, fun h0 => hne' (by rw [h', h0, zero_smul]), h'⟩

/-- The zero operators. -/
def zeroOperator : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g 1 d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g 1 d} → ℂ) :=
  fun _ _ => 0

/-- The covariant derivative of the zero section vanishes. -/
theorem cov_zero (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g 1 d})
    (v : EuclideanSpace ℝ (Fin (moduliDim g 1 + 1))) : Q.cov k 0 p v = 0 := by
  have h := Q.cov_smul k (contMDiff_const (c := (0 : ℂ))) 0 p v
  rwa [zero_mul, zero_smul] at h

/-- Hitchin's formula is not asked for in rank one. -/
theorem not_hasSmoothModuli (g : ℕ) (d : ZMod 1) : ¬ HasSmoothModuli g 1 d := by
  rintro (⟨h, -⟩ | ⟨-, h, -⟩) <;> omega

/-- The zero operators are those of Hitchin's connection. -/
theorem isProjectiveHitchinConnection_zero (k : ℕ+) :
    Q.IsProjectiveHitchinConnection k (zeroOperator Q) where
  mem_smoothSections _ _ _ _ _ := zero_mem _
  congr_marking _ _ _ _ _ _ _ _ := rfl
  linear_velocity _ _ _ _ _ _ _ _ _ _ _ _ _ _ := by simp [zeroOperator]
  smooth_velocity _ _ _ _ _ _ := contMDiff_const
  order_le_two _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  dbar_eq c hc t s hs p w w' w'' _ _ := by
    simp only [zeroOperator, LinearMap.zero_apply, cov_zero, cov_eq_zero Q (hs.2.1 p)]
    ring
  continuous_extension _ _ _ _ _ := ⟨0, continuous_const, fun _ => rfl⟩
  covDeriv_eq h := (not_hasSmoothModuli g d h).elim
  formula h := (not_hasSmoothModuli g d h).elim
  solvesLocally _ c hc t s _ U _ hhol p hp w w' w'' _ _ := by
    simp only [zeroOperator, LinearMap.zero_apply, cov_zero, cov_eq_zero Q (hhol p hp)]
    ring
  hasSymbol _ c hc t := by
    refine ⟨fun _ _ _ _ _ _ _ _ p _ _ _ => rfl, fun s _ f _ p X _ _ => ?_⟩
    have := subsingleton_tangent g
    have hz : ∀ Y, Q.curvatureForm (Q.projIrr p) 0 Y = 0 := fun Y => by
      let := Q.charted
      have e : Q.symplecticForm (Q.projIrr p) 0 = 0 := map_zero _
      change 2 * Real.pi * Q.symplecticForm (Q.projIrr p) 0 Y = 0
      rw [e]
      exact mul_zero _
    simp only [zeroOperator, LinearMap.zero_apply, Pi.zero_apply, hitchinSymbolValue,
      hitchinTensorValue]
    rw [Subsingleton.elim (Q.complexStructureVariation c hc t (Q.projIrr p) X) 0, hz, hz]
    simp
  isTwistInvariant _ _ _ _ _ _ _ _ := by funext q; simp [zeroOperator]

/-- Constant families are covariantly constant. -/
theorem hasFlatSections_zero (k : ℕ+) :
    Q.HasFlatSections k (zeroOperator Q)
      (isProjectiveHitchinConnection_zero Q k).toIsHitchinOperator :=
  fun _ _ s hs hne => ⟨fun _ => s, ⟨fun _ hh => ⟨mem_verlindeFibre_of_mem Q hh hs, hne⟩,
    fun _ _ _ _ _ => ⟨1, (one_smul _ _).symm⟩, fun c _ t => ⟨0, fun p => by
      simpa [zeroOperator] using hasDerivAt_const t (s p)⟩⟩, rfl⟩

/-- The identity of the bundle lifts every automorphism. -/
def identityLift (α : SurfaceGroupExtension.centreAut g) :
    Q.BundleLift fun m m' => m' = α • m where
  toHomeomorph := Homeomorph.refl _
  map_smul _ _ := rfl
  rel_proj _ := Subsingleton.elim _ _
  restrict := Equiv.refl _
  restrict_apply _ := rfl
  contMDiff_restrict := contMDiff_id
  contMDiff_restrict_symm := contMDiff_id
  map_θ p v := by
    rw [Equiv.coe_refl, mfderiv_id]
    rfl

/-- The unit section is a holomorphic section of the first level. -/
theorem conjCoordinate_mem_verlindeFibre (h : SurfaceGroupExtension 2 →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) :
    (fun r : overIrreducible => (starRingEnd ℂ) (coordinate r)) ∈
      quantumModuli.verlindeFibre 1 h hh := by
  refine ⟨⟨Complex.conjCLE.toContinuousLinearMap.contMDiff.comp contMDiff_coordinate,
    fun c r r' e => ?_⟩, fun r v w _ => ?_, fun z : Circle => (starRingEnd ℂ) (z : ℂ),
    Complex.continuous_conj.comp continuous_subtype_val, fun _ => rfl⟩
  · have e' : coordinate r' = c * coordinate r := (congrArg Subtype.val e).symm
    show (starRingEnd ℂ) (coordinate r') * (c : ℂ) ^ 1 = (starRingEnd ℂ) (coordinate r)
    rw [e', map_mul, pow_one, mul_right_comm, ← Complex.normSq_eq_conj_mul_self,
      Circle.normSq_coe, Complex.ofReal_one, one_mul]
  · show covDeriv (𝓡 1) angle 1 (fun r => (starRingEnd ℂ) (coordinate r)) r w =
      Complex.I * covDeriv (𝓡 1) angle 1 (fun r => (starRingEnd ℂ) (coordinate r)) r v
    exact (covDeriv_conjCoordinate r w).trans
      ((mul_zero Complex.I).symm.trans (congrArg _ (covDeriv_conjCoordinate r v).symm))

end QuantumRep.SUn.RankOne

end
