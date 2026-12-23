import Canon.Analysis.VonNeumannAlgebra.Factor
import Canon.Lemmas.VonNeumann.Bicommutant
import Canon.Lemmas.VonNeumann.Reduction
import Canon.Lemmas.VonNeumann.CornerIdeal
import Canon.Lemmas.VonNeumann.FactorTypes

/-!
# A factor with a minimal projection is of type I

Let `f` be a minimal projection of a factor `R` on `H`. The corner `f R f` is the scalars, so
for a unit vector `ζ` in the range of `f` the restriction of `R` to the closure `K` of `R ζ` is
irreducible, and by reduction every bounded operator on `K` is the restriction of a unique
element of `R`: the factor is of type I.

## Main results

* `VonNeumannAlgebra.exists_smul_eq_of_minimalProjection`: the corner of a minimal projection.
* `VonNeumannAlgebra.IsFactorB.isTypeI_of_minimalProjection`: the factor is of type I.
-/

open scoped InnerProductSpace ComplexOrder

universe u

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A self-adjoint element of the corner of a minimal projection is a real multiple of it. -/
private theorem exists_smul_eq_of_selfAdjoint (R : VonNeumannAlgebra H) {f a : H →L[ℂ] H}
    (hf : IsStarProjection f) (hfR : f ∈ R)
    (hmin : ∀ g ∈ R, IsStarProjection g → f * g = g → g = 0 ∨ g = f)
    (ha : a ∈ R) (hsa : IsSelfAdjoint a) (hfa : f * a = a) (haf : a * f = a) :
    ∃ t : ℝ, a = t • f := by
  by_cases hf0 : f = 0
  · exact ⟨0, by rw [zero_smul, ← hfa, hf0, zero_mul]⟩
  obtain ⟨η₀, hη₀⟩ : ∃ η, f η ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf0 (ContinuousLinearMap.ext hc)
  set ζ : H := f η₀ with hζ
  have hfζ : f ζ = ζ := congrArg (fun S : H →L[ℂ] H => S η₀) hf.isIdempotentElem.eq
  have hζpos : 0 < ‖ζ‖ ^ 2 := by
    have : ζ ≠ 0 := hη₀
    positivity
  set t : ℝ := a.reApplyInnerSelf ζ / ‖ζ‖ ^ 2 with ht
  have hζf : f.reApplyInnerSelf ζ = ‖ζ‖ ^ 2 := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, hfζ, inner_self_eq_norm_sq]
  have hmono : ∀ {b c : H →L[ℂ] H}, b ≤ c → ∀ v, b.reApplyInnerSelf v ≤ c.reApplyInnerSelf v := by
    intro b c hbc v
    have := ((ContinuousLinearMap.le_def b c).mp hbc).re_inner_nonneg_left v
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply]
    rw [sub_apply, inner_sub_left, map_sub] at this
    linarith
  have hsmul : ∀ (r : ℝ) (v : H),
      (r • f).reApplyInnerSelf v = r * f.reApplyInnerSelf v := by
    intro r v
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left]
    simp
  have hdich : ∀ r : ℝ, r • f ≤ a ∨ a ≤ r • f := by
    intro r
    rcases exists_isStarProjection_le_mul_mul_le R ha hsa hf hfR (hfa.trans haf.symm) r with
      h | ⟨q, hq, hqp, hq0, hfq, hqa⟩
    · left
      rwa [hfa, haf] at h
    · right
      rcases hmin q hq hqp hfq with h0 | h1
      · exact absurd h0 hq0
      · subst h1
        rwa [hfa, haf] at hqa
  have hlow : ∀ r < t, r • f ≤ a := by
    intro r hr
    refine (hdich r).resolve_right fun h => ?_
    have := hmono h ζ
    rw [hsmul, hζf] at this
    have h' : t ≤ r := (div_le_iff₀ hζpos).mpr this
    linarith
  have hupp : ∀ r, t < r → a ≤ r • f := by
    intro r hr
    refine (hdich r).resolve_left fun h => ?_
    have := hmono h ζ
    rw [hsmul, hζf] at this
    have h' : r ≤ t := (le_div_iff₀ hζpos).mpr this
    linarith
  have hform : ∀ v, a.reApplyInnerSelf v = (t • f).reApplyInnerSelf v := by
    intro v
    rw [hsmul]
    refine le_antisymm ?_ ?_
    · have hc : Filter.Tendsto (fun r => r * f.reApplyInnerSelf v)
          (nhdsWithin t (Set.Ioi t)) (nhds (t * f.reApplyInnerSelf v)) :=
        ((continuous_mul_const _).tendsto t).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hc ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have := hmono (hupp r hr) v
      rwa [hsmul] at this
    · have hc : Filter.Tendsto (fun r => r * f.reApplyInnerSelf v)
          (nhdsWithin t (Set.Iio t)) (nhds (t * f.reApplyInnerSelf v)) :=
        ((continuous_mul_const _).tendsto t).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hc ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have := hmono (hlow r hr) v
      rwa [hsmul] at this
  have hsf : IsSelfAdjoint (t • f) := IsSelfAdjoint.smul (IsSelfAdjoint.all t) hf.isSelfAdjoint
  refine ⟨t, le_antisymm ?_ ?_⟩ <;>
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  · refine ⟨hsf.sub hsa, fun v => ?_⟩
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply,
      inner_sub_left, map_sub] at hform ⊢
    rw [hform v]; simp
  · refine ⟨hsa.sub hsf, fun v => ?_⟩
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply,
      inner_sub_left, map_sub] at hform ⊢
    rw [hform v]; simp

/-- The corner of a minimal projection consists of its scalar multiples. -/
theorem exists_smul_eq_of_minimalProjection (R : VonNeumannAlgebra H) {f a : H →L[ℂ] H}
    (hf : IsStarProjection f) (hfR : f ∈ R)
    (hmin : ∀ g ∈ R, IsStarProjection g → f * g = g → g = 0 ∨ g = f)
    (ha : a ∈ R) : ∃ c : ℂ, f * a * f = c • f := by
  have hff : f * f = f := hf.isIdempotentElem.eq
  set b := f * a * f with hb
  have hbR : b ∈ R := mul_mem (mul_mem hfR ha) hfR
  have hfb : f * b = b := by rw [hb, ← mul_assoc, ← mul_assoc, hff]
  have hbf : b * f = b := by rw [hb, mul_assoc, hff]
  have hfb' : f * star b = star b := by
    have := congrArg star hbf
    rwa [star_mul, hf.isSelfAdjoint.star_eq] at this
  have hbf' : star b * f = star b := by
    have := congrArg star hfb
    rwa [star_mul, hf.isSelfAdjoint.star_eq] at this
  have hsb : star b ∈ R := star_mem hbR
  obtain ⟨t₁, h₁⟩ := exists_smul_eq_of_selfAdjoint R hf hfR hmin (add_mem hbR hsb)
    (isSelfAdjoint_iff.mpr (by rw [star_add, star_star, add_comm]))
    (by rw [mul_add, hfb, hfb']) (by rw [add_mul, hbf, hbf'])
  obtain ⟨t₂, h₂⟩ := exists_smul_eq_of_selfAdjoint R hf hfR hmin
    (R.smul_mem Complex.I (sub_mem hbR hsb))
    (isSelfAdjoint_iff.mpr (by rw [star_smul, star_sub, star_star, Complex.star_def,
      Complex.conj_I, neg_smul, ← smul_neg, neg_sub]))
    (by rw [mul_smul_comm, mul_sub, hfb, hfb']) (by rw [smul_mul_assoc, sub_mul, hbf, hbf'])
  refine ⟨(1 / 2 : ℂ) * ((t₁ : ℂ) - Complex.I * (t₂ : ℂ)), ?_⟩
  rw [mul_smul, sub_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, ← h₁, ← h₂, smul_smul,
    Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_add_sub_cancel, ← two_smul ℂ b, smul_smul]
  norm_num

variable {R : VonNeumannAlgebra H} {ζ : H}

/-- The closure of `R ζ` is invariant under `R`. -/
theorem apply_mem_orbitClosure {r : H →L[ℂ] H} (hr : r ∈ R) {v : H}
    (hv : v ∈ Bicommutant.orbitClosure R.toStarSubalgebra ζ) :
    r v ∈ Bicommutant.orbitClosure R.toStarSubalgebra ζ :=
  Bicommutant.map_mem_orbitClosure _ _ hr hv

variable (R ζ) in
/-- The closure of `R ζ` is complete. -/
instance : CompleteSpace (Bicommutant.orbitClosure R.toStarSubalgebra ζ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

variable (R ζ) in
/-- The restriction of the elements of `R` to the closure of `R ζ`, as a homomorphism of
`*`-algebras. -/
noncomputable def orbitRep : R.toStarSubalgebra →⋆ₐ[ℂ]
    (Bicommutant.orbitClosure R.toStarSubalgebra ζ →L[ℂ]
      Bicommutant.orbitClosure R.toStarSubalgebra ζ) where
  toFun r := ((r : H →L[ℂ] H).comp (Bicommutant.orbitClosure R.toStarSubalgebra ζ).subtypeL).codRestrict
    _ fun v => apply_mem_orbitClosure r.2 v.2
  map_one' := by ext v; rfl
  map_mul' _ _ := by ext v; rfl
  map_zero' := by ext v; rfl
  map_add' _ _ := by ext v; rfl
  commutes' _ := by ext v; rfl
  map_star' r := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro v w
    rw [Submodule.coe_inner, Submodule.coe_inner]
    exact ContinuousLinearMap.adjoint_inner_left (r : H →L[ℂ] H) (w : H) (v : H)

/-- The restriction acts as the operator itself. -/
@[simp] theorem coe_orbitRep_apply (r : R.toStarSubalgebra)
    (v : Bicommutant.orbitClosure R.toStarSubalgebra ζ) :
    ((orbitRep R ζ r v : Bicommutant.orbitClosure R.toStarSubalgebra ζ) : H) =
      (r : H →L[ℂ] H) v := rfl

/-- The restriction of a factor to the closure of the orbit of a nonzero vector is injective. -/
theorem IsFactorB.orbitRep_injective (hR : R.IsFactorB) (hζ : ζ ≠ 0) :
    Function.Injective (orbitRep R ζ) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  set P := (Bicommutant.orbitClosure R.toStarSubalgebra ζ).starProjection with hP
  have hPR : P ∈ R.commutant := VonNeumannAlgebra.mem_commutant_iff.mpr fun y hy =>
    Bicommutant.starProjection_orbitClosure_mem_centralizer R.toStarSubalgebra ζ y hy
  have hP0 : P ≠ 0 := by
    intro h
    apply hζ
    have := Submodule.starProjection_eq_self_iff.mpr
      (Bicommutant.self_mem_orbitClosure R.toStarSubalgebra ζ)
    rw [← this, ← hP, h]
    rfl
  have hdense := hR.topologicalClosure_span_commutant_apply_eq_top hPR hP0
  apply Subtype.ext
  refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr hdense) ?_
  rintro _ ⟨y, hy, η, rfl⟩
  have h1 : (r : H →L[ℂ] H) * y = y * (r : H →L[ℂ] H) :=
    VonNeumannAlgebra.mem_commutant_iff.mp hy _ r.2
  have h2 : (r : H →L[ℂ] H) (P η) = 0 := by
    have := congrArg (fun S : Bicommutant.orbitClosure R.toStarSubalgebra ζ →L[ℂ] _ =>
      ((S ⟨P η, Submodule.starProjection_apply_mem _ η⟩ : Bicommutant.orbitClosure R.toStarSubalgebra ζ) : H)) hr
    simpa using this
  have h3 := congrArg (fun S : H →L[ℂ] H => S (P η)) h1
  simp only [mul_apply_eq_comp] at h3
  simp [h3, h2]

/-- An operator on the orbit closure of a vector in the range of a minimal projection that
commutes with the restriction of `R` is a scalar. -/
theorem exists_smul_one_of_commute_orbitRep {f : H →L[ℂ] H} (hf : IsStarProjection f)
    (hfR : f ∈ R) (hmin : ∀ g ∈ R, IsStarProjection g → f * g = g → g = 0 ∨ g = f)
    (hfζ : f ζ = ζ)
    {T : Bicommutant.orbitClosure R.toStarSubalgebra ζ →L[ℂ]
      Bicommutant.orbitClosure R.toStarSubalgebra ζ}
    (hT : ∀ r : R.toStarSubalgebra, T * orbitRep R ζ r = orbitRep R ζ r * T) :
    ∃ c : ℂ, T = c • 1 := by
  let ζK : (Bicommutant.orbitClosure R.toStarSubalgebra ζ) := ⟨ζ, Bicommutant.self_mem_orbitClosure _ ζ⟩
  have hfK : ∀ v ∈ (Bicommutant.orbitClosure R.toStarSubalgebra ζ), f v ∈ Submodule.span ℂ {ζ} := by
    intro v hv
    have hcl : IsClosed {v : H | f v ∈ Submodule.span ℂ {ζ}} :=
      (Submodule.closed_of_finiteDimensional _).preimage f.continuous
    refine closure_minimal ?_ hcl (hv : v ∈ closure _)
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨c, hc⟩ := exists_smul_eq_of_minimalProjection R hf hfR hmin
      (show r ∈ R from hr)
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    have := congrArg (fun S : H →L[ℂ] H => S ζ) hc
    simp only [mul_apply_eq_comp, smul_apply, hfζ] at this
    exact this.symm
  have h1 : f ((T ζK : (Bicommutant.orbitClosure R.toStarSubalgebra ζ)) : H) = ((T ζK : (Bicommutant.orbitClosure R.toStarSubalgebra ζ)) : H) := by
    have := congrArg (fun S : (Bicommutant.orbitClosure R.toStarSubalgebra ζ) →L[ℂ] (Bicommutant.orbitClosure R.toStarSubalgebra ζ) => ((S ζK : (Bicommutant.orbitClosure R.toStarSubalgebra ζ)) : H)) (hT ⟨f, hfR⟩)
    simp only [mul_apply_eq_comp] at this
    have h2 : orbitRep R ζ ⟨f, hfR⟩ ζK = ζK := Subtype.ext hfζ
    rw [h2] at this
    exact this.symm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hfK _ (T ζK).2)
  refine ⟨c, ?_⟩
  have hset : ∀ r : R.toStarSubalgebra, T (orbitRep R ζ r ζK) = c • orbitRep R ζ r ζK := by
    intro r
    have := congrArg (fun S : (Bicommutant.orbitClosure R.toStarSubalgebra ζ) →L[ℂ] (Bicommutant.orbitClosure R.toStarSubalgebra ζ) => S ζK) (hT r)
    simp only [mul_apply_eq_comp] at this
    rw [this, show T ζK = c • ζK from Subtype.ext (by rw [← h1, ← hc]; rfl), map_smul]
  have hdense : Dense (Set.range fun r : R.toStarSubalgebra => orbitRep R ζ r ζK) := by
    rw [Subtype.dense_iff]
    intro v hv
    refine closure_mono ?_ (hv : v ∈ closure _)
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨_, ⟨⟨r, hr⟩, rfl⟩, rfl⟩
  refine ContinuousLinearMap.ext fun v => ?_
  have := Continuous.ext_on hdense T.continuous (c • (1 : (Bicommutant.orbitClosure R.toStarSubalgebra ζ) →L[ℂ] (Bicommutant.orbitClosure R.toStarSubalgebra ζ))).continuous
    (by rintro _ ⟨r, rfl⟩; simpa using hset r)
  exact congrFun this v

/-- **A factor with a minimal projection acts on an orbit closure as all bounded operators.** For
a nonzero vector `ζ` in the range of a minimal projection the restriction to the closure `K` of
`R ζ` is an isomorphism of `R` with the algebra of bounded operators on `K`. -/
theorem IsFactorB.orbitRep_bijective (hR : R.IsFactorB) {f : H →L[ℂ] H}
    (hf : IsStarProjection f) (hfR : f ∈ R)
    (hmin : ∀ g ∈ R, IsStarProjection g → f * g = g → g = 0 ∨ g = f)
    (hfζ : f ζ = ζ) (hζ : ζ ≠ 0) : Function.Bijective (orbitRep R ζ) := by
  refine ⟨hR.orbitRep_injective hζ, fun T => ?_⟩
  set P := (Bicommutant.orbitClosure R.toStarSubalgebra ζ).starProjection with hP
  have hPR : P ∈ R.commutant := VonNeumannAlgebra.mem_commutant_iff.mpr fun y hy =>
    Bicommutant.starProjection_orbitClosure_mem_centralizer R.toStarSubalgebra ζ y hy
  have hP0 : P ≠ 0 := by
    intro h
    apply hζ
    have := Submodule.starProjection_eq_self_iff.mpr
      (Bicommutant.self_mem_orbitClosure R.toStarSubalgebra ζ)
    rw [← this, ← hP, h]
    rfl
  set w : H →L[ℂ] H := (Bicommutant.orbitClosure R.toStarSubalgebra ζ).subtypeL.comp (T.comp (Bicommutant.orbitClosure R.toStarSubalgebra ζ).orthogonalProjectionOnto) with hw
  have hPw : P * w = w := by
    ext v
    exact Submodule.starProjection_eq_self_iff.mpr (T _).2
  have hwP : w * P = w := by
    ext v
    simp only [mul_apply_eq_comp, hw, ContinuousLinearMap.comp_apply]
    congr 2
    exact (Bicommutant.orbitClosure R.toStarSubalgebra ζ).orthogonalProjectionOnto_mem_subspace_eq_self _
  have hscalar : ∀ x' ∈ R.commutant, ∃ c : ℂ, P * x' * P = c • P := by
    intro x' hx'
    set S : (Bicommutant.orbitClosure R.toStarSubalgebra ζ) →L[ℂ] (Bicommutant.orbitClosure R.toStarSubalgebra ζ) := (Bicommutant.orbitClosure R.toStarSubalgebra ζ).orthogonalProjectionOnto.comp (x'.comp (Bicommutant.orbitClosure R.toStarSubalgebra ζ).subtypeL) with hS
    have hcoe : ∀ v : (Bicommutant.orbitClosure R.toStarSubalgebra ζ), ((S v : (Bicommutant.orbitClosure R.toStarSubalgebra ζ)) : H) = P (x' v) := fun v => rfl
    obtain ⟨c, hc⟩ := exists_smul_one_of_commute_orbitRep hf hfR hmin hfζ (T := S) (fun r => by
      refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
      simp only [mul_apply_eq_comp, hcoe, coe_orbitRep_apply]
      have h1 := congrArg (fun U : H →L[ℂ] H => U (v : H))
        (VonNeumannAlgebra.mem_commutant_iff.mp hx' _ r.2)
      have h2 := congrArg (fun U : H →L[ℂ] H => U (x' (v : H)))
        (VonNeumannAlgebra.mem_commutant_iff.mp hPR _ r.2)
      simp only [mul_apply_eq_comp] at h1 h2
      rw [h2, h1])
    refine ⟨c, ContinuousLinearMap.ext fun η => ?_⟩
    have := congrArg (fun U : (Bicommutant.orbitClosure R.toStarSubalgebra ζ) →L[ℂ] (Bicommutant.orbitClosure R.toStarSubalgebra ζ) => ((U ((Bicommutant.orbitClosure R.toStarSubalgebra ζ).orthogonalProjectionOnto η) : (Bicommutant.orbitClosure R.toStarSubalgebra ζ)) : H)) hc
    simpa [hcoe] using this
  obtain ⟨a, ha, haP⟩ := hR.exists_mem_mul_eq_of_commute_compression
    (isStarProjection_starProjection) hPR hP0 hPw hwP (fun x' hx' => by
      obtain ⟨c, hc⟩ := hscalar x' hx'
      rw [hc, mul_smul_comm, smul_mul_assoc, hwP, hPw])
  refine ⟨⟨a, ha⟩, ContinuousLinearMap.ext fun v => Subtype.ext ?_⟩
  have h1 : P (v : H) = v := Submodule.starProjection_eq_self_iff.mpr v.2
  have := congrArg (fun U : H →L[ℂ] H => U (v : H)) haP
  simp only [mul_apply_eq_comp] at this
  rw [h1] at this
  simp only [hw, ContinuousLinearMap.comp_apply] at this
  change a (v : H) = _
  rw [this, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rfl

/-- **A factor with a minimal projection is of type I.** -/
theorem IsFactorB.isTypeI_of_minimalProjection (hR : R.IsFactorB) {f : H →L[ℂ] H}
    (hf : IsStarProjection f) (hfR : f ∈ R) (hf0 : f ≠ 0)
    (hmin : ∀ g ∈ R, IsStarProjection g → f * g = g → g = 0 ∨ g = f) : R.IsTypeI := by
  obtain ⟨η, hη⟩ : ∃ η, f η ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf0 (ContinuousLinearMap.ext hc)
  refine ⟨isFactor_iff_isFactorB.mpr hR, Bicommutant.orbitClosure R.toStarSubalgebra (f η),
    inferInstance, inferInstance, inferInstance, ⟨StarAlgEquiv.ofBijective (orbitRep R (f η))
      (hR.orbitRep_bijective hf hfR hmin ?_ hη)⟩⟩
  exact congrArg (fun S : H →L[ℂ] H => S η) hf.isIdempotentElem.eq

end VonNeumannAlgebra
