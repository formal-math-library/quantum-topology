import Canon.Analysis.VonNeumannAlgebra.Factor
import Canon.Subfactor.Factor
import Canon.Lemmas.VonNeumann.AllOperators
import Canon.Lemmas.VonNeumann.Centre
import Canon.Lemmas.VonNeumann.FiniteDimFactor
import Canon.Lemmas.VonNeumann.Functional
import Canon.Lemmas.VonNeumann.NontrivialProjection
import Canon.Lemmas.VonNeumann.TypeI

/-!
# Factors, their types and tracial states: first properties

Lemmas on the notions `VonNeumannAlgebra.IsFactor`, `IsTypeI`, `IsTypeII`, `IsTypeIII`,
`IsTracialState` and `IsTypeIIOne`.

## Main statements

* `VonNeumannAlgebra.isFactor_iff_isFactorB`: the two ways of saying that the centre is trivial.
* `VonNeumannAlgebra.IsTracialState.mul_star_eq_one`: with a tracial state every isometry of the
  algebra is unitary.
* `VonNeumannAlgebra.isTypeI_of_finiteDimensional`: a finite-dimensional factor is of type I.
* `VonNeumannAlgebra.IsTypeI.not_isTypeIII`: the types I and III exclude each other.
* `VonNeumannAlgebra.IsTypeIII.not_isTracialState`: a factor of type III has no tracial state.
* `VonNeumannAlgebra.IsTypeI.finiteDimensional_of_isTracialState`: a factor of type I with a
  tracial state is finite-dimensional.
* `VonNeumannAlgebra.isTypeIIOne_iff`: the factors of type II₁ are the infinite-dimensional
  factors with a tracial state on a separable Hilbert space.
* `VonNeumannAlgebra.isTracialState_vectorFunctional`: a tracial state from finitely many vectors.
-/

universe u

open scoped InnerProductSpace ComplexOrder Topology

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-! ### Factors -/

/-- A von Neumann algebra is a factor exactly when each of its central elements is a scalar
multiple of the identity. -/
theorem isFactor_iff_isFactorB : M.IsFactor ↔ M.IsFactorB :=
  ⟨fun h => (inter_commutant_eq_range_algebraMap_iff M).1 h.inter_commutant,
    fun h => ⟨(inter_commutant_eq_range_algebraMap_iff M).2 h⟩⟩

/-- The scalar operators belong to every von Neumann algebra, so an algebra is the algebra of
scalars as soon as each of its elements is a scalar. -/
theorem coe_eq_range_algebraMap_iff :
    (M : Set (H →L[ℂ] H)) = Set.range (algebraMap ℂ (H →L[ℂ] H)) ↔
      ∀ x ∈ M, ∃ c : ℂ, x = c • (1 : H →L[ℂ] H) := by
  constructor
  · intro h x hx
    have hx' : x ∈ (M : Set (H →L[ℂ] H)) := hx
    rw [h] at hx'
    obtain ⟨c, rfl⟩ := hx'
    exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩
  · intro h
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨c, rfl⟩ := h x hx
      exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩
    · rintro _ ⟨c, rfl⟩
      exact M.toStarSubalgebra.algebraMap_mem c

/-- The commutant of a von Neumann algebra is a factor exactly when the algebra is. -/
theorem isFactor_commutant_iff : M.commutant.IsFactor ↔ M.IsFactor := by
  constructor
  · intro h
    have h1 := h.inter_commutant
    rw [commutant_commutant, Set.inter_comm] at h1
    exact ⟨h1⟩
  · intro h
    refine ⟨?_⟩
    rw [commutant_commutant, Set.inter_comm]
    exact h.inter_commutant

/-! ### Tracial states -/

namespace IsTracialState

variable {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ}

/-- A tracial state takes the same value on `a * b` and on `b * a`. -/
theorem map_mul_comm (hτ : M.IsTracialState τ) (a b : M.toStarSubalgebra) :
    τ (a * b) = τ (b * a) := by
  have h := hτ.map_commutator a b
  rw [map_sub, sub_eq_zero] at h
  exact h

/-- A tracial state is a positive number on `star x * x` for every nonzero `x`. -/
theorem star_mul_self_pos (hτ : M.IsTracialState τ) {x : M.toStarSubalgebra} (hx : x ≠ 0) :
    0 < τ (star x * x) := by
  apply hτ.pos
  refine lt_of_le_of_ne (star_mul_self_nonneg (x : H →L[ℂ] H)) fun h => hx (Subtype.ext ?_)
  exact (CStarRing.star_mul_self_eq_zero_iff (x : H →L[ℂ] H)).mp h.symm

/-- A tracial state is faithful: it vanishes on `star x * x` only for `x = 0`. -/
theorem eq_zero_of_star_mul_self (hτ : M.IsTracialState τ) {x : M.toStarSubalgebra}
    (h : τ (star x * x) = 0) : x = 0 := by
  by_contra hx
  exact (hτ.star_mul_self_pos hx).ne' h

/-- With a tracial state, every isometry of the algebra is unitary. -/
theorem mul_star_eq_one (hτ : M.IsTracialState τ) {v : M.toStarSubalgebra}
    (hv : star v * v = 1) : v * star v = 1 := by
  have hp : star (1 - v * star v) * (1 - v * star v) = 1 - v * star v := by
    have h1 : star (1 - v * star v) = 1 - v * star v := by
      rw [star_sub, star_one, star_mul, star_star]
    rw [h1, mul_sub, mul_one, sub_mul, one_mul, mul_assoc v (star v), ← mul_assoc (star v),
      hv, one_mul, sub_self, sub_zero]
  have h0 : τ (star (1 - v * star v) * (1 - v * star v)) = 0 := by
    rw [hp, map_sub, hτ.map_mul_comm v (star v), hv, sub_self]
  have h2 := hτ.eq_zero_of_star_mul_self h0
  exact (sub_eq_zero.mp h2).symm

/-- A tracial state is nonnegative on the positive operators of the algebra. -/
theorem nonneg (hτ : M.IsTracialState τ) {a : M.toStarSubalgebra}
    (ha : 0 ≤ (a : H →L[ℂ] H)) : 0 ≤ τ a := by
  rcases ha.eq_or_lt with h | h
  · have h0 : a = 0 := Subtype.ext h.symm
    rw [h0, map_zero]
  · exact (hτ.pos a h).le

/-- A tracial state is continuous for the weak operator topology: if the matrix coefficients
`⟪η, x i ξ⟫` of a family `x i` of elements of `M` converge to those of `y`, then `τ (x i)`
converges to `τ y`. -/
theorem tendsto (hτ : M.IsTracialState τ) {ι : Type*} {l : Filter ι} {x : ι → M.toStarSubalgebra}
    {y : M.toStarSubalgebra}
    (h : ∀ ξ η : H, Filter.Tendsto (fun i => ⟪η, (x i : H →L[ℂ] H) ξ⟫_ℂ) l
      (𝓝 ⟪η, (y : H →L[ℂ] H) ξ⟫_ℂ)) :
    Filter.Tendsto (fun i => τ (x i)) l (𝓝 (τ y)) := by
  let _ : TopologicalSpace M.toStarSubalgebra := TopologicalSpace.induced
    (fun x : M.toStarSubalgebra => ContinuousLinearMapWOT.ofCLM (x : H →L[ℂ] H)) inferInstance
  have h1 : Filter.Tendsto x l (𝓝 y) := by
    rw [nhds_induced, Filter.tendsto_comap_iff,
      ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
    exact h
  have h2 : Continuous τ := hτ.continuous_wot
  exact (h2.tendsto y).comp h1

end IsTracialState

/-- A functional given by finitely many vectors whose squared norms add up to `1`, which is
tracial on `M` and such that no nonzero operator of `M` kills all the vectors, is a tracial state
on `M`. -/
theorem isTracialState_vectorFunctional {ι : Type*} (s : Finset ι) (ξ : ι → H)
    (hone : ∑ i ∈ s, ‖ξ i‖ ^ 2 = 1)
    (htr : ∀ x ∈ M, ∀ y ∈ M, ∑ i ∈ s, ⟪ξ i, (x * y) (ξ i)⟫_ℂ = ∑ i ∈ s, ⟪ξ i, (y * x) (ξ i)⟫_ℂ)
    (hsep : ∀ x ∈ M, (∀ i ∈ s, x (ξ i) = 0) → x = 0) :
    M.IsTracialState (vectorFunctional M s ξ) where
  continuous_wot := continuous_vectorFunctional M s ξ
  pos := vectorFunctional_pos M s ξ hsep
  map_one := vectorFunctional_one M s ξ hone
  map_commutator := vectorFunctional_commutator M s ξ htr

/-- A unit vector `Ω` whose vector state is tracial on `M`, and which no nonzero operator of `M`
kills, gives a tracial state `x ↦ ⟪Ω, x Ω⟫` on `M`. -/
theorem exists_isTracialState_of_traceVector (Ω : H) (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ M, ∀ y ∈ M, ⟪Ω, (x * y) Ω⟫_ℂ = ⟪Ω, (y * x) Ω⟫_ℂ)
    (hsep : ∀ x ∈ M, x Ω = 0 → x = 0) :
    ∃ τ : M.toStarSubalgebra →ₗ[ℂ] ℂ, M.IsTracialState τ ∧
      ∀ x : M.toStarSubalgebra, τ x = ⟪Ω, (x : H →L[ℂ] H) Ω⟫_ℂ := by
  refine ⟨vectorFunctional M {()} fun _ => Ω,
    isTracialState_vectorFunctional {()} (fun _ => Ω) (by simp [hΩ]) (fun x hx y hy => by
      simpa using htr x hx y hy) (fun x hx h => hsep x hx (h () (Finset.mem_singleton_self _))),
    fun x => by simp [vectorFunctional_apply]⟩

/-- The normalised trace in an orthonormal basis of a finite-dimensional Hilbert space: the
average of the diagonal coefficients is a tracial state on every von Neumann algebra on the
space. -/
theorem exists_isTracialState_orthonormalBasis {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : OrthonormalBasis ι ℂ H) (M : VonNeumannAlgebra H) :
    ∃ τ : M.toStarSubalgebra →ₗ[ℂ] ℂ, M.IsTracialState τ ∧ ∀ x : M.toStarSubalgebra,
      τ x = (∑ i, ⟪b i, (x : H →L[ℂ] H) (b i)⟫_ℂ) / (Fintype.card ι : ℂ) := by
  obtain ⟨ξ, hone, htr, hsep, hval⟩ := exists_vectorFamily_of_orthonormalBasis b
  exact ⟨vectorFunctional M Finset.univ ξ,
    isTracialState_vectorFunctional Finset.univ ξ hone (fun x _ y _ => htr x y)
      (fun x _ hx => hsep x fun i => hx i (Finset.mem_univ i)),
    fun x => hval x⟩

/-- **Uniqueness of the normalised trace.** A tracial state on the algebra of all operators of a
finite-dimensional Hilbert space is the average of the diagonal coefficients in any orthonormal
basis. -/
theorem IsTracialState.apply_eq_sum_inner_div_card {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) {τ : (allOperators H).toStarSubalgebra →ₗ[ℂ] ℂ}
    (hτ : (allOperators H).IsTracialState τ) (T : (allOperators H).toStarSubalgebra) :
    τ T = (∑ i, ⟪b i, (T : H →L[ℂ] H) (b i)⟫_ℂ) / (Fintype.card ι : ℂ) := by
  let incl : (H →L[ℂ] H) →ₗ[ℂ] (allOperators H).toStarSubalgebra :=
    { toFun := fun S => ⟨S, mem_allOperators S⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact VonNeumannAlgebra.apply_eq_sum_inner_div_card b (τ ∘ₗ incl) hτ.map_one
    (fun A B => hτ.map_mul_comm ⟨A, mem_allOperators A⟩ ⟨B, mem_allOperators B⟩) T

/-- The algebra of all operators on an infinite-dimensional Hilbert space has no tracial state:
it contains an isometry that is not unitary. -/
theorem not_isTracialState_allOperators (hH : ¬ FiniteDimensional ℂ H)
    (τ : (allOperators H).toStarSubalgebra →ₗ[ℂ] ℂ) : ¬ (allOperators H).IsTracialState τ := by
  intro hτ
  obtain ⟨w, hw1, hw2⟩ := exists_isometry_not_unitary hH
  have h := hτ.mul_star_eq_one (v := ⟨w, mem_allOperators w⟩) (Subtype.ext hw1)
  exact hw2 (congrArg Subtype.val h)

/-- For a functional given by finitely many vectors, the notion of tracial state agrees with
`VonNeumannAlgebra.IsTrace`. -/
theorem isTracialState_vectorFunctional_range_iff (n : ℕ) (ξ : ℕ → H) :
    M.IsTracialState (vectorFunctional M (Finset.range n) ξ) ↔
      M.IsTrace fun x => ∑ i ∈ Finset.range n, ⟪ξ i, x (ξ i)⟫_ℂ := by
  constructor
  · intro hτ
    refine ⟨⟨fun k => if k < n then ξ k else 0, ?_, fun x _ => ?_⟩, ?_, fun x hx y hy => ?_,
      fun x hx h0 => ?_⟩
    · refine summable_of_ne_finset_zero (s := Finset.range n) fun k hk => ?_
      rw [Finset.mem_range] at hk
      simp [hk]
    · rw [tsum_eq_sum (s := Finset.range n) fun k hk => by
        rw [Finset.mem_range] at hk
        simp [hk]]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [if_pos (Finset.mem_range.mp hk)]
    · exact hτ.map_one
    · exact hτ.map_mul_comm ⟨x, hx⟩ ⟨y, hy⟩
    · have h1 := hτ.eq_zero_of_star_mul_self (x := ⟨x, hx⟩) h0
      exact congrArg Subtype.val h1
  · rintro ⟨-, h1, htr, hfaith⟩
    refine isTracialState_vectorFunctional (Finset.range n) ξ ?_ htr fun x hx hzero => ?_
    · have h2 : ∑ i ∈ Finset.range n, ⟪ξ i, (1 : H →L[ℂ] H) (ξ i)⟫_ℂ =
          ((∑ i ∈ Finset.range n, ‖ξ i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K]
        norm_cast
      have h4 : ((∑ i ∈ Finset.range n, ‖ξ i‖ ^ 2 : ℝ) : ℂ) = 1 := h2.symm.trans h1
      exact_mod_cast h4
    · refine hfaith x hx ?_
      have h3 := vectorFunctional_star_mul_self M (Finset.range n) ξ ⟨x, hx⟩
      rw [vectorFunctional_apply] at h3
      refine h3.trans ?_
      rw [Finset.sum_eq_zero fun i hi => by
        change ‖x (ξ i)‖ ^ 2 = 0
        rw [hzero i hi, norm_zero]
        ring]
      rfl

/-! ### Types -/

/-- The algebra of all bounded operators on a Hilbert space is a factor of type I. -/
theorem isTypeI_allOperators : (allOperators H).IsTypeI :=
  ⟨isFactor_iff_isFactorB.mpr isFactor_allOperators, H, inferInstance, inferInstance,
    inferInstance,
    ⟨{ toFun := fun x => x.1
       invFun := fun T => ⟨T, mem_allOperators T⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl
       map_mul' := fun _ _ => rfl
       map_add' := fun _ _ => rfl
       map_star' := fun _ => rfl
       map_smul' := fun _ _ => rfl }⟩⟩

/-- A factor that is finite-dimensional as a vector space is of type I. -/
theorem isTypeI_of_finiteDimensional [FiniteDimensional ℂ M.toStarSubalgebra] (hM : M.IsFactor) :
    M.IsTypeI := by
  obtain ⟨K, i1, i2, i3, -, e⟩ :=
    exists_starAlgEquiv_of_finiteDimensional M (isFactor_iff_isFactorB.mp hM)
  exact ⟨hM, K, i1, i2, i3, e⟩

/-- The algebra of scalar operators is a factor of type I. -/
theorem isTypeI_of_coe_eq_range_algebraMap
    (h : (M : Set (H →L[ℂ] H)) = Set.range (algebraMap ℂ (H →L[ℂ] H))) : M.IsTypeI := by
  have hs := coe_eq_range_algebraMap_iff.mp h
  have hfin : FiniteDimensional ℂ M.toStarSubalgebra := by
    refine Module.Finite.of_surjective (Algebra.linearMap ℂ M.toStarSubalgebra) fun x => ?_
    obtain ⟨c, hc⟩ := hs x x.2
    refine ⟨c, Subtype.ext ?_⟩
    rw [hc]
    exact Algebra.algebraMap_eq_smul_one c
  exact isTypeI_of_finiteDimensional (isFactor_iff_isFactorB.mpr fun z hz _ => hs z hz)

/-- A factor of type I is not of type III. -/
theorem IsTypeI.not_isTypeIII [TopologicalSpace.SeparableSpace H] (h : M.IsTypeI) :
    ¬ M.IsTypeIII := by
  rintro ⟨-, hne, hproj⟩
  obtain ⟨-, K, _, _, _, ⟨φ⟩⟩ := h
  have key : ∀ T : K →L[ℂ] K, ∃ c : ℂ, T = c • (1 : K →L[ℂ] K) := by
    rcases subsingleton_or_nontrivial K with hK | hK
    · intro T
      exact ⟨0, ContinuousLinearMap.ext fun x => Subsingleton.elim _ _⟩
    · obtain ⟨ξ, hξ⟩ := exists_norm_eq K (zero_le_one (α := ℝ))
      have hp : IsStarProjection (InnerProductSpace.rankOne ℂ ξ ξ) :=
        InnerProductSpace.isStarProjection_rankOne_self hξ
      have hp0 : InnerProductSpace.rankOne ℂ ξ ξ ≠ 0 := by
        intro h0
        have h1 := congrArg (fun S : K →L[ℂ] K => S ξ) h0
        simp only [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hξ,
          zero_apply] at h1
        have hξ0 : ξ ≠ 0 := fun h => by rw [h, norm_zero] at hξ; exact zero_ne_one hξ
        simp at h1
        exact hξ0 h1
      set e := φ.symm (InnerProductSpace.rankOne ℂ ξ ξ) with he
      have hee : e * e = e := by
        rw [he, ← map_mul, hp.isIdempotentElem.eq]
      have hes : star e = e := by
        rw [he, ← map_star, hp.isSelfAdjoint.star_eq]
      have he' : IsStarProjection (e : H →L[ℂ] H) :=
        ⟨congrArg Subtype.val hee, congrArg Subtype.val hes⟩
      have he0 : (e : H →L[ℂ] H) ≠ 0 := by
        intro h0
        have h1 : e = 0 := Subtype.ext h0
        rw [he] at h1
        have h2 := congrArg φ h1
        rw [φ.apply_symm_apply, map_zero] at h2
        exact hp0 h2
      obtain ⟨v, hvM, hv1, hv2⟩ := hproj e e.2 he' he0
      have hw1 : star (φ ⟨v, hvM⟩) * φ ⟨v, hvM⟩ = 1 := by
        rw [← map_star, ← map_mul, ← map_one φ]
        exact congrArg φ (Subtype.ext hv1)
      have hw2 : φ ⟨v, hvM⟩ * star (φ ⟨v, hvM⟩) = InnerProductSpace.rankOne ℂ ξ ξ := by
        rw [← map_star, ← map_mul]
        have h3 : (⟨v, hvM⟩ : M.toStarSubalgebra) * star ⟨v, hvM⟩ = e := Subtype.ext hv2
        rw [h3, he, φ.apply_symm_apply]
      exact exists_eq_smul_one_of_mul_star_eq_rankOne hw1 hw2
  refine hne (coe_eq_range_algebraMap_iff.mpr fun x hx => ?_)
  obtain ⟨c, hc⟩ := key (φ ⟨x, hx⟩)
  refine ⟨c, ?_⟩
  have h1 : φ ⟨x, hx⟩ = φ (c • 1) := by rw [hc, map_smul, map_one]
  exact congrArg Subtype.val (φ.injective h1)

/-- A factor of type III contains an isometry that is not unitary. -/
theorem IsTypeIII.exists_isometry [TopologicalSpace.SeparableSpace H] (h : M.IsTypeIII) :
    ∃ v ∈ M, star v * v = 1 ∧ v * star v ≠ 1 := by
  obtain ⟨-, hne, hproj⟩ := h
  have hx : ∃ x ∈ M, ∀ c : ℂ, x ≠ c • (1 : H →L[ℂ] H) := by
    by_contra hcon
    push Not at hcon
    exact hne (coe_eq_range_algebraMap_iff.mpr hcon)
  obtain ⟨x, hxM, hxns⟩ := hx
  obtain ⟨e, heM, he, he0, he1⟩ := exists_isStarProjection_ne_zero_ne_one M hxM hxns
  obtain ⟨v, hvM, hv1, hv2⟩ := hproj e heM he he0
  exact ⟨v, hvM, hv1, fun h1 => he1 (hv2.symm.trans h1)⟩

/-- A factor of type III has no tracial state. -/
theorem IsTypeIII.not_isTracialState [TopologicalSpace.SeparableSpace H] (h : M.IsTypeIII)
    (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ) : ¬ M.IsTracialState τ := by
  intro hτ
  obtain ⟨v, hvM, hv1, hv2⟩ := h.exists_isometry
  have h1 := hτ.mul_star_eq_one (v := ⟨v, hvM⟩) (Subtype.ext hv1)
  exact hv2 (congrArg Subtype.val h1)

/-- A factor of type III is infinite-dimensional as a vector space. -/
theorem IsTypeIII.not_finiteDimensional [TopologicalSpace.SeparableSpace H] (h : M.IsTypeIII) :
    ¬ FiniteDimensional ℂ M.toStarSubalgebra := fun _ =>
  (isTypeI_of_finiteDimensional h.1).not_isTypeIII h

/-- The definition of type II with the condition on the projections spelled out: a factor that
is not of type I and in which not every nonzero projection is the range projection of an
isometry. -/
theorem isTypeII_iff [TopologicalSpace.SeparableSpace H] :
    M.IsTypeII ↔ M.IsFactor ∧ ¬ M.IsTypeI ∧
      ¬ ∀ e ∈ M, IsStarProjection e → e ≠ 0 → ∃ v ∈ M, star v * v = 1 ∧ v * star v = e := by
  constructor
  · rintro ⟨hM, hI, hIII⟩
    exact ⟨hM, hI, fun hall =>
      hIII ⟨hM, fun hsc => hI (isTypeI_of_coe_eq_range_algebraMap hsc), hall⟩⟩
  · rintro ⟨hM, hI, hall⟩
    exact ⟨hM, hI, fun h => hall h.2.2⟩

/-- A factor of type I that carries a tracial state is finite-dimensional. -/
theorem IsTypeI.finiteDimensional_of_isTracialState (h : M.IsTypeI)
    {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ} (hτ : M.IsTracialState τ) :
    FiniteDimensional ℂ M.toStarSubalgebra := by
  obtain ⟨-, K, _, _, _, ⟨φ⟩⟩ := h
  have hK : FiniteDimensional ℂ K := by
    by_contra hK
    obtain ⟨w, hw1, hw2⟩ := exists_isometry_not_unitary hK
    have h1 : star (φ.symm w) * φ.symm w = 1 := by
      rw [← map_star, ← map_mul, hw1, map_one]
    have h2 := congrArg φ (hτ.mul_star_eq_one h1)
    rw [map_mul, map_star, φ.apply_symm_apply, map_one] at h2
    exact hw2 h2
  have hB : FiniteDimensional ℂ (K →L[ℂ] K) :=
    LinearEquiv.finiteDimensional (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := K) (F' := K))
  exact FiniteDimensional.of_injective
    ({ toFun := φ, map_add' := map_add φ, map_smul' := map_smul φ } :
      M.toStarSubalgebra →ₗ[ℂ] (K →L[ℂ] K)) φ.injective

/-- A factor of type II₁ acts on a separable Hilbert space. -/
theorem IsTypeIIOne.separableSpace (h : M.IsTypeIIOne) : TopologicalSpace.SeparableSpace H :=
  h.1.1

/-- A factor of type II₁ is of type II. -/
theorem IsTypeIIOne.isTypeII [TopologicalSpace.SeparableSpace H] (h : M.IsTypeIIOne) :
    M.IsTypeII :=
  h.1.2

/-- On a separable Hilbert space the factors of type II₁ are the factors of type II with a
tracial state. -/
theorem isTypeIIOne_iff_isTypeII [TopologicalSpace.SeparableSpace H] :
    M.IsTypeIIOne ↔ M.IsTypeII ∧ ∃ τ : M.toStarSubalgebra →ₗ[ℂ] ℂ, M.IsTracialState τ :=
  ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨inferInstance, h.1⟩, h.2⟩⟩

/-- The factors of type II₁ are the factors on a separable Hilbert space that are
infinite-dimensional as vector spaces and carry a tracial state. -/
theorem isTypeIIOne_iff :
    M.IsTypeIIOne ↔ TopologicalSpace.SeparableSpace H ∧ M.IsFactor ∧
      ¬ FiniteDimensional ℂ M.toStarSubalgebra ∧
      ∃ τ : M.toStarSubalgebra →ₗ[ℂ] ℂ, M.IsTracialState τ := by
  constructor
  · rintro ⟨⟨hs, hM, hI, -⟩, hτ⟩
    exact ⟨hs, hM, fun hfin => hI (isTypeI_of_finiteDimensional hM), hτ⟩
  · rintro ⟨hs, hM, hinf, τ, hτ⟩
    exact ⟨⟨hs, hM, fun hI => hinf (hI.finiteDimensional_of_isTracialState hτ),
      fun hIII => hIII.not_isTracialState τ hτ⟩, τ, hτ⟩

end VonNeumannAlgebra
