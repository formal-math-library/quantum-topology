/-
The L²-signature of a hermitian matrix over a group algebra.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.GroupTrace
import Canon.Lemmas.TopologicalFour.LTwoSignature.TraceComparison
import Canon.TopManifold.RhoInvariant

/-!
# L²-signatures of hermitian matrices over a group algebra

Every hermitian matrix over `ℂ[Γ]` has an `L²`-signature; it is read off its operator on `ℓ²(Γ)ⁿ`.
A matrix with injective operator that vanishes on a set of half of the indices has signature `0`,
and under a congruence `C A Cᴴ` the positive part cannot grow.
-/

open MeasureTheory Set GroupVonNeumann

noncomputable section

namespace TopologicalFour.LTwo

variable {Γ : Type} [Group Γ] {n : ℕ} {A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)}

/-- The operator of a matrix commutes with the translations. -/
theorem regularOperator_mem_centralizer (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) :
    regularOperator A ∈ StarSubalgebra.centralizer ℂ (translations Γ n) := by
  rw [StarSubalgebra.mem_centralizer_iff]
  rintro _ ⟨g, rfl⟩
  have key : ∀ g : Γ, ((translate (n := n) g).toContinuousLinearEquiv :
      GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n)) * regularOperator A = regularOperator A *
      ((translate (n := n) g).toContinuousLinearEquiv :
        GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n)) := fun g =>
    ContinuousLinearMap.ext fun v => (regularOperator_translate A g v).symm
  refine ⟨key g, ?_⟩
  have hstar : star ((translate (n := n) g).toContinuousLinearEquiv :
      GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n)) =
      ((translate (n := n) g⁻¹).toContinuousLinearEquiv :
        GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n)) := by
    rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
    ext v ⟨h, i⟩
    show (translate g).symm v (h, i) = translate g⁻¹ v (h, i)
    rw [translate_apply, inv_inv]
    show v (((Equiv.mulLeft g).prodCongr (Equiv.refl (Fin n))) (h, i)) = _
    simp
  rw [hstar]
  exact key g⁻¹

/-- The coefficients of the adjoint of an element of the group algebra. -/
theorem coeff_adjointElement (r : MonoidAlgebra ℂ Γ) (h : Γ) :
    (GroupRing.adjointElement r).coeff h = starRingEnd ℂ (r.coeff h⁻¹) := by
  classical
  rw [GroupRing.adjointElement, Finsupp.sum, MonoidAlgebra.coeff_sum, Finset.sum_apply',
    Finset.sum_eq_single h⁻¹]
  · simp
  · intro g _ hg
    simp [show g⁻¹ ≠ h from fun h' => hg (by rw [← h', inv_inv])]
  · intro hh
    simp [Finsupp.notMem_support_iff.1 hh]

/-- The operator of a hermitian matrix is self-adjoint. -/
theorem isSelfAdjoint_regularOperator (hA : ∀ i j, A i j = GroupRing.adjointElement (A j i)) :
    IsSelfAdjoint (regularOperator A) :=
  star_regularOperator A A fun i j h => by rw [hA i j, coeff_adjointElement]

/-- The moments of the operator at the basis vectors of the identity are the traces of the powers
of the matrix. -/
theorem sum_inner_pow_eq_powerTrace (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) (m : ℕ) :
    ∑ i, inner ℂ (delta ((1 : Γ), i)) ((regularOperator A ^ m) (delta ((1 : Γ), i))) =
      GroupRing.powerTrace A m := by
  simp only [inner_delta_left]
  exact sum_pow_apply_eq_powerTrace A m

/-- Every hermitian matrix over a group algebra has an `L²`-signature. -/
theorem exists_isL2Signature (hA : ∀ i j, A i j = GroupRing.adjointElement (A j i)) :
    ∃ s, GroupRing.IsL2Signature A s := by
  obtain ⟨μ, hμ, hR, h⟩ :=
    exists_moments_eq (isSelfAdjoint_regularOperator hA) fun i => delta ((1 : Γ), i)
  exact ⟨_, hA, μ, hμ, hR, fun m => (h m).trans (sum_inner_pow_eq_powerTrace A m), rfl⟩

/-- A form that vanishes on the indices in `s` gives the positive reals at most `n - #s`. -/
theorem real_Ioi_add_card_le (hT : IsSelfAdjoint (regularOperator A))
    {s : Finset (Fin n)} (hs : ∀ i ∈ s, ∀ j ∈ s, A i j = 0)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ} (hR : μ (Icc (-R) R)ᶜ = 0)
    (h : ∀ m : ℕ, ((∫ x, x ^ m ∂μ : ℝ) : ℂ) = GroupRing.powerTrace A m) :
    μ.real (Ioi 0) + s.card ≤ n := by
  classical
  set Q : GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n) := restrictProj {p | p.2 ∉ s}
  set L := LinearMap.ker Q.toLinearMap
  have : CompleteSpace L := Q.isClosed_ker.completeSpace_coe
  have hmem : ∀ v, v ∈ L ↔ ∀ p : Γ × Fin n, p.2 ∉ s → v p = 0 := fun v => by
    show Q v = 0 ↔ _
    refine ⟨fun hv p hp => ?_, fun hv => lp.ext (funext fun p => ?_)⟩
    · rw [← restrictProj_apply_of_mem v (S := {p : Γ × Fin n | p.2 ∉ s}) hp]
      exact congrArg (fun w : GroupL2 (Γ × Fin n) => w p) hv
    · by_cases hp : p.2 ∈ s
      · exact restrictProj_apply_of_notMem v (S := {p : Γ × Fin n | p.2 ∉ s}) (not_not.2 hp)
      · exact (restrictProj_apply_of_mem v (S := {p : Γ × Fin n | p.2 ∉ s}) hp).trans (hv p hp)
  have hL : L.starProjection ∈ StarSubalgebra.centralizer ℂ (translations Γ n) :=
    starProjection_mem_centralizer fun u ⟨g, hu⟩ v hv => by
      subst hu
      refine ⟨(hmem _).2 fun p hp => ?_, (hmem _).2 fun p hp => ?_⟩
      · show translate g v (p.1, p.2) = 0
        rw [translate_apply]; exact (hmem v).1 hv _ hp
      · rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
        show v (((Equiv.mulLeft g).prodCongr (Equiv.refl (Fin n))) p) = 0
        exact (hmem v).1 hv _ hp
  have hiso : ∀ v ∈ L, inner ℂ v (regularOperator A v) = 0 := by
    intro v hv
    have hzero : (restrictProj {p : Γ × Fin n | p.2 ∈ s}) *
        regularOperator A * restrictProj {p : Γ × Fin n | p.2 ∈ s} = 0 := by
      refine ext_delta fun ⟨g, i⟩ => lp.ext (funext fun ⟨k, j⟩ => ?_)
      simp only [mul_apply_eq_comp, zero_apply, lp.coeFn_zero, Pi.zero_apply]
      by_cases hj : j ∈ s
      · rw [restrictProj_apply_of_mem _ (S := {p : Γ × Fin n | p.2 ∈ s}) hj]
        by_cases hi : i ∈ s
        · rw [show restrictProj {p : Γ × Fin n | p.2 ∈ s} (delta (g, i)) = delta (g, i) from
            lp.ext (funext fun q => ?_)]
          · obtain ⟨h', rfl⟩ : ∃ h', k = g * h' := ⟨g⁻¹ * k, by simp⟩
            rw [regularOperator_apply_delta, hs i hi j hj]
            rfl
          · by_cases hq : q.2 ∈ s
            · exact restrictProj_apply_of_mem _ (S := {p : Γ × Fin n | p.2 ∈ s}) hq
            · rw [restrictProj_apply_of_notMem _ (S := {p : Γ × Fin n | p.2 ∈ s}) hq,
                delta_apply_ne (by rintro rfl; exact hq hi)]
        · rw [show restrictProj {p : Γ × Fin n | p.2 ∈ s} (delta (g, i)) = 0 from
            lp.ext (funext fun q => ?_), map_zero]
          · rfl
          · by_cases hq : q.2 ∈ s
            · rw [restrictProj_apply_of_mem _ (S := {p : Γ × Fin n | p.2 ∈ s}) hq,
                delta_apply_ne (by rintro rfl; exact hi hq)]
              rfl
            · exact restrictProj_apply_of_notMem _ (S := {p : Γ × Fin n | p.2 ∈ s}) hq
      · exact restrictProj_apply_of_notMem _ (S := {p : Γ × Fin n | p.2 ∈ s}) hj
    have hfix : restrictProj {p : Γ × Fin n | p.2 ∈ s} v = v := lp.ext (funext fun p => by
      by_cases hp : p.2 ∈ s
      · exact restrictProj_apply_of_mem _ (S := {p : Γ × Fin n | p.2 ∈ s}) hp
      · rw [restrictProj_apply_of_notMem _ (S := {p : Γ × Fin n | p.2 ∈ s}) hp,
          (hmem v).1 hv p hp])
    refine (lp.hasSum_inner (𝕜 := ℂ) v (regularOperator A v)).unique ?_
    refine hasSum_zero.congr_fun fun p => ?_
    by_cases hp : p.2 ∈ s
    · have := congrArg (fun Z => Z v p) hzero
      simp only [mul_apply_eq_comp, hfix,
        restrictProj_apply_of_mem _ (S := {p : Γ × Fin n | p.2 ∈ s}) hp] at this
      rw [this]; simp
    · rw [(hmem v).1 hv p hp]; simp
  have hdim : ∑ i, ‖L.starProjection (delta ((1 : Γ), i))‖ ^ 2 = (s.card : ℝ) := by
    rw [Finset.sum_congr rfl fun i _ =>
      show ‖L.starProjection (delta ((1 : Γ), i))‖ ^ 2 = if i ∈ s then 1 else 0 from ?_]
    · simp
    · split_ifs with hi
      · rw [Submodule.starProjection_eq_self_iff.2 ((hmem _).2 fun p hp =>
          delta_apply_ne (by rintro rfl; exact hp hi)), norm_delta, one_pow]
      · rw [(Submodule.starProjection_apply_eq_zero_iff _).2
          ((Submodule.mem_orthogonal' _ _).2 fun v hv => by
            rw [inner_delta_left]; exact (hmem v).1 hv _ hi), norm_zero]
        norm_num
  have := real_Ioi_add_le_of_isotropic (e := fun i => delta ((1 : Γ), i)) hT
    (regularOperator_mem_centralizer A) sum_inner_delta_mul_comm hL hiso hR
    (fun m => (h m).trans (sum_inner_pow_eq_powerTrace A m).symm)
  simpa [hdim, norm_delta] using this

/-- The operator of the opposite matrix is the opposite operator. -/
theorem regularOperator_neg (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) :
    regularOperator (-A) = -regularOperator A := by
  refine ext_delta fun ⟨g, i⟩ => lp.ext (funext fun ⟨k, j⟩ => ?_)
  obtain ⟨h', rfl⟩ : ∃ h', k = g * h' := ⟨g⁻¹ * k, by simp⟩
  show regularOperator (-A) (delta (g, i)) (g * h', j) =
    -(regularOperator A (delta (g, i)) (g * h', j))
  rw [regularOperator_apply_delta, regularOperator_apply_delta]
  simp

/-- The reflected measure has the moments of the opposite matrix. -/
theorem powerTrace_neg_of_moments {μ : Measure ℝ} {R : ℝ} (hR : μ (Icc (-R) R)ᶜ = 0)
    (hm : ∀ m : ℕ, ((∫ x, x ^ m ∂μ : ℝ) : ℂ) = GroupRing.powerTrace A m) :
    (∀ m : ℕ, ((∫ x, x ^ m ∂μ.map (fun x => -x) : ℝ) : ℂ) = GroupRing.powerTrace (-A) m) ∧
      μ.map (fun x => -x) (Icc (-R) R)ᶜ = 0 := by
  refine ⟨fun m => ?_, ?_⟩
  · rw [← sum_inner_pow_eq_powerTrace, regularOperator_neg, neg_pow (regularOperator A) m,
      integral_map measurable_neg.aemeasurable (continuous_pow m).aestronglyMeasurable]
    rw [show (fun x : ℝ => (-x) ^ m) = fun x => (-1) ^ m * x ^ m from
      funext fun x => neg_pow x m]
    rw [integral_const_mul, Complex.ofReal_mul, hm, ← sum_inner_pow_eq_powerTrace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.even_or_odd m with he | he
    · rw [he.neg_one_pow, he.neg_one_pow]
      simp
    · rw [he.neg_one_pow, he.neg_one_pow]
      simp [inner_neg_right]
  · rw [Measure.map_apply measurable_neg measurableSet_Icc.compl]
    convert hR using 2
    ext x
    simp [and_comm]

/-- A matrix with injective operator that vanishes on a set of half of the indices has
`L²`-signature zero. -/
theorem isL2Signature_zero_of_vanishes_on_half
    (hA : ∀ i j, A i j = GroupRing.adjointElement (A j i))
    {s : Finset (Fin n)} (hs : ∀ i ∈ s, ∀ j ∈ s, A i j = 0) (hcard : 2 * s.card = n)
    (hinj : Function.Injective (regularOperator A)) : GroupRing.IsL2Signature A 0 := by
  obtain ⟨μ, hμ, ⟨R, hR⟩, h⟩ :=
    exists_moments_eq (isSelfAdjoint_regularOperator hA) fun i => delta ((1 : Γ), i)
  have hT := isSelfAdjoint_regularOperator hA
  have hm : ∀ m : ℕ, ((∫ x, x ^ m ∂μ : ℝ) : ℂ) = GroupRing.powerTrace A m := fun m =>
    (h m).trans (sum_inner_pow_eq_powerTrace A m)
  have hpos := real_Ioi_add_card_le hT hs hR hm
  obtain ⟨hneg', hR'⟩ := powerTrace_neg_of_moments hR hm
  have hle := real_Ioi_add_card_le (A := -A) (s := s) ((regularOperator_neg A).symm ▸ hT.neg)
    (fun i hi j hj => by simp [hs i hi j hj]) hR' hneg'
  rw [map_measureReal_apply measurable_neg measurableSet_Ioi,
    show (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 by ext x; simp] at hle
  have hsum := real_Ioi_add_real_Iio hT hR h
  have hker : LinearMap.ker (regularOperator A).toLinearMap = ⊥ := LinearMap.ker_eq_bot.2 hinj
  have hnorm : ∀ i : Fin n, ‖(LinearMap.ker (regularOperator A).toLinearMap)ᗮ.starProjection
      (delta ((1 : Γ), i))‖ ^ 2 = 1 := fun i => by
    rw [Submodule.starProjection_eq_self_iff.2 (by simp [hker]), norm_delta, one_pow]
  rw [Finset.sum_congr rfl fun i _ => hnorm i] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have hn : (n : ℝ) = 2 * s.card := by exact_mod_cast hcard.symm
  refine ⟨hA, μ, hμ, ⟨R, hR⟩, hm, ?_⟩
  show (0 : ℝ) = μ.real (Ioi 0) - μ.real (Iio 0)
  linarith

/-- The positive mass cannot grow under a congruence. -/
theorem real_Ioi_le_of_congr_matrix (hA : ∀ i j, A i j = GroupRing.adjointElement (A j i))
    (C : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ))
    {μ μ' : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {R R' : ℝ}
    (hR : μ (Icc (-R) R)ᶜ = 0) (hR' : μ' (Icc (-R') R')ᶜ = 0)
    (h : ∀ m : ℕ, ((∫ x, x ^ m ∂μ : ℝ) : ℂ) = GroupRing.powerTrace A m)
    (h' : ∀ m : ℕ, ((∫ x, x ^ m ∂μ' : ℝ) : ℂ) = GroupRing.powerTrace
      (C * A * Matrix.of fun i j => GroupRing.adjointElement (C j i)) m) :
    μ'.real (Ioi 0) ≤ μ.real (Ioi 0) := by
  set D : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ) :=
    Matrix.of fun i j => GroupRing.adjointElement (C j i)
  have hstar : star (regularOperator C) = regularOperator D :=
    star_regularOperator C D fun i j h => coeff_adjointElement _ _
  refine real_Ioi_le_of_congr (S := regularOperator C) (e := fun i => delta ((1 : Γ), i))
    (isSelfAdjoint_regularOperator hA) (regularOperator_mem_centralizer A)
    (regularOperator_mem_centralizer C) sum_inner_delta_mul_comm hR hR'
    (fun m => (h m).trans (sum_inner_pow_eq_powerTrace A m).symm) fun m => ?_
  rw [h', ← sum_inner_pow_eq_powerTrace, regularOperator_mul, regularOperator_mul,
    hstar, mul_assoc]

end TopologicalFour.LTwo

end
