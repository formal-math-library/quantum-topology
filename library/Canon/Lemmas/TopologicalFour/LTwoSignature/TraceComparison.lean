/-
Comparison of spectral masses through a trace on a commutant.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.SpectralMeasure
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Comparison of spectral masses

Let `N` be a set of operators on a Hilbert space and `e i` finitely many vectors for which
`X ↦ ∑ ⟪e i, X e i⟫` is a trace on the operators commuting with `N` and its adjoints; the example
is the group von Neumann algebra with the vectors of the identity.  The size of an invariant
closed subspace `K` is `∑ ‖P_K (e i)‖ ^ 2`.  A subspace that an operator of the commutant maps
injectively into another is no bigger; so the mass of the positive reals cannot grow under a
congruence, and an isotropic subspace bounds it.
-/

open MeasureTheory Set ContinuousLinearMap
open scoped Topology

noncomputable section

namespace TopologicalFour.LTwo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Set (H →L[ℂ] H)} {ι : Type*} [Fintype ι] {e : ι → H}

/-- The projection onto a subspace preserved by the operators and their adjoints commutes with
them. -/
theorem starProjection_mem_centralizer {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    (hK : ∀ u ∈ N, ∀ v ∈ K, u v ∈ K ∧ star u v ∈ K) :
    K.starProjection ∈ StarSubalgebra.centralizer ℂ N := by
  have key : ∀ u : H →L[ℂ] H, (∀ v ∈ K, u v ∈ K) → (∀ v ∈ K, star u v ∈ K) →
      u * K.starProjection = K.starProjection * u := by
    intro u hu hu'
    ext v
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := u v)
      (hu _ (K.starProjection_apply_mem v)) fun w hw => ?_).symm
    rw [← map_sub, ← adjoint_inner_right, ← star_eq_adjoint]
    exact K.starProjection_inner_eq_zero v _ (hu' w hw)
  rw [StarSubalgebra.mem_centralizer_iff]
  exact fun u hu => ⟨key u (fun v hv => (hK u hu v hv).1) fun v hv => (hK u hu v hv).2,
    key _ (fun v hv => (hK u hu v hv).2) fun v hv => by
      rw [star_star]; exact (hK u hu v hv).1⟩

/-- The projection off the kernel of an operator of the commutant is in the commutant. -/
theorem starProjection_orthogonal_ker_mem {X : H →L[ℂ] H}
    (hX : X ∈ StarSubalgebra.centralizer ℂ N) :
    (LinearMap.ker X.toLinearMap)ᗮ.starProjection ∈ StarSubalgebra.centralizer ℂ N := by
  have : CompleteSpace (LinearMap.ker X.toLinearMap) := X.isClosed_ker.completeSpace_coe
  rw [Submodule.starProjection_orthogonal']
  refine sub_mem (one_mem _) (starProjection_mem_centralizer fun u hu v hv => ?_)
  rw [StarSubalgebra.mem_centralizer_iff] at hX
  have hv' : X v = 0 := hv
  exact ⟨show X (u v) = 0 by
      rw [← mul_apply_eq_comp, ← (hX u hu).1, mul_apply_eq_comp, hv', map_zero],
    show X (star u v) = 0 by
      rw [← mul_apply_eq_comp, ← (hX u hu).2, mul_apply_eq_comp, hv', map_zero]⟩

/-- The functional calculus of an operator of the commutant is in the commutant. -/
theorem cfc_mem_centralizer {T : H →L[ℂ] H} (hT : T ∈ StarSubalgebra.centralizer ℂ N) (f : ℝ → ℝ) :
    cfc f T ∈ StarSubalgebra.centralizer ℂ N := by
  rw [StarSubalgebra.mem_centralizer_iff] at hT ⊢
  exact fun u hu => ⟨(Commute.cfc_real ((hT u hu).1 :).symm f).symm,
    (Commute.cfc_real ((hT u hu).2 :).symm f).symm⟩

omit [Fintype ι] in
/-- The absolute value of a self-adjoint operator has its kernel. -/
theorem ker_cfc_abs {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    LinearMap.ker (cfc (fun x : ℝ => |x|) T).toLinearMap = LinearMap.ker T.toLinearMap := by
  have hA : IsSelfAdjoint (cfc (fun x : ℝ => |x|) T) := cfc_predicate _ T
  have hsq : cfc (fun x : ℝ => |x|) T * cfc (fun x : ℝ => |x|) T = T * T := by
    rw [← cfc_mul _ _ T]
    simp only [abs_mul_abs_self]
    rw [cfc_mul _ _ T, cfc_id' ℝ T]
  have key : ∀ A B : H →L[ℂ] H, IsSelfAdjoint A → A * A = B * B →
      ∀ v, B v = 0 → A v = 0 := by
    intro A B hA h v hv
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    nth_rw 1 [← hA.adjoint_eq]
    rw [adjoint_inner_left, ← mul_apply_eq_comp, h, mul_apply_eq_comp, hv, map_zero,
      inner_zero_right]
  ext v
  exact ⟨key _ _ hT hsq.symm v, key _ _ hA hsq v⟩

/-- A measure with the moments of `X* X` at the vectors has those of `X X*`, by the trace
property. -/
theorem sum_inner_mul_star_pow {X : H →L[ℂ] H} (hX : X ∈ StarSubalgebra.centralizer ℂ N)
    (hτ : ∀ A ∈ StarSubalgebra.centralizer ℂ N, ∀ B ∈ StarSubalgebra.centralizer ℂ N,
      ∑ i, inner ℂ (e i) ((A * B) (e i)) = ∑ i, inner ℂ (e i) ((B * A) (e i))) (n : ℕ) :
    ∑ i, inner ℂ (e i) (((X * star X) ^ n) (e i)) =
      ∑ i, inner ℂ (e i) (((star X * X) ^ n) (e i)) := by
  cases n with
  | zero => simp
  | succ n =>
    have h : ∀ m, (X * star X) ^ m * X = X * (star X * X) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', mul_assoc, ih, pow_succ']; simp only [mul_assoc]
    rw [pow_succ (X * star X), ← mul_assoc, h n,
      hτ (X * (star X * X) ^ n) (mul_mem hX (pow_mem (mul_mem (star_mem hX) hX) n))
        (star X) (star_mem hX),
      pow_succ' (star X * X), mul_assoc]

/-- An operator of the commutant and its adjoint have equally big supports. -/
theorem sum_norm_sq_orthogonal_ker_star {X : H →L[ℂ] H}
    (hX : X ∈ StarSubalgebra.centralizer ℂ N)
    (hτ : ∀ A ∈ StarSubalgebra.centralizer ℂ N, ∀ B ∈ StarSubalgebra.centralizer ℂ N,
      ∑ i, inner ℂ (e i) ((A * B) (e i)) = ∑ i, inner ℂ (e i) ((B * A) (e i))) :
    ∑ i, ‖(LinearMap.ker (star X).toLinearMap)ᗮ.starProjection (e i)‖ ^ 2 =
      ∑ i, ‖(LinearMap.ker X.toLinearMap)ᗮ.starProjection (e i)‖ ^ 2 := by
  obtain ⟨μ, hμ, ⟨R, hR⟩, h⟩ := exists_moments_eq (.star_mul_self X) e
  have h' : ∀ n : ℕ, ((∫ x, x ^ n ∂μ : ℝ) : ℂ) =
      ∑ i, inner ℂ (e i) (((X * star X) ^ n) (e i)) := fun n =>
    (h n).trans (sum_inner_mul_star_pow hX hτ n).symm
  have hker : ∀ Y : H →L[ℂ] H, LinearMap.ker (star Y * Y).toLinearMap =
      LinearMap.ker Y.toLinearMap := fun Y => by
    rw [star_eq_adjoint]; exact ker_adjoint_comp_self Y
  have hl := real_pos_eq_sum_norm_sq (.mul_star_self X) e hR h' continuous_abs abs_nonneg
  have hr := real_pos_eq_sum_norm_sq (.star_mul_self X) e hR h continuous_abs abs_nonneg
  simp only [ker_cfc_abs (.mul_star_self X), ker_cfc_abs (.star_mul_self X), hker X] at hl hr
  have hker' := hker (star X)
  rw [star_star] at hker'
  simp only [hker'] at hl
  rw [← hl, hr]

omit [CompleteSpace H] [Fintype ι] in
/-- The projection onto a smaller subspace is shorter. -/
theorem norm_starProjection_le_of_le {K L : Submodule ℂ H} [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (h : K ≤ L) (v : H) :
    ‖K.starProjection v‖ ≤ ‖L.starProjection v‖ := by
  conv_lhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K := L) v]
  rw [map_add, (Submodule.starProjection_apply_eq_zero_iff _).2
    (Submodule.orthogonal_le h (Lᗮ.starProjection_apply_mem v)), add_zero]
  exact K.norm_starProjection_apply_le _

/-- If an operator of the commutant, followed by the projection onto `L`, is injective on `K`,
then `K` is no bigger than `L`. -/
theorem sum_norm_sq_le_of_injOn {K L : Submodule ℂ H} [CompleteSpace K] [CompleteSpace L]
    (hK : K.starProjection ∈ StarSubalgebra.centralizer ℂ N)
    (hL : L.starProjection ∈ StarSubalgebra.centralizer ℂ N)
    {S : H →L[ℂ] H} (hS : S ∈ StarSubalgebra.centralizer ℂ N)
    (hτ : ∀ A ∈ StarSubalgebra.centralizer ℂ N, ∀ B ∈ StarSubalgebra.centralizer ℂ N,
      ∑ i, inner ℂ (e i) ((A * B) (e i)) = ∑ i, inner ℂ (e i) ((B * A) (e i)))
    (hinj : ∀ v ∈ K, L.starProjection (S v) = 0 → v = 0) :
    ∑ i, ‖K.starProjection (e i)‖ ^ 2 ≤ ∑ i, ‖L.starProjection (e i)‖ ^ 2 := by
  set X := L.starProjection * S * K.starProjection with hXdef
  have hX : LinearMap.ker X.toLinearMap = Kᗮ := by
    ext v
    show X v = 0 ↔ v ∈ Kᗮ
    rw [hXdef, mul_apply_eq_comp, mul_apply_eq_comp]
    refine ⟨fun h => (Submodule.starProjection_apply_eq_zero_iff _).1
      (hinj _ (K.starProjection_apply_mem v) h), fun h => ?_⟩
    rw [(Submodule.starProjection_apply_eq_zero_iff _).2 h, map_zero, map_zero]
  have hle : (LinearMap.ker (star X).toLinearMap)ᗮ ≤ L := by
    calc (LinearMap.ker (star X).toLinearMap)ᗮ ≤ Lᗮᗮ := Submodule.orthogonal_le fun v hv => by
          show star X v = 0
          rw [hXdef, star_mul, star_mul, (isSelfAdjoint_starProjection L).star_eq,
            mul_apply_eq_comp, mul_apply_eq_comp,
            (Submodule.starProjection_apply_eq_zero_iff _).2 hv, map_zero, map_zero]
      _ = L := Submodule.orthogonal_orthogonal L
  have h := sum_norm_sq_orthogonal_ker_star (mul_mem (mul_mem hL hS) hK) hτ
  calc ∑ i, ‖K.starProjection (e i)‖ ^ 2
      = ∑ i, ‖(LinearMap.ker X.toLinearMap)ᗮ.starProjection (e i)‖ ^ 2 := by
        simp only [hX, Submodule.orthogonal_orthogonal K]
    _ = ∑ i, ‖(LinearMap.ker (star X).toLinearMap)ᗮ.starProjection (e i)‖ ^ 2 := h.symm
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_starProjection_le_of_le hle _) 2

omit [Fintype ι] in
/-- Off the kernel of the positive part of a self-adjoint operator the form is positive. -/
theorem eq_zero_of_re_inner_nonpos {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {v : H}
    (hv : v ∈ (LinearMap.ker (cfc (fun x : ℝ => max x 0) T).toLinearMap)ᗮ)
    (h : (inner ℂ v (T v)).re ≤ 0) : v = 0 := by
  set A := cfc (fun x : ℝ => max x 0) T
  set B := cfc (fun x : ℝ => max (-x) 0) T
  set R := cfc (fun x : ℝ => Real.sqrt (max x 0)) T
  have hA : A = R * R := by
    rw [← cfc_mul _ _ T]
    exact cfc_congr fun x _ => (Real.mul_self_sqrt (le_max_right x 0)).symm
  have hBA : B * A = 0 := by
    rw [← cfc_mul _ _ T, ← cfc_zero (R := ℝ) T]
    exact cfc_congr fun x _ => by
      rcases le_total x 0 with hx | hx <;> simp [hx]
  have hsplit : A - B = T := by
    rw [← cfc_sub _ _ T]
    conv_rhs => rw [← cfc_id' ℝ T]
    exact cfc_congr fun x _ => max_zero_sub_max_neg_zero_eq_self x
  have hBv : B v = 0 := by
    rw [show LinearMap.ker A.toLinearMap = A.ker from rfl, orthogonal_ker,
      (cfc_predicate (fun x : ℝ => max x 0) T : IsSelfAdjoint A).adjoint_eq] at hv
    exact closure_minimal (t := {w | B w = 0})
      (fun w hw => by
        obtain ⟨u, hu⟩ := hw
        show B w = 0
        rw [← hu]
        exact DFunLike.congr_fun hBA u)
      (isClosed_eq B.continuous continuous_const) hv
  have hR : IsSelfAdjoint R := cfc_predicate _ T
  rw [← hsplit, sub_apply, hBv, sub_zero, hA, mul_apply_eq_comp] at h
  nth_rw 1 [← hR.adjoint_eq] at h
  rw [adjoint_inner_right, inner_self_eq_norm_sq_to_K] at h
  have h0 : ‖R v‖ ^ 2 ≤ 0 := by norm_cast at h
  have hAv : A v = 0 := by
    rw [hA, mul_apply_eq_comp, norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h0 (sq_nonneg _))), map_zero]
  exact inner_self_eq_zero.1 (hv v hAv)

/-- Where the positive part of a self-adjoint operator vanishes the form is not positive. -/
theorem re_inner_nonpos_of_cfc_max_eq_zero {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {w : H}
    (hw : cfc (fun x : ℝ => max x 0) T w = 0) : (inner ℂ w (T w)).re ≤ 0 := by
  set R := cfc (fun x : ℝ => Real.sqrt (max (-x) 0)) T
  have hR : IsSelfAdjoint R := cfc_predicate _ T
  have hsplit : T = cfc (fun x : ℝ => max x 0) T - R * R := by
    rw [← cfc_mul _ _ T, ← cfc_sub _ _ T]
    conv_lhs => rw [← cfc_id' ℝ T]
    exact cfc_congr fun x _ => by
      rw [Real.mul_self_sqrt (le_max_right _ _), max_zero_sub_max_neg_zero_eq_self]
  rw [hsplit, sub_apply, hw, zero_sub, inner_neg_right, mul_apply_eq_comp]
  nth_rw 1 [← hR.adjoint_eq]
  rw [adjoint_inner_right, inner_self_eq_norm_sq_to_K, Complex.neg_re, neg_nonpos]
  exact le_of_le_of_eq (sq_nonneg ‖R w‖) (by norm_cast)

/-- The mass of the positive reals cannot grow under a congruence by an operator of the
commutant. -/
theorem real_Ioi_le_of_congr {T S : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hTN : T ∈ StarSubalgebra.centralizer ℂ N) (hS : S ∈ StarSubalgebra.centralizer ℂ N)
    (hτ : ∀ A ∈ StarSubalgebra.centralizer ℂ N, ∀ B ∈ StarSubalgebra.centralizer ℂ N,
      ∑ i, inner ℂ (e i) ((A * B) (e i)) = ∑ i, inner ℂ (e i) ((B * A) (e i)))
    {μ μ' : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {R R' : ℝ}
    (hR : μ (Icc (-R) R)ᶜ = 0) (hR' : μ' (Icc (-R') R')ᶜ = 0)
    (h : ∀ n : ℕ, ((∫ x, x ^ n ∂μ : ℝ) : ℂ) = ∑ i, inner ℂ (e i) ((T ^ n) (e i)))
    (h' : ∀ n : ℕ, ((∫ x, x ^ n ∂μ' : ℝ) : ℂ) =
      ∑ i, inner ℂ (e i) (((star S * T * S) ^ n) (e i))) :
    μ'.real (Ioi 0) ≤ μ.real (Ioi 0) := by
  have hT' : IsSelfAdjoint (star S * T * S) := hT.conjugate' S
  have hpos : Ioi (0 : ℝ) = {x | 0 < max x 0} := by ext x; simp
  have hc : Continuous fun x : ℝ => max x 0 := by fun_prop
  rw [hpos, real_pos_eq_sum_norm_sq hT' e hR' h' hc fun x => le_max_right x 0,
    real_pos_eq_sum_norm_sq hT e hR h hc fun x => le_max_right x 0]
  set A := cfc (fun x : ℝ => max x 0) T
  have : CompleteSpace (LinearMap.ker A.toLinearMap) := A.isClosed_ker.completeSpace_coe
  refine sum_norm_sq_le_of_injOn (starProjection_orthogonal_ker_mem (cfc_mem_centralizer
    (mul_mem (mul_mem (star_mem hS) hTN) hS) _)) (starProjection_orthogonal_ker_mem
    (cfc_mem_centralizer hTN _)) hS hτ fun v hv h0 => eq_zero_of_re_inner_nonpos hT' hv ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
  refine re_inner_nonpos_of_cfc_max_eq_zero hT (w := S v) ?_
  have := (Submodule.starProjection_apply_eq_zero_iff _).1 h0
  rwa [Submodule.orthogonal_orthogonal] at this

/-- A congruence by an injective operator of the commutant keeps the mass of the positive
reals. -/
theorem real_Ioi_eq_of_congr_injective {T S : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hTN : T ∈ StarSubalgebra.centralizer ℂ N) (hS : S ∈ StarSubalgebra.centralizer ℂ N)
    (hinj : Function.Injective S)
    (hτ : ∀ A ∈ StarSubalgebra.centralizer ℂ N, ∀ B ∈ StarSubalgebra.centralizer ℂ N,
      ∑ i, inner ℂ (e i) ((A * B) (e i)) = ∑ i, inner ℂ (e i) ((B * A) (e i)))
    {μ μ' : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {R R' : ℝ}
    (hR : μ (Icc (-R) R)ᶜ = 0) (hR' : μ' (Icc (-R') R')ᶜ = 0)
    (h : ∀ n : ℕ, ((∫ x, x ^ n ∂μ : ℝ) : ℂ) = ∑ i, inner ℂ (e i) ((T ^ n) (e i)))
    (h' : ∀ n : ℕ, ((∫ x, x ^ n ∂μ' : ℝ) : ℂ) =
      ∑ i, inner ℂ (e i) (((star S * T * S) ^ n) (e i))) :
    μ'.real (Ioi 0) = μ.real (Ioi 0) := by
  refine le_antisymm (real_Ioi_le_of_congr hT hTN hS hτ hR hR' h h') ?_
  have hT' : IsSelfAdjoint (star S * T * S) := hT.conjugate' S
  have hpos : Ioi (0 : ℝ) = {x | 0 < max x 0} := by ext x; simp
  have hc : Continuous fun x : ℝ => max x 0 := by fun_prop
  rw [hpos, real_pos_eq_sum_norm_sq hT' e hR' h' hc fun x => le_max_right x 0,
    real_pos_eq_sum_norm_sq hT e hR h hc fun x => le_max_right x 0]
  set A := cfc (fun x : ℝ => max x 0) T
  set A' := cfc (fun x : ℝ => max x 0) (star S * T * S)
  have : CompleteSpace (LinearMap.ker A.toLinearMap) := A.isClosed_ker.completeSpace_coe
  have : CompleteSpace (LinearMap.ker A'.toLinearMap) := A'.isClosed_ker.completeSpace_coe
  set K := (LinearMap.ker A.toLinearMap)ᗮ
  set K' := (LinearMap.ker A'.toLinearMap)ᗮ
  have hK : K.starProjection ∈ StarSubalgebra.centralizer ℂ N :=
    starProjection_orthogonal_ker_mem (cfc_mem_centralizer hTN _)
  have hK' : K'.starProjection ∈ StarSubalgebra.centralizer ℂ N :=
    starProjection_orthogonal_ker_mem (cfc_mem_centralizer
      (mul_mem (mul_mem (star_mem hS) hTN) hS) _)
  -- The vectors that `S` carries into `K` form a subspace no smaller than `K`.
  set X := Kᗮ.starProjection * S
  have hX : X ∈ StarSubalgebra.centralizer ℂ N := by
    refine mul_mem ?_ hS
    rw [Submodule.starProjection_orthogonal']
    exact sub_mem (one_mem _) hK
  set P := LinearMap.ker X.toLinearMap
  have : CompleteSpace P := X.isClosed_ker.completeSpace_coe
  have hP : P.starProjection ∈ StarSubalgebra.centralizer ℂ N := by
    have h₀ := starProjection_orthogonal_ker_mem hX
    rw [Submodule.starProjection_orthogonal'] at h₀
    simpa using sub_mem (one_mem _) h₀
  have hmem : ∀ v ∈ P, S v ∈ K := fun v (hv : Kᗮ.starProjection (S v) = 0) => by
    have := (Submodule.starProjection_apply_eq_zero_iff _).1 hv
    rwa [Submodule.orthogonal_orthogonal] at this
  have hKP : ∑ i, ‖K.starProjection (e i)‖ ^ 2 ≤ ∑ i, ‖P.starProjection (e i)‖ ^ 2 := by
    have hstar := sum_norm_sq_orthogonal_ker_star hX hτ
    have hle : (LinearMap.ker (star X).toLinearMap)ᗮ ≤ Kᗮ := by
      refine (Submodule.orthogonal_le fun v hv => ?_).trans_eq rfl
      show star X v = 0
      rw [star_mul, (isSelfAdjoint_starProjection _).star_eq, mul_apply_eq_comp,
        (Submodule.starProjection_apply_eq_zero_iff _).2
          (show v ∈ Kᗮᗮ by rwa [Submodule.orthogonal_orthogonal]), map_zero]
    have hsum : ∀ (U : Submodule ℂ H) [U.HasOrthogonalProjection],
        ∑ i, ‖U.starProjection (e i)‖ ^ 2 + ∑ i, ‖Uᗮ.starProjection (e i)‖ ^ 2 =
          ∑ i, ‖e i‖ ^ 2 := fun U _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (U.norm_sq_eq_add_norm_sq_starProjection (e i)).symm
    have hle' : ∑ i, ‖(LinearMap.ker (star X).toLinearMap)ᗮ.starProjection (e i)‖ ^ 2 ≤
        ∑ i, ‖Kᗮ.starProjection (e i)‖ ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_starProjection_le_of_le hle _) 2
    linarith [hsum K, hsum P]
  refine hKP.trans (sum_norm_sq_le_of_injOn hP hK' (one_mem _) hτ fun v hv h0 => ?_)
  refine hinj ((eq_zero_of_re_inner_nonpos hT (hmem v hv) ?_).trans (map_zero S).symm)
  change K'.starProjection v = 0 at h0
  have hw := (Submodule.starProjection_apply_eq_zero_iff _).1 h0
  rw [Submodule.orthogonal_orthogonal] at hw
  have := re_inner_nonpos_of_cfc_max_eq_zero hT' (w := v) hw
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right] at this

/-- An isotropic invariant subspace and the mass of the positive reals together are at most the
whole. -/
theorem real_Ioi_add_le_of_isotropic {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hTN : T ∈ StarSubalgebra.centralizer ℂ N)
    (hτ : ∀ A ∈ StarSubalgebra.centralizer ℂ N, ∀ B ∈ StarSubalgebra.centralizer ℂ N,
      ∑ i, inner ℂ (e i) ((A * B) (e i)) = ∑ i, inner ℂ (e i) ((B * A) (e i)))
    {L : Submodule ℂ H} [CompleteSpace L]
    (hL : L.starProjection ∈ StarSubalgebra.centralizer ℂ N)
    (hiso : ∀ v ∈ L, inner ℂ v (T v) = 0)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ} (hR : μ (Icc (-R) R)ᶜ = 0)
    (h : ∀ n : ℕ, ((∫ x, x ^ n ∂μ : ℝ) : ℂ) = ∑ i, inner ℂ (e i) ((T ^ n) (e i))) :
    μ.real (Ioi 0) + ∑ i, ‖L.starProjection (e i)‖ ^ 2 ≤ ∑ i, ‖e i‖ ^ 2 := by
  have hpos : Ioi (0 : ℝ) = {x | 0 < max x 0} := by ext x; simp
  rw [hpos, real_pos_eq_sum_norm_sq hT e hR h (by fun_prop) fun x => le_max_right x 0]
  set A := cfc (fun x : ℝ => max x 0) T
  have : CompleteSpace (LinearMap.ker A.toLinearMap) := A.isClosed_ker.completeSpace_coe
  have hL' : Lᗮ.starProjection ∈ StarSubalgebra.centralizer ℂ N := by
    rw [Submodule.starProjection_orthogonal']
    exact sub_mem (one_mem _) hL
  have hle := sum_norm_sq_le_of_injOn (e := e)
    (starProjection_orthogonal_ker_mem (cfc_mem_centralizer hTN _)) hL' (one_mem _) hτ
    fun v hv h0 => eq_zero_of_re_inner_nonpos hT hv (le_of_eq ?_)
  · refine (add_le_add_left hle _).trans_eq ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [L.norm_sq_eq_add_norm_sq_starProjection (e i)]; ring
  · change Lᗮ.starProjection v = 0 at h0
    have hvL := (Submodule.starProjection_apply_eq_zero_iff _).1 h0
    rw [Submodule.orthogonal_orthogonal] at hvL
    rw [hiso v hvL, Complex.zero_re]

/-- The masses of the positive and of the negative reals add up to the size of the support. -/
theorem real_Ioi_add_real_Iio {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ} (hR : μ (Icc (-R) R)ᶜ = 0)
    (h : ∀ n : ℕ, ((∫ x, x ^ n ∂μ : ℝ) : ℂ) = ∑ i, inner ℂ (e i) ((T ^ n) (e i))) :
    μ.real (Ioi 0) + μ.real (Iio 0) =
      ∑ i, ‖(LinearMap.ker T.toLinearMap)ᗮ.starProjection (e i)‖ ^ 2 := by
  have habs := real_pos_eq_sum_norm_sq hT e hR h continuous_abs abs_nonneg
  simp only [ker_cfc_abs hT] at habs
  rw [← habs, ← measureReal_union (Ioi_disjoint_Iio_same) measurableSet_Iio]
  congr 1
  ext x
  simp

end TopologicalFour.LTwo

end
