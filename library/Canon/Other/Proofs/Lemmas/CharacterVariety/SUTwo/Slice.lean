import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Deformation
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A linear slice for conjugation of tuples in `SU(2)`

For a tuple `A` with no common centraliser but the scalars, the tuples `τ` with
`∑ Re tr ([X, τₚ] Aₚ†) = 0` for all `X` in `su(2)` meet every nearby conjugacy class, at a point
of best approximation to `A`, and meet it once near `A`.
-/

noncomputable section

open Matrix Filter
open scoped Matrix.Norms.Operator Topology ContDiff

namespace Canon.CharacterVariety

variable {ι : Type*} [Fintype ι]

/-- `SU(2)` is compact. -/
theorem compactSpace_suTwo : CompactSpace (specialUnitaryGroup (Fin 2) ℂ) := by
  refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin 2 => isCompact_univ_pi fun _ : Fin 2 =>
      isCompact_closedBall (0 : ℂ) 1) ?_ fun M hM i _ j _ => ?_)
  · have : (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
        {M | star M * M = 1} ∩ {M | M.det = 1} := by
      ext M; simp [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff']
    rw [this]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · rw [mem_closedBall_zero_iff]
    exact entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.1 hM).1 i j

/-- The pairing `∑ Re tr ([X, τₚ] Aₚ†)` of coordinates of `X` with a tuple `τ`. -/
def sliceForm (A : ι → specialUnitaryGroup (Fin 2) ℂ) :
    (ι → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun τ r => ∑ p, (Matrix.trace ((ofCoords r * τ p - τ p * ofCoords r) *
      star (A p : Matrix (Fin 2) (Fin 2) ℂ))).re)
    (fun τ τ' r => by
      simp only [Pi.add_apply, mul_add, add_mul, sub_mul, trace_sub, trace_add, Complex.add_re,
        Complex.sub_re, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring)
    (fun c τ r => by
      simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, trace_smul,
        Complex.smul_re, Finset.smul_sum])
    (fun τ r r' => by
      simp only [ofCoords_add, mul_add, add_mul, sub_mul, trace_sub, trace_add, Complex.add_re,
        Complex.sub_re, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring)
    (fun c τ r => by
      simp only [ofCoords_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, trace_smul,
        Complex.smul_re, Finset.smul_sum])

theorem sliceForm_apply (A : ι → specialUnitaryGroup (Fin 2) ℂ)
    (τ : ι → Matrix (Fin 2) (Fin 2) ℂ) (r : Fin 3 → ℝ) :
    sliceForm A τ r = ∑ p, (Matrix.trace ((ofCoords r * τ p - τ p * ofCoords r) *
      star (A p : Matrix (Fin 2) (Fin 2) ℂ))).re := rfl

/-- The three equations of the slice at `A`. -/
def sliceMap (A : ι → specialUnitaryGroup (Fin 2) ℂ) :
    (ι → Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] Fin 3 → ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.pi fun m => (sliceForm A).flip (Pi.single m 1))

theorem sliceMap_apply (A : ι → specialUnitaryGroup (Fin 2) ℂ)
    (τ : ι → Matrix (Fin 2) (Fin 2) ℂ) (m : Fin 3) :
    sliceMap A τ m = sliceForm A τ (Pi.single m 1) := rfl

theorem sliceForm_eq_sum (A : ι → specialUnitaryGroup (Fin 2) ℂ)
    (τ : ι → Matrix (Fin 2) (Fin 2) ℂ) (r : Fin 3 → ℝ) :
    sliceForm A τ r = ∑ m, r m * sliceMap A τ m := by
  conv_lhs => rw [pi_eq_sum_univ' r]
  simp [map_sum, sliceMap_apply]

/-- The linearised conjugation of a tuple `τ`, moved by `K`, read in the slice equations. -/
def orbitSlice (A : ι → specialUnitaryGroup (Fin 2) ℂ) (τ : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (K : Matrix (Fin 2) (Fin 2) ℂ) : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
  (sliceMap A).comp (LinearMap.toContinuousLinearMap
    (LinearMap.pi fun p => (LinearMap.mulRight ℝ K).comp
      ((LinearMap.mulRight ℝ (τ p) - LinearMap.mulLeft ℝ (τ p)).comp
        ofCoordsCLM.toLinearMap)))

theorem orbitSlice_apply (A : ι → specialUnitaryGroup (Fin 2) ℂ)
    (τ : ι → Matrix (Fin 2) (Fin 2) ℂ) (K : Matrix (Fin 2) (Fin 2) ℂ) (r : Fin 3 → ℝ) :
    orbitSlice A τ K r = sliceMap A fun p => (ofCoords r * τ p - τ p * ofCoords r) * K := rfl

theorem continuous_orbitSlice (A : ι → specialUnitaryGroup (Fin 2) ℂ) :
    Continuous fun q : (ι → Matrix (Fin 2) (Fin 2) ℂ) × Matrix (Fin 2) (Fin 2) ℂ =>
      orbitSlice A q.1 q.2 := by
  refine continuous_clm_apply.2 fun r => ?_
  simp only [orbitSlice_apply]
  fun_prop

/-- A tuple has no common centraliser but the scalars. -/
def IsIrreducibleTuple (A : ι → specialUnitaryGroup (Fin 2) ℂ) : Prop :=
  ∀ X, IsSUTwoMatrix X →
    (∀ p, X * (A p : Matrix (Fin 2) (Fin 2) ℂ) = (A p : Matrix (Fin 2) (Fin 2) ℂ) * X) → X = 0

variable {A : ι → specialUnitaryGroup (Fin 2) ℂ}

/-- The tuple of matrices of a tuple in `SU(2)`. -/
def tupleCoe (τ : ι → specialUnitaryGroup (Fin 2) ℂ) : ι → Matrix (Fin 2) (Fin 2) ℂ :=
  fun p => τ p

theorem injective_orbitSlice_self (hA : IsIrreducibleTuple A)
    {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : K = 1 ∨ K = -1) :
    Function.Injective (orbitSlice A (tupleCoe A) K) := by
  refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
  have h0 : sliceMap A (fun p => ofCoords r * tupleCoe A p - tupleCoe A p * ofCoords r) = 0 := by
    rw [orbitSlice_apply] at hr
    rcases hK with rfl | rfl
    · simpa using hr
    · rw [← neg_eq_zero, ← map_neg, ← hr]
      congr 1
      funext p
      simp
  have h1 := sliceForm_eq_sum A
    (fun p => ofCoords r * tupleCoe A p - tupleCoe A p * ofCoords r) r
  rw [h0, sliceForm_apply] at h1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h1
  set X := ofCoords r
  have hX : star X = -X := (isSUTwoMatrix_ofCoords r).1
  let Z := fun p => X * tupleCoe A p - tupleCoe A p * X
  have hterm : ∀ p, (Matrix.trace ((X * Z p - Z p * X) * star (A p : Matrix (Fin 2) (Fin 2) ℂ))).re
      =
      -∑ i, ∑ j, Complex.normSq (Z p i j) := fun p => by
    have e : Matrix.trace ((X * Z p - Z p * X) * star (A p : Matrix (Fin 2) (Fin 2) ℂ)) =
        -Matrix.trace (Z p * star (Z p)) := by
      simp only [Z, tupleCoe, star_sub, star_mul, hX, mul_neg, neg_mul, sub_neg_eq_add, sub_mul,
        mul_sub, mul_add, trace_sub, trace_add, trace_neg, mul_assoc]
      rw [trace_mul_comm X, trace_mul_comm X]
      simp only [mul_assoc]
      ring
    rw [e, trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply, Complex.normSq_apply]
  rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_neg_distrib, neg_eq_zero] at h1
  have hz : ∀ p, Z p = 0 := fun p => by
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _).1 h1 p
      (Finset.mem_univ p)
    ext i j
    exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Complex.normSq_nonneg _).1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _).1 h2 i (Finset.mem_univ i)) j
      (Finset.mem_univ j))
  have hX0 : X = 0 := hA X (isSUTwoMatrix_ofCoords r) fun p => sub_eq_zero.1 (hz p)
  rw [← toCoords_ofCoords r, show ofCoords r = 0 from hX0, map_zero]

/-- Near `A` the linearised conjugation is transverse to the slice, and two points of the slice
are conjugate only when equal. -/
theorem exists_slice_nhds (hA : IsIrreducibleTuple A) :
    ∃ O : Set (ι → Matrix (Fin 2) (Fin 2) ℂ), IsOpen O ∧ tupleCoe A ∈ O ∧
      (∀ τ ∈ O, Function.Injective (orbitSlice A τ 1)) ∧
      ∀ τ₁ τ₂ : ι → specialUnitaryGroup (Fin 2) ℂ, tupleCoe τ₁ ∈ O → tupleCoe τ₂ ∈ O →
        ∀ k : specialUnitaryGroup (Fin 2) ℂ, (∀ p, k * τ₁ p = τ₂ p * k) →
          sliceMap A (tupleCoe τ₁) = sliceMap A (tupleCoe τ₂) → τ₁ = τ₂ := by
  have := compactSpace_suTwo
  have hinj : ∀ K : Matrix (Fin 2) (Fin 2) ℂ, IsOpen {q : (ι → Matrix (Fin 2) (Fin 2) ℂ) ×
      Matrix (Fin 2) (Fin 2) ℂ | Function.Injective (orbitSlice A q.1 q.2)} := fun _ =>
    ContinuousLinearMap.isOpen_injective.preimage (continuous_orbitSlice A)
  let M₂ := ι → Matrix (Fin 2) (Fin 2) ℂ
  have hev : ∀ᶠ q : M₂ × M₂ in 𝓝 (tupleCoe A, tupleCoe A), Function.Injective (orbitSlice A q.1 1) ∧
      ∀ k ∈ (Set.univ : Set (specialUnitaryGroup (Fin 2) ℂ)),
        (∀ p, (k : Matrix (Fin 2) (Fin 2) ℂ) * q.1 p = q.2 p * (k : Matrix (Fin 2) (Fin 2) ℂ)) →
          Function.Injective (orbitSlice A q.1 (star (k : Matrix (Fin 2) (Fin 2) ℂ))) := by
    refine Eventually.and ?_ (isCompact_univ.eventually_forall_of_forall_eventually fun k _ => ?_)
    · have hc : Continuous fun q : M₂ × M₂ => (q.1, (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by fun_prop
      exact (hc.continuousAt (x := (tupleCoe A, tupleCoe A))).preimage_mem_nhds
        ((hinj 1).mem_nhds (x := (tupleCoe A, 1)) (injective_orbitSlice_self hA (.inl rfl)))
    · by_cases hk : ∀ p, (k : Matrix (Fin 2) (Fin 2) ℂ) * tupleCoe A p =
          tupleCoe A p * (k : Matrix (Fin 2) (Fin 2) ℂ)
      · have hs : star (k : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨
            star (k : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
          have h0 := hA _ (isSUTwoMatrix_ofCoords (toCoords (k : Matrix (Fin 2) (Fin 2) ℂ)))
            fun p => by
              have := hk p
              rw [suTwo_eq_re_add k] at this
              simpa [add_mul, mul_add, tupleCoe] using this
          have hr := suTwo_eq_re_add k
          rw [h0, add_zero] at hr
          have hd := suTwo_sq_add k
          have hc : toCoords (k : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
            rw [← toCoords_ofCoords (toCoords (k : Matrix (Fin 2) (Fin 2) ℂ)), h0, map_zero]
          simp [hc, sq_eq_one_iff] at hd
          rcases hd with hd | hd <;> rw [hr, hd] <;> simp
        have hmap : Continuous fun z : (M₂ × M₂) × specialUnitaryGroup (Fin 2) ℂ =>
            (z.1.1, star (z.2 : Matrix (Fin 2) (Fin 2) ℂ)) := by fun_prop
        filter_upwards [hmap.continuousAt.eventually
          ((hinj 1).mem_nhds (injective_orbitSlice_self hA hs))] with z hz _ using hz
      · push Not at hk
        obtain ⟨p, hp⟩ := hk
        have : IsOpen {z : (M₂ × M₂) × specialUnitaryGroup (Fin 2) ℂ |
            (z.2 : Matrix (Fin 2) (Fin 2) ℂ) * z.1.1 p ≠
              z.1.2 p * (z.2 : Matrix (Fin 2) (Fin 2) ℂ)} :=
          isOpen_ne_fun (by fun_prop) (by fun_prop)
        filter_upwards [this.mem_nhds hp] with z hz h using absurd (h p) hz
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨O, hOsub, hO, hAO⟩ := mem_nhds_iff.1 (Filter.inter_mem hU hV)
  refine ⟨O, hO, hAO, fun τ hτ => (hUV (a := (τ, τ)) ⟨(hOsub hτ).1, (hOsub hτ).2⟩).1,
    fun τ₁ τ₂ h₁ h₂ k hk hS => ?_⟩
  have hkm : ∀ p, (k : Matrix (Fin 2) (Fin 2) ℂ) * tupleCoe τ₁ p =
      tupleCoe τ₂ p * (k : Matrix (Fin 2) (Fin 2) ℂ) := fun p => congrArg Subtype.val (hk p)
  have hi := (hUV (a := (tupleCoe τ₁, tupleCoe τ₂)) ⟨(hOsub h₁).1, (hOsub h₂).2⟩).2 k trivial hkm
  set r := toCoords (k : Matrix (Fin 2) (Fin 2) ℂ) with hr
  have hdiff : ∀ p, tupleCoe τ₂ p - tupleCoe τ₁ p =
      (ofCoords r * tupleCoe τ₁ p - tupleCoe τ₁ p * ofCoords r) *
        star (k : Matrix (Fin 2) (Fin 2) ℂ) := fun p => by
    have e : ofCoords r * tupleCoe τ₁ p - tupleCoe τ₁ p * ofCoords r =
        (k : Matrix (Fin 2) (Fin 2) ℂ) * tupleCoe τ₁ p -
          tupleCoe τ₁ p * (k : Matrix (Fin 2) (Fin 2) ℂ) := by
      conv_rhs => rw [suTwo_eq_re_add k]
      simp [add_mul, mul_add, hr]
    rw [e, hkm p, ← sub_mul, mul_assoc, self_mul_star_suTwo, mul_one]
  have hr0 : r = 0 := by
    refine hi ?_
    rw [map_zero, orbitSlice_apply, ← funext hdiff,
      show (fun p => tupleCoe τ₂ p - tupleCoe τ₁ p) = tupleCoe τ₂ - tupleCoe τ₁ from rfl,
      map_sub, hS, sub_self]
  funext p
  refine Subtype.ext (sub_eq_zero.1 ?_).symm
  show tupleCoe τ₂ p - tupleCoe τ₁ p = 0
  rw [hdiff p, hr0, ofCoords_zero, zero_mul, mul_zero, sub_zero, zero_mul]

/-- The real part of the trace of an element of `SU(2)` is at most two, with equality at one
alone. -/
theorem re_trace_suTwo_lt {U : specialUnitaryGroup (Fin 2) ℂ} (h : U ≠ 1) :
    (Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)).re < 2 := by
  have hd := suTwo_sq_add U
  have hs : (Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)).re =
      2 * ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re := by
    rw [trace_fin_two, (suTwo_apply U).1]; simp; ring
  rw [hs]
  by_contra hlt
  push Not at hlt
  have hw : ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re = 1 := by
    nlinarith [Finset.sum_nonneg (s := Finset.univ) fun i _ =>
      sq_nonneg (toCoords (U : Matrix (Fin 2) (Fin 2) ℂ) i)]
  rw [hw] at hd
  have hc : toCoords (U : Matrix (Fin 2) (Fin 2) ℂ) = 0 := funext fun i =>
    pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1
      (by linarith : ∑ i, toCoords (U : Matrix (Fin 2) (Fin 2) ℂ) i ^ 2 = 0) i (Finset.mem_univ i))
  exact h (Subtype.ext (by rw [suTwo_eq_re_add U, hw, hc]; simp))

/-- The tuple of matrices of a conjugated tuple. -/
def conjTuple (k : specialUnitaryGroup (Fin 2) ℂ) (τ : ι → specialUnitaryGroup (Fin 2) ℂ) :
    ι → Matrix (Fin 2) (Fin 2) ℂ :=
  fun p => (k : Matrix (Fin 2) (Fin 2) ℂ) * (τ p : Matrix (Fin 2) (Fin 2) ℂ) *
    star (k : Matrix (Fin 2) (Fin 2) ℂ)

/-- The agreement `∑ Re tr (τₚ Aₚ†)` of a tuple of matrices with `A`. -/
def agreement (A : ι → specialUnitaryGroup (Fin 2) ℂ) :
    (ι → Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (∑ p, Complex.reLm ∘ₗ Matrix.traceLinearMap (Fin 2) ℝ ℂ ∘ₗ
    LinearMap.mulRight ℝ (star (A p : Matrix (Fin 2) (Fin 2) ℂ)) ∘ₗ LinearMap.proj p)

theorem agreement_apply (τ : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    agreement A τ =
      ∑ p, (Matrix.trace (τ p * star (A p : Matrix (Fin 2) (Fin 2) ℂ))).re := by
  simp [agreement]

omit [Fintype ι] in
theorem continuous_conjTuple :
    Continuous fun z : (ι → specialUnitaryGroup (Fin 2) ℂ) × specialUnitaryGroup (Fin 2) ℂ =>
      conjTuple z.2 z.1 :=
  continuous_pi fun p =>
    ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_subtype_val.comp ((continuous_apply p).comp continuous_fst))).mul
      (starCLM.continuous.comp (continuous_subtype_val.comp continuous_snd))

/-- The first variation of the agreement along conjugation is the slice form. -/
theorem sliceMap_conjTuple_eq_zero {k : specialUnitaryGroup (Fin 2) ℂ}
    {τ : ι → specialUnitaryGroup (Fin 2) ℂ}
    (hk : ∀ l, agreement A (conjTuple l τ) ≤ agreement A (conjTuple k τ)) :
    sliceMap A (conjTuple k τ) = 0 := by
  set κ := conjTuple k τ with hκ
  have hn : HasFDerivAt (fun r => (nearOne r : Matrix (Fin 2) (Fin 2) ℂ)) ofCoordsCLM 0 := by
    have := ((contDiffAt_nearOne (s := 0) (by simp)).differentiableAt (by simp)).hasFDerivAt
    exact this.congr_fderiv (ContinuousLinearMap.ext fderiv_nearOne_zero)
  have hns : HasFDerivAt (fun r => star (nearOne r : Matrix (Fin 2) (Fin 2) ℂ))
      (starCLM.comp ofCoordsCLM) 0 := starCLM.hasFDerivAt.comp 0 hn
  have hf := (agreement A).hasFDerivAt.comp 0
    (hasFDerivAt_pi.2 fun p => (hn.mul_const' (κ p)).mul' hns)
  have hmax : IsLocalMax (fun r => agreement A fun p =>
      (nearOne r : Matrix (Fin 2) (Fin 2) ℂ) * κ p *
        star (nearOne r : Matrix (Fin 2) (Fin 2) ℂ)) 0 := by
    refine Eventually.of_forall fun r => ?_
    simp only [nearOne_zero, Submonoid.coe_one, one_mul, star_one, mul_one]
    refine le_of_eq_of_le ?_ (hk (nearOne r * k))
    congr 1
    funext p
    simp [hκ, conjTuple, star_mul, mul_assoc]
  have hz := hmax.hasFDerivAt_eq_zero hf
  funext m
  have hm : agreement A (fun p =>
      (nearOne 0 : Matrix (Fin 2) (Fin 2) ℂ) * κ p * star (ofCoords (Pi.single m 1)) +
        ofCoords (Pi.single m 1) * κ p * star (nearOne 0 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 :=
    DFunLike.congr_fun hz (Pi.single m 1)
  rw [agreement_apply] at hm
  rw [sliceMap_apply, sliceForm_apply, Pi.zero_apply]
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) hm
  simp [nearOne_zero, star_one, (isSUTwoMatrix_ofCoords _).1, add_mul, sub_eq_add_neg]
  ring

/-- At `A` no conjugate agrees with `A` better than `A` itself, and only `A` as well. -/
theorem agreement_conjTuple_lt {k : specialUnitaryGroup (Fin 2) ℂ}
    (hk : conjTuple k A ≠ tupleCoe A) :
    agreement A (conjTuple k A) < agreement A (conjTuple 1 A) := by
  rw [agreement_apply, agreement_apply]
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hk
  have hone : ∀ p, (Matrix.trace (conjTuple 1 A p *
      star (A p : Matrix (Fin 2) (Fin 2) ℂ))).re = 2 := fun p => by
    simp [conjTuple, self_mul_star_suTwo]
  refine Finset.sum_lt_sum (fun q _ => ?_) ⟨p, Finset.mem_univ p, ?_⟩
  · rw [hone]
    by_cases hq : k * A q * k⁻¹ * (A q)⁻¹ = 1
    · have e : conjTuple k A q * star (A q : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
        congrArg Subtype.val hq
      rw [e]; simp
    · exact (re_trace_suTwo_lt hq).le
  · rw [hone]
    refine re_trace_suTwo_lt (U := k * A p * k⁻¹ * (A p)⁻¹) fun hq => hp ?_
    exact congrArg Subtype.val (mul_inv_eq_one.1 hq)

/-- If a continuous function of tuples is maximal on the orbit of `A` only at `A`, conjugates of
nearby tuples with a larger value than theirs are near `A`. -/
theorem eventually_conj_mem {L : (ι → Matrix (Fin 2) (Fin 2) ℂ) → ℝ} (hL : Continuous L)
    (hlt : ∀ k, conjTuple k A ≠ tupleCoe A → L (conjTuple k A) < L (conjTuple 1 A))
    {O : Set (ι → Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O) (hAO : tupleCoe A ∈ O) :
    ∀ᶠ τ in 𝓝 A, ∀ k ∈ (Set.univ : Set (specialUnitaryGroup (Fin 2) ℂ)),
      L (conjTuple 1 τ) ≤ L (conjTuple k τ) → conjTuple k τ ∈ O := by
  have := compactSpace_suTwo
  refine isCompact_univ.eventually_forall_of_forall_eventually fun k _ => ?_
  have hc := continuous_conjTuple (ι := ι)
  have h₁ : Continuous fun z : (ι → specialUnitaryGroup (Fin 2) ℂ) ×
      specialUnitaryGroup (Fin 2) ℂ => conjTuple 1 z.1 :=
    continuous_pi fun p => (continuous_const.mul
      (continuous_subtype_val.comp ((continuous_apply p).comp continuous_fst))).mul continuous_const
  by_cases hk : conjTuple k A = tupleCoe A
  · exact Filter.mem_of_superset ((hO.preimage hc).mem_nhds (x := (A, k))
      (by rw [Set.mem_preimage, hk]; exact hAO)) fun z hz _ => hz
  · exact Filter.mem_of_superset ((isOpen_lt (hL.comp hc) (hL.comp h₁)).mem_nhds (x := (A, k))
      (hlt k hk)) fun z hz h => absurd h (not_le.2 hz)

/-- A conjugate of a nearby tuple that best approximates `A` is near `A` and lies on the slice. -/
theorem exists_conj_mem_slice {O : Set (ι → Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O)
    (hAO : tupleCoe A ∈ O) :
    ∀ᶠ τ in 𝓝 A, ∃ k : specialUnitaryGroup (Fin 2) ℂ,
      conjTuple k τ ∈ O ∧ sliceMap A (conjTuple k τ) = 0 := by
  have := compactSpace_suTwo
  filter_upwards [eventually_conj_mem (agreement A).continuous
    (fun k hk => agreement_conjTuple_lt hk) hO hAO] with τ hτ
  have hc : Continuous fun k : specialUnitaryGroup (Fin 2) ℂ => conjTuple k τ :=
    continuous_pi fun p => (continuous_subtype_val.mul continuous_const).mul
      (starCLM.continuous.comp continuous_subtype_val)
  obtain ⟨k, -, hk⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((agreement A).continuous.comp hc).continuousOn
  exact ⟨k, hτ k trivial (hk trivial), sliceMap_conjTuple_eq_zero fun l => hk (Set.mem_univ l)⟩

end Canon.CharacterVariety

end
