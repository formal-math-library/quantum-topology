/-
Common multiples in a von Neumann algebra with a faithful trace.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.VonNeumann.TraceSignature
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors

/-!
# Common multiples in a finite von Neumann algebra

Let a vector `δ` give a faithful trace on a von Neumann algebra `M`.  The elements of `M` that are
no divisors of zero are the injective ones, and with an operator its adjoint is injective.  For `n`
and an injective `r` in `M` there are an injective `u` and an `m` with `u n = m r`: the projection
off the closure of the graph of `n` over `r` has them in its first row.

## Main results

* `TopologicalFour.LTwo.exists_mul_eq_mul_of_injective`: common multiples.
-/

open scoped InnerProductSpace nonZeroDivisors
open Bicommutant

noncomputable section

namespace TopologicalFour.LTwo

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vector `δ` gives a faithful trace on the von Neumann algebra `M`. -/
structure IsTracialVector (M : VonNeumannAlgebra K) (δ : K) : Prop where
  /-- The values at the vector form a trace. -/
  comm : ∀ a ∈ M, ∀ b ∈ M, ⟪δ, a (b δ)⟫_ℂ = ⟪δ, b (a δ)⟫_ℂ
  /-- No other operator of the algebra than zero kills the vector. -/
  eq_zero : ∀ a ∈ M, a δ = 0 → a = 0

variable {M : VonNeumannAlgebra K} {δ : K}

/-- An operator with entries in the algebra that kills the copies of the vector in some summands
is zero on these summands. -/
theorem IsTracialVector.apply_inj_eq_zero (hδ : IsTracialVector M δ)
    {T : PiLp 2 (fun _ : ι => K) →L[ℂ] PiLp 2 (fun _ : ι => K)}
    (hT : T ∈ StarSubalgebra.centralizer ℂ (diagonalCommutant ι M)) {i : ι}
    (h : T (inj ι i δ) = 0) (x : K) : T (inj ι i x) = 0 := by
  ext j
  have h1 := hδ.eq_zero _ (mem_centralizer_diagonalCommutant_iff.1 hT j i)
    (congrArg (fun v : PiLp 2 (fun _ : ι => K) => v j) h)
  exact DFunLike.congr_fun h1 x

/-- With an operator that has entries in the algebra its adjoint is injective. -/
theorem IsTracialVector.injective_star (hδ : IsTracialVector M δ)
    {T : PiLp 2 (fun _ : ι => K) →L[ℂ] PiLp 2 (fun _ : ι => K)}
    (hT : T ∈ StarSubalgebra.centralizer ℂ (diagonalCommutant ι M)) (h : Function.Injective T) :
    Function.Injective ⇑(star T) := by
  have hs := sum_norm_sq_orthogonal_ker_star (e := fun i => inj ι i δ) hT
    (sum_inner_inj_mul_comm hδ.comm)
  set U := LinearMap.ker (star T).toLinearMap with hU
  have : CompleteSpace U := (star T).isClosed_ker.completeSpace_coe
  have hbot : LinearMap.ker T.toLinearMap = ⊥ := LinearMap.ker_eq_bot.2 h
  have hUT : U.starProjection ∈ StarSubalgebra.centralizer ℂ (diagonalCommutant ι M) := by
    have h₀ := starProjection_orthogonal_ker_mem (star_mem hT)
    rw [Submodule.starProjection_orthogonal'] at h₀
    simpa using sub_mem (one_mem _) h₀
  have h0 : ∑ i, ‖U.starProjection (inj ι i δ)‖ ^ 2 = 0 := by
    have h1 : ∑ i, ‖U.starProjection (inj ι i δ)‖ ^ 2 + ∑ i, ‖Uᗮ.starProjection (inj ι i δ)‖ ^ 2 =
        ∑ i, ‖inj ι i δ‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (U.norm_sq_eq_add_norm_sq_starProjection _).symm
    have h2 : ∑ i, ‖(LinearMap.ker T.toLinearMap)ᗮ.starProjection (inj ι i δ)‖ ^ 2 =
        ∑ i, ‖inj ι i δ‖ ^ 2 := Finset.sum_congr rfl fun i _ => by
      rw [Submodule.starProjection_eq_self_iff.2 (by simp [hbot])]
    linarith
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h3 : ∀ i, U.starProjection (inj ι i δ) = 0 := fun i => by
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h0 i (Finset.mem_univ i)
  rw [← Submodule.starProjection_eq_self_iff.2 (show v ∈ U from hv), ← sum_inj ι v, map_sum]
  exact Finset.sum_eq_zero fun i _ => hδ.apply_inj_eq_zero hUT (h3 i) _

/-- With an operator of the algebra its adjoint is injective. -/
theorem IsTracialVector.injective_star_of_mem (hδ : IsTracialVector M δ) {r : K →L[ℂ] K}
    (hr : r ∈ M) (h : Function.Injective r) : Function.Injective ⇑(star r) := by
  have hT : blockOperator K Unit (Matrix.of fun _ _ => r) ∈
      StarSubalgebra.centralizer ℂ (diagonalCommutant Unit M) :=
    mem_centralizer_diagonalCommutant_iff.2 fun i j => by
      rw [entry_blockOperator]
      exact hr
  have h1 := hδ.injective_star hT fun v w hvw => PiLp.ext fun i => h (by
    have := congrArg (fun v : PiLp 2 (fun _ : Unit => K) => v i) hvw
    simpa [blockOperator_apply] using this)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [← map_star] at h1
  have h2 := (injective_iff_map_eq_zero _).1 h1 (inj Unit () v) (PiLp.ext fun i => by
    simpa [blockOperator_apply, inj_apply, Matrix.star_apply] using hv)
  simpa [inj_apply] using congrArg (fun v : PiLp 2 (fun _ : Unit => K) => v ()) h2

/-- **Common multiples**: for an operator `n` and an injective operator `r` of the algebra there are
an injective `u` and an `m` with `u n = m r`. -/
theorem exists_mul_eq_mul_of_injective (hδ : IsTracialVector M δ) {n r : K →L[ℂ] K} (hn : n ∈ M)
    (hr : r ∈ M) (h : Function.Injective r) :
    ∃ u ∈ M, ∃ m ∈ M, Function.Injective u ∧ u * n = m * r := by
  set X := blockOperator K (Fin 2) !![n, 0; r, 0] with hX
  have hXv : ∀ v : PiLp 2 (fun _ : Fin 2 => K), X v 0 = n (v 0) ∧ X v 1 = r (v 0) := fun v => by
    simp [hX, blockOperator_apply, Fin.sum_univ_two]
  have hXm : X ∈ StarSubalgebra.centralizer ℂ (diagonalCommutant (Fin 2) M) :=
    mem_centralizer_diagonalCommutant_iff.2 fun i j => by
      rw [hX, entry_blockOperator]
      fin_cases i <;> fin_cases j <;> simp [hn, hr, zero_mem]
  set W := LinearMap.ker (star X).toLinearMap with hW
  have : CompleteSpace W := (star X).isClosed_ker.completeSpace_coe
  have hG := starProjection_orthogonal_ker_mem (star_mem hXm)
  have hWm : W.starProjection ∈ StarSubalgebra.centralizer ℂ (diagonalCommutant (Fin 2) M) := by
    have h₀ := hG
    rw [Submodule.starProjection_orthogonal'] at h₀
    simpa using sub_mem (one_mem _) h₀
  have hXW : ∀ v, X v ∈ Wᗮ := fun v => (Submodule.mem_orthogonal _ _).2 fun w hw => by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      show star X w = 0 from hw, inner_zero_left]
  -- the vectors whose first part is in the closure of the image of `X`
  set Y := W.starProjection * blockOperator K (Fin 2) !![1, 0; 0, 0] with hY
  have hYv : ∀ v, Y v = W.starProjection (inj (Fin 2) 0 (v 0)) := fun v => by
    rw [hY, mul_apply_eq_comp]
    congr 1
    ext i
    fin_cases i <;> simp [blockOperator_apply, Fin.sum_univ_two, inj_apply]
  have hYm : Y ∈ StarSubalgebra.centralizer ℂ (diagonalCommutant (Fin 2) M) :=
    mul_mem hWm (mem_centralizer_diagonalCommutant_iff.2 fun i j => by
      rw [entry_blockOperator]
      fin_cases i <;> fin_cases j <;> simp [one_mem, zero_mem])
  set U := LinearMap.ker Y.toLinearMap with hU
  have : CompleteSpace U := Y.isClosed_ker.completeSpace_coe
  have hUm : U.starProjection ∈ StarSubalgebra.centralizer ℂ (diagonalCommutant (Fin 2) M) := by
    have h₀ := starProjection_orthogonal_ker_mem hYm
    rw [Submodule.starProjection_orthogonal'] at h₀
    simpa using sub_mem (one_mem _) h₀
  have hmem : ∀ v, v ∈ U ↔ inj (Fin 2) 0 (v 0) ∈ Wᗮ := fun v => by
    rw [← Submodule.starProjection_apply_eq_zero_iff, ← hYv]
    rfl
  have hle := sum_norm_sq_le_of_injOn (e := fun i => inj (Fin 2) i δ) hUm hG (one_mem _)
    (sum_inner_inj_mul_comm hδ.comm) fun v hv h0 => by
      have h1 := (Submodule.starProjection_apply_eq_zero_iff _).1 h0
      rw [Submodule.orthogonal_orthogonal] at h1
      have h2 : v 0 = 0 := by
        have := (Submodule.mem_orthogonal _ _).1 ((hmem v).1 hv) v h1
        simpa [PiLp.inner_apply, Fin.sum_univ_two, inj_apply] using this
      have h3 : v 1 = 0 := by
        refine (injective_iff_map_eq_zero _).1 (hδ.injective_star_of_mem hr h) _
          (ext_inner_right ℂ fun y => ?_)
        have := (Submodule.mem_orthogonal _ _).1 (hXW (inj (Fin 2) 0 y)) v h1
        rw [PiLp.inner_apply, Fin.sum_univ_two, (hXv _).1, (hXv _).2, h2, inner_zero_left,
          zero_add] at this
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
          inner_zero_left]
        simpa [inj_apply] using this
      exact PiLp.ext fun i => by fin_cases i <;> assumption
  have hsupp := sum_norm_sq_orthogonal_ker_star (e := fun i => inj (Fin 2) i δ) hXm
    (sum_inner_inj_mul_comm hδ.comm)
  rw [hsupp, Fin.sum_univ_two, Fin.sum_univ_two] at hle
  have h1 : U.starProjection (inj (Fin 2) 1 δ) = inj (Fin 2) 1 δ :=
    Submodule.starProjection_eq_self_iff.2 ((hmem _).2 (by simp [inj_apply]))
  have h2 : (LinearMap.ker X.toLinearMap)ᗮ.starProjection (inj (Fin 2) 1 δ) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    refine Submodule.le_orthogonal_orthogonal _ (show X _ = 0 from PiLp.ext fun i => ?_)
    fin_cases i
    · exact (hXv _).1.trans (by simp [inj_apply])
    · exact (hXv _).2.trans (by simp [inj_apply])
  have h3 : ‖(LinearMap.ker X.toLinearMap)ᗮ.starProjection (inj (Fin 2) 0 δ)‖ ^ 2 ≤
      ‖inj (Fin 2) 0 δ‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2
  have h4 : ‖inj (Fin 2) 0 δ‖ = ‖inj (Fin 2) 1 δ‖ := by
    simp [PiLp.norm_eq_of_L2, inj_apply]
  have h5 : U.starProjection (inj (Fin 2) 0 δ) = 0 := by
    rw [h1, h2, norm_zero] at hle
    rw [h4] at h3
    have : ‖U.starProjection (inj (Fin 2) 0 δ)‖ ^ 2 ≤ 0 := by linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
  have hent := mem_centralizer_diagonalCommutant_iff.1 hWm
  refine ⟨entry (Fin 2) W.starProjection 0 0, hent 0 0, -entry (Fin 2) W.starProjection 0 1,
    neg_mem (hent 0 1), (injective_iff_map_eq_zero _).2 fun x hx => ?_,
    ContinuousLinearMap.ext fun x => ?_⟩
  · have h6 : inj (Fin 2) 0 x ∈ U := by
      rw [hmem, show inj (Fin 2) 0 x 0 = x by simp [inj_apply],
        ← Submodule.starProjection_apply_eq_zero_iff, ← inner_self_eq_zero (𝕜 := ℂ),
        Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _),
        PiLp.inner_apply, Fin.sum_univ_two,
        show W.starProjection (inj (Fin 2) 0 x) 0 = 0 from hx]
      simp [inj_apply]
    have h7 := hδ.apply_inj_eq_zero hUm h5 x
    rw [Submodule.starProjection_eq_self_iff.2 h6] at h7
    simpa [inj_apply] using congrArg (fun v : PiLp 2 (fun _ : Fin 2 => K) => v 0) h7
  · have h6 := congrArg (fun v : PiLp 2 (fun _ : Fin 2 => K) => v 0)
      ((Submodule.starProjection_apply_eq_zero_iff _).2 (hXW (inj (Fin 2) 0 x)))
    rw [← blockOperator_entry W.starProjection] at h6
    simp only [blockOperator_apply, Fin.sum_univ_two, (hXv _).1, (hXv _).2] at h6
    rw [show inj (Fin 2) 0 x 0 = x by simp [inj_apply]] at h6
    rw [neg_mul, neg_apply]
    exact eq_neg_of_add_eq_zero_left h6

/-- The elements of the algebra that are no divisors of zero are the injective operators. -/
theorem IsTracialVector.mem_nonZeroDivisors_iff (hδ : IsTracialVector M δ)
    {r : M.toStarSubalgebra} : r ∈ M.toStarSubalgebra⁰ ↔ Function.Injective (r : K →L[ℂ] K) := by
  constructor
  · intro hr
    have hc : ∀ x, x ∈ StarSubalgebra.centralizer ℂ (M.commutant : Set (K →L[ℂ] K)) ↔ x ∈ M :=
      fun x => by
        rw [StarSubalgebra.mem_centralizer_iff, ← M.commutant_commutant,
          VonNeumannAlgebra.mem_commutant_iff, M.commutant_commutant]
        exact ⟨fun h y hy => (h y hy).1, fun h y hy => ⟨h y hy, h _ (star_mem hy)⟩⟩
    set U := LinearMap.ker (r : K →L[ℂ] K).toLinearMap with hU
    have : CompleteSpace U := (r : K →L[ℂ] K).isClosed_ker.completeSpace_coe
    have hUm : U.starProjection ∈ M := by
      have h₀ := starProjection_orthogonal_ker_mem ((hc _).2 r.2)
      rw [Submodule.starProjection_orthogonal'] at h₀
      simpa using (hc _).1 (sub_mem (one_mem _) h₀)
    have h0 : (⟨_, hUm⟩ : M.toStarSubalgebra) = 0 := hr.1 _ (Subtype.ext
      (ContinuousLinearMap.ext fun v => U.starProjection_apply_mem v))
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [← Submodule.starProjection_eq_self_iff.2 (show v ∈ U from hv)]
    exact DFunLike.congr_fun (congrArg Subtype.val h0) v
  · intro hr
    refine ⟨fun y hy => Subtype.ext (ContinuousLinearMap.ext fun v => hr ?_),
      fun y hy => star_eq_zero.1 (Subtype.ext (ContinuousLinearMap.ext fun v =>
        hδ.injective_star_of_mem r.2 hr ?_))⟩
    · exact (DFunLike.congr_fun (congrArg Subtype.val hy) v).trans (map_zero _).symm
    · have h := congrArg star hy
      rw [star_mul, star_zero] at h
      exact (DFunLike.congr_fun (congrArg Subtype.val h) v).trans (map_zero _).symm

/-- **Common multiples** of finitely many pairs. -/
theorem IsTracialVector.exists_mul_eq_mul (hδ : IsTracialVector M δ) {κ : Type*} [Finite κ]
    (n r : κ → M.toStarSubalgebra) (hr : ∀ i, r i ∈ M.toStarSubalgebra⁰) :
    ∃ u ∈ M.toStarSubalgebra⁰, ∃ m : κ → M.toStarSubalgebra, ∀ i, u * n i = m i * r i := by
  classical
  have := Fintype.ofFinite κ
  suffices h : ∀ s : Finset κ, ∃ u ∈ M.toStarSubalgebra⁰, ∀ i ∈ s, ∃ m, u * n i = m * r i by
    obtain ⟨u, hu, h⟩ := h Finset.univ
    choose m hm using fun i => h i (Finset.mem_univ i)
    exact ⟨u, hu, m, hm⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert i s _ ih =>
    obtain ⟨u, hu, h⟩ := ih
    obtain ⟨v, hv, m, hm, hinj, e⟩ := exists_mul_eq_mul_of_injective hδ (u * n i).2 (r i).2
      (hδ.mem_nonZeroDivisors_iff.1 (hr i))
    refine ⟨⟨v, hv⟩ * u, mul_mem (hδ.mem_nonZeroDivisors_iff.2 hinj) hu, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ⟨⟨m, hm⟩, Subtype.ext (by rw [mul_assoc]; exact e)⟩
    · obtain ⟨m', hm'⟩ := h j hj
      exact ⟨⟨v, hv⟩ * m', by rw [mul_assoc, hm', mul_assoc]⟩

end TopologicalFour.LTwo

end
