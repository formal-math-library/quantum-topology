import Canon.Models.FockSpaceReal

/-!
# The completion of `Sym(V_ℂ)`: size, values and uniqueness

For a real inner product space `V`, a `SymmetricAlgebra.HilbertCompletion V` is a complex Hilbert
space with a dense copy of `Sym(V_ℂ)` in which `⟪vⁿ, wᵐ⟫ = n! ⟪v, w⟫ⁿ` for `n = m` and `0`
otherwise, with the action of the isometries of `V`.

## Main results

* `SymmetricAlgebra.HilbertCompletion.iso`, `iso_emb`, `iso_unique`, `iso_act`: two completions of
  the same space are related by exactly one isometric isomorphism commuting with the embeddings,
  and it commutes with the actions.
* `SymmetricAlgebra.HilbertCompletion.not_finiteDimensional`, `finrank_eq_one`: the completion is
  infinite-dimensional for `V ≠ 0` and a line for `V = 0`.
* `SymmetricAlgebra.HilbertCompletion.inner_emb_mul`: `⟪v₁v₂, w₁w₂⟫` is the permanent of the Gram
  matrix.
* `SymmetricAlgebra.HilbertCompletion.emb_not_surjective`: for `V ≠ 0` the symmetric algebra is a
  proper subspace of its completion.
* `SymmetricAlgebra.HilbertCompletion.emb_injective_of_real`: on the line the symmetric algebra
  embeds into each completion.
-/

open scoped TensorProduct

noncomputable section

namespace FockSpaceReal

/-- The coordinates of the image of a polynomial: `√(n!)` times its coefficients. -/
theorem polyToL2_apply (p : Polynomial ℂ) (n : ℕ) :
    polyToL2 p n = p.coeff n * (Real.sqrt n.factorial : ℝ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, lp.coeFn_add, Pi.add_apply, hp, hq, Polynomial.coeff_add, add_mul]
  | monomial k a =>
    rw [polyToL2, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp),
      LinearMap.toSpanSingleton_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
      Polynomial.coeff_monomial, smul_eq_mul]
    by_cases h : k = n
    · subst h
      simp
    · simp [h, Ne.symm h]

theorem polyToL2_injective : Function.Injective polyToL2 := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext n
  have h := polyToL2_apply p n
  rw [hp, lp.coeFn_zero, Pi.zero_apply] at h
  have hf : ((Real.sqrt n.factorial : ℝ) : ℂ) ≠ 0 := by
    have := Nat.factorial_pos n
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast this)).ne'
  simpa using (mul_eq_zero.1 h.symm).resolve_right hf

theorem symToPoly_injective : Function.Injective symToPoly := by
  have h : (Polynomial.aeval (SymmetricAlgebra.ι ℂ (ℂ ⊗[ℝ] ℝ) ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ)))).comp
      symToPoly = AlgHom.id ℂ _ := by
    refine SymmetricAlgebra.algHom_ext (TensorProduct.AlgebraTensorModule.ext fun z r => ?_)
    show Polynomial.aeval _ (symToPoly (SymmetricAlgebra.ι ℂ _ (z ⊗ₜ[ℝ] r))) =
      SymmetricAlgebra.ι ℂ _ (z ⊗ₜ[ℝ] r)
    rw [symToPoly, SymmetricAlgebra.lift_ι_apply, toX, LinearMap.liftBaseChange_tmul,
      LinearMap.toSpanSingleton_apply, Polynomial.X, Polynomial.smul_monomial,
      Polynomial.smul_monomial, Polynomial.aeval_monomial, pow_one, ← Algebra.smul_def, ← map_smul]
    congr 1
    rw [TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, Complex.real_smul, mul_one,
      mul_comm z, ← Complex.real_smul, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  exact Function.LeftInverse.injective (g := Polynomial.aeval _) fun x =>
    DFunLike.congr_fun h x

theorem fockEmb_injective : Function.Injective fockEmb :=
  polyToL2_injective.comp symToPoly_injective

end FockSpaceReal

namespace SymmetricAlgebra.HilbertCompletion

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (H H' : SymmetricAlgebra.HilbertCompletion V)

/-- The image in the completion of the `n`-th power of a real vector. -/
def powVec (p : V × ℕ) : H.carrier := H.emb (realPow V p)

theorem inner_powVec (p q : V × ℕ) : inner ℂ (H.powVec p) (H.powVec q) =
    if p.2 = q.2 then (p.2.factorial : ℂ) * (inner ℝ p.1 q.1 : ℂ) ^ p.2 else 0 :=
  H.inner_pow p.1 q.1 p.2 q.2

theorem span_powVec :
    Submodule.span ℂ (Set.range H.powVec) = LinearMap.range H.emb := by
  rw [show H.powVec = H.emb ∘ realPow V from rfl, Set.range_comp, ← Submodule.map_span,
    span_realPow, Submodule.map_top]

theorem dense_span_powVec : Dense (Submodule.span ℂ (Set.range H.powVec) : Set H.carrier) := by
  rw [span_powVec]
  exact H.denseRange

/-- Two completions of the same space are isometrically isomorphic. -/
def iso : H.carrier ≃ₗᵢ[ℂ] H'.carrier :=
  (LinearEquiv.refl ℂ (SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V))).extendOfIsometry H.emb H'.emb H.denseRange
    H'.denseRange fun x => by
      rw [LinearEquiv.refl_apply, norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
        inner_eq_of_realPow H'.emb H.emb (fun p q => ?_) x x]
      simp only [realPow, H.inner_pow, H'.inner_pow]

theorem iso_emb (x : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V)) : H.iso H' (H.emb x) = H'.emb x :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ x

theorem iso_unique (U : H.carrier ≃ₗᵢ[ℂ] H'.carrier) (hU : ∀ x, U (H.emb x) = H'.emb x) :
    U = H.iso H' := by
  refine LinearIsometryEquiv.ext fun y => ?_
  refine H.denseRange.induction_on y (isClosed_eq U.continuous (H.iso H').continuous) fun x => ?_
  rw [hU, iso_emb]

theorem act_emb_realPow (g : V ≃ₗᵢ[ℝ] V) (p : V × ℕ) :
    H.act g (H.emb (realPow V p)) = H.emb (realPow V (g p.1, p.2)) :=
  H.act_pow g p.1 p.2

theorem iso_act (g : V ≃ₗᵢ[ℝ] V) (y : H.carrier) :
    H.iso H' (H.act g y) = H'.act g (H.iso H' y) := by
  refine H.denseRange.induction_on y (isClosed_eq
    ((H.iso H').continuous.comp (H.act g).continuous)
    ((H'.act g).continuous.comp (H.iso H').continuous)) fun x => ?_
  have hx : x ∈ Submodule.span ℂ (Set.range (realPow V)) := by
    rw [span_realPow]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    rw [act_emb_realPow, iso_emb, iso_emb, act_emb_realPow]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

theorem inner_emb_one : inner ℂ (H.emb 1) (H.emb 1) = 1 := by
  simpa using H.inner_pow 0 0 0 0

theorem emb_one_ne_zero : H.emb 1 ≠ 0 := fun h => by
  have := H.inner_emb_one
  rw [h, inner_zero_left] at this
  exact zero_ne_one this

theorem powVec_ne_zero {v : V} (hv : v ≠ 0) (n : ℕ) : H.powVec (v, n) ≠ 0 := fun h => by
  have h1 := H.inner_powVec (v, n) (v, n)
  rw [h, inner_zero_left, if_pos rfl] at h1
  have hvv : (inner ℝ v v : ℂ) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  exact mul_ne_zero (Nat.cast_ne_zero.2 n.factorial_ne_zero) (pow_ne_zero n hvv) h1.symm

/-- The powers of a nonzero vector are linearly independent in the completion. -/
theorem linearIndependent_powVec {v : V} (hv : v ≠ 0) :
    LinearIndependent ℂ fun n : ℕ => H.powVec (v, n) :=
  linearIndependent_of_ne_zero_of_inner_eq_zero (fun n => H.powVec_ne_zero hv n)
    fun n m hnm => by
      show inner ℂ (H.powVec (v, n)) (H.powVec (v, m)) = 0
      rw [inner_powVec, if_neg hnm]

/-- For `V ≠ 0` the completion is infinite-dimensional. -/
theorem not_finiteDimensional {v : V} (hv : v ≠ 0) : ¬ FiniteDimensional ℂ H.carrier := fun _ =>
  haveI := (H.linearIndependent_powVec hv).finite
  not_finite ℕ

/-- For `V = 0` the completion is the line spanned by the vacuum. -/
theorem finrank_eq_one [Subsingleton V] : Module.finrank ℂ H.carrier = 1 := by
  have hspan : Submodule.span ℂ (Set.range H.powVec) = Submodule.span ℂ {H.emb 1} := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨⟨v, n⟩, rfl⟩
      rcases n with _ | n
      · exact Submodule.subset_span (by simp [powVec, realPow])
      · have h0 : H.powVec (v, n + 1) = 0 := by
          simp [powVec, realPow, Subsingleton.elim v 0]
        rw [h0]
        exact Submodule.zero_mem _
    · rintro _ rfl
      exact Submodule.subset_span ⟨(0, 0), by simp [powVec, realPow]⟩
  have hd := H.dense_span_powVec
  rw [hspan] at hd
  have htop : Submodule.span ℂ {H.emb 1} = ⊤ := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top.1 hd]
    exact (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq.symm
  rw [← finrank_top ℂ H.carrier, ← htop, finrank_span_singleton H.emb_one_ne_zero]

/-- The inner product of two products of two real vectors is the permanent of their Gram
matrix. -/
theorem inner_emb_mul (v₁ v₂ w₁ w₂ : V) :
    inner ℂ
      (H.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ[ℝ] v₁) *
        SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ[ℝ] v₂)))
      (H.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ[ℝ] w₁) *
        SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ[ℝ] w₂))) =
      (inner ℝ v₁ w₁ : ℂ) * (inner ℝ v₂ w₂ : ℂ) + (inner ℝ v₁ w₂ : ℂ) * (inner ℝ v₂ w₁ : ℂ) := by
  have hpol : ∀ u u' : V, H.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ[ℝ] u) *
      SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ[ℝ] u')) =
      (2 : ℂ)⁻¹ • (H.powVec (u + u', 2) - H.powVec (u, 2) - H.powVec (u', 2)) := fun u u' => by
    simp only [powVec, realPow, ← map_sub, ← map_smul]
    congr 1
    rw [TensorProduct.tmul_add, map_add]
    set a := SymmetricAlgebra.ι ℂ (ℂ ⊗[ℝ] V) ((1 : ℂ) ⊗ₜ[ℝ] u)
    set b := SymmetricAlgebra.ι ℂ (ℂ ⊗[ℝ] V) ((1 : ℂ) ⊗ₜ[ℝ] u')
    have h2 : (a + b) ^ 2 - a ^ 2 - b ^ 2 = (2 : ℂ) • (a * b) := by
      rw [two_smul]
      ring
    rw [h2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hP : ∀ u u' : V, inner ℂ (H.powVec (u, 2)) (H.powVec (u', 2)) =
      2 * (inner ℝ u u' : ℂ) ^ 2 := fun u u' => by
    rw [inner_powVec, if_pos rfl]
    norm_num [Nat.factorial]
  rw [hpol, hpol]
  simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hP,
    inner_add_left, inner_add_right, map_inv₀, map_ofNat]
  push_cast
  ring

/-- The image of an element of `Sym(V_ℂ)` is orthogonal to all powers of high degree. -/
theorem exists_forall_inner_powVec_emb (x : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V)) :
    ∃ N : ℕ, ∀ (v : V) (n : ℕ), N ≤ n → inner ℂ (H.powVec (v, n)) (H.emb x) = 0 := by
  have hx : x ∈ Submodule.span ℂ (Set.range (realPow V)) := by
    rw [span_realPow]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨w, m⟩, rfl⟩ := hx
    refine ⟨m + 1, fun v n hn => ?_⟩
    have := H.inner_powVec (v, n) (w, m)
    rw [if_neg (by simp only; omega)] at this
    exact this
  | zero => exact ⟨0, fun v n _ => by rw [map_zero, inner_zero_right]⟩
  | add x y _ _ hx hy =>
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    refine ⟨max N₁ N₂, fun v n hn => ?_⟩
    rw [map_add, inner_add_right, h₁ v n (le_trans (le_max_left _ _) hn),
      h₂ v n (le_trans (le_max_right _ _) hn), add_zero]
  | smul c x _ hx =>
    obtain ⟨N, h⟩ := hx
    exact ⟨N, fun v n hn => by rw [map_smul, inner_smul_right, h v n hn, mul_zero]⟩

/-- For `V ≠ 0` the symmetric algebra does not fill its completion. -/
theorem emb_not_surjective {v : V} (hv : v ≠ 0) : ¬ Function.Surjective H.emb := by
  intro hsurj
  set f : ℕ → H.carrier := fun n =>
    ((2 : ℂ) ^ n * (‖H.powVec (v, n)‖ : ℂ))⁻¹ • H.powVec (v, n) with hf
  have hnorm : ∀ n, ‖f n‖ = (1 / 2 : ℝ) ^ n := fun n => by
    have h0 : ‖H.powVec (v, n)‖ ≠ 0 := norm_ne_zero_iff.2 (H.powVec_ne_zero hv n)
    rw [hf, norm_smul, norm_inv, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      norm_norm, mul_inv, mul_assoc, inv_mul_cancel₀ h0, mul_one, one_div, inv_pow]
  have hs : Summable f := Summable.of_norm (by
    simp only [hnorm]
    exact summable_geometric_two)
  obtain ⟨x, hx⟩ := hsurj (∑' n, f n)
  obtain ⟨N, hN⟩ := H.exists_forall_inner_powVec_emb x
  have h1 := hN v N le_rfl
  rw [hx] at h1
  have h2 : inner ℂ (H.powVec (v, N)) (∑' n, f n) = inner ℂ (H.powVec (v, N)) (f N) := by
    have := (innerSL ℂ (H.powVec (v, N))).map_tsum hs
    simp only [innerSL_apply_apply] at this
    rw [this]
    refine tsum_eq_single N fun n hn => ?_
    rw [hf, inner_smul_right, inner_powVec, if_neg (Ne.symm hn), mul_zero]
  rw [h2, hf, inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
  have h0 : (‖H.powVec (v, N)‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 (H.powVec_ne_zero hv N)
  exact mul_ne_zero (inv_ne_zero (mul_ne_zero (pow_ne_zero N two_ne_zero) h0))
    (pow_ne_zero 2 h0) h1

theorem act_emb_one (g : V ≃ₗᵢ[ℝ] V) : H.act g (H.emb 1) = H.emb 1 := by
  simpa using H.act_pow g 0 0

theorem act_neg_emb_pow (v : V) (n : ℕ) :
    H.act (LinearIsometryEquiv.neg ℝ) (H.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ[ℝ] v) ^ n)) =
      (-1 : ℂ) ^ n • H.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ[ℝ] v) ^ n) := by
  rw [H.act_pow]
  show H.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ[ℝ] (-v)) ^ n) = _
  rw [TensorProduct.tmul_neg, map_neg, ← neg_one_smul ℂ, smul_pow, map_smul]

/-- On the line the symmetric algebra embeds into each of its completions. -/
theorem emb_injective_of_real (H : SymmetricAlgebra.HilbertCompletion ℝ) :
    Function.Injective H.emb := by
  have h : (H.iso FockSpaceReal.fockReal) ∘ H.emb = FockSpaceReal.fockEmb :=
    funext fun x => H.iso_emb FockSpaceReal.fockReal x
  exact Function.Injective.of_comp (h ▸ FockSpaceReal.fockEmb_injective)

end SymmetricAlgebra.HilbertCompletion
