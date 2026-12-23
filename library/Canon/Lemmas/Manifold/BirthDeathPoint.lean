/-
Birth-death points are the critical points with a cubic term on a one-dimensional kernel.
-/
import Canon.Lemmas.Analysis.SplittingLemma
import Canon.Lemmas.LinearAlgebra.SignedBasis
import Canon.Lemmas.Published5.IsolatedCritical

/-!
# Birth-death points and the derivatives of a function

A critical point of a function on a vector space is a birth-death point exactly when the second
derivative has a one-dimensional kernel and the third derivative does not vanish along it.

## Main results

* `Manifold.exists_basis_hessian`: bases in which the second derivative is diagonal, with its signs
  in any order.
* `Manifold.isBirthDeathPoint_of_cubic`, `Manifold.exists_ker_of_isBirthDeathPoint`: the two
  directions.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Manifold

variable {n : ℕ}

/-- The signs `-1`, for `i < j`, and `1`, as an operator on `ℝ^n`. -/
def signOperator (n j : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => if (i : ℕ) < j then -x i else x i
      map_add' := fun x y => by
        ext i
        simp only [PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun c x => by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

/-- The coordinates of the operator. -/
theorem signOperator_apply (j : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    signOperator n j x i = if (i : ℕ) < j then -x i else x i :=
  rfl

/-- The quadratic form of the operator. -/
theorem inner_signOperator (j : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪signOperator n j x, y⟫_ℝ = ∑ i : Fin n, (if (i : ℕ) < j then -1 else 1) * (x i * y i) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [signOperator_apply]
  split_ifs <;> simp [mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinates in a basis, the last one apart. -/
def splitBasis (b : Basis (Fin (n + 1)) ℝ E) : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] E :=
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ∑ i : Fin n, z.1 i • b i.castSucc + z.2 • b (Fin.last n)
      map_add' := fun z z' => by
        simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c z => by
        simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_assoc, Finset.smul_sum,
          smul_add, RingHom.id_apply]
      invFun := fun y => (WithLp.toLp 2 fun i => b.repr y i.castSucc, b.repr y (Fin.last n))
      left_inv := fun z => by
        refine Prod.ext (PiLp.ext fun i => ?_) ?_
        · simp [Finsupp.single_apply]
        · simp [Fin.castSucc_ne_last]
      right_inv := fun y =>
        (Fin.sum_univ_castSucc fun i => b.repr y i • b i).symm.trans (b.sum_repr y) }

/-- The vector with given coordinates. -/
theorem splitBasis_apply (b : Basis (Fin (n + 1)) ℝ E) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    splitBasis b z = ∑ i : Fin n, z.1 i • b i.castSucc + z.2 • b (Fin.last n) :=
  rfl

/-- The second derivative along a line. -/
theorem iteratedDeriv_two_line {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (p v : E) :
    iteratedDeriv 2 (fun t : ℝ => f (p + t • v)) 0 = fderiv ℝ (fderiv ℝ f) p v v := by
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add p
  have h1 : deriv (fun t : ℝ => f (p + t • v)) = fun t => fderiv ℝ f (p + t • v) v :=
    funext fun t => ((hf.differentiable (by simp) (p + t • v)).hasFDerivAt.comp_hasDerivAt t
      (hl t)).deriv
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (p + t • v))
      (fderiv ℝ (fderiv ℝ f) (p + (0 : ℝ) • v) v) 0 :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
      (p + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hl 0)
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, (h2.clm_apply (hasDerivAt_const (0 : ℝ) v)).deriv]
  simp

/-- **The normal form in a basis**: a critical point is a birth-death point when the second
derivative is diagonal in a basis whose last vector spans the kernel, and the third derivative does
not vanish there. -/
theorem isBirthDeathPoint_of_basis {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {p : E}
    (h1 : fderiv ℝ f p = 0) (b : Basis (Fin (n + 1)) ℝ E) {j : ℕ} (hj : j ≤ n)
    (hb : ∀ i k : Fin n, fderiv ℝ (fderiv ℝ f) p (b i.castSucc) (b k.castSucc) =
      if i = k then (if (i : ℕ) < j then -2 else 2) else 0)
    (hker : fderiv ℝ (fderiv ℝ f) p (b (Fin.last n)) = 0)
    (hcub : iteratedDeriv 3 (fun t : ℝ => f (p + t • b (Fin.last n))) 0 ≠ 0) :
    IsBirthDeathPoint 𝓘(ℝ, E) f p j := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  let L := splitBasis b
  let ψ : EuclideanSpace ℝ (Fin n) × ℝ → E := fun z => p + L z
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.add L.contDiff
  have hψ0 : ψ 0 = p := by simp [ψ]
  have hψ1 : ∀ z, HasFDerivAt ψ (L : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] E) z := fun z =>
    L.hasFDerivAt.const_add p
  have hH : ∀ z z', fderiv ℝ (fderiv ℝ (f ∘ ψ)) 0 z z' =
      fderiv ℝ (fderiv ℝ f) p (L z) (L z') := fun z z' => by
    rw [SecondDerivative.fderiv_fderiv_comp (hψ.contDiffAt.of_le (by norm_cast))
      (hf.contDiffAt.of_le (by norm_cast)) (by rw [hψ0, h1]), hψ0, (hψ1 0).fderiv]
    rfl
  have hax : ∀ t : ℝ, (f ∘ ψ) (0, t) = f (p + t • b (Fin.last n)) := fun t => by
    simp [ψ, L, splitBasis_apply]
  have hf1 : fderiv ℝ (f ∘ ψ) 0 = 0 := by
    rw [fderiv_comp _ (hf.differentiable (by simp) _) (hψ1 0).differentiableAt, hψ0, h1,
      ContinuousLinearMap.zero_comp]
  have hsq : signOperator n j * signOperator n j = 1 := by
    refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
    change signOperator n j (signOperator n j x) i = x i
    rw [signOperator_apply, signOperator_apply]
    split_ifs
    · exact neg_neg _
    · rfl
  have hsymm : ∀ x y, ⟪signOperator n j x, y⟫_ℝ = ⟪x, signOperator n j y⟫_ℝ := fun x y => by
    rw [inner_signOperator, real_inner_comm (signOperator n j y) x, inner_signOperator]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (x i)]
  have hH' : ∀ z x, fderiv ℝ (fderiv ℝ (f ∘ ψ)) 0 z (x, 0) = 2 * ⟪signOperator n j z.1, x⟫_ℝ := by
    intro z x
    rw [hH, inner_signOperator, splitBasis_apply, splitBasis_apply, zero_smul, add_zero]
    simp only [map_add, map_sum, map_smul, hker, smul_zero, add_zero, sum_apply, smul_apply, hb,
      smul_eq_mul, mul_ite, mul_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
    split_ifs <;> ring
  have hc2 : iteratedDeriv 2 (fun t => (f ∘ ψ) (0, t)) 0 = 0 := by
    simp only [hax]
    rw [iteratedDeriv_two_line hf, hker, zero_apply]
  obtain ⟨φ, h0, hφ0, hφ1, hφ2, hφ⟩ := SplittingLemma.exists_cubic_form (hf.comp hψ)
    hf1 hsq hsymm hH' hc2 (by simpa only [hax] using hcub)
  let Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ)
      (EuclideanSpace ℝ (Fin n) × ℝ) (EuclideanSpace ℝ (Fin n) × ℝ) ∞ :=
    { toPartialEquiv := φ.toPartialEquiv
      open_source := φ.open_source
      open_target := φ.open_target
      contMDiffOn_toFun := hφ1.contMDiffOn
      contMDiffOn_invFun := hφ2.contMDiffOn }
  let Ψ := (FramedFunction.translation (-p)).trans (L.symm.toDiffeomorph.toPartialDiffeomorph.trans
    (Φ.trans L.toDiffeomorph.toPartialDiffeomorph))
  have hΨ : ∀ y, Ψ y = L (φ (L.symm (-p + y))) := fun y => rfl
  have hp0 : L.symm (-p + p) = 0 := by rw [neg_add_cancel, map_zero]
  refine ⟨n, b, Ψ, ⟨trivial, trivial, ?_, trivial⟩, ?_, hj, fun y hy => ?_⟩
  · change L.symm (-p + p) ∈ φ.source
    rwa [hp0]
  · rw [hΨ, hp0, hφ0, map_zero]
  · have hy' : L.symm (-p + y) ∈ φ.source := hy.2.2.1
    have h := hφ _ hy'
    have hr1 : ∀ z i, b.repr (L z) (Fin.castSucc i) = z.1 i := fun z i =>
      congrArg (fun w : EuclideanSpace ℝ (Fin n) × ℝ => w.1 i) (L.symm_apply_apply z)
    have hr2 : ∀ z, b.repr (L z) (Fin.last n) = z.2 := fun z =>
      congrArg Prod.snd (L.symm_apply_apply z)
    rw [inner_signOperator] at h
    simp only [Function.comp_apply, ψ, ContinuousLinearEquiv.apply_symm_apply, add_neg_cancel_left,
      map_zero, add_zero] at h
    rw [h, hΨ, birthDeathNormalForm, morseNormalForm, hr2, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hr1]
    split_ifs <;> ring

section Signs

variable [FiniteDimensional ℝ E]

/-- Half the second derivative, as a bilinear form. -/
def halfHessian (f : E → ℝ) (p : E) : LinearMap.BilinForm ℝ E :=
  (1 / 2 : ℝ) • (fderiv ℝ (fderiv ℝ f) p).toLinearMap₁₂

omit [FiniteDimensional ℝ E] in
/-- The values of half the second derivative. -/
theorem halfHessian_apply (f : E → ℝ) (p u v : E) :
    halfHessian f p u v = 1 / 2 * fderiv ℝ (fderiv ℝ f) p u v :=
  rfl

/-- The index is the number of negative signs. -/
theorem sigNeg_halfHessian (f : E → ℝ) (p : E) :
    sigNeg (halfHessian f p).toQuadraticMap = morseIndex 𝓘(ℝ, E) f p := by
  refine (sigNeg_isGreatest _).csSup_eq.symm.trans ?_
  unfold morseIndex
  simp only [secondDerivInChart_eq_fderiv]
  congr 1
  ext d
  refine exists_congr fun V => and_congr_right fun _ => ?_
  refine ⟨fun h v hv hv0 => ?_, fun h v hv => ?_⟩
  · have h2 := h ⟨v, hv⟩ fun h0 => hv0 (congrArg Subtype.val h0)
    change 0 < -(1 / 2 * fderiv ℝ (fderiv ℝ f) p v v) at h2
    linarith
  · have h2 := h v v.2 fun h0 => hv (Subtype.ext h0)
    change 0 < -(1 / 2 * fderiv ℝ (fderiv ℝ f) p v v)
    linarith

/-- **Coordinates with given signs.**  The second derivative is diagonal in a suitable basis, with
as many values `-2` as its index, as many values `0` as the dimension of its kernel, and values `2`,
in any order. -/
theorem exists_basis_hessian {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {p : E} {N : ℕ}
    (hN : finrank ℝ E = N) {t : Fin N → SignType}
    (hneg : {i | t i = -1}.ncard = morseIndex 𝓘(ℝ, E) f p)
    (hzero : {i | t i = 0}.ncard = finrank ℝ (fderiv ℝ (fderiv ℝ f) p).ker) :
    ∃ b : Basis (Fin N) ℝ E, ∀ i k,
      fderiv ℝ (fderiv ℝ f) p (b i) (b k) = if i = k then 2 * (t i : ℝ) else 0 := by
  subst hN
  have hs : ∀ u v, fderiv ℝ (fderiv ℝ f) p u v = fderiv ℝ (fderiv ℝ f) p v u :=
    ((hf.of_le (m := 2) (by norm_cast)).contDiffAt.isSymmSndFDerivAt (by simp)).eq
  have hB : (halfHessian f p).IsSymm := ⟨fun u v => by
    simp only [RingHom.id_apply, halfHessian_apply, hs u v]⟩
  have hk : LinearMap.ker (halfHessian f p) = (fderiv ℝ (fderiv ℝ f) p).ker := by
    ext u
    refine ⟨fun h => ContinuousLinearMap.ext fun v => ?_, fun h => LinearMap.ext fun v => ?_⟩
    · have h2 : 1 / 2 * fderiv ℝ (fderiv ℝ f) p u v = 0 := LinearMap.congr_fun h v
      exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
    · have h2 : fderiv ℝ (fderiv ℝ f) p u v = 0 := DFunLike.congr_fun h v
      rw [halfHessian_apply, h2, mul_zero]
      rfl
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_basis_signs hB
    (hneg.trans (sigNeg_halfHessian f p).symm) (by rw [hk, hzero])
  refine ⟨b, fun i k => ?_⟩
  have h := hb i k
  rw [halfHessian_apply] at h
  split_ifs at h ⊢ <;> linarith

/-- A negative subspace meets the kernel of the second derivative in the origin alone. -/
theorem morseIndex_add_finrank_ker_le (f : E → ℝ) (p : E) :
    morseIndex 𝓘(ℝ, E) f p + finrank ℝ (fderiv ℝ (fderiv ℝ f) p).ker ≤ finrank ℝ E := by
  obtain ⟨V, hV, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef (halfHessian f p).toQuadraticMap
  rw [← sigNeg_halfHessian, ← hV]
  refine Submodule.finrank_add_finrank_le_of_disjoint (Submodule.disjoint_def.2 fun u hu hk => ?_)
  by_contra hu0
  have h := hneg ⟨u, hu⟩ fun h0 => hu0 (congrArg Subtype.val h0)
  change 0 < -(1 / 2 * fderiv ℝ (fderiv ℝ f) p u u) at h
  rw [show fderiv ℝ (fderiv ℝ f) p u u = 0 from DFunLike.congr_fun hk u] at h
  norm_num at h

/-- The first numbers are as many as they should be. -/
theorem ncard_setOf_lt {N j : ℕ} (hj : j ≤ N) : {i : Fin N | (i : ℕ) < j}.ncard = j := by
  have h : {i : Fin N | (i : ℕ) < j} = range (Fin.castLE hj) := by
    ext i
    exact ⟨fun h => ⟨⟨i, h⟩, rfl⟩, by rintro ⟨k, rfl⟩; exact k.2⟩
  rw [h, ← image_univ, ncard_image_of_injective _ (Fin.castLE_injective hj), ncard_univ,
    Nat.card_fin]

/-- **Birth-death points by a derivative test.**  A critical point at which the second derivative
has a one-dimensional kernel, and the third derivative does not vanish along it, is a birth-death
point. -/
theorem isBirthDeathPoint_of_cubic {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {p v : E}
    (h1 : fderiv ℝ f p = 0) (hker : (fderiv ℝ (fderiv ℝ f) p).ker = Submodule.span ℝ {v})
    (hcub : iteratedDeriv 3 (fun t : ℝ => f (p + t • v)) 0 ≠ 0) :
    IsBirthDeathPoint 𝓘(ℝ, E) f p (morseIndex 𝓘(ℝ, E) f p) := by
  have hv : v ≠ 0 := fun h => hcub (by simp [h, iteratedDeriv_const])
  have hk1 : finrank ℝ (fderiv ℝ (fderiv ℝ f) p).ker = 1 := by
    rw [hker, finrank_span_singleton hv]
  have hle := morseIndex_add_finrank_ker_le f p
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show finrank ℝ E ≠ 0 by omega)
  have hj : morseIndex 𝓘(ℝ, E) f p ≤ n := by omega
  let t : Fin (n + 1) → SignType := fun i =>
    if i = Fin.last n then 0 else if (i : ℕ) < morseIndex 𝓘(ℝ, E) f p then -1 else 1
  have hneg : {i | t i = -1}.ncard = morseIndex 𝓘(ℝ, E) f p := by
    rw [← ncard_setOf_lt (hj.trans n.le_succ)]
    congr 1
    ext i
    simp only [t, mem_ofPred_eq]
    split_ifs with h h'
    · simp [h, hj]
    · simp [h']
    · simp [h']
  have hzero : {i | t i = 0}.ncard = finrank ℝ (fderiv ℝ (fderiv ℝ f) p).ker := by
    rw [hk1]
    refine (congrArg ncard ?_).trans (ncard_singleton (Fin.last n))
    ext i
    simp only [t, mem_ofPred_eq, mem_singleton_iff]
    split_ifs with h h' <;> simp [h]
  obtain ⟨b, hb⟩ := exists_basis_hessian hf hn hneg hzero
  have hlast : fderiv ℝ (fderiv ℝ f) p (b (Fin.last n)) = 0 := by
    refine ContinuousLinearMap.coe_injective (b.ext fun k => ?_)
    change fderiv ℝ (fderiv ℝ f) p (b (Fin.last n)) (b k) = 0
    rw [hb]
    simp [t]
  refine isBirthDeathPoint_of_basis hf h1 b hj (fun i k => ?_) hlast ?_
  · rw [hb]
    simp only [t, Fin.castSucc_ne_last, if_false, Fin.castSucc_inj, Fin.val_castSucc]
    split_ifs <;> norm_num
  · -- the last vector is a multiple of `v`
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (hker ▸ (show b (Fin.last n) ∈ (fderiv ℝ (fderiv ℝ f) p).ker from hlast))
    have hc0 : c ≠ 0 := fun h => b.ne_zero (Fin.last n) (by rw [← hc, h, zero_smul])
    have h : (fun t : ℝ => f (p + t • b (Fin.last n))) =
        fun t => (fun t => f (p + t • v)) (c * t) :=
      funext fun t => by rw [← hc, smul_smul, mul_comm]
    have hd : ContDiff ℝ 3 fun t : ℝ => f (p + t • v) :=
      (hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).of_le (by norm_cast)
    rw [h, iteratedDeriv_comp_const_mul hd]
    simpa [hc0] using hcub

end Signs

/-- The signs of the birth-death normal form: `-1`, for `i < j`, then `1`, and `0` at the end. -/
def normalSign (n j : ℕ) (i : Fin (n + 1)) : ℝ :=
  if i = Fin.last n then 0 else if (i : ℕ) < j then -1 else 1

/-- The normal form is a weighted sum of squares and a cube. -/
theorem birthDeathNormalForm_eq (j : ℕ) (x : Fin (n + 1) → ℝ) :
    birthDeathNormalForm n j x = ∑ i, normalSign n j i * x i ^ 2 + x (Fin.last n) ^ 3 := by
  rw [birthDeathNormalForm, morseNormalForm, Fin.sum_univ_castSucc]
  simp only [normalSign, Fin.castSucc_ne_last, if_false, if_true, zero_mul, add_zero,
    Fin.val_castSucc]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- The second derivative of the normal form at the origin. -/
theorem fderiv_fderiv_normalForm (j : ℕ) (x y : Fin (n + 1) → ℝ) :
    fderiv ℝ (fderiv ℝ (birthDeathNormalForm n j)) 0 x y =
      2 * ∑ i, normalSign n j i * (x i * y i) := by
  have hN := contDiff_birthDeathNormalForm n j
  have hd : ∀ x : Fin (n + 1) → ℝ, fderiv ℝ (fderiv ℝ (birthDeathNormalForm n j)) 0 x x =
      2 * ∑ i, normalSign n j i * x i ^ 2 := fun x => by
    rw [fderiv_fderiv_birthDeathNormalForm_apply, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
    simp only [normalSign, Fin.castSucc_ne_last, if_false, if_true, zero_mul, mul_zero, add_zero,
      Fin.val_castSucc, hessianWeight]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hs : fderiv ℝ (fderiv ℝ (birthDeathNormalForm n j)) 0 y x =
      fderiv ℝ (fderiv ℝ (birthDeathNormalForm n j)) 0 x y :=
    ((hN.of_le (m := 2) (by norm_cast)).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have h := hd (x + y)
  simp only [map_add, add_apply, hd x, hd y, hs, Pi.add_apply] at h
  have h4 : ∑ i, normalSign n j i * (x i + y i) ^ 2 = ∑ i, normalSign n j i * x i ^ 2 +
      ∑ i, normalSign n j i * y i ^ 2 + 2 * ∑ i, normalSign n j i * (x i * y i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h4] at h
  linarith

/-- The index of the normal form. -/
theorem morseIndex_birthDeathNormalForm {j : ℕ} (hj : j ≤ n) :
    morseIndex 𝓘(ℝ, Fin (n + 1) → ℝ) (birthDeathNormalForm n j) 0 = j := by
  rw [← sigNeg_halfHessian]
  have h : (halfHessian (birthDeathNormalForm n j) 0).toQuadraticMap =
      QuadraticMap.weightedSumSquares ℝ (normalSign n j) := by
    ext x
    rw [LinearMap.BilinMap.toQuadraticMap_apply, halfHessian_apply, fderiv_fderiv_normalForm,
      QuadraticMap.weightedSumSquares_apply]
    simp
  rw [h, QuadraticForm.sigNeg_weightedSumSquares]
  refine (congrArg ncard ?_).trans (ncard_setOf_lt (hj.trans n.le_succ))
  ext i
  simp only [normalSign, mem_ofPred_eq]
  split_ifs with h1 h2
  · simp [h1, hj]
  · simp [h2]
  · simp [h2]

/-- **The derivatives at a birth-death point**: the index, the kernel of the second derivative, and
the third derivative along it. -/
theorem exists_ker_of_isBirthDeathPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p : E} {j : ℕ} (h : IsBirthDeathPoint 𝓘(ℝ, E) f p j) :
    morseIndex 𝓘(ℝ, E) f p = j ∧ ∃ v : E,
      (fderiv ℝ (fderiv ℝ f) p).ker = Submodule.span ℝ {v} ∧
        iteratedDeriv 3 (fun t : ℝ => f (p + t • v)) 0 ≠ 0 := by
  obtain ⟨n, e, φ, hs, h0, hjn, hφ⟩ := h
  have : FiniteDimensional ℝ E := Module.Finite.of_basis e
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, Fin (n + 1) → ℝ) E (Fin (n + 1) → ℝ) ∞ :=
    φ.trans e.equivFunL.toDiffeomorph.toPartialDiffeomorph
  have hp : p ∈ Φ.source := ⟨hs, trivial⟩
  have hΦ0 : Φ p = 0 := by
    change e.equivFunL (φ p) = 0
    rw [h0, map_zero]
  have hev : f =ᶠ[𝓝 p] (fun x => f p + birthDeathNormalForm n j x) ∘ Φ := by
    filter_upwards [φ.open_source.mem_nhds hs] with y hy using hφ y hy
  have hN := contDiff_birthDeathNormalForm n j
  have hg : ContDiff ℝ ∞ fun x => f p + birthDeathNormalForm n j x := contDiff_const.add hN
  have hd : fderiv ℝ (fun x => f p + birthDeathNormalForm n j x) =
      fderiv ℝ (birthDeathNormalForm n j) := funext fun x => fderiv_const_add _
  have hcrit : fderiv ℝ (fun x => f p + birthDeathNormalForm n j x) (Φ p) = 0 := by
    have h4 := fderiv_birthDeathNormalForm n j 0
    rw [Pi.single_zero, zero_pow two_ne_zero, mul_zero, zero_smul] at h4
    rw [hd, hΦ0, h4]
  have hH : ∀ u w, fderiv ℝ (fderiv ℝ f) p u w =
      2 * ∑ i, normalSign n j i * (fderiv ℝ Φ p u i * fderiv ℝ Φ p w i) := fun u w => by
    rw [fderiv_fderiv_of_partialDiffeomorph hp hev (hg.of_le (by norm_cast)).contDiffAt hcrit, hd,
      hΦ0, fderiv_fderiv_normalForm]
  refine ⟨?_, ?_⟩
  · rw [morseIndex_of_partialDiffeomorph hp hev (hg.of_le (by norm_cast)).contDiffAt hcrit, hΦ0]
    refine Eq.trans ?_ (morseIndex_birthDeathNormalForm hjn)
    unfold morseIndex
    simp only [secondDerivInChart_eq_fderiv, hd]
  obtain ⟨v, hv⟩ := (bijective_fderiv_partialDiffeomorph hp).2 (Pi.single (Fin.last n) 1)
  refine ⟨v, ?_, ?_⟩
  · ext u
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hu
      refine ⟨fderiv ℝ Φ p u (Fin.last n), (bijective_fderiv_partialDiffeomorph hp).1 ?_⟩
      rw [map_smul, hv]
      ext i
      by_cases hi : i = Fin.last n
      · simp [hi]
      · obtain ⟨w, hw⟩ := (bijective_fderiv_partialDiffeomorph hp).2 (Pi.single i 1)
        have h5 : fderiv ℝ (fderiv ℝ f) p u w = 0 := DFunLike.congr_fun hu w
        rw [hH, hw] at h5
        have h6 : normalSign n j i * fderiv ℝ Φ p u i = 0 := by
          simpa [Pi.single_apply] using h5
        have h7 : normalSign n j i ≠ 0 := by
          rw [normalSign, if_neg hi]
          split_ifs <;> norm_num
        simp [hi, (mul_eq_zero.1 h6).resolve_left h7]
    · rintro ⟨c, rfl⟩
      refine ContinuousLinearMap.ext fun w => ?_
      change fderiv ℝ (fderiv ℝ f) p (c • v) w = 0
      rw [hH, map_smul, hv]
      simp [Pi.single_apply, normalSign]
  · -- the third derivative along the kernel
    have hline : ContDiff ℝ ∞ fun t : ℝ => p + t • v :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hl0 : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) :=
      hline.continuous.tendsto' 0 p (by simp)
    have hΦs : ∀ y ∈ Φ.source, ContDiffAt ℝ ∞ Φ y := fun y hy =>
      Φ.contMDiffOn.contDiffOn.contDiffAt (Φ.open_source.mem_nhds hy)
    obtain ⟨u, hu, hue⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
      (g := fun t : ℝ => Φ (p + t • v)) ((hl0.eventually (Φ.open_source.mem_nhds hp)).mono
        fun t ht => (hΦs _ ht).comp t hline.contDiffAt)
    have hu0 : u 0 = 0 := hue.self_of_nhds.trans (by simp only [zero_smul, add_zero, hΦ0])
    have hu1 : deriv u 0 = Pi.single (Fin.last n) 1 := by
      rw [hue.deriv_eq, ← hv]
      have h5 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
      have h6 : HasFDerivAt Φ (fderiv ℝ Φ p) (p + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]
        exact ((hΦs p hp).differentiableAt (by simp)).hasFDerivAt
      exact (h6.comp_hasDerivAt (0 : ℝ) h5).deriv
    obtain ⟨u₁, hu₁, e₁, d₁⟩ := SplittingLemma.exists_smul hu
    obtain ⟨u₂, hu₂, e₂, -⟩ := SplittingLemma.exists_smul hu₁
    have hu₁0 : u₁ 0 = Pi.single (Fin.last n) 1 := by
      have h5 := d₁ 0
      rw [zero_add, iteratedDeriv_one, hu1] at h5
      simpa using h5.symm
    have hut : ∀ t i, u t i = t * (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℝ) i +
        t ^ 2 * u₂ t i := fun t i => by
      rw [e₁ t, e₂ t, hu0, hu₁0]
      simp only [Pi.zero_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    let q : ℝ → ℝ := fun t => t * ∑ i, normalSign n j i * u₂ t i ^ 2 +
      (1 + t * u₂ t (Fin.last n)) ^ 3
    have hq : ContDiff ℝ ∞ q := by
      have h5 : ∀ i, ContDiff ℝ ∞ fun t => u₂ t i := fun i => contDiff_pi.1 hu₂ i
      exact (contDiff_id.mul (ContDiff.sum fun i _ => contDiff_const.mul ((h5 i).pow 2))).add
        ((contDiff_const.add (contDiff_id.mul (h5 _))).pow 3)
    have hfq : (fun t : ℝ => f (p + t • v)) =ᶠ[𝓝 0] fun t => f p + t ^ 3 * q t := by
      filter_upwards [hl0.eventually hev, hue] with t ht htu
      rw [ht, Function.comp_apply, ← htu, birthDeathNormalForm_eq]
      have h5 : ∀ i, normalSign n j i * u t i ^ 2 = t ^ 4 * (normalSign n j i * u₂ t i ^ 2) :=
        fun i => by
        rw [hut]
        by_cases hi : i = Fin.last n
        · simp [normalSign, hi]
        · rw [Pi.single_eq_of_ne hi]
          ring
      rw [Finset.sum_congr rfl fun i _ => h5 i, ← Finset.mul_sum, hut, Pi.single_eq_same]
      simp only [q]
      ring
    rw [hfq.iteratedDeriv_eq, SplittingLemma.iteratedDeriv_three_add_cube_mul hq]
    simp [q]

end Manifold
