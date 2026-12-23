import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Conjugation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.CartanSquare
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.ConjugationExpansions
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.TwistedAdjoint

/-!
# Twists of the square of the Cartan part in one leg

The adjoint action of an element of weight `β` in the second leg takes `D^{±2}` to plain tensors of
weights `0`, `β` times `D^{±2}`. Then so do the action followed by a `K` of the right parity and
its conjugate by the antipodes followed by such a `K`, as `S ⊗ S` fixes `D` and reverses products.
These give the values on `D^{±2}` of the conjugations of elements of weight zero by the factors of
the clasp.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.11.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.exists_cartanTwist_adjoint`,
  `exists_cartanTwist_antipode`: the twists in the second leg.
* `Canon.FormalQuantumGroup.IsStandardData.exists_cartanTwist_swap`: those in the first leg.
* `Canon.FormalQuantumGroup.IsStandardData.exists_secondLegTwists_upperClaspFactor`,
  `exists_secondLegTwists_lowerClaspFactor`, `exists_firstLegTwists_upperClaspFactor`,
  `exists_firstLegTwists_lowerClaspFactor`: the conjugations with their twists.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)
open PowerSeries (X)

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  {ι : Type*} {e : ι → FormalQuantumGroup D.a d} {wt : ι → I →₀ ℤ} {s : ι → PowerSeries ℂ}
  (h : IsStandardData D d w)

omit [Fintype I] [DecidableEq I] in
/-- A linear map that takes the pairs of members of weights `ν` to pairs of elements of both
lattices of weights `ν'` takes the plain tensors of weights `ν` to those of weights `ν'`. -/
theorem map_mem_weightTensorCore {ν ν' : Fin 2 → I →₀ ℤ}
    (Φ : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2) {f f' : ι → RootPower D.a d 1}
    (hΦ : ∀ J K, wt J = ν 0 → wt K = ν 1 →
      Φ (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (e J)) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (e K))) =
        rootPlace D.a d (singleLeg (0 : Fin 2)) (f J) * rootPlace D.a d (singleLeg 1) (f' K))
    (hf : ∀ J, wt J = ν 0 →
      f J ∈ weightSpan e wt (ν' 0) ∧ s J • f J ∈ weightLattice e wt s (ν' 0))
    (hf' : ∀ K, wt K = ν 1 →
      f' K ∈ weightSpan e wt (ν' 1) ∧ s K • f' K ∈ weightLattice e wt s (ν' 1))
    {z : RootPower D.a d 2} (hz : z ∈ weightTensorCore e wt s ν) :
    Φ z ∈ weightTensorCore e wt s ν' := by
  have key : ∀ J : {J : Fin 2 → ι // wt ∘ J = ν},
      Φ (legTensor D.a d 2 fun i ↦ rootLeg D.a d 0 (e (J.1 i))) =
        legTensor D.a d 2 ![f (J.1 0), f' (J.1 1)] := fun J ↦ by
    rw [legTensor_pair, legTensor_pair]
    exact hΦ _ _ (congrFun J.2 0) (congrFun J.2 1)
  refine map_mem_integralPart Φ (fun J ↦ ?_) (fun J ↦ ?_) hz <;> rw [key]
  · refine legTensor_mem_weight_parameterSpan fun i ↦ ?_
    fin_cases i
    · exact (hf _ (congrFun J.2 0)).1
    · exact (hf' _ (congrFun J.2 1)).1
  · rw [← MultilinearMap.map_smul_univ]
    refine legTensor_mem_weight_dilatation fun i ↦ ?_
    fin_cases i
    · exact (hf _ (congrFun J.2 0)).2
    · exact (hf' _ (congrFun J.2 1)).2

/-- The antipode in both legs fixes the Cartan factors. -/
theorem rootAntipodeBoth_cartanFactor (C : Matrix I I ℂ) :
    rootAntipodeBoth h (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (cartanFactor C))) =
      rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (cartanFactor C)) := by
  set y := rootMk D.a d 2 (PowerSeries.C
    (algebraMap ℚ ℂ (1 / 2) • ∑ i, ∑ j, C i j • cartanPair i j)) with hy
  have hH : ∀ i, rootAntipode h (rootLeg D.a d 0 (H D.a d i)) = -rootLeg D.a d 0 (H D.a d i) :=
    fun i ↦ by rw [rootAntipode_rootLeg, ← map_neg]; exact congrArg _ (antipodeHom_H _ _ i)
  have hfix : rootAntipodeBoth h y = y := by
    simp only [hy, rootMk_C_cartanExponent, map_sum, LinearMap.map_smul_of_tower,
      rootAntipodeBoth_pair, hH, map_neg, neg_mul_neg]
  have hpow : ∀ n : ℕ, rootAntipodeBoth h (y ^ n) = y ^ n := fun n ↦ by
    induction n with
    | zero => simp [rootAntipodeBoth]
    | succ n ih => rw [pow_succ, rootAntipodeBoth_mul, hfix, ih, ← pow_succ', ← pow_succ]
  have hs := hasAdicSum_rootMk_expSeries (a := D.a) (d := d)
    (algebraMap ℚ ℂ (1 / 2) • ∑ i, ∑ j, C i j • cartanPair i j)
  rw [cartanFactor]
  refine hasAdicSum_rootPower_unique (hs.map (rootAntipodeBoth h)) ?_
  convert hs using 2 with n
  rw [map_smul]
  exact congrArg _ (hpow n)

/-- The antipode in both legs fixes `D²` and `D⁻²`. -/
theorem rootAntipodeBoth_cartanUnit_sq {Q : (RootPower D.a d 2)ˣ}
    (hQ : Q = cartanUnit D d ^ 2 ∨ Q = (cartanUnit D d ^ 2)⁻¹) :
    rootAntipodeBoth h (Q : RootPower D.a d 2) = Q := by
  have e : rootAntipodeBoth h ((cartanUnit D d ^ 2 : (RootPower D.a d 2)ˣ) : RootPower D.a d 2) =
      ((cartanUnit D d ^ 2 : (RootPower D.a d 2)ˣ) : RootPower D.a d 2) := by
    rw [sq, Units.val_mul, rootAntipodeBoth_mul]
    exact congrArg₂ (· * ·) (rootAntipodeBoth_cartanFactor h _) (rootAntipodeBoth_cartanFactor h _)
  rcases hQ with rfl | rfl
  exacts [e, rootAntipodeBoth_inv h e]

namespace IsStandardData

include h in
/-- Conjugation by `D²` or `D⁻²` of a pair of weight elements. -/
theorem exists_cartanUnit_sq_conj_pair {Q : (RootPower D.a d 2)ˣ}
    (hQ : Q = cartanUnit D d ^ 2 ∨ Q = (cartanUnit D d ^ 2)⁻¹) :
    ∃ σ : ℤ, ∀ {γ δ : I →₀ ℤ} {x y : FormalQuantumGroup D.a d},
      IsRootWeight D d γ (rootLeg D.a d 0 x) → IsRootWeight D d δ (rootLeg D.a d 0 y) →
      (Q : RootPower D.a d 2) * (rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 x) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 y)) * (↑Q⁻¹ : RootPower D.a d 2) =
        rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (x * K D.a d (σ • δ + σ • δ))) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (K D.a d (σ • γ + σ • γ) * y)) := by
  rcases hQ with rfl | rfl
  · exact ⟨1, fun hx hy ↦ by simpa using h.cartanUnit_sq_conj_pair hx hy⟩
  refine ⟨-1, @fun γ δ x y hx hy ↦ ?_⟩
  have hx' : IsRootWeight D d γ (rootLeg D.a d 0 (x * K D.a d (-δ + -δ))) := by
    rw [map_mul]; simpa using hx.mul (isRootWeight_rootLeg_K (-δ + -δ))
  have hy' : IsRootWeight D d δ (rootLeg D.a d 0 (K D.a d (-γ + -γ) * y)) := by
    rw [map_mul]; simpa using (isRootWeight_rootLeg_K (-γ + -γ)).mul hy
  have e := h.cartanUnit_sq_conj_pair hx' hy'
  rw [mul_assoc x, ← mul_assoc (K D.a d (γ + γ)), K_mul_K, K_mul_K,
    show -δ + -δ + (δ + δ) = 0 by abel, show γ + γ + (-γ + -γ) = 0 by abel, K_zero_eq_one,
    mul_one, one_mul] at e
  simp only [neg_one_zsmul, inv_inv]
  rw [← e]
  simp only [mul_assoc, Units.inv_mul, mul_one]
  rw [Units.inv_mul_cancel_left]

include h in
/-- `D²` and `D⁻²` commute with pairs of weight zero. -/
theorem commute_cartanUnit_sq_pair {Q : (RootPower D.a d 2)ˣ}
    (hQ : Q = cartanUnit D d ^ 2 ∨ Q = (cartanUnit D d ^ 2)⁻¹) {x y : FormalQuantumGroup D.a d}
    (hx : IsRootWeight D d 0 (rootLeg D.a d 0 x)) (hy : IsRootWeight D d 0 (rootLeg D.a d 0 y)) :
    Commute (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 x) *
      rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 y)) (Q : RootPower D.a d 2) := by
  obtain ⟨σ, hσ⟩ := h.exists_cartanUnit_sq_conj_pair hQ
  have e := hσ hx hy
  rw [smul_zero, add_zero, K_zero_eq_one, mul_one, one_mul] at e
  exact ((Units.mul_inv_eq_iff_eq_mul _).1 e).symm

include h in
/-- The antipode is an involution in weight zero. -/
theorem rootAntipode_rootAntipode_of_weight_zero {x : RootPower D.a d 1}
    (hx : IsRootWeight D d 0 x) : rootAntipode h (rootAntipode h x) = x := by
  rw [rootAntipode_rootAntipode, mk_balancedSeries, mk_balancedSeries, hx.K_mul h.coe_scaling,
    ← parameterHom_T]
  simp [mul_assoc, ← map_mul, K_mul_K, K_zero_eq_one]

variable {u : FormalQuantumGroup D.a d} {β A B σ : I →₀ ℤ} (hu : u ∈ integralForm D.a d)
  (hβ : IsRootWeight D d β (rootLeg D.a d 0 u))

include hu hβ in
/-- The adjoint action in the second leg and its values on `D^{±2}`. -/
theorem exists_adjoint_secondLeg :
    ∃ M : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2,
      (∀ a b, M (rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) b) =
        rootPlace D.a d (singleLeg (0 : Fin 2)) a *
          rootPlace D.a d (singleLeg 1) (rootExtend (h.adjoint u) b)) ∧
      ∀ Q : (RootPower D.a d 2)ˣ, Q = cartanUnit D d ^ 2 ∨ Q = (cartanUnit D d ^ 2)⁻¹ →
        M Q * (↑Q⁻¹ : RootPower D.a d 2) ∈
          weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ![0, β] := by
  refine ⟨sandwichLeg h (1 : Fin 2) (h.rootComul (rootLeg D.a d 0 u)), fun a b ↦ ?_, fun Q hQ ↦ ?_⟩
  · rw [sandwichLeg_one_pair, sandwichLeg_rootComul_rootLeg]
  · rcases hQ with rfl | rfl
    · exact h.sandwichLeg_cartanUnit_sq_mem hu hβ
    · rw [inv_inv]
      exact h.sandwichLeg_cartanUnit_sq_inv_mem hu hβ

include hu hβ in
/-- The adjoint action in the second leg followed by an even `K`. -/
theorem exists_cartanTwist_adjoint (hAB : A + B = σ + σ) :
    ∃ L : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2,
      (∀ a b, L (rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) b) =
        rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1)
          (rootExtend (h.adjoint u) b * rootLeg D.a d 0 (K D.a d A))) ∧
      ∀ Q : (RootPower D.a d 2)ˣ, Q = cartanUnit D d ^ 2 ∨ Q = (cartanUnit D d ^ 2)⁻¹ →
        L Q * (↑Q⁻¹ : RootPower D.a d 2) *
            rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d B)) ∈
          weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ![0, β] := by
  obtain ⟨M, hM, hW⟩ := h.exists_adjoint_secondLeg hu hβ
  refine ⟨LinearMap.mulRight (PowerSeries ℂ)
    (rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d A))) ∘ₗ M,
    fun a b ↦ ?_, fun Q hQ ↦ ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.mulRight_apply, hM, mul_assoc, ← map_mul]
  · have hc : Commute (rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d A)))
        (↑Q⁻¹ : RootPower D.a d 2) := by
      have := h.commute_cartanUnit_sq_pair hQ (x := 1) (y := K D.a d A)
        (by rw [map_one]; exact IsRootWeight.one) (isRootWeight_rootLeg_K A)
      simpa using this.units_inv_right
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc (M _), hc.eq, ← mul_assoc,
      mul_assoc, ← map_mul, ← map_mul, K_mul_K, hAB]
    have hone : rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d (σ + σ))) ∈
        weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) 0 := by
      have := legTensor_mem_weightTensorCore (e := evenMonomial D d w) (wt := pbwWeight D)
        (s := pbwScaleRoot D) (ν := 0)
        (x := ![rootLeg D.a d 0 (K D.a d (0 + 0)), rootLeg D.a d 0 (K D.a d (σ + σ))])
        (Fin.forall_fin_two.2
          ⟨h.K_add_self_mem_weightLattice _, h.K_add_self_mem_weightLattice _⟩)
        (Fin.forall_fin_two.2 ⟨h.K_add_self_mem_weightSpan _, h.K_add_self_mem_weightSpan _⟩)
      rw [legTensor_pair] at this
      simpa [K_zero_eq_one] using this
    simpa using mul_mem_weightTensorCore h.rootLeg_evenMonomial_mul_mem
      h.smul_rootLeg_evenMonomial_mul_mem (hW Q hQ) hone

include hu hβ in
/-- The conjugate by the antipodes of the adjoint action in the second leg, after an even `K`. -/
theorem exists_cartanTwist_antipode (c : ℤ[T;T⁻¹]) (hAB : A + B + β = σ + σ) :
    ∃ L : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2,
      (∀ a b, IsRootWeight D d 0 b →
        L (rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) b) =
          rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1)
            (parameterHom c • (rootLeg D.a d 0 (K D.a d A) *
              rootAntipode h (rootExtend (h.adjoint u) (rootAntipode h b))))) ∧
      ∀ Q : (RootPower D.a d 2)ˣ, Q = cartanUnit D d ^ 2 ∨ Q = (cartanUnit D d ^ 2)⁻¹ →
        L Q * (↑Q⁻¹ : RootPower D.a d 2) *
            rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d B)) ∈
          weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ![0, β] := by
  obtain ⟨M, hM, hW⟩ := h.exists_adjoint_secondLeg hu hβ
  set ρ := ∑ r : Fin w.length, D.wordRoot w r with hρ
  set g : ℤ → RootPower D.a d 2 := fun n ↦
    rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (K D.a d (n • ρ))) with hg
  refine ⟨parameterHom c • (LinearMap.mulLeft (PowerSeries ℂ)
      (rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d A))) ∘ₗ
        rootAntipodeBoth h ∘ₗ M ∘ₗ rootAntipodeBoth h ∘ₗ
          LinearMap.mulLeft (PowerSeries ℂ) (g 1) ∘ₗ LinearMap.mulRight (PowerSeries ℂ) (g (-1))),
    fun a b hb ↦ ?_, fun Q hQ ↦ ?_⟩
  · have e : g 1 * (rootPlace D.a d (singleLeg (0 : Fin 2)) a *
          rootPlace D.a d (singleLeg 1) b * g (-1)) =
        rootPlace D.a d (singleLeg (0 : Fin 2))
            (rootLeg D.a d 0 (K D.a d ρ) * a * rootLeg D.a d 0 (K D.a d (-ρ))) *
          rootPlace D.a d (singleLeg 1) b := by
      simp only [hg, one_smul, neg_one_smul, map_mul]
      rw [mul_assoc (rootPlace D.a d (singleLeg 0) a),
        (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) b _).eq]
      simp only [mul_assoc]
    have hS : rootAntipode h (rootAntipode h
        (rootLeg D.a d 0 (K D.a d ρ) * a * rootLeg D.a d 0 (K D.a d (-ρ)))) = a := by
      simp [rootAntipode_rootAntipode, mk_balancedSeries, ← hρ, ← mul_assoc, ← map_mul, K_mul_K,
        K_zero_eq_one]
      simp [mul_assoc, ← map_mul, K_mul_K, K_zero_eq_one]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, e, rootAntipodeBoth_pair, hM, hS]
    rw [← mul_assoc, (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide)
      (rootLeg D.a d 0 (K D.a d A)) a).eq, mul_assoc, ← map_mul, map_smul, mul_smul_comm]
  · obtain ⟨τ, hτ⟩ := h.exists_cartanUnit_sq_conj_pair hQ
    have hgQ : ∀ n, Commute (g n) (Q : RootPower D.a d 2) := fun n ↦ by
      simpa [hg] using h.commute_cartanUnit_sq_pair hQ (x := K D.a d (n • ρ)) (y := 1)
        (isRootWeight_rootLeg_K _) (by rw [map_one]; exact IsRootWeight.one)
    have hfix : g 1 * ((Q : RootPower D.a d 2) * g (-1)) = Q := by
      rw [← mul_assoc, (hgQ 1).eq, mul_assoc]
      simp only [hg, one_smul, neg_one_smul, ← map_mul, K_mul_K, add_neg_cancel, K_zero_eq_one,
        map_one, mul_one]
    set V := M Q * (↑Q⁻¹ : RootPower D.a d 2) with hV
    have hMQ : M Q = V * (Q : RootPower D.a d 2) := by rw [hV, Units.inv_mul_cancel_right]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, hfix, rootAntipodeBoth_cartanUnit_sq h hQ]
    rw [hMQ, rootAntipodeBoth_mul, rootAntipodeBoth_cartanUnit_sq h hQ]
    let Φ : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2 := parameterHom c •
      (LinearMap.mulLeft (PowerSeries ℂ)
          (rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d A))) ∘ₗ
        LinearMap.mulRight (PowerSeries ℂ)
          (rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d B))) ∘ₗ
        LinearMap.mulLeft (PowerSeries ℂ) (Q : RootPower D.a d 2) ∘ₗ
        LinearMap.mulRight (PowerSeries ℂ) (↑Q⁻¹ : RootPower D.a d 2) ∘ₗ rootAntipodeBoth h)
    convert map_mem_weightTensorCore (ν := ![0, β]) (ν' := ![0, β]) Φ
      (f := fun J ↦ rootAntipode h (rootLeg D.a d 0 (evenMonomial D d w J)) *
        rootLeg D.a d 0 (K D.a d (τ • β + τ • β)))
      (f' := fun J ↦ parameterHom c • (rootLeg D.a d 0 (K D.a d A) *
        rootAntipode h (rootLeg D.a d 0 (evenMonomial D d w J)) * rootLeg D.a d 0 (K D.a d B)))
      (fun J L hJ hL ↦ ?_) (fun J hJ ↦ ?_) (fun J hJ ↦ ?_) (hW Q hQ) using 1
    · simp [Φ, hV, mul_assoc]
    · have hx : IsRootWeight D d (0 : I →₀ ℤ)
          (rootLeg D.a d 0 (h.antipode (evenMonomial D d w J)).unop) := by
        rw [← rootAntipode_rootLeg]
        simpa [hJ] using (isRootWeight_evenMonomial h J).rootAntipode h
      have hy : IsRootWeight D d β
          (rootLeg D.a d 0 (h.antipode (evenMonomial D d w L)).unop) := by
        rw [← rootAntipode_rootLeg]
        simpa [hL] using (isRootWeight_evenMonomial h L).rootAntipode h
      simp only [Φ, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, rootAntipodeBoth_pair, rootAntipode_rootLeg, map_smul,
        mul_smul_comm]
      rw [← mul_assoc (Q : RootPower D.a d 2), hτ hx hy, smul_zero, add_zero, K_zero_eq_one,
        one_mul, map_mul (rootLeg D.a d (0 : Fin 1))]
      congr 1
      simp only [← mul_assoc]
      rw [(commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide)
        (rootLeg D.a d 0 (K D.a d A)) _).eq]
      simp only [map_mul, mul_assoc]
    · simp only [Matrix.cons_val_zero] at hJ ⊢
      have e := rootAntipode_mul_K_mem_weightSpan h (pbwWeight D J)
        (x := rootLeg D.a d 0 (evenMonomial D d w J)) (Submodule.subset_span ⟨⟨J, rfl⟩, rfl⟩)
      have e' := rootAntipode_mul_K_mem_weightLattice h (pbwWeight D J)
        (x := pbwScaleRoot D J • rootLeg D.a d 0 (evenMonomial D d w J))
        (Submodule.subset_span ⟨⟨J, rfl⟩, rfl⟩)
      rw [hJ, K_zero_eq_one, map_one, mul_one] at e e'
      rw [map_smul] at e'
      refine ⟨?_, ?_⟩
      · simpa using mul_mem_weightSpan_of_gen h.rootLeg_evenMonomial_mul_mem e
          (h.K_add_self_mem_weightSpan (τ • β))
      · simpa [smul_mul_assoc] using mul_mem_weightLattice_of_gen
          h.smul_rootLeg_evenMonomial_mul_mem e' (h.K_add_self_mem_weightLattice (τ • β))
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hJ ⊢
      have e := rootAntipode_mul_K_mem_weightSpan h (pbwWeight D J)
        (x := rootLeg D.a d 0 (evenMonomial D d w J)) (Submodule.subset_span ⟨⟨J, rfl⟩, rfl⟩)
      have e' := rootAntipode_mul_K_mem_weightLattice h (pbwWeight D J)
        (x := pbwScaleRoot D J • rootLeg D.a d 0 (evenMonomial D d w J))
        (Submodule.subset_span ⟨⟨J, rfl⟩, rfl⟩)
      rw [hJ] at e e'
      rw [map_smul, smul_mul_assoc] at e'
      set Z := rootAntipode h (rootLeg D.a d 0 (evenMonomial D d w J)) with hZ
      have hwZ : IsRootWeight D d β Z := hJ ▸ (isRootWeight_evenMonomial h J).rootAntipode h
      have hmove : rootLeg D.a d 0 (K D.a d A) * Z * rootLeg D.a d 0 (K D.a d B) =
          parameterHom (T (D.form A β)) •
            (Z * rootLeg D.a d 0 (K D.a d β) * rootLeg D.a d 0 (K D.a d ((σ - β) + (σ - β)))) := by
        rw [hwZ.K_mul h.coe_scaling, ← parameterHom_T, smul_mul_assoc, mul_assoc, mul_assoc,
          ← map_mul, ← map_mul, K_mul_K, K_mul_K, show β + (σ - β + (σ - β)) = A + B by
            rw [show σ - β + (σ - β) = σ + σ - β - β by abel, ← hAB]; abel]
      simp only [hmove]
      refine ⟨(weightSpan _ _ _).smul_mem (⟨_, c, rfl⟩ : ↥parameterHom.range)
        ((weightSpan _ _ _).smul_mem (⟨_, _, rfl⟩ : ↥parameterHom.range) ?_), ?_⟩
      · simpa using mul_mem_weightSpan_of_gen h.rootLeg_evenMonomial_mul_mem e
          (h.K_add_self_mem_weightSpan (σ - β))
      · rw [smul_comm (pbwScaleRoot D J), smul_comm (pbwScaleRoot D J)]
        refine (weightLattice _ _ _ _).smul_mem (⟨_, parameterHom_mem c⟩ : rootCyclotomicRing)
          ((weightLattice _ _ _ _).smul_mem (⟨_, parameterHom_mem _⟩ : rootCyclotomicRing) ?_)
        simpa [smul_mul_assoc] using mul_mem_weightLattice_of_gen
          h.smul_rootLeg_evenMonomial_mul_mem e' (h.K_add_self_mem_weightLattice (σ - β))

include h in
/-- A twist in the second leg gives one in the first. -/
theorem exists_cartanTwist_swap {P : RootPower D.a d 1 → Prop}
    {f : RootPower D.a d 1 → RootPower D.a d 1}
    (hL : ∃ L : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2,
      (∀ a b, P b → L (rootPlace D.a d (singleLeg (0 : Fin 2)) a *
          rootPlace D.a d (singleLeg 1) b) =
        rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) (f b)) ∧
      ∀ Q : (RootPower D.a d 2)ˣ, Q = cartanUnit D d ^ 2 ∨ Q = (cartanUnit D d ^ 2)⁻¹ →
        L Q * (↑Q⁻¹ : RootPower D.a d 2) *
            rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d (0 : I →₀ ℤ))) ∈
          weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ![0, β]) :
    ∃ L : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2,
      (∀ a b, P a → L (rootPlace D.a d (singleLeg (0 : Fin 2)) a *
          rootPlace D.a d (singleLeg 1) b) =
        rootPlace D.a d (singleLeg (0 : Fin 2)) (f a) * rootPlace D.a d (singleLeg 1) b) ∧
      ∀ Q : (RootPower D.a d 2)ˣ, Q = cartanUnit D d ^ 2 ∨ Q = (cartanUnit D d ^ 2)⁻¹ →
        L Q * (↑Q⁻¹ : RootPower D.a d 2) ∈
          weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ![β, 0] := by
  obtain ⟨L, hpair, hcore⟩ := hL
  set S := rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) with hS
  have hswap : ∀ a b, S (rootPlace D.a d (singleLeg (0 : Fin 2)) a *
      rootPlace D.a d (singleLeg 1) b) =
        rootPlace D.a d (singleLeg (0 : Fin 2)) b * rootPlace D.a d (singleLeg 1) a := fun a b ↦ by
    rw [hS, map_mul, rootPlace_swap_zero, rootPlace_swap_one]
    exact (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _).eq
  refine ⟨S.toLinearMap ∘ₗ L ∘ₗ S.toLinearMap, fun a b ha ↦ ?_, fun Q hQ ↦ ?_⟩
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hswap, hpair b a ha]
  · have hC : Units.map S.toMonoidHom (cartanUnit D d) = cartanUnit D d :=
      Units.ext h.rootPlace_swap_cartanUnit
    have hQ' : Units.map S.toMonoidHom Q = Q := by
      rcases hQ with rfl | rfl <;> simp only [map_inv, map_pow, hC]
    have e1 : S (Q : RootPower D.a d 2) = Q := congrArg Units.val hQ'
    have e2 : S (↑Q⁻¹ : RootPower D.a d 2) = ↑Q⁻¹ :=
      congrArg (fun v : (RootPower D.a d 2)ˣ ↦ ((v⁻¹ : (RootPower D.a d 2)ˣ) : RootPower D.a d 2))
        hQ'
    have hm := rootPlace_swap_mem_weightTensorCore (hcore Q hQ)
    rw [show (Equiv.swap (0 : Fin 2) 1).toEmbedding = pairLeg (show (1 : Fin 2) ≠ 0 by decide) from
      Function.Embedding.ext fun i ↦ by fin_cases i <;> rfl, K_zero_eq_one, map_one, map_one,
      mul_one] at hm
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, e1]
    rw [← e2, ← map_mul]
    exact hm

include h in
/-- Conjugation of the second leg by `R₂₁ D⁻¹` with the twists of `D^{±2}`. -/
theorem exists_secondLegTwists_upperClaspFactor :
    ∃ (ν : (Fin w.length → ℕ) → ℕ) (g : (Fin w.length → ℕ) → I →₀ ℤ)
      (φ : (Fin w.length → ℕ) → RootPower D.a d 1)
      (δ : (Fin w.length → ℕ) → (I →₀ ℤ) →
        RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1),
      IsSecondLegConjugation (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν g φ δ
        (upperClaspFactor h) ∧
      ∀ q, ∃ L : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2,
        (∀ a b, IsRootWeight D d 0 a →
          L (rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) b) =
            rootPlace D.a d (singleLeg (0 : Fin 2)) (δ q 0 a) * rootPlace D.a d (singleLeg 1) b) ∧
        ∀ E : (RootPower D.a d 2)ˣ, E = cartanUnit D d ^ 2 ∨ E = (cartanUnit D d ^ 2)⁻¹ →
          L E * (↑E⁻¹ : RootPower D.a d 2) ∈
            weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ![-g q, 0] := by
  obtain ⟨ν, g, φ, δ, hx, hδ⟩ := h.exists_isSecondLegConjugation_upperClaspFactor
  refine ⟨ν, g, φ, δ, hx, fun q ↦ ?_⟩
  obtain ⟨u, hu, hβ, hδu⟩ := hδ q
  obtain ⟨L, hL, hL'⟩ := h.exists_cartanTwist_adjoint hu hβ (A := 0) (B := 0) (σ := 0) rfl
  refine h.exists_cartanTwist_swap ⟨L, fun a b _ ↦ ?_, hL'⟩
  rw [hL, hδu, K_zero_eq_one, map_one, mul_one]

include h in
/-- Conjugation of the second leg by `D⁻¹ R` with the twists of `D^{±2}`. -/
theorem exists_secondLegTwists_lowerClaspFactor :
    ∃ (ν : (Fin w.length → ℕ) → ℕ) (g : (Fin w.length → ℕ) → I →₀ ℤ)
      (φ : (Fin w.length → ℕ) → RootPower D.a d 1)
      (δ : (Fin w.length → ℕ) → (I →₀ ℤ) →
        RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1),
      IsSecondLegConjugation (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν g φ δ
        (lowerClaspFactor h) ∧
      ∀ q, ∃ L : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2,
        (∀ a b, IsRootWeight D d 0 a →
          L (rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) b) =
            rootPlace D.a d (singleLeg (0 : Fin 2)) (δ q 0 a) * rootPlace D.a d (singleLeg 1) b) ∧
        ∀ E : (RootPower D.a d 2)ˣ, E = cartanUnit D d ^ 2 ∨ E = (cartanUnit D d ^ 2)⁻¹ →
          L E * (↑E⁻¹ : RootPower D.a d 2) ∈
            weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ![-g q, 0] := by
  obtain ⟨ν, g, φ, δ, hx, hδ⟩ := h.exists_isSecondLegConjugation_lowerClaspFactor
  refine ⟨ν, g, φ, δ, hx, fun q ↦ ?_⟩
  obtain ⟨u, hu, hβ, hδu⟩ := hδ q
  obtain ⟨L, hL, hL'⟩ := h.exists_cartanTwist_antipode hu hβ (A := -g q) (B := 0) (σ := -g q)
    (T (D.form (-g q) (g q))) (by rw [add_zero])
  refine h.exists_cartanTwist_swap ⟨L, fun a b hb ↦ ?_, hL'⟩
  rw [hL a b hb, ← hδu, h.rootAntipode_rootAntipode_of_weight_zero hb]

include h in
/-- Conjugation of the first leg by `R₂₁ D⁻¹` with the twists of `D^{±2}`. -/
theorem exists_firstLegTwists_upperClaspFactor :
    ∃ (ν : (Fin w.length → ℕ) → ℕ) (g : (Fin w.length → ℕ) → I →₀ ℤ)
      (η : (Fin w.length → ℕ) → RootPower D.a d 1)
      (δ : (Fin w.length → ℕ) → (I →₀ ℤ) →
        RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1),
      IsFirstLegConjugation (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν g η δ
        (upperClaspFactor h) ∧
      ∀ q, ∃ L : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2,
        (∀ a b, IsRootWeight D d 0 b →
          L (rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) b) =
            rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) (δ q 0 b)) ∧
        ∀ E : (RootPower D.a d 2)ˣ, E = cartanUnit D d ^ 2 ∨ E = (cartanUnit D d ^ 2)⁻¹ →
          L E * (↑E⁻¹ : RootPower D.a d 2) *
              rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d (-g q))) ∈
            weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ![0, -g q] := by
  obtain ⟨ν, g, η, δ, hx, hδ⟩ := h.exists_isFirstLegConjugation_upperClaspFactor
  refine ⟨ν, g, η, δ, hx, fun q ↦ ?_⟩
  obtain ⟨u, hu, hβ, hδu⟩ := hδ q
  obtain ⟨L, hL, hL'⟩ := h.exists_cartanTwist_antipode hu hβ (A := 0) (B := -g q) (σ := -g q) 1
    (by rw [zero_add])
  refine ⟨L, fun a b hb ↦ ?_, hL'⟩
  rw [hL a b hb, K_zero_eq_one, map_one, map_one, one_mul, one_smul, ← hδu,
    h.rootAntipode_rootAntipode_of_weight_zero hb]

include h in
/-- Conjugation of the first leg by `D⁻¹ R` with the twists of `D^{±2}`. -/
theorem exists_firstLegTwists_lowerClaspFactor :
    ∃ (ν : (Fin w.length → ℕ) → ℕ) (g : (Fin w.length → ℕ) → I →₀ ℤ)
      (η : (Fin w.length → ℕ) → RootPower D.a d 1)
      (δ : (Fin w.length → ℕ) → (I →₀ ℤ) →
        RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1),
      IsFirstLegConjugation (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν g η δ
        (lowerClaspFactor h) ∧
      ∀ q, ∃ L : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2,
        (∀ a b, IsRootWeight D d 0 b →
          L (rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) b) =
            rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) (δ q 0 b)) ∧
        ∀ E : (RootPower D.a d 2)ˣ, E = cartanUnit D d ^ 2 ∨ E = (cartanUnit D d ^ 2)⁻¹ →
          L E * (↑E⁻¹ : RootPower D.a d 2) *
              rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d (-g q))) ∈
            weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ![0, -g q] := by
  obtain ⟨ν, g, η, δ, hx, hδ⟩ := h.exists_isFirstLegConjugation_lowerClaspFactor
  refine ⟨ν, g, η, δ, hx, fun q ↦ ?_⟩
  obtain ⟨u, hu, hβ, hδu⟩ := hδ q
  obtain ⟨L, hL, hL'⟩ := h.exists_cartanTwist_adjoint hu hβ (A := -g q) (B := -g q) (σ := -g q) rfl
  exact ⟨L, fun a b _ ↦ by rw [hL, hδu], hL'⟩

end IsStandardData

end Canon.FormalQuantumGroup

end
