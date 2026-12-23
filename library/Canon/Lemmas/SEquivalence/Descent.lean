/-
Rationally congruent Seifert matrices with the same stable lattice.
-/
import Canon.Lemmas.SEquivalence.Step
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Descent on a lattice

Let `W = G V Gᵀ` over `ℚ` for admissible integer matrices, and `Z = S⁻¹ W` for `S = W - Wᵀ`.  The
vectors that `Gᵀ` sends to integral ones form a submodule of `ℤⁿ` which `Z` keeps.  If a power of
`Z (1 - Z)` takes every vector into it, a vector outside that `Z` or `1 - Z` takes inside gives a
step to a matrix related to `V` with a larger submodule, and at the top `G` is integral.

* `Matrix.IsSEquivClosed.rel_of_rat_congruent`: the two matrices are related.
-/

namespace Matrix

open Sum

variable {ι κ μ : Type}

/-- An integer matrix with rational entries. -/
def ratMat (A : Matrix ι κ ℤ) : Matrix ι κ ℚ :=
  A.map Int.cast

/-- An integer vector with rational entries. -/
def ratVec (x : ι → ℤ) : ι → ℚ :=
  fun i => x i

/-- An integer matrix is determined by its rational matrix. -/
theorem ratMat_injective : Function.Injective (ratMat : Matrix ι κ ℤ → Matrix ι κ ℚ) :=
  map_injective Int.cast_injective

/-- An integer vector is determined by its rational vector. -/
theorem ratVec_injective : Function.Injective (ratVec : (ι → ℤ) → ι → ℚ) :=
  fun _ _ h => funext fun i => Int.cast_injective (congrFun h i)

/-- Passing to rational entries commutes with transposition. -/
theorem ratMat_transpose (A : Matrix ι κ ℤ) : ratMat A.transpose = (ratMat A).transpose :=
  rfl

/-- Passing to rational entries commutes with subtraction. -/
theorem ratMat_sub (A B : Matrix ι κ ℤ) : ratMat (A - B) = ratMat A - ratMat B :=
  Matrix.map_sub _ Int.cast_sub A B

/-- The rational matrix of the identity is the identity. -/
theorem ratMat_one [DecidableEq ι] : ratMat (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

/-- Passing to rational entries commutes with matrix products. -/
theorem ratMat_mul [Fintype κ] (A : Matrix ι κ ℤ) (B : Matrix κ μ ℤ) :
    ratMat (A * B) = ratMat A * ratMat B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

/-- Passing to rational entries commutes with applying a matrix to a vector. -/
theorem ratMat_mulVec [Fintype κ] (A : Matrix ι κ ℤ) (x : κ → ℤ) :
    ratMat A *ᵥ ratVec x = ratVec (A *ᵥ x) :=
  funext fun i => (RingHom.map_mulVec (Int.castRingHom ℚ) A x i).symm

/-- The dot product of the rational vectors is the integer dot product. -/
theorem ratVec_dotProduct [Fintype ι] (x y : ι → ℤ) :
    ratVec x ⬝ᵥ ratVec y = ((x ⬝ᵥ y : ℤ) : ℚ) := by
  simp [ratVec, dotProduct]

/-- Passing to rational entries commutes with integer scalars. -/
theorem ratVec_smul (c : ℤ) (x : ι → ℤ) : ratVec (c • x) = (c : ℚ) • ratVec x :=
  funext fun i => by simp [ratVec]

/-- The integral vectors. -/
def integralVec (ι : Type) : Submodule ℤ (ι → ℚ) :=
  LinearMap.range ((Int.castAddHom ℚ).toIntLinearMap.compLeft ι)

/-- A rational vector is integral when it comes from an integer vector. -/
theorem mem_integralVec {x : ι → ℚ} : x ∈ integralVec ι ↔ ∃ c, ratVec c = x :=
  Iff.rfl

/-- The vectors that `Gᵀ` makes integral. -/
noncomputable def integralPreimage [Fintype κ] (G : Matrix κ ι ℚ) : Submodule ℤ (κ → ℤ) :=
  (integralVec ι).comap ((G.transpose.mulVecLin.restrictScalars ℤ).comp
    ((Int.castAddHom ℚ).toIntLinearMap.compLeft κ))

/-- An integer vector is in the preimage when the transpose of `G` sends it to an integral one. -/
theorem mem_integralPreimage [Fintype κ] {G : Matrix κ ι ℚ} {w : κ → ℤ} :
    w ∈ integralPreimage G ↔ ∃ c, ratVec c = G.transpose *ᵥ ratVec w :=
  Iff.rfl

/-- A multiple of a rational vector is integral. -/
theorem exists_pos_smul_mem_integralVec [Fintype ι] (x : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ (m : ℤ) • x ∈ integralVec ι := by
  classical
  refine ⟨∏ i, (x i).den, Finset.prod_pos fun i _ => (x i).den_pos, mem_integralVec.2
    ⟨fun i => (x i).num * ∏ j ∈ Finset.univ.erase i, ((x j).den : ℤ), funext fun i => ?_⟩⟩
  rw [Pi.smul_apply, zsmul_eq_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [ratVec]
  push_cast
  linear_combination (-(∏ j ∈ Finset.univ.erase i, ((x j).den : ℚ))) * Rat.mul_den_eq_num (x i)

variable [Fintype ι] [DecidableEq ι]

/-- The operators `S⁻¹ V` correspond. -/
theorem mul_transpose_eq {V W Wi : Matrix ι ι ℤ} {G : Matrix ι ι ℚ}
    (hWi : (W - W.transpose) * Wi = 1) (hW : ratMat W = G * ratMat V * G.transpose) :
    ratMat V * G.transpose = ratMat (V - V.transpose) * G.transpose * ratMat (Wi * W) := by
  have hS : G * ratMat (V - V.transpose) * G.transpose = ratMat (W - W.transpose) := by
    simp [ratMat_sub, ratMat_transpose, hW, transpose_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
  have h : G * (ratMat (V - V.transpose) * G.transpose * ratMat Wi) = 1 := by
    simp only [← Matrix.mul_assoc]
    rw [hS, ← ratMat_mul, hWi, ratMat_one]
  rw [ratMat_mul, hW]
  simp only [← Matrix.mul_assoc]
  rw [mul_eq_one_comm.1 h, Matrix.one_mul]

namespace IsSEquivClosed

variable {R : ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι ι ℤ → Matrix κ κ ℤ → Prop}
  (hR : IsSEquivClosed R)

include hR in
/-- **A vector outside that `Z` takes inside gives a larger submodule.** -/
theorem exists_larger {V Si W Wi : Matrix ι ι ℤ} {G : Matrix ι ι ℚ}
    (hSi : (V - V.transpose) * Si = 1) (hWi : (W - W.transpose) * Wi = 1)
    (hW : ratMat W = G * ratMat V * G.transpose) {w : ι → ℤ} (hw : w ∉ integralPreimage G)
    (hz : (Wi * W) *ᵥ w ∈ integralPreimage G) :
    ∃ (V₁ Si₁ : Matrix ι ι ℤ) (G₁ : Matrix ι ι ℚ), R V V₁ ∧ (V₁ - V₁.transpose) * Si₁ = 1 ∧
      ratMat W = G₁ * ratMat V₁ * G₁.transpose ∧ integralPreimage G < integralPreimage G₁ := by
  classical
  -- reduce to a vector of which a prime multiple is inside
  have hex : ∃ m : ℕ, 0 < m ∧ (m : ℤ) • w ∈ integralPreimage G := by
    obtain ⟨m, hm, hmem⟩ := exists_pos_smul_mem_integralVec (G.transpose *ᵥ ratVec w)
    obtain ⟨c, hc⟩ := mem_integralVec.1 hmem
    exact ⟨m, hm, mem_integralPreimage.2 ⟨c, by
      rw [hc, ratVec_smul, mulVec_smul, Int.cast_smul_eq_zsmul]⟩⟩
  obtain ⟨hm, hmmem⟩ := Nat.find_spec hex
  set m := Nat.find hex
  have hm1 : m ≠ 1 := fun h => hw (by simpa [h] using hmmem)
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm1
  obtain ⟨w', hw'⟩ : ∃ w', w' = ((m / p : ℕ) : ℤ) • w := ⟨_, rfl⟩
  have hw'mem : w' ∉ integralPreimage G := fun h => Nat.find_min hex
    (Nat.div_lt_self hm hp.one_lt)
    ⟨Nat.div_pos (Nat.minFac_le hm) hp.pos, hw' ▸ h⟩
  have hpw' : (p : ℤ) • w' ∈ integralPreimage G := by
    rw [hw', smul_smul, ← Nat.cast_mul, Nat.mul_div_cancel' m.minFac_dvd]
    exact hmmem
  have hz' : (Wi * W) *ᵥ w' ∈ integralPreimage G := by
    rw [hw', mulVec_smul]
    exact Submodule.smul_mem _ _ hz
  -- the vector and its primitive part
  obtain ⟨c, hc⟩ := mem_integralPreimage.1 hpw'
  obtain ⟨b, hb⟩ : ∃ b, b = G.transpose *ᵥ ratVec w' := ⟨_, rfl⟩
  have hc' : ratVec c = (p : ℚ) • b := by
    rw [hc, ratVec_smul, mulVec_smul, Int.cast_natCast, hb]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hc₀ : c ≠ 0 := by
    rintro rfl
    have hb₀ : b = 0 :=
      (smul_eq_zero.1 (hc'.symm.trans (funext fun i => by simp [ratVec]))).resolve_left hp0
    refine hw'mem (mem_integralPreimage.2 ⟨0, ?_⟩)
    rw [← hb, hb₀]
    funext i
    simp [ratVec]
  obtain ⟨g, v, d, hg₀, rfl, hd⟩ := exists_primitive hc₀
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hpg : ¬(p : ℤ) ∣ g := by
    rintro ⟨g', rfl⟩
    refine hw'mem (mem_integralPreimage.2 ⟨g' • v, smul_right_injective _ hp0 ?_⟩)
    dsimp only
    rw [← hb, ← hc', ← Int.cast_natCast, ← ratVec_smul, smul_smul]
  have hcop : IsCoprime (p : ℤ) g := hpZ.coprime_iff_not_dvd.2 hpg
  -- the divisibilities
  obtain ⟨ξ, hξ⟩ := mem_integralPreimage.1 hz'
  have hVv : ∀ i, (p : ℤ) ∣ (V *ᵥ v) i := fun i => by
    have h : ratVec (V *ᵥ (g • v)) = ratVec ((p : ℤ) • ((V - V.transpose) *ᵥ ξ)) := by
      rw [← ratMat_mulVec, hc', mulVec_smul, hb, mulVec_mulVec, mul_transpose_eq hWi hW,
        ← mulVec_mulVec, ← mulVec_mulVec, ratMat_mulVec, ← hξ, ratMat_mulVec, ratVec_smul,
        Int.cast_natCast]
    have hi := congrFun (ratVec_injective h) i
    rw [mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hi
    exact hcop.dvd_of_dvd_mul_left ⟨_, hi⟩
  have hpair : ∀ (M : Matrix ι ι ℤ) (x : ι → ℤ) (y : ι → ℤ),
      ratVec x = G.transpose *ᵥ ratVec y →
        ((g * (v ⬝ᵥ (M *ᵥ x)) : ℤ) : ℚ) =
          (p : ℚ) * (ratVec w' ⬝ᵥ ((G * ratMat M * G.transpose) *ᵥ ratVec y)) := by
    intro M x y hxy
    rw [← smul_eq_mul g, ← smul_dotProduct, ← ratVec_dotProduct, ← ratMat_mulVec, hc', hxy,
      smul_dotProduct, smul_eq_mul, hb, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec (ratVec w') G, ← mulVec_transpose]
  have hvVv : (p : ℤ) * p ∣ v ⬝ᵥ (V *ᵥ v) := by
    have h := hpair V (g • v) ((p : ℤ) • w') (by
      rw [hc', ratVec_smul, mulVec_smul, Int.cast_natCast, hb])
    rw [← hW, ratVec_smul, mulVec_smul, dotProduct_smul, smul_eq_mul, mulVec_smul,
      dotProduct_smul, smul_eq_mul, ratMat_mulVec, ratVec_dotProduct] at h
    have h' : g * g * (v ⬝ᵥ (V *ᵥ v)) = (p : ℤ) * p * (w' ⬝ᵥ (W *ᵥ w')) := by
      apply Int.cast_injective (α := ℚ)
      push_cast at h ⊢
      linear_combination h
    exact ((hcop.mul_left hcop).mul_right (hcop.mul_left hcop)).dvd_of_dvd_mul_left ⟨_, h'⟩
  have hSx : ∀ x ∈ integralPreimage G, ∀ ζ, ratVec ζ = G.transpose *ᵥ ratVec x →
      (p : ℤ) ∣ v ⬝ᵥ ((V - V.transpose) *ᵥ ζ) := fun x _ ζ hζ => by
    have h := hpair (V - V.transpose) ζ x hζ
    rw [show G * ratMat (V - V.transpose) * G.transpose = ratMat (W - W.transpose) by
      simp [ratMat_sub, ratMat_transpose, hW, transpose_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc], ratMat_mulVec, ratVec_dotProduct, ← Int.cast_natCast, ← Int.cast_mul,
      Int.cast_inj] at h
    exact hcop.dvd_of_dvd_mul_left ⟨_, h⟩
  -- the basis and the step
  obtain ⟨k, P, Q, hPQ, hQP, hv, hSP⟩ := exists_adapted_basis V Si hSi v d hd
  set B := P.transpose * V * P with hB
  have hcol : ∀ i, (p : ℤ) ∣ B i (inl 0) := fun i => by
    rw [hB, transpose_mul_mul_apply, funext hv]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hVv j) _
  have h00 : (p : ℤ) * p ∣ B (inl 0) (inl 0) := by
    rw [hB, transpose_mul_mul_apply, funext hv]
    exact hvVv
  have hrow : ∀ j, B (inl 0) j = B j (inl 0) + if j = inl 1 then 1 else 0 :=
    congr_adapted V P v hv hSP
  obtain ⟨a, ha⟩ := h00
  obtain ⟨α, hα⟩ := hcol (inl 1)
  choose β hβ using fun r => hcol (inr r)
  have h01 : B (inl 0) (inl 1) = p * α + 1 := by rw [hrow, hα, if_pos rfl]
  have h0r : ∀ r, B (inl 0) (inr r) = p * β r := fun r => by
    rw [hrow, hβ, if_neg (by simp), add_zero]
  set T := stepTarget B p a α β with hT
  set D : Matrix (Fin 2 ⊕ Fin k) (Fin 2 ⊕ Fin k) ℚ :=
    fromBlocks !![(p : ℚ)⁻¹, 0; 0, -p] 0 0 1 with hD
  set D' : Matrix (Fin 2 ⊕ Fin k) (Fin 2 ⊕ Fin k) ℚ :=
    fromBlocks !![(p : ℚ), 0; 0, -(p : ℚ)⁻¹] 0 0 1 with hD'
  have hDD : D * D' = 1 := by
    ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;>
      simp [D, D', mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, one_apply, hp0]
  have hDT : D.transpose * ratMat B * D = ratMat T := by
    ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;>
      simp [D, T, stepTarget, ratMat, toBlocks₂₂, mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, one_apply, ha, hα, hβ, h01, h0r] <;> field_simp
    ring
  obtain ⟨M, hM⟩ : ∃ M, (T - T.transpose) * M = 1 := by
    refine ⟨(T - T.transpose)⁻¹, mul_nonsing_inv _ ?_⟩
    have hu : IsUnit (B - B.transpose).det :=
      isUnit_det_of_right_inverse (congr_skew_mul hSi P Q hPQ hQP)
    have hdet : D.det = -1 := by
      rw [hD, det_fromBlocks_zero₂₁, det_one, mul_one, det_fin_two_of]
      field_simp
      ring
    have e : (T - T.transpose).det = (B - B.transpose).det := by
      apply Int.cast_injective (α := ℚ)
      show Int.castRingHom ℚ _ = Int.castRingHom ℚ _
      rw [RingHom.map_det, RingHom.map_det]
      show (ratMat (T - T.transpose)).det = (ratMat (B - B.transpose)).det
      rw [show ratMat (T - T.transpose) = D.transpose * ratMat (B - B.transpose) * D by
        simp [ratMat_sub, ratMat_transpose, ← hDT, transpose_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_assoc], det_mul, det_mul, det_transpose, hdet]
      ring
    rwa [e]
  have hRV : R V (Q.transpose * T * Q) :=
    hR.trans (hR.trans (hR.congr V P Q hPQ hQP)
      (hR.step B p a α β ha hα h01 hβ h0r)) (hR.congr T Q P hQP hPQ)
  set H := ratMat P * D * ratMat Q with hH
  set Hi := ratMat P * D' * ratMat Q with hHi
  have hQPr : ratMat Q * ratMat P = 1 := by rw [← ratMat_mul, hQP, ratMat_one]
  have hHH : H * Hi = 1 := by
    rw [hH, hHi]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ratMat Q), hQPr, Matrix.one_mul, ← Matrix.mul_assoc D, hDD,
      Matrix.one_mul, ← ratMat_mul, hPQ, ratMat_one]
  have hV₁ : ratMat (Q.transpose * T * Q) = H.transpose * ratMat V * H := by
    rw [ratMat_mul, ratMat_mul, ← hDT, hB, ratMat_mul, ratMat_mul, hH]
    simp only [ratMat_transpose, transpose_mul, Matrix.mul_assoc]
  refine ⟨Q.transpose * T * Q, _, G * Hi.transpose, hRV, congr_skew_mul hM Q P hQP hPQ, ?_, ?_⟩
  · rw [hV₁]
    calc ratMat W = G * (H * Hi).transpose * ratMat V * ((H * Hi) * G.transpose) := by
          rw [hHH, transpose_one, Matrix.mul_one, Matrix.one_mul, hW]
      _ = _ := by simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  · have hkey : ∀ ζ, ratVec ((Q *ᵥ ζ) : Fin 2 ⊕ Fin k → ℤ) = ratMat Q *ᵥ ratVec ζ := fun ζ =>
      (ratMat_mulVec Q ζ).symm
    refine lt_of_le_of_ne (fun x hx => ?_) fun h => hw'mem ?_
    · obtain ⟨ζ, hζ⟩ := mem_integralPreimage.1 hx
      have hdiv : (p : ℤ) ∣ (Q *ᵥ ζ) (inl 1) := by
        have e : v ⬝ᵥ ((V - V.transpose) *ᵥ ζ) = (Q *ᵥ ζ) (inl 1) := by
          have hrow' : v ᵥ* ((V - V.transpose) * P) = Pi.single (inl 1) 1 := funext fun j => by
            rw [← vecMul_vecMul, Pi.single_apply, ← hSP j, dotProduct_mulVec]
            rfl
          rw [show (V - V.transpose) *ᵥ ζ = ((V - V.transpose) * P) *ᵥ (Q *ᵥ ζ) by
            rw [mulVec_mulVec, Matrix.mul_assoc, hPQ, Matrix.mul_one], dotProduct_mulVec, hrow',
            single_dotProduct, one_mul]
        exact e ▸ hSx x hx ζ hζ
      obtain ⟨q, hq⟩ := hdiv
      refine mem_integralPreimage.2 ⟨P *ᵥ Sum.elim ![(p : ℤ) * (Q *ᵥ ζ) (inl 0), -q]
        (fun r => (Q *ᵥ ζ) (inr r)), ?_⟩
      rw [transpose_mul, transpose_transpose, ← mulVec_mulVec, ← hζ, hHi, ← mulVec_mulVec,
        ← hkey, ← mulVec_mulVec, ← ratMat_mulVec]
      congr 1
      generalize Q *ᵥ ζ = z at hq ⊢
      funext j
      rcases j with j | j
      · fin_cases j <;>
          simp [D', ratVec, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
        rw [hq]
        push_cast
        field_simp
      · simp [D', ratVec, mulVec, dotProduct, Fintype.sum_sum_type, one_apply]
    · rw [h]
      have hQv : Q *ᵥ v = Pi.single (inl 0) 1 := by
        rw [← funext hv, show (fun i => P i (inl 0)) = P *ᵥ Pi.single (inl 0) 1 by
          rw [mulVec_single_one]; rfl,
          mulVec_mulVec, hQP, one_mulVec]
      refine mem_integralPreimage.2 ⟨P *ᵥ Pi.single (inl 0) g, smul_right_injective _ hp0 ?_⟩
      show (p : ℚ) • _ = (p : ℚ) • _
      rw [transpose_mul, transpose_transpose, ← mulVec_mulVec, ← mulVec_smul, ← hb, ← hc', hHi,
        ← mulVec_mulVec, ← hkey, mulVec_smul Q, hQv, ← mulVec_mulVec, ← ratMat_mulVec,
        ← mulVec_smul]
      congr 1
      funext j
      rcases j with j | j
      · fin_cases j <;>
          simp [D', ratVec, mulVec, dotProduct, Pi.single_apply]
      · simp [D', ratVec, mulVec, dotProduct, Pi.single_apply]

include hR in
/-- **Rationally congruent admissible matrices with the same stable lattice are related.** -/
theorem rel_of_rat_congruent {V Si W Wi : Matrix ι ι ℤ} {G : Matrix ι ι ℚ}
    (hSi : (V - V.transpose) * Si = 1) (hWi : (W - W.transpose) * Wi = 1)
    (hW : ratMat W = G * ratMat V * G.transpose)
    (hN : ∀ w, ∃ N : ℕ, ((Wi * W) * (1 - Wi * W)) ^ N *ᵥ w ∈ integralPreimage G) : R V W := by
  suffices key : ∀ K : Submodule ℤ (ι → ℤ), ∀ (V Si : Matrix ι ι ℤ) (G : Matrix ι ι ℚ),
      integralPreimage G = K → (V - V.transpose) * Si = 1 →
      ratMat W = G * ratMat V * G.transpose →
      (∀ w, ∃ N : ℕ, ((Wi * W) * (1 - Wi * W)) ^ N *ᵥ w ∈ integralPreimage G) → R V W from
    key _ V Si G rfl hSi hW hN
  clear hN hW hSi G Si V
  intro K
  induction K using WellFoundedGT.induction with
  | _ K ih =>
    intro V Si G hK hSi hW hN
    by_cases htop : integralPreimage G = ⊤
    · have hcols : ∀ j, ∃ c, ratVec c = G.transpose *ᵥ ratVec (Pi.single j 1) := fun j =>
        mem_integralPreimage.1 (htop ▸ Submodule.mem_top)
      choose c hc using hcols
      set A : Matrix ι ι ℤ := (of c).transpose with hA
      have hG : ratMat A = G.transpose := by
        ext i j
        have h := congrFun (hc j) i
        simpa [ratVec, ratMat, A, mulVec, dotProduct, Pi.single_apply] using h
      have hWA : A.transpose * V * A = W := ratMat_injective (by
        rw [ratMat_mul, ratMat_mul, ratMat_transpose, hG, transpose_transpose, hW])
      have hinv : Wi * A.transpose * (V - V.transpose) * A = 1 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose,
          show A.transpose * (V - V.transpose) * A = W - W.transpose by
            rw [← hWA]; simp [transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc],
          mul_eq_one_comm.1 hWi]
      rw [← hWA]
      exact hR.congr V A _ (mul_eq_one_comm.1 hinv) hinv
    · obtain ⟨w₀, hw₀⟩ : ∃ w, w ∉ integralPreimage G := by
        by_contra h
        exact htop (eq_top_iff.2 fun w _ => by_contra fun hw => h ⟨w, hw⟩)
      classical
      have hex := hN w₀
      obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h => hw₀ (by simpa [h] using Nat.find_spec hex)
      set w := ((Wi * W) * (1 - Wi * W)) ^ j *ᵥ w₀
      have hw : w ∉ integralPreimage G := Nat.find_min hex (by omega)
      have hQw : ((Wi * W) * (1 - Wi * W)) *ᵥ w ∈ integralPreimage G := by
        have h := Nat.find_spec hex
        rwa [hj, pow_succ', ← mulVec_mulVec] at h
      by_cases hz : (Wi * W) *ᵥ w ∈ integralPreimage G
      · obtain ⟨V₁, Si₁, G₁, h₁, hSi₁, hW₁, hlt⟩ := hR.exists_larger hSi hWi hW hw hz
        exact hR.trans h₁ (ih _ (hK ▸ hlt) V₁ Si₁ G₁ rfl hSi₁ hW₁ fun x =>
          (hN x).imp fun N hx => hlt.le hx)
      · have hswap : (-Wi) * W.transpose = 1 - Wi * W := by
          rw [← mul_eq_one_comm.1 hWi, Matrix.mul_sub, Matrix.neg_mul]
          abel
        have hcomm : Wi * W * (1 - Wi * W) = (1 - Wi * W) * (Wi * W) := by
          noncomm_ring
        have hz' : ((-Wi) * W.transpose) *ᵥ ((Wi * W) *ᵥ w) ∈ integralPreimage G := by
          rwa [hswap, mulVec_mulVec, ← hcomm]
        have hSi' : (V.transpose - V.transpose.transpose) * (-Si) = 1 := by
          rw [transpose_transpose, Matrix.mul_neg, ← Matrix.neg_mul, neg_sub, hSi]
        have hWi' : (W.transpose - W.transpose.transpose) * (-Wi) = 1 := by
          rw [transpose_transpose, Matrix.mul_neg, ← Matrix.neg_mul, neg_sub, hWi]
        have hW' : ratMat W.transpose = G * ratMat V.transpose * G.transpose := by
          rw [ratMat_transpose, ratMat_transpose, hW, transpose_mul, transpose_mul,
            transpose_transpose, Matrix.mul_assoc]
        obtain ⟨V₁, Si₁, G₁, h₁, hSi₁, hW₁, hlt⟩ :=
          hR.transpose.exists_larger hSi' hWi' hW' hz hz'
        rw [transpose_transpose] at h₁
        refine hR.trans h₁ (ih _ (hK ▸ hlt) V₁.transpose (-Si₁) G₁ rfl ?_ ?_ fun x =>
          (hN x).imp fun N hx => hlt.le hx)
        · rw [transpose_transpose, Matrix.mul_neg, ← Matrix.neg_mul, neg_sub, hSi₁]
        · rw [← transpose_transpose W, ratMat_transpose, hW₁, transpose_mul, transpose_mul,
            transpose_transpose, ratMat_transpose, Matrix.mul_assoc]

end IsSEquivClosed

end Matrix
