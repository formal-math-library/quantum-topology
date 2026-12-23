import Canon.NumberTheory.ModularForms.ModularSymbols.Boundary
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Matrix Complex CongruenceSubgroup VectorBoundarySymbols
open scoped MatrixGroups

noncomputable section

namespace ModularSymbols.BoundarySanity

/-- `-v` as a nonzero vector. -/
def vecNeg (v : {v : Fin 2 → ℚ // v ≠ 0}) : {v : Fin 2 → ℚ // v ≠ 0} :=
  ⟨-v.1, neg_ne_zero.2 v.2⟩

/-- The cusp `∞ = (1; 0)`. -/
def vInf : {v : Fin 2 → ℚ // v ≠ 0} := ⟨![1, 0], fun h => by simpa using congrFun h 0⟩

/-- The vector `(-1; 0)`. -/
def vInfNeg : {v : Fin 2 → ℚ // v ≠ 0} := ⟨![-1, 0], fun h => by simpa using congrFun h 0⟩

/-- The sum-of-coefficients functional on the free module on `ℚ² \ {0}`. -/
def coeffSum : ({v : Fin 2 → ℚ // v ≠ 0} →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ fun _ => 1

/-- Run Algorithm 8.12 on a list of cusps from the empty running list. -/
def runCusps {K : Type*} [Zero K] [One K] (equiv : ℤ × ℤ → ℤ × ℤ → Option K)
    (vanishes : ℤ × ℤ → Bool) (xs : List (ℤ × ℤ)) : List (ℕ × K) :=
  (xs.foldl (fun (acc : List (ℕ × K) × List ((ℤ × ℤ) × Bool)) x =>
    let r := cuspRepresentation equiv vanishes acc.2 x
    (acc.1 ++ [r.1], r.2)) ([], [])).1

/-- The first `q`-expansion coefficients of the Miller basis `f₀ = 1 + 196560 q² + ⋯`,
`f₁ = Δ = q - 24 q² + ⋯` of `M₁₂`. -/
def miller12 : Fin 2 → ℕ → ℤ :=
  ![fun n => [1, 0, 196560].getD n 0, fun n => [0, 1, -24, 252].getD n 0]

/-- The index type `ι` of a family `f : ι → β`. -/
abbrev IndexType {ι : Sort*} {β : Sort*} (_ : ι → β) : Sort _ := ι

/-- In odd weight, for `Γ = SL(2, ℤ)` (which contains `-1`), every class `[Γ v]` of `B̄_k` is `0`.
Catalogue: nt-def-equivalence-relation-r-on-gamma-q-2-and-the-space-b-bar-k-ga. -/
theorem mk_eq_zero_of_odd (k : ℕ) (hk : Odd k) (v : {v : Fin 2 → ℚ // v ≠ 0}) :
    VectorBoundarySymbols.mk ℚ k ⊤ 1 v = 0 := by
  set R := VectorBoundarySymbols.relations ℚ k ⊤ 1
  have h₁ : Finsupp.single (vecNeg v) (1 : ℚ) - Finsupp.single v 1 ∈ R := by
    refine Submodule.subset_span (Or.inl ⟨⟨-1, Subgroup.mem_top _⟩, v, vecNeg v, ?_, by simp⟩)
    ext i
    fin_cases i <;> simp [vecNeg, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have h₂ : Finsupp.single (vecNeg v) (1 : ℚ) + Finsupp.single v 1 ∈ R := by
    refine Submodule.subset_span (Or.inr ⟨-1, v, vecNeg v, by simp [vecNeg], ?_⟩)
    rw [sign_neg (by norm_num)]
    simp [hk.neg_one_pow, sub_eq_add_neg]
  have h₃ : (2 : ℚ) • Finsupp.single v (1 : ℚ) ∈ R := by
    convert R.sub_mem h₂ h₁ using 1
    rw [two_smul]
    abel
  have h₄ := R.smul_mem (2 : ℚ)⁻¹ h₃
  rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h₄
  exact (Submodule.Quotient.mk_eq_zero R).2 h₄

/-- In even weight, for `Γ = SL(2, ℤ)` and `χ = 1`, the sum of coefficients vanishes on the
relations `R` (so it descends to `B̄_k`).
Catalogue: nt-def-equivalence-relation-r-on-gamma-q-2-and-the-space-b-bar-k-ga. -/
theorem relations_le_ker_coeffSum (k : ℕ) (hk : Even k) :
    VectorBoundarySymbols.relations ℚ k ⊤ 1 ≤ LinearMap.ker coeffSum := by
  refine Submodule.span_le.2 ?_
  rintro x (⟨γ, v, w, -, rfl⟩ | ⟨t, v, w, hw, rfl⟩)
  · simp [coeffSum]
  · have ht : t ≠ 0 := by
      rintro rfl
      exact w.2 (by rw [← hw, zero_smul])
    rcases ht.lt_or_gt with h | h
    · simp [coeffSum, sign_neg h, hk.neg_one_pow]
    · simp [coeffSum, sign_pos h]

/-- In weight `2`, for `Γ = SL(2, ℤ)`, no class `[Γ v]` of `B̄_2` is `0`.
Catalogue: nt-def-equivalence-relation-r-on-gamma-q-2-and-the-space-b-bar-k-ga. -/
theorem mk_ne_zero_weight_two (v : {v : Fin 2 → ℚ // v ≠ 0}) :
    VectorBoundarySymbols.mk ℚ 2 ⊤ 1 v ≠ 0 := by
  intro h
  have := congrArg ((VectorBoundarySymbols.relations ℚ 2 ⊤ 1).liftQ coeffSum
    (relations_le_ker_coeffSum 2 even_two)) h
  simp [VectorBoundarySymbols.mk, coeffSum] at this

/-- In weight `2` for `SL(2, ℤ)`, the minus quotient `B̄_2^-` kills the cusp `∞ = (1; 0)`.
Catalogue: nt-con-computing-the-boundary-map-in-the-1-quotient. -/
theorem signQuotient_minus_inf_eq_zero :
    (Submodule.Quotient.mk (Finsupp.single vInf (1 : ℚ)) :
      VectorBoundarySymbols.SignQuotient ℚ 2 ⊤ 1 (-1)) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  have h : (2 : ℚ) • Finsupp.single vInf (1 : ℚ) =
      (Finsupp.single vInfNeg 1 + Finsupp.single vInf 1) -
        (Finsupp.single vInfNeg 1 - Finsupp.single vInf 1) := by
    rw [two_smul]
    abel
  have key : (2 : ℚ)⁻¹ • ((2 : ℚ) • Finsupp.single vInf (1 : ℚ)) = Finsupp.single vInf 1 := by
    rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [← key, h]
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.mem_sup_right (Submodule.subset_span ⟨vInf, vInfNeg, ?_, ?_⟩))
    (Submodule.mem_sup_left (Submodule.subset_span (Or.inr ⟨-1, vInf, vInfNeg, ?_, ?_⟩))))
  · ext i; fin_cases i <;> simp [vInf, vInfNeg]
  · simp [sub_eq_add_neg]
  · ext i; fin_cases i <;> simp [vInf, vInfNeg]
  · rw [sign_neg (by norm_num)]; simp

/-- In weight `2` for `SL(2, ℤ)`, the plus quotient `B̄_2^+` does not kill `∞ = (1; 0)`.
Catalogue: nt-con-computing-the-boundary-map-in-the-1-quotient. -/
theorem signQuotient_plus_inf_ne_zero :
    (Submodule.Quotient.mk (Finsupp.single vInf (1 : ℚ)) :
      VectorBoundarySymbols.SignQuotient ℚ 2 ⊤ 1 1) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  intro h
  have hS : Submodule.span ℚ {x | ∃ v w : {v : Fin 2 → ℚ // v ≠ 0}, w.1 = ![-v.1 0, v.1 1] ∧
      x = Finsupp.single w 1 - (1 : ℚ) • Finsupp.single v 1} ≤ LinearMap.ker coeffSum := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨v, w, -, rfl⟩
    simp [coeffSum]
  have := sup_le (relations_le_ker_coeffSum 2 even_two) hS h
  simp [coeffSum] at this

/-- Remark 8.24 for `Γ₁(4)`: in weight `2` the minus relation kills `∞` and the plus relation does
not; in weight `3` the plus relation kills `∞` (as `[(-1; 0)] = -[(1; 0)]`).
Catalogue: nt-con-computing-the-boundary-map-in-the-1-quotient. -/
theorem signKills_inf_gamma1_four :
    signKills (-1 : ℤ) (gamma1CuspEquiv ℤ 4 2) (fun _ => false) [] (1, 0) = true ∧
      signKills (1 : ℤ) (gamma1CuspEquiv ℤ 4 2) (fun _ => false) [] (1, 0) = false ∧
      signKills (1 : ℤ) (gamma1CuspEquiv ℤ 4 3) (fun _ => false) [] (1, 0) = true := by
  decide +kernel

/-- Algorithm 8.12 for `Γ₁(4)` in weight `3`, with `(0; 1)` declared zero, on the cusps `(1; 0)`,
`(0; 1)`, `(-1; 0)`, `(0; 5)`, `(1; 2)`: outputs `(1, 1)`, `(1, 0)`, `(1, -1)`, `(1, 0)`, `(3, 1)`.
Catalogue: nt-con-algorithm-for-representing-a-boundary-manin-symbol. -/
theorem cuspRepresentation_gamma1_four :
    runCusps (gamma1CuspEquiv ℤ 4 3) (fun x => x == (0, 1))
        [(1, 0), (0, 1), (-1, 0), (0, 5), (1, 2)] =
      [(1, 1), (1, 0), (1, -1), (1, 0), (3, 1)] := by
  decide +kernel

/-- A cusp matching nothing in the running list and not vanishing is recorded at the new last
position `i = |L| + 1` with scalar `1`; a second call on it (with `[x] = 1 [x]`) returns `(i, 1)`
again and leaves the list unchanged.
Catalogue: nt-con-algorithm-for-representing-a-boundary-manin-symbol. -/
theorem cuspRepresentation_repeat {K : Type*} [Zero K] [One K]
    (equiv : ℤ × ℤ → ℤ × ℤ → Option K) (vanishes : ℤ × ℤ → Bool) (L : List ((ℤ × ℤ) × Bool))
    (x : ℤ × ℤ) (hL : ∀ y ∈ L, equiv x y.1 = none) (hv : vanishes x = false)
    (hx : equiv x x = some 1) :
    cuspRepresentation equiv vanishes L x = ((L.length + 1, 1), L ++ [(x, false)]) ∧
      cuspRepresentation equiv vanishes (L ++ [(x, false)]) x =
        ((L.length + 1, 1), L ++ [(x, false)]) := by
  have hn : L.zipIdx.findSome? (fun p =>
      (equiv x p.1.1).map fun α => if p.1.2 then ((1 : ℕ), (0 : K)) else (p.2 + 1, α)) = none :=
    List.findSome?_eq_none_iff.2 fun p hp => by
      simp [hL p.1 (List.fst_mem_of_mem_zipIdx hp)]
  constructor
  · simp only [cuspRepresentation, hn, hv]
    rfl
  · simp only [cuspRepresentation, List.zipIdx_append, List.findSome?_append, hn, Option.none_or]
    simp [hx]

/-- Proposition 3.21 (2), soundness: `gamma1CuspEquiv` returns `some 1` on `(u; v)` and its
translate `γ (u; v)` by any `γ ∈ Γ₁(N)`.
Catalogue: nt-con-algorithm-for-representing-a-boundary-manin-symbol. -/
theorem gamma1CuspEquiv_of_mem (N k : ℕ) (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma1 N)
    (u v : ℤ) :
    CongruenceSubgroup.gamma1CuspEquiv ℚ N k (u, v)
      (γ 0 0 * u + γ 0 1 * v, γ 1 0 * u + γ 1 1 * v) = some 1 := by
  obtain ⟨ha, hd, hc⟩ := (Gamma1_mem N γ).1 hγ
  have ha' : γ 0 0 ≡ 1 [ZMOD N] := (ZMod.intCast_eq_intCast_iff _ _ _).1 (by simpa using ha)
  have hd' : γ 1 1 ≡ 1 [ZMOD N] := (ZMod.intCast_eq_intCast_iff _ _ _).1 (by simpa using hd)
  have hc' : γ 1 0 ≡ 0 [ZMOD N] := (ZMod.intCast_eq_intCast_iff _ _ _).1 (by simpa using hc)
  have h₂ : γ 1 0 * u + γ 1 1 * v ≡ v [ZMOD N] := by
    simpa using (hc'.mul_right u).add (hd'.mul_right v)
  have hg : ((Int.gcd v N : ℕ) : ℤ) ∣ N := Int.gcd_dvd_right _ _
  have hgv : ((Int.gcd v N : ℕ) : ℤ) ∣ v := Int.gcd_dvd_left _ _
  have h₁ : γ 0 0 * u + γ 0 1 * v ≡ u [ZMOD (Int.gcd v N)] := by
    have e₁ : γ 0 0 * u ≡ u [ZMOD (Int.gcd v N)] := by
      simpa using (ha'.of_dvd hg).mul_right u
    have e₂ : γ 0 1 * v ≡ 0 [ZMOD (Int.gcd v N)] :=
      Int.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_right hgv _)
    simpa using e₁.add e₂
  simp [gamma1CuspEquiv, h₁, h₂]

/-- For coprime `(u₁, v₁)`, the output `g` of Algorithm 8.14 sends `(u₁; v₁)` to `(u₂; v₂)`.
Catalogue: nt-con-algorithm-for-an-explicit-matrix-realizing-cusp-equivalence. -/
theorem gamma0CuspEquivMatrix_mulVec (N : ℕ) (u₁ v₁ u₂ v₂ : ℤ) (h : Int.gcd u₁ v₁ = 1) :
    gamma0CuspEquivMatrix N u₁ v₁ u₂ v₂ *ᵥ ![u₁, v₁] = ![u₂, v₂] := by
  have hb := Int.gcd_eq_gcd_ab u₁ v₁
  rw [h, Nat.cast_one] at hb
  ext i
  fin_cases i
  · simp [gamma0CuspEquivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-u₂) * hb
  · simp [gamma0CuspEquivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-v₂) * hb

/-- Under Cremona's criterion `s₁ v₂ ≡ s₂ v₁ mod gcd(v₁ v₂, N)`, the output of Algorithm 8.14 has
lower-left entry divisible by `N` (it lies in `Γ₀(N)`).
Catalogue: nt-con-algorithm-for-an-explicit-matrix-realizing-cusp-equivalence. -/
theorem gamma0CuspEquivMatrix_lower_left (N : ℕ) (u₁ v₁ u₂ v₂ : ℤ)
    (h : (Int.gcd (v₁ * v₂) N : ℤ) ∣ Int.gcdA u₁ v₁ * v₂ - Int.gcdA u₂ v₂ * v₁) :
    (N : ℤ) ∣ gamma0CuspEquivMatrix N u₁ v₁ u₂ v₂ 1 0 := by
  have hq := Int.ediv_mul_cancel h
  have hg := Int.gcd_eq_gcd_ab (v₁ * v₂) N
  refine ⟨(Int.gcdA u₁ v₁ * v₂ - Int.gcdA u₂ v₂ * v₁) / (Int.gcd (v₁ * v₂) N : ℤ) *
    Int.gcdB (v₁ * v₂) N, ?_⟩
  simp [gamma0CuspEquivMatrix]
  linear_combination (-1 : ℤ) * hq +
    (Int.gcdA u₁ v₁ * v₂ - Int.gcdA u₂ v₂ * v₁) / (Int.gcd (v₁ * v₂) N : ℤ) * hg

/-- `C₂` is Cremona's list `(1 0; 0 2)`, `(2 1; 0 1)`, `(1 0; 1 2)`, `(2 0; 0 1)`.
Catalogue: nt-con-cremona-s-heilbronn-matrices. -/
theorem heilbronnCremona_two :
    (heilbronnCremona 2).map (fun m => (m 0 0, m 0 1, m 1 0, m 1 1)) =
      [(1, 0, 0, 2), (2, 1, 0, 1), (1, 0, 1, 2), (2, 0, 0, 1)] := by
  decide +kernel

/-- `C₅` consists of `12` matrices, each of determinant `5`.
Catalogue: nt-con-cremona-s-heilbronn-matrices. -/
theorem heilbronnCremona_five_det :
    (heilbronnCremona 5).map (fun m => m 0 0 * m 1 1 - m 0 1 * m 1 0) = List.replicate 12 5 := by
  decide +kernel

/-- On the Miller basis `f₀, f₁ = Δ` of `M₁₂`, `T₂` has matrix `(2049 196560; 0 -24)`
(`σ₁₁(2) = 2049`, `τ(2) = -24`).
Catalogue: nt-con-algorithm-to-compute-the-matrix-of-the-hecke-operator-t-n-on. -/
theorem heckeMatrixMiller_T2_weight12 :
    ModularForm.heckeMatrixMiller 12 2 1 miller12 = !![2049, 196560; 0, -24] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- On an echelon basis (`a_j(f_i) = δ_ij` for `j ≤ d`), `T₁` has the identity matrix.
Catalogue: nt-con-algorithm-to-compute-the-matrix-of-the-hecke-operator-t-n-on. -/
theorem heckeMatrixMiller_one (k d : ℕ) (f : Fin (d + 1) → ℕ → ℚ)
    (hf : ∀ i (j : Fin (d + 1)), f i j = if i = j then 1 else 0) :
    ModularForm.heckeMatrixMiller k 1 d f = 1 := by
  ext i j
  simp [ModularForm.heckeMatrixMiller, hf, Matrix.one_apply]

/-- The junk value at `n = 0` (`T₀` is undefined in the source): as `gcd(j, 0) = j`, the entry
`(i, j)` is `σ_{k-1}(j) a₀(f_i)`, so only column `0` vanishes (on `M₁₂`: `(0 1; 0 0)`).
Catalogue: nt-con-algorithm-to-compute-the-matrix-of-the-hecke-operator-t-n-on. -/
theorem heckeMatrixMiller_zero {R : Type*} [CommRing R] (k d : ℕ) (f : Fin (d + 1) → ℕ → R)
    (i j : Fin (d + 1)) :
    ModularForm.heckeMatrixMiller k 0 d f i j =
      ∑ e ∈ (j : ℕ).divisors, (e : R) ^ (k - 1) * f i 0 := by
  simp [ModularForm.heckeMatrixMiller]

/-- For `k = 12`, `g₁ = Δ = q - 24 q² + 252 q³ + ⋯`.
Catalogue: nt-con-upper-triangular-non-echelon-basis-for-efficient-polynomial. -/
theorem upperTriangularBasis_twelve_delta :
    (List.range 4).map (ModularForm.upperTriangularBasis 12 ⟨1, by decide⟩) = [0, 1, -24, 252] := by
  decide +kernel

/-- For `k = 24` the basis `F₆⁴, Δ F₆², Δ²` is upper triangular with `1` on the diagonal, but not
echelon (`a₁(g₀) = -2016`, `a₂(g₁) = -1032`).
Catalogue: nt-con-upper-triangular-non-echelon-basis-for-efficient-polynomial. -/
theorem upperTriangularBasis_twentyfour :
    (List.range 3).map (ModularForm.upperTriangularBasis 24 ⟨0, by decide⟩) = [1, -2016, 1457568] ∧
      (List.range 3).map (ModularForm.upperTriangularBasis 24 ⟨1, by decide⟩) = [0, 1, -1032] ∧
      (List.range 3).map (ModularForm.upperTriangularBasis 24 ⟨2, by decide⟩) = [0, 0, 1] := by
  decide +kernel

/-- The degenerate cases: the basis is indexed by `Fin (dim M_k)`, which is empty for `k = 2` and
for odd `k` (`M₂ = 0`, `M_k = 0`); for `k = 0` the single basis element is `g₀ = 1`.
Catalogue: nt-con-upper-triangular-non-echelon-basis-for-efficient-polynomial. -/
theorem upperTriangularBasis_degenerate :
    IsEmpty (IndexType (ModularForm.upperTriangularBasis 2)) ∧
      (∀ k, Odd k → IsEmpty (IndexType (ModularForm.upperTriangularBasis k))) ∧
      (List.range 3).map (ModularForm.upperTriangularBasis 0 ⟨0, by decide⟩) = [1, 0, 0] := by
  refine ⟨⟨fun j => Nat.not_lt_zero _ j.2⟩, fun k hk => ⟨fun j => ?_⟩, by decide +kernel⟩
  obtain ⟨n, h⟩ := j
  rw [if_pos (Nat.odd_iff.1 hk)] at h
  exact Nat.not_lt_zero _ h

/-- For `k = 14` (`k ≡ 2 mod 12`: `d = 0`, `a = 1`, `b = 2`), `g₀ = F₆ F₄²` is the normalised
`E₁₄ = 1 - 24 q - 196632 q² + ⋯`.
Catalogue: nt-con-upper-triangular-non-echelon-basis-for-efficient-polynomial. -/
theorem upperTriangularBasis_fourteen :
    (List.range 3).map (ModularForm.upperTriangularBasis 14 ⟨0, by decide⟩) =
      [1, -24, -196632] := by
  decide +kernel

/-- `periodMoment n 0` is an antiderivative of `-e^{2πinα}`: it is `∫_α^{i∞} e^{2πinz} dz`.
Catalogue: nt-con-algorithm-for-approximating-the-period-integral-f-p-infinity. -/
theorem periodMoment_hasDerivAt_zero (n : ℕ) (hn : n ≠ 0) (z : ℂ) :
    HasDerivAt (ModularForm.periodMoment n 0) (-(exp (2 * Real.pi * I * n * z) * z ^ 0)) z := by
  have hc : (2 * Real.pi * I * n : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero, hn]
  have e : ModularForm.periodMoment n 0 =
      fun z => -(exp (2 * Real.pi * I * n * z) / (2 * Real.pi * I * n)) := by
    funext z
    simp [ModularForm.periodMoment, div_eq_mul_inv]
  rw [e]
  have h := (((hasDerivAt_id' (x := z)).const_mul (2 * Real.pi * I * n : ℂ)).cexp.div_const
    (2 * Real.pi * I * n)).neg
  refine h.congr_deriv ?_
  have h₁ : (2 * Real.pi * I * n : ℂ) * (2 * Real.pi * I * n)⁻¹ = 1 := mul_inv_cancel₀ hc
  linear_combination (-exp (2 * Real.pi * I * n * z)) * h₁

/-- `periodMoment n 1` is an antiderivative of `-e^{2πinα} α`: it is `∫_α^{i∞} e^{2πinz} z dz`.
Catalogue: nt-con-algorithm-for-approximating-the-period-integral-f-p-infinity. -/
theorem periodMoment_hasDerivAt_one (n : ℕ) (hn : n ≠ 0) (z : ℂ) :
    HasDerivAt (ModularForm.periodMoment n 1) (-(exp (2 * Real.pi * I * n * z) * z ^ 1)) z := by
  have hc : (2 * Real.pi * I * n : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero, hn]
  have e : ModularForm.periodMoment n 1 = fun z => -(exp (2 * Real.pi * I * n * z) *
      (z / (2 * Real.pi * I * n) - 1 / (2 * Real.pi * I * n) ^ 2)) := by
    funext z
    simp [ModularForm.periodMoment, Finset.sum_range_succ]
    ring
  rw [e]
  have h := (((hasDerivAt_id' (x := z)).const_mul (2 * Real.pi * I * n : ℂ)).cexp.mul
    (((hasDerivAt_id' (x := z)).div_const (2 * Real.pi * I * n)).sub_const
      (1 / (2 * Real.pi * I * n) ^ 2))).neg
  refine h.congr_deriv ?_
  have h₁ : (2 * Real.pi * I * n : ℂ) * (2 * Real.pi * I * n)⁻¹ = 1 := mul_inv_cancel₀ hc
  linear_combination (-exp (2 * Real.pi * I * n * z) * z +
    exp (2 * Real.pi * I * n * z) * (2 * Real.pi * I * n)⁻¹) * h₁

/-- For `γ = (1 1; 0 1)` (so `γ ∞ = ∞`) the approximation is `0`, for every `f`, `P`, precision.
Catalogue: nt-con-algorithm-for-approximating-the-period-integral-f-p-infinity. -/
theorem periodApprox_translation (N : ℕ) (ε : DirichletCharacter ℂ N) (P : MvPolynomial (Fin 2) ℂ)
    (a : ℕ → ℂ) (M : ℕ) : ModularForm.periodApprox N ε !![1, 1; 0, 1] P a M = 0 := by
  simp [ModularForm.periodApprox]

/-- The approximation depends on `γ` only up to sign (`-γ` acts as `γ` on `ℙ¹(ℚ)`).
Catalogue: nt-con-algorithm-for-approximating-the-period-integral-f-p-infinity. -/
theorem periodApprox_neg (N : ℕ) (ε : DirichletCharacter ℂ N) (γ : Matrix (Fin 2) (Fin 2) ℤ)
    (P : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ) (M : ℕ) :
    ModularForm.periodApprox N ε (-γ) P a M = ModularForm.periodApprox N ε γ P a M := by
  have e : (-γ) 1 0 = -γ 1 0 := Matrix.neg_apply γ 1 0
  rcases lt_trichotomy (γ 1 0) 0 with h | h | h
  · have h₁ : 0 < (-γ) 1 0 := by rw [e]; omega
    have h₂ : ¬ 0 < γ 1 0 := by omega
    have h₃ : ¬ (-γ) 1 0 = 0 := by rw [e]; omega
    have h₄ : ¬ γ 1 0 = 0 := by omega
    simp only [ModularForm.periodApprox, h₁, h₂, h₃, h₄, ↓reduceIte]
  · have h₃ : (-γ) 1 0 = 0 := by rw [e, h, neg_zero]
    simp [ModularForm.periodApprox, h, h₃]
  · have h₁ : ¬ 0 < (-γ) 1 0 := by rw [e]; omega
    have h₃ : ¬ (-γ) 1 0 = 0 := by rw [e]; omega
    have h₄ : ¬ γ 1 0 = 0 := by omega
    simp only [ModularForm.periodApprox, h, h₁, h₃, h₄, ↓reduceIte, neg_neg]

end ModularSymbols.BoundarySanity
