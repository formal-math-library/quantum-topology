import Canon.Lemmas.NgDGA.StabMap
import Mathlib.Tactic.LinearCombination

/-!
# The chain map of a stabilisation

The cord map of a stabilisation extends to a chain map from the differential algebra of the
stabilised twist to that of the smaller one. It is the identity on the old generators, sends the
new row of `b` and `d` to multiples of `L D` and the new column of `b` and `c` to multiples of
`C R`, and kills the other new generators.
-/

namespace NgDGA

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- A matrix times the old rows of a block matrix, in an old column. -/
theorem mul_optBlock_some {S : Type*} [Semiring S] (M N : Matrix ι ι S) (col row : ι → S) (z : S)
    (i j : ι) : (M * (optBlock N col row z).submatrix some id) i (some j) = (M * N) i j := by
  simp [Matrix.mul_apply, optBlock]

/-- A matrix times the old rows of a block matrix, in the new column. -/
theorem mul_optBlock_none {S : Type*} [Semiring S] (M N : Matrix ι ι S) (col row : ι → S) (z : S)
    (i : ι) : (M * (optBlock N col row z).submatrix some id) i none = ∑ l, M i l * col l := by
  simp [Matrix.mul_apply, optBlock]

/-- The old columns of a block matrix times a matrix, in an old row. -/
theorem optBlock_some_mul {S : Type*} [Semiring S] (M N : Matrix ι ι S) (col row : ι → S) (z : S)
    (i j : ι) : ((optBlock N col row z).submatrix id some * M) (some i) j = (N * M) i j := by
  simp [Matrix.mul_apply, optBlock]

/-- The old columns of a block matrix times a matrix, in the new row. -/
theorem optBlock_none_mul {S : Type*} [Semiring S] (M N : Matrix ι ι S) (col row : ι → S) (z : S)
    (j : ι) : ((optBlock N col row z).submatrix id some * M) none j = ∑ l, row l * M l j := by
  simp [Matrix.mul_apply, optBlock]

variable [DecidableEq ι] {S : Type*} [Ring S] [Algebra R S]

/-- The product with the left matrix of a stabilisation, row by row. -/
theorem stabLeft_mul_apply (l : Option ι → R) (p : ι) (c : R) (M : Matrix ι ι S)
    (X : Matrix (Option ι) (Option ι) S) (a b : Option ι) :
    (Matrix.diagonal (fun a => algebraMap R S (l a)) *
        (swapMat (some p) none (algebraMap R S c) * optOne M) * X) a b =
      match a with
      | some i => if i = p then l (some p) • (X none b - c • (M * X.submatrix some id) p b)
          else l (some i) • (M * X.submatrix some id) i b
      | none => l none • (M * X.submatrix some id) p b := by
  have hO : ∀ (a : Option ι), (optOne M * X) a b =
      match a with
      | some i => (M * X.submatrix some id) i b
      | none => X none b := by
    rintro (_ | i) <;> simp [Matrix.mul_apply, Fintype.sum_option, optOne]
  simp only [Matrix.mul_assoc, Matrix.diagonal_mul, swapMat_mul_apply, hO, ← Algebra.smul_def]
  rcases a with _ | i
  · simp
  · by_cases h : i = p
    · subst h; simp
    · simp [h, Equiv.swap_apply_of_ne_of_ne ((Option.some_injective ι).ne h)
        (Option.some_ne_none i)]

/-- The product with the right matrix of a stabilisation, column by column. -/
theorem mul_stabRight_apply (l : Option ι → R) (p : ι) (c : R) (M : Matrix ι ι S)
    (X : Matrix (Option ι) (Option ι) S) (a b : Option ι) :
    (X * (optOne M * swapMat (some p) none (algebraMap R S c) *
        Matrix.diagonal (fun a => algebraMap R S (l a)))) a b =
      match b with
      | some j => if j = p then l (some p) • (X a none - c • (X.submatrix id some * M) a p)
          else l (some j) • (X.submatrix id some * M) a j
      | none => l none • (X.submatrix id some * M) a p := by
  have hO : ∀ (b : Option ι), (X * optOne M) a b =
      match b with
      | some j => (X.submatrix id some * M) a j
      | none => X a none := by
    rintro (_ | j) <;> simp [Matrix.mul_apply, Fintype.sum_option, optOne]
  simp only [← Matrix.mul_assoc, Matrix.mul_diagonal, mul_swapMat_apply, hO, ← Algebra.commutes,
    ← Algebra.smul_def]
  rcases b with _ | j
  · simp
  · by_cases h : j = p
    · subst h; simp
    · simp [h, Equiv.swap_apply_of_ne_of_ne ((Option.some_injective ι).ne h)
        (Option.some_ne_none j)]

namespace Stab

variable {w : Weight R ι} {p : ι} (σ : Stab w p) (lam : Option ι → Rˣ)

/-- The values of the chain map of a stabilisation. -/
noncomputable def chainVal (t : Twist R ι) : Gen (Option ι) → Alg R ι
  | .a x => incl (σ.cordVal lam t x)
  | .b ⟨(some i, some j), h⟩ =>
    FreeAlgebra.ι R (Gen.b ⟨(i, j), fun e => h (congrArg some e)⟩)
  | .b ⟨(none, some j), _⟩ => (σ.kr lam : R) • (t.L.map incl * (gD : Matrix ι ι (Alg R ι))) p j
  | .b ⟨(some i, none), _⟩ => (σ.kc lam : R) • ((gC : Matrix ι ι (Alg R ι)) * t.R'.map incl) i p
  | .b ⟨(none, none), _⟩ => 0
  | .c (some i) (some j) => FreeAlgebra.ι R (Gen.c i j)
  | .c (some i) none => (σ.βc * σ.kc lam : R) • ((gC : Matrix ι ι (Alg R ι)) * t.R'.map incl) i p
  | .d (some i) (some j) => FreeAlgebra.ι R (Gen.d i j)
  | .d none (some j) => (σ.αr * σ.kr lam : R) • (t.L.map incl * (gD : Matrix ι ι (Alg R ι))) p j
  | .e (some i) (some j) => FreeAlgebra.ι R (Gen.e i j)
  | .f (some i) (some j) => FreeAlgebra.ι R (Gen.f i j)
  | _ => 0

/-- The chain map of a stabilisation. -/
noncomputable def chainMap (t : Twist R ι) : Alg R (Option ι) →ₐ[R] Alg R ι :=
  FreeAlgebra.lift R (σ.chainVal lam t)

variable {t : Twist R ι}

/-- The chain map on cords is the cord map. -/
theorem chainMap_incl (x : CordAlg R (Option ι)) :
    σ.chainMap lam t (incl x) = incl (σ.cordMap lam t x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simp [chainMap, chainVal, cordMap]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The chain map respects degrees. -/
theorem chainMap_mem_homog (g : Gen (Option ι)) :
    σ.chainMap lam t (FreeAlgebra.ι R g) ∈ homog R Gen.deg g.deg := by
  have hLD : MatHomog Gen.deg (0 + 1) (t.L.map incl * (gD : Matrix ι ι (Alg R ι))) := (matHomog_incl _).mul matHomog_gD
  have hCR : MatHomog Gen.deg (1 + 0) ((gC : Matrix ι ι (Alg R ι)) * t.R'.map incl) := matHomog_gC.mul (matHomog_incl _)
  simp only [Nat.zero_add, Nat.add_zero] at hLD hCR
  simp only [chainMap, FreeAlgebra.lift_ι_apply]
  cases g with
  | a x => exact incl_mem_homog _
  | b x =>
    obtain ⟨⟨a | i, b | j⟩, h⟩ := x
    exacts [zero_mem _, Submodule.smul_mem _ _ (hLD _ _), Submodule.smul_mem _ _ (hCR _ _),
      ι_mem_homog Gen.deg (Gen.b _)]
  | c i j =>
    rcases i with _ | i <;> rcases j with _ | j
    exacts [zero_mem _, zero_mem _, Submodule.smul_mem _ _ (hCR _ _),
      ι_mem_homog Gen.deg (Gen.c i j)]
  | d i j =>
    rcases i with _ | i <;> rcases j with _ | j
    exacts [zero_mem _, Submodule.smul_mem _ _ (hLD _ _), zero_mem _,
      ι_mem_homog Gen.deg (Gen.d i j)]
  | e i j =>
    rcases i with _ | i <;> rcases j with _ | j
    exacts [zero_mem _, zero_mem _, zero_mem _, ι_mem_homog Gen.deg (Gen.e i j)]
  | f i j =>
    rcases i with _ | i <;> rcases j with _ | j
    exacts [zero_mem _, zero_mem _, zero_mem _, ι_mem_homog Gen.deg (Gen.f i j)]

/-- The chain map on the matrix `A`. -/
theorem map_chainMap_gA :
    σ.weight.gA.map (σ.chainMap lam t) = optBlock w.gA
      (fun i => ((σ.αc : R) * σ.kc lam) • (w.gH * t.R'.map incl) i p)
      (fun j => (σ.αr * σ.kr lam) • (t.L.map incl * w.gA) p j) (algebraMap R _ w.δ) := by
  ext (_ | i) (_ | j)
  · simp [Weight.gA, Weight.mA, optBlock, weight, Weight.extend]
  · simp [Weight.gA, Weight.mA, optBlock, weight, Weight.extend, weighted_ne, chainMap, chainVal,
      cordVal, smul_smul, ← Matrix.map_mul]
  · simp [Weight.gA, Weight.gH, Weight.mA, optBlock, weight, Weight.extend, weighted_ne,
      chainMap, chainVal, cordVal, smul_smul, ← Matrix.map_mul]
  · by_cases h : i = j
    · subst h; simp [Weight.gA, Weight.mA, optBlock, weight, Weight.extend]
    · simp [Weight.gA, Weight.mA, optBlock, weight, Weight.extend, weighted_ne, h,
        chainMap, chainVal, cordVal]

/-- The chain map on the matrix `Â`. -/
theorem map_chainMap_gH :
    σ.weight.gH.map (σ.chainMap lam t) = optBlock w.gH
      (fun i => (σ.βc * σ.kc lam) • (w.gH * t.R'.map incl) i p)
      (fun j => ((σ.βr : R) * σ.kr lam) • (t.L.map incl * w.gA) p j) (algebraMap R _ w.γ) := by
  ext (_ | i) (_ | j)
  · simp [Weight.gH, Weight.mH, optBlock, weight, Weight.extend]
  · simp [Weight.gA, Weight.gH, Weight.mH, optBlock, weight, Weight.extend, weighted_ne,
      chainMap, chainVal, cordVal, smul_smul, ← Matrix.map_mul]
  · simp [Weight.gH, Weight.mH, optBlock, weight, Weight.extend, weighted_ne, chainMap, chainVal,
      cordVal, smul_smul, ← Matrix.map_mul]
  · by_cases h : i = j
    · subst h; simp [Weight.gH, Weight.mH, optBlock, weight, Weight.extend]
    · simp [Weight.gH, Weight.mH, optBlock, weight, Weight.extend, weighted_ne, h,
        chainMap, chainVal, cordVal]

/-- The chain map on the matrix `B`. -/
theorem map_chainMap_gB :
    σ.weight.gB.map (σ.chainMap lam t) = optBlock w.gB
      (fun i => ((σ.αc : R) * σ.kc lam) • ((gC : Matrix ι ι (Alg R ι)) * t.R'.map incl) i p)
      (fun j => (σ.αr * σ.kr lam) • (t.L.map incl * (gD : Matrix ι ι (Alg R ι))) p j) 0 := by
  ext (_ | i) (_ | j)
  · simp [Weight.gB, optBlock]
  · simp [Weight.gB, optBlock, weight, Weight.extend, weighted_ne, chainMap, chainVal, smul_smul]
  · simp [Weight.gB, optBlock, weight, Weight.extend, weighted_ne, chainMap, chainVal, smul_smul]
  · by_cases h : i = j
    · subst h; simp [Weight.gB, optBlock]
    · simp [Weight.gB, optBlock, weight, Weight.extend, weighted_ne, h, chainMap, chainVal]

/-- The chain map on the matrix `B̂`. -/
theorem map_chainMap_gBH :
    σ.weight.gBH.map (σ.chainMap lam t) = optBlock w.gBH
      (fun i => (σ.βc * σ.kc lam) • ((gC : Matrix ι ι (Alg R ι)) * t.R'.map incl) i p)
      (fun j => ((σ.βr : R) * σ.kr lam) • (t.L.map incl * (gD : Matrix ι ι (Alg R ι))) p j) 0 := by
  ext (_ | i) (_ | j)
  · simp [Weight.gBH, optBlock]
  · simp [Weight.gBH, optBlock, weight, Weight.extend, weighted_ne, chainMap, chainVal,
      smul_smul]
  · simp [Weight.gBH, optBlock, weight, Weight.extend, weighted_ne, chainMap, chainVal,
      smul_smul]
  · by_cases h : i = j
    · subst h; simp [Weight.gBH, optBlock]
    · simp [Weight.gBH, optBlock, weight, Weight.extend, weighted_ne, h, chainMap, chainVal]

/-- The chain map on the matrix `C`. -/
theorem map_chainMap_gC :
    (gC : Matrix (Option ι) (Option ι) (Alg R (Option ι))).map (σ.chainMap lam t) =
      optBlock gC (fun i => (σ.βc * σ.kc lam) • ((gC : Matrix ι ι (Alg R ι)) * t.R'.map incl) i p) (fun _ => 0) 0 := by
  ext (_ | i) (_ | j) <;> simp [gC, optBlock, chainMap, chainVal]

/-- The chain map on the matrix `D`. -/
theorem map_chainMap_gD :
    (gD : Matrix (Option ι) (Option ι) (Alg R (Option ι))).map (σ.chainMap lam t) =
      optBlock gD (fun _ => 0) (fun j => (σ.αr * σ.kr lam) • (t.L.map incl * (gD : Matrix ι ι (Alg R ι))) p j) 0 := by
  ext (_ | i) (_ | j) <;> simp [gD, optBlock, chainMap, chainVal]

omit [Fintype ι] [DecidableEq ι] in
/-- The factor of the new row times its weight. -/
theorem kr_mul_βr : (σ.kr lam : R) * σ.βr = lam none := by
  simp [kr, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
/-- The factor of the new column times its weight. -/
theorem kc_mul_αc : (σ.kc lam : R) * σ.αc = ((lam none)⁻¹ : Rˣ) := by
  simp [kc, mul_comm ((σ.αc)⁻¹ : Rˣ), mul_assoc]

variable (ht : t.IsValid w)
include ht

/-- The chain map commutes with the differentials on the generators. -/
theorem chainMap_dGen (g : Gen (Option ι)) :
    σ.chainMap lam t ((twist lam t (p := p)).dGen σ.weight g) =
      (σ.small lam t).diff w (σ.chainMap lam t (FreeAlgebra.ι R g)) := by
  have hr := σ.kr_mul_βr lam
  have hc := σ.kc_mul_αc lam
  have hq : (lam none : R) * ((lam none)⁻¹ : Rˣ) = 1 := Units.mul_inv _
  set κ : R := (σ.kr lam : R) with hκ
  set θ : R := (σ.kc lam : R) with hθ
  -- the differential of the smaller algebra
  have hsL : (σ.small lam t).L.map incl =
      Matrix.diagonal (fun i => algebraMap R _ (σ.scale lam i : R)) * t.L.map incl := by
    simp [small, Twist.mul_L, scaleTwist, Matrix.map_mul]
  have hsR : (σ.small lam t).R'.map incl =
      t.R'.map incl * Matrix.diagonal (fun i => algebraMap R _ ((σ.scale lam i)⁻¹ : Rˣ)) := by
    simp [small, Twist.mul_R', scaleTwist, Matrix.map_mul]
  have hLAR : t.L.map incl * w.gA * t.R'.map incl = (w.mA.map t.φ).map incl := by
    rw [ht.mapA, Matrix.map_mul, Matrix.map_mul, Weight.gA]
  have hLHR : t.L.map incl * w.gH * t.R'.map incl = (w.mH.map t.φ).map incl := by
    rw [ht.mapH, Matrix.map_mul, Matrix.map_mul, Weight.gH]
  have dLD : ∀ j, (σ.small lam t).diff w ((t.L.map incl * (gD : Matrix ι ι (Alg R ι))) p j) =
      (t.L.map incl * w.gA) p j -
        (((σ.scale lam j)⁻¹ : Rˣ) : R) • incl (t.φ (w.mH p j)) := by
    intro j
    have h := congrFun (congrFun ((σ.small lam t).map_diff_incl_mul (w := w) t.L gD) p) j
    rw [Matrix.map_apply] at h
    rw [h, Twist.map_diff_gD, hsR, mul_sub, ← Matrix.mul_assoc w.gH,
      ← Matrix.mul_assoc (t.L.map incl), ← Matrix.mul_assoc (t.L.map incl), hLHR,
      Matrix.sub_apply, Matrix.mul_diagonal, ← Algebra.commutes, ← Algebra.smul_def]
    rfl
  have dCR : ∀ i, (σ.small lam t).diff w (((gC : Matrix ι ι (Alg R ι)) * t.R'.map incl) i p) =
      (w.gH * t.R'.map incl) i p - (σ.scale lam i : R) • incl (t.φ (w.mA i p)) := by
    intro i
    have h := congrFun (congrFun
      ((σ.small lam t).map_diff_mul_incl (w := w) matHomog_gC t.R') i) p
    rw [Matrix.map_apply] at h
    rw [h, Twist.map_diff_gC, hsL, sub_mul, Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.mul_assoc (Matrix.diagonal _), hLAR, Matrix.sub_apply, Matrix.diagonal_mul,
      ← Algebra.smul_def]
    rfl
  -- the matrices of the stabilised twist
  have hPL : ((twist lam t (p := p)).L.map incl).map (σ.chainMap lam t) =
      Matrix.diagonal (fun a => algebraMap R _ (lam a : R)) *
        (swapMat (some p) none (algebraMap R _ (κ * w.δ)) * optOne (t.L.map incl)) := by
    have e : ((twist lam t (p := p)).L.map incl).map (σ.chainMap lam t) =
        ((twist lam t (p := p)).L.map (σ.cordMap lam t)).map incl := by
      ext a b; simp [chainMap_incl]
    rw [e, σ.map_twist_L lam ht]
    simp [Matrix.map_mul, swapMat_map, optOne_map, hκ]
  have hPR : ((twist lam t (p := p)).R'.map incl).map (σ.chainMap lam t) =
      optOne (t.R'.map incl) * swapMat (some p) none (algebraMap R _ (θ * w.γ)) *
        Matrix.diagonal (fun a => algebraMap R _ ((lam a)⁻¹ : Rˣ)) := by
    have e : ((twist lam t (p := p)).R'.map incl).map (σ.chainMap lam t) =
        ((twist lam t (p := p)).R'.map (σ.cordMap lam t)).map incl := by
      ext a b; simp [chainMap_incl]
    rw [e, σ.map_twist_R' lam ht]
    simp [Matrix.map_mul, swapMat_map, optOne_map, hθ]
  have cA := σ.map_chainMap_gA lam (t := t)
  have cH := σ.map_chainMap_gH lam (t := t)
  have cC := σ.map_chainMap_gC lam (t := t)
  have cD := σ.map_chainMap_gD lam (t := t)
  rw [← hκ] at cA cH cD
  rw [← hθ] at cA cH cC
  cases g with
  | a x => simp [Twist.dGen, chainMap, chainVal]
  | b x =>
    obtain ⟨⟨a | i, b | j⟩, h⟩ := x
    · exact absurd rfl h
    · simp only [Twist.dGen, map_sub, chainMap_incl, σ.cordMap_twist_φ_row lam ht]
      simp [chainMap, chainVal, cordMap, cordVal, dLD, smul_sub, smul_smul, Weight.gA]
      rw [← Matrix.map_apply (f := incl) (M := t.L * w.mA), Matrix.map_mul]
    · simp only [Twist.dGen, map_sub, chainMap_incl, σ.cordMap_twist_φ_col lam ht]
      simp [chainMap, chainVal, cordMap, cordVal, dCR, smul_sub, smul_smul, Weight.gH]
      rw [← Matrix.map_apply (f := incl) (M := w.mH * t.R'), Matrix.map_mul]
    · have hij : i ≠ j := fun e => h (congrArg some e)
      simp only [Twist.dGen, map_sub, chainMap_incl, σ.cordMap_twist_φ_old lam ht hij]
      simp [chainMap, chainVal, cordMap, cordVal, Twist.diff, Twist.dGen]
  | c a b =>
    show ((σ.weight.gH - (twist lam t (p := p)).L.map incl * σ.weight.gA).map
      (σ.chainMap lam t)) a b = _
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, cH, cA, hPL, Matrix.sub_apply,
      stabLeft_mul_apply]
    rcases a with _ | i <;> rcases b with _ | j
    · simp only [mul_optBlock_none, optBlock, mul_smul_comm, ← Finset.smul_sum,
        ← Matrix.mul_apply, ← Matrix.mul_assoc, hLHR]
      simp only [Matrix.map_apply, Weight.mH, weighted_self, AlgHom.commutes, chainMap, chainVal,
        FreeAlgebra.lift_ι_apply, map_zero]
      simp only [Algebra.algebraMap_eq_smul_one, smul_smul, ← sub_smul]
      convert zero_smul R (1 : Alg R ι) using 2
      linear_combination (-(lam none : R) * w.γ) * hc - w.γ * hq
    · simp only [mul_optBlock_some, optBlock, ← sub_smul]
      simp only [chainMap, chainVal, FreeAlgebra.lift_ι_apply, map_zero]
      convert zero_smul R ((t.L.map incl * w.gA) p j) using 2
      linear_combination hr
    · simp only [mul_optBlock_none, optBlock, mul_smul_comm, ← Finset.smul_sum,
        ← Matrix.mul_apply, ← Matrix.mul_assoc, hLHR]
      simp only [chainMap, chainVal, FreeAlgebra.lift_ι_apply, map_smul, dCR, ← hθ, smul_sub,
        smul_smul, Matrix.map_apply, Weight.mH, Weight.mA]
      by_cases hip : i = p
      · subst hip
        simp only [if_true, weighted_self, AlgHom.commutes]
        simp only [Algebra.algebraMap_eq_smul_one, smul_smul, ← sub_smul]
        congr 2
        simp only [scale, if_true, Units.val_neg, Units.val_mul, ← hκ, ← σ.hγ]
        linear_combination -((lam (some i) : R) * w.δ * κ * (σ.βr : R)) * hc -
          (lam (some i) : R) * w.δ * ((lam none)⁻¹ : Rˣ) * hr - (lam (some i) : R) * w.δ * hq
      · simp only [if_neg hip, weighted_ne _ _ _ hip, σ.hαc i hip, σ.hβc i hip, map_smul,
          smul_smul]
        congr 2
        simp only [scale, if_neg hip]
        ring
    · simp only [mul_optBlock_some, optBlock, smul_smul, ← sub_smul]
      simp only [chainMap, chainVal, FreeAlgebra.lift_ι_apply, Twist.diff, signedDer_ι,
        Twist.dGen, hsL, Matrix.mul_assoc, Matrix.sub_apply, Matrix.diagonal_mul,
        ← Algebra.smul_def]
      congr 1
      by_cases hip : i = p
      · subst hip
        rw [if_pos rfl]
        congr 1
        simp only [scale, if_true, Units.val_neg, Units.val_mul, ← hκ, ← σ.hδ]
        ring
      · rw [if_neg hip, scale, if_neg hip]
  | d a b =>
    show ((σ.weight.gA - σ.weight.gH * (twist lam t (p := p)).R'.map incl).map
      (σ.chainMap lam t)) a b = _
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, cH, cA, hPR, Matrix.sub_apply,
      mul_stabRight_apply]
    rcases a with _ | i <;> rcases b with _ | j
    · simp only [optBlock_none_mul, optBlock, smul_mul_assoc, ← Finset.smul_sum,
        ← Matrix.mul_apply, hLAR]
      simp only [Matrix.map_apply, Weight.mA, weighted_self, AlgHom.commutes, chainMap, chainVal,
        FreeAlgebra.lift_ι_apply, map_zero]
      simp only [Algebra.algebraMap_eq_smul_one, smul_smul, ← sub_smul]
      convert zero_smul R (1 : Alg R ι) using 2
      linear_combination (-((lam none)⁻¹ : Rˣ) * w.δ) * hr - w.δ * hq
    · simp only [optBlock_none_mul, optBlock, smul_mul_assoc, ← Finset.smul_sum,
        ← Matrix.mul_apply, hLAR]
      simp only [chainMap, chainVal, FreeAlgebra.lift_ι_apply, map_smul, dLD, ← hκ, smul_sub,
        smul_smul, Matrix.map_apply, Weight.mH, Weight.mA]
      by_cases hjp : j = p
      · subst hjp
        simp only [if_true, weighted_self, AlgHom.commutes]
        simp only [Algebra.algebraMap_eq_smul_one, smul_smul, ← sub_smul]
        congr 2
        simp only [scale, if_true, inv_neg, mul_inv, Units.val_neg, Units.val_mul, ← σ.hδ]
        have hκ' : κ * ((σ.kr lam)⁻¹ : Rˣ) = 1 := Units.mul_inv _
        have hα : (σ.αc : R) * ((σ.αc)⁻¹ : Rˣ) = 1 := Units.mul_inv _
        linear_combination
          -((((lam (some j))⁻¹ : Rˣ) : R) * w.γ * (1 + σ.αr * ((σ.αc)⁻¹ : Rˣ))) *
            (θ * (σ.αc : R) * hr + (lam none : R) * hc + hq) +
          (((lam (some j))⁻¹ : Rˣ) : R) * w.γ * σ.αr * ((σ.αc)⁻¹ : Rˣ) * hκ' +
          (((lam (some j))⁻¹ : Rˣ) : R) * w.γ * σ.αr * θ * κ * (σ.βr : R) * hα
      · simp only [if_neg hjp, weighted_ne _ _ _ (Ne.symm hjp), σ.hαr j (Ne.symm hjp),
          σ.hβr j (Ne.symm hjp), map_smul, smul_smul]
        congr 2
        simp only [scale, if_neg hjp]
        ring
    · simp only [optBlock_some_mul, optBlock, ← sub_smul]
      simp only [chainMap, chainVal, FreeAlgebra.lift_ι_apply, map_zero]
      convert zero_smul R ((w.gH * t.R'.map incl) i p) using 2
      linear_combination hc
    · simp only [optBlock_some_mul, optBlock, smul_smul, ← sub_smul]
      simp only [chainMap, chainVal, FreeAlgebra.lift_ι_apply, Twist.diff, signedDer_ι,
        Twist.dGen, hsR, ← Matrix.mul_assoc, Matrix.sub_apply, Matrix.mul_diagonal,
        ← Algebra.commutes, ← Algebra.smul_def]
      congr 1
      by_cases hjp : j = p
      · subst hjp
        rw [if_pos rfl]
        congr 1
        simp only [scale, if_true, inv_neg, mul_inv, Units.val_neg, Units.val_mul, ← σ.hγ, kr,
          hθ, kc, inv_inv]
        ring
      · rw [if_neg hjp, scale, if_neg hjp]
  | e a b =>
    show ((σ.weight.gBH - gC - (twist lam t (p := p)).L.map incl * gD).map
      (σ.chainMap lam t)) a b = _
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul,
      σ.map_chainMap_gBH, cC, cD, hPL, Matrix.sub_apply, Matrix.sub_apply, stabLeft_mul_apply]
    rcases a with _ | i <;> rcases b with _ | j
    · simp [mul_optBlock_none, optBlock, chainMap, chainVal]
    · simp only [mul_optBlock_some, optBlock, sub_zero, ← sub_smul]
      simp only [chainMap, chainVal, FreeAlgebra.lift_ι_apply, map_zero]
      convert zero_smul R ((t.L.map incl * (gD : Matrix ι ι (Alg R ι))) p j) using 2
      linear_combination hr
    · simp [mul_optBlock_none, optBlock, chainMap, chainVal, hθ]
    · simp only [mul_optBlock_some, optBlock, smul_smul, ← sub_smul]
      simp only [chainMap, chainVal, FreeAlgebra.lift_ι_apply, Twist.diff, signedDer_ι,
        Twist.dGen, hsL, Matrix.mul_assoc, Matrix.sub_apply, Matrix.diagonal_mul,
        ← Algebra.smul_def]
      congr 1
      by_cases hip : i = p
      · subst hip
        rw [if_pos rfl]
        congr 1
        simp only [scale, if_true, Units.val_neg, Units.val_mul, ← hκ, ← σ.hδ]
        ring
      · rw [if_neg hip, scale, if_neg hip]
  | f a b =>
    show ((σ.weight.gB - gD - gC * (twist lam t (p := p)).R'.map incl).map
      (σ.chainMap lam t)) a b = _
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul,
      σ.map_chainMap_gB, cC, cD, hPR, Matrix.sub_apply, Matrix.sub_apply, mul_stabRight_apply]
    rcases a with _ | i <;> rcases b with _ | j
    · simp [optBlock_none_mul, optBlock, chainMap, chainVal]
    · simp [optBlock_none_mul, optBlock, chainMap, chainVal, hκ]
    · simp only [optBlock_some_mul, optBlock, sub_zero, ← sub_smul]
      simp only [chainMap, chainVal, FreeAlgebra.lift_ι_apply, map_zero]
      convert zero_smul R (((gC : Matrix ι ι (Alg R ι)) * t.R'.map incl) i p) using 2
      linear_combination hc
    · simp only [optBlock_some_mul, optBlock, smul_smul, ← sub_smul]
      simp only [chainMap, chainVal, FreeAlgebra.lift_ι_apply, Twist.diff, signedDer_ι,
        Twist.dGen, hsR, ← Matrix.mul_assoc, Matrix.sub_apply, Matrix.mul_diagonal,
        ← Algebra.commutes, ← Algebra.smul_def]
      congr 1
      by_cases hjp : j = p
      · subst hjp
        rw [if_pos rfl]
        congr 1
        simp only [scale, if_true, inv_neg, mul_inv, Units.val_neg, Units.val_mul, ← σ.hγ, kr,
          hθ, kc, inv_inv]
        ring
      · rw [if_neg hjp, scale, if_neg hjp]

end Stab

end NgDGA
