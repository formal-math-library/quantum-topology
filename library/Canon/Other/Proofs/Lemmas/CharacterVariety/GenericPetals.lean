import Canon.Other.Proofs.Lemmas.CharacterVariety.GenericRotations
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalCombs
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Combs closed by generic rotations are independent

Close the petals of combs by the forms of generic rotations. The top power of the angle variable
keeps the combs of the largest total colour, with forms of rank one that are polynomial in the
eigenlines, so a relation gives one between the sums over classes of letters, and these are
triangular in the paths.

## Main results

* `Canon.CharacterVariety.linearIndependent_petalVectors`
-/

noncomputable section

namespace Canon.CharacterVariety

open Finset Matrix StrandShift

/-- The value of a comb closed by forms, at zeros on the handle. -/
private def closedComb (R : Type*) [CommRing R] [Algebra ℂ R] (q : ℂˣ) {g j : ℕ}
    (M : Fin g → Matrix (Fin 2) (Fin 2) R)
    (x : (Fin g ⊕ Fin (2 * g - 3) → ℤ) × Fin (j + 1)) : R :=
  ((classicalStrands R).sh j
      ((classicalStrands R).petalClosure (fun i => formCap (M i)) (petalColours x.1) g) *
    (classicalStrands R).comb q j x.1 x.2 (2 * g)) 1 fun _ => 0

variable {g j : ℕ}

private theorem map_closedComb {R R' : Type*} [CommRing R] [Algebra ℂ R] [CommRing R']
    [Algebra ℂ R'] (π : R →ₐ[ℂ] R') (q : ℂˣ) (M : Fin g → Matrix (Fin 2) (Fin 2) R)
    (x : (Fin g ⊕ Fin (2 * g - 3) → ℤ) × Fin (j + 1)) :
    π (closedComb R q M x) = closedComb R' q (fun i => (M i).map π) x := by
  rw [closedComb, ((Intertwines.petalClosure (fun i => Intertwines.formCap (M i)) _ g).sh j).mul
    (Intertwines.comb q x.1 x.2 (2 * g)), closedComb,
    show π ∘ (1 : (ℕ → Fin 2) → R) = 1 from funext fun _ => map_one π]

/-- Multiples of the forms give the multiple by their powers. -/
private theorem closedComb_smul {R : Type*} [CommRing R] [Algebra ℂ R] (q : ℂˣ) (z : Fin g → R)
    (M : Fin g → Matrix (Fin 2) (Fin 2) R)
    (x : (Fin g ⊕ Fin (2 * g - 3) → ℤ) × Fin (j + 1)) :
    closedComb R q (fun i => z i • M i) x =
      (∏ i, z i ^ petalColours x.1 i) * closedComb R q M x := by
  set S := classicalStrands R
  have hsh : ∀ n (c : R) (X : StrandOperator R), S.sh n (c • X) = c • S.sh n X := fun n c X => by
    refine LinearMap.ext fun φ => funext fun s => ?_
    simp [S, classicalStrands_sh_apply]
  have harc : ∀ (c : R) (N : Matrix (Fin 2) (Fin 2) R) (n : ℕ),
      S.twistedArcs (formCap (c • N)) n = c ^ n • S.twistedArcs (formCap N) n := by
    intro c N n
    have hN : formCap (c • N) = c • formCap N := by
      refine LinearMap.ext fun φ => funext fun s => ?_
      simp [formCap_apply, Fin.sum_univ_two]
      ring
    induction n with
    | zero => simp
    | succ n ih => rw [twistedArcs_succ, twistedArcs_succ, ih, hN, hsh, smul_mul_smul_comm,
        pow_succ]
  have key : ∀ n ≤ g, S.petalClosure (fun i => formCap (z i • M i)) (petalColours x.1) n =
      (∏ i ∈ univ.filter (fun i : Fin g => (i : ℕ) < n), z i ^ petalColours x.1 i) •
        S.petalClosure (fun i => formCap (M i)) (petalColours x.1) n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have he : (univ.filter fun i : Fin g => (i : ℕ) < n + 1) =
          insert ⟨n, by omega⟩ (univ.filter fun i : Fin g => (i : ℕ) < n) := by
        ext i
        simp [Fin.ext_iff]
        omega
      rw [petalClosure_succ _ _ _ (show n < g by omega),
        petalClosure_succ _ _ _ (show n < g by omega), ih (by omega), harc, hsh,
        smul_mul_smul_comm, he, prod_insert (by simp), mul_comm]
  rw [closedComb, closedComb, key g le_rfl, hsh, smul_mul_assoc,
    filter_true_of_mem fun i _ => i.isLt]
  rfl

private theorem combColour_eq_zero (hg : 0 < g) (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ)
    (l : Fin (j + 1)) {t : ℕ} (ht : 2 * g ≤ t) : combColour σ l t = 0 := by
  rw [combColour, pathColour, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
    dif_neg (by omega), Int.toNat_zero]

/-- A relation between the combs closed by all forms of rank one gives one between the sums over
the classes of the paths, so its coefficients vanish at a largest path. -/
private theorem eq_zero_of_closedComb (hg : 0 < g) (q : ℂˣ)
    (s : Finset ((Fin g ⊕ Fin (2 * g - 3) → ℤ) × Fin (j + 1)))
    (hpath : ∀ x ∈ s, IsCombPath x.1 x.2)
    (hinj : Set.InjOn (fun x : (Fin g ⊕ Fin (2 * g - 3) → ℤ) × Fin (j + 1) =>
      (petalColours x.1, combColour x.1 x.2)) ↑s)
    (a : Fin g → ℕ) (ha : ∀ x ∈ s, petalColours x.1 = a)
    (c : (Fin g ⊕ Fin (2 * g - 3) → ℤ) × Fin (j + 1) → ℂ)
    (h : ∀ p r : Fin g → ℂ, ∑ x ∈ s, c x *
      closedComb ℂ q (fun i => vecMulVec ![1, p i] ![r i, -1]) x = 0) :
    ∀ x ∈ s, c x = 0 := by
  classical
  by_contra! hex
  obtain ⟨y, hy⟩ := hex
  obtain ⟨x₀, hx₀, hmax⟩ := exists_max_image (s.filter fun x => c x ≠ 0)
    (fun x => ∑ t ∈ range (2 * g + 1), combColour x.1 x.2 t) ⟨y, mem_filter.2 hy⟩
  obtain ⟨hx₀s, hcx₀⟩ := mem_filter.1 hx₀
  set k : ℕ → ℕ := pathOnes x₀.1 x₀.2
  have hk : ∀ t, k t ≤ bundleSize a t := fun t => by
    rcases lt_or_ge t (2 * g) with ht | ht
    · exact ha x₀ hx₀s ▸ (hpath x₀ hx₀s).pathOnes_le ht
    · simp [k, pathOnes, bundleSize, combColour_eq_zero hg _ _ ht,
        combColour_eq_zero hg _ _ (ht.trans (Nat.le_succ t)), show ¬t / 2 < g by omega]
  set S := classicalStrands ℂ
  set G : (ℕ → Fin 2) → ℂ := ∑ x ∈ s, c x • fun u =>
    S.comb q j x.1 x.2 (2 * g) 1 (prependLetters (leadingLetters j fun _ => (0 : Fin 2)) u)
  set v : ℕ → ℂ → Fin 2 → ℂ := fun t τ => if t % 2 = 0 then ![1, τ] else ![τ, -1]
  have hG : ∀ f : ℕ → ℕ → StrandOperator ℂ, bundleRow a f (2 * g) G (fun _ => 0) =
      ∑ x ∈ s, c x * (S.sh j (bundleRow a f (2 * g)) * S.comb q j x.1 x.2 (2 * g)) 1 fun _ => 0 :=
          by
    intro f
    simp only [G, map_sum, LinearMap.map_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact sum_congr rfl fun x _ => congrArg _ (classicalStrands_sh_apply j _ _ fun _ => 0).symm
  have hzero : bundleRow a (fun t b => classSum b (k t)) (2 * g) G (fun _ => 0) = 0 := by
    refine bundleRow_classSum_eq_zero_of_vecCap a v (fun t e he i hi => ?_) k hk _ G _ fun τ => ?_
    · -- powers of one variable are independent
      set b := bundleSize a t
      let d : ℕ → ℕ := fun i => if t % 2 = 0 then i else b - i
      let P : Polynomial ℂ := ∑ i ∈ range (b + 1),
        Polynomial.monomial (d i) ((if t % 2 = 0 then 1 else (-1) ^ i) * e i)
      have hP : P = 0 := Polynomial.funext fun x => by
        rw [Polynomial.eval_zero, ← he x, Polynomial.eval_finsetSum]
        refine sum_congr rfl fun i _ => ?_
        simp only [Polynomial.eval_monomial, v, d]
        split_ifs <;> simp [b] <;> ring
      have hc := congrArg (Polynomial.coeff · (d i)) hP
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero]
        at hc
      rw [sum_eq_single i (fun m hm hne => if_neg fun e' => hne ?_)
        (fun h => absurd (mem_range.2 (by omega)) h), if_pos rfl] at hc
      · exact (mul_eq_zero.1 hc).resolve_left (by split_ifs <;> simp)
      · rw [mem_range] at hm
        simp only [d] at e'
        split_ifs at e' <;> omega
    · rw [hG, ← h (fun i => τ (2 * (i : ℕ))) (fun i => τ (2 * (i : ℕ) + 1))]
      refine sum_congr rfl fun x hx => congrArg _ ?_
      rw [closedComb, petalClosure_formCap_vecMulVec _ _ _ (fun t => v t (τ t))
        (fun i => by simp [v]) (fun i => by simp [v, show (2 * (i : ℕ) + 1) % 2 = 1 by omega])
        le_rfl, ha x hx]
  rw [hG, sum_eq_single x₀ (fun x hx hne => ?_) (fun h => absurd hx₀s h),
    show (S.sh j (bundleRow a (fun t b => classSum b (k t)) (2 * g)) *
      S.comb q j x₀.1 x₀.2 (2 * g)) 1 (fun _ => 0) = combClassSum x₀.1 x₀.2 q a k from rfl,
    ← ha x₀ hx₀s, combClassSum_self (hpath x₀ hx₀s) q (combColour_eq_zero hg _ _ le_rfl),
    mul_one] at hzero
  · exact hcx₀ hzero
  · by_contra hne'
    obtain ⟨hc, hsum⟩ := ne_zero_and_ne_zero_of_mul hne'
    have hle : ∀ t ∈ range (2 * g + 1), combColour x₀.1 x₀.2 t ≤ combColour x.1 x.2 t :=
      fun t ht => pathColour_le_of_combClassSum_ne_zero (hpath x₀ hx₀s) (hpath x hx)
        ((ha x hx).trans (ha x₀ hx₀s).symm) q ((ha x₀ hx₀s).symm ▸ hsum)
        (Nat.le_of_lt_succ (mem_range.1 ht))
    have heq := (sum_eq_sum_iff_of_le hle).1
      (le_antisymm (sum_le_sum hle) (hmax x (mem_filter.2 ⟨hx, hc⟩)))
    refine hne (hinj hx hx₀s (Prod.ext ((ha x hx).trans (ha x₀ hx₀s).symm) (funext fun t => ?_)))
    rcases le_or_gt t (2 * g) with ht | ht
    · exact (heq t (mem_range.2 (by omega))).symm
    · simp [combColour_eq_zero hg _ _ ht.le]

/-- The top part of a closed petal at a generic rotation. -/
private def topForm (i : Fin g) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin g × Fin 3) ℂ) :=
  let x : Fin 3 → MvPolynomial (Fin g × Fin 3) ℂ := fun k => MvPolynomial.X (i, k)
  x 2 • vecMulVec ![1, -x 0] ![x 1, -1]

/-- The combs closed by the top parts are independent. -/
private theorem eq_zero_of_topForm (hg : 0 < g) (q : ℂˣ)
    (s : Finset ((Fin g ⊕ Fin (2 * g - 3) → ℤ) × Fin (j + 1)))
    (hpath : ∀ x ∈ s, IsCombPath x.1 x.2)
    (hinj : Set.InjOn (fun x : (Fin g ⊕ Fin (2 * g - 3) → ℤ) × Fin (j + 1) =>
      (petalColours x.1, combColour x.1 x.2)) ↑s)
    (c : (Fin g ⊕ Fin (2 * g - 3) → ℤ) × Fin (j + 1) → ℂ)
    (h : ∑ x ∈ s, c x • closedComb _ q topForm x = 0) : ∀ x ∈ s, c x = 0 := by
  classical
  intro x₁ hx₁
  set a := petalColours x₁.1
  refine eq_zero_of_closedComb hg q (s.filter fun x => petalColours x.1 = a)
    (fun x hx => hpath x (mem_filter.1 hx).1)
    (hinj.mono fun x hx => (mem_filter.1 hx).1) a (fun x hx => (mem_filter.1 hx).2) c
    (fun p r => ?_) x₁ (mem_filter.2 ⟨hx₁, rfl⟩)
  let T : (Fin g ⊕ Fin (2 * g - 3) → ℤ) × Fin (j + 1) → ℂ := fun x =>
    c x * closedComb ℂ q (fun i => vecMulVec ![1, p i] ![r i, -1]) x
  let Q : MvPolynomial (Fin g) ℂ :=
    ∑ x ∈ s, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (petalColours x.1)) (T x)
  have hQ : Q = 0 := MvPolynomial.funext fun z => by
    have h := congrArg (MvPolynomial.aeval fun u : Fin g × Fin 3 =>
      ![-p u.1, r u.1, z u.1] u.2) h
    rw [map_sum, map_zero] at h
    rw [map_zero, map_sum, ← h]
    refine sum_congr rfl fun x _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_smul,
      map_closedComb, smul_eq_mul]
    simp only [T, mul_assoc, mul_comm (closedComb ℂ q _ _), Finsupp.coe_equivFunOnFinite_symm]
    congr 1
    rw [← closedComb_smul]
    congr 1
    funext i
    ext u w
    fin_cases u <;> fin_cases w <;> simp [topForm, vecMulVec]
  have h := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm a)) hQ
  simpa [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, T, sum_filter] using h

/-- The form of a twisted petal, in the inverse of the variable. -/
private theorem skew_add_inv_smul {F : Type*} [Field F] [Algebra ℂ F]
    (B C : Matrix (Fin 2) (Fin 2) F) :
    -(((RatFunc.X : RatFunc F) • B.map (algebraMap F (RatFunc F)) +
        (RatFunc.X : RatFunc F)⁻¹ • C.map (algebraMap F (RatFunc F)))ᵀ * skewForm) =
      (RatFunc.X : RatFunc F) • ((-(Bᵀ * skewForm)).map Polynomial.C +
        (Polynomial.X ^ 2 : Polynomial F) • (-(Cᵀ * skewForm)).map Polynomial.C).map
          ((Polynomial.aeval (R := F) (RatFunc.X⁻¹ : RatFunc F)).restrictScalars ℂ) := by
  have hX := RatFunc.X_ne_zero (K := F)
  ext u w
  simp only [Matrix.neg_apply, mul_apply, Fin.sum_univ_two, transpose_apply,
    Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_add, map_mul, map_pow,
    AlgHom.coe_restrictScalars', Polynomial.aeval_X, Polynomial.aeval_C, map_neg]
  fin_cases w <;> simp [skewForm, add_comm] <;> field_simp

/-- The forms of a rotation, with the inverse of the angle variable as variable. -/
private def angleForm (i : Fin g) :
    Matrix (Fin 2) (Fin 2) (Polynomial (RotationField (Fin g))) :=
  ((topForm i).map (algebraMap _ (RotationField (Fin g)))).map Polynomial.C +
    (Polynomial.X ^ 2 : Polynomial (RotationField (Fin g))) •
      (-(((rotationScale i)⁻¹ • vecMulVec (rotationVec (i, false)) (rotationForm (i, false)))ᵀ *
        skewForm)).map Polynomial.C

/-- Reading a polynomial at the inverse of the angle variable. -/
private def angleEval (g : ℕ) :
    Polynomial (RotationField (Fin g)) →ₐ[ℂ] RatFunc (RotationField (Fin g)) :=
  (Polynomial.aeval (RatFunc.X⁻¹ : RatFunc (RotationField (Fin g)))).restrictScalars ℂ

private theorem skew_rotationSL (i : Fin g) :
    -((rotationSL i : Matrix (Fin 2) (Fin 2) (RatFunc (RotationField (Fin g))))ᵀ * skewForm) =
      (RatFunc.X : RatFunc (RotationField (Fin g))) • (angleForm i).map (angleEval g) := by
  have hX := RatFunc.X_ne_zero (K := RotationField (Fin g))
  have hB : (topForm i).map (algebraMap _ (RotationField (Fin g))) =
      -((rotationVar i 2 • vecMulVec ![1, rotationVar i 1] ![1, -rotationVar i 0])ᵀ *
        skewForm) := by
    ext u w
    fin_cases u <;> fin_cases w <;>
      simp [topForm, rotationVar, vecMulVec, skewForm, mul_apply, Fin.sum_univ_two,
        -algebraMap_smul]
    exact mul_comm _ _
  rw [show (rotationSL i : Matrix (Fin 2) (Fin 2) (RatFunc (RotationField (Fin g)))) =
      rotationMatrix (i, true) from rfl, rotationMatrix, rotationScale_smul_vecMulVec,
    angleForm, hB]
  exact skew_add_inv_smul _ _

private theorem petalVector_apply (q : ℂˣ)
    (x : (Fin g ⊕ Fin (2 * g - 3) → ℤ) × Fin (j + 1)) :
    (classicalPetalModel (K := RatFunc (RotationField (Fin g))) rotationSL j).v (petalColours x.1)
        ((classicalStrands _).comb q j x.1 x.2 (2 * g)) (fun _ => 0) =
      RatFunc.X ^ (∑ i, petalColours x.1 i) * angleEval g (closedComb _ q angleForm x) := by
  rw [map_closedComb, ← Finset.prod_pow_eq_pow_sum, ← closedComb_smul, classicalPetalModel_v,
    show petalTwist (K := RatFunc (RotationField (Fin g))) rotationSL = fun i =>
      formCap ((RatFunc.X : RatFunc (RotationField (Fin g))) • (angleForm i).map (angleEval g))
      from funext fun i => congrArg formCap (skew_rotationSL i)]
  rw [closedComb]
  simp only [readBlock, LinearMap.coe_mk, AddHom.coe_mk]
  exact congrArg _ (funext fun i => by simp [prependLetters])

/-- A relation between Laurent polynomials gives one between their top coefficients. -/
private theorem sum_smul_eval_zero {F ι : Type*} [Field F] [Algebra ℂ F] (s : Finset ι)
    (c : ι → ℂ) (d : ι → ℕ) (P : ι → Polynomial F) (D : ℕ) (hd : ∀ x ∈ s, c x ≠ 0 → d x ≤ D)
    (h : ∑ x ∈ s, c x • ((RatFunc.X : RatFunc F) ^ d x *
      Polynomial.aeval (R := F) (RatFunc.X⁻¹ : RatFunc F) (P x)) = 0) :
    ∑ x ∈ s.filter (fun x => c x ≠ 0 ∧ d x = D), c x • (P x).eval 0 = 0 := by
  have hX := RatFunc.X_ne_zero (K := F)
  let π := (Polynomial.aeval (R := F) (RatFunc.X⁻¹ : RatFunc F)).restrictScalars ℂ
  have hπ : Function.Injective π :=
    transcendental_iff_injective.1 fun (h : IsAlgebraic F (RatFunc.X⁻¹ : RatFunc F)) =>
      RatFunc.transcendental_X (K := F) (by simpa using h.inv)
  have hP : ∑ x ∈ s, c x • (Polynomial.X ^ (D - d x) * P x) = 0 := by
    refine hπ (mul_left_cancel₀ (pow_ne_zero D hX) ?_)
    rw [map_zero, mul_zero, map_sum, mul_sum, ← h]
    refine sum_congr rfl fun x hx => ?_
    rw [map_smul, mul_smul_comm, map_mul, map_pow, ← mul_assoc]
    rcases eq_or_ne (c x) 0 with hc | hc
    · simp [hc]
    congr 2
    simp only [π, AlgHom.coe_restrictScalars', Polynomial.aeval_X, inv_pow]
    rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hX), ← pow_add,
        Nat.add_sub_cancel' (hd x hx hc)]
  have h0 := congrArg (Polynomial.eval (0 : F)) hP
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_zero, Polynomial.eval_smul,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h0
  rw [sum_filter]
  refine Eq.trans (sum_congr rfl fun x hx => ?_) h0
  split_ifs with e
  · simp [e.2]
  · rcases eq_or_ne (c x) 0 with hc | hc
    · simp [hc]
    · have := hd x hx hc
      rw [zero_pow (by rw [not_and] at e; have := e hc; omega), zero_mul, smul_zero]

/-- Combs with distinct colours closed by generic rotations are independent over `ℂ`. -/
theorem linearIndependent_petalVectors (hg : 0 < g) (q : ℂˣ)
    (S : Set ((Fin g ⊕ Fin (2 * g - 3) → ℤ) × Fin (j + 1)))
    (hpath : ∀ x ∈ S, IsCombPath x.1 x.2)
    (hinj : Set.InjOn (fun x : (Fin g ⊕ Fin (2 * g - 3) → ℤ) × Fin (j + 1) =>
      (petalColours x.1, combColour x.1 x.2)) S) :
    LinearIndependent ℂ (fun x : S =>
      (classicalPetalModel (K := RatFunc (RotationField (Fin g))) rotationSL j).v
        (petalColours x.1.1) ((classicalStrands _).comb q j x.1.1 x.1.2 (2 * g))) := by
  classical
  suffices H : ∀ (s : Finset ((Fin g ⊕ Fin (2 * g - 3) → ℤ) × Fin (j + 1))), ↑s ⊆ S →
      ∀ c : (Fin g ⊕ Fin (2 * g - 3) → ℤ) × Fin (j + 1) → ℂ,
        ∑ x ∈ s, c x • (classicalPetalModel (K := RatFunc (RotationField (Fin g))) rotationSL j).v
          (petalColours x.1) ((classicalStrands _).comb q j x.1 x.2 (2 * g)) (fun _ => 0) = 0 →
        ∀ x ∈ s, c x = 0 by
    rw [linearIndependent_iff']
    intro s c hc x hx
    have := H (s.map (Function.Embedding.subtype _))
      (fun y hy => by
        obtain ⟨y, -, rfl⟩ := mem_map.1 hy
        exact y.2)
      (fun y => if h : y ∈ S then c ⟨y, h⟩ else 0)
      (by
        have h0 := congrFun hc fun _ => 0
        rw [Finset.sum_apply] at h0
        rw [sum_map]
        simpa using h0)
      x.1 (mem_map.2 ⟨x, hx, rfl⟩)
    simpa using this
  intro s hs c hc
  by_contra! hex
  obtain ⟨y, hy⟩ := hex
  -- the largest total colour
  let deg : (Fin g ⊕ Fin (2 * g - 3) → ℤ) × Fin (j + 1) → ℕ :=
    fun x => ∑ i, petalColours x.1 i
  obtain ⟨x₁, hx₁, hmax⟩ := exists_max_image (s.filter fun x => c x ≠ 0) deg
    ⟨y, mem_filter.2 hy⟩
  obtain ⟨hx₁s, hcx₁⟩ := mem_filter.1 hx₁
  set s₁ := s.filter fun x => c x ≠ 0 ∧ deg x = deg x₁
  have hF : ∑ x ∈ s₁, c x • closedComb _ q topForm x = 0 := by
    have h := sum_smul_eval_zero s c deg (fun x => closedComb _ q angleForm x) (deg x₁)
      (fun x hx hc' => hmax x (mem_filter.2 ⟨hx, hc'⟩))
      (hc ▸ sum_congr rfl fun x _ => by rw [petalVector_apply]; rfl)
    refine IsFractionRing.injective (MvPolynomial (Fin g × Fin 3) ℂ) (RotationField (Fin g)) ?_
    rw [← IsScalarTower.coe_toAlgHom' ℂ, map_zero, map_sum, ← h]
    refine sum_congr rfl fun x _ => ?_
    rw [map_smul, map_closedComb, ← Polynomial.coe_aeval_eq_eval,
      show Polynomial.aeval (0 : RotationField (Fin g)) (closedComb _ q angleForm x) =
        (Polynomial.aeval (0 : RotationField (Fin g))).restrictScalars ℂ
          (closedComb _ q angleForm x) from rfl, map_closedComb]
    congr 2
    ext i u w
    simp [angleForm]
  exact hcx₁ (eq_zero_of_topForm hg q s₁ (fun x hx => hpath x (hs (mem_filter.1 hx).1))
    (hinj.mono fun x hx => hs (mem_filter.1 hx).1) c hF x₁
    (mem_filter.2 ⟨hx₁s, hcx₁, rfl⟩))

end Canon.CharacterVariety

end
