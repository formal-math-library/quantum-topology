import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.Complex.Basic

/-!
# Traces of free group words in generic rotations

Let every signed letter of a free group act by `T • B + T⁻¹ • C`, with `T` transcendental over the
field of the entries of `B` and `C` and with `B = vecMulVec v φ` of rank one, the pairing of `φ` of
a letter with `v` of any letter but its inverse not vanishing. This is so for rotations with
independent angles about axes in general position. Then the trace of every word other than `1` is
transcendental: the power `T ^ L` of a cyclically reduced word of length `L` has as coefficient
the trace of a product of rank one matrices, which does not vanish. This applies to the generic
rotations, whose eigenlines and angles are independent variables.
-/

noncomputable section

open Matrix Polynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {m : Type*} [Fintype m] {ι : Type*}

section RankOne

variable [DecidableEq m] {v φ : ι → m → F}

private lemma exists_prod_vecMulVec_eq_smul (a : ι) (l : List ι)
    (hl : List.IsChain (fun x y => φ x ⬝ᵥ v y ≠ 0) (a :: l)) :
    ∃ s : F, s ≠ 0 ∧ ((a :: l).map fun x => vecMulVec (v x) (φ x)).prod =
      s • vecMulVec (v a) (φ ((a :: l).getLast (List.cons_ne_nil a l))) := by
  induction l generalizing a with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | cons b l ih =>
    rw [List.isChain_cons_cons] at hl
    obtain ⟨s, hs, e⟩ := ih b hl.2
    refine ⟨s * (φ a ⬝ᵥ v b), mul_ne_zero hs hl.1, ?_⟩
    rw [List.map_cons, List.prod_cons, e, List.getLast_cons (List.cons_ne_nil b l), mul_smul_comm,
      vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul, mul_comm s]

/-- The trace of a product of rank one matrices along a cycle of non-zero pairings. -/
lemma trace_prod_vecMulVec_ne_zero (l : List ι) (hne : l ≠ [])
    (hl : List.IsChain (fun x y => φ x ⬝ᵥ v y ≠ 0) l)
    (hcyc : φ (l.getLast hne) ⬝ᵥ v (l.head hne) ≠ 0) :
    Matrix.trace (l.map fun x => vecMulVec (v x) (φ x)).prod ≠ 0 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨s, hs, e⟩ := exists_prod_vecMulVec_eq_smul a l hl
  rw [e, trace_smul, trace_vecMulVec, dotProduct_comm, smul_eq_mul]
  exact mul_ne_zero hs hcyc

end RankOne

variable [DecidableEq m] {T : K}

/-- The trace of a product of `T • B + T⁻¹ • C` is transcendental over the field of the entries
when the leading product `∏ B` has non-zero trace. -/
theorem transcendental_trace_prod (hT : Transcendental F T) (l : List ι) (hne : l ≠ [])
    (B C : ι → Matrix m m F) (htop : Matrix.trace (l.map B).prod ≠ 0) :
    Transcendental F (Matrix.trace (l.map fun a =>
      T • (B a).map (algebraMap F K) + T⁻¹ • (C a).map (algebraMap F K)).prod) := by
  classical
  set x : K := Matrix.trace (l.map fun a =>
    T • (B a).map (algebraMap F K) + T⁻¹ • (C a).map (algebraMap F K)).prod
  intro hx
  have hT0 : T ≠ 0 := fun h => hT (h ▸ isAlgebraic_zero)
  -- the word times `T ^ L`, as a polynomial with matrix coefficients
  let p : ι → (Matrix m m F)[X] := fun a => monomial 2 (B a) + monomial 0 (C a)
  let ev : (Matrix m m F)[X] →+* Matrix m m K :=
    eval₂RingHom' (algebraMap F K).mapMatrix (scalar m T) fun _ =>
      (scalar_commute T (Commute.all T) _).symm
  have hsc : ∀ (r : K) (N : Matrix m m K), N * scalar m r = r • N := fun r N => by
    ext i j
    simp [mul_comm]
  have hev : ∀ a, ev (p a) =
      T • (T • (B a).map (algebraMap F K) + T⁻¹ • (C a).map (algebraMap F K)) := fun a => by
    simp only [ev, p, map_add, eval₂RingHom'_apply, eval₂_monomial, ← map_pow,
      RingHom.mapMatrix_apply, smul_add, smul_smul, mul_inv_cancel₀ hT0, one_smul, hsc]
    simp [sq]
  have hprod : ∀ l : List ι, ev (l.map p).prod = T ^ l.length • (l.map fun a =>
      T • (B a).map (algebraMap F K) + T⁻¹ • (C a).map (algebraMap F K)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, hev, ih, List.map_cons, List.prod_cons,
        smul_mul_smul_comm, List.length_cons, pow_succ']
  set q := (l.map p).prod
  let R : F[X] := q.sum fun k M => monomial k (Matrix.trace M)
  have hR : aeval T R = T ^ l.length * x := by
    calc aeval T R = Matrix.trace (ev q) := by
          simp only [R, ev, Polynomial.sum, eval₂RingHom'_apply, eval₂_eq_sum, map_sum, trace_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [aeval_monomial, ← map_pow, hsc, trace_smul, RingHom.mapMatrix_apply, smul_eq_mul,
            mul_comm]
          simp [Matrix.trace, diag, map_sum]
      _ = T ^ l.length * x := by rw [hprod, trace_smul, smul_eq_mul]
  have hRc : R.coeff (l.length * 2) = Matrix.trace (l.map B).prod := by
    have hq : q.coeff (l.length * 2) = (l.map B).prod := by
      have h := coeff_list_prod_of_natDegree_le (l.map p) 2 fun r hr => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
        exact (natDegree_add_le _ _).trans
          (max_le (natDegree_monomial_le _) ((natDegree_monomial_le _).trans (Nat.zero_le 2)))
      simpa [Function.comp_def, p, q, coeff_monomial, Polynomial.coeff_C] using h
    simp only [R, Polynomial.sum, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split
    · rw [hq]
    · next h => rw [← hq, notMem_support_iff.1 h, trace_zero]
  -- `T` would be algebraic over an algebraic extension
  let y : algebraicClosure F K := ⟨x, mem_algebraicClosure_iff.2 hx⟩
  have halg : IsAlgebraic (algebraicClosure F K) T := by
    refine ⟨R.map (algebraMap F (algebraicClosure F K)) - Polynomial.C y * X ^ l.length,
      fun h => ?_, ?_⟩
    · have h2 := congrArg (coeff · (l.length * 2)) h
      have hlen : l.length * 2 ≠ l.length := by have := List.length_pos_iff.2 hne; omega
      rw [coeff_sub, coeff_map, coeff_C_mul_X_pow, if_neg hlen, sub_zero, coeff_zero, hRc] at h2
      exact htop ((map_eq_zero _).1 h2)
    · simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, aeval_map_algebraMap, hR]
      exact sub_eq_zero.2 (mul_comm _ _)
  exact hT (halg.restrictScalars F)

/-- A word of a free group other than `1` has transcendental trace when the signed letters act by
`T • vecMulVec (v a) (φ a) + T⁻¹ • C a` with all pairings of letters that can follow one another
non-zero. -/
theorem transcendental_trace_of_ne_one {α : Type*} (ρ : FreeGroup α →* Matrix m m K)
    (hT : Transcendental F T) (v φ : α × Bool → m → F) (C : α × Bool → Matrix m m F)
    (hρ : ∀ a, ρ (FreeGroup.mk [a]) =
      T • (vecMulVec (v a) (φ a)).map (algebraMap F K) + T⁻¹ • (C a).map (algebraMap F K))
    (hne : ∀ a b : α × Bool, (a.1 = b.1 → a.2 = b.2) → φ a ⬝ᵥ v b ≠ 0)
    {w : FreeGroup α} (hw : w ≠ 1) : Transcendental F (Matrix.trace (ρ w)) := by
  classical
  set R := FreeGroup.reduceCyclically w.toWord with hR
  set c := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator w.toWord)
  have hwc : w = c * FreeGroup.mk R * c⁻¹ := by
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk,
      FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically, FreeGroup.mk_toWord]
  have hR0 : R ≠ [] := fun h => hw (by rw [hwc, h, ← FreeGroup.one_eq_mk, mul_one, mul_inv_cancel])
  have hRred : FreeGroup.IsCyclicallyReduced R :=
    FreeGroup.reduceCyclically.isCyclicallyReduced (FreeGroup.isReduced_toWord)
  have hword : ∀ L, ρ (FreeGroup.mk L) = (L.map fun a => ρ (FreeGroup.mk [a])).prod := by
    intro L
    induction L with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons a L ih => rw [List.map_cons, List.prod_cons, ← ih, ← map_mul, FreeGroup.mul_mk,
        List.singleton_append]
  have htr : Matrix.trace (ρ w) = Matrix.trace (R.map fun a =>
      T • (vecMulVec (v a) (φ a)).map (algebraMap F K) +
        T⁻¹ • (C a).map (algebraMap F K)).prod := by
    rw [hwc, map_mul, trace_mul_comm, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul, hword]
    simp only [hρ]
  rw [htr]
  refine transcendental_trace_prod hT R hR0 (fun a => vecMulVec (v a) (φ a)) C
    (trace_prod_vecMulVec_ne_zero R hR0 ?_ ?_)
  · exact hRred.isReduced.imp fun a b hab => hne a b hab
  · exact hne _ _ (hRred.2 _ (List.getLast?_eq_getLast_of_ne_nil hR0) _
      (List.head?_eq_some_head hR0))

section Generic

variable (α : Type*)

/-- The rational functions in two eigenlines and a scale of the angle for each letter. -/
abbrev RotationField : Type _ := FractionRing (MvPolynomial (α × Fin 3) ℂ)

variable {α}

/-- The two actions of `ℂ` on rational functions over the rotation field agree. -/
instance (α : Type*) :
    IsScalarTower ℂ (RatFunc (RotationField α)) (RatFunc (RotationField α)) :=
  ⟨fun a b c => ((congrArg (· * c) (Algebra.smul_def a b)).trans (mul_assoc _ b c)).trans
    (Algebra.smul_def a (b * c)).symm⟩

/-- The variables: first and second eigenline, scale of the angle. -/
def rotationVar (i : α) (k : Fin 3) : RotationField α :=
  algebraMap (MvPolynomial (α × Fin 3) ℂ) (RotationField α) (MvPolynomial.X (i, k))

lemma rotationVar_ne_zero (i : α) (k : Fin 3) : rotationVar i k ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero _)

lemma one_sub_rotationVar_mul_ne_zero (i j : α) (k l : Fin 3) :
    1 - rotationVar i k * rotationVar j l ≠ 0 := by
  rw [rotationVar, rotationVar, ← map_one (algebraMap (MvPolynomial (α × Fin 3) ℂ) _), ← map_mul,
    ← map_sub]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h => by
    simpa using congrArg (MvPolynomial.eval 0) h

lemma rotationVar_injective (k : Fin 3) :
    Function.Injective fun i : α => rotationVar i k := fun i j h => by
  simpa [MvPolynomial.X_inj] using
    IsFractionRing.injective (MvPolynomial (α × Fin 3) ℂ) (RotationField α) h

/-- The scale of the angle, chosen so that the top part of the rotation is polynomial. -/
def rotationScale (i : α) : RotationField α :=
  rotationVar i 2 * (1 - rotationVar i 0 * rotationVar i 1)

lemma rotationScale_ne_zero (i : α) : rotationScale i ≠ 0 :=
  mul_ne_zero (rotationVar_ne_zero i 2) (one_sub_rotationVar_mul_ne_zero i i 0 1)

/-- The top eigenvector of a signed letter. -/
def rotationVec (a : α × Bool) : Fin 2 → RotationField α :=
  if a.2 then ![1, rotationVar a.1 1] else ![rotationVar a.1 0, 1]

/-- The functional that is one on the top eigenvector and kills the other. -/
def rotationForm (a : α × Bool) : Fin 2 → RotationField α :=
  if a.2 then (1 - rotationVar a.1 0 * rotationVar a.1 1)⁻¹ • ![1, -rotationVar a.1 0]
  else (1 - rotationVar a.1 0 * rotationVar a.1 1)⁻¹ • ![-rotationVar a.1 1, 1]

/-- The rotation of a signed letter, with the scale of the angle times the variable as top
eigenvalue. -/
def rotationMatrix (a : α × Bool) : Matrix (Fin 2) (Fin 2) (RatFunc (RotationField α)) :=
  (RatFunc.X : RatFunc (RotationField α)) •
      (rotationScale a.1 • vecMulVec (rotationVec a) (rotationForm a)).map
        (algebraMap (RotationField α) (RatFunc (RotationField α))) +
    (RatFunc.X : RatFunc (RotationField α))⁻¹ • ((rotationScale a.1)⁻¹ •
      vecMulVec (rotationVec (a.1, !a.2)) (rotationForm (a.1, !a.2))).map
        (algebraMap (RotationField α) (RatFunc (RotationField α)))

lemma det_rotationMatrix (a : α × Bool) : (rotationMatrix a).det = 1 := by
  obtain ⟨i, b⟩ := a
  have hd := one_sub_rotationVar_mul_ne_zero i i 0 1
  have hu := rotationScale_ne_zero i
  have hX := RatFunc.X_ne_zero (K := RotationField α)
  obtain ⟨B, C, hB, hC, h, hP⟩ : ∃ B C : Matrix (Fin 2) (Fin 2) (RotationField α),
      B.det = 0 ∧ C.det = 0 ∧ B 0 0 * C 1 1 + C 0 0 * B 1 1 - B 0 1 * C 1 0 - C 0 1 * B 1 0 = 1 ∧
      rotationMatrix (i, b) =
        RatFunc.X • B.map (algebraMap (RotationField α) (RatFunc (RotationField α))) +
        RatFunc.X⁻¹ • C.map (algebraMap (RotationField α) (RatFunc (RotationField α))) := by
    refine ⟨_, _, ?_, ?_, ?_, rfl⟩ <;> cases b <;>
      simp [det_fin_two, rotationForm, rotationVec, vecMulVec] <;> field_simp <;> ring
  rw [det_fin_two] at hB hC
  have h1 := congrArg (algebraMap (RotationField α) (RatFunc (RotationField α))) hB
  have h2 := congrArg (algebraMap (RotationField α) (RatFunc (RotationField α))) hC
  have h3 := congrArg (algebraMap (RotationField α) (RatFunc (RotationField α))) h
  simp only [map_sub, map_add, map_mul, map_one, map_zero] at h1 h2 h3
  rw [hP]
  simp only [det_fin_two, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  linear_combination RatFunc.X * RatFunc.X * h1 + RatFunc.X⁻¹ * RatFunc.X⁻¹ * h2 + h3 +
    (algebraMap _ _ (B 0 0) * algebraMap _ _ (C 1 1) + algebraMap _ _ (C 0 0) *
      algebraMap _ _ (B 1 1) - algebraMap _ _ (B 0 1) * algebraMap _ _ (C 1 0) -
      algebraMap _ _ (C 0 1) * algebraMap _ _ (B 1 0)) * mul_inv_cancel₀ hX

lemma adjugate_rotationMatrix (a : α × Bool) :
    (rotationMatrix a).adjugate = rotationMatrix (a.1, !a.2) := by
  obtain ⟨i, b⟩ := a
  have hadj : ∀ b : Bool, (vecMulVec (rotationVec (i, b)) (rotationForm (i, b))).adjugate =
      vecMulVec (rotationVec (i, !b)) (rotationForm (i, !b)) := by
    intro b
    ext p q
    cases b <;> fin_cases p <;> fin_cases q <;>
      simp [adjugate_fin_two, rotationVec, rotationForm, vecMulVec] <;> ring
  let φ := (algebraMap (RotationField α) (RatFunc (RotationField α))).mapMatrix (m := Fin 2)
  have hmap : ∀ (u : RotationField α) (b : Bool),
      (φ (u • vecMulVec (rotationVec (i, b)) (rotationForm (i, b)))).adjugate =
        φ (u • vecMulVec (rotationVec (i, !b)) (rotationForm (i, !b))) := fun u b => by
    rw [← RingHom.map_adjugate, adjugate_smul, hadj]
    simp [φ]
  have hadd : ∀ M N : Matrix (Fin 2) (Fin 2) (RatFunc (RotationField α)),
      (M + N).adjugate = M.adjugate + N.adjugate := fun M N => by
    ext p q
    fin_cases p <;> fin_cases q <;> simp [adjugate_fin_two] <;> abel
  simp only [φ, RingHom.mapMatrix_apply] at hmap
  simp only [rotationMatrix, hadd, adjugate_smul, hmap, Fintype.card_fin, Nat.add_one_sub_one,
    pow_one, Bool.not_not]

/-- The rotation of a letter in the special linear group. -/
def rotationSL (i : α) : SL(2, RatFunc (RotationField α)) :=
  ⟨rotationMatrix (i, true), det_rotationMatrix _⟩

/-- The generic rotations as a representation of the free group. -/
def genericRotations : FreeGroup α →* SL(2, RatFunc (RotationField α)) :=
  FreeGroup.lift rotationSL

lemma coe_genericRotations_mk (a : α × Bool) :
    ((genericRotations (FreeGroup.mk [a])).1) = rotationMatrix a := by
  obtain ⟨i, b⟩ := a
  cases b
  · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv, genericRotations,
      FreeGroup.lift_apply_of, SpecialLinearGroup.coe_inv]
    exact adjugate_rotationMatrix (i, true)
  · exact congrArg Subtype.val (FreeGroup.lift_apply_of (f := rotationSL) (x := i))

/-- A word other than `1` has transcendental trace at the generic rotations. -/
theorem transcendental_trace_genericRotations {w : FreeGroup α} (hw : w ≠ 1) :
    Transcendental (RotationField α) (Matrix.trace (genericRotations w).1) := by
  let ρ : FreeGroup α →* Matrix (Fin 2) (Fin 2) (RatFunc (RotationField α)) :=
    { toFun := fun w => (genericRotations w).1
      map_one' := by simp
      map_mul' := fun a b => by simp }
  refine transcendental_trace_of_ne_one ρ RatFunc.transcendental_X rotationVec
    (fun a => rotationScale a.1 • rotationForm a)
    (fun a => (rotationScale a.1)⁻¹ • vecMulVec (rotationVec (a.1, !a.2))
      (rotationForm (a.1, !a.2)))
    (fun a => by
      simp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [coe_genericRotations_mk, rotationMatrix, vecMulVec_smul]) ?_ hw
  rintro ⟨i, b⟩ ⟨j, b'⟩ hij h
  have hd := one_sub_rotationVar_mul_ne_zero i i 0 1
  have hu := rotationScale_ne_zero i
  have hp := rotationVar_injective (α := α) 0
  have hq := rotationVar_injective (α := α) 1
  cases b <;> cases b' <;>
    simp [rotationForm, rotationVec, dotProduct, Fin.sum_univ_two] at hij h
  · exact mul_ne_zero (mul_ne_zero hu (inv_ne_zero hd))
      (one_sub_rotationVar_mul_ne_zero i j 1 0) (by linear_combination h)
  · exact mul_ne_zero (mul_ne_zero hu (inv_ne_zero hd)) (sub_ne_zero.2 fun e => hij (hq e.symm))
      (by linear_combination h)
  · exact mul_ne_zero (mul_ne_zero hu (inv_ne_zero hd)) (sub_ne_zero.2 fun e => hij (hp e.symm))
      (by linear_combination h)
  · exact mul_ne_zero (mul_ne_zero hu (inv_ne_zero hd))
      (one_sub_rotationVar_mul_ne_zero i j 0 1) (by linear_combination h)

/-- The top part of the rotation of a letter is polynomial. -/
lemma rotationScale_smul_vecMulVec (i : α) :
    rotationScale i • vecMulVec (rotationVec (i, true)) (rotationForm (i, true)) =
      rotationVar i 2 • vecMulVec ![1, rotationVar i 1] ![1, -rotationVar i 0] := by
  have hd := one_sub_rotationVar_mul_ne_zero i i 0 1
  simp only [rotationScale, rotationVec, rotationForm, if_true, vecMulVec_smul, smul_smul,
    mul_assoc, mul_inv_cancel₀ hd, mul_one]

end Generic

end Canon.CharacterVariety

end
