import Canon.Other.Proofs.Lemmas.Manifold.Casson.HandlebodyMeeting
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.PairBasic
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Stabilisation
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The differential of the relator at an irreducible tuple

The adjoint action of `SU(2)` is orthogonal, and only zero is fixed by all members of an
irreducible tuple. So the differential of the product of commutators is onto at such a tuple: a
covector that kills it is fixed by the last pair of members, and then by the others in turn.

## Main results

* `Canon.CassonHeegaard.adMatrix_transpose`
* `Canon.CassonHeegaard.vecMul_relatorDifferential_injective`
* `Canon.CassonHeegaard.isUnit_det_relatorDifferential_gram`
-/

noncomputable section

open Matrix
open scoped commutatorElement

namespace Canon.CassonHeegaard

open CharacterVariety (ofCoords toCoords toCoords_ofCoords suTwo_eq_re_add suTwo_apply
  self_mul_star_suTwo star_mul_self_suTwo)

variable {g : ℕ}

/-- The adjoint action is orthogonal. -/
theorem adMatrix_transpose (k : SUTwoGroup) : (adMatrix k)ᵀ = adMatrix k⁻¹ := by
  obtain ⟨h11, h10⟩ := suTwo_apply k
  ext a b
  simp only [Matrix.transpose_apply, adMatrix, LinearMap.toMatrix'_apply, adCoords,
    LinearMap.coe_mk, AddHom.coe_mk, coe_inv, star_star]
  fin_cases a <;> fin_cases b <;>
    simp [toCoords, ofCoords, Matrix.mul_apply, Fin.sum_univ_two, star_apply, h11, h10,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- Conjugation in each slot is orthogonal. -/
theorem adBlock_transpose {κ : Type*} [DecidableEq κ] (k : SUTwoGroup) :
    (adBlock (κ := κ) k)ᵀ = adBlock k⁻¹ := by
  ext ⟨i, l⟩ ⟨j, m⟩
  by_cases h : i = j
  · subst h
    simp [adBlock, ← adMatrix_transpose]
  · simp [adBlock, h, Ne.symm h]

/-- The differential of the relator commutes with conjugation. -/
theorem relatorDifferential_conjugate (k : SUTwoGroup) (x : SUTwoTuple (Fin g × Fin 2)) :
    relatorDifferential (conjugate k x) * adBlock k = adMatrix k * relatorDifferential x := by
  ext l c
  have e := congrFun (congrFun (differentialMatrix_conjugate
    (fun _ : Unit => SurfaceWord.orientableWord g) k x) ((), l)) c
  simp only [Matrix.mul_apply, relatorDifferential_eq] at e ⊢
  rw [e, Fintype.sum_prod_type]
  simp [adBlock]

/-- The commutator of two tangent vectors is twice their cross product. -/
theorem ofCoords_mul_sub (a b : Fin 3 → ℝ) :
    ofCoords a * ofCoords b - ofCoords b * ofCoords a = (2 : ℝ) • ofCoords (crossProduct a b) := by
  ext r c
  fin_cases r <;> fin_cases c <;> apply Complex.ext <;>
    simp [ofCoords, cross_apply] <;> ring

/-- Two members of `SU(2)` commute exactly when their imaginary parts are parallel. -/
theorem commute_iff_crossProduct_eq_zero (A B : SUTwoGroup) :
    Commute A B ↔ crossProduct (toCoords (A : Matrix (Fin 2) (Fin 2) ℂ))
      (toCoords (B : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  set a := toCoords (A : Matrix (Fin 2) (Fin 2) ℂ) with ha
  set b := toCoords (B : Matrix (Fin 2) (Fin 2) ℂ) with hb
  have e : (A : Matrix (Fin 2) (Fin 2) ℂ) * B - (B : Matrix (Fin 2) (Fin 2) ℂ) * A =
      (2 : ℝ) • ofCoords (crossProduct a b) := by
    rw [← ofCoords_mul_sub, suTwo_eq_re_add A, suTwo_eq_re_add B, ← ha, ← hb]
    simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul,
      mul_comm ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re]
    abel
  rw [commute_iff_eq, ← Subtype.val_inj]
  simp only [coe_mul]
  rw [← sub_eq_zero, e, smul_eq_zero_iff_right (two_ne_zero (α := ℝ))]
  exact ⟨fun h => by rw [← toCoords_ofCoords (crossProduct a b), h, map_zero],
    fun h => by rw [h, CharacterVariety.ofCoords_zero]⟩

/-- A tangent vector fixed by the action of a member is parallel to its imaginary part. -/
theorem crossProduct_eq_zero_of_fixed {k : SUTwoGroup} {r : Fin 3 → ℝ}
    (h : adMatrix k *ᵥ r = r) : crossProduct (toCoords (k : Matrix (Fin 2) (Fin 2) ℂ)) r = 0 := by
  set a := toCoords (k : Matrix (Fin 2) (Fin 2) ℂ) with ha
  rw [adMatrix, LinearMap.toMatrix'_mulVec] at h
  have h1 : (k : Matrix (Fin 2) (Fin 2) ℂ) * ofCoords r = ofCoords r * k := by
    have h0 := congrArg ofCoords h
    rw [ofCoords_adCoords] at h0
    calc (k : Matrix (Fin 2) (Fin 2) ℂ) * ofCoords r
        = k * ofCoords r * (star (k : Matrix (Fin 2) (Fin 2) ℂ) * k) := by
          rw [star_mul_self_suTwo, mul_one]
      _ = ofCoords r * k := by rw [← mul_assoc, h0]
  have e : ofCoords a * ofCoords r - ofCoords r * ofCoords a = 0 := by
    rw [← sub_eq_zero] at h1
    rw [suTwo_eq_re_add k, ← ha] at h1
    simpa [add_mul, mul_add] using h1
  rw [ofCoords_mul_sub, smul_eq_zero_iff_right (two_ne_zero (α := ℝ))] at e
  rw [← toCoords_ofCoords (crossProduct a r), e, map_zero]

/-- Only zero is fixed by the action of all members of an irreducible tuple. -/
theorem eq_zero_of_forall_fixed {ι : Type*} {u : SUTwoTuple ι} (hu : IsIrreducibleTuple u)
    {r : Fin 3 → ℝ} (h : ∀ i, adMatrix (u i) *ᵥ r = r) : r = 0 := by
  obtain ⟨i, j, hij⟩ := (isIrreducibleTuple_iff u).1 hu
  rw [commute_iff_crossProduct_eq_zero] at hij
  have hi := crossProduct_eq_zero_of_fixed (h i)
  have hj := crossProduct_eq_zero_of_fixed (h j)
  set a := toCoords (u i : Matrix (Fin 2) (Fin 2) ℂ)
  set b := toCoords (u j : Matrix (Fin 2) (Fin 2) ℂ)
  have hpar : ∀ {a : Fin 3 → ℝ}, crossProduct a r = 0 → ∀ p q, a p * r q = a q * r p :=
    fun {a} ha p q => by
      simp only [cross_apply, funext_iff, Fin.forall_fin_succ] at ha
      simp at ha
      obtain ⟨h0, h1, h2⟩ := ha
      fin_cases p <;> fin_cases q <;> simp <;> linarith
  by_contra hr
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hr
  have key : ∀ p q, r m * (a p * b q - a q * b p) = 0 := fun p q => by
    linear_combination b q * hpar hi p m - b p * hpar hi q m + a m * hpar hj q p
  refine hij (funext fun n => (mul_eq_zero.1 (?_ : r m * crossProduct a b n = 0)).resolve_left hm)
  fin_cases n <;> simp [cross_apply, key]

/-- A differentiable curve has as velocity the coordinates of its translated derivative. -/
theorem hasVelocity_of_hasTangent {c : ℝ → SUTwoGroup} {D : Matrix (Fin 2) (Fin 2) ℂ}
    (h : HasTangent c D) :
    HasVelocity c (toCoords (star (c 0 : Matrix (Fin 2) (Fin 2) ℂ) * D)) := by
  unfold HasVelocity
  convert h using 1
  rw [h.ofCoords_toCoords, ← mul_assoc, self_mul_star_suTwo, one_mul]

/-- The member velocities of a differentiable curve of tuples. -/
theorem HasTangents.hasVelocity {ι : Type*} {c : ℝ → SUTwoTuple ι} (h : HasTangents c) (i : ι) :
    HasVelocity (fun t => c t i) fun l => velocity c (i, l) := by
  choose D hD using h
  simpa [velocity_eq hD] using hasVelocity_of_hasTangent (hD i)

/-- A curve in one member has one velocity. -/
theorem HasVelocity.velocity_single {ι : Type*} {c : ℝ → SUTwoTuple ι} {i : ι} {a : Fin 3 → ℝ}
    (h : HasVelocity (fun t => c t i) a) (l : Fin 3) : velocity c (i, l) = a l := by
  rw [velocity_eq_of_forall_apply_eq (d := fun t (_ : Unit) => c t i) (j := ()) (fun _ => rfl) l]
  exact HasVelocity.velocity_apply (fun _ => h) () l

/-- The columns of the last pair of members. -/
theorem relatorDifferential_last (x : SUTwoTuple (Fin (g + 1) × Fin 2)) (k l : Fin 3) :
    relatorDifferential x k ((Fin.last g, 0), l) =
        (adMatrix (x (Fin.last g, 1)) *
          (adMatrix (x (Fin.last g, 0) * (x (Fin.last g, 1))⁻¹) -
            adMatrix (x (Fin.last g, 0)))) k l ∧
      relatorDifferential x k ((Fin.last g, 1), l) =
        (adMatrix (x (Fin.last g, 1) * x (Fin.last g, 0)) -
          adMatrix (x (Fin.last g, 1))) k l := by
  set a := x (Fin.last g, 0) with ha
  set b := x (Fin.last g, 1) with hb
  set P := relatorValue fun j => x (oldSlot j)
  have hne : ∀ (j : Fin g × Fin 2) (s : Fin 2), oldSlot j ≠ (Fin.last g, s) := fun j s h =>
    (Fin.castSucc_lt_last j.1).ne (congrArg Prod.fst h)
  have hcurve : ∀ (s : Fin 2) (v : SUTwoGroup),
      relatorValue (Function.update x (Fin.last g, s) v) =
        P * ⁅(if s = 0 then v else a), (if s = 1 then v else b)⁆ := fun s v => by
    rw [relatorValue_succ]
    simp only [Function.update_of_ne (hne _ _)]
    fin_cases s <;> simp [P, ha, hb]
  have hconst : ∀ k : SUTwoGroup, HasVelocity (fun _ : ℝ => k) 0 := hasVelocity_const
  constructor
  · have hv := (hconst P).mul ((((hasVelocity_mul_oneParameter a l).mul (hconst b)).mul
      (hasVelocity_mul_oneParameter a l).inv).mul (hconst b).inv)
    simp only [relatorDifferential, differentialMatrix, Matrix.of_apply, ← ha]
    rw [HasVelocity.velocity_single (c := fun t => fun (_ : Unit) =>
      relatorValue (Function.update x (Fin.last g, 0) (a * oneParameter l t))) (i := ()) (by
        simpa [hcurve, commutatorElement_def] using hv)]
    have hcol : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, M k l = (M *ᵥ Pi.single l 1) k := fun M => by
      rw [Matrix.mulVec_single_one]; rfl
    rw [hcol (adMatrix b * (adMatrix (a * b⁻¹) - adMatrix a)), ← Matrix.mulVec_mulVec,
      Matrix.sub_mulVec, Matrix.mulVec_sub]
    simp [oneParameter_zero, adMatrix, adCoords_mul, LinearMap.toMatrix'_mulVec, sub_eq_add_neg,
      -Matrix.mulVec_single]
  · have hv := (hconst P).mul ((((hconst a).mul (hasVelocity_mul_oneParameter b l)).mul
      (hconst a).inv).mul (hasVelocity_mul_oneParameter b l).inv)
    simp only [relatorDifferential, differentialMatrix, Matrix.of_apply, ← hb]
    rw [HasVelocity.velocity_single (c := fun t => fun (_ : Unit) =>
      relatorValue (Function.update x (Fin.last g, 1) (b * oneParameter l t))) (i := ()) (by
        simpa [hcurve, commutatorElement_def] using hv)]
    simp [oneParameter_zero, adMatrix, adCoords_mul, LinearMap.toMatrix'_apply, sub_eq_add_neg]

/-- The columns of the old members are those of the old relator, moved by the last commutator. -/
theorem relatorDifferential_oldSlot (x : SUTwoTuple (Fin (g + 1) × Fin 2)) (k : Fin 3)
    (j : Fin g × Fin 2) (l : Fin 3) :
    relatorDifferential x k (oldSlot j, l) =
      (adMatrix (⁅x (Fin.last g, 0), x (Fin.last g, 1)⁆)⁻¹ *
        relatorDifferential fun j => x (oldSlot j)) k (j, l) := by
  set y : SUTwoTuple (Fin g × Fin 2) := fun j => x (oldSlot j) with hy
  set c := ⁅x (Fin.last g, 0), x (Fin.last g, 1)⁆
  have hcurve : ∀ v, relatorValue (Function.update x (oldSlot j) v) =
      relatorValue (Function.update y j v) * c := fun v => by
    rw [relatorValue_succ]
    have hinj : Function.Injective (oldSlot (g := g)) := fun p q h =>
      Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst h)) (congrArg Prod.snd h :)
    congr 1
    · congr 1
      exact Function.update_comp_eq_of_injective x hinj j v
    · have hne : ∀ s : Fin 2, ((Fin.last g, s) : Fin (g + 1) × Fin 2) ≠ oldSlot j := fun s h =>
        (Fin.castSucc_lt_last j.1).ne' (congrArg Prod.fst h)
      simp [c, Function.update_of_ne (hne _)]
  have hv := ((hasTangents_wordMap (fun _ : Unit => SurfaceWord.orientableWord g)
    (hasTangents_update y j l)).hasVelocity ()).mul (hasVelocity_const c)
  have h1 : (fun m => velocity (fun t => wordMap (fun _ : Unit => SurfaceWord.orientableWord g)
      (Function.update y j (y j * oneParameter l t))) ((), m)) =
      fun m => relatorDifferential y m (j, l) := rfl
  rw [h1] at hv
  simp only [relatorDifferential, differentialMatrix, Matrix.of_apply, hy] at hv ⊢
  rw [HasVelocity.velocity_single (c := fun t => fun (_ : Unit) =>
    relatorValue (Function.update x (oldSlot j) (x (oldSlot j) * oneParameter l t))) (i := ()) (by
      simp only [hcurve]
      exact hv)]
  rw [Pi.add_apply, Pi.zero_apply, add_zero, ← LinearMap.toMatrix'_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, adMatrix]

/-- A covector killing the differential of the relator is fixed by every member. -/
theorem forall_fixed_of_vecMul_eq_zero : ∀ {g : ℕ} (x : SUTwoTuple (Fin g × Fin 2))
    (r : Fin 3 → ℝ), r ᵥ* relatorDifferential x = 0 → ∀ j, adMatrix (x j) *ᵥ r = r
  | 0, _, _, _, j => j.1.elim0
  | g + 1, x, r, h, j => by
    set a := x (Fin.last g, 0) with ha
    set b := x (Fin.last g, 1) with hb
    set s := adMatrix b⁻¹ *ᵥ r with hs
    have hvec : ∀ (k : SUTwoGroup) (v : Fin 3 → ℝ), v ᵥ* adMatrix k = adMatrix k⁻¹ *ᵥ v :=
      fun k v => by rw [← adMatrix_transpose, Matrix.mulVec_transpose]
    have hA : r ᵥ* (adMatrix b * (adMatrix (a * b⁻¹) - adMatrix a)) = 0 := funext fun l => by
      refine Eq.trans ?_ (congrFun h ((Fin.last g, 0), l))
      simp [Matrix.vecMul, dotProduct, (relatorDifferential_last x _ l).1, ha, hb]
    have hB : r ᵥ* (adMatrix (b * a) - adMatrix b) = 0 := funext fun l => by
      refine Eq.trans ?_ (congrFun h ((Fin.last g, 1), l))
      simp [Matrix.vecMul, dotProduct, (relatorDifferential_last x _ l).2, ha, hb]
    rw [← Matrix.vecMul_vecMul, Matrix.vecMul_sub, hvec, hvec, hvec, sub_eq_zero,
      _root_.mul_inv_rev,
      inv_inv, adMatrix_mul, ← Matrix.mulVec_mulVec, ← hs] at hA
    rw [Matrix.vecMul_sub, hvec, hvec, sub_eq_zero, _root_.mul_inv_rev, adMatrix_mul,
      ← Matrix.mulVec_mulVec, ← hs] at hB
    have hcancel : ∀ (k : SUTwoGroup) (v : Fin 3 → ℝ), adMatrix k *ᵥ (adMatrix k⁻¹ *ᵥ v) = v :=
      fun k v => by rw [Matrix.mulVec_mulVec, ← adMatrix_mul, mul_inv_cancel, adMatrix_one,
        Matrix.one_mulVec]
    rw [hB] at hA
    have hr : r = s := by rw [← hA, hs, hcancel]
    have hbr : adMatrix b *ᵥ r = r := hr ▸ hA
    have har : adMatrix a *ᵥ r = r := by
      conv_lhs => rw [hr, ← hB]
      rw [hcancel, hr]
    have hinv : ∀ {k : SUTwoGroup}, adMatrix k *ᵥ r = r → adMatrix k⁻¹ *ᵥ r = r := fun {k} hk => by
      conv_lhs => rw [← hk]
      rw [Matrix.mulVec_mulVec, ← adMatrix_mul, inv_mul_cancel, adMatrix_one, Matrix.one_mulVec]
    obtain ⟨i, t⟩ := j
    induction i using Fin.lastCases with
    | last => fin_cases t <;> assumption
    | cast i =>
      refine forall_fixed_of_vecMul_eq_zero (fun j => x (oldSlot j)) r ?_ (i, t)
      funext ⟨j, l⟩
      refine Eq.trans ?_ (congrFun h (oldSlot j, l))
      simp only [Matrix.vecMul, dotProduct, relatorDifferential_oldSlot x _ j l, ← ha, ← hb]
      have hc : r ᵥ* adMatrix ⁅a, b⁆⁻¹ = r := by
        rw [hvec, inv_inv, commutatorElement_def]
        simp only [adMatrix_mul, ← Matrix.mulVec_mulVec, hinv har, hinv hbr, har, hbr]
      exact congrFun (show r ᵥ* relatorDifferential (fun j => x (oldSlot j)) =
        r ᵥ* (adMatrix ⁅a, b⁆⁻¹ * relatorDifferential fun j => x (oldSlot j)) by
          rw [← Matrix.vecMul_vecMul, hc]) (j, l)

/-- At an irreducible tuple no covector but zero kills the differential of the relator. -/
theorem vecMul_relatorDifferential_injective {x : SUTwoTuple (Fin g × Fin 2)}
    (hx : IsIrreducibleTuple x) : Function.Injective fun r => r ᵥ* relatorDifferential x :=
  fun r s h => sub_eq_zero.1 (eq_zero_of_forall_fixed hx
    (forall_fixed_of_vecMul_eq_zero x (r - s) (by rw [Matrix.sub_vecMul]; exact sub_eq_zero.2 h)))

/-- At an irreducible tuple the Gram matrix of the differential of the relator is invertible. -/
theorem isUnit_det_relatorDifferential_gram {x : SUTwoTuple (Fin g × Fin 2)}
    (hx : IsIrreducibleTuple x) :
    IsUnit (relatorDifferential x * (relatorDifferential x)ᵀ).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro r s h
  refine vecMul_relatorDifferential_injective hx ?_
  have e : (r - s) ᵥ* relatorDifferential x = 0 := by
    rw [← dotProduct_self_eq_zero]
    nth_rw 2 [← Matrix.mulVec_transpose]
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_sub, h, sub_self,
      dotProduct_zero]
  rwa [Matrix.sub_vecMul, sub_eq_zero] at e

end Canon.CassonHeegaard

end
