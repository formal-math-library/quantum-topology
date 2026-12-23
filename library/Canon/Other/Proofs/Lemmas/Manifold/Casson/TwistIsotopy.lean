import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Slice
import Canon.Other.Proofs.Lemmas.Manifold.Casson.QuaternionExample
import Canon.Other.Proofs.Topology.SpecialUnitaryGroup
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# An isotopy of the representations of a surface of genus two by twisting

Where the commutator `C` of the first two generators is away from `1`, the last two are conjugated
by an element of the circle through `C`, at a speed that depends on the trace of `C` alone. This
keeps the relation, commutes with conjugation, and is supported away from the tuples with `C = 1`.

## Main results

* `Canon.CassonHeegaard.TwistIsotopy.isEquivariantIsotopy`
* `Canon.CassonHeegaard.TwistIsotopy.not_exists_conjugate`: it moves a class.
-/

noncomputable section

open Matrix Complex
open scoped ContDiff

namespace Canon.CassonHeegaard.TwistIsotopy

open CharacterVariety (suTwo_apply star_mul_self_suTwo self_mul_star_suTwo)

/-- The square of the length of `1 + s (C - C⋆) / 2`, for a matrix of the form of `SU(2)`. -/
def twistNormSq (s : ℝ) (C : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := 1 + s ^ 2 *
    ((C 0 0).im ^ 2 + normSq (C 0 1))

theorem twistNormSq_pos (s : ℝ) (C : Matrix (Fin 2) (Fin 2) ℂ) : 0 < twistNormSq s C := by
  have := normSq_nonneg (C 0 1)
  unfold twistNormSq
  positivity

/-- The matrix `1 + s (C - C⋆) / 2`, from the first row of `C`. -/
def twistMatrix (s : ℝ) (C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 + I * (s * (C 0 0).im : ℝ), s * C 0 1; -(s * star (C 0 1)), 1 - I * (s * (C 0 0).im : ℝ)]

theorem twistMatrix_mul_star (s : ℝ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    twistMatrix s C * star (twistMatrix s C) = (twistNormSq s C : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext r c
  fin_cases r <;> fin_cases c <;> apply Complex.ext <;>
    simp [twistMatrix, twistNormSq, Matrix.mul_apply, Fin.sum_univ_two, star_apply,
      normSq_apply, sq] <;>
    ring

theorem twistMatrix_neg (s : ℝ) (C : Matrix (Fin 2) (Fin 2) ℂ) : twistMatrix (-s) C = star
    (twistMatrix s C) := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [twistMatrix, star_apply]

theorem twistNormSq_neg (s : ℝ) (C : Matrix (Fin 2) (Fin 2) ℂ) : twistNormSq (-s) C = twistNormSq
    s C := by
  simp [twistNormSq]

theorem twistMatrix_eq (s : ℝ) (C : SUTwoGroup) :
    twistMatrix s C = 1 + (s / 2 : ℂ) • ((C : Matrix (Fin 2) (Fin 2) ℂ) - star
        (C : Matrix (Fin 2) (Fin 2) ℂ)) := by
  obtain ⟨h11, h10⟩ := suTwo_apply C
  ext r c
  fin_cases r <;> fin_cases c <;> apply Complex.ext <;>
    simp [twistMatrix, h11, h10, star_apply] <;> ring

/-- The unit element `(1 + s (C - C⋆) / 2) / ‖1 + s (C - C⋆) / 2‖`. -/
def twist (s : ℝ) (C : SUTwoGroup) : SUTwoGroup :=
  ofRow (((√(twistNormSq s C))⁻¹ : ℝ) * twistMatrix s C 0 0)
    (((√(twistNormSq s C))⁻¹ : ℝ) * twistMatrix s C 0 1) (by
      have h := congrFun (congrFun (twistMatrix_mul_star s C) 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply, -Complex.star_def] at h
      have h2 : ((√(twistNormSq s C))⁻¹ : ℝ) * (√(twistNormSq s C))⁻¹ * twistNormSq s C = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (twistNormSq_pos s C).le,
          inv_mul_cancel₀ (twistNormSq_pos s C).ne']
      have h3 := congrArg (fun r : ℝ => (r : ℂ)) h2
      simp only [Complex.ofReal_mul, Complex.ofReal_one] at h3
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal] at h ⊢
      linear_combination
        (((√(twistNormSq s C))⁻¹ : ℝ) : ℂ) * (((√(twistNormSq s C))⁻¹ : ℝ) : ℂ) * h + h3)

theorem coe_twist (s : ℝ) (C : SUTwoGroup) :
    (twist s C : Matrix (Fin 2) (Fin 2) ℂ) = (((√(twistNormSq s C))⁻¹ : ℝ) : ℂ) • twistMatrix s C
        := by
  ext r c
  fin_cases r <;> fin_cases c <;> apply Complex.ext <;>
    simp [twist, ofRow, twistMatrix]

theorem twist_zero (C : SUTwoGroup) : twist 0 C = 1 := by
  refine Subtype.ext ?_
  simp [coe_twist, twistMatrix_eq, twistNormSq]

theorem twist_neg (s : ℝ) (C : SUTwoGroup) : twist (-s) C = (twist s C)⁻¹ := by
  refine Subtype.ext ?_
  rw [coe_inv, coe_twist, coe_twist, twistMatrix_neg, twistNormSq_neg, star_smul,
    Complex.star_def, Complex.conj_ofReal]

theorem commute_twist (s : ℝ) (C : SUTwoGroup) : Commute (twist s C) C := by
  refine Subtype.ext ?_
  have h : Commute ((twist s C : Matrix (Fin 2) (Fin 2) ℂ)) (C : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [coe_twist, twistMatrix_eq]
    refine Commute.smul_left ((Commute.one_left _).add_left (Commute.smul_left ?_ _)) _
    refine (Commute.refl _).sub_left ?_
    rw [commute_iff_eq, star_mul_self_suTwo, self_mul_star_suTwo]
  simpa only [coe_mul] using h.eq

theorem twistNormSq_conj (s : ℝ) (C k : SUTwoGroup) :
    twistMatrix s (k * C * k⁻¹ : SUTwoGroup) = k * twistMatrix s C * star
        (k : Matrix (Fin 2) (Fin 2) ℂ) ∧
      twistNormSq s (k * C * k⁻¹ : SUTwoGroup) = twistNormSq s C := by
  have e : twistMatrix s (k * C * k⁻¹ : SUTwoGroup) = k * twistMatrix s C * star
      (k : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [twistMatrix_eq, twistMatrix_eq]
    simp only [coe_mul, coe_inv, star_mul, star_star, mul_add, add_mul, mul_one,
      self_mul_star_suTwo, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_assoc]
  refine ⟨e, ?_⟩
  have h := twistMatrix_mul_star s (k * C * k⁻¹ : SUTwoGroup)
  rw [e, star_mul, star_mul, star_star] at h
  have h' : (k : Matrix (Fin 2) (Fin 2) ℂ) * (twistMatrix s C * star (twistMatrix s C)) * star
      (k : Matrix (Fin 2) (Fin 2) ℂ) =
      (twistNormSq s (k * C * k⁻¹ : SUTwoGroup) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← h]
    simp only [mul_assoc]
    rw [← mul_assoc (star (k : Matrix (Fin 2) (Fin 2) ℂ)) (k : Matrix (Fin 2) (Fin 2) ℂ),
        star_mul_self_suTwo, one_mul]
  rw [twistMatrix_mul_star, Matrix.mul_smul, Matrix.smul_mul, mul_one, self_mul_star_suTwo] at h'
  have := congrFun (congrFun h' 0) 0
  simp at this
  exact this.symm

theorem twist_conj (s : ℝ) (C k : SUTwoGroup) :
    twist s (k * C * k⁻¹) = k * twist s C * k⁻¹ := by
  refine Subtype.ext ?_
  rw [coe_twist, (twistNormSq_conj s C k).1, (twistNormSq_conj s C k).2]
  simp only [coe_mul, coe_inv, coe_twist, Matrix.mul_smul, Matrix.smul_mul]

/-- The commutator of the first two members of a tuple. -/
def firstCommutator (x : SUTwoTuple (Fin 2 × Fin 2)) : SUTwoGroup :=
  x (0, 0) * x (0, 1) * (x (0, 0))⁻¹ * (x (0, 1))⁻¹

theorem firstCommutator_conjugate (k : SUTwoGroup) (x : SUTwoTuple (Fin 2 × Fin 2)) :
    firstCommutator (conjugate k x) = k * firstCommutator x * k⁻¹ := by
  simp only [firstCommutator, conjugate]
  group

theorem relatorValue_two (x : SUTwoTuple (Fin 2 × Fin 2)) :
    relatorValue x =
      firstCommutator x * (x (1, 0) * x (1, 1) * (x (1, 0))⁻¹ * (x (1, 1))⁻¹) := by
  simp [relatorValue, SurfaceWord.orientableWord, firstCommutator, commutatorElement_def]

/-- The speed of the twist, zero where the trace exceeds `1`. -/
def speed (C : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := Real.smoothTransition (1 - C.trace.re)

theorem speed_one : speed 1 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by norm_num [Matrix.trace_one])

/-- Conjugation of the last two members by the twist along the first commutator. -/
def isotopy (t : ℝ) (x : SUTwoTuple (Fin 2 × Fin 2)) : SUTwoTuple (Fin 2 × Fin 2) := fun j =>
  if j.1 = 0 then x j else
    twist (t * speed (firstCommutator x)) (firstCommutator x) * x j *
      (twist (t * speed (firstCommutator x)) (firstCommutator x))⁻¹

theorem firstCommutator_isotopy (t : ℝ) (x : SUTwoTuple (Fin 2 × Fin 2)) :
    firstCommutator (isotopy t x) = firstCommutator x := by
  simp [firstCommutator, isotopy]

theorem isotopy_neg (t : ℝ) (x : SUTwoTuple (Fin 2 × Fin 2)) : isotopy (-t) (isotopy t x) = x := by
  funext j
  rw [isotopy]
  split_ifs with h
  · simp [isotopy, h]
  · rw [firstCommutator_isotopy, isotopy, if_neg h, neg_mul, twist_neg]
    group

theorem isotopy_of_speed_eq_zero (t : ℝ) {x : SUTwoTuple (Fin 2 × Fin 2)}
    (h : speed (firstCommutator x : Matrix (Fin 2) (Fin 2) ℂ) = 0) : isotopy t x = x := by
  funext j
  simp [isotopy, h, twist_zero]

theorem not_commute_of_ne_one {x : SUTwoTuple (Fin 2 × Fin 2)} (h : firstCommutator x ≠ 1) :
    ¬ Commute (x (0, 0)) (x (0, 1)) := fun hc => h (by
  rw [firstCommutator, hc.eq]
  group)

theorem mapsTo_isotopy (t : ℝ) :
    Set.MapsTo (isotopy t) (surfaceRepresentations 2) (surfaceRepresentations 2) := by
  rintro x ⟨hrel, hirr⟩
  refine ⟨?_, ?_⟩
  · rw [relatorValue_two, firstCommutator_isotopy]
    rw [relatorValue_two] at hrel
    have hc := (commute_twist (t * speed (firstCommutator x : Matrix (Fin 2) (Fin 2) ℂ))
        (firstCommutator x)).inv_right
    have hk : ∀ k a b : SUTwoGroup,
        k * a * k⁻¹ * (k * b * k⁻¹) * (k * a * k⁻¹)⁻¹ * (k * b * k⁻¹)⁻¹ =
          k * (a * b * a⁻¹ * b⁻¹) * k⁻¹ := fun k a b => by group
    simp only [isotopy, show ((1 : Fin 2) = 0) = False from eq_false (by decide), if_false]
    rw [hk, eq_inv_of_mul_eq_one_right hrel, hc.eq, mul_inv_cancel_right, mul_inv_cancel]
  · by_cases h : speed (firstCommutator x : Matrix (Fin 2) (Fin 2) ℂ) = 0
    · rwa [isotopy_of_speed_eq_zero t h]
    · refine (isIrreducibleTuple_iff _).2 ⟨(0, 0), (0, 1), ?_⟩
      simp only [isotopy, if_pos]
      refine not_commute_of_ne_one fun e => h ?_
      rw [e, OneMemClass.coe_one, speed_one]

theorem bijOn_isotopy (t : ℝ) :
    Set.BijOn (isotopy t) (surfaceRepresentations 2) (surfaceRepresentations 2) :=
  ⟨mapsTo_isotopy t, (Function.LeftInverse.injective (isotopy_neg t)).injOn,
    fun x hx => ⟨isotopy (-t) x, mapsTo_isotopy (-t) hx, by simpa using isotopy_neg (-t) x⟩⟩

/-- The formula of the isotopy on tuples of matrices. -/
def extension (t : ℝ) (E : Fin 2 × Fin 2 → Fin 2 → Fin 2 → ℂ) :
    Fin 2 × Fin 2 → Fin 2 → Fin 2 → ℂ := fun j r c =>
  let C : Matrix (Fin 2) (Fin 2) ℂ := of (E (0, 0)) * of (E (0, 1)) * star (of (E (0, 0))) * star
      (of (E (0, 1)))
  if j.1 = 0 then E j r c else
    ((twistNormSq (t * speed C) C)⁻¹ : ℝ) *
      (twistMatrix (t * speed C) C * of (E j) * star (twistMatrix (t * speed C) C)) r c

theorem extension_entries (t : ℝ) (x : SUTwoTuple (Fin 2 × Fin 2)) :
    extension t (entries x) = entries (isotopy t x) := by
  funext j r c
  have hC : of (entries x (0, 0)) * of (entries x (0, 1)) * star (of (entries x (0, 0))) *
      star (of (entries x (0, 1))) = (firstCommutator x : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [firstCommutator, coe_mul, coe_inv]
    rfl
  simp only [extension, hC]
  split_ifs with h
  · simp [entries, isotopy, h]
  · have hp := twistNormSq_pos (t * speed (firstCommutator x : Matrix (Fin 2) (Fin 2) ℂ))
      (firstCommutator x)
    simp only [entries, isotopy, if_neg h, coe_mul, coe_inv, coe_twist, star_smul,
      Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hp.le]
    rfl

/-- Products of smooth families of matrices are smooth. -/
theorem contDiff_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ r c, ContDiff ℝ ∞ fun z => A z r c) (hB : ∀ r c, ContDiff ℝ ∞ fun z => B z r c)
    (r c : Fin 2) : ContDiff ℝ ∞ fun z => (A z * B z) r c := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun l _ => (hA r l).mul (hB l c)

/-- Adjoints of smooth families of matrices are smooth. -/
theorem contDiff_star_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ r c, ContDiff ℝ ∞ fun z => A z r c) (r c : Fin 2) :
    ContDiff ℝ ∞ fun z => star (A z) r c :=
  conjCLE.contDiff.comp (hA c r)

theorem contDiff_extension : ContDiff ℝ ∞ (Function.uncurry extension) := by
  have hE : ∀ j r c, ContDiff ℝ ∞ fun z : ℝ × (Fin 2 × Fin 2 → Fin 2 → Fin 2 → ℂ) =>
      of (z.2 j) r c := fun j r c =>
    contDiff_apply ℝ ℂ c |>.comp ((contDiff_apply ℝ _ r).comp ((contDiff_apply ℝ _ j).comp
      contDiff_snd))
  set C := fun z : ℝ × (Fin 2 × Fin 2 → Fin 2 → Fin 2 → ℂ) =>
    of (z.2 (0, 0)) * of (z.2 (0, 1)) * star (of (z.2 (0, 0))) * star (of (z.2 (0, 1))) with hCdef
  have hC : ∀ r c, ContDiff ℝ ∞ fun z => C z r c := contDiff_mul_apply (contDiff_mul_apply
    (contDiff_mul_apply (hE _) (hE _)) (contDiff_star_apply (hE _))) (contDiff_star_apply (hE _))
  have hs : ContDiff ℝ ∞ fun z => z.1 * speed (C z) := by
    refine contDiff_fst.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub ?_))
    simp only [Matrix.trace_fin_two]
    exact reCLM.contDiff.comp ((hC 0 0).add (hC 1 1))
  have hN : ContDiff ℝ ∞ fun z => twistNormSq (z.1 * speed (C z)) (C z) := by
    unfold twistNormSq
    simp only [normSq_apply]
    exact contDiff_const.add ((hs.pow 2).mul (((imCLM.contDiff.comp (hC 0 0)).pow 2).add
      (((reCLM.contDiff.comp (hC 0 1)).mul (reCLM.contDiff.comp (hC 0 1))).add
        ((imCLM.contDiff.comp (hC 0 1)).mul (imCLM.contDiff.comp (hC 0 1))))))
  have hi : ContDiff ℝ ∞ fun z => I * ((z.1 * speed (C z) * (C z 0 0).im : ℝ) : ℂ) :=
    contDiff_const.mul (ofRealCLM.contDiff.comp (hs.mul (imCLM.contDiff.comp (hC 0 0))))
  have hM : ∀ r c, ContDiff ℝ ∞ fun z => twistMatrix (z.1 * speed (C z)) (C z) r c := by
    intro r c
    fin_cases r <;> fin_cases c <;> simp only [twistMatrix, of_apply, cons_val', cons_val_zero,
      cons_val_one, Fin.zero_eta, Fin.mk_one, cons_val_fin_one]
    · exact contDiff_const.add hi
    · exact (ofRealCLM.contDiff.comp hs).mul (hC 0 1)
    · exact ((ofRealCLM.contDiff.comp hs).mul (conjCLE.contDiff.comp (hC 0 1))).neg
    · exact contDiff_const.sub hi
  refine contDiff_pi.2 fun j => contDiff_pi.2 fun r => contDiff_pi.2 fun c => ?_
  simp only [Function.uncurry_def, extension]
  by_cases h : j.1 = 0
  · simp only [if_pos h]
    exact hE j r c
  · simp only [if_neg h]
    exact (ofRealCLM.contDiff.comp (hN.inv fun z => (twistNormSq_pos _ _).ne')).mul
      (contDiff_mul_apply (contDiff_mul_apply hM (hE j)) (contDiff_star_apply hM) r c)

/-- The twist is an equivariant isotopy. -/
theorem isEquivariantIsotopy : IsEquivariantIsotopy (g := 2) isotopy where
  smooth := ⟨extension, fun t => extension (-t), contDiff_extension,
    contDiff_extension.comp ((contDiff_fst.neg).prodMk contDiff_snd), fun t x _ =>
      ⟨extension_entries t x, by simp only [extension_entries, isotopy_neg]⟩⟩
  bijOn := bijOn_isotopy
  zero := fun x _ => by
    funext j
    simp [isotopy, twist_zero]
  compactSupport := by
    refine ⟨{x | relatorValue x = 1 ∧ (firstCommutator x : Matrix (Fin 2) (Fin 2) ℂ).trace.re ≤
        1}, fun x hx => ⟨hx.1,
      (isIrreducibleTuple_iff _).2 ⟨_, _, not_commute_of_ne_one fun e => ?_⟩⟩, ?_, ?_⟩
    · have := hx.2
      rw [e] at this
      norm_num [Matrix.trace_one] at this
    · have := CharacterVariety.compactSpace_suTwo
      have hc : Continuous firstCommutator := by
        unfold firstCommutator
        fun_prop
      have hc2 : Continuous fun x : SUTwoTuple (Fin 2 × Fin 2) => relatorValue x := by
        simp only [relatorValue_two]
        fun_prop
      have hc3 : Continuous fun x : SUTwoTuple (Fin 2 × Fin 2) =>
          (firstCommutator x : Matrix (Fin 2) (Fin 2) ℂ).trace.re := by
        fun_prop
      exact ((isClosed_eq hc2 continuous_const).inter (isClosed_le hc3 continuous_const)).isCompact
    · intro t x hx hxC
      refine isotopy_of_speed_eq_zero t (Real.smoothTransition.zero_of_nonpos ?_)
      by_contra h
      exact hxC ⟨hx.1, by linarith⟩
  map_conjugate := fun t x _ k => by
    funext j
    have hs : speed ((k * firstCommutator x * k⁻¹ : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) =
        speed (firstCommutator x : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [speed, coe_mul, coe_mul, coe_inv, Matrix.trace_mul_cycle, star_mul_self_suTwo, one_mul]
      rfl
    simp only [isotopy, conjugate, firstCommutator_conjugate, hs, twist_conj]
    split_ifs with h
    · rfl
    · group

open QuaternionExample (unit coe_unit)

/-- The square root `(1 + i) / √2` of the quaternion unit `i`. -/
def quarterTurn : SUTwoGroup := oneParameter 0 (Real.pi / 4)

theorem sqrt_two_inv : (√2 : ℝ)⁻¹ = √2 / 2 := by
  field_simp
  simp

theorem coe_quarterTurn :
    (quarterTurn : Matrix (Fin 2) (Fin 2) ℂ) = ((√2 / 2 : ℝ) : ℂ) • !![1 + I, 0; 0, 1 - I] := by
  ext r c
  fin_cases r <;> fin_cases c <;> apply Complex.ext <;>
    simp [quarterTurn, oneParameter, suTwoUnit, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- A tuple of the surface group that the twist moves out of its class. -/
def movedPoint : SUTwoTuple (Fin 2 × Fin 2) := fun j =>
  if j.1 = j.2 then quarterTurn else unit 1

theorem sqrt_two_half_mul_self : ((√2 / 2 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, show √2 / 2 * (√2 / 2) = (1 / 2 : ℝ) by
    rw [div_mul_div_comm, Real.mul_self_sqrt zero_le_two]; norm_num]
  push_cast
  rfl

theorem conj_quarterTurn_one : quarterTurn * unit 1 * quarterTurn⁻¹ = unit 2 := by
  refine Subtype.ext ?_
  simp only [coe_mul, coe_inv, coe_quarterTurn, coe_unit, star_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sqrt_two_half_mul_self]
  ext r c
  fin_cases r <;> fin_cases c <;> apply Complex.ext <;>
    simp [suTwoUnit, Fin.sum_univ_two, star_apply, Matrix.vecMul, dotProduct] <;>
    norm_num

theorem firstCommutator_movedPoint : firstCommutator movedPoint = unit 0 := by
  have h : firstCommutator movedPoint = quarterTurn * unit 1 * quarterTurn⁻¹ * (unit 1)⁻¹ := by
    simp [firstCommutator, movedPoint]
  rw [h, conj_quarterTurn_one]
  refine Subtype.ext ?_
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [suTwoUnit, coe_inv, Fin.sum_univ_two, star_apply, Matrix.vecMul, dotProduct]

theorem movedPoint_mem : movedPoint ∈ surfaceRepresentations 2 := by
  refine ⟨?_, (isIrreducibleTuple_iff _).2 ⟨_, _, not_commute_of_ne_one fun e => ?_⟩⟩
  · simp [relatorValue_two, firstCommutator, movedPoint]
    group
  · rw [firstCommutator_movedPoint] at e
    have := congrFun (congrFun (congrArg Subtype.val e) 0) 0
    simp [suTwoUnit, Complex.ext_iff] at this

theorem isotopy_one_movedPoint (j : Fin 2 × Fin 2) :
    isotopy 1 movedPoint j =
      if j.1 = 0 then movedPoint j else quarterTurn * movedPoint j * quarterTurn⁻¹ := by
  have hs : speed (unit 0 : SUTwoGroup) = 1 :=
    Real.smoothTransition.one_of_one_le (by simp [suTwoUnit, Matrix.trace_fin_two])
  have ht : twist 1 (unit 0) = quarterTurn := by
    refine Subtype.ext ?_
    rw [coe_twist, coe_quarterTurn, coe_unit,
      show twistNormSq 1 (suTwoUnit 0) = 2 by simp [twistNormSq, suTwoUnit]; norm_num, sqrt_two_inv]
    simp [twistMatrix, suTwoUnit]
  simp only [isotopy, firstCommutator_movedPoint, one_mul, hs, ht]

/-- The twist moves the class of `movedPoint`. -/
theorem not_exists_conjugate : ¬ ∃ k, conjugate k movedPoint = isotopy 1 movedPoint := by
  rintro ⟨k, hk⟩
  have h := congrArg₂ (fun a b : SUTwoGroup => ((a * b : SUTwoGroup) : Matrix (Fin 2) (Fin 2)
      ℂ).trace)
    (congrFun hk (0, 1)) (congrFun hk (1, 0))
  simp only [isotopy_one_movedPoint, conjugate, movedPoint, Fin.reduceEq, if_false, if_true,
    conj_quarterTurn_one, conj_mul, coe_mul, coe_inv, Matrix.trace_mul_cycle,
    star_mul_self_suTwo, one_mul, coe_unit] at h
  simp [suTwoUnit, Matrix.trace_fin_two] at h

end Canon.CassonHeegaard.TwistIsotopy
