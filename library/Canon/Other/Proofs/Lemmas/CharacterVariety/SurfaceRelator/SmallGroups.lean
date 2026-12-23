import Canon.Other.Proofs.Lemmas.CharacterVariety.AbelianReduced
import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupEquiv
import Canon.Other.Proofs.Lemmas.CharacterVariety.ReducedCoordinateRing
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoGenerator
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Standard
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Jacobson.Semiprimary

/-!
# Character rings of the surface groups of non-negative Euler characteristic

The groups of the sphere, the projective plane and the torus are abelian, and the character ring
of the Klein bottle is `ℂ[x, y]` modulo `x (y² - 4)`. So all four character rings are reduced.
-/

noncomputable section

open Matrix MvPolynomial
open scoped MatrixGroups commutatorElement

namespace Canon.CharacterVariety

open Canon.SurfaceWord (orientableWord squaresWord nonorientableWord)

/-- The character ring of a finite abelian group is reduced. -/
theorem isReduced_characterRing_of_finite_comm (A : Type*) [CommGroup A] [Finite A] :
    IsReduced (characterRing A) :=
  have : IsReduced (MonoidAlgebra ℂ A) := inferInstance
  isReduced_characterRing_of_comm

/-- The character ring of a finite group in which all elements commute is reduced. -/
theorem isReduced_characterRing_of_finite_of_commute {G : Type*} [inst : Group G] [Finite G]
    (hc : ∀ a b : G, a * b = b * a) : IsReduced (characterRing G) :=
  @isReduced_characterRing_of_finite_comm G { inst with mul_comm := hc } _

/-- The group of the sphere is trivial. -/
theorem subsingleton_orientableWord_zero :
    Subsingleton (PresentedGroup {orientableWord 0}) := by
  refine ⟨fun a b => ?_⟩
  suffices h : ∀ a : PresentedGroup {orientableWord 0}, a = 1 by rw [h a, h b]
  intro a
  induction a using PresentedGroup.induction_on with
  | H x => rw [Subsingleton.elim x 1, map_one]

/-- The character ring of the group of the sphere is reduced. -/
theorem isReduced_characterRing_orientableWord_zero :
    IsReduced (characterRing (PresentedGroup {orientableWord 0})) :=
  have := subsingleton_orientableWord_zero
  isReduced_characterRing_of_finite_of_commute fun _ _ => Subsingleton.elim _ _

/-- The character ring of the group of the projective plane is reduced. -/
theorem isReduced_characterRing_squaresWord_one :
    IsReduced (characterRing (PresentedGroup {squaresWord 1})) := by
  set t : PresentedGroup {squaresWord 1} := PresentedGroup.of 0
  have ht : t * t = 1 := by
    have e : squaresWord 1 = FreeGroup.of 0 * FreeGroup.of 0 := by simp [squaresWord, pow_two]
    change PresentedGroup.mk {squaresWord 1} (FreeGroup.of 0) *
      PresentedGroup.mk {squaresWord 1} (FreeGroup.of 0) = 1
    rw [← map_mul]
    exact (congrArg _ e.symm).trans (PresentedGroup.one_of_mem rfl)
  have hall : ∀ x : PresentedGroup {squaresWord 1}, x = 1 ∨ x = t := by
    intro x
    induction x using PresentedGroup.induction_on with
    | H z =>
      induction z using FreeGroup.induction_on with
      | C1 => exact Or.inl (map_one _)
      | of i =>
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact Or.inr rfl
      | inv_of i hi => rcases hi with h | h <;> simp [map_inv, h, inv_eq_of_mul_eq_one_right ht]
      | mul a b ha hb => rcases ha with h | h <;> rcases hb with h' | h' <;> simp [h, h', ht]
  have : Finite (PresentedGroup {squaresWord 1}) :=
    Finite.of_surjective (fun b : Bool => if b then t else 1) fun x => by
      rcases hall x with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  refine isReduced_characterRing_of_finite_of_commute fun a b => ?_
  rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl <;> simp

/-- The group of the torus is `ℤ × ℤ`. -/
theorem nonempty_mulEquiv_orientableWord_one :
    Nonempty (PresentedGroup {orientableWord 1} ≃* Multiplicative (ℤ × ℤ)) := by
  let f : Fin 1 × Fin 2 → Multiplicative (ℤ × ℤ) := fun p =>
    Multiplicative.ofAdd (if p.2 = 0 then (1, 0) else (0, 1))
  let p : PresentedGroup {orientableWord 1} →* Multiplicative (ℤ × ℤ) :=
    PresentedGroup.toGroup (f := f) (by
      simp [orientableWord, commutatorElement_eq_one_iff_mul_comm, mul_comm])
  set u : PresentedGroup {orientableWord 1} := PresentedGroup.of (0, 0)
  set v : PresentedGroup {orientableWord 1} := PresentedGroup.of (0, 1)
  have huv : Commute u v := by
    have e : orientableWord 1 = ⁅FreeGroup.of ((0 : Fin 1), (0 : Fin 2)),
        FreeGroup.of ((0 : Fin 1), (1 : Fin 2))⁆ := by simp [orientableWord]
    refine commutatorElement_eq_one_iff_mul_comm.1 ?_
    change ⁅PresentedGroup.mk {orientableWord 1} (FreeGroup.of ((0 : Fin 1), (0 : Fin 2))),
      PresentedGroup.mk {orientableWord 1} (FreeGroup.of ((0 : Fin 1), (1 : Fin 2)))⁆ = 1
    rw [← map_commutatorElement]
    exact (congrArg _ e.symm).trans (PresentedGroup.one_of_mem rfl)
  let q : Multiplicative (ℤ × ℤ) →* PresentedGroup {orientableWord 1} :=
    { toFun := fun a => u ^ a.toAdd.1 * v ^ a.toAdd.2
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, _root_.zpow_add]
        exact Commute.mul_mul_mul_comm (huv.zpow_zpow b.toAdd.1 a.toAdd.2) _ _ }
  refine ⟨MonoidHom.toMulEquiv p q ?_ ?_⟩
  · ext ⟨i, b⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    fin_cases b <;> simp [p, q, f, u, v]
  · ext a <;> simp [p, q, f, u, v]

/-- The character ring of the group of the torus is reduced. -/
theorem isReduced_characterRing_orientableWord_one :
    IsReduced (characterRing (PresentedGroup {orientableWord 1})) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_orientableWord_one
  have := isReduced_characterRing_of_comm (A := Multiplicative (ℤ × ℤ))
  exact isReduced_characterRing_of_mulEquiv e.symm

/-- A polynomial is congruent to its restriction to a hyperplane `X i = a`. -/
theorem sub_aeval_update_mem_span {σ : Type*} [DecidableEq σ] (i : σ) (a : ℂ)
    (f : MvPolynomial σ ℂ) :
    f - aeval (Function.update X i (C a)) f ∈ Ideal.span {X i - C a} := by
  rw [← Ideal.Quotient.eq]
  have h : (Ideal.Quotient.mkₐ ℂ (Ideal.span {X i - C a})).comp
      (aeval (Function.update X i (C a))) = Ideal.Quotient.mkₐ ℂ _ := by
    refine MvPolynomial.algHom_ext fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [AlgHom.comp_apply, aeval_X, Function.update_self]
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      exact neg_sub (X j) (C a) ▸ neg_mem (Ideal.mem_span_singleton_self (X j - C a))
    · simp [Function.update_of_ne hj]
  exact (DFunLike.congr_fun h f).symm

/-- A polynomial vanishing on a hyperplane `X i = a` is a multiple of `X i - a`. -/
theorem dvd_of_eval_update_eq_zero {σ : Type*} [DecidableEq σ] (i : σ) (a : ℂ)
    (f : MvPolynomial σ ℂ) (h : ∀ x : σ → ℂ, x i = a → eval x f = 0) : X i - C a ∣ f := by
  have h0 : aeval (Function.update X i (C a)) f = 0 := MvPolynomial.funext fun x => by
    have hcomp : (aeval x).comp (aeval (Function.update (X : σ → MvPolynomial σ ℂ) i (C a))) =
        aeval (Function.update x i a) := by
      refine MvPolynomial.algHom_ext fun j => ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    have := DFunLike.congr_fun hcomp f
    simp only [AlgHom.comp_apply, aeval_eq_eval] at this
    rw [map_zero]
    exact this.trans (h _ (Function.update_self i a x))
  rw [← Ideal.mem_span_singleton]
  have h := sub_aeval_update_mem_span i a f
  rwa [h0, sub_zero] at h

section KleinBottle

/-- The group of the Klein bottle. -/
abbrev KleinGroup : Type := PresentedGroup {nonorientableWord 0}

/-- The two generators of the Klein bottle. -/
def kleinGen (i : Fin 2) : KleinGroup :=
  PresentedGroup.of (Sum.inr i)

theorem kleinGen_relation : kleinGen 0 * kleinGen 1 * (kleinGen 0)⁻¹ * kleinGen 1 = 1 := by
  have e : nonorientableWord 0 = FreeGroup.of (Sum.inr 0) * FreeGroup.of (Sum.inr 1) *
      (FreeGroup.of (Sum.inr 0))⁻¹ * FreeGroup.of (Sum.inr 1) := by
    simp [nonorientableWord, orientableWord]
  change PresentedGroup.mk {nonorientableWord 0} (FreeGroup.of (Sum.inr 0)) *
      PresentedGroup.mk {nonorientableWord 0} (FreeGroup.of (Sum.inr 1)) *
      (PresentedGroup.mk {nonorientableWord 0} (FreeGroup.of (Sum.inr 0)))⁻¹ *
      PresentedGroup.mk {nonorientableWord 0} (FreeGroup.of (Sum.inr 1)) = 1
  rw [← map_inv, ← map_mul, ← map_mul, ← map_mul]
  exact (congrArg _ e.symm).trans (PresentedGroup.one_of_mem rfl)

open GroupSkein GroupSkeinAlgebra in
theorem kleinGen_traces :
    traceElement KleinGroup (kleinGen 0) * traceElement KleinGroup (kleinGen 1) =
        2 * traceElement KleinGroup (kleinGen 0 * kleinGen 1) ∧
      traceElement KleinGroup (kleinGen 0) * (traceElement KleinGroup (kleinGen 1) ^ 2 - 4) =
        0 := by
  set c : KleinGroup := kleinGen 0
  set d : KleinGroup := kleinGen 1
  have hcd : c * d = d⁻¹ * c :=
    calc c * d = (c * d * c⁻¹ * d) * (d⁻¹ * c) := by group
      _ = d⁻¹ * c := by rw [kleinGen_relation, one_mul]
  have hdcd : d * (c * d) = c := by rw [hcd, mul_inv_cancel_left]
  have h1 : gen ℂ c * gen ℂ d = 2 * gen ℂ (c * d) := by
    rw [gen_mul_gen, gen_mul_comm c d⁻¹, ← hcd, two_mul]
  have h2 : gen ℂ (c * d) * gen ℂ d = 2 * gen ℂ c := by
    rw [gen_mul_gen, gen_mul_comm (c * d) d, hdcd, mul_inv_cancel_right, two_mul]
  have e1 := congrArg (toCharacterRing KleinGroup) h1
  have e2 := congrArg (toCharacterRing KleinGroup) h2
  simp only [map_mul, map_ofNat, toCharacterRing_gen] at e1 e2
  refine ⟨e1, ?_⟩
  linear_combination traceElement KleinGroup d * e1 + 2 * e2

/-- The character ring of the group of the Klein bottle is reduced. -/
theorem isReduced_characterRing_nonorientableWord_zero :
    IsReduced (characterRing KleinGroup) := by
  classical
  set tx := traceElement KleinGroup (kleinGen 0)
  set ty := traceElement KleinGroup (kleinGen 1)
  let Φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] characterRing KleinGroup := aeval ![tx, ty]
  have hclosure : Subgroup.closure ({kleinGen 0, kleinGen 1} : Set KleinGroup) = ⊤ := by
    refine top_le_iff.1 ((PresentedGroup.closure_range_of _).symm.trans_le
      (Subgroup.closure_mono ?_))
    rintro _ ⟨(⟨i, -⟩ | i), rfl⟩
    · exact i.elim0
    · fin_cases i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
  have hsurj : Function.Surjective Φ := by
    rw [← AlgHom.range_eq_top, ← top_le_iff, ← adjoin_range_traceElement]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨g, rfl⟩
    have hz : (2 : ℂ)⁻¹ • (tx * ty) = traceElement KleinGroup (kleinGen 0 * kleinGen 1) := by
      rw [kleinGen_traces.1, show (2 : characterRing KleinGroup) = algebraMap ℂ _ 2
        from (map_ofNat _ 2).symm,
        ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have hmem := trace_mem_of_two_generators hclosure (universalRepresentation KleinGroup)
      (T := (((characterRing KleinGroup).val.comp Φ).range).toSubring)
      ⟨X 0, by simp [Φ, tx]; rfl⟩ ⟨X 1, by simp [Φ, ty]; rfl⟩
      ⟨(2 : ℂ)⁻¹ • (X 0 * X 1), by
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, map_smul, map_mul,
          Φ, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← map_mul, ← map_smul, hz, ← map_mul (universalRepresentation KleinGroup)]
        rfl⟩ g
    obtain ⟨f, hf⟩ := hmem
    exact ⟨f, Subtype.ext hf⟩
  refine ⟨fun φ hφ => ?_⟩
  obtain ⟨f, rfl⟩ := hsurj φ
  have hvanish : ∀ ρ : KleinGroup →* SL(2, ℂ),
      eval ![(ρ (kleinGen 0)).1.trace, (ρ (kleinGen 1)).1.trace] f = 0 := by
    intro ρ
    have hcomp : (characterPoint ρ).comp Φ =
        aeval ![(ρ (kleinGen 0)).1.trace, (ρ (kleinGen 1)).1.trace] := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i <;> simp [Φ, tx, ty, characterPoint, traceElement, evalRepresentation_trace]
    rw [← aeval_eq_eval, ← hcomp]
    exact (hφ.map (characterPoint ρ)).eq_zero
  have hrep : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det = 1) (hB : B.det = 1),
      A * B * A.adjugate * B = 1 → eval ![A.trace, B.trace] f = 0 := by
    intro A₀ B₀ hA hB h
    let A : SL(2, ℂ) := ⟨A₀, hA⟩
    let B : SL(2, ℂ) := ⟨B₀, hB⟩
    have hAB : A * B * A⁻¹ * B = 1 := Subtype.ext h
    have := hvanish (PresentedGroup.toGroup (f := Sum.elim (fun _ => 1) ![A, B]) (by
      simpa [nonorientableWord, orientableWord] using hAB))
    simpa [kleinGen, A, B] using this
  have hx0 : X (0 : Fin 2) - C (0 : ℂ) ∣ f := dvd_of_eval_update_eq_zero 0 0 f fun x hx => by
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq ((x 1 / 2) ^ 2 - 1) (n := 2) two_pos
    have hB : (!![x 1 / 2 + l, 0; 0, x 1 / 2 - l] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
      rw [Matrix.det_fin_two_of]; linear_combination -hl
    have := hrep !![0, 1; -1, 0] _ (by simp) hB (by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.adjugate_fin_two, Matrix.mul_apply] <;> linear_combination -hl)
    have hxe : x = ![(!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ).trace,
        (!![x 1 / 2 + l, 0; 0, x 1 / 2 - l] : Matrix (Fin 2) (Fin 2) ℂ).trace] := by
      funext i
      fin_cases i <;> simp [hx, Matrix.trace_fin_two]
    rwa [hxe]
  obtain ⟨g, rfl⟩ := hx0
  have hside : ∀ ε : ℂ, ε = 1 ∨ ε = -1 → ∀ x : Fin 2 → ℂ, x 1 = 2 * ε → eval x g = 0 := by
    intro ε hε
    have hg : X (0 : Fin 2) * aeval (Function.update X 1 (C (2 * ε))) g =
        (0 : MvPolynomial (Fin 2) ℂ) := MvPolynomial.funext fun x => by
      have hA : (!![x 0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by simp
      have hB : (ε • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := by
        rcases hε with rfl | rfl <;> simp [Matrix.det_fin_two]
      have := hrep _ _ hA hB (by
        rcases hε with rfl | rfl <;> ext a b <;> fin_cases a <;> fin_cases b <;>
          simp [Matrix.adjugate_fin_two, Matrix.mul_apply])
      simp only [map_mul, map_zero, eval_X, sub_zero, Matrix.cons_val_zero] at this
      have hcomp : (aeval x).comp
          (aeval (Function.update (X : Fin 2 → MvPolynomial (Fin 2) ℂ) 1 (C (2 * ε)))) =
            aeval ![x 0, 2 * ε] := by
        refine MvPolynomial.algHom_ext fun j => ?_
        fin_cases j <;> simp
      have he := DFunLike.congr_fun hcomp g
      simp only [AlgHom.comp_apply, aeval_eq_eval] at he
      rw [map_mul, map_zero, eval_X]
      refine (congrArg (x 0 * ·) he).trans ?_
      convert this using 4
      · simp [Matrix.trace_fin_two]
      · rcases hε with rfl | rfl <;> simp [Matrix.trace_fin_two]
    intro x hx
    have h0 := (mul_eq_zero.1 hg).resolve_left (X_ne_zero 0)
    have hxx := sub_aeval_update_mem_span 1 (2 * ε) g
    rw [h0, sub_zero, Ideal.mem_span_singleton] at hxx
    obtain ⟨k, rfl⟩ := hxx
    simp [hx]
  obtain ⟨g₁, rfl⟩ := dvd_of_eval_update_eq_zero 1 2 g fun x hx =>
    hside 1 (Or.inl rfl) x (by simpa using hx)
  obtain ⟨g₂, rfl⟩ := dvd_of_eval_update_eq_zero 1 (-2) g₁ fun x hx => by
    have := hside (-1) (Or.inr rfl) x (by simp [hx])
    simpa [hx, show (-2 : ℂ) - 2 ≠ 0 by norm_num] using this
  simp only [map_mul, map_sub, map_zero, sub_zero, Φ, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_neg, map_ofNat]
  linear_combination (aeval ![tx, ty] g₂) * kleinGen_traces.2

end KleinBottle

end Canon.CharacterVariety
