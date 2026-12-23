import Canon.Other.Proofs.Lemmas.Manifold.Casson.HandlebodyMeeting
import Canon.Other.Proofs.Lemmas.Manifold.Casson.QuaternionExample
import Canon.Other.Proofs.Lemmas.Manifold.SuTwo.Sphere
import Canon.Other.Proofs.Topology.SpecialUnitaryGroup
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The maps of tuples given by automorphisms of free groups

An automorphism of a free group gives an equivariant diffeomorphism of the tuples in `SU(2)`. Its
Jacobian has everywhere the sign of the determinant of the exponent sums, as the tuples are
connected and the differential at the trivial tuple is the matrix of exponent sums.

## Main results

* `Canon.CassonHeegaard.continuous_differentialMatrix_wordMap`
* `Canon.CassonHeegaard.differentialMatrix_wordMap_one`
* `Canon.CassonHeegaard.det_differentialMatrix_mul_pos`
* `Canon.CassonHeegaard.exists_contDiff_wordMap`
-/

noncomputable section

open Matrix Function Set
open scoped ContDiff Kronecker

namespace Canon.CassonHeegaard

open CharacterVariety (ofCoords toCoords toCoords_ofCoords ofCoords_smul)

variable {ι κ μ : Type*}

/-! ### Exponent sums -/

/-- The exponent sums of the words `w`, a row for each word. -/
def exponentMatrix [DecidableEq κ] (w : ι → FreeGroup κ) : Matrix ι κ ℤ :=
  Matrix.of fun i k =>
    Multiplicative.toAdd (FreeGroup.lift (fun j => Multiplicative.ofAdd (if j = k then 1 else 0))
      (w i))

theorem exponentMatrix_apply_eq_exponentSum {g : ℕ} (w : ι → FreeGroup (Fin g)) (i : ι)
    (k : Fin g) : exponentMatrix w i k = exponentSum k (w i) :=
  rfl

/-- The exponent sums of the generators. -/
theorem exponentMatrix_of [DecidableEq κ] :
    exponentMatrix (FreeGroup.of : κ → FreeGroup κ) = 1 := by
  ext i k
  simp [exponentMatrix, Matrix.one_apply]

/-- The exponent sums of substituted words. -/
theorem exponentMatrix_lift [DecidableEq κ] [DecidableEq μ] [Fintype κ] (v : ι → FreeGroup κ)
    (w : κ → FreeGroup μ) :
    exponentMatrix (fun i => FreeGroup.lift w (v i)) = exponentMatrix v * exponentMatrix w := by
  ext i k
  simp only [exponentMatrix, Matrix.of_apply, Matrix.mul_apply]
  induction v i using FreeGroup.induction_on with
  | C1 => simp
  | of j => simp [apply_ite]
  | inv_of j h => simp only [map_inv, toAdd_inv, h, neg_mul, Finset.sum_neg_distrib]
  | mul a b ha hb => simp only [map_mul, toAdd_mul, ha, hb, add_mul, Finset.sum_add_distrib]

/-- An automorphism has invertible exponent sums. -/
theorem isUnit_det_exponentMatrix [Fintype ι] [DecidableEq ι]
    (σ : FreeGroup ι ≃* FreeGroup ι) :
    IsUnit (exponentMatrix fun i => σ (FreeGroup.of i)).det := by
  have h := exponentMatrix_lift (fun i => σ (FreeGroup.of i)) fun i => σ.symm (FreeGroup.of i)
  have e : (fun i => FreeGroup.lift (fun j => σ.symm (FreeGroup.of j)) (σ (FreeGroup.of i))) =
      FreeGroup.of := funext fun i => by
    rw [show FreeGroup.lift (fun j => σ.symm (FreeGroup.of j)) = σ.symm.toMonoidHom from
      FreeGroup.ext_hom _ _ fun j => by simp]
    simp
  rw [e, exponentMatrix_of] at h
  exact IsUnit.of_mul_eq_one _ ((Matrix.det_mul _ _).symm.trans
    (h ▸ Matrix.det_one))

/-! ### Word maps -/

/-- Substitution of words composes their maps. -/
theorem wordMap_lift (v : ι → FreeGroup κ) (w : κ → FreeGroup μ) :
    wordMap (fun i => FreeGroup.lift w (v i)) = wordMap v ∘ wordMap w := by
  funext u i
  exact DFunLike.congr_fun (FreeGroup.ext_hom
    (f := (FreeGroup.lift u).comp (FreeGroup.lift w))
    (g := FreeGroup.lift (wordMap w u)) fun j => by simp [wordMap]) (v i)

/-- The inverse automorphism gives the inverse map. -/
theorem wordMap_symm_comp (σ : FreeGroup ι ≃* FreeGroup ι) :
    wordMap (fun i => σ.symm (FreeGroup.of i)) ∘ wordMap (fun i => σ (FreeGroup.of i)) = id := by
  rw [← wordMap_lift]
  have h : FreeGroup.lift (fun i => σ (FreeGroup.of i)) = σ.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun i => by simp
  funext u i
  simp [wordMap, h]

/-- The map of an automorphism keeps irreducibility. -/
theorem isIrreducibleTuple_wordMap_iff (σ : FreeGroup ι ≃* FreeGroup ι) (u : SUTwoTuple ι) :
    IsIrreducibleTuple (wordMap (fun i => σ (FreeGroup.of i)) u) ↔ IsIrreducibleTuple u := by
  have h : FreeGroup.lift (wordMap (fun i => σ (FreeGroup.of i)) u) =
      (FreeGroup.lift u).comp σ.toMonoidHom := FreeGroup.ext_hom _ _ fun i => by simp [wordMap]
  rw [IsIrreducibleTuple, IsIrreducibleTuple, CharacterVariety.isIrreducible_iff_exists_not_commute,
    CharacterVariety.isIrreducible_iff_exists_not_commute, h]
  constructor
  · rintro ⟨x, y, hxy⟩
    exact ⟨σ x, σ y, by simpa using hxy⟩
  · rintro ⟨x, y, hxy⟩
    exact ⟨σ.symm x, σ.symm y, by simpa using hxy⟩

/-- Word maps are continuous. -/
theorem continuous_wordMap (w : ι → FreeGroup κ) : Continuous (wordMap w) :=
  continuous_pi fun i => continuous_lift_apply (w i)

/-- Word maps extend smoothly to tuples of matrices. -/
theorem exists_contDiff_wordMap [Fintype κ] [Fintype ι] (w : ι → FreeGroup κ) :
    ∃ W : (κ → Fin 2 → Fin 2 → ℂ) → ι → Fin 2 → Fin 2 → ℂ, ContDiff ℝ ∞ W ∧
      ∀ u, W (entries u) = entries (wordMap w u) := by
  have key : ∀ x : FreeGroup κ, ∃ W : (κ → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ,
      ContDiff ℝ ∞ W ∧ ∀ u, W (entries u) =
        fun r c => (FreeGroup.lift u x : Matrix (Fin 2) (Fin 2) ℂ) r c := by
    intro x
    induction x using FreeGroup.induction_on with
    | C1 =>
      exact ⟨fun _ r c => (1 : Matrix (Fin 2) (Fin 2) ℂ) r c, contDiff_const, fun u => by simp⟩
    | of k =>
      exact ⟨fun e => e k, contDiff_apply ℝ _ k, fun u => by funext r c; simp [entries]⟩
    | inv_of k h =>
      obtain ⟨W, hW, hWu⟩ := h
      refine ⟨fun e r c => star (W e c r), contDiff_pi.2 fun r => contDiff_pi.2 fun c =>
        Complex.conjCLE.contDiff.comp (contDiff_pi.1 (contDiff_pi.1 hW c) r), fun u => ?_⟩
      funext r c
      simp [hWu, coe_inv, star_apply]
    | mul a b ha hb =>
      obtain ⟨A, hA, hAu⟩ := ha
      obtain ⟨B, hB, hBu⟩ := hb
      refine ⟨fun e r c => ∑ j, A e r j * B e j c, contDiff_pi.2 fun r => contDiff_pi.2 fun c =>
        ContDiff.sum fun j _ => (contDiff_pi.1 (contDiff_pi.1 hA r) j).mul
          (contDiff_pi.1 (contDiff_pi.1 hB j) c), fun u => ?_⟩
      funext r c
      simp [hAu, hBu, Matrix.mul_apply]
  choose W hW hWu using key
  exact ⟨fun e i => W (w i) e, contDiff_pi.2 fun i => hW (w i), fun u => funext fun i => hWu _ u⟩

/-! ### The Jacobian -/

variable [DecidableEq κ]

/-- The velocity of a word along a coordinate curve depends continuously on the tuple, and is the
exponent sum times the unit at the trivial tuple. -/
theorem exists_tangent_update (x : FreeGroup κ) (k : κ) (l : Fin 3) :
    ∃ E : SUTwoTuple κ → Matrix (Fin 2) (Fin 2) ℂ, Continuous E ∧
      E 1 = ((exponentMatrix (fun _ : Unit => x) () k : ℤ) : ℝ) • suTwoUnit l ∧
      ∀ u, HasTangent
        (fun t => FreeGroup.lift (update u k (u k * oneParameter l t)) x) (E u) := by
  induction x using FreeGroup.induction_on with
  | C1 =>
    exact ⟨0, continuous_const, by simp [exponentMatrix],
      fun u => by simpa using hasTangent_const (1 : SUTwoGroup)⟩
  | of i =>
    by_cases h : i = k
    · subst h
      refine ⟨fun u => (u i : Matrix (Fin 2) (Fin 2) ℂ) * suTwoUnit l, ?_,
        by simp [exponentMatrix], fun u => ?_⟩
      · exact (continuous_subtype_val.comp (continuous_apply i)).mul continuous_const
      · simpa using (hasTangent_const (u i)).mul (hasTangent_oneParameter l)
    · exact ⟨0, continuous_const, by simp [exponentMatrix, h],
        fun u => by simpa [h] using hasTangent_const (u i)⟩
  | inv_of i hi =>
    obtain ⟨E, hE, hE1, hEt⟩ := hi
    refine ⟨fun u => star (E u), hE.star, ?_, fun u => by
      simpa only [map_inv] using (hEt u).inv⟩
    have hs : star (suTwoUnit l) = -suTwoUnit l := by
      rw [suTwoUnit_eq_ofCoords, (CharacterVariety.isSUTwoMatrix_ofCoords _).1]
    show star (E 1) = _
    rw [hE1]
    simp [exponentMatrix, apply_ite star, hs, neg_ite]
  | mul a b ha hb =>
    obtain ⟨A, hA, hA1, hAt⟩ := ha
    obtain ⟨B, hB, hB1, hBt⟩ := hb
    refine ⟨fun u => A u * (FreeGroup.lift u b : Matrix (Fin 2) (Fin 2) ℂ) +
        (FreeGroup.lift u a : Matrix (Fin 2) (Fin 2) ℂ) * B u, ?_, ?_, fun u => ?_⟩
    · exact (hA.mul (continuous_subtype_val.comp (continuous_lift_apply b))).add
        ((continuous_subtype_val.comp (continuous_lift_apply a)).mul hB)
    · have h1 : ∀ y, FreeGroup.lift (1 : SUTwoTuple κ) y = 1 := fun y =>
        DFunLike.congr_fun (FreeGroup.ext_hom (f := FreeGroup.lift (1 : SUTwoTuple κ))
          (g := 1) fun i => by simp) y
      simp [hA1, hB1, h1, exponentMatrix, add_smul]
    · simpa [oneParameter_zero] using (hAt u).mul (hBt u)

/-- The differential of a word map depends continuously on the tuple. -/
theorem continuous_differentialMatrix_wordMap (w : ι → FreeGroup κ) :
    Continuous fun u => differentialMatrix (wordMap w) u := by
  refine continuous_matrix fun r p => ?_
  choose E hE _ hEt using fun i => exists_tangent_update (w i) p.1 p.2
  have e : ∀ u, differentialMatrix (wordMap w) u r p =
      toCoords (star (FreeGroup.lift u (w r.1) : Matrix (Fin 2) (Fin 2) ℂ) * E r.1 u) r.2 :=
    fun u => (velocity_eq (c := fun t => wordMap w (update u p.1 (u p.1 * oneParameter p.2 t)))
      (fun i => hEt i u) r.1 r.2).trans (by simp [wordMap, oneParameter_zero])
  simp only [e]
  exact (continuous_apply _).comp (toCoords.continuous_of_finiteDimensional.comp
    ((continuous_subtype_val.comp (continuous_lift_apply _)).star.mul (hE _)))

/-- At the trivial tuple the differential of a word map is its matrix of exponent sums. -/
theorem differentialMatrix_wordMap_one (w : ι → FreeGroup κ) :
    differentialMatrix (wordMap w) 1 =
      ((exponentMatrix w).map (Int.cast : ℤ → ℝ)) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext ⟨i, m⟩ ⟨k, l⟩
  choose E _ hE1 hEt using fun j => exists_tangent_update (w j) k l
  refine (velocity_eq (c := fun t => wordMap w (update 1 k (1 * oneParameter l t)))
    (fun j => hEt j 1) i m).trans ?_
  have h1 : FreeGroup.lift (1 : SUTwoTuple κ) (w i) = 1 :=
    DFunLike.congr_fun (FreeGroup.ext_hom (f := FreeGroup.lift (1 : SUTwoTuple κ))
      (g := 1) fun j => by simp) (w i)
  simp [wordMap, oneParameter_zero, h1, hE1, map_smul, suTwoUnit_eq_ofCoords, toCoords_ofCoords,
    Pi.single_apply, Matrix.one_apply, exponentMatrix]

omit [DecidableEq κ] in
/-- A continuous function without zeros on a connected space keeps its sign. -/
theorem pos_of_continuous_of_ne_zero {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℝ} (hf : Continuous f) (h : ∀ x, f x ≠ 0) {a : X} (ha : 0 < f a) (x : X) :
    0 < f x := by
  by_contra! hx
  obtain ⟨y, hy⟩ := intermediate_value_univ x a hf ⟨hx, ha.le⟩
  exact h y hy

/-- The Jacobian of the map of an automorphism has the sign of its exponent sums. -/
theorem det_differentialMatrix_mul_pos [Fintype κ] (σ : FreeGroup κ ≃* FreeGroup κ)
    (u : SUTwoTuple κ) :
    0 < (differentialMatrix (wordMap fun i => σ (FreeGroup.of i)) u).det *
      ((exponentMatrix fun i => σ (FreeGroup.of i)).det : ℝ) := by
  have := simplyConnectedSpace_suTwo
  have : PreconnectedSpace (SUTwoTuple κ) := inferInstance
  refine pos_of_continuous_of_ne_zero
    (f := fun v => (differentialMatrix (wordMap fun i => σ (FreeGroup.of i)) v).det *
      ((exponentMatrix fun i => σ (FreeGroup.of i)).det : ℝ))
    ((continuous_differentialMatrix_wordMap _).matrix_det.mul continuous_const)
    (fun v => mul_ne_zero (fun h => ?_) ?_) (a := 1) ?_ u
  · have h' := congrArg Matrix.det (differentialMatrix_comp
      (fun i => σ.symm (FreeGroup.of i)) (fun i => σ (FreeGroup.of i)) v)
    have e := wordMap_symm_comp σ
    rw [comp_def] at e
    rw [e, Matrix.det_mul, h, mul_zero] at h'
    refine one_ne_zero (α := ℝ) (Eq.trans ?_ h')
    rw [← Matrix.det_one (n := κ × Fin 3)]
    congr 1
    ext r p
    have := congrFun (velocity_update v p.1 p.2) r
    simp only [differentialMatrix, Matrix.of_apply, id]
    rw [this, Matrix.one_apply, Pi.single_apply]
  · exact_mod_cast (isUnit_det_exponentMatrix σ).ne_zero
  · have hne : ((exponentMatrix fun i => σ (FreeGroup.of i)).det : ℝ) ≠ 0 := by
      exact_mod_cast (isUnit_det_exponentMatrix σ).ne_zero
    have e : ((exponentMatrix fun i => σ (FreeGroup.of i)).map (Int.cast : ℤ → ℝ)).det =
        ((exponentMatrix fun i => σ (FreeGroup.of i)).det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) _).symm
    rw [differentialMatrix_wordMap_one, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one,
      Fintype.card_fin, e, ← pow_succ]
    exact Even.pow_pos ⟨2, rfl⟩ hne

/-- Conjugation keeps the orientation of tangent vectors. -/
theorem det_adMatrix_pos (k : SUTwoGroup) : 0 < (adMatrix k).det := by
  have := simplyConnectedSpace_suTwo
  refine pos_of_continuous_of_ne_zero (Continuous.matrix_det (continuous_matrix fun i j => ?_))
    (fun x h => ?_) (a := 1) (by simp [adMatrix_one]) k
  · simp only [adMatrix, LinearMap.toMatrix'_apply, adCoords, LinearMap.coe_mk, AddHom.coe_mk]
    exact (continuous_apply i).comp (toCoords.continuous_of_finiteDimensional.comp
      ((continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.star))
  · have h' := congrArg Matrix.det (adMatrix_mul x x⁻¹)
    rw [mul_inv_cancel, adMatrix_one, Matrix.det_one, Matrix.det_mul, h, zero_mul] at h'
    exact one_ne_zero h'

end Canon.CassonHeegaard

end
