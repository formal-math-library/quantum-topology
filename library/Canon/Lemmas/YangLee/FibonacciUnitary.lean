/-
The Fibonacci category is a unitary ribbon category.
-/
import Canon.Lemmas.FusionMat.Dagger
import Canon.Lemmas.FusionMat.FibonacciModular
import Canon.Lemmas.FusionMat.PositiveDagger
import Canon.Lemmas.TensorCat.UnitaryRibbonSum
import Canon.Lemmas.YangLee.Dagger
import Canon.YangLee.Category

/-!
# The unitary ribbon structure of the Fibonacci category

* `FSymbol.Fibonacci.Fib.isUnitaryRibbon_complex`: with the conjugate transpose the complex
  Fibonacci category is a unitary ribbon category for its twist `θ_τ = e^{4πi/5}`.
* `YangLee.FibonacciConjugate.isUnitaryRibbon_id`: the same for the conjugate by `σ = id`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat
open scoped ComplexOrder

namespace FSymbol.Fibonacci.Fib

attribute [local instance] FusionMat.Obj.fintype

/-- The positive square root of the dimension of a label. -/
def rootDimOf (s : Fin 2) : ℝ :=
  if s = 1 then (Real.sqrt (2 * Real.cos (Real.pi / 5) - 1))⁻¹ else 1

/-- The square of the root of the dimension is the dimension. -/
theorem rootDimOf_sq (s : Fin 2) :
    (rootDimOf s : ℂ) * (rootDimOf s : ℂ) = if s = 1 then complexDatum.a⁻¹ else 1 := by
  unfold rootDimOf
  split_ifs with h
  · have h1 : complexDatum.b * complexDatum.b = complexDatum.a := complexDatum.b_mul_self
    rw [Complex.ofReal_inv, ← mul_inv]
    exact congrArg Inv.inv h1
  · simp

/-- The adjoint of a basis vector of a channel is the dual basis vector. -/
theorem adjoint_vec (s t u : Fin 2) :
    FusionMat.adjoint (FusionMat.vec (k := ℂ) fusion s t u) = FusionMat.covec fusion s t u := by
  apply FusionMat.hom_ext
  intro p i
  obtain ⟨a, b, c, rfl⟩ := FusionMat.exists_tidx fusion p
  rw [FusionMat.adjoint_val, FusionMat.vec_val, FusionMat.covec_val]
  split_ifs <;> simp

/-- The braiding followed by a dual basis vector is a multiple of a dual basis vector. -/
theorem braidHom_covec (R : Fin 2 → Fin 2 → Fin 2 → ℂ) (s t u : Fin 2) :
    FusionMat.braidHom symmFusion R (FusionMat.unitObj s) (FusionMat.unitObj t) ≫
        FusionMat.covec fusion t s u = R s t u • FusionMat.covec fusion s t u := by
  apply FusionMat.hom_ext
  intro p i
  obtain ⟨a, b, c, rfl⟩ := FusionMat.exists_tidx fusion p
  rw [FusionMat.smul_val]
  refine (FusionMat.braidHom_comp_val symmFusion R _ _ _ a b c i).trans ?_
  rw [show (FusionMat.covec (k := ℂ) fusion t s u).1 (b, a, c) i = _ from
      FusionMat.covec_val fusion t s u i b a c, FusionMat.covec_val, FusionMat.unitObj_lbl,
    FusionMat.unitObj_lbl, FusionMat.admR_some]
  by_cases h : c = u ∧ fusion s t u
  · obtain ⟨rfl, h'⟩ := h
    simp [h', fusion_symm h']
  · rw [if_neg h, if_neg fun h' : c = u ∧ fusion t s u => h ⟨h'.1, fusion_symm h'.2⟩]
    simp

/-- The adjoint of the inclusion of a summand is its projection. -/
theorem adjoint_incl {X : FusionMat.Obj ℂ (Fin 2)} {s : Fin 2} {i : X.1} (h : X.2.2 i = some s) :
    FusionMat.adjoint (FusionMat.incl X h) = FusionMat.proj X h := by
  apply FusionMat.hom_ext
  intro j p
  rw [FusionMat.adjoint_val]
  by_cases hj : j = i <;> simp [FusionMat.incl, FusionMat.proj, hj]

/-- The twist scalar of a label times the braiding scalar of its channel `1` is `1`. -/
theorem twistUnit_mul_rSymbol (s : Fin 2) :
    (twistUnit zeta zeta_cyclotomic s : ℂ) * rSymbol (zeta ^ 6) (zeta ^ 3) s s 0 = 1 := by
  have h5 := zeta_pow_five
  fin_cases s <;> simp [twistUnit, rSymbol, fusion]
  linear_combination (zeta ^ 5 - 1) * h5

/-- Each label has a self-duality with the daggers of a unitary ribbon category. -/
theorem exists_balancedPairing (s : Fin 2) :
    ∃ Q : ExactPairing ((realization complexDatum).X s) ((realization complexDatum).X s),
      DaggerCategory.dagger Q.coevaluation' =
          (twist complexDatum zeta zeta_cyclotomic).hom.app ((realization complexDatum).X s) ▷
              (realization complexDatum).X s ≫
            (β_ ((realization complexDatum).X s) ((realization complexDatum).X s)).hom ≫
              Q.evaluation' ∧
        DaggerCategory.dagger Q.evaluation' =
          Q.coevaluation' ≫
            (β_ ((realization complexDatum).X s) ((realization complexDatum).X s)).inv ≫
              (realization complexDatum).X s ◁
                (twist complexDatum zeta zeta_cyclotomic).inv.app
                  ((realization complexDatum).X s) := by
  have h5 := zeta_pow_five
  let η₀ : 𝟙_ (Fib complexDatum) ⟶
      (realization complexDatum).X s ⊗ (realization complexDatum).X s :=
    (realization complexDatum).v s s 0
  let ε₀ : (realization complexDatum).X s ⊗ (realization complexDatum).X s ⟶
      𝟙_ (Fib complexDatum) :=
    (realization complexDatum).w s s 0
  refine TensorCat.exists_balanced_pairing (twist complexDatum zeta zeta_cyclotomic)
    ((realization complexDatum).exactPairing (realization_isUnital complexDatum) s s _
      (zigzag complexDatum s).1 (zigzag complexDatum s).2)
    η₀ ε₀ _ (rootDimOf s) (rootDimOf_sq s)
    (congrArg (fun x => (if s = 1 then complexDatum.a⁻¹ else 1) • x) (Category.id_comp η₀))
    (Category.comp_id ε₀) (adjoint_vec s s 0) (twist_app_obj complexDatum zeta_cyclotomic s)
    (t' := (↑(twistUnit zeta zeta_cyclotomic s)⁻¹ : ℂ)) ?_
    (braidHom_covec _ s s 0) (FusionMat.vec_braidHom symmFusion _ s s 0)
    (twistUnit_mul_rSymbol s) ?_
  · exact FusionMat.scalarAut_app_unitObj (fun s => (twistUnit zeta zeta_cyclotomic s)⁻¹) s
  · rw [Units.val_inv_eq_inv_val, ← div_eq_mul_inv, div_eq_iff (Units.ne_zero _), one_mul]
    fin_cases s <;> simp [rSymbol, fusion, twistUnit]

variable [RightRigidCategory (Fib complexDatum)]

/-- **The complex Fibonacci category is a unitary ribbon category** for the conjugate transpose
and the twist `θ_τ = e^{4πi/5}`. -/
theorem isUnitaryRibbon_complex : IsUnitaryRibbon (twist complexDatum zeta zeta_cyclotomic) := by
  classical
  let _ : ∀ X : Fib complexDatum, Fintype X.1 := fun X => X.2.1
  choose Q hQ using exists_balancedPairing
  have := isFusion complexDatum
  have hunit := isUnitaryBraidedFusion
  refine ⟨⟨⟨IsMultitensor.monoidalPreadditiveB (k := ℂ), IsMultitensor.monoidalLinear (k := ℂ)⟩,
      IsTensor.unit_end, fun f g => hunit.toIsUnitaryFusion.dagger_tensorHom f g,
      hunit.toIsUnitaryFusion.dagger_associator,
      fun X => ⟨hunit.toIsUnitaryFusion.dagger_leftUnitor X,
        hunit.toIsUnitaryFusion.dagger_rightUnitor X⟩, hunit.dagger_braiding⟩,
    isRibbon_twist complexDatum zeta_cyclotomic rfl,
    fun X => ?_, fun X => ?_, fun {X Y} f hf => ?_⟩
  · apply FusionMat.hom_ext
    intro i j
    change starRingEnd ℂ (if j = i then (X.2.2 j).elim 0 _ else 0) =
      if i = j then (X.2.2 i).elim 0 _ else 0
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]
      rcases X.2.2 i with _ | s
      · simp
      · simp only [Option.elim_some, Units.val_inv_eq_inv_val]
        fin_cases s
        · simp [twistUnit]
        · simp only [twistUnit, Fin.mk_one, if_pos, Units.val_mk0, map_pow, conj_zeta]
          refine eq_inv_of_mul_eq_one_left ?_
          have h5 := zeta_pow_five
          linear_combination
            (zeta ^ 35 - zeta ^ 30 + zeta ^ 25 - zeta ^ 20 + zeta ^ 15 - zeta ^ 10 +
              zeta ^ 5 - 1) * h5
    · simp [hij, Ne.symm hij]
  · refine exists_dual_dagger_of_decomposition
      (fun f g => hunit.toIsUnitaryFusion.dagger_tensorHom f g) _
      (fun a : {i : X.1 // X.2.2 i ≠ none} =>
        (realization complexDatum).X (FusionMat.liveLabel X a))
      (fun a => Q (FusionMat.liveLabel X a)) (fun a => (hQ _).1) (fun a => (hQ _).2)
      (fun a => FusionMat.incl X (FusionMat.liveLabel_spec X a)) (fun a => ?_) (fun a b hab => ?_)
      ?_
    · exact (congrArg (FusionMat.incl X (FusionMat.liveLabel_spec X a) ≫ ·) (adjoint_incl _)).trans
        (FusionMat.incl_proj X _)
    · exact (congrArg (FusionMat.incl X (FusionMat.liveLabel_spec X a) ≫ ·) (adjoint_incl _)).trans
        (FusionMat.incl_proj_of_ne X _ _ fun h => hab (Subtype.ext h))
    · refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (FusionMat.sum_proj_incl X)
      exact congrArg (· ≫ FusionMat.incl X (FusionMat.liveLabel_spec X a)) (adjoint_incl _)
  · refine exists_pos_ribbonTrace_of_decomposition (C := Fib complexDatum)
      (isPositiveDagger_matrixModel (Fin 2)) _
      (fun a : {i : X.1 // X.2.2 i ≠ none} =>
        (realization complexDatum).X (FusionMat.liveLabel X a))
      (fun a g => ⟨_, FusionMat.unitObj_end_eq_smul _ g PUnit.unit PUnit.unit⟩)
      (fun a => ⟨_, ?_, ribbonDim_obj complexDatum zeta_cyclotomic rfl _⟩)
      (fun a => FusionMat.incl X (FusionMat.liveLabel_spec X a)) ?_ f hf
    · rw [← rootDimOf_sq, ← Complex.ofReal_mul]
      have h : rootDimOf (FusionMat.liveLabel X a) ≠ 0 := by
        intro h0
        have h := rootDimOf_sq (FusionMat.liveLabel X a)
        rw [h0] at h
        split_ifs at h <;> simp [eq_comm, complexDatum.a_ne_zero] at h
      exact_mod_cast mul_self_pos.2 h
    · refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (FusionMat.sum_proj_incl X)
      exact congrArg (· ≫ FusionMat.incl X (FusionMat.liveLabel_spec X a)) (adjoint_incl _)

end FSymbol.Fibonacci.Fib

namespace YangLee.FibonacciConjugate

/-- For `σ = id` the twist is that of a unitary ribbon category. -/
theorem isUnitaryRibbon_id [r : RightRigidCategory (FibonacciConjugate (RingHom.id ℂ)).Obj] :
    IsUnitaryRibbon (twist (RingHom.id ℂ)) := by
  have h := @FSymbol.Fibonacci.Fib.isUnitaryRibbon_complex r
  exact h

end YangLee.FibonacciConjugate

end
