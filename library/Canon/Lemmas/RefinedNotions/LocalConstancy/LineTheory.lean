/-
Translation invariant classical theories on Euclidean space, extended to one more coordinate.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.FibrewisePairing
import Canon.Lemmas.RefinedNotions.LocalConstancy.FibrewiseSymbol
import Canon.Lemmas.RefinedNotions.LocalConstancy.LineOperators
import Canon.Lemmas.RefinedNotions.LocalConstancy.TranslateJet

/-!
# Classical theories and one more coordinate

A translation invariant theory of first order on `ℝⁿ` gives one on `ℝⁿ⁺¹`: the fields take values in
`Λ[ε, θ]` for odd variables `ε` and `θ` of degrees `-1` and `1`, the brackets act in the levels of
the last coordinate `t`, and the linear bracket has the further term `-θ ∂_t`.  These are the
differential forms in the direction of `t` with values in the fields on `ℝⁿ`, and their duals.

## Main definitions

* `BVTheory.LInfinityTheory.IsTranslationInvariant`: translation invariant theories of first order.
* `BVTheory.LInfinityTheory.IsTranslationInvariant.lineTheory`: the theory on `ℝⁿ⁺¹`.
-/

open scoped Manifold ContDiff Topology
open Function Finset MeasureTheory
open FurtherTheory.BVExamples (euclideanBundle)

noncomputable section

namespace BVTheory.LInfinityTheory

variable {n : ℕ} {T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))}

/-- The theory `T` is invariant under translations, its fields are functions with values in a fixed
vector space, and its linear bracket is of first order with exact symbol. -/
structure IsTranslationInvariant (T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))) : Prop where
  /-- The bundle of fields is trivial. -/
  proj_eq : ∀ x, T.bundle.proj x = 1
  /-- The density is Lebesgue measure. -/
  density_eq : T.density = volume
  /-- The pairing is constant. -/
  pairing_eq : T.pairing = fun _ => T.pairing 0
  /-- The brackets commute with translations. -/
  bracket_translateKernel : ∀ v k s, IsSmoothKernel s →
    ∀ y, T.bracket k (translateKernel v s) y = T.bracket k s (y + v)
  /-- The linear bracket has order one and exact symbol. -/
  isFirstOrderExact : IsFirstOrderExact (T.bracket 1).toFieldOp

namespace IsTranslationInvariant

/-- The pairing of the fields on `ℝⁿ⁺¹`. -/
def linePairing (T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin (T.bundle.size + T.bundle.size + (T.bundle.size + T.bundle.size)))
      (Fin (T.bundle.size + T.bundle.size + (T.bundle.size + T.bundle.size))) ℝ :=
  thetaPairing (superDegree T.bundle.degree (-1)) (thetaPairing T.bundle.degree (T.pairing 0))

variable (hT : T.IsTranslationInvariant)
include hT

/-- The pairing of the fields on `ℝⁿ⁺¹` is nondegenerate. -/
theorem isUnit_linePairing : IsUnit (linePairing T) := by
  refine isUnit_thetaPairing (isUnit_thetaPairing (IsUnit.of_mul_eq_one
    (Matrix.of fun a b => (-1 : ℝ) ^ T.bundle.degree a * T.coevaluation 0 a b)
      (mul_eq_one_symm (Matrix.ext fun a c => ?_))))
  rw [← hT.proj_eq 0, ← T.coevaluation_pairing 0 a c, Matrix.mul_apply]
  rfl

omit hT in
/-- The L∞ relations of the brackets on `ℝⁿ⁺¹`. -/
theorem compositeFamily_lineOp_bracket (m : ℕ)
    {s : Kernel (euclideanBundle (n + 1) (superDegree (superDegree T.bundle.degree (-1)) 1)) m}
    (hs : IsSmoothKernel s) :
    compositeFamily (lineOp 1 (-1) T.bracket) (lineOp 1 (-1) T.bracket) m s = 0 := by
  refine self_eq_neg.1 (eq_neg_of_add_eq_zero_left ((compositeFamily_lineOp_add odd_one odd_one
    T.isInsertion_bracket T.isInsertion_bracket T.isPolyDifferentialOperator
      T.isPolyDifferentialOperator m hs).trans (superOp_eq_zero_of_forall (fun w hw =>
        superOp_eq_zero_of_forall (fun v hv => funext fun y => ?_) hw) hs)))
  have h : compositeFamily T.bracket T.bracket m (levelKernel (fun _ => y (Fin.last n)) v) = 0 :=
    T.coderivationSquare_eq_zero m _ (hv.levelKernel _)
  rw [fibreOp, h, add_zero]
  rfl

omit hT in
/-- There is no bracket without arguments on `ℝⁿ⁺¹`. -/
theorem lineOp_bracket_zero : lineOp 1 (-1) T.bracket 0 = 0 := by
  rw [lineOp, T.bracket_zero, partialFamily_of_ne _ zero_ne_one]
  exact (congrArg (superOp 1 · 0) (superOp_zero 1)).trans (superOp_zero 1)

/-- **The theory on `ℝⁿ⁺¹`.** -/
def lineTheory : LInfinityTheory (n + 1) (EuclideanSpace ℝ (Fin (n + 1))) where
  bundle := euclideanBundle (n + 1) (superDegree (superDegree T.bundle.degree (-1)) 1)
  density := volume
  isSmoothPositiveDensity x := ⟨fun _ => 1, contDiffOn_const, fun _ _ => one_pos, by
    simp [chartAt_self_eq]⟩
  pairing _ := linePairing T
  coevaluation _ := Matrix.of fun a b =>
    (-1 : ℝ) ^ superDegree (superDegree T.bundle.degree (-1)) 1 a * (linePairing T)⁻¹ a b
  contMDiff_pairing _ _ := contMDiff_const
  contMDiff_coevaluation _ _ := contMDiff_const
  pairing_eq _ := by simp
  coevaluation_eq _ := by simp
  pairing_eq_zero _ a b h := thetaPairing_eq_zero
    (fun a b h' => thetaPairing_eq_zero (fun a b => T.pairing_eq_zero 0 a b) a b h') a b
      (by simpa using h)
  pairing_swap _ := thetaPairing_swap (.inl rfl) (thetaPairing_swap (.inr rfl) (T.pairing_swap 0))
  coevaluation_pairing _ a c := by
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).1 hT.isUnit_linePairing)) a) c
    rw [Matrix.mul_apply] at h
    refine Eq.trans (sum_congr rfl fun b _ => ?_) h
    rw [Matrix.of_apply, ← mul_assoc ((-1 : ℝ) ^ _), neg_one_zpow_mul_self, one_mul]
  bracket := lineOp 1 (-1) T.bracket
  bracket_zero := lineOp_bracket_zero
  isPolyDifferentialOperator := isPolyDifferentialOperator_lineOp T.isPolyDifferentialOperator
  bracket_projectKernel _ s _ := by rw [projectKernel_of_proj_eq_one fun _ => rfl]
  projectField_bracket _ _ _ := projectField_of_proj_eq_one (fun _ => rfl) _
  bracket_eq_zero k _ hs := (isInsertion_lineOp (.inl rfl) T.isInsertion_bracket
    T.isPolyDifferentialOperator k).apply_eq_zero hs
  bracket_reindex k := (isInsertion_lineOp (.inl rfl) T.isInsertion_bracket
    T.isPolyDifferentialOperator k).apply_reindex
  coderivationSquare_eq_zero m _ hs := compositeFamily_lineOp_bracket m hs
  isEllipticComplex := by
    have hB := isInsertion_lineOp (e := 1) (r := -1) (.inl rfl) T.isInsertion_bracket
      T.isPolyDifferentialOperator
    have hQ : IsFirstOrderExact (lineOp 1 (-1) T.bracket 1).toFieldOp :=
      hT.isFirstOrderExact.superOp_fibreOp (by norm_num)
    let E := euclideanBundle (n + 1) (superDegree (superDegree T.bundle.degree (-1)) 1)
    have harr : ∀ u : EuclideanSpace ℝ (Fin (n + 1)) → Fin E.size → ℝ,
        ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
          IsSmoothKernel (E := E) fun (y : Fin 1 → _) α => u (y 0) (α 0) := fun u hu =>
      contMDiff_pi_space.2 fun α => (contMDiff_pi_space.1 hu (α 0)).comp (contMDiff_pow_apply 0)
    refine hQ.isEllipticComplex ⟨⟨1, hQ.isDiffOp⟩,
      fun u _ => by rw [projectField_of_proj_eq_one fun _ => rfl],
      fun u _ => projectField_of_proj_eq_one (fun _ => rfl) _,
      fun u hu a x h => (hB 1).apply_eq_zero (harr u hu) x a fun y α hα =>
        h _ _ (by simpa [FieldBundle.wordDegree] using hα)⟩ fun u hu => ?_
    have hsq := compositeFamily_lineOp_bracket 1 (harr u hu)
    rw [compositeFamily_one lineOp_bracket_zero] at hsq
    · exact (congrArg (lineOp 1 (-1) T.bracket 1) (funext fun y => funext fun α =>
        (applyFirst_zero_apply _ _ _ _).symm)).trans hsq
    · simpa using (hB 2).map_smul 0 (s := 0) contMDiff_const
  isSymmetric_pairing k := by
    have h0 : IsSymmetric (pairingFunctional volume (fun _ => T.pairing 0) (T.bracket k)) := by
      have h := T.isSymmetric_pairing k
      rwa [hT.density_eq, hT.pairing_eq] at h
    refine isSymmetric_pairingFunctional_superOp (.inl rfl) (isInsertion_superOp (.inr rfl)
      ((T.isInsertion_bracket k).fibreOp (T.isPolyDifferentialOperator k)) (isInsertion_zero _ k)
        (T.isPolyDifferentialOperator k).fibreOp isPolyDifferentialOperator_zero)
      (isPolyDifferentialOperator_superOp 1 (T.isPolyDifferentialOperator k).fibreOp
        isPolyDifferentialOperator_zero) (isPolyDifferentialOperator_partialFamily _ k)
      (isSymmetric_pairingFunctional_superOp (.inr rfl) ((T.isInsertion_bracket k).fibreOp
        (T.isPolyDifferentialOperator k)) (T.isPolyDifferentialOperator k).fibreOp
          isPolyDifferentialOperator_zero (isSymmetric_pairingFunctional_fibreOp
            (T.isPolyDifferentialOperator k) h0) ?_)
      (isSymmetric_pairingFunctional_partialFamily (thetaPairing_swap (.inr rfl)
        (T.pairing_swap 0)) _ k)
    exact fun π s _ => by simp [pairingFunctional, applyFirst]

end IsTranslationInvariant

end BVTheory.LInfinityTheory
