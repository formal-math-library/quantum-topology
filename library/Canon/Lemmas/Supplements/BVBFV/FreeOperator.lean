/-
The quantum BFV operator of a theory without interaction.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.GluedLinearForms
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualTensor
import Canon.Lemmas.StatementNotions.BVBFV.CovectorFunction
import Canon.Lemmas.FieldTheoryResults.BVBFV.BFVOperator
import Canon.Lemmas.FieldTheoryResults.BVBFV.DeRhamField
import Canon.Lemmas.FieldTheoryResults.BVBFV.OperatorExamples

/-!
# Abelian BF theory

Without interaction the quantum BFV operator is `(-1) ^ d i ħ` times the derivation by the de Rham
differential of the boundary fields.  This is not zero if there is a boundary: it takes the value of
a boundary field at a point, on a tangent vector, to a functional other than zero.

## Main definitions

* `Supplements.BVBFV.valueAt`: the value of a boundary field at a point.

## Main results

* `Supplements.BVBFV.isBFVOperator_of_isEmpty`
* `Supplements.BVBFV.exists_boundaryOperator_ne_zero`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} (V : BFLikeTheory n P.M (1 : ι → ℤ))
  [IsEmpty V.Monomial] (W : ResidualSpace P)

/-- **The quantum BFV operator of abelian BF theory** is the quantised de Rham differential. -/
theorem isBFVOperator_of_isEmpty [Fintype ι] [DecidableEq ι] :
    W.IsBFVOperator V fun F l =>
      hbarPower ((-1) ^ (n + 1) * Complex.I) 1 * (deRhamField P ι Empty _).derivation F l := by
  have h₁ := funext fun F => funext fun l =>
    W.boundaryOperator_free (V := V) (ρ := Empty) (deg := Empty.elim) F l
  rw [← h₁]
  rcases eq_or_ne n 0 with rfl | hn
  · have h₀ : W.boundaryOperator (ρ := Empty) (deg := Empty.elim) V = 0 := by
      refine h₁.trans (funext fun F => funext fun l => ?_)
      rw [derivation_of_dim_zero]
      exact mul_zero _
    rw [h₀]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals simp [h₀, HasDegree]
  · have : IsEmpty V.toInteraction.Monomial := ‹IsEmpty V.Monomial›
    exact W.isBFVOperator_boundaryOperator hn
      (V.isUnimodular_toInteraction.2 fun _ _ _ _ => Finset.sum_of_isEmpty _)
        fun _ _ _ _ _ _ => Finset.sum_of_isEmpty _

variable (ι) in
/-- The value of a boundary field of one component at a point, on a tangent vector. -/
def valueAt (y : P.N) (v : TangentSpace (𝓡 n) y) :
    List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing
  | [⟨Sum.inr (b, ⟨[_], _⟩, q), α⟩] => algebraMap ℝ StateRing
      ((show sideForms n P.N (bif b then P.aPart else P.aPartᶜ) q from α).1 y fun _ => v)
  | _ => 0

variable {y : P.N} {v : TangentSpace (𝓡 n) y}

/-- It is a functional of one field. -/
theorem valueAt_of_length {l : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point}
    (h : l.length ≠ 1) : valueAt ι y v l = 0 := by
  rcases l with _ | ⟨x, _ | ⟨z, l⟩⟩
  · rfl
  · exact absurd rfl h
  · simp [valueAt]

/-- The boundary operator acts on it. -/
theorem valueAt_mem :
    valueAt ι y v ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing := by
  refine ⟨QuantisationTheory.BVBFV.mem_formalFunctionals_of_length
    (fun _ => valueAt_of_length) ?_ ?_, fun pre post b u w i j q α => ?_⟩
  · rintro (_ | ⟨b, ⟨_ | ⟨i, _ | ⟨j, I⟩⟩, hI⟩, q⟩) α β
    · exact (add_zero _).symm
    · exact absurd rfl hI
    · exact map_add (algebraMap ℝ StateRing) _ _
    · exact (add_zero _).symm
  · rintro (_ | ⟨b, ⟨_ | ⟨i, _ | ⟨j, I⟩⟩, hI⟩, q⟩) c α
    · exact (smul_zero _).symm
    · exact absurd rfl hI
    · exact (map_mul (algebraMap ℝ StateRing) _ _).trans (Algebra.smul_def _ _).symm
    · exact (smul_zero _).symm
  · have h0 (i j) : valueAt ι y v
        (pre ++ ⟨Sum.inr (b, ⟨u ++ i :: j :: w, by simp⟩, q), α⟩ :: post) = 0 := by
      rcases pre with _ | ⟨x, _ | ⟨x', pre⟩⟩ <;> rcases post with _ | ⟨z, post⟩
      · rcases u with _ | ⟨k, _ | ⟨k', u⟩⟩ <;> rfl
      all_goals exact valueAt_of_length (by simp)
    rw [h0, h0, mul_zero]

/-- **The boundary operator of abelian BF theory is not zero** if there is a boundary. -/
theorem exists_boundaryOperator_ne_zero (hn : n ≠ 0) [Nonempty P.N] [Nonempty ι] :
    ∃ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing,
      W.boundaryOperator V F ≠ 0 := by
  classical
  obtain ⟨y⟩ := ‹Nonempty P.N›
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨b, hy⟩ : ∃ b : Bool, y ∈ bif b then P.aPart else P.aPartᶜ := by
    by_cases h : y ∈ P.aPart
    exacts [⟨true, h⟩, ⟨false, h⟩]
  have hs : IsClopen (bif b then P.aPart else P.aPartᶜ) := by
    cases b
    exacts [P.isClopen_aPart.compl, P.isClopen_aPart]
  let k : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let v : TangentSpace (𝓡 n) y := EuclideanSpace.single k (1 : ℝ)
  obtain ⟨f, hf, -, hfv⟩ :=
    StatementNotions.BVBFV.exists_contMDiff_mfderiv_eq (I := 𝓡 n) y (EuclideanSpace.proj k)
  let α : sideForms n P.N (bif b then P.aPart else P.aPartᶜ) 0 :=
    ⟨fun x => if x ∈ bif b then P.aPart else P.aPartᶜ then Manifold.functionForm (𝓡 n) f x else 0,
      isSmoothForm_indicator hs (Manifold.isSmoothForm_functionForm hf), fun x hx => if_neg hx⟩
  have hα : Manifold.extDeriv (𝓡 n) α.1 y (fun _ => v) = 1 := by
    rw [Manifold.extDeriv_congr_of_eqOn hs.isOpen (η' := Manifold.functionForm (𝓡 n) f)
      (fun x hx => if_pos hx) hy, show (fun _ => v) = ![v] from funext (Fin.forall_fin_one.2 rfl)]
    refine (Manifold.differential_apply (hf.mdifferentiableAt (by simp)) v).trans ((hfv v).trans ?_)
    simp [v]
  refine ⟨valueAt ι y v, valueAt_mem, fun h => ?_⟩
  have h1 := (W.boundaryOperator_free (V := V) (valueAt ι y v)
    [⟨Sum.inr (b, ⟨[i], List.cons_ne_nil _ _⟩, 0), α⟩]).symm.trans (congrFun h _)
  rw [derivation_singleton b (map_zero (algebraMap ℝ StateRing))] at h1
  refine mul_ne_zero (hbarPower_ne_zero (by simp) 1)
    ((map_ne_zero_iff _ (algebraMap ℝ StateRing).injective).2 ?_) h1
  change (signedDeriv _ _ 0 α).1 y (fun _ => v) ≠ 0
  rw [coe_signedDeriv]
  exact mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) (hα.trans_ne one_ne_zero)

end Supplements.BVBFV
