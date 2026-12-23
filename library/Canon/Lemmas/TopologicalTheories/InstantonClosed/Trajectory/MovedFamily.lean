/-
Families of perturbations carried to any frame, and sums of two families.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.AnnihilatorUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.PathUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedFamily
import Canon.Lemmas.InstantonFloer.PerturbationBanach
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Logic.Equiv.Nat

/-!
# Moved families and sums of families

Cylinder functions do not see the frame, so the data and weights of a family of perturbations of
one frame are a family of any other, with the gradients moved by the cofactors.  Two families of
one frame interleave to one.  So the gradients of two perturbations in the components of the
first frame are those of one element of one family, linearly and continuously in the two.

## Main definitions

* `FarTopology.InstantonClosed.movedFamily`: the family in another frame.
* `FarTopology.InstantonClosed.sumFamily`: the interleaved family.
* `FarTopology.InstantonClosed.sumElement`: its elements from those of the two.

## Main results

* `FarTopology.InstantonClosed.gradient_movedElement`,
  `FarTopology.InstantonClosed.gradient_sumElement`: the gradients.
* `FarTopology.InstantonClosed.contDiff_sumElement`: smooth dependence.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The cofactors of two frames are smooth. -/
theorem contMDiff_cofactorField (e e' : OrientedFrame o) (a b : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => cofactorField e e' x a b := by
  simp only [cofactorField_apply]
  exact ((contMDiff_transition e e' _ _).mul (contMDiff_transition e e' _ _)).sub
    ((contMDiff_transition e e' _ _).mul (contMDiff_transition e e' _ _))

section Moved

variable (P : PerturbationFamily e') (e)

/-- **The family in another frame**: the same data and weights, the gradients moved. -/
def movedFamily : PerturbationFamily e where
  data := P.data
  weight := P.weight
  grad i A := matForm (cofactorField e' e) (P.grad i (matForm (e.transition e') A))
  compactSpace := P.compactSpace
  weight_pos := P.weight_pos
  isGradient i A hA := by
    have := P.compactSpace
    obtain ⟨hν, hd⟩ := P.isGradient i _ (isConnection_matForm e e' hA)
    refine ⟨isConnection_matForm_cofactor e' e hν, fun b hb _ => ?_⟩
    have hd' := hd _ (isConnection_matForm e e' hb) fun a => HasCompactSupport.of_compactSpace _
    rw [funext (cofactorField_symm_eq e e'), l2Inner_matForm_inv_det_transpose]
    refine hd'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    show (P.data i).eval e (A + s • b) =
      (P.data i).eval e' (matForm (e.transition e') A + s • matForm (e.transition e') b)
    rw [← matForm_smul, ← matForm_add, eval_matForm e e']
  smooth i n A b hA hb := by
    obtain ⟨h1, h2⟩ := P.smooth i n _ (fun k => matForm (e.transition e') (b k))
      (isConnection_matForm e e' hA) fun k => isConnection_matForm e e' (hb k)
    have hs : ∀ s : Fin n → ℝ, matForm (e.transition e') (A + ∑ k, s k • b k) =
        matForm (e.transition e') A + ∑ k, s k • matForm (e.transition e') (b k) := fun s => by
      simp only [matForm_add, matForm_sum, matForm_smul]
    refine ⟨?_, fun a => ?_⟩
    · simpa only [← hs, eval_matForm e e'] using h1
    · simp only [matForm, hs]
      exact contMDiff_finsetSum fun k _ =>
        ((contMDiff_cofactorField e' e a k).comp contMDiff_snd).smul (h2 k)
  bound_eval := exists_abs_eval_rotated_le P e
  bound_grad_smooth := exists_hasCBound_grad_moved P e (contMDiff_cofactorField e' e)
  bound_grad_sobolev := exists_sobolevNorm_grad_moved_le P e (contMDiff_cofactorField e' e)
  lipschitz_grad := exists_lipschitz_grad_moved P e (contMDiff_cofactorField e' e)

variable {P}

/-- The elements: the same sequences. -/
def movedElement (π : P.Element) : (movedFamily e P).Element :=
  ⟨π.1, π.2⟩

/-- **The gradient in another frame.** -/
theorem gradient_movedElement (π : P.Element) {A : Form M} (hA : IsConnection A) :
    (movedFamily e P).gradient (movedElement e π) A =
      matForm (cofactorField e' e) (P.gradient π (matForm (e.transition e') A)) := by
  funext a x
  have hA' := isConnection_matForm e e' hA
  simp only [PerturbationFamily.gradient, movedElement, movedFamily, matForm, Finset.smul_sum,
    smul_comm _ (cofactorField e' e x a _)]
  rw [Summable.tsum_finsetSum fun k _ => (P.summable_gradient π hA' k x).const_smul _]
  exact Finset.sum_congr rfl fun k _ => (P.summable_gradient π hA' k x).tsum_const_smul _

end Moved

section Sum

variable (P Q : PerturbationFamily e)

/-- The summand an index of the interleaved sequence comes from. -/
def sumIndex (i : ℕ) : ℕ ⊕ ℕ :=
  Equiv.natSumNatEquivNat.symm i

/-- **The two families interleaved.** -/
def sumFamily : PerturbationFamily e where
  data i := Sum.elim P.data Q.data (sumIndex i)
  weight i := Sum.elim P.weight Q.weight (sumIndex i)
  grad i := Sum.elim P.grad Q.grad (sumIndex i)
  compactSpace := P.compactSpace
  weight_pos i := by cases sumIndex i <;> [exact P.weight_pos _; exact Q.weight_pos _]
  isGradient i := by cases sumIndex i <;> [exact P.isGradient _; exact Q.isGradient _]
  smooth i := by cases sumIndex i <;> [exact P.smooth _; exact Q.smooth _]
  bound_eval j := by
    obtain ⟨K, hK⟩ := P.bound_eval j
    obtain ⟨L, hL⟩ := Q.bound_eval j
    refine ⟨max K L, fun i A b hA hb hb1 => ?_⟩
    cases sumIndex i with
    | inl k =>
      exact (hK k A b hA hb hb1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (P.weight_pos k).le)
    | inr k =>
      exact (hL k A b hA hb hb1).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Q.weight_pos k).le)
  bound_grad_smooth j m := by
    obtain ⟨K, hK⟩ := P.bound_grad_smooth j m
    obtain ⟨L, hL⟩ := Q.bound_grad_smooth j m
    refine ⟨max K L, fun i A b R hA hb hR hAR hb1 w hw a x => ?_⟩
    cases sumIndex i with
    | inl k =>
      exact (hK k A b R hA hb hR hAR hb1 w hw a x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (P.weight_pos k).le) (by positivity))
    | inr k =>
      exact (hL k A b R hA hb hR hAR hb1 w hw a x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Q.weight_pos k).le) (by positivity))
  bound_grad_sobolev j m p hp hmp := by
    obtain ⟨K, hK⟩ := P.bound_grad_sobolev j m p hp hmp
    obtain ⟨L, hL⟩ := Q.bound_grad_sobolev j m p hp hmp
    refine ⟨max K L, fun i A b hA hb hb1 => ?_⟩
    have hN := pow_nonneg (add_nonneg zero_le_one (sobolevNorm_nonneg e m p A)) m
    cases sumIndex i with
    | inl k =>
      exact (hK k A b hA hb hb1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (P.weight_pos k).le) hN)
    | inr k =>
      exact (hL k A b hA hb hb1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Q.weight_pos k).le) hN)
  lipschitz_grad := by
    obtain ⟨K, hK⟩ := P.lipschitz_grad
    obtain ⟨L, hL⟩ := Q.lipschitz_grad
    refine ⟨max K L, fun i p A A' hp hA hA' => ?_⟩
    have hN := sobolevNorm_nonneg e 0 p (A - A')
    cases sumIndex i with
    | inl k =>
      exact (hK k p A A' hp hA hA').trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (P.weight_pos k).le) hN)
    | inr k =>
      exact (hL k p A A' hp hA hA').trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Q.weight_pos k).le) hN)

variable {P Q}

/-- The weighted absolute values of two interleaved sequences. -/
theorem hasSum_sumIndex (π : P.Element) (η : Q.Element) :
    HasSum (fun i => (sumFamily P Q).weight i * |Sum.elim π.1 η.1 (sumIndex i)|)
      (P.norm π + Q.norm η) :=
  Equiv.natSumNatEquivNat.symm.hasSum_iff (f := fun z => Sum.elim P.weight Q.weight z *
    |Sum.elim π.1 η.1 z|) |>.2 (π.2.hasSum.sum η.2.hasSum)

/-- The element of two: the sequences interleaved. -/
def sumElement (π : P.Element) (η : Q.Element) : (sumFamily P Q).Element :=
  ⟨fun i => Sum.elim π.1 η.1 (sumIndex i), (hasSum_sumIndex π η).summable⟩

/-- The norm of an element of two. -/
theorem norm_sumElement (π : P.Element) (η : Q.Element) : ‖sumElement π η‖ = ‖π‖ + ‖η‖ :=
  (hasSum_sumIndex π η).tsum_eq

/-- The element of two is linear in the two. -/
theorem sumElement_sub (π π' : P.Element) (η η' : Q.Element) :
    sumElement π η - sumElement π' η' = sumElement (π - π') (η - η') :=
  Subtype.ext (funext fun i => by
    show Sum.elim π.1 η.1 (sumIndex i) - Sum.elim π'.1 η'.1 (sumIndex i) =
      Sum.elim (fun k => π.1 k - π'.1 k) (fun k => η.1 k - η'.1 k) (sumIndex i)
    cases sumIndex i <;> rfl)

/-- **The gradient of two.** -/
theorem gradient_sumElement (π : P.Element) (η : Q.Element) {A : Form M} (hA : IsConnection A) :
    (sumFamily P Q).gradient (sumElement π η) A = P.gradient π A + Q.gradient η A := by
  funext a x
  have h : HasSum (fun i => Sum.elim (fun k => π.1 k • P.grad k A a x)
      (fun k => η.1 k • Q.grad k A a x) (sumIndex i))
      (P.gradient π A a x + Q.gradient η A a x) :=
    Equiv.natSumNatEquivNat.symm.hasSum_iff.2
      ((P.summable_gradient π hA a x).hasSum.sum (Q.summable_gradient η hA a x).hasSum)
  refine Eq.trans (tsum_congr fun i => ?_) h.tsum_eq
  show Sum.elim π.1 η.1 (sumIndex i) • Sum.elim P.grad Q.grad (sumIndex i) A a x = _
  cases sumIndex i <;> rfl

/-- **The element of two smooth paths is smooth**, the second moved to the first frame. -/
theorem contDiff_sumElement {P' : PerturbationFamily e'} {η : ℝ → P.Element}
    {η' : ℝ → P'.Element} (hη : ContDiff ℝ ∞ η) (hη' : ContDiff ℝ ∞ η') :
    ContDiff ℝ ∞ fun t => sumElement (η t) (movedElement e (η' t)) := by
  let L : P.Element × P'.Element →L[ℝ] (sumFamily P (movedFamily e P')).Element :=
    LinearMap.mkContinuous
      { toFun := fun p => sumElement p.1 (movedElement e p.2)
        map_add' := fun p q => Subtype.ext (funext fun i => by
          show Sum.elim (fun k => p.1.1 k + q.1.1 k) (fun k => p.2.1 k + q.2.1 k) (sumIndex i) =
            Sum.elim p.1.1 p.2.1 (sumIndex i) + Sum.elim q.1.1 q.2.1 (sumIndex i)
          cases sumIndex i <;> rfl)
        map_smul' := fun c p => Subtype.ext (funext fun i => by
          show Sum.elim (fun k => c * p.1.1 k) (fun k => c * p.2.1 k) (sumIndex i) =
            c * Sum.elim p.1.1 p.2.1 (sumIndex i)
          cases sumIndex i <;> rfl) }
      2 fun p => (hasSum_sumIndex p.1 (movedElement e p.2)).tsum_eq.le.trans
        ((add_le_add (norm_fst_le p) (norm_snd_le p)).trans_eq (two_mul _).symm)
  exact L.contDiff.comp (hη.prodMk hη')

end Sum

end FarTopology.InstantonClosed

end
