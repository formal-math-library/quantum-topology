/-
The change of representatives past the exponential of the residual action.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.Space
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleMasterEquation

/-!
# The states on a space of residual fields

The operator of the master equation passes the exponential of the residual action at the price of
the derivation by the differential.

## Main results

* `QuantisationTheory.BVBFV.isWordSymmetric_mul_exp`
* `QuantisationTheory.BVBFV.masterOperator_mul_exp`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

/-- A product inherits an exchange of two variables from one factor, if the other vanishes at
both. -/
theorem mul_exchange {W : GradedSpace} {R : Type*} [CommRing R] {x y : W.Point} (c : R)
    (hd : W.degree x.1 = W.degree y.1) (pre post : List W.Point) :
    ∀ E g : List W.Point → R,
      (∀ a b, E (a ++ x :: b) = 0) → (∀ a b, E (a ++ y :: b) = 0) →
      (∀ a b, g (a ++ x :: b) = c * g (a ++ y :: b)) →
        mul E g (pre ++ x :: post) = c * mul E g (pre ++ y :: post) := by
  induction pre with
  | nil =>
    intro E g hx hy hg
    have h0x : insertion x E = 0 := funext fun l => hx [] l
    have h0y : insertion y E = 0 := funext fun l => hy [] l
    have h1 : insertion x g = c • insertion y g := funext fun l => hg [] l
    rw [List.nil_append, List.nil_append, mul_cons, mul_cons, h0x, h0y, zero_mul', h1, mul_smul',
      hd]
    simp
  | cons z pre ih =>
    intro E g hx hy hg
    have ht : ∀ a b, W.listDegree (a ++ x :: b) = W.listDegree (a ++ y :: b) := fun a b => by
      induction a with
      | nil => rw [List.nil_append, List.nil_append, listDegree_cons, listDegree_cons, hd]
      | cons u a ih => rw [List.cons_append, List.cons_append, listDegree_cons, listDegree_cons, ih]
    rw [List.cons_append, List.cons_append, mul_cons, mul_cons,
      ih (insertion z E) g (fun a b => hx (z :: a) b) (fun a b => hy (z :: a) b) hg,
      ih (twist (W.degree z.1) E) (insertion z g)
        (fun a b => mul_eq_zero_of_right _ (hx a b)) (fun a b => mul_eq_zero_of_right _ (hy a b))
        (fun a b => hg (z :: a) b), mul_add]

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ResidualSpace P)

omit [Fintype ι] in
/-- A product with the exponential of the action stays symmetric in the letters. -/
theorem isWordSymmetric_mul_exp {F : List (W.gaugeData.variables ι).Point → StateRing}
    (hF : IsWordSymmetric W.gaugeData F) :
    IsWordSymmetric W.gaugeData (mul (exp W.residualAction) F) := by
  intro pre post inA u v a b q α
  exact mul_exchange (W := W.gaugeData.variables ι) _ (by
      show compositeDegree n inA _ - _ = compositeDegree n inA _ - _
      simp) pre post _ _
    (fun s t => isResidualOnly_exp_residualAction W _ ⟨_, List.mem_append_right _
      (List.mem_cons_self ..), by simp [CompositeIndex.block?]⟩)
    (fun s t => isResidualOnly_exp_residualAction W _ ⟨_, List.mem_append_right _
      (List.mem_cons_self ..), by simp [CompositeIndex.block?]⟩)
    fun s t => hF s t inA u v a b q α

/-- **The operator of the master equation past the exponential of the action.** -/
theorem masterOperator_mul_exp (hn : n ≠ 0) (V : Interaction n P.M ι)
    {F : List (W.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    masterOperator V W.gaugeData P.boundaryOrientation (mul (exp W.residualAction) F) =
      mul (exp W.residualAction) (fun k => masterOperator V W.gaugeData P.boundaryOrientation F k +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
          derivation (residualDifferential W ι) F k) := by
  funext l
  show constantCoefficient 1 2 * residualLaplacian W.gaugeData (mul (exp W.residualAction) F) l +
    boundaryOperator V W.gaugeData P.boundaryOrientation (mul (exp W.residualAction) F) l = _
  rw [residualLaplacian_mul_exp, boundaryOperator_mul_left V P.isClopen_aPart hn _
      (isResidualOnly_exp_residualAction W) (hasDegree_exp_residualAction W),
    show ∀ (a : StateRing) Z₁ Z₂, a * mul (exp W.residualAction) Z₁ l +
        mul (exp W.residualAction) Z₂ l = mul (exp W.residualAction) (a • Z₁ + Z₂) l from
      fun a Z₁ Z₂ => by rw [mul_add', mul_smul']; rfl]
  refine congrArg (fun Z => mul (exp W.residualAction) Z l) (funext fun k => ?_)
  show constantCoefficient 1 2 * (crossTerm W F k + residualLaplacian W.gaugeData F k) +
      boundaryOperator V W.gaugeData P.boundaryOrientation F k =
    constantCoefficient 1 2 * residualLaplacian W.gaugeData F k +
      boundaryOperator V W.gaugeData P.boundaryOrientation F k +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
          derivation (residualDifferential W ι) F k
  rw [mul_add, crossTerm_eq_derivation W hF k]
  ring

section Change

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {W W' : ResidualSpace P} {e : W.Res ≃ W'.Res}
  (D : SpaceChange W W' e) {V : Interaction (m + 1) P.M ι}

end Change

end QuantisationTheory.BVBFV

end
