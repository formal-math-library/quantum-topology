import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.InducedTwist
import Canon.Lemmas.ClassicalLanglands.Fourier.TensorAffine
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.InductionExact

/-!
# Sections of the pullback of an induced D-module tensored with a module with connection

Let `U` be an affine open of `X` whose operators have a frame of vector fields and `W` an affine
open of `Z` over it. The sections over `W` of `p^*(D ⊗ M) ⊗ P` are `(D(U) ⊗ M(U)) ⊗ P(W)`, and
the connection along the frame is the tensor connection.

## Main results

* `ClassicalLanglands.ConnectionAlong.twistSection`: the map to sections.
* `ClassicalLanglands.ConnectionAlong.bijective_twistSection`: it is bijective.
* `ClassicalLanglands.ConnectionAlong.twistSection_tensorOp`: the connection in the frame.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TensorProduct

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

variable {k : Type u} [Field k] {X Z S : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra
attribute [local instance] nonAssocSemiringSectionwiseEnd nonAssocRingSectionwiseEnd

variable {U : X.left.Opens} {n : ℕ}
  (Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n)
  (hΦ : ∀ r, Φ.coeff r = mulOn X U r) {v : Fin n → vectorFields X U}
  (hv : ∀ i, Φ.op i = (v i).1)

include hΦ hv in
/-- The derivations of a frame of vector fields are the vector fields. -/
theorem frameDer_eq (i : Fin n) (a : Γ(X.left, U)) : Φ.der i a = vectorFieldApply (v i) a := by
  refine Φ.coeff_injective (add_left_cancel (a := Φ.coeff a * Φ.op i) ?_)
  rw [← Φ.op_coeff, hΦ, hΦ, hv, vectorField_mul_mulOn, add_comm]

include hv in
/-- The vector fields of a frame commute. -/
theorem frame_lie_eq_zero (i j : Fin n) : ⁅v i, v j⁆ = 0 :=
  Subtype.ext (by rw [coe_lie_vectorFields, ← hv, ← hv, (Φ.op_commute i j).eq]
                  exact sub_self (Φ.op j * Φ.op i))

variable (M : X.left.Modules)

/-- In a frame, the induced module of the sections maps to the sections of the induced
D-module. -/
def inducedLeftSection :
    Φ.InducedLeft Γ(M, U) →+ DSections ((induceAction X).obj M) U :=
  (inductionSection M U).comp (inductionOfFrame Φ hΦ M)

/-- The map to the induced D-module is linear over the operators. -/
theorem inducedLeftSection_smul (Q : differentialOperatorsOn X U) (e : Φ.InducedLeft Γ(M, U)) :
    inducedLeftSection Φ hΦ M (Q • e) =
      operatorSMul ((induceAction X).obj M) Q (inducedLeftSection Φ hΦ M e) := by
  induction e using TensorProduct.induction_on with
  | zero =>
    refine (congrArg (inducedLeftSection Φ hΦ M) (smul_zero Q)).trans
      ((map_zero (inducedLeftSection Φ hΦ M)).trans ?_)
    exact ((congrArg (operatorSMul ((induceAction X).obj M) Q)
      (map_zero (inducedLeftSection Φ hΦ M))).trans (smul_zero
        (M := (differentialOperatorSheaf X).obj.obj (op U)) _)).symm
  | add a b ha hb =>
    refine (congrArg (inducedLeftSection Φ hΦ M)
      (smul_add (A := Φ.InducedLeft Γ(M, U)) Q a b)).trans
      ((map_add (inducedLeftSection Φ hΦ M) _ _).trans ((congrArg₂ (· + ·) ha hb).trans ?_))
    exact ((congrArg (operatorSMul ((induceAction X).obj M) Q)
      (map_add (inducedLeftSection Φ hΦ M) a b)).trans (smul_add
        (M := (differentialOperatorSheaf X).obj.obj (op U)) _ _ _)).symm
  | tmul T m =>
    refine Eq.trans ?_ ((((PresheafOfModules.sheafificationAdjunction
      (𝟙 (differentialOperatorSheaf X).obj)).unit.app
        ((operatorBimodule X).tensorObj M.val)).app (op U)).hom.map_smul Q
          (inductionTmul M (Φ.toRight.symm T) m))
    exact congrArg (inductionSection M U)
      ((operatorBimodule X).smul_tmul (M := M.val) (idNhds U) Q _ m).symm

/-- The map to the induced D-module on a generator. -/
theorem inducedLeftSection_gen (m : Γ(M, U)) :
    inducedLeftSection Φ hΦ M (Φ.inducedGen m) = inductionSection M U (inductionTmul M 1 m) :=
  rfl

namespace ConnectionAlong

open _root_.ClassicalLanglands.ConnectionAlong

variable {p : Z ⟶ X} {q : Z ⟶ S} {P : Z.left.Modules} (C : ConnectionAlong p q P)
  {W : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U)

include hΦ hv in
/-- The Leibniz rule in a frame of vector fields. -/
theorem act_frame_smul (i : Fin n) (r : Γ(X.left, U)) (s : Γ(P, W)) :
    letI := pulledModule p P h
    C.act h (v i) (r • s) = Φ.der i r • s + r • C.act h (v i) s := by
  rw [frameDer_eq Φ hΦ hv]
  exact C.act_leibniz h r (v i) s

include hv in
/-- The covariant derivatives along a frame commute. -/
theorem act_frame_comm (i j : Fin n) (s : Γ(P, W)) :
    C.act h (v i) (C.act h (v j) s) = C.act h (v j) (C.act h (v i) s) :=
  sub_eq_zero.1 ((C.act_lie h (v i) (v j) s).symm.trans (by
    rw [frame_lie_eq_zero Φ hv i j, map_zero, AddMonoidHom.zero_apply]))

/-- The map to the sections of `p^*(D ⊗ M) ⊗ P`. -/
def twistSection :
    letI := pulledModule p P h
    Φ.InducedLeft Γ(M, U) ⊗[Γ(X.left, U)] Γ(P, W) →+
      Γ(tensorSheaf p P ((induceAction X).obj M), W) :=
  letI := pulledModule p P h
  liftAddHom
    (AddMonoidHom.mk'
      (fun e => AddMonoidHom.mk' (fun t => tensorSection h t (inducedLeftSection Φ hΦ M e))
        fun t t' => add_tensorSection h t t' _)
      fun e e' => AddMonoidHom.ext fun t =>
        (congrArg (tensorSection h t) (map_add (inducedLeftSection Φ hΦ M) e e')).trans
          (tensorSection_add h t _ _))
    fun r e t => by
      change tensorSection h t (inducedLeftSection Φ hΦ M (r • e)) =
        tensorSection h (pullSection p h r • t) (inducedLeftSection Φ hΦ M e)
      refine Eq.trans (congrArg (tensorSection h t) ?_) (pullSection_tensorSection h r t _).symm
      exact (inducedLeftSection_smul Φ hΦ M (Φ.coeff r) e).trans
        (congrArg (operatorSMul ((induceAction X).obj M) · _) (hΦ r))

/-- The map to sections on a pair. -/
theorem twistSection_tmul (e : Φ.InducedLeft Γ(M, U)) (t : Γ(P, W)) :
    letI := pulledModule p P h
    twistSection (P := P) Φ hΦ M h (e ⊗ₜ[Γ(X.left, U)] t) =
      tensorSection h t (inducedLeftSection Φ hΦ M e) :=
  rfl

/-- The connection along the frame is the tensor connection. -/
theorem twistSection_tensorOp (i : Fin n) :
    letI := pulledModule p P h
    ∀ x : Φ.InducedLeft Γ(M, U) ⊗[Γ(X.left, U)] Γ(P, W),
      twistSection (P := P) Φ hΦ M h (Φ.tensorOp (C.act_frame_smul Φ hΦ hv h) (Φ.inducedLeft_smul _)
        i x) =
        (C.tensor ((induceAction X).obj M)).act h (v i) (twistSection (P := P) Φ hΦ M h x) := by
  let := pulledModule p P h
  intro x
  let T := Φ.tensorOp (C.act_frame_smul Φ hΦ hv h) (Φ.inducedLeft_smul Γ(M, U)) i
  let A := (C.tensor ((induceAction X).obj M)).act h (v i)
  let e := twistSection (P := P) Φ hΦ M h
  change e (T x) = A (e x)
  induction x using TensorProduct.induction_on with
  | zero =>
    exact ((congrArg e (map_zero T)).trans (map_zero e)).trans
      ((congrArg A (map_zero e)).trans (map_zero A)).symm
  | add a b ha hb =>
    exact ((congrArg e (map_add T a b)).trans (map_add e _ _)).trans
      ((congrArg₂ (· + ·) ha hb).trans ((congrArg A (map_add e a b)).trans (map_add A _ _)).symm)
  | tmul e' t =>
    refine (congrArg e (Φ.tensorOp_tmul (C.act_frame_smul Φ hΦ hv h)
      (Φ.inducedLeft_smul Γ(M, U)) i e' t)).trans ((map_add e _ _).trans ?_)
    have hr : restrictVectorField (le_refl U) (v i) = v i :=
      Subtype.ext (Subtype.ext (funext fun _ => rfl))
    refine Eq.trans ?_ ((C.tensorAct_tensorSection _ (v i) h h le_rfl t _).trans
      (congrArg (fun w => tensorSection h (C.act h w t) (inducedLeftSection Φ hΦ M e') +
        tensorSection h t (vectorFieldSMul ((induceAction X).obj M) w
          (inducedLeftSection Φ hΦ M e'))) hr)).symm
    refine (add_comm _ _).trans (congrArg₂ (· + ·) rfl ?_)
    refine congrArg (tensorSection h t) ?_
    exact (inducedLeftSection_smul Φ hΦ M (Φ.op i) e').trans
      (congrArg (operatorSMul ((induceAction X).obj M) · _) (hv i))

/-- On affine opens the map to sections is bijective. -/
theorem bijective_twistSection [CharZero k] [Smooth X.hom] [M.IsQuasicoherent] [P.IsQuasicoherent]
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) :
    Function.Bijective (twistSection (P := P) Φ hΦ M h) := by
  let := pulledModule p P h
  have : ((forgetAction X).obj ((induceAction X).obj M)).IsQuasicoherent :=
    isQuasicoherentDModule_induceAction M
  let l : Φ.InducedLeft Γ(M, U) →ₗ[Γ(X.left, U)]
      Γ((forgetAction X).obj ((induceAction X).obj M), U) :=
    { toFun := inducedLeftSection Φ hΦ M
      map_add' := map_add _
      map_smul' := fun r e => (inducedLeftSection_smul Φ hΦ M (Φ.coeff r) e).trans
        (congrArg (operatorSMul ((induceAction X).obj M) · _) (hΦ r)) }
  let s := LinearEquiv.ofBijective l
    ((bijective_inductionSection M hU).comp (inductionOfFrame_bijective Φ hΦ M))
  have hT := (bijective_affinePair p ((forgetAction X).obj ((induceAction X).obj M)) P h hU hW).comp
    ((TensorProduct.congr s (LinearEquiv.refl Γ(X.left, U) Γ(P, W))).trans
      (TensorProduct.comm Γ(X.left, U) _ _)).bijective
  refine (funext fun x => ?_ : ⇑(twistSection (P := P) Φ hΦ M h) = _) ▸ hT
  induction x using TensorProduct.induction_on with
  | zero =>
    simp only [Function.comp_apply, map_zero]
    exact (map_zero _).symm
  | add a b ha hb =>
    simp only [Function.comp_apply, map_add] at ha hb ⊢
    exact (congrArg₂ (· + ·) ha hb).trans (map_add _ _ _).symm
  | tmul e t => rfl

end ConnectionAlong

end SatakeTheory.RankOne.ClassicalLanglands

end
