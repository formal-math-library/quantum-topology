import Canon.Lemmas.Supergeometry.InternalTwist.OfTwist
import Canon.Lemmas.Supergeometry.InternalTwist.TransformationCategory
import Canon.Lemmas.Supergeometry.Line.ConstantTwist
import Canon.Lemmas.Supergeometry.Line.Partition
import Canon.Lemmas.Supergeometry.TensorSheaf.Parameters
import Canon.Lemmas.Supergeometry.TensorSheaf.Scalars

/-!
# Bimodules over the functions from the right

The functions on the parameter space act on every family from the right, by the sign rule, and the
composite of a bimodule over them with the functions is the bimodule itself.

## Main definitions

* `Supermanifold.functionsComposite`: a bimodule as its composite with the functions.
* `Supermanifold.BimoduleSheaf.Composite.tmulOne`: the map `e ↦ e ⊗ 1` to any other composite.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

namespace ModuleSheaf

variable {S' S : Supermanifold.{u}} {f : Supermanifold.Hom S' S} {V V' W : ModuleSheaf S}
  {U : Opens S.space}

theorem smulRight_smulRight (a b : S.functions U) (x : V.sections U) :
    V.smulRight b (V.smulRight a x) = V.smulRight (a * b) x :=
  (V.mulRight.app_smul a x b).symm

/-- Multiplication from the right changes the sign of odd sections that pass odd functions. -/
theorem smulRight_of_hasDegree {a : S.functions U} {x : V.sections U} {p q : ℕ}
    (ha : (S.functions U).parity a = (-1 : ℤ) ^ p • a) (hx : V.HasDegree x q) :
    V.smulRight a x = (-1 : ℤ) ^ (p * q) • a • x := by
  rcases p.even_or_odd with hp | hp
  · rw [hp.neg_one_pow, one_smul] at ha
    rw [(hp.mul_right q).neg_one_pow, one_smul, smulRight_even ha]
  · rw [hp.neg_one_pow, neg_one_smul] at ha
    have h : oddComponent a = a := by
      rw [oddComponent, ha, sub_neg_eq_add, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero,
        one_smul]
    rw [smulRight, h, evenPart, ha, add_neg_cancel, smul_zero, zero_smul, zero_add, hx, pow_mul,
      hp.neg_one_pow, smul_comm]

/-- The right multiplication of a product of sections by a product of functions. -/
theorem Bilinear.smulRight_mul_app (m : Bilinear V V' W) {a : S.functions U} (c : S.functions U)
    (x : V.sections U) {y : V'.sections U} {p q : ℕ}
    (ha : (S.functions U).parity a = (-1 : ℤ) ^ p • a) (hy : V'.HasDegree y q) :
    W.smulRight (a * c) (m.app U x y) =
      (-1 : ℤ) ^ (p * q) • m.app U (V.smulRight a x) (V'.smulRight c y) := by
  rw [← smulRight_smulRight, ← m.app_smulRight, ← m.app_smulRight, ← m.app_smul,
    smulRight_of_hasDegree ha hy, ← smul_assoc, smulRight_smul, smul_assoc, map_zsmul]

/-- Maps of families are semilinear over the functions from the right. -/
theorem Cohomomorphism.app_smulRight {W : ModuleSheaf S'} (ψ : Cohomomorphism f V W)
    (a : S.functions U) (x : V.sections U) :
    ψ.app U (V.smulRight a x) = W.smulRight (f.pullback U a) (ψ.app U x) := by
  rw [smulRight, map_add, ψ.app_smul, ψ.app_smul, ψ.app_parity, map_evenPart, map_oddComponent,
    smulRight]

theorem Operator.app_smulRight (L : Operator V W) (a : S.functions U) (x : V.sections U) :
    L.app U (V.smulRight a x) = W.smulRight a (L.app U x) :=
  L.toCohomomorphism.app_smulRight a x

end ModuleSheaf

variable {S : Supermanifold.{u}} {A : AlgebraSheaf S}

/-- The functions on the parameter space as a family of algebras. -/
def functionsAlgebra (S : Supermanifold.{u}) : AlgebraSheaf S where
  obj := functionsSheaf S
  mul := mulBilinear S
  one := (1 : S.functions ⊤)
  parity_one := map_one (S.functions ⊤).parity
  mul_assoc U x y z := mul_assoc (show S.functions U from x) y z
  one_mul U x := by
    rw [restrict_one]
    exact one_mul (show S.functions U from x)
  mul_one U x := by
    rw [restrict_one]
    exact mul_one (show S.functions U from x)

/-- The functions act on a bimodule from the right by the sign rule. -/
theorem BimoduleSheaf.right_eq_smulRight (N : BimoduleSheaf A (functionsAlgebra S)) (U x a) :
    N.right.app U x a = N.obj.smulRight (show S.functions U from a) x := by
  refine (congrArg (N.right.app U x) (mul_one (show S.functions U from a)).symm).trans
    ((N.right.app_smul (show S.functions U from a) x (1 : S.functions U)).trans ?_)
  exact (congrArg (N.right.app U _) (restrict_one U).symm).trans (N.right_one U _)

/-- A bimodule over the functions, on the right, as its composite with the functions. -/
def functionsComposite (N : BimoduleSheaf A (functionsAlgebra S)) :
    N.Composite (functionsAlgebra S).bimodule where
  bimodule := N
  tmul := N.right
  isComposite :=
    { isTensorOver := by
        refine ⟨fun U x a y => (N.right_mul U x a y).symm, fun W b hb => ?_⟩
        refine ⟨b.applyRight (y := (1 : S.functions ⊤)) (map_one (S.functions ⊤).parity),
          fun U x a => ?_, fun L hL =>
            Operator.ext (funext fun U => LinearMap.ext fun x => ?_)⟩
        · exact (congrArg (b.app U _) (restrict_one U)).trans ((hb U x a (1 : S.functions U)).trans
            (congrArg (b.app U x) (mul_one (show S.functions U from a))))
        · exact ((congrArg (L.app U) (N.right_one U x)).symm.trans (hL U x _))
      left := fun U a x y => N.left_right U a x y
      right := fun U x y a => N.right_mul U x y a }

namespace BimoduleSheaf.Composite

variable {N : BimoduleSheaf A (functionsAlgebra S)} (Q : N.Composite (functionsAlgebra S).bimodule)

/-- The map `e ↦ e ⊗ 1` of a bimodule to a composite with the functions. -/
def tmulOne : Operator N.obj Q.bimodule.obj :=
  Q.tmul.applyRight (y := (1 : S.functions ⊤)) (map_one (S.functions ⊤).parity)

theorem tmulOne_app (U e) : Q.tmulOne.app U e = Q.tmul.app U e (1 : S.functions U) :=
  congrArg (Q.tmul.app U e) (restrict_one U)

theorem tmulOne_left (U a e) :
    Q.tmulOne.app U (N.left.app U a e) = Q.bimodule.left.app U a (Q.tmulOne.app U e) :=
  Q.isComposite.left U a e _

theorem tmul_eq (U e a) : Q.tmul.app U e a = Q.tmulOne.app U (N.right.app U e a) :=
  (congrArg (Q.tmul.app U e) (mul_one (show S.functions U from a)).symm).trans
    ((Q.isComposite.isTensorOver.1 U e a (1 : S.functions U)).symm.trans (Q.tmulOne_app U _).symm)

theorem tmulOne_right (U e a) :
    Q.tmulOne.app U (N.right.app U e a) = Q.bimodule.right.app U (Q.tmulOne.app U e) a :=
  (Q.tmul_eq U e a).symm.trans ((congrArg (Q.tmul.app U e)
    (one_mul (show S.functions U from a)).symm).trans ((Q.isComposite.right U e _ a).trans
      (congrArg (Q.bimodule.right.app U · a) (Q.tmulOne_app U e).symm)))

variable {A' A'' : AlgebraSheaf S} {N' : BimoduleSheaf A' (functionsAlgebra S)}
  {N'' : BimoduleSheaf A'' (functionsAlgebra S)}
  (Q' : N'.Composite (functionsAlgebra S).bimodule)
  (Q'' : N''.Composite (functionsAlgebra S).bimodule)

/-- A bilinear map of composites that multiplies the functions is determined by the bimodules. -/
theorem app_tmulOne (m : Bilinear Q.bimodule.obj Q'.bimodule.obj Q''.bimodule.obj)
    (n : Bilinear N.obj N'.obj N''.obj)
    (h : ∀ U e y e' y' p q, (functionsSheaf S).HasDegree y p → N'.obj.HasDegree e' q →
      m.app U (Q.tmul.app U e y) (Q'.tmul.app U e' y') =
        (-1 : ℤ) ^ (p * q) • Q''.tmul.app U (n.app U e e') ((mulBilinear S).app U y y'))
    (U) (a : N.obj.sections U) (b : N'.obj.sections U) :
    m.app U (Q.tmulOne.app U a) (Q'.tmulOne.app U b) = Q''.tmulOne.app U (n.app U a b) := by
  have key {b q} (hb : N'.obj.HasDegree b q) : m.app U (Q.tmulOne.app U a)
      (Q'.tmulOne.app U b) = Q''.tmulOne.app U (n.app U a b) := by
    have := h U a (1 : S.functions U) b (1 : S.functions U) 0 q
      ((map_one (S.functions U).parity).trans (one_smul ℤ _).symm) hb
    rw [zero_mul, pow_zero, one_smul] at this
    refine (congrArg₂ (m.app U · ·) (Q.tmulOne_app U a) (Q'.tmulOne_app U b)).trans (this.trans ?_)
    exact (congrArg (Q''.tmul.app U _) (mul_one (1 : S.functions U))).trans
      (Q''.tmulOne_app U _).symm
  induction b using induction_parity with
  | h₀ b hb => exact key (q := 0) (hb.trans (one_smul ℤ _).symm)
  | h₁ b hb => exact key (q := 1) (hb.trans (neg_one_smul ℤ _).symm)
  | h b b' hb hb' =>
    exact ((congrArg (m.app U _) (map_add (Q'.tmulOne.app U) b b')).trans (map_add _ _ _)).trans
      ((congrArg₂ (· + ·) hb hb').trans ((map_add (Q''.tmulOne.app U) _ _).symm.trans
        (congrArg (Q''.tmulOne.app U) (map_add (n.app U a) b b').symm)))

end BimoduleSheaf.Composite

end Supermanifold

end
