import Canon.Models.ConformalNet.ConstantDefect
import Canon.Lemmas.ConformalNet.SmallNets

/-!
# A character of `ℂ²`, and all operators on the plane as a defect

Models for the tests of fusion of defects over the trivial net.

## Main definitions

* `ConformalNet.Constant.character`: the character of `ℂ²` at the first coordinate.
* `ConformalNet.Constant.full`: all operators on the plane between trivial nets, transposed by
  the embeddings that reverse the orientation.
* `ConformalNet.Constant.toFull`: the inclusion of the diagonal operators in all operators.
-/

noncomputable section

namespace ConformalNet.Constant

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule
open scoped InnerProductSpace

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The entry at the first coordinate. -/
def entry (x : diagAlgebra.Elements) : ℂ :=
  (show StandardForm.C2 from
    (x.1 : StandardForm.C2 →L[ℂ] StandardForm.C2) (EuclideanSpace.single 0 1)) 0

/-- The entry of a diagonal operator. -/
theorem entry_eq {x : diagAlgebra.Elements} {d : Fin 2 → ℂ}
    (h : (x.1 : StandardForm.C2 →L[ℂ] StandardForm.C2) = StandardForm.diagOp d) :
    entry x = d 0 := by
  rw [entry, h]
  exact (StandardForm.diagOp_apply d _ 0).trans (by simp)

/-- The entry of the unit. -/
theorem entry_one : entry 1 = 1 := by
  show (EuclideanSpace.single 0 1 : StandardForm.C2) 0 = 1
  simp

/-- The entry is multiplicative. -/
theorem entry_mul (x y : diagAlgebra.Elements) : entry (x * y) = entry x * entry y := by
  obtain ⟨a, ha⟩ := StandardForm.exists_eq_diagOp x.2
  obtain ⟨b, hb⟩ := StandardForm.exists_eq_diagOp y.2
  rw [entry_eq ha, entry_eq hb]
  show (show StandardForm.C2 from (x.1 : StandardForm.C2 →L[ℂ] StandardForm.C2)
    ((y.1 : StandardForm.C2 →L[ℂ] StandardForm.C2) (EuclideanSpace.single 0 1))) 0 = _
  rw [ha, hb]
  refine (StandardForm.diagOp_apply a _ 0).trans ?_
  exact congrArg (a 0 * ·) ((StandardForm.diagOp_apply b _ 0).trans (by simp))

/-- The entry of an adjoint. -/
theorem entry_star (x : diagAlgebra.Elements) : entry (star x) = star (entry x) := by
  let T : StandardForm.C2 →L[ℂ] StandardForm.C2 := x.1
  let e : StandardForm.C2 := EuclideanSpace.single 0 1
  show ContinuousLinearMap.adjoint T e 0 = star (T e 0)
  have he : ∀ u : StandardForm.C2, inner ℂ e u = u 0 := fun u => by
    simp [e, EuclideanSpace.inner_single_left]
  rw [← he, ← he, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (T e) e]
  rfl

/-- The character of `ℂ²` at the first coordinate. -/
def character : NormalStarAlgHom diagAlgebra.alg scalarAlgebra.alg where
  toStarAlgHom :=
    { toFun := fun x => entry x • (1 : scalarAlgebra.Elements)
      map_one' := by rw [entry_one]; exact one_smul ℂ _
      map_mul' := fun x y => by rw [entry_mul, smul_mul_smul_comm, one_mul]
      map_zero' := by
        rw [show entry 0 = 0 from rfl]
        exact zero_smul ℂ _
      map_add' := fun x y => by
        rw [show entry (x + y) = entry x + entry y from rfl]
        exact add_smul _ _ _
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          show entry (c • 1) = c by
            rw [show entry (c • 1) = c * entry 1 from rfl, entry_one, mul_one]]
      map_star' := fun x => by rw [entry_star, star_smul, star_one] }
  isNormal := by
    refine ⟨fun x => ?_, fun x _ => ?_⟩
    · show ‖entry x • (1 : ℂ →L[ℂ] ℂ)‖ ≤ ‖(x.1 : StandardForm.C2 →L[ℂ] StandardForm.C2)‖
      rw [norm_smul, norm_one, mul_one]
      refine (PiLp.norm_apply_le _ _).trans
        (((x.1 : StandardForm.C2 →L[ℂ] StandardForm.C2).le_opNorm _).trans_eq ?_)
      refine (congrArg (_ * ·) ?_).trans (mul_one _)
      exact (PiLp.norm_single 2 (fun _ => ℂ) (0 : Fin 2) (1 : ℂ)).trans norm_one
    · rw [ContinuousLinearMapWOT.tendsto_iff_forall_dual_apply_tendsto]
      intro v φ
      show Filter.Tendsto (fun y : diagAlgebra.Elements => φ (entry y • v)) _
        (nhds (φ (entry x • v)))
      simp only [map_smul, smul_eq_mul]
      refine Filter.Tendsto.mul_const _ ?_
      exact (((ContinuousLinearMapWOT.continuous_dual_apply (σ := RingHom.id ℂ)
        (EuclideanSpace.single 0 1 : StandardForm.C2)
        (EuclideanSpace.proj (0 : Fin 2) : StandardForm.C2 →L[ℂ] ℂ)).tendsto (toWOT x)).comp
          (Filter.tendsto_comap (f :=
            (toWOT : diagAlgebra.Elements → StandardForm.C2 →WOT[ℂ] StandardForm.C2)))).mono_left
              inf_le_left

/-- The character is the identity on scalars. -/
theorem character_unitMap (x : scalarAlgebra.Elements) :
    character.toStarAlgHom (unitMap diagAlgebra x) = x := by
  show character.toStarAlgHom (coeff x • 1) = x
  rw [map_smul, map_one]
  exact (eq_smul_one x).symm

/-- All operators on the plane as a defect between trivial nets. -/
def full : BicolouredNet Net.trivial Net.trivial where
  alg _ := SmallNets.planeAlg
  map {I J} _ := SmallNets.transposeMap (xor I.positive J.positive)
  white _ := unitMap SmallNets.planeAlg
  black _ := unitMap SmallNets.planeAlg
  map_oriented {I J} f := by
    refine ⟨Subtype.ext (SmallNets.transposePower_one _),
      fun x => Subtype.ext (SmallNets.transposePower_star _ x.1), fun h x y => ?_, fun h x y => ?_,
      isNormalMap_of_finiteDimensional (H := Plane.Space) (K := Plane.Space)
        ((SmallNets.transposePower _).comp
          (allOperators Plane.Space).toStarSubalgebra.subtype.toAlgHom.toLinearMap)
        fun x => SmallNets.norm_transposePower_le _ x.1⟩
    · rw [show xor I.positive J.positive = false by rw [show I.positive = J.positive from h]; simp]
      rfl
    · rw [show xor I.positive J.positive = true by
        simpa [BiInterval.Emb.IsPreserving] using h]
      exact Subtype.ext (Plane.transpose_mul x.1 y.1)
  white_oriented _ := isOrientedHom_unitMap _ _
  black_oriented _ := isOrientedHom_unitMap _ _
  map_injective _ _ _ h :=
    Subtype.ext (SmallNets.transposePower_injective _ (congrArg Subtype.val h))
  map_id I x := by rw [Bool.xor_self]; rfl
  map_comp {I J K} _ _ x := Subtype.ext (by
    show SmallNets.transposePower _ x.1 =
      SmallNets.transposePower _ (SmallNets.transposePower _ x.1)
    refine Eq.trans ?_ (SmallNets.transposePower_transposePower _ _ x.1).symm
    cases I.positive <;> cases J.positive <;> cases K.positive <;> rfl)
  white_comp _ _ _ := rfl
  black_comp _ _ _ := rfl
  map_white f _ x := Subtype.ext (by
    show coeff x • (1 : Plane.Space →L[ℂ] Plane.Space) =
      SmallNets.transposePower _ (coeff x • 1)
    rw [map_smul, SmallNets.transposePower_one])
  map_black f _ x := Subtype.ext (by
    show coeff x • (1 : Plane.Space →L[ℂ] Plane.Space) =
      SmallNets.transposePower _ (coeff x • 1)
    rw [map_smul, SmallNets.transposePower_one])

/-- The inclusion of the diagonal operators in all operators. -/
def toFull : NormalStarAlgHom diagAlgebra.alg SmallNets.planeAlg.alg where
  toStarAlgHom := diagRep.codRestrict _ fun _ => mem_allOperators _
  isNormal := StandardForm.diagStd.rep_normal

/-- Transposition fixes the diagonal operators. -/
theorem transposePower_diag (b : Bool) (x : diagAlgebra.Elements) :
    SmallNets.transposePower b (diagRep x) = diagRep x := by
  cases b
  · rfl
  · obtain ⟨d, hd⟩ := StandardForm.exists_eq_diagOp x.2
    show Plane.transpose x.1 = x.1
    rw [hd]
    show Plane.op (Plane.mat (StandardForm.diagOp d)).transpose = StandardForm.diagOp d
    rw [show StandardForm.diagOp d = Plane.op (Matrix.diagonal d) from rfl, Plane.mat_op,
      Matrix.diagonal_transpose]

end ConformalNet.Constant

end
