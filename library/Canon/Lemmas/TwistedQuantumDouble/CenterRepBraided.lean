/-
The functor from the centre of Vec_G^ω to the representations of D^ω G is braided.
-/
import Canon.Lemmas.DrinfeldCenter.Forget
import Canon.Lemmas.TwistedQuantumDouble.CenterRep
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The braided structure of the functor to the representations of `D^ω G`

The column vectors of a tensor product of central objects are the tensor products of the column
vectors. With this comparison the contravariant functor `TwistedQuantumDouble.centerRep` is
braided (`TwistedQuantumDouble.centerRepBraided`): the coproduct scalar `γ` is that of the
half-braiding of a tensor product, the associator is transposed and inverted, and the action of
the R-matrix followed by the swap is the transpose of a braiding.
-/

universe u

open CategoryTheory MonoidalCategory groupCohomology Opposite TensorProduct
open TensorCat TensorCat.VecG TensorCat.DrinfeldCenter

noncomputable section

namespace TwistedQuantumDouble

/-- The functions on a product are the tensor products of the functions on the factors. -/
def funTensorEquiv (k : Type*) [Field k] (ι κ : Type*) [Fintype ι] [Fintype κ] :
    (ι → k) ⊗[k] (κ → k) ≃ₗ[k] (ι × κ → k) :=
  ((Pi.basisFun k ι).tensorProduct (Pi.basisFun k κ)).equivFun

/-- The function of a tensor of functions. -/
theorem funTensorEquiv_tmul {k : Type*} [Field k] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → k) (w : κ → k) (p : ι × κ) :
    funTensorEquiv k ι κ (v ⊗ₜ w) p = v p.1 * w p.2 := by
  obtain ⟨i, j⟩ := p
  simp [funTensorEquiv, mul_comm]

variable {k : Type u} [Field k] {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ} {hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c}

/-- The comparison of column vectors respects the action. -/
theorem funTensorEquiv_op (X Y : DrinfeldCenter (VecG k ω)) (g x : G)
    (t : (centerι X → k) ⊗[k] (centerι Y → k)) :
    funTensorEquiv k (centerι X) (centerι Y)
        (((centerRepObj hω X).tensor (centerRepObj hω Y)).op g x t) =
      (centerRepObj hω (X ⊗ Y)).op g x (funTensorEquiv k (centerι X) (centerι Y) t) := by
  classical
  refine LinearMap.congr_fun (f := (funTensorEquiv k (centerι X) (centerι Y)).toLinearMap ∘ₗ
      ((centerRepObj hω X).tensor (centerRepObj hω Y)).op g x)
    (g := ((centerRepObj hω (X ⊗ Y)).op g x) ∘ₗ
      (funTensorEquiv k (centerι X) (centerι Y)).toLinearMap) ?_ t
  refine ((Pi.basisFun k (centerι X)).tensorProduct (Pi.basisFun k (centerι Y))).ext fun p =>
    funext fun q => ?_
  obtain ⟨c, d⟩ := p
  obtain ⟨a, b⟩ := q
  rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [RepObj.op_tensor_tmul (proj_single X c) (proj_single Y d)]
  refine Eq.trans ?_ (op_centerRepObj (X ⊗ Y) g x _ (a, b)).symm
  have hR : (centerLineMat (X ⊗ Y) x).mulVec
      (funTensorEquiv k (centerι X) (centerι Y) (Pi.single c 1 ⊗ₜ Pi.single d 1)) (a, b) =
      centerLineMat (X ⊗ Y) x (a, b) (c, d) := by
    refine (Fintype.sum_eq_single (c, d) fun p hp => ?_).trans ?_
    · obtain ⟨c', d'⟩ := p
      refine mul_eq_zero_of_right _ ((funTensorEquiv_tmul _ _ (c', d')).trans ?_)
      by_cases hc : c' = c
      · have hd : d' ≠ d := fun hd => hp (by rw [hc, hd])
        exact mul_eq_zero_of_right _ (Pi.single_eq_of_ne hd _)
      · exact mul_eq_zero_of_left (Pi.single_eq_of_ne hc _) _
    · refine (congrArg (_ * ·) (funTensorEquiv_tmul _ _ (c, d))).trans ?_
      rw [show Pi.single (M := fun _ : centerι X => k) c 1 c = 1 from Pi.single_eq_same c 1,
        show Pi.single (M := fun _ : centerι Y => k) d 1 d = 1 from Pi.single_eq_same d 1,
        mul_one, mul_one]
      rfl
  rw [centerLineMat_tensor_apply] at hR
  refine Eq.trans ?_ (ite_congr rfl (fun _ => hR) fun _ => rfl).symm
  change _ = if centerDeg X a * centerDeg Y b = g then _ else 0
  by_cases hA : centerDeg X a * x = x * centerDeg X c
  swap
  · rw [centerLineMat_eq_zero X hA, zero_mul, mul_zero, ite_self]
    by_cases hg : g = x * (centerDeg X c * centerDeg Y d) * x⁻¹
    · rw [if_pos hg, map_smul, Pi.smul_apply, funTensorEquiv_tmul, op_centerRepObj,
        if_neg fun e => hA (by rw [e]; group), zero_mul, smul_zero]
    · rw [if_neg hg, map_zero, Pi.zero_apply]
  by_cases hB : centerDeg Y b * x = x * centerDeg Y d
  swap
  · rw [centerLineMat_eq_zero Y hB, mul_zero, mul_zero, ite_self]
    by_cases hg : g = x * (centerDeg X c * centerDeg Y d) * x⁻¹
    · rw [if_pos hg, map_smul, Pi.smul_apply, funTensorEquiv_tmul,
        op_centerRepObj (X := Y), if_neg fun e => hB (by rw [e]; group), mul_zero, smul_zero]
    · rw [if_neg hg, map_zero, Pi.zero_apply]
  have hA' : x * centerDeg X c * x⁻¹ = centerDeg X a := by rw [← hA]; group
  have hB' : x * centerDeg Y d * x⁻¹ = centerDeg Y b := by rw [← hB]; group
  have hg' : x * (centerDeg X c * centerDeg Y d) * x⁻¹ = centerDeg X a * centerDeg Y b := by
    rw [← hA', ← hB']; group
  rw [hg']
  by_cases hg : g = centerDeg X a * centerDeg Y b
  · rw [if_pos hg, if_pos hg.symm, map_smul, Pi.smul_apply, funTensorEquiv_tmul, op_centerRepObj,
      op_centerRepObj (X := Y), if_pos hA'.symm, if_pos hB'.symm, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one, hA', hB', smul_eq_mul]
    refine congrArg₂ (· * ·) (congrArg Units.val ?_) rfl
    have ha : x⁻¹ * centerDeg X a * x = centerDeg X c := by rw [← hA']; group
    have hb : x⁻¹ * centerDeg Y b * x = centerDeg Y d := by rw [← hB']; group
    simp only [gamma, tripleFun, ha, hb]
    exact mul_right_comm _ _ _
  · rw [if_neg hg, if_neg (Ne.symm hg), map_zero, Pi.zero_apply]

/-- The comparison of the unit. -/
def centerRepUnitIso :
    RepObj.trivial (tripleFun ω) hω ≅
      centerRepObj hω (𝟙_ (DrinfeldCenter (VecG k ω))) :=
  RepObj.isoMk (X := RepObj.trivial (tripleFun ω) hω)
    (Y := centerRepObj hω (𝟙_ (DrinfeldCenter (VecG k ω))))
    (LinearEquiv.funUnique PUnit k k).symm fun g x (c : k) => funext fun i => by
      refine Eq.trans ?_ (op_centerRepObj _ g x _ i).symm
      change (RepObj.trivial (tripleFun ω) hω).op g x c = _
      rw [RepObj.op_trivial]
      change _ = if (1 : G) = g then _ else 0
      by_cases hg : g = 1
      · rw [if_pos hg, if_pos hg.symm]
        refine Eq.symm ?_
        simp only [Matrix.mulVec, dotProduct]
        refine (Fintype.sum_eq_single (M := k)
          (PUnit.unit : centerι (𝟙_ (DrinfeldCenter (VecG k ω))))
          fun q hq => absurd rfl hq).trans ?_
        exact (congrArg (· * _) (centerLineMat_tensorUnit hω x i PUnit.unit)).trans (one_mul _)
      · rw [if_neg hg, if_neg (Ne.symm hg)]

/-- The comparison of tensor products. -/
def centerRepTensorIso (X Y : DrinfeldCenter (VecG k ω)) :
    (centerRepObj hω X).tensor (centerRepObj hω Y) ≅ centerRepObj hω (X ⊗ Y) :=
  RepObj.isoMk (X := (centerRepObj hω X).tensor (centerRepObj hω Y))
    (Y := centerRepObj hω (X ⊗ Y)) (funTensorEquiv k (centerι X) (centerι Y))
    (funTensorEquiv_op X Y)

omit [Fintype G] [DecidableEq G] in
/-- The matrix of a whiskering of a morphism of the centre on the right, applied to a tensor. -/
theorem centerMat_whiskerRight_mulVec {X X' : DrinfeldCenter (VecG k ω)} (f : X' ⟶ X)
    (Z : DrinfeldCenter (VecG k ω)) (v : centerι X → k) (w : centerι Z → k)
    (i : centerι X') (z : centerι Z) :
    (centerMat (f ▷ Z)).mulVec (funTensorEquiv k (centerι X) (centerι Z) (v ⊗ₜ w)) (i, z) =
      (centerMat f).mulVec v i * w z := by
  classical
  refine (Fintype.sum_prod_type _).trans ((Finset.sum_congr rfl fun a _ => ?_).trans
    (Finset.sum_mul _ _ _).symm)
  refine (Fintype.sum_eq_single z fun b hb => ?_).trans ?_
  · exact mul_eq_zero_of_left ((mat_whiskerRight_apply ((DrinfeldCenter.forget _).map f) _ i a z
      b).trans (mul_eq_zero_of_right _ (if_neg (Ne.symm hb)))) _
  · refine (congrArg₂ (· * ·) ((mat_whiskerRight_apply ((DrinfeldCenter.forget _).map f) _ i a z
      z).trans ((congrArg (_ * ·) (if_pos rfl)).trans (mul_one _)))
      (funTensorEquiv_tmul v w (a, z))).trans ?_
    exact (mul_assoc _ _ _).symm

omit [Fintype G] [DecidableEq G] in
/-- The matrix of a whiskering of a morphism of the centre on the left, applied to a tensor. -/
theorem centerMat_whiskerLeft_mulVec (Z : DrinfeldCenter (VecG k ω))
    {X X' : DrinfeldCenter (VecG k ω)} (f : X' ⟶ X) (w : centerι Z → k) (v : centerι X → k)
    (z : centerι Z) (i : centerι X') :
    (centerMat (Z ◁ f)).mulVec (funTensorEquiv k (centerι Z) (centerι X) (w ⊗ₜ v)) (z, i) =
      w z * (centerMat f).mulVec v i := by
  classical
  refine (Fintype.sum_prod_type _).trans ((Fintype.sum_eq_single z fun b hb =>
    Finset.sum_eq_zero fun a _ => ?_).trans ?_)
  · exact mul_eq_zero_of_left ((mat_whiskerLeft_apply _ ((DrinfeldCenter.forget _).map f) z b i
      a).trans (mul_eq_zero_of_left (if_neg (Ne.symm hb)) _)) _
  · refine (Finset.sum_congr rfl fun a _ => ?_).trans (Finset.mul_sum _ _ _).symm
    refine (congrArg₂ (· * ·) ((mat_whiskerLeft_apply _ ((DrinfeldCenter.forget _).map f) z z i
      a).trans ((congrArg (· * _) (if_pos rfl)).trans (one_mul _)))
      (funTensorEquiv_tmul w v (z, a))).trans ?_
    exact mul_left_comm _ _ _

variable (hω) in
/-- The unit and tensor comparisons of the functor. -/
def centerRepCoreMonoidal : (centerRep hω).CoreMonoidal where
  εIso := centerRepUnitIso
  μIso X Y := centerRepTensorIso X.unop Y.unop
  μIso_hom_natural_left f Z := Subtype.ext <| TensorProduct.ext' fun v w => funext fun p => by
    obtain ⟨i, z⟩ := p
    exact (funTensorEquiv_tmul _ w (i, z)).trans
      (centerMat_whiskerRight_mulVec f.unop Z.unop v w i z).symm
  μIso_hom_natural_right Z f := Subtype.ext <| TensorProduct.ext' fun w v => funext fun p => by
    obtain ⟨z, i⟩ := p
    exact (funTensorEquiv_tmul w _ (z, i)).trans
      (centerMat_whiskerLeft_mulVec Z.unop f.unop w v z i).symm
  associativity X Y Z := Subtype.ext <| RepObj.tensor_ext₃ fun a b c (v : centerι X.unop → k)
      (w : centerι Y.unop → k) (z : centerι Z.unop → k)
      (hv : (centerRepObj hω X.unop).proj a v = v) (hw : (centerRepObj hω Y.unop).proj b w = w)
      (hz : (centerRepObj hω Z.unop).proj c z = z) =>
    funext fun (p : centerι X.unop × centerι Y.unop × centerι Z.unop) => by
      classical
      obtain ⟨i, j, l⟩ := p
      change (centerMat (α_ X.unop Y.unop Z.unop).inv).mulVec
          (funTensorEquiv k _ _ (funTensorEquiv k _ _ (v ⊗ₜ w) ⊗ₜ z)) (i, j, l) =
        funTensorEquiv k (centerι X.unop) (centerι Y.unop × centerι Z.unop)
          (TensorProduct.map LinearMap.id (funTensorEquiv k _ _).toLinearMap
            (RepObj.associatorEquiv (centerRepObj hω X.unop) (centerRepObj hω Y.unop)
              (centerRepObj hω Z.unop) ((v ⊗ₜ w) ⊗ₜ z))) (i, j, l)
      rw [RepObj.associatorEquiv_tmul hv hw hz, map_smul, map_smul, Pi.smul_apply,
        TensorProduct.map_tmul, LinearMap.id_apply, funTensorEquiv_tmul, LinearEquiv.coe_coe,
        funTensorEquiv_tmul, smul_eq_mul]
      have hα : ∀ q, centerMat (α_ X.unop Y.unop Z.unop).inv (i, j, l) q =
          mat (α_ ((DrinfeldCenter.forget (VecG k ω)).obj X.unop)
            ((DrinfeldCenter.forget (VecG k ω)).obj Y.unop)
            ((DrinfeldCenter.forget (VecG k ω)).obj Z.unop)).inv (i, j, l) q := fun q =>
        congrArg (fun f => mat f (i, j, l) q) (forget_map_associator_inv _ _ _)
      refine (Fintype.sum_eq_single ((i, j), l) fun q hq => mul_eq_zero_of_left
        (((hα q).trans (mat_associator_inv _ _ _ _ _)).trans (if_neg (Ne.symm hq))) _).trans ?_
      refine (congrArg₂ (· * ·) (((hα _).trans (mat_associator_inv _ _ _ _ _)).trans (if_pos rfl))
        ((funTensorEquiv_tmul _ z ((i, j), l)).trans
          (congrArg (· * z l) (funTensorEquiv_tmul v w (i, j))))).trans ?_
      by_cases hi : centerDeg X.unop i = a
      swap
      · simp [apply_eq_zero_of_proj hv hi]
      by_cases hj : centerDeg Y.unop j = b
      swap
      · simp [apply_eq_zero_of_proj hw hj]
      by_cases hl : centerDeg Z.unop l = c
      swap
      · simp [apply_eq_zero_of_proj hz hl]
      rw [← hi, ← hj, ← hl]
      exact congrArg (_ * ·) (mul_assoc _ _ _)
  left_unitality X := Subtype.ext <| TensorProduct.ext' fun (c : k) (v : centerι X.unop → k) =>
    funext fun (i : centerι X.unop) => by
    classical
    change (TensorProduct.lid k (centerι X.unop → k) (c ⊗ₜ v)) i =
      (centerMat (λ_ X.unop).inv).mulVec
        (funTensorEquiv k _ _ ((LinearEquiv.funUnique PUnit k k).symm c ⊗ₜ v)) i
    have hl : ∀ q, centerMat (λ_ X.unop).inv i q =
        mat (λ_ ((DrinfeldCenter.forget (VecG k ω)).obj X.unop)).inv i q := fun q =>
      congrArg (fun f => mat f i q) (forget_map_leftUnitor_inv _)
    refine Eq.symm ((Fintype.sum_eq_single (PUnit.unit, i) fun q hq =>
      mul_eq_zero_of_left (((hl q).trans (mat_leftUnitor_inv _ _ _)).trans
        (if_neg (Ne.symm hq))) _).trans ?_)
    refine (congrArg₂ (· * ·) (((hl _).trans (mat_leftUnitor_inv _ _ _)).trans (if_pos rfl))
      (funTensorEquiv_tmul _ v (PUnit.unit, i))).trans ?_
    exact (congrArg (fun u : kˣ => (u : k) * (c * v i)) (hω.2 1 _)).trans (by simp)
  right_unitality X := Subtype.ext <| TensorProduct.ext' fun (v : centerι X.unop → k) (c : k) =>
    funext fun (i : centerι X.unop) => by
    classical
    change (TensorProduct.rid k (centerι X.unop → k) (v ⊗ₜ c)) i =
      (centerMat (ρ_ X.unop).inv).mulVec
        (funTensorEquiv k _ _ (v ⊗ₜ (LinearEquiv.funUnique PUnit k k).symm c)) i
    have hr : ∀ q, centerMat (ρ_ X.unop).inv i q =
        mat (ρ_ ((DrinfeldCenter.forget (VecG k ω)).obj X.unop)).inv i q := fun q =>
      congrArg (fun f => mat f i q) (forget_map_rightUnitor_inv _)
    refine Eq.symm ((Fintype.sum_eq_single (i, PUnit.unit) fun q hq =>
      mul_eq_zero_of_left (((hr q).trans (mat_rightUnitor_inv _ _ _)).trans
        (if_neg (Ne.symm hq))) _).trans ?_)
    refine (congrArg₂ (· * ·) (((hr _).trans (mat_rightUnitor_inv _ _ _)).trans (if_pos rfl))
      (funTensorEquiv_tmul v _ (i, PUnit.unit))).trans ?_
    exact (congrArg (fun u : kˣ => ((u⁻¹ : kˣ) : k) * (v i * c)) (hω.2 _ 1)).trans
      (by simp [mul_comm])

/-- The functor is monoidal. -/
instance centerRepMonoidal : (centerRep hω).Monoidal :=
  (centerRepCoreMonoidal hω).toMonoidal

/-- The functor is braided. -/
instance centerRepBraided : (centerRep hω).Braided where
  braided X Y := Subtype.ext <| RepObj.tensor_ext fun a b (v : centerι X.unop → k)
      (w : centerι Y.unop → k) (hv : (centerRepObj hω X.unop).proj a v = v)
      (hw : (centerRepObj hω Y.unop).proj b w = w) =>
    funext fun (p : centerι Y.unop × centerι X.unop) => by
    obtain ⟨i, x⟩ := p
    change (centerMat (β_ Y.unop X.unop).hom).mulVec (funTensorEquiv k _ _ (v ⊗ₜ w)) (i, x) =
      funTensorEquiv k (centerι Y.unop) (centerι X.unop)
        (RepObj.braidingEquiv (centerRepObj hω X.unop) (centerRepObj hω Y.unop) (v ⊗ₜ w)) (i, x)
    rw [RepObj.braidingEquiv_tmul hv hw, funTensorEquiv_tmul, op_centerRepObj]
    refine (Fintype.sum_prod_type _).trans ((Fintype.sum_eq_single x fun x' hx =>
      Finset.sum_eq_zero fun j _ => ?_).trans ?_)
    · exact mul_eq_zero_of_left
        ((centerMat_braiding Y.unop X.unop i x x' j).trans (if_neg (Ne.symm hx))) _
    refine (Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·)
      ((centerMat_braiding Y.unop X.unop i x x j).trans (if_pos rfl))
      (funTensorEquiv_tmul v w (x, j))).trans ?_
    by_cases hx : centerDeg X.unop x = a
    swap
    · rw [apply_eq_zero_of_proj hv hx, mul_zero]
      exact Finset.sum_eq_zero fun j _ => by
        simp [show v x = 0 from apply_eq_zero_of_proj hv hx]
    rw [hx]
    by_cases hi : centerDeg Y.unop i = a * b * a⁻¹
    · rw [if_pos hi, Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    · rw [if_neg hi, zero_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : centerDeg Y.unop j = b
      · refine mul_eq_zero_of_left (centerLineMat_eq_zero _ fun e => hi ?_) _
        rw [← hj, ← e]
        group
      · rw [apply_eq_zero_of_proj hw hj, mul_zero, mul_zero]

end TwistedQuantumDouble
