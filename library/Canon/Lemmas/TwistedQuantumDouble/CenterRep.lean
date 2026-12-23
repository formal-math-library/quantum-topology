/-
Central objects of Vec_G^ω as representations of D^ω G.
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.TensorCat.MignardSchauenburg.MonomialBraiding
import Canon.Lemmas.TwistedQuantumDouble.CenterLineMat
import Canon.RingTheory.HopfAlgebra.YetterDrinfeld.DoubleRep
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The functor from the centre of `Vec_G^ω` to the representations of `D^ω G`

A central object `X` gives a representation of `D^ω G` on the column vectors on its basis:
`e (g, x)` acts as the matrix at the line of degree `x` with only the rows of degree `g` kept. A
morphism acts on column vectors in the opposite direction, so this is a contravariant functor
(`TwistedQuantumDouble.centerRep`), linear and fully faithful.
-/

universe u

open CategoryTheory MonoidalCategory groupCohomology Opposite
open TensorCat TensorCat.VecG TensorCat.DrinfeldCenter

noncomputable section

namespace TwistedQuantumDouble

variable {k : Type u} [Field k] {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ} (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)

/-- The rows of degree `g` of the matrix at the line of degree `x`. -/
def degreeRows (X : DrinfeldCenter (VecG k ω)) (g x : G) : Matrix (centerι X) (centerι X) k :=
  Matrix.of fun i j => if centerDeg X i = g then centerLineMat X x i j else 0

omit [Fintype G] in
/-- The entries of `degreeRows`. -/
theorem degreeRows_apply (X : DrinfeldCenter (VecG k ω)) (g x : G) (i j : centerι X) :
    degreeRows X g x i j = if centerDeg X i = g then centerLineMat X x i j else 0 :=
  rfl

omit [Fintype G] in
/-- The rows multiply as the basis elements of `D^ω G`. -/
theorem degreeRows_mul (X : DrinfeldCenter (VecG k ω)) (g x h y : G) :
    degreeRows X g x * degreeRows X h y =
      if g = x * h * x⁻¹ then (theta (tripleFun ω) g x y : k) • degreeRows X g (x * y) else 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  by_cases hi : centerDeg X i = g
  swap
  · split_ifs <;> simp [degreeRows_apply, hi]
  have hrow : ∀ a, centerLineMat X x i a ≠ 0 → centerDeg X a = x⁻¹ * g * x := fun a ha => by
    rw [← hi, mul_assoc, not_imp_comm.1 (centerLineMat_eq_zero X) ha]
    group
  by_cases hg : g = x * h * x⁻¹
  · rw [if_pos hg, Matrix.smul_apply, degreeRows_apply, if_pos hi, smul_eq_mul, ← hi,
      ← centerLineMat_mul_centerLineMat, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [degreeRows_apply, if_pos rfl, degreeRows_apply]
    by_cases ha : centerLineMat X x i a = 0
    · simp [ha]
    · rw [if_pos (by rw [hrow a ha, hg]; group)]
  · rw [if_neg hg, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [degreeRows_apply, if_pos hi, degreeRows_apply]
    by_cases ha : centerLineMat X x i a = 0
    · simp [ha]
    · rw [if_neg (fun e => hg (by rw [← e, hrow a ha]; group)), mul_zero]

/-- The action of `D^ω G` on the column vectors of a central object. -/
def centerAction (X : DrinfeldCenter (VecG k ω)) :
    TwistedQuantumDouble k G (tripleFun ω) →ₗ[k] Module.End k (centerι X → k) :=
  (e (tripleFun ω)).constr k fun p => Matrix.mulVecLin (degreeRows X p.1 p.2)

omit [Fintype G] in
/-- The action of a basis element. -/
theorem centerAction_e (X : DrinfeldCenter (VecG k ω)) (g x : G) :
    centerAction X (e (tripleFun ω) (g, x)) = Matrix.mulVecLin (degreeRows X g x) :=
  Module.Basis.constr_basis _ _ _ _

/-- The representation on the column vectors of a central object. -/
@[reducible]
def centerRepObj (X : DrinfeldCenter (VecG k ω)) : RepObj (tripleFun ω) hω where
  carrier := centerι X → k
  ρ := centerAction X
  map_mul := by
    intro s t
    refine LinearMap.congr_fun (LinearMap.congr_fun (?_ :
      (mul (tripleFun ω)).compr₂ (centerAction X) =
        (LinearMap.mul k (Module.End k (centerι X → k))).compl₁₂ (centerAction X)
          (centerAction X)) s) t
    refine (e _).ext fun p => (e _).ext fun q => ?_
    obtain ⟨g, x⟩ := p
    obtain ⟨h, y⟩ := q
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      mul, Module.Basis.constr_basis, centerAction_e, Module.End.mul_eq_comp,
      ← Matrix.mulVecLin_mul, degreeRows_mul]
    split_ifs
    · rw [map_smul, centerAction_e]
      refine LinearMap.ext fun v => ?_
      rw [LinearMap.smul_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.smul_mulVec]
    · rw [map_zero, Matrix.mulVecLin_zero]
  map_unit := by
    refine LinearMap.ext fun v => funext fun i => ?_
    simp only [unit, map_sum, LinearMap.sum_apply, Finset.sum_apply, centerAction_e,
      Matrix.mulVecLin_apply, Module.End.one_apply, Matrix.mulVec, dotProduct, degreeRows_apply,
      centerLineMat_one_eq_one hω]
    simp [Finset.sum_ite_irrel, Matrix.one_apply]

variable {hω}

/-- The action of a basis element, in coordinates. -/
theorem op_centerRepObj (X : DrinfeldCenter (VecG k ω)) (g x : G) (v : centerι X → k)
    (i : centerι X) :
    (centerRepObj hω X).op g x v i =
      if centerDeg X i = g then (centerLineMat X x).mulVec v i else 0 := by
  change centerAction X (e (tripleFun ω) (g, x)) v i = _
  rw [centerAction_e]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, degreeRows_apply]
  split_ifs <;> simp

/-- The projection to a degree keeps the coordinates of that degree. -/
theorem proj_centerRepObj (X : DrinfeldCenter (VecG k ω)) (g : G) (v : centerι X → k)
    (i : centerι X) :
    (centerRepObj hω X).proj g v i = if centerDeg X i = g then v i else 0 := by
  rw [RepObj.proj, op_centerRepObj, centerLineMat_one_eq_one hω, Matrix.one_mulVec]

/-- A vector of degree `g` has no coordinates of other degrees. -/
theorem apply_eq_zero_of_proj {X : DrinfeldCenter (VecG k ω)} {g : G} {v : centerι X → k}
    (hv : (centerRepObj hω X).proj g v = v) {i : centerι X} (hi : centerDeg X i ≠ g) :
    v i = 0 := by
  have h := congrFun hv i
  rwa [proj_centerRepObj, if_neg hi, eq_comm] at h

/-- A basis vector is of its degree. -/
theorem proj_single (X : DrinfeldCenter (VecG k ω)) (c : centerι X) :
    (centerRepObj hω X).proj (centerDeg X c) (Pi.single c 1) = Pi.single c 1 := by
  refine funext fun i => ?_
  rw [proj_centerRepObj]
  by_cases hi : i = c
  · subst hi
    rw [if_pos rfl]
  · simp [Pi.single_eq_of_ne hi]

omit [Fintype G] in
/-- The matrix of a morphism of the centre commutes with the rows. -/
theorem centerMat_mul_degreeRows {X Y : DrinfeldCenter (VecG k ω)} (f : X ⟶ Y) (g x : G) :
    centerMat f * degreeRows Y g x = degreeRows X g x * centerMat f := by
  refine Matrix.ext fun i j => ?_
  have key := congrFun (congrFun (mat_mul_centerLineMat f x) i) j
  rw [Matrix.mul_apply, Matrix.mul_apply] at key
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hi : centerDeg X i = g
  · refine Eq.trans ?_ (key.trans ?_)
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [degreeRows_apply]
      by_cases ha : centerDeg Y a = g
      · rw [if_pos ha]
      · rw [if_neg ha, mul_zero]
        refine (mul_eq_zero_of_left ?_ _).symm
        exact mat_eq_zero _ fun h => ha (h.symm.trans hi)
    · exact Finset.sum_congr rfl fun a _ => by rw [degreeRows_apply, if_pos hi]
  · rw [Finset.sum_eq_zero fun a _ => ?_, Finset.sum_eq_zero fun a _ => ?_]
    · rw [degreeRows_apply, if_neg hi, zero_mul]
    · rw [degreeRows_apply]
      by_cases ha : centerDeg Y a = g
      · exact mul_eq_zero_of_left (mat_eq_zero _ fun h => hi (h.trans ha)) _
      · rw [if_neg ha, mul_zero]

variable (hω) in
/-- The contravariant functor from the centre of `Vec_G^ω` to the representations of `D^ω G`. -/
def centerRep : (DrinfeldCenter (VecG k ω))ᵒᵖ ⥤ Rep (tripleFun ω) hω where
  obj X := centerRepObj hω X.unop
  map {X Y} f :=
    ⟨(Matrix.mulVecLin (centerMat f.unop) :
        (centerι X.unop → k) →ₗ[k] (centerι Y.unop → k)),
      RepObj.mem_intertwiners (X := centerRepObj hω X.unop) (Y := centerRepObj hω Y.unop)
        fun g x v => by
          change Matrix.mulVec _ (centerAction X.unop (e (tripleFun ω) (g, x)) v) =
            centerAction Y.unop (e (tripleFun ω) (g, x)) (Matrix.mulVec _ v)
          rw [centerAction_e, centerAction_e, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, centerMat_mul_degreeRows]⟩
  map_id X := Subtype.ext <| LinearMap.ext fun v => by
    change Matrix.mulVec (centerMat (𝟙 X.unop)) v = v
    rw [centerMat, CategoryTheory.Functor.map_id, mat_id, Matrix.one_mulVec]
  map_comp {X Y Z} f g := Subtype.ext <| LinearMap.ext fun v => by
    change Matrix.mulVec (centerMat (g.unop ≫ f.unop)) v =
      Matrix.mulVec (centerMat g.unop) (Matrix.mulVec (centerMat f.unop) v)
    rw [Matrix.mulVec_mulVec, centerMat, Functor.map_comp, mat_comp]

/-- The functor is additive. -/
instance centerRep_additive : (centerRep hω).Additive where
  map_add {X Y f g} := Subtype.ext <| LinearMap.ext fun v => by
    change Matrix.mulVec (centerMat (f.unop + g.unop)) v =
      Matrix.mulVec (centerMat f.unop) v + Matrix.mulVec (centerMat g.unop) v
    exact (congrArg (Matrix.mulVec · v) ((congrArg mat (forget_map_add f.unop g.unop)).trans
      (mat_add _ _))).trans (Matrix.add_mulVec _ _ v)

/-- The functor is linear. -/
theorem centerRep_linear :
    @Functor.Linear k _ _ _ _ _ _ _ (Linear.opLinear k (DrinfeldCenter (VecG k ω))) _
      (centerRep hω) := by
  let _ := Linear.opLinear k (DrinfeldCenter (VecG k ω))
  refine ⟨fun {X Y} f r => Subtype.ext <| LinearMap.ext fun v => ?_⟩
  change Matrix.mulVec (centerMat (r • f.unop)) v = r • Matrix.mulVec (centerMat f.unop) v
  exact (congrArg (Matrix.mulVec · v) ((congrArg mat (forget_map_smul k r f.unop)).trans
    (mat_smul _ _))).trans (Matrix.smul_mulVec _ _ v)

/-- The functor is faithful. -/
instance centerRep_faithful : (centerRep hω).Faithful where
  map_injective {X Y f g} h := by
    refine Quiver.Hom.unop_inj (DrinfeldCenter.hom_ext (mat_injective ?_))
    exact Matrix.ext_of_mulVec_single fun j =>
      LinearMap.congr_fun (congrArg Subtype.val h) (Pi.single j 1)

/-- The functor is full. -/
instance centerRep_full : (centerRep hω).Full where
  map_surjective {X Y} T := by
    classical
    let M : Matrix (centerι Y.unop) (centerι X.unop) k := LinearMap.toMatrix' T.1
    have hM : ∀ v : centerι X.unop → k, M.mulVec v = T.1 v := fun v => LinearMap.congr_fun
      (LinearMap.toMatrix'.symm_apply_apply T.1) v
    have hop : ∀ g x v, T.1 ((centerRepObj hω X.unop).op g x v) =
        (centerRepObj hω Y.unop).op g x (T.1 v) := RepObj.map_op T
    have hdeg : ∀ i j, centerDeg Y.unop i ≠ centerDeg X.unop j → M i j = 0 := fun i j hij => by
      refine (LinearMap.toMatrix'_apply T.1 i j).trans ((congrArg (fun v => T.1 v i)
        (proj_single (hω := hω) X.unop j)).symm.trans ?_)
      exact (congrFun (hop (centerDeg X.unop j) 1 (Pi.single j 1)) i).trans
        ((proj_centerRepObj Y.unop _ _ i).trans (if_neg hij))
    refine ⟨(centerHomOfMat (X := Y.unop) (Y := X.unop) M hdeg fun x => ?_).op,
      Subtype.ext (LinearMap.ext hM)⟩
    refine Matrix.ext_of_mulVec_single fun j => funext fun i => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine Eq.trans ?_ ((((congrFun (hM _) i).trans
      (congrFun (hop (centerDeg Y.unop i) x (Pi.single j 1)) i)).trans
      ((op_centerRepObj Y.unop _ _ _ i).trans (if_pos rfl))).trans
      (congrArg (fun v => Matrix.mulVec _ v i) (hM _).symm))
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [op_centerRepObj]
    by_cases ha : centerDeg X.unop a = centerDeg Y.unop i
    · rw [if_pos ha]
    · rw [if_neg ha]
      exact (mul_eq_zero_of_left (hdeg i a (Ne.symm ha)) _).trans
        (mul_eq_zero_of_left (hdeg i a (Ne.symm ha)) _).symm

end TwistedQuantumDouble
