/-
The representations of D^ω G are braided equivalent to the centre of Vec_G^ω.
-/
import Canon.Lemmas.TensorCat.DualBraidedEquivalence
import Canon.Lemmas.TwistedQuantumDouble.CenterOfLineMat
import Canon.Lemmas.TwistedQuantumDouble.CenterRepBraided
import Canon.Lemmas.TensorCat.VecG.Rigid
import Canon.TensorCat.DrinfeldCenter.Rigid
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# `Rep D^ω G` and the centre of `Vec_G^ω`

For a finite group and a normalized 3-cocycle `ω` every representation of `D^ω G` has a basis of
homogeneous vectors, and in such a basis the action is given by matrices at lines of a central
object: the functor `TwistedQuantumDouble.centerRep` is an equivalence from the opposite of the
centre. The duality of the centre turns it into a braided equivalence with the centre
(`TwistedQuantumDouble.isBraidedEquivalent_rep_drinfeldCenter`).
-/

universe u

open CategoryTheory MonoidalCategory groupCohomology Opposite
open TensorCat TensorCat.VecG TensorCat.DrinfeldCenter

noncomputable section

namespace TwistedQuantumDouble

variable {k : Type u} [Field k] {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ} {hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c}

namespace RepObj

variable (V : RepObj (tripleFun ω) hω)

/-- The vectors of degree `g`. -/
def degreeSpace (g : G) : Submodule k V :=
  LinearMap.range (V.proj g)

/-- A vector of `degreeSpace g` has degree `g`. -/
theorem proj_degreeSpace {g : G} (v : V.degreeSpace g) : V.proj g v = (v : V) := by
  obtain ⟨v, w, rfl⟩ := v
  rw [proj_proj, if_pos rfl]

/-- A representation is the product of its degrees. -/
def degreeEquiv : V ≃ₗ[k] ∀ g, V.degreeSpace g where
  toFun v g := ⟨V.proj g v, v, rfl⟩
  map_add' v w := funext fun g => Subtype.ext (map_add (V.proj g) v w)
  map_smul' c v := funext fun g => Subtype.ext (map_smul (V.proj g) c v)
  invFun f := ∑ g, (f g : V)
  left_inv v := V.sum_proj v
  right_inv f := funext fun g => Subtype.ext (by
    change V.proj g (∑ h, (f h : V)) = (f g : V)
    rw [map_sum, Fintype.sum_eq_single g fun h hh => ?_]
    · exact V.proj_degreeSpace (f g)
    · rw [← V.proj_degreeSpace (f h), proj_proj, if_neg (Ne.symm hh)])

/-- The index of a basis of homogeneous vectors. -/
abbrev HomogeneousIndex : Type :=
  Fin (Fintype.card (Σ g : G, Fin (Module.finrank k (V.degreeSpace g))))

/-- A basis of homogeneous vectors. -/
def homogeneousBasis : Module.Basis V.HomogeneousIndex k V :=
  ((Pi.basis fun g => Module.finBasis k (V.degreeSpace g)).map V.degreeEquiv.symm).reindex
    (Fintype.equivFin _)

/-- The degree of a vector of the homogeneous basis. -/
def homogeneousDeg (i : V.HomogeneousIndex) : G :=
  ((Fintype.equivFin (Σ g : G, Fin (Module.finrank k (V.degreeSpace g)))).symm i).1

/-- The vectors of the homogeneous basis are homogeneous. -/
theorem proj_homogeneousBasis (i : V.HomogeneousIndex) :
    V.proj (V.homogeneousDeg i) (V.homogeneousBasis i) = V.homogeneousBasis i := by
  have h : V.homogeneousBasis i =
      ((Module.finBasis k (V.degreeSpace (V.homogeneousDeg i))
        ((Fintype.equivFin (Σ g : G, Fin (Module.finrank k (V.degreeSpace g)))).symm i).2 :
          V.degreeSpace (V.homogeneousDeg i)) : V) := by
    rw [homogeneousBasis, Module.Basis.reindex_apply, Module.Basis.map_apply, Pi.basis_apply]
    refine (Fintype.sum_eq_single (V.homogeneousDeg i) fun g hg => ?_).trans ?_
    · exact congrArg Subtype.val (Pi.single_eq_of_ne (M := fun g => V.degreeSpace g) hg _)
    · exact congrArg Subtype.val (Pi.single_eq_same _ _)
  rw [h]
  exact V.proj_degreeSpace _

/-- The coordinates of a projection to a degree. -/
theorem repr_proj (g : G) (v : V) (i : V.HomogeneousIndex) :
    V.homogeneousBasis.repr (V.proj g v) i =
      if V.homogeneousDeg i = g then V.homogeneousBasis.repr v i else 0 := by
  classical
  conv_lhs => rw [← V.homogeneousBasis.sum_repr v]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply, Fintype.sum_eq_single i fun j hj => ?_]
  · rw [map_smul, map_smul, proj_of_mem (V.proj_homogeneousBasis i)]
    by_cases h : V.homogeneousDeg i = g
    · rw [if_pos h.symm, if_pos h, Module.Basis.repr_self]
      simp
    · rw [if_neg (Ne.symm h), if_neg h]
      simp
  · rw [map_smul, map_smul, proj_of_mem (V.proj_homogeneousBasis j)]
    by_cases h : g = V.homogeneousDeg j
    · rw [if_pos h, Module.Basis.repr_self]
      simp [Ne.symm hj]
    · rw [if_neg h]
      simp

/-- The action of a group element: the sum of the basis elements over all degrees. -/
def lineOp (x : G) : V →ₗ[k] V :=
  ∑ g, V.op g x

/-- A projection of `lineOp` is the action of a basis element. -/
theorem proj_lineOp (g x : G) (v : V) : V.proj g (V.lineOp x v) = V.op g x v := by
  rw [lineOp, LinearMap.sum_apply, map_sum, Fintype.sum_eq_single g fun h hh => ?_]
  · exact proj_op V g x v
  · rw [← proj_op V h x v, proj_proj, if_neg (Ne.symm hh)]

/-- The entry of `lineOp` in the homogeneous basis. -/
theorem toMatrix_lineOp_apply (x : G) (i j : V.HomogeneousIndex) :
    LinearMap.toMatrix V.homogeneousBasis V.homogeneousBasis (V.lineOp x) i j =
      V.homogeneousBasis.repr (V.op (V.homogeneousDeg i) x (V.homogeneousBasis j)) i := by
  rw [LinearMap.toMatrix_apply, ← V.proj_lineOp, repr_proj, if_pos rfl]

/-- The matrices of `lineOp` in a homogeneous basis are matrices at lines. -/
def lineMatData : LineMatData ω V.HomogeneousIndex where
  deg := V.homogeneousDeg
  N x := LinearMap.toMatrix V.homogeneousBasis V.homogeneousBasis (V.lineOp x)
  eq_zero g i j h := by
    rw [toMatrix_lineOp_apply, op_eq_zero (V.proj_homogeneousBasis j) fun e => h ?_]
    · simp
    · rw [e]
      group
  map_one := by
    have h : V.lineOp 1 = LinearMap.id := LinearMap.ext fun v => by
      rw [lineOp, LinearMap.sum_apply]
      exact V.sum_proj v
    rw [h, LinearMap.toMatrix_id]
  mul_apply g h i j := by
    rw [← LinearMap.toMatrix_comp, toMatrix_lineOp_apply, LinearMap.toMatrix_apply,
      LinearMap.comp_apply]
    conv_lhs =>
      rw [← if_pos (t := V.homogeneousBasis.repr (V.lineOp g (V.lineOp h (V.homogeneousBasis j))) i)
        (e := (0 : k)) (rfl : V.homogeneousDeg i = V.homogeneousDeg i), ← repr_proj, proj_lineOp,
        lineOp, LinearMap.sum_apply, map_sum]
    simp only [op_op]
    rw [Fintype.sum_eq_single (g⁻¹ * V.homogeneousDeg i * g) fun a ha => ?_]
    · rw [if_pos (by group), map_smul, Finsupp.smul_apply, smul_eq_mul]
    · rw [if_neg fun e => ha (by rw [e]; group)]

/-- A representation comes from a central object. -/
def centerRepObjIso : centerRepObj hω (centerOfLineMat V.lineMatData) ≅ V :=
  isoMk (X := centerRepObj hω (centerOfLineMat V.lineMatData)) (Y := V)
    V.homogeneousBasis.equivFun.symm fun g x (v : V.HomogeneousIndex → k) => by
      refine (LinearEquiv.symm_apply_eq _).2 (funext fun (i : V.HomogeneousIndex) => ?_)
      refine (op_centerRepObj (centerOfLineMat V.lineMatData) g x v i).trans ?_
      rw [← proj_lineOp]
      change _ = V.homogeneousBasis.repr
        (V.proj g (V.lineOp x (V.homogeneousBasis.equivFun.symm v))) i
      refine Eq.trans ?_ (V.repr_proj _ _ _).symm
      by_cases hi : V.homogeneousDeg i = g
      swap
      · exact (if_neg hi).trans (if_neg hi).symm
      refine (if_pos hi).trans (Eq.trans ?_ (if_pos hi).symm)
      rw [← LinearMap.toMatrix_mulVec_repr V.homogeneousBasis V.homogeneousBasis]
      change ∑ j : V.HomogeneousIndex, centerLineMat (centerOfLineMat V.lineMatData) x i j * v j =
        ∑ j : V.HomogeneousIndex,
          LinearMap.toMatrix V.homogeneousBasis V.homogeneousBasis (V.lineOp x) i j *
            V.homogeneousBasis.repr (V.homogeneousBasis.equivFun.symm v) j
      refine Finset.sum_congr rfl fun j _ => congrArg₂ (fun a b : k => a * b) ?_ ?_
      · exact centerLineMat_centerOfLineMat V.lineMatData x i j
      · exact (congrFun (V.homogeneousBasis.equivFun.apply_symm_apply v) j).symm

end RepObj

/-- Every representation comes from a central object. -/
instance centerRep_essSurj : (centerRep hω).EssSurj where
  mem_essImage V :=
    ⟨op (centerOfLineMat (RepObj.lineMatData V)), ⟨RepObj.centerRepObjIso V⟩⟩

/-- The functor to the representations of `D^ω G` is an equivalence. -/
instance centerRep_isEquivalence : (centerRep hω).IsEquivalence where

/-- `Rep D^ω G` is braided equivalent to the Drinfeld centre of `Vec_G^ω`. -/
theorem isBraidedEquivalent_rep_drinfeldCenter
    (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c) :
    IsBraidedEquivalent k (Rep (tripleFun ω) hω) (DrinfeldCenter (VecG k ω)) := by
  let _ := Linear.opLinear k (DrinfeldCenter (VecG k ω))
  have := centerRep_linear (hω := hω)
  have h : IsBraidedEquivalent k (DrinfeldCenter (VecG k ω))ᵒᵖ (Rep (tripleFun ω) hω) :=
    ⟨centerRep hω, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩
  exact h.symm.trans (isBraidedEquivalent_op (DrinfeldCenter (VecG k ω)) k)

end TwistedQuantumDouble
