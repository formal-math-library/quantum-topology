/-
Values of functions of two points in terms of linear forms.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.Invariance
import Canon.Lemmas.StatementNotions.CommutingPairs.LieForms
import Canon.Lemmas.StatementNotions.CommutingPairs.TangentBracket
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Functions of two points and linear forms

The linear forms on the functions of an affine group are an algebra under convolution; it contains
the complex points and the tangent vectors at the unit.  A function of two points gives a linear
form on the tensor square of this algebra.  If the two points are products of complex points with
exponentials of tangent vectors, the value of the function is a sum of values of the linear form at
products of powers of the tangent vectors.

## Main definitions and results

* `StatementNotions.CommutingPairs.FormAlgebra`: the algebra of linear forms.
* `StatementNotions.CommutingPairs.pairValue`: the linear form of a function of two points.
* `StatementNotions.CommutingPairs.productMap_eq_sum`: the value at a pair of points.
* `StatementNotions.CommutingPairs.pairValue_add_mul`: the linear form of an invariant function.
* `StatementNotions.CommutingPairs.pairValue_eq_zero`: functions that vanish on a torus.
-/

noncomputable section

open AffineGroup HopfAlgebra TensorProduct

namespace StatementNotions.CommutingPairs

variable (H : Type) [CommRing H] [HopfAlgebra ℂ H]

/-- The algebra of linear forms on the functions of an affine group, with the convolution as
product. -/
def FormAlgebra : Type := WithConv (H →ₗ[ℂ] ℂ)

instance : Ring (FormAlgebra H) := inferInstanceAs (Ring (WithConv (H →ₗ[ℂ] ℂ)))

instance : Algebra ℂ (FormAlgebra H) := inferInstanceAs (Algebra ℂ (WithConv (H →ₗ[ℂ] ℂ)))

variable {H}

/-- The linear form of an element of the algebra. -/
def FormAlgebra.val : FormAlgebra H →ₗ[ℂ] H →ₗ[ℂ] ℂ where
  toFun u := WithConv.ofConv u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The linear form of a tangent vector at the unit. -/
def tangentForm : PointDerivation ℂ H →ₗ[ℂ] FormAlgebra H where
  toFun ξ := WithConv.toConv (PointDerivation.toForm ℂ H ξ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The tangent vectors in the first factor of the tensor square. -/
def leftForm : PointDerivation ℂ H →ₗ[ℂ] FormAlgebra H ⊗[ℂ] FormAlgebra H :=
  Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ tangentForm

/-- The tangent vectors in the second factor of the tensor square. -/
def rightForm : PointDerivation ℂ H →ₗ[ℂ] FormAlgebra H ⊗[ℂ] FormAlgebra H :=
  Algebra.TensorProduct.includeRight.toLinearMap ∘ₗ tangentForm

/-- The linear form of a point. -/
def pointForm (s : Points ℂ H ℂ) : FormAlgebra H :=
  WithConv.toConv s.hom.toLinearMap

/-- The values of a function at the products of a point with linear forms. -/
def shiftValue (s : Points ℂ H ℂ) : H →ₗ[ℂ] Module.Dual ℂ (FormAlgebra H) :=
  (FormAlgebra.val ∘ₗ LinearMap.mulLeft ℂ (pointForm s)).flip

/-- The values of a function of two points at the products of two points with linear forms. -/
def pairValue (s t : Points ℂ H ℂ) :
    H ⊗[ℂ] H →ₗ[ℂ] Module.Dual ℂ (FormAlgebra H ⊗[ℂ] FormAlgebra H) :=
  dualDistrib ℂ _ _ ∘ₗ TensorProduct.map (shiftValue s) (shiftValue t)

/-- The linear form of a function of two points at a pure tensor. -/
theorem pairValue_tmul (s t : Points ℂ H ℂ) (F : H ⊗[ℂ] H) (u v : FormAlgebra H) :
    pairValue s t F (u ⊗ₜ v) =
      dualDistrib ℂ H H ((pointForm s * u).val ⊗ₜ (pointForm t * v).val) F := by
  induction F with
  | zero => simp
  | add F F' h h' => rw [map_add, LinearMap.add_apply, h, h', map_add]
  | tmul a b => rfl

section Values

variable {R : Type} [CommRing R] [Algebra ℂ R]

variable (R) in
/-- The value of a linear form at vectors with coefficients in an algebra, as a bilinear map. -/
def coeffValue {V : Type*} [AddCommGroup V] [Module ℂ V] :
    Module.Dual ℂ V →ₗ[ℂ] R ⊗[ℂ] V →ₗ[ℂ] R where
  toFun := coordinate
  map_add' ξ η := by ext; simp [add_smul]
  map_smul' z ξ := by ext; simp [mul_smul]

/-- The value at a pure tensor. -/
theorem coeffValue_tmul {V : Type*} [AddCommGroup V] [Module ℂ V] (ξ : Module.Dual ℂ V) (r : R)
    (v : V) : coeffValue R ξ (r ⊗ₜ v) = ξ v • r :=
  coordinate_tmul ξ r v

/-- The linear form of a product of functions of one point is multiplicative. -/
theorem coeffValue_pairValue (s t : Points ℂ H ℂ) (a b : H)
    (α β : R ⊗[ℂ] FormAlgebra H) : coeffValue R (pairValue s t (a ⊗ₜ b))
      (Algebra.TensorProduct.includeLeft.toLinearMap.lTensor R α *
        Algebra.TensorProduct.includeRight.toLinearMap.lTensor R β) =
      coeffValue R (shiftValue s a) α * coeffValue R (shiftValue t b) β := by
  induction α with
  | zero => simp
  | add α α' h h' => simp only [map_add, add_mul, h, h']
  | tmul r u =>
    induction β with
    | zero => simp
    | add β β' h h' => simp only [map_add, mul_add, h, h']
    | tmul r' v =>
      simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, coeffValue_tmul,
        smul_mul_smul_comm]
      rfl

/-- The value of a function at the product of a complex point with an exponential. -/
theorem hom_eq_sum {N : ℕ} {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := ℂ) c)
    {s : Points ℂ H ℂ} {x : Points ℂ H R} {a : R ⊗[ℂ] PointDerivation ℂ H} {n : ℕ}
    (hx : pointMatrix c x = (pointMatrix c s).map (algebraMap ℂ R) *
      ∑ i ∈ Finset.range n, (i.factorial : ℂ)⁻¹ • tangentMatrix c a ^ i) {h : H}
    (hh : h ∈ Submodule.span ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2)) :
    x.hom h = ∑ i ∈ Finset.range n, (i.factorial : ℂ)⁻¹ •
      coeffValue R (shiftValue s h) (tangentForm.lTensor R a ^ i) := by
  let M : FormAlgebra H →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    AlgHom.ofLinearMap
      { toFun := fun u ↦ Matrix.of fun i j ↦ u.val (c i j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (show pointMatrix c (1 : Points ℂ H ℂ) = 1 from pointMatrix_one hc) fun u v ↦ by
        ext i j
        change LinearMap.mul' ℂ ℂ (TensorProduct.map u.val v.val (Coalgebra.comul (c i j))) =
          ∑ l, u.val (c i l) * v.val (c l j)
        simp [hc.1]
  let Ω : R ⊗[ℂ] FormAlgebra H →ₐ[ℂ] Matrix (Fin N) (Fin N) R :=
    (matrixEquivTensor (Fin N) ℂ R).symm.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ R) M)
  have h1 : tangentMatrix c a = Ω (tangentForm.lTensor R a) := by
    rw [tangentMatrix_eq]
    exact congrArg _ (LinearMap.lTensor_comp_apply R M.toLinearMap tangentForm a)
  have h2 (α : R ⊗[ℂ] FormAlgebra H) (i j : Fin N) :
      coeffValue R (shiftValue s (c i j)) α =
        ((pointMatrix c s).map (algebraMap ℂ R) * Ω α) i j := by
    induction α with
    | zero => simp
    | add α β h h' => rw [map_add, h, h', map_add, mul_add, Matrix.add_apply]
    | tmul r u =>
      have : (pointMatrix c s).map (algebraMap ℂ R) * Ω (r ⊗ₜ u) =
          r • (M (pointForm s * u)).map (algebraMap ℂ R) := by
        have hs : M (pointForm s) = pointMatrix c s := rfl
        simp [Ω, Matrix.map_mul, hs]
      rw [this, coeffValue_tmul, Matrix.smul_apply, Algebra.smul_def, mul_comm]
      rfl
  induction hh using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨p, rfl⟩ := hh
    refine (congrFun (congrFun hx p.1) p.2).trans ?_
    simp only [h2, h1, map_pow, Finset.mul_sum, Matrix.sum_apply, mul_smul_comm, Matrix.smul_apply]
  | zero => simp
  | add h h' _ _ ih ih' =>
    simp only [map_add, LinearMap.add_apply, smul_add, Finset.sum_add_distrib, ih, ih']
  | smul z h _ ih =>
    simp only [map_smul, LinearMap.smul_apply, ih, Finset.smul_sum, smul_comm z]

/-- **The value of a function at a pair of points**, both of which are products of complex points
with exponentials of tangent vectors. -/
theorem productMap_eq_sum {N : ℕ} {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := ℂ) c)
    {s t : Points ℂ H ℂ} {x y : Points ℂ H R} {a b : R ⊗[ℂ] PointDerivation ℂ H} {n : ℕ}
    (hx : pointMatrix c x = (pointMatrix c s).map (algebraMap ℂ R) *
      ∑ i ∈ Finset.range n, (i.factorial : ℂ)⁻¹ • tangentMatrix c a ^ i)
    (hy : pointMatrix c y = (pointMatrix c t).map (algebraMap ℂ R) *
      ∑ i ∈ Finset.range n, (i.factorial : ℂ)⁻¹ • tangentMatrix c b ^ i) {S : Finset (H × H)}
    (hS : ∀ p ∈ S, p.1 ∈ Submodule.span ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) ∧
      p.2 ∈ Submodule.span ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2)) :
    Algebra.TensorProduct.productMap x.hom y.hom (∑ p ∈ S, p.1 ⊗ₜ p.2) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (i.factorial : ℂ)⁻¹ • (j.factorial : ℂ)⁻¹ •
        coeffValue R (pairValue s t (∑ p ∈ S, p.1 ⊗ₜ p.2))
          (leftForm.lTensor R a ^ i * rightForm.lTensor R b ^ j) := by
  have hl (i : ℕ) : leftForm.lTensor R a ^ i =
      Algebra.TensorProduct.includeLeft.toLinearMap.lTensor R (tangentForm.lTensor R a ^ i) := by
    rw [leftForm, LinearMap.lTensor_comp_apply]
    exact (map_pow (Algebra.TensorProduct.map (AlgHom.id ℂ R)
      Algebra.TensorProduct.includeLeft) (tangentForm.lTensor R a) i).symm
  have hr (i : ℕ) : rightForm.lTensor R b ^ i =
      Algebra.TensorProduct.includeRight.toLinearMap.lTensor R (tangentForm.lTensor R b ^ i) := by
    rw [rightForm, LinearMap.lTensor_comp_apply]
    exact (map_pow (Algebra.TensorProduct.map (AlgHom.id ℂ R)
      Algebra.TensorProduct.includeRight) (tangentForm.lTensor R b) i).symm
  simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Algebra.TensorProduct.productMap_apply_tmul, hom_eq_sum hc hx (hS p hp).1,
    hom_eq_sum hc hy (hS p hp).2, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hl, hr, coeffValue_pairValue, smul_mul_smul_comm, mul_smul]

end Values

section Brackets

variable (ξ η : PointDerivation ℂ H)

/-- The bracket of tangent vectors is the commutator. -/
theorem tangentForm_lie :
    tangentForm ⁅ξ, η⁆ = tangentForm ξ * tangentForm η - tangentForm η * tangentForm ξ :=
  WithConv.ofConv_injective (LinearMap.ext fun f ↦ PointDerivation.toForm_lie ξ η f)

/-- The bracket is the commutator in the first factor. -/
theorem leftForm_lie :
    leftForm ⁅ξ, η⁆ = leftForm ξ * leftForm η - leftForm η * leftForm ξ := by
  simp [leftForm, tangentForm_lie, sub_tmul]

/-- The bracket is the commutator in the second factor. -/
theorem rightForm_lie :
    rightForm ⁅ξ, η⁆ = rightForm ξ * rightForm η - rightForm η * rightForm ξ := by
  simp [rightForm, tangentForm_lie, tmul_sub]

/-- Tangent vectors in different factors commute. -/
theorem leftForm_mul_rightForm : leftForm ξ * rightForm η = rightForm η * leftForm ξ := by
  simp [leftForm, rightForm]

end Brackets

variable {s t : Points ℂ H ℂ}

/-- A point commutes with the tangent vectors that it fixes. -/
theorem pointForm_mul_tangentForm {ξ : PointDerivation ℂ H}
    (h : PointDerivation.adjoint s.hom ξ = ξ) :
    pointForm s * tangentForm ξ = tangentForm ξ * pointForm s := by
  have h1 := PointDerivation.toConv_toForm_adjoint s.hom ξ
  rw [h] at h1
  refine Eq.symm ((congrArg (· * WithConv.toConv s.hom.toLinearMap) h1).trans ?_)
  rw [mul_assoc, toConv_pointInv_mul_toLinearMap, mul_one]
  rfl

/-- **The linear form of an invariant function** is invariant under the tangent vectors that the two
points fix. -/
theorem pairValue_add_mul {F : H ⊗[ℂ] H}
    (hF : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g x y : Points ℂ H A),
      Algebra.TensorProduct.productMap (g * x * g⁻¹).hom (g * y * g⁻¹).hom F =
        Algebra.TensorProduct.productMap x.hom y.hom F)
    {ξ : PointDerivation ℂ H} (hξ : ξ ∈ fixedLie s t) (u : FormAlgebra H ⊗[ℂ] FormAlgebra H) :
    pairValue s t F ((leftForm ξ + rightForm ξ) * u) =
      pairValue s t F (u * (leftForm ξ + rightForm ξ)) := by
  induction u with
  | zero => simp
  | add u v hu hv => simp only [mul_add _ u v, add_mul u v, map_add, hu, hv]
  | tmul u v =>
    have e1 : (leftForm ξ + rightForm ξ) * u ⊗ₜ[ℂ] v =
        (tangentForm ξ * u) ⊗ₜ v + u ⊗ₜ (tangentForm ξ * v) := by
      simp [leftForm, rightForm, add_mul]
    have e2 : u ⊗ₜ[ℂ] v * (leftForm ξ + rightForm ξ) =
        (u * tangentForm ξ) ⊗ₜ v + u ⊗ₜ (v * tangentForm ξ) := by
      simp [leftForm, rightForm, mul_add]
    rw [e1, e2, map_add, map_add, pairValue_tmul, pairValue_tmul, pairValue_tmul, pairValue_tmul,
      ← mul_assoc (pointForm s), ← mul_assoc (pointForm t), ← mul_assoc (pointForm s),
      ← mul_assoc (pointForm t), pointForm_mul_tangentForm hξ.1, pointForm_mul_tangentForm hξ.2,
      mul_assoc (tangentForm ξ), mul_assoc (tangentForm ξ)]
    exact dualDistrib_add_eq hF ξ (pointForm s * u) (pointForm t * v)

/-- **Functions that vanish on a torus**: their linear form vanishes at products of powers of
tangent vectors to the torus. -/
theorem pairValue_eq_zero {X : Type} [AddCommGroup X] [Module.Finite ℤ X]
    {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X} {F : H ⊗[ℂ] H}
    (h : ∀ τ τ' : Points ℂ (AddMonoidAlgebra ℂ X) ℂ,
      Algebra.TensorProduct.productMap (s * torusPoints φ τ).hom (t * torusPoints φ τ').hom F = 0)
    (ξ η : PointDerivation ℂ (AddMonoidAlgebra ℂ X)) (k l : ℕ) :
    pairValue s t F (leftForm (PointDerivation.map φ ξ) ^ k *
      rightForm (PointDerivation.map φ η) ^ l) = 0 := by
  let P (s : Points ℂ H ℂ) : H →ₐ[ℂ] AddMonoidAlgebra ℂ X :=
    (φ : H →ₐ[ℂ] AddMonoidAlgebra ℂ X).comp (leftShift s.hom)
  have hP (s : Points ℂ H ℂ) (τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ) (a : H) :
      τ.hom (P s a) = (s * torusPoints φ τ).hom a :=
    apply_leftShift s.hom (torusPoints φ τ).hom a
  have : AddMonoid.FG X := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›)
  have : Algebra.FiniteType ℂ (AddMonoidAlgebra ℂ X ⊗[ℂ] AddMonoidAlgebra ℂ X) :=
    .trans (S := AddMonoidAlgebra ℂ X) inferInstance inferInstance
  have : IsReduced (AddMonoidAlgebra ℂ X ⊗[ℂ] AddMonoidAlgebra ℂ X) :=
    isReduced_of_charZero (k := ℂ)
  have hF : Algebra.TensorProduct.map (P s) (P t) F = 0 :=
    OpenOrbit.eq_zero_of_forall_point (k := ℂ) _ fun g ↦ Eq.trans (AlgHom.congr_fun
      (by ext a <;> simp [← hP, ← map_mul] :
        g.comp (Algebra.TensorProduct.map (P s) (P t)) = _) F)
      (h (.of (g.comp Algebra.TensorProduct.includeLeft))
        (.of (g.comp Algebra.TensorProduct.includeRight)))
  have hu (s : Points ℂ H ℂ) (ξ : PointDerivation ℂ (AddMonoidAlgebra ℂ X)) (k : ℕ) (a : H) :
      (pointForm s * tangentForm (PointDerivation.map φ ξ) ^ k).val a =
        (tangentForm ξ ^ k).val (P s a) := by
    refine (apply_leftShift_linear s.hom
      (tangentForm (PointDerivation.map φ ξ) ^ k) a).symm.trans ?_
    change (tangentForm (PointDerivation.map φ ξ) ^ k).val (leftShift s.hom a) =
      (tangentForm ξ ^ k).val (φ (leftShift s.hom a))
    generalize leftShift s.hom a = a
    induction k generalizing a with
    | zero => exact (CoalgHomClass.counit_comp_apply φ a).symm
    | succ k ih =>
      have h1 : tangentForm (PointDerivation.map φ ξ) ^ k =
          WithConv.toConv ((tangentForm ξ ^ k).val ∘ₗ φ.toCoalgHom.toLinearMap) :=
        WithConv.ofConv_injective (LinearMap.ext ih)
      rw [pow_succ, pow_succ, h1]
      exact (LinearMap.congr_fun (LinearMap.convMul_comp_coalgHom_distrib (tangentForm ξ ^ k)
        (tangentForm ξ) φ.toCoalgHom) a).symm
  have e : leftForm (PointDerivation.map φ ξ) ^ k * rightForm (PointDerivation.map φ η) ^ l =
      (tangentForm (PointDerivation.map φ ξ) ^ k) ⊗ₜ
        (tangentForm (PointDerivation.map φ η) ^ l) := by
    simp [leftForm, rightForm]
  rw [e, pairValue_tmul]
  refine Eq.trans (LinearMap.congr_fun (?_ : _ = dualDistrib ℂ (AddMonoidAlgebra ℂ X)
    (AddMonoidAlgebra ℂ X) ((tangentForm ξ ^ k).val ⊗ₜ (tangentForm η ^ l).val) ∘ₗ
      (Algebra.TensorProduct.map (P s) (P t)).toLinearMap) F) ?_
  · ext a b
    exact congrArg₂ (· * ·) (hu s ξ k a) (hu t η l b)
  · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hF, map_zero]

end StatementNotions.CommutingPairs

end
