/-
The dimension of a relative tensor product over a product of copies of a field.
-/
import Canon.Morita.RelativeTensor
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Dimensions of a relative tensor product

Let `k` be a field and `e l` the idempotents of the product `ι → k` of finitely many copies of `k`.
For bimodules `X` and `Y` of finite dimension and idempotents `a` and `c` that act on the left of
`X` and on the right of `Y`, the dimension of `a · (X ⊗ Y) · c`, the tensor product taken over
`ι → k`, is the sum over `l` of the products of the dimensions of `a · X · e l` and `e l · Y · c`.

## Main results

* `Morita.Bimodule.cut s a b`: the map `x ↦ a · x · b`.
* `Morita.Bimodule.finrank_range_cut_tensor`: the formula for the dimension.
-/

open Module MulOpposite
open scoped TensorProduct

universe u

namespace Morita.Bimodule

variable {k : Type u} [Field k] {A B C X Y : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- The map `x ↦ a · x · b` of a bimodule. -/
def cut (s : Bimodule k A B X) (a : A) (b : B) : X →ₗ[k] X :=
  s.lsmul a ∘ₗ s.rsmul (op b)

theorem cut_apply (s : Bimodule k A B X) (a : A) (b : B) (x : X) :
    s.cut a b x = s.lsmul a (s.rsmul (op b) x) :=
  rfl

theorem cut_cut (s : Bimodule k A B X) (a a' : A) (b b' : B) (x : X) :
    s.cut a b (s.cut a' b' x) = s.cut (a * a') (b' * b) x := by
  simp only [cut_apply, map_mul, op_mul, Module.End.mul_apply, s.lsmul_rsmul]

variable {ι : Type*} [DecidableEq ι]

/-- An element `b` of the product acts on `a · X · e l` by its entry at `l`. -/
theorem cut_rsmul_single (s : Bimodule k A (ι → k) X) (a : A) (l : ι) (b : ι → k) (x : X) :
    s.cut a (Pi.single l 1) (s.rsmul (op b) x) = b l • s.cut a (Pi.single l 1) x := by
  have h : op (Pi.single l (1 : k)) * op b = b l • op (Pi.single l (1 : k)) := by
    rw [← op_mul, ← op_smul]
    congr 1
    ext i
    by_cases hi : i = l <;> simp [hi]
  have h' := LinearMap.congr_fun (congrArg s.rsmul h) x
  rw [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply] at h'
  rw [cut_apply, h', map_smul, cut_apply]

/-- An element `b` of the product acts on `e l · Y · c` by its entry at `l`. -/
theorem cut_lsmul_single (t : Bimodule k (ι → k) C Y) (c : C) (l : ι) (b : ι → k) (y : Y) :
    t.cut (Pi.single l 1) c (t.lsmul b y) = b l • t.cut (Pi.single l 1) c y := by
  have h : Pi.single l (1 : k) * b = b l • Pi.single l (1 : k) := by
    ext i
    by_cases hi : i = l <;> simp [hi]
  have h' := LinearMap.congr_fun (congrArg t.lsmul h) (t.rsmul (op c) y)
  rw [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply] at h'
  rw [cut_apply, ← t.lsmul_rsmul, h', cut_apply]

section

variable (s : Bimodule k A (ι → k) X) (t : Bimodule k (ι → k) C Y) (a : A) (c : C)

/-- The tensor product of `a · X · e l` and `e l · Y · c` over the field. -/
abbrev Piece (l : ι) : Type _ :=
  LinearMap.range (s.cut a (Pi.single l 1)) ⊗[k] LinearMap.range (t.cut (Pi.single l 1) c)

/-- The map `x ⊗ y ↦ (a · x · e l) ⊗ (e l · y · c)`. -/
def toPieces : Tensor s t →ₗ[k] ∀ l, Piece s t a c l :=
  LinearMap.pi fun l => Tensor.lift
    ((TensorProduct.mk k _ _).compl₁₂ (s.cut a (Pi.single l 1)).rangeRestrict
      (t.cut (Pi.single l 1) c).rangeRestrict) fun b x y => by
    have h₁ : (s.cut a (Pi.single l 1)).rangeRestrict (s.rsmul (op b) x) =
        b l • (s.cut a (Pi.single l 1)).rangeRestrict x :=
      Subtype.ext (cut_rsmul_single s a l b x)
    have h₂ : (t.cut (Pi.single l 1) c).rangeRestrict (t.lsmul b y) =
        b l • (t.cut (Pi.single l 1) c).rangeRestrict y :=
      Subtype.ext (cut_lsmul_single t c l b y)
    simp only [LinearMap.compl₁₂_apply, TensorProduct.mk_apply, h₁, h₂, TensorProduct.smul_tmul]

/-- The sum of the inclusions of the pieces. -/
def ofPieces [Fintype ι] : (∀ l, Piece s t a c l) →ₗ[k] Tensor s t :=
  ∑ l, (TensorProduct.lift ((tmul s t).compl₁₂ (Submodule.subtype _) (Submodule.subtype _))) ∘ₗ
    LinearMap.proj l

variable [Fintype ι]

theorem ofPieces_toPieces (w : Tensor s t) :
    ofPieces s t a c (toPieces s t a c w) = (tensor s t).cut a c w := by
  induction w using Tensor.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    have h : ∀ l, tmul s t (s.cut a (Pi.single l 1) x) (t.cut (Pi.single l 1) c y) =
        tmul s t (s.lsmul a x) (t.lsmul (Pi.single l 1) (t.rsmul (op c) y)) := fun l => by
      rw [cut_apply, s.lsmul_rsmul, tmul_rsmul, cut_apply, ← Module.End.mul_apply (t.lsmul _),
        ← map_mul, ← Pi.single_mul, one_mul]
    have h' : ∑ l, Pi.single l (1 : k) = (1 : ι → k) := Finset.univ_sum_single 1
    simp only [ofPieces, LinearMap.sum_apply]
    refine (Finset.sum_congr rfl fun l _ => h l).trans ?_
    rw [← map_sum, ← LinearMap.sum_apply, ← map_sum, h', map_one]
    rfl
  | add w w' hw hw' => simp only [map_add, hw, hw']

variable {a c}

theorem toPieces_comp_ofPieces (ha : a * a = a) (hc : c * c = c) :
    toPieces s t a c ∘ₗ ofPieces s t a c = LinearMap.id := by
  refine LinearMap.pi_ext' fun l => TensorProduct.ext' ?_
  rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
  have h : ofPieces s t a c (Pi.single l
      ((⟨_, x, rfl⟩ : LinearMap.range (s.cut a (Pi.single l 1))) ⊗ₜ[k]
        (⟨_, y, rfl⟩ : LinearMap.range (t.cut (Pi.single l 1) c)))) =
      tmul s t (s.cut a (Pi.single l 1) x) (t.cut (Pi.single l 1) c y) := by
    simp only [ofPieces, LinearMap.sum_apply]
    refine (Finset.sum_eq_single l (fun i _ hi => ?_)
      fun h => (h (Finset.mem_univ l)).elim).trans ?_
    · simp [Pi.single_eq_of_ne hi]
    · simp
  refine (congrArg (toPieces s t a c) h).trans (funext fun i => ?_)
  rcases eq_or_ne i l with rfl | hi
  · refine Eq.trans ?_ (Pi.single_eq_same i _).symm
    refine congrArg₂ (· ⊗ₜ[k] ·) (Subtype.ext ?_) (Subtype.ext ?_)
    · change s.cut a _ (s.cut a _ x) = s.cut a _ x
      rw [cut_cut, ha, ← Pi.single_mul, one_mul]
    · change t.cut _ c (t.cut _ c y) = t.cut _ c y
      rw [cut_cut, hc, ← Pi.single_mul, one_mul]
  · refine Eq.trans ?_ (Pi.single_eq_of_ne hi _).symm
    have h₀ : s.cut a (Pi.single i 1) (s.cut a (Pi.single l 1) x) = 0 := by
      rw [cut_apply s a (Pi.single l 1), s.lsmul_rsmul, cut_rsmul_single, Pi.single_eq_of_ne hi,
        zero_smul]
    have h₁ : (s.cut a (Pi.single i 1)).rangeRestrict (s.cut a (Pi.single l 1) x) = 0 :=
      Subtype.ext h₀
    change (s.cut a (Pi.single i 1)).rangeRestrict (s.cut a (Pi.single l 1) x) ⊗ₜ[k] _ = 0
    rw [h₁, TensorProduct.zero_tmul]

/-- The dimension of `a · (X ⊗ Y) · c`, the tensor product taken over a product of copies of the
field, is the sum of the products of the dimensions of `a · X · e l` and `e l · Y · c`. -/
theorem finrank_range_cut_tensor [Module.Finite k X] [Module.Finite k Y] (ha : a * a = a)
    (hc : c * c = c) :
    finrank k (LinearMap.range ((tensor s t).cut a c)) =
      ∑ l, finrank k (LinearMap.range (s.cut a (Pi.single l 1))) *
        finrank k (LinearMap.range (t.cut (Pi.single l 1) c)) := by
  have h := toPieces_comp_ofPieces s t ha hc
  have h₁ : Function.Injective (ofPieces s t a c) :=
    Function.LeftInverse.injective (g := toPieces s t a c) fun r => LinearMap.congr_fun h r
  have h₂ : Function.Surjective (toPieces s t a c) :=
    Function.RightInverse.surjective (g := ofPieces s t a c) fun r => LinearMap.congr_fun h r
  have h₃ : (tensor s t).cut a c = ofPieces s t a c ∘ₗ toPieces s t a c :=
    LinearMap.ext fun w => (ofPieces_toPieces s t a c w).symm
  have (l : ι) : Module.Finite k (Piece s t a c l) := by unfold Piece; infer_instance
  rw [h₃, LinearMap.range_comp, LinearMap.range_eq_top.2 h₂, Submodule.map_top,
    LinearMap.finrank_range_of_inj h₁, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun l _ => Module.finrank_tensorProduct

end

end Morita.Bimodule
