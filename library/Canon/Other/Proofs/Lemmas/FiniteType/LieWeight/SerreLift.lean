import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Lift
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Maps out of the Lie algebra of a Cartan matrix

Elements of a Lie algebra that satisfy Serre's relations give a homomorphism out of the Lie
algebra of a Cartan matrix, and its generators satisfy the relations.
-/

noncomputable section

namespace Canon.SerreLift

open CartanMatrix LieSubmodule

variable {I : Type*} [DecidableEq I] {A : Matrix I I ℤ} {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- The image of a generator in the complex Lie algebra of `A`. -/
abbrev gen (A : Matrix I I ℤ) (x : Generators I) : Matrix.ToLieAlgebra ℂ A :=
  SerreAlgebra.gen ℂ A x

/-- The quotient map. -/
abbrev mkHom (A : Matrix I I ℤ) :
    FreeLieAlgebra ℂ (Generators I) →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ A :=
  SerreAlgebra.mkHom ℂ A

theorem mk_eq_zero {x : FreeLieAlgebra ℂ (Generators I)} (h : x ∈ Relations.toSet ℂ A) :
    mkHom A x = 0 :=
  SerreAlgebra.mkHom_eq_zero h

theorem mkHom_surjective (A : Matrix I I ℤ) : Function.Surjective (mkHom A) :=
  SerreAlgebra.mkHom_surjective ℂ A

theorem mkHom_of (x : Generators I) : mkHom A (FreeLieAlgebra.of ℂ x) = gen A x := rfl

theorem lie_E_F (i : I) : ⁅gen A (.E i), gen A (.F i)⁆ = gen A (.H i) :=
  SerreAlgebra.isSerreFamily_gen.lie_E_F_self i

theorem lie_H_F (i j : I) : ⁅gen A (.H i), gen A (.F j)⁆ = -(A i j • gen A (.F j)) :=
  SerreAlgebra.isSerreFamily_gen.lie_H_F i j

theorem lie_H_E (i j : I) : ⁅gen A (.H i), gen A (.E j)⁆ = A i j • gen A (.E j) :=
  SerreAlgebra.isSerreFamily_gen.lie_H_E i j

variable (φ : FreeLieAlgebra ℂ (Generators I) →ₗ⁅ℂ⁆ L)

/-- The homomorphism out of the Lie algebra of `A` given by one on the free Lie algebra that
kills the relations. -/
def lift (h : ∀ x ∈ Relations.toSet ℂ A, φ x = 0) : Matrix.ToLieAlgebra ℂ A →ₗ⁅ℂ⁆ L :=
  { (Relations.toIdeal ℂ A).toSubmodule.liftQ (φ : FreeLieAlgebra ℂ (Generators I) →ₗ[ℂ] L)
      (fun x hx => by
        have : Relations.toIdeal ℂ A ≤ φ.ker := lieSpan_le.2 fun y hy => LieHom.mem_ker.2 (h y hy)
        exact LieHom.mem_ker.1 (this hx)) with
    map_lie' := fun {x y} => by
      obtain ⟨a, rfl⟩ := mkHom_surjective A x
      obtain ⟨b, rfl⟩ := mkHom_surjective A y
      rw [← LieHom.map_lie]
      exact LieHom.map_lie φ a b }

@[simp]
theorem lift_gen (h : ∀ x ∈ Relations.toSet ℂ A, φ x = 0) (x : Generators I) :
    lift φ h (gen A x) = φ (FreeLieAlgebra.of ℂ x) :=
  rfl

/-- The generators span under brackets: a submodule closed under them is everything. -/
theorem eq_top_of_gen_mem (S : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ A))
    (h : ∀ x, gen A x ∈ S) (y : Matrix.ToLieAlgebra ℂ A) : y ∈ S := by
  exact SerreAlgebra.eq_top_of_genE_genF_mem A S (fun i => h (.E i)) (fun i => h (.F i)) y

/-- The Cartan matrix of `sl₂`. -/
abbrev sl2 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => 2

/-- The images of the generators of `sl₂` as matrices. -/
def sl2Matrix : Generators (Fin 1) → Matrix (Fin 2) (Fin 2) ℂ
  | .H _ => !![1, 0; 0, -1]
  | .E _ => !![0, 1; 0, 0]
  | .F _ => !![0, 0; 1, 0]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The natural representation of `sl₂` as a homomorphism to matrices. -/
def sl2Hom : Matrix.ToLieAlgebra ℂ sl2 →ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
  lift (FreeLieAlgebra.lift ℂ sl2Matrix) fun x hx => by
    simp only [Relations.toSet, Set.mem_union, Set.mem_range, Prod.exists] at hx
    rcases hx with ((((⟨i, j, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) |
      ⟨i, j, rfl⟩ <;> obtain rfl := Subsingleton.elim i j <;>
      simp [Relations.HH, Relations.EF, Relations.HE, Relations.HF, Relations.adE, Relations.adF,
        sl2Matrix, LieRing.of_associative_ring_bracket,
        show (-2 : ℤ).toNat = 0 from rfl] <;>
      ext a b <;> fin_cases a <;> fin_cases b <;> norm_num

theorem sl2Hom_gen (x : Generators (Fin 1)) : sl2Hom (gen sl2 x) = sl2Matrix x := by
  simp [sl2Hom]

/-- `sl₂` is spanned by its three generators. -/
theorem sl2_span (y : Matrix.ToLieAlgebra ℂ sl2) :
    y ∈ Submodule.span ℂ
      ({gen sl2 (.E 0), gen sl2 (.F 0), gen sl2 (.H 0)} : Set (Matrix.ToLieAlgebra ℂ sl2)) := by
  let s : Set (Matrix.ToLieAlgebra ℂ sl2) := {gen sl2 (.E 0), gen sl2 (.F 0), gen sl2 (.H 0)}
  have he : gen sl2 (.E 0) ∈ Submodule.span ℂ s := Submodule.subset_span (Or.inl rfl)
  have hf : gen sl2 (.F 0) ∈ Submodule.span ℂ s := Submodule.subset_span (Or.inr (Or.inl rfl))
  have hh : gen sl2 (.H 0) ∈ Submodule.span ℂ s := Submodule.subset_span (Or.inr (Or.inr rfl))
  have key : ∀ a ∈ s, ∀ b ∈ s, ⁅a, b⁆ ∈ Submodule.span ℂ s := by
    intro a ha b hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · simp
    · rw [lie_E_F]; exact hh
    · rw [← lie_skew, lie_H_E]; exact neg_mem (zsmul_mem he _)
    · rw [← lie_skew, lie_E_F]; exact neg_mem hh
    · simp
    · rw [← lie_skew, lie_H_F]; exact neg_mem (neg_mem (zsmul_mem hf _))
    · rw [lie_H_E]; exact zsmul_mem he _
    · rw [lie_H_F]; exact neg_mem (zsmul_mem hf _)
    · simp
  let S : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ sl2) :=
    { Submodule.span ℂ s with
      lie_mem' := fun {a b} ha hb => by
        change ⁅a, b⁆ ∈ Submodule.span ℂ s
        induction ha using Submodule.span_induction with
        | mem a ha =>
          induction hb using Submodule.span_induction with
          | mem b hb => exact key a ha b hb
          | zero => simp
          | add b c _ _ hb hc => rw [lie_add]; exact add_mem hb hc
          | smul r b _ hb => rw [lie_smul]; exact Submodule.smul_mem _ r hb
        | zero => simp
        | add a c _ _ ha hc => rw [add_lie]; exact add_mem ha hc
        | smul r a _ ha => rw [smul_lie]; exact Submodule.smul_mem _ r ha }
  refine eq_top_of_gen_mem S (fun x => ?_) y
  match x with
  | .H i => obtain rfl := Subsingleton.elim i 0; exact hh
  | .E i => obtain rfl := Subsingleton.elim i 0; exact he
  | .F i => obtain rfl := Subsingleton.elim i 0; exact hf

/-- The trace form of `sl₂`, scaled. -/
def traceForm (c : ℂ) :
    Matrix.ToLieAlgebra ℂ sl2 →ₗ[ℂ] Matrix.ToLieAlgebra ℂ sl2 →ₗ[ℂ] ℂ :=
  c • ((LinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ)).compr₂ (Matrix.traceLinearMap (Fin 2) ℂ ℂ))
    |>.compl₁₂ sl2Hom.toLinearMap sl2Hom.toLinearMap

theorem traceForm_apply (c : ℂ) (x y : Matrix.ToLieAlgebra ℂ sl2) :
    traceForm c x y = c * (sl2Hom x * sl2Hom y).trace := by
  simp [traceForm]

theorem traceForm_comm (c : ℂ) (x y : Matrix.ToLieAlgebra ℂ sl2) :
    traceForm c x y = traceForm c y x := by
  rw [traceForm_apply, traceForm_apply, Matrix.trace_mul_comm]

theorem traceForm_lie (c : ℂ) (x y z : Matrix.ToLieAlgebra ℂ sl2) :
    traceForm c ⁅x, y⁆ z = traceForm c x ⁅y, z⁆ := by
  simp only [traceForm_apply, LieHom.map_lie, LieRing.of_associative_ring_bracket, sub_mul,
    mul_sub, Matrix.trace_sub, mul_assoc]
  rw [Matrix.trace_mul_comm (sl2Hom y) (sl2Hom x * sl2Hom z), mul_assoc]

end Canon.SerreLift

end
