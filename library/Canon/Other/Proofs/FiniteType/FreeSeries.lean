import Canon.Other.Proofs.FiniteType.GradedCompletion
import Mathlib.Data.List.OfFn
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Coefficients of non-commutative power series and group-like series

A series in non-commuting variables is determined by its coefficients at the words in the
variables. We define these coefficients, the series with given coefficients when the variables
are finite in number, and the group-like series for the coproduct in which variables are
primitive.
-/

namespace Canon

namespace FreeSeries

noncomputable section

open GradedCompletion

open TensorProduct

variable {R : Type*} [CommSemiring R] {X : Type*}

/-- The monomial of a word, as an element of the free algebra. -/
def wordProd (w : List X) : FreeAlgebra R X :=
  (w.map (FreeAlgebra.ι R)).prod

theorem equiv_wordProd (w : List X) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (wordProd w : FreeAlgebra R X) =
      MonoidAlgebra.single (FreeMonoid.ofList w) 1 := by
  induction w with
  | nil => simp [wordProd, MonoidAlgebra.one_def]
  | cons a l ih =>
    have h : (wordProd (a :: l) : FreeAlgebra R X) = FreeAlgebra.ι R a * wordProd l := by
      simp [wordProd]
    rw [h, map_mul, ih]
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.single_mul_single]

theorem freeGrading_eq_span (n : ℕ) :
    freeGrading R X n = Submodule.span R (wordProd '' {w : List X | w.length = n}) := by
  induction n with
  | zero =>
    have h : {w : List X | w.length = 0} = {[]} := by ext; simp
    rw [freeGrading, pow_zero, h, Set.image_singleton, Submodule.one_eq_span]
    simp [wordProd]
  | succ n ih =>
    rw [freeGrading, pow_succ', ← freeGrading, ih, Submodule.span_mul_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨a :: w, by simpa using hw, by simp [wordProd]⟩
    · rintro ⟨_ | ⟨a, w⟩, hw, rfl⟩
      · simp at hw
      · exact ⟨_, ⟨a, rfl⟩, _, ⟨w, by simpa using hw, rfl⟩, by simp [wordProd]⟩

theorem wordProd_mem (w : List X) :
    (wordProd w : FreeAlgebra R X) ∈ freeGrading R X w.length := by
  rw [freeGrading_eq_span]
  exact Submodule.subset_span ⟨w, rfl, rfl⟩

/-- The coefficient of the word `w` in a non-commutative power series. -/
def coeff (w : List X) : FreeSeries R X →ₗ[R] R where
  toFun s := (FreeAlgebra.equivMonoidAlgebraFreeMonoid (component w.length s)).coeff
    (FreeMonoid.ofList w)
  map_add' s t := by simp
  map_smul' r s := by simp

theorem component_var (i : X) (k : ℕ) :
    component k (var i : FreeSeries R X) = if k = 1 then FreeAlgebra.ι R i else 0 := by
  rw [var, component_of]

theorem component_zero_var (i : X) : component 0 (var i : FreeSeries R X) = 0 := by
  simp [component_var]

theorem coeff_ι [DecidableEq X] (i j : X) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι R j)).coeff (FreeMonoid.of i) =
      if j = i then 1 else 0 := by
  classical
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, Finsupp.single_apply,
    FreeMonoid.of_injective.eq_iff]

theorem coeff_var [DecidableEq X] (w : List X) (i : X) :
    coeff w (var i : FreeSeries R X) = if w = [i] then 1 else 0 := by
  rcases w with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [coeff, component_var, coeff_ι, eq_comm]

theorem coeff_var_of_ne {i j : X} (h : i ≠ j) : coeff [i] (var j : FreeSeries R X) = 0 := by
  classical
  simp [coeff_var, h]

section Finite

variable [Fintype X]

/-- The series with a prescribed coefficient at each word. -/
def ofCoeff (c : List X → R) : FreeSeries R X :=
  GradedCompletion.mk (fun n => ∑ f : Fin n → X, c (List.ofFn f) • wordProd (List.ofFn f))
    fun n => Submodule.sum_mem _ fun f _ =>
      Submodule.smul_mem _ _ (by simpa using wordProd_mem (R := R) (List.ofFn f))

theorem coeff_sum_wordProd (c : List X → R) (w : List X) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid
      (∑ f : Fin w.length → X, c (List.ofFn f) • wordProd (List.ofFn f) : FreeAlgebra R X)).coeff
        (FreeMonoid.ofList w) = c w := by
  classical
  simp only [map_sum, map_smul, equiv_wordProd, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single w.get]
  · simp
  · intro f _ hf
    have : List.ofFn f ≠ w := fun e => hf (List.ofFn_inj.mp (by rw [e, List.ofFn_get]))
    simp [this]
  · simp

@[simp]
theorem coeff_ofCoeff (c : List X → R) (w : List X) : coeff w (ofCoeff c) = c w := by
  classical
  simp only [coeff, ofCoeff, LinearMap.coe_mk, AddHom.coe_mk, component_mk]
  exact coeff_sum_wordProd c w

theorem component_eq_sum (n : ℕ) (s : FreeSeries R X) :
    component n s = ∑ f : Fin n → X, coeff (List.ofFn f) s • wordProd (List.ofFn f) := by
  classical
  have key : ∀ y ∈ freeGrading R X n, y = ∑ f : Fin n → X,
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid y).coeff (FreeMonoid.ofList (List.ofFn f)) •
        wordProd (List.ofFn f) := by
    intro y hy
    rw [freeGrading_eq_span] at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      subst hw
      rw [Finset.sum_eq_single w.get]
      · simp [equiv_wordProd]
      · intro f _ hf
        have : w ≠ List.ofFn f := fun e => hf (List.ofFn_inj.mp (by rw [← e, List.ofFn_get]))
        simp [equiv_wordProd, this]
      · simp
    | zero => simp
    | add x y _ _ hx hy =>
      conv_lhs => rw [hx, hy, ← Finset.sum_add_distrib]
      simp [add_smul]
    | smul r x _ hx =>
      conv_lhs => rw [hx, Finset.smul_sum]
      simp [mul_smul]
  exact (key _ (component_mem n s)).trans <| Finset.sum_congr rfl fun f _ => by simp [coeff]

theorem ext_coeff {s t : FreeSeries R X} (h : ∀ w, coeff w s = coeff w t) : s = t :=
  GradedCompletion.ext fun n => by simp [component_eq_sum, h]

theorem ofCoeff_coeff (s : FreeSeries R X) : ofCoeff (fun w => coeff w s) = s :=
  ext_coeff fun w => coeff_ofCoeff _ w

end Finite

/-- The coproduct of the free algebra in which each variable is primitive:
`x ↦ x ⊗ 1 + 1 ⊗ x`. -/
def freeCoproduct : FreeAlgebra R X →ₐ[R] FreeAlgebra R X ⊗[R] FreeAlgebra R X :=
  FreeAlgebra.lift R fun x => FreeAlgebra.ι R x ⊗ₜ 1 + 1 ⊗ₜ FreeAlgebra.ι R x

/-- A group-like series: its constant term is one and `Δ a = a ⊗ a` degree by degree, for the
coproduct `Δ` in which every variable is primitive.

-/
def IsGroupLike (a : FreeSeries R X) : Prop :=
  component 0 a = 1 ∧ ∀ n, freeCoproduct (component n a) =
    ∑ p ∈ Finset.antidiagonal n, component p.1 a ⊗ₜ[R] component p.2 a

end

end FreeSeries

end Canon
