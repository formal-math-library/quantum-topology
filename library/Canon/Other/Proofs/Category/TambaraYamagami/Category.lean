import Canon.Other.Proofs.Category.FusionSymbols.Rigid
import Canon.Other.Proofs.Category.TambaraYamagami.Datum

/-!
# Tambara–Yamagami categories

For a triple `(A, χ, τ)` the category `TambaraYamagami D` has as simple objects the elements of
`A` and one further object `m`, with `a ⊗ b = a * b`, `a ⊗ m = m ⊗ a = m` and `m ⊗ m` the sum of
all elements of `A`. The associativity constraints are given by `χ` and `τ`. It is a fusion
category.
-/

namespace Canon

open CategoryTheory MonoidalCategory GradedVect

universe v u

namespace TambaraYamagamiDatum

variable {k : Type v} [Field k] {A : Type u} [Group A] [Fintype A]
  (D : TambaraYamagamiDatum k A)

/-- The fusion rules on labels, `none` standing for the non-invertible object `m`. -/
def fusion : Option A → Option A → Finset (Option A)
  | some a, some b => {some (a * b)}
  | some _, none => {none}
  | none, some _ => {none}
  | none, none => Finset.univ.map Function.Embedding.some

open scoped Classical in
/-- The 6j-symbols, in the order `x y z w p q`: `1` where the fusion rules allow the entry, except
`χ a b` for `(a, m, b)`, `χ a c` on the summand `c` for `(m, a, m)` and `τ (χ p q)⁻¹` for
`(m, m, m)`. -/
noncomputable def symbols : Option A → Option A → Option A → Option A → Option A → Option A → k
  | some a, some b, some c, w, p, q =>
    if w = some (a * b * c) ∧ p = some (a * b) ∧ q = some (b * c) then 1 else 0
  | some a, some b, none, w, p, q =>
    if w = none ∧ p = some (a * b) ∧ q = none then 1 else 0
  | some a, none, some b, w, p, q =>
    if w = none ∧ p = none ∧ q = none then (D.chi a b : k) else 0
  | none, some a, some b, w, p, q =>
    if w = none ∧ p = none ∧ q = some (a * b) then 1 else 0
  | some a, none, none, some c, none, some d => if c = a * d then 1 else 0
  | none, none, some b, some c, some d, none => if c = d * b then 1 else 0
  | none, some a, none, some c, none, none => (D.chi a c : k)
  | none, none, none, none, some p, some q => D.tau * (D.chi p q : k)⁻¹
  | _, _, _, _, _, _ => 0

open scoped Classical in
/-- The inverses of the matrices of 6j-symbols, in the order `x y z w q p`. -/
noncomputable def symbolsInv :
    Option A → Option A → Option A → Option A → Option A → Option A → k
  | some a, none, some b, _, _, _ => (D.chi a b : k)⁻¹
  | none, some a, none, some c, _, _ => (D.chi a c : k)⁻¹
  | none, none, none, none, some q, some p => D.tau * (D.chi q p : k)
  | _, _, _, _, _, _ => 1

open scoped Classical in
theorem sum_ite_eq_mul_left (c a : A) (f : A → k) :
    ∑ d, (if c = a * d then f d else 0) = f (a⁻¹ * c) := by
  rw [Finset.sum_eq_single (a⁻¹ * c)]
  · simp
  · exact fun d _ hd => if_neg fun e => hd (by simp [e])
  · simp

open scoped Classical in
theorem sum_ite_eq_mul_right (c b : A) (f : A → k) :
    ∑ d, (if c = d * b then f d else 0) = f (c * b⁻¹) := by
  rw [Finset.sum_eq_single (c * b⁻¹)]
  · simp
  · exact fun d _ hd => if_neg fun e => hd (by simp [e])
  · simp

theorem symbols_eq_zero (x y z w p q : Option A)
    (h : ¬(p ∈ fusion x y ∧ w ∈ fusion p z ∧ q ∈ fusion y z ∧ w ∈ fusion x q)) :
    D.symbols x y z w p q = 0 := by
  rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;>
    rcases w with _ | w <;> rcases p with _ | p <;> rcases q with _ | q <;>
    simp [fusion, symbols] at h ⊢ <;> grind [mul_assoc]

theorem symbols_unit (x z w : Option A) (hw : w ∈ fusion x z) :
    D.symbols x (some 1) z w x z = 1 := by
  rcases x with _ | x <;> rcases z with _ | z <;> rcases w with _ | w <;>
    simp [fusion, symbols] at hw ⊢ <;> simp [hw]

open scoped Classical in
theorem symbols_mul_symbolsInv (x y z w p p' : Option A) (hp : p ∈ fusion x y)
    (hw : w ∈ fusion p z) (hp' : p' ∈ fusion x y) (hw' : w ∈ fusion p' z) :
    ∑ q ∈ fusion y z, D.symbols x y z w p q * D.symbolsInv x y z w q p' =
      if p = p' then 1 else 0 := by
  rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;>
    rcases w with _ | w <;> rcases p with _ | p <;> rcases p' with _ | p' <;>
    simp [fusion, symbols, symbolsInv, sum_ite_eq_mul_left, sum_ite_eq_mul_right,
      -Finset.sum_boole] at hp hw hp' hw' ⊢ <;>
    first
      | exact D.sum_chi_div p p'
      | grind [mul_assoc, D.chi_ne_zero, mul_left_cancel_iff, mul_right_cancel_iff]

open scoped Classical in
theorem symbolsInv_mul_symbols (x y z w q q' : Option A) (hq : q ∈ fusion y z)
    (hw : w ∈ fusion x q) (hq' : q' ∈ fusion y z) (hw' : w ∈ fusion x q') :
    ∑ p ∈ fusion x y, D.symbolsInv x y z w q p * D.symbols x y z w p q' =
      if q = q' then 1 else 0 := by
  rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;>
    rcases w with _ | w <;> rcases q with _ | q <;> rcases q' with _ | q' <;>
    simp [fusion, symbols, symbolsInv, sum_ite_eq_mul_left, sum_ite_eq_mul_right,
      -Finset.sum_boole] at hq hw hq' hw' ⊢ <;>
    first
      | (have h := D.sum_chi_div q' q
         simp only [D.chi_symm] at h ⊢
         simpa [eq_comm, mul_comm, mul_assoc, mul_left_comm] using h)
      | grind [mul_assoc, D.chi_ne_zero, mul_left_cancel_iff, mul_right_cancel_iff]

set_option maxHeartbeats 4000000 in
open scoped Classical in
theorem symbols_pentagon (x y z u w p r t s : Option A) :
    D.symbols p z u w r t * D.symbols x y t w p s =
      ∑ q ∈ fusion y z, D.symbols x y z r p q * D.symbols x q u w r s * D.symbols y z u s q t := by
  rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;> rcases u with _ | u <;>
    rcases w with _ | w <;> rcases p with _ | p <;> rcases r with _ | r <;>
    rcases t with _ | t <;> rcases s with _ | s <;>
    simp [fusion, symbols, D.sum_tau_chi, sum_ite_eq_mul_left, sum_ite_eq_mul_right,
      -Finset.sum_boole] <;>
    first
      | grind [mul_assoc, D.mul_comm, D.chi_symm, D.chi_ne_zero, MonoidHom.mul_apply,
          Units.val_mul, mul_inv, inv_mul_cancel, mul_inv_cancel, mul_one, one_mul]
      | (split_ifs <;> simp_all [← mul_assoc, eq_mul_inv_iff_mul_eq])

open scoped Classical in
/-- The multiplicity-free 6j-symbols of `(A, χ, τ)`, on the labels `some a` for `a ∈ A` and `none`
for `m`: the fusion rules `a b`, `a m = m a = m`, `m m = ⊕ a`, and the symbols `1` except `χ a b`
at `(a, m, b)`, `χ a b` on the summand `b` of `(m, a, m)`, and `τ (χ a b)⁻¹` at `(m, m, m)`.

-/
noncomputable def fusionSymbols : FusionSymbols k (Option A) where
  unit := some 1
  fusion := fusion
  unit_fusion x := by rcases x with _ | x <;> simp [fusion]
  fusion_unit x := by rcases x with _ | x <;> simp [fusion]
  F := D.symbols
  F_eq_zero := D.symbols_eq_zero
  F_unit := D.symbols_unit
  exists_inverse x y z w :=
    ⟨D.symbolsInv x y z w,
      fun p p' hp hw hp' hw' => by convert D.symbols_mul_symbolsInv x y z w p p' hp hw hp' hw',
      fun q q' hq hw hq' hw' => by convert D.symbolsInv_mul_symbols x y z w q q' hq hw hq' hw'⟩
  pentagon := D.symbols_pentagon

/-- The dual of a label. -/
def dual : Option A → Option A := Option.map (·⁻¹)

theorem isDualPair_dual (x : Option A) : D.fusionSymbols.IsDualPair x (dual x) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rcases x with _ | x <;> simp [fusionSymbols, fusion, dual]
  · rcases x with _ | x <;> simp [fusionSymbols, fusion, dual]
  · rcases x with _ | x
    · refine ⟨D.tau⁻¹, ?_, ?_⟩
      · simp [fusionSymbols, symbols, dual, D.tau_ne_zero]
      · rw [D.fusionSymbols.Finv_eq_of_sum (D.symbolsInv none none none none)
          (fun p p' hp hw hp' hw' => by
            convert D.symbols_mul_symbolsInv none none none none p p' hp hw hp' hw' using 2 <;>
              rfl)] <;>
          simp [fusionSymbols, fusion, symbolsInv, dual, D.tau_ne_zero]
    · refine ⟨1, ?_, ?_⟩
      · simp [fusionSymbols, symbols, dual]
      · rw [D.fusionSymbols.Finv_eq_of_sum
          (D.symbolsInv (some x⁻¹) (some x) (some x⁻¹) (some x⁻¹))
          (fun p p' hp hw hp' hw' => by
            convert D.symbols_mul_symbolsInv _ _ _ _ p p' hp hw hp' hw' using 2 <;> rfl)] <;>
          simp [fusionSymbols, fusion, symbolsInv, dual]

omit [Fintype A] in
theorem dual_dual (x : Option A) : dual (dual x) = x := by
  rcases x with _ | x <;> simp [dual]

end TambaraYamagamiDatum

/-- The type of objects of the Tambara–Yamagami category of a triple: finite families of labels
of simple objects. -/
def TambaraYamagami {k : Type v} [Field k] {A : Type u} [Group A] [Fintype A]
    (D : TambaraYamagamiDatum k A) : Type (u + 1) :=
  D.fusionSymbols.Cat

namespace TambaraYamagami

variable {k : Type v} [Field k] {A : Type u} [Group A] [Fintype A]
  (D : TambaraYamagamiDatum k A)

noncomputable instance category : Category.{max u v} (TambaraYamagami D) :=
  inferInstanceAs (Category D.fusionSymbols.Cat)

noncomputable instance abelian : Abelian (TambaraYamagami D) :=
  inferInstanceAs (Abelian D.fusionSymbols.Cat)

noncomputable instance linear : Linear k (TambaraYamagami D) :=
  inferInstanceAs (Linear k D.fusionSymbols.Cat)

/-- Tensor products by the fusion rules, associativity constraints by the 6j-symbols of
`(A, χ, τ)`. -/
noncomputable instance monoidalCategory : MonoidalCategory (TambaraYamagami D) :=
  inferInstanceAs (MonoidalCategory D.fusionSymbols.Cat)

instance monoidalPreadditive : MonoidalPreadditive (TambaraYamagami D) :=
  inferInstanceAs (MonoidalPreadditive D.fusionSymbols.Cat)

instance monoidalLinear : MonoidalLinear k (TambaraYamagami D) :=
  inferInstanceAs (MonoidalLinear k D.fusionSymbols.Cat)

noncomputable instance rigidCategory : RigidCategory (TambaraYamagami D) :=
  D.fusionSymbols.rigidCategory TambaraYamagamiDatum.dual D.isDualPair_dual fun x => by
    conv => arg 3; rw [← TambaraYamagamiDatum.dual_dual x]
    exact D.isDualPair_dual _

instance isFusionCategory : IsFusionCategory k (TambaraYamagami D) :=
  @FusionSymbols.isFusionCategory k _ _ D.fusionSymbols _ (rigidCategory D)

/-- The Tambara–Yamagami fusion category `TY(A, χ, τ)`: simple objects the elements of `A` and one
further object `m`, with `a ⊗ b = a * b`, `a ⊗ m = m ⊗ a = m`, `m ⊗ m = ⊕ a`, trivial unit
constraints and associativity constraints trivial except `χ a b` on `(a, m, b)`, `⊕_b χ a b` on
`(m, a, m)` and the matrix `(τ (χ a b)⁻¹)` on `(m, m, m)`.



-/
noncomputable def fusionCat : FusionCat.{v, max u v, u + 1} k where
  carrier := TambaraYamagami D

/-- The invertible simple object `a`. -/
abbrev invertibleObj (a : A) : TambaraYamagami D := GradedVect.single (k := k) (some a)

/-- The non-invertible simple object `m`. -/
abbrev nonInvertibleObj : TambaraYamagami D := GradedVect.single (k := k) (none : Option A)

end TambaraYamagami

end Canon
