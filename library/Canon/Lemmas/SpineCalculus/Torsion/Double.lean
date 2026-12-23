/-
The torsion of a cone over a double along a subcomplex.
-/
import Canon.Lemmas.SpineCalculus.Torsion.Cone
import Mathlib.Tactic.LinearCombination

/-!
# Subcomplexes and doubles

A subcomplex of a complex of matrices is given by a predicate on the indices such that the
differentials have no entries from the subcomplex to the other indices.  For a chain map that
respects subcomplexes, the torsion of the cone is the product of those of the subcomplex and of
the rest (`exists_matTorsion_coneMat_subcomplex`).  For a double, made of the subcomplex and two
copies of the rest, the square of the torsion of the cone is the product of those of the double
and of the subcomplex (`exists_sq_matTorsion_coneMat_eq_double`).  The signs only depend on the
indices.
-/

open Matrix

namespace SpineCalculus.Torsion

variable {F : Type} [Field F]

/-- The indices in `p` and those outside, as two blocks. -/
def subEquiv {α : Type} (p : α → Prop) [DecidablePred p] : {x // p x} ⊕ {x // ¬p x} ≃ α :=
  Equiv.sumCompl p

/-- A matrix with no entries from `q` to the indices outside `p` is block upper triangular. -/
theorem submatrix_subEquiv {α β : Type} {p : α → Prop} {q : β → Prop} [DecidablePred p]
    [DecidablePred q] {A : Matrix α β F} (h : ∀ x y, ¬p x → q y → A x y = 0) :
    A.submatrix (subEquiv p) (subEquiv q) = fromBlocks (A.submatrix Subtype.val Subtype.val)
      (A.submatrix Subtype.val Subtype.val) 0 (A.submatrix Subtype.val Subtype.val) := by
  ext (x | x) (y | y) <;> first | rfl | exact h x.1 y.1 x.2 y.2

/-- The indices in a predicate, or outside it, are bounded with all indices. -/
theorem isEmpty_subtype {α : ℕ → Type} {m : ℕ} (hα : ∀ i, m < i → IsEmpty (α i))
    (p : ∀ n, α n → Prop) (i : ℕ) (hi : m < i) : IsEmpty {x // p i x} :=
  ⟨fun x => (hα i hi).elim x.1⟩

variable {ι ι' : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, Fintype (ι' n)] [∀ n, DecidableEq (ι n)]
  [∀ n, DecidableEq (ι' n)] (p : ∀ n, ι n → Prop) [∀ n, DecidablePred (p n)]
  (p' : ∀ n, ι' n → Prop) [∀ n, DecidablePred (p' n)]

/-- **Subcomplexes.**  The torsion of the cone of a chain map respecting subcomplexes is the
product of the torsions of the cones on the subcomplexes and on the rest, up to a sign that only
depends on the indices. -/
theorem exists_matTorsion_coneMat_subcomplex {m : ℕ} (hι : ∀ i, m < i → IsEmpty (ι i))
    (hι' : ∀ i, m < i → IsEmpty (ι' i)) :
    ∃ s : ℤˣ, ∀ (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F)
      (f : ∀ n, Matrix (ι n) (ι' n) F),
      (∀ n, coneMat M M' f n * coneMat M M' f (n + 1) = 0) →
      (∀ n x y, ¬p n x → p (n + 1) y → M n x y = 0) →
      (∀ n x y, ¬p' n x → p' (n + 1) y → M' n x y = 0) →
      (∀ n x y, ¬p n x → p' n y → f n x y = 0) →
      matTorsion (coneMat
          (fun n => ((M n).submatrix Subtype.val Subtype.val :
            Matrix {x // p n x} {y // p (n + 1) y} F))
          (fun n => ((M' n).submatrix Subtype.val Subtype.val :
            Matrix {x // p' n x} {y // p' (n + 1) y} F))
          (fun n => ((f n).submatrix Subtype.val Subtype.val :
            Matrix {x // p n x} {y // p' n y} F))) ≠ 0 →
      matTorsion (coneMat M M' f) = ((s : ℤ) : F) *
        (matTorsion (coneMat
            (fun n => ((M n).submatrix Subtype.val Subtype.val :
              Matrix {x // p n x} {y // p (n + 1) y} F))
            (fun n => ((M' n).submatrix Subtype.val Subtype.val :
              Matrix {x // p' n x} {y // p' (n + 1) y} F))
            (fun n => ((f n).submatrix Subtype.val Subtype.val :
              Matrix {x // p n x} {y // p' n y} F))) *
          matTorsion (coneMat
            (fun n => ((M n).submatrix Subtype.val Subtype.val :
              Matrix {x // ¬p n x} {y // ¬p (n + 1) y} F))
            (fun n => ((M' n).submatrix Subtype.val Subtype.val :
              Matrix {x // ¬p' n x} {y // ¬p' (n + 1) y} F))
            (fun n => ((f n).submatrix Subtype.val Subtype.val :
              Matrix {x // ¬p n x} {y // ¬p' n y} F)))) := by
  obtain ⟨s₁, hs₁⟩ := exists_matTorsion_coneMat_submatrix (F := F) (fun n => subEquiv (p n))
    (fun n => subEquiv (p' n)) hι hι'
  obtain ⟨s₂, hs₂⟩ := exists_matTorsion_coneMat_fromBlocks (F := F) (m := m)
    (isEmpty_subtype hι p) (isEmpty_subtype hι' p')
    (isEmpty_subtype hι fun n x => ¬p n x) (isEmpty_subtype hι' fun n x => ¬p' n x)
  refine ⟨s₁ * s₂, fun M M' f h hp hp' hf hne => ?_⟩
  have h1 := hs₁ M M' f
  have hc : ∀ n, coneMat (fun n => (M n).submatrix (subEquiv (p n)) (subEquiv (p (n + 1))))
        (fun n => (M' n).submatrix (subEquiv (p' n)) (subEquiv (p' (n + 1))))
        (fun n => (f n).submatrix (subEquiv (p n)) (subEquiv (p' n))) n *
      coneMat (fun n => (M n).submatrix (subEquiv (p n)) (subEquiv (p (n + 1))))
        (fun n => (M' n).submatrix (subEquiv (p' n)) (subEquiv (p' (n + 1))))
        (fun n => (f n).submatrix (subEquiv (p n)) (subEquiv (p' n))) (n + 1) = 0 := by
    have hre : coneMat (fun n => (M n).submatrix (subEquiv (p n)) (subEquiv (p (n + 1))))
        (fun n => (M' n).submatrix (subEquiv (p' n)) (subEquiv (p' (n + 1))))
        (fun n => (f n).submatrix (subEquiv (p n)) (subEquiv (p' n))) = fun n =>
        (coneMat M M' f n).submatrix
          (Equiv.sumCongr (subEquiv (p n)) (shiftEquiv (fun i => subEquiv (p' i)) n))
          (Equiv.sumCongr (subEquiv (p (n + 1)))
            (shiftEquiv (fun i => subEquiv (p' i)) (n + 1))) := by
      funext n
      cases n <;> ext (i | i) (j | j) <;> first | exact i.elim | rfl
    intro n
    rw [hre, submatrix_mul_equiv, h n, submatrix_zero, Pi.zero_apply, Pi.zero_apply]
  have eM : (fun n => (M n).submatrix (subEquiv (p n)) (subEquiv (p (n + 1)))) = _ :=
    funext fun n => submatrix_subEquiv (hp n)
  have eM' : (fun n => (M' n).submatrix (subEquiv (p' n)) (subEquiv (p' (n + 1)))) = _ :=
    funext fun n => submatrix_subEquiv (hp' n)
  have ef : (fun n => (f n).submatrix (subEquiv (p n)) (subEquiv (p' n))) = _ :=
    funext fun n => submatrix_subEquiv (hf n)
  rw [eM, eM', ef] at hc h1
  rw [hs₂ _ _ _ _ _ _ _ _ _ hc hne] at h1
  rw [eq_intUnit_cast_mul h1, intUnit_cast_mul, mul_assoc]

/-- **Doubles.**  Let the indices of the complexes of a double be those of a subcomplex and two
copies of the others, the differentials and the chain map being the given ones on each copy.
Then the square of the torsion of the cone is, up to a sign that only depends on the indices, the
product of the torsions of the cones of the double and of the subcomplex. -/
theorem exists_sq_matTorsion_coneMat_eq_double {κ κ' : ℕ → Type} [∀ n, Fintype (κ n)]
    [∀ n, Fintype (κ' n)] [∀ n, DecidableEq (κ n)] [∀ n, DecidableEq (κ' n)]
    (E : ∀ n, {x // p n x} ⊕ ({x // ¬p n x} ⊕ {x // ¬p n x}) ≃ κ n)
    (E' : ∀ n, {x // p' n x} ⊕ ({x // ¬p' n x} ⊕ {x // ¬p' n x}) ≃ κ' n) {m : ℕ}
    (hι : ∀ i, m < i → IsEmpty (ι i)) (hι' : ∀ i, m < i → IsEmpty (ι' i)) :
    ∃ s : ℤˣ, ∀ (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F)
      (f : ∀ n, Matrix (ι n) (ι' n) F) (D : ∀ n, Matrix (κ n) (κ (n + 1)) F)
      (D' : ∀ n, Matrix (κ' n) (κ' (n + 1)) F) (g : ∀ n, Matrix (κ n) (κ' n) F),
      (∀ n, coneMat M M' f n * coneMat M M' f (n + 1) = 0) →
      (∀ n, coneMat D D' g n * coneMat D D' g (n + 1) = 0) →
      (∀ n x y, ¬p n x → p (n + 1) y → M n x y = 0) →
      (∀ n x y, ¬p' n x → p' (n + 1) y → M' n x y = 0) →
      (∀ n x y, ¬p n x → p' n y → f n x y = 0) →
      (∀ n, (D n).submatrix (E n) (E (n + 1)) =
        fromBlocks ((M n).submatrix Subtype.val Subtype.val)
          (fromCols ((M n).submatrix Subtype.val Subtype.val)
            ((M n).submatrix Subtype.val Subtype.val)) 0
          (fromBlocks ((M n).submatrix Subtype.val Subtype.val) 0 0
            ((M n).submatrix Subtype.val Subtype.val))) →
      (∀ n, (D' n).submatrix (E' n) (E' (n + 1)) =
        fromBlocks ((M' n).submatrix Subtype.val Subtype.val)
          (fromCols ((M' n).submatrix Subtype.val Subtype.val)
            ((M' n).submatrix Subtype.val Subtype.val)) 0
          (fromBlocks ((M' n).submatrix Subtype.val Subtype.val) 0 0
            ((M' n).submatrix Subtype.val Subtype.val))) →
      (∀ n, (g n).submatrix (E n) (E' n) =
        fromBlocks ((f n).submatrix Subtype.val Subtype.val)
          (fromCols ((f n).submatrix Subtype.val Subtype.val)
            ((f n).submatrix Subtype.val Subtype.val)) 0
          (fromBlocks ((f n).submatrix Subtype.val Subtype.val) 0 0
            ((f n).submatrix Subtype.val Subtype.val))) →
      matTorsion (coneMat
          (fun n => ((M n).submatrix Subtype.val Subtype.val :
            Matrix {x // p n x} {y // p (n + 1) y} F))
          (fun n => ((M' n).submatrix Subtype.val Subtype.val :
            Matrix {x // p' n x} {y // p' (n + 1) y} F))
          (fun n => ((f n).submatrix Subtype.val Subtype.val :
            Matrix {x // p n x} {y // p' n y} F))) ≠ 0 →
      matTorsion (coneMat M M' f) ≠ 0 →
      matTorsion (coneMat M M' f) ^ 2 = ((s : ℤ) : F) * (matTorsion (coneMat D D' g) *
        matTorsion (coneMat
          (fun n => ((M n).submatrix Subtype.val Subtype.val :
            Matrix {x // p n x} {y // p (n + 1) y} F))
          (fun n => ((M' n).submatrix Subtype.val Subtype.val :
            Matrix {x // p' n x} {y // p' (n + 1) y} F))
          (fun n => ((f n).submatrix Subtype.val Subtype.val :
            Matrix {x // p n x} {y // p' n y} F)))) := by
  have hE : ∀ i, m < i → IsEmpty (κ i) := fun i hi => (E i).symm.isEmpty_congr.2
    ⟨fun q => (hι i hi).elim (q.elim Subtype.val (Sum.elim Subtype.val Subtype.val))⟩
  have hE' : ∀ i, m < i → IsEmpty (κ' i) := fun i hi => (E' i).symm.isEmpty_congr.2
    ⟨fun q => (hι' i hi).elim (q.elim Subtype.val (Sum.elim Subtype.val Subtype.val))⟩
  have hr := isEmpty_subtype hι fun n x => ¬p n x
  have hr' := isEmpty_subtype hι' fun n x => ¬p' n x
  obtain ⟨s, hs⟩ := exists_matTorsion_coneMat_subcomplex (F := F) p p' hι hι'
  obtain ⟨t₁, ht₁⟩ := exists_matTorsion_coneMat_submatrix (F := F) E E' hE hE'
  obtain ⟨t₂, ht₂⟩ := exists_matTorsion_coneMat_fromBlocks (F := F) (m := m)
    (isEmpty_subtype hι p) (isEmpty_subtype hι' p')
    (κ := fun n => {x // ¬p n x} ⊕ {x // ¬p n x})
    (κ' := fun n => {x // ¬p' n x} ⊕ {x // ¬p' n x})
    (fun i hi => ⟨fun q => q.elim (hr i hi).elim (hr i hi).elim⟩)
    (fun i hi => ⟨fun q => q.elim (hr' i hi).elim (hr' i hi).elim⟩)
  obtain ⟨t₃, ht₃⟩ := exists_matTorsion_coneMat_fromBlocks (F := F) (m := m) hr hr' hr hr'
  refine ⟨t₁ * t₂ * t₃, fun M M' f D D' g h hg hp hp' hf eD eD' eg hA hne => ?_⟩
  have hX := hs M M' f h hp hp' hf hA
  have hB := right_ne_zero_of_mul (right_ne_zero_of_mul (hX ▸ hne))
  have h1 := ht₁ D D' g
  have hc : ∀ n, coneMat (fun n => (D n).submatrix (E n) (E (n + 1)))
        (fun n => (D' n).submatrix (E' n) (E' (n + 1))) (fun n => (g n).submatrix (E n) (E' n)) n *
      coneMat (fun n => (D n).submatrix (E n) (E (n + 1)))
        (fun n => (D' n).submatrix (E' n) (E' (n + 1)))
        (fun n => (g n).submatrix (E n) (E' n)) (n + 1) = 0 := by
    have hre : coneMat (fun n => (D n).submatrix (E n) (E (n + 1)))
        (fun n => (D' n).submatrix (E' n) (E' (n + 1)))
        (fun n => (g n).submatrix (E n) (E' n)) = fun n =>
        (coneMat D D' g n).submatrix (Equiv.sumCongr (E n) (shiftEquiv E' n))
          (Equiv.sumCongr (E (n + 1)) (shiftEquiv E' (n + 1))) := by
      funext n
      cases n <;> ext (i | i) (j | j) <;> first | exact i.elim | rfl
    intro n
    rw [hre, submatrix_mul_equiv, hg n, submatrix_zero, Pi.zero_apply, Pi.zero_apply]
  rw [funext eD, funext eD', funext eg] at hc h1
  obtain ⟨hR, hR', hfR⟩ := chainMap_of_coneMat_mul_eq_zero _ _ _
    (mul_eq_zero_of_matTorsion_ne_zero hB)
  let R : ∀ n, Matrix {x // ¬p n x} {y // ¬p (n + 1) y} F := fun n =>
    (M n).submatrix Subtype.val Subtype.val
  let R' : ∀ n, Matrix {x // ¬p' n x} {y // ¬p' (n + 1) y} F := fun n =>
    (M' n).submatrix Subtype.val Subtype.val
  let fR : ∀ n, Matrix {x // ¬p n x} {y // ¬p' n y} F := fun n =>
    (f n).submatrix Subtype.val Subtype.val
  have hBB := ht₃ R R' fR R R' fR (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (coneMat_mul_eq_zero _ _ _ (fun n => by rw [fromBlocks_multiply]; simp [R, hR n])
      (fun n => by rw [fromBlocks_multiply]; simp [R', hR' n])
      fun n => by rw [fromBlocks_multiply, fromBlocks_multiply]; simp [R, R', fR, hfR n]) hB
  rw [ht₂ _ _ _ _ _ _ _ _ _ hc hA, hBB] at h1
  rw [eq_intUnit_cast_mul h1, hX, intUnit_cast_mul, intUnit_cast_mul, mul_pow, sq,
    intUnit_cast_mul_self, one_mul]
  have e₁ := intUnit_cast_mul_self (F := F) t₁
  have e₂ := intUnit_cast_mul_self (F := F) t₂
  have e₃ := intUnit_cast_mul_self (F := F) t₃
  have key : ∀ a b : F, (a * b) ^ 2 = ((t₁ : ℤ) : F) * ((t₂ : ℤ) : F) * ((t₃ : ℤ) : F) *
      (((t₁ : ℤ) : F) * (((t₂ : ℤ) : F) * (a * (((t₃ : ℤ) : F) * (b * b)))) * a) := fun a b => by
    linear_combination (-a ^ 2 * b ^ 2) *
      (((t₂ : ℤ) : F) ^ 2 * ((t₃ : ℤ) : F) ^ 2 * e₁ + ((t₃ : ℤ) : F) ^ 2 * e₂ + e₃)
  exact key _ _

end SpineCalculus.Torsion
