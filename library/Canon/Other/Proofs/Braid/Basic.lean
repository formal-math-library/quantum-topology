import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# The braid group on `n` strands

The braid group is given by Artin's presentation. The generators are indexed by `Fin (n - 1)`,
so that `BraidGroup.σ i` is the classical generator with subscript `i + 1`, interchanging the
strands in the positions `i` and `i + 1` (counted from `0`).
-/

namespace Canon

/-- The relators of Artin's presentation: the commutators of two generators whose indices differ
by at least two, and the relators `σᵢσⱼσᵢ(σⱼσᵢσⱼ)⁻¹` for neighbouring indices. -/
def braidRels (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | ∃ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j ∧
      r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹} ∪
  {r | ∃ i j : Fin (n - 1), (i : ℕ) + 1 = j ∧
      r = FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹}

/-- The braid group `B_n`: generators `σ₀, …, σ_{n-2}`, far-apart ones commute and neighbouring
ones satisfy the braid relation.


-/
def BraidGroup (n : ℕ) : Type := PresentedGroup (braidRels n)
deriving Group

/-- A braid word: a list of letters, a letter being a generator with a sign, where `true` is the
exponent `+1` and `false` the exponent `-1`.


-/
abbrev BraidWord (n : ℕ) : Type := List (Fin (n - 1) × Bool)

namespace BraidGroup

variable {n : ℕ} {G : Type*} [Group G]

/-- Artin's generator: the strand in position `i` crosses the one in position `i + 1`
positively.


-/
def σ (i : Fin (n - 1)) : BraidGroup n := PresentedGroup.of i

theorem σ_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) : σ i * σ j = σ j * σ i :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inl ⟨i, j, h, rfl⟩)

theorem commute_σ {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    Commute (σ i) (σ j) :=
  h.elim σ_comm fun h => (σ_comm h).symm

theorem σ_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    σ i * σ j * σ i = σ j * σ i * σ j :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inr ⟨i, j, h, rfl⟩)

/-- A braid is a product of generators and their inverses. -/
theorem induction_on {C : BraidGroup n → Prop} (β : BraidGroup n) (one : C 1)
    (σ_mul : ∀ i β, C β → C (σ i * β)) (inv_σ_mul : ∀ i β, C β → C ((σ i)⁻¹ * β)) : C β := by
  have h : β ∈ Subgroup.closure (Set.range (σ (n := n))) := by
    have := PresentedGroup.closure_range_of (braidRels n)
    exact this ▸ Subgroup.mem_top β
  induction h using Subgroup.closure_induction_left with
  | one => exact one
  | mul_left x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    exact σ_mul i y ih
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    exact inv_σ_mul i y ih

/-- The homomorphism out of the braid group given by images of the generators that satisfy
Artin's relations. -/
def lift (f : Fin (n - 1) → G)
    (hcomm : ∀ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j → f i * f j * f i = f j * f i * f j) :
    BraidGroup n →* G :=
  PresentedGroup.toGroup (f := f) (rels := braidRels n) <| by
    rintro r (⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact hcomm i j h
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact hbraid i j h

@[simp]
theorem lift_σ (f : Fin (n - 1) → G) (hcomm hbraid) (i : Fin (n - 1)) :
    lift f hcomm hbraid (σ i) = f i :=
  PresentedGroup.toGroup.of _

@[ext]
theorem hom_ext {φ ψ : BraidGroup n →* G} (h : ∀ i, φ (σ i) = ψ (σ i)) : φ = ψ :=
  PresentedGroup.ext h

/-- The braid represented by a braid word, the product of its letters from left to right.

-/
def ofWord (w : BraidWord n) : BraidGroup n :=
  (w.map fun l => cond l.2 (σ l.1) (σ l.1)⁻¹).prod

@[simp] theorem ofWord_nil : ofWord ([] : BraidWord n) = 1 := rfl

@[simp]
theorem ofWord_cons (l : Fin (n - 1) × Bool) (w : BraidWord n) :
    ofWord (l :: w) = cond l.2 (σ l.1) (σ l.1)⁻¹ * ofWord w :=
  List.prod_cons

@[simp]
theorem ofWord_append (v w : BraidWord n) : ofWord (v ++ w) = ofWord v * ofWord w := by
  simp [ofWord]

theorem ofWord_surjective : Function.Surjective (ofWord (n := n)) := fun β => by
  induction β using induction_on with
  | one => exact ⟨[], rfl⟩
  | σ_mul i β ih =>
    obtain ⟨w, rfl⟩ := ih
    exact ⟨(i, true) :: w, by simp⟩
  | inv_σ_mul i β ih =>
    obtain ⟨w, rfl⟩ := ih
    exact ⟨(i, false) :: w, by simp⟩

/-- The position `i` of the left strand at a generator, among the `n` positions. -/
def left (i : Fin (n - 1)) : Fin n := ⟨i, by omega⟩

/-- The position `i + 1` of the right strand at a generator, among the `n` positions. -/
def right (i : Fin (n - 1)) : Fin n := ⟨i + 1, by omega⟩

private theorem swap_braid {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    Equiv.swap a b * Equiv.swap b c * Equiv.swap a b =
      Equiv.swap b c * Equiv.swap a b * Equiv.swap b c := by
  rw [Equiv.swap_mul_swap_mul_swap hab hac, Equiv.swap_comm a b, Equiv.swap_comm b c,
    Equiv.swap_mul_swap_mul_swap hbc.symm hac.symm]
  exact Equiv.swap_comm _ _

/-- The permutation underlying a braid, as a homomorphism to the symmetric group; it sends each
generator to the transposition of its two positions.


-/
def toPerm : BraidGroup n →* Equiv.Perm (Fin n) :=
  lift (fun i => Equiv.swap (left i) (right i))
    (fun i j h => by
      ext x
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, left, right, Fin.ext_iff]
      grind)
    (fun i j h => by
      have hj : left j = right i := by ext; simp [left, right, h]
      rw [hj]
      apply swap_braid <;> simp [left, right, Fin.ext_iff] <;> omega)

@[simp]
theorem toPerm_σ (i : Fin (n - 1)) : toPerm (σ i) = Equiv.swap (left i) (right i) :=
  lift_σ _ _ _ i

/-- The pure braid group `P_n`: the braids whose underlying permutation is the identity.

-/
def pureBraidGroup (n : ℕ) : Subgroup (BraidGroup n) := toPerm.ker

/-- The exponent sum of a braid, with values in the infinite cyclic group (written
multiplicatively) and value one on every generator; for `n ≥ 2` it is the abelianisation map.

-/
def exponentSum : BraidGroup n →* Multiplicative ℤ :=
  lift (fun _ => Multiplicative.ofAdd 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

@[simp]
theorem exponentSum_σ (i : Fin (n - 1)) : exponentSum (σ i) = Multiplicative.ofAdd 1 :=
  lift_σ _ _ _ i

/-- The homomorphism that adds straight strands on the right.


-/
def inclusion {m : ℕ} (h : m ≤ n) : BraidGroup m →* BraidGroup n :=
  lift (fun i => σ ⟨i, by omega⟩) (fun _ _ h' => σ_comm h') (fun _ _ h' => σ_braid h')

@[simp]
theorem inclusion_σ {m : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    inclusion h (σ i) = σ ⟨i, by omega⟩ :=
  lift_σ _ _ _ i

/-- The homomorphism that puts a braid on the positions from `k` on, with straight strands on
either side: it raises indices by `k`.

-/
def shift (k : ℕ) {m : ℕ} (h : k + m ≤ n) : BraidGroup m →* BraidGroup n :=
  lift (fun i => σ ⟨k + i, by omega⟩) (fun _ _ h' => σ_comm (by simpa [add_assoc] using h'))
    (fun _ _ h' => σ_braid (by simp [← h', add_assoc]))

@[simp]
theorem shift_σ (k : ℕ) {m : ℕ} (h : k + m ≤ n) (i : Fin (m - 1)) :
    shift k h (σ i) = σ ⟨k + i, by omega⟩ :=
  lift_σ _ _ _ i

end BraidGroup

end Canon
