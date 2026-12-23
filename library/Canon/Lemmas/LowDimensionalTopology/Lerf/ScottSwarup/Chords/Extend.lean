/-
Adjoining an orbit of a chord to an unlinked family; orbits of arrows.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Chords.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Orbits of arrows of a family of chords and extensions of families

The group acts on the arrows of an unlinked family with finitely many orbits.  A pair whose
translates are unlinked with each other and with the family can be adjoined, which increases the
number of orbits; so where this number is bounded above, every family extends to a maximal one.

## Main definitions and results

* `LowDimensionalTopology.Lerf.Chords.Family.Arrow`: the ordered chords of a family, with the group action.
* `LowDimensionalTopology.Lerf.Chords.Family.neighbours`: the family of the pairs of neighbours.
* `LowDimensionalTopology.Lerf.Chords.Family.adjoin`: the family with one more orbit of chords.
* `LowDimensionalTopology.Lerf.Chords.Family.exists_isMaximal`: maximal families exist.
-/

open Set MulAction

namespace LowDimensionalTopology.Lerf.Chords

variable {G V : Type*} [Group G] [MulAction G V] {K : Circle G V}

namespace Family

variable (M : Family K) {a b p q : V}

/-- The ordered chords of a family. -/
abbrev Arrow : Type _ := {d : V × V // M.adj d.1 d.2}

/-- The group moves the arrows. -/
instance : MulAction G M.Arrow where
  smul g d := ⟨g • d.1, (M.smul_iff g).2 d.2⟩
  one_smul d := Subtype.ext (one_smul G d.1)
  mul_smul g h d := Subtype.ext (mul_smul g h d.1)

theorem arrow_free (g : G) (d : M.Arrow) (h : g • d = d) : g = 1 :=
  K.free g d.1.1 (congrArg (fun x : M.Arrow => x.1.1) h)

/-- Finitely many orbits of arrows. -/
instance finite_arrowOrbits : Finite (orbitRel.Quotient G M.Arrow) := by
  obtain ⟨Q, hQ⟩ := K.orbits
  have : ∀ q : Q, Finite {b // M.adj q b} := fun q => (M.finite_adj q).to_subtype
  refine Finite.of_surjective (fun x : Σ q : Q, {b // M.adj q b} =>
    (Quotient.mk (orbitRel G M.Arrow) ⟨(x.1.1, x.2.1), x.2.2⟩ : orbitRel.Quotient G M.Arrow)) ?_
  refine Quotient.ind fun ⟨⟨a, b⟩, hab⟩ => ?_
  obtain ⟨g, q, hq, rfl⟩ := hQ a
  refine ⟨⟨⟨q, hq⟩, g⁻¹ • b, (M.smul_iff g).1 (by rwa [smul_inv_smul])⟩, ?_⟩
  refine Quotient.sound ⟨g⁻¹, Subtype.ext ?_⟩
  exact Prod.ext (inv_smul_smul g q) rfl

/-- The number of orbits of arrows. -/
noncomputable def numArrows : ℕ := Nat.card (orbitRel.Quotient G M.Arrow)

/-- The family of the pairs of neighbours alone. -/
def neighbours (K : Circle G V) : Family K where
  adj a b := b = K.next a ∨ a = K.next b
  symm := Or.symm
  irrefl a := by rintro (h | h) <;> exact K.next_ne a h.symm
  smul_iff g := by simp only [K.next_smul, smul_left_cancel_iff, implies_true]
  adj_next _ := Or.inl rfl
  unlinked := by
    rintro a b c d (rfl | rfl) -
    · exact Circle.not_linked_next
    · exact fun h => Circle.not_linked_next (Circle.linked_swap₁.1 h)
  finite_adj a := ((Set.finite_singleton (K.next a)).union
    ((Set.finite_singleton a).preimage K.next_injective.injOn)).subset fun b hb => by
      rcases hb with h | h
      · exact Or.inl h
      · exact Or.inr h.symm

/-- The family with one more orbit of chords. -/
def adjoin (a b : V) (hab : a ≠ b) (hM : ∀ c d, M.adj c d → ¬ K.Linked a b c d)
    (hself : ∀ g : G, ¬ K.Linked a b (g • a) (g • b)) : Family K where
  adj x y := M.adj x y ∨ ∃ g : G, (g • a = x ∧ g • b = y) ∨ (g • a = y ∧ g • b = x)
  symm := by
    rintro x y (h | ⟨g, h⟩)
    · exact Or.inl (M.symm h)
    · exact Or.inr ⟨g, h.symm⟩
  irrefl := by
    rintro x (h | ⟨g, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact M.irrefl x h
    · exact hab (smul_left_cancel g (h1.trans h2.symm))
    · exact hab (smul_left_cancel g (h1.trans h2.symm))
  smul_iff := by
    intro k x y
    refine or_congr (M.smul_iff k) ⟨?_, ?_⟩
    · rintro ⟨g, h⟩
      refine ⟨k⁻¹ * g, ?_⟩
      simp only [mul_smul, inv_smul_eq_iff]
      exact h
    · rintro ⟨g, h⟩
      exact ⟨k * g, by simpa only [mul_smul, smul_left_cancel_iff] using h⟩
  adj_next x := Or.inl (M.adj_next x)
  unlinked := by
    have key : ∀ {x y : V} (g : G), M.adj x y → ¬ K.Linked (g • a) (g • b) x y := by
      intro x y g hxy h
      refine hM (g⁻¹ • x) (g⁻¹ • y) ((M.smul_iff g⁻¹).2 hxy) ?_
      rw [← Circle.linked_smul g, smul_inv_smul, smul_inv_smul]
      exact h
    have key' : ∀ g k : G, ¬ K.Linked (g • a) (g • b) (k • a) (k • b) := by
      intro g k h
      refine hself (g⁻¹ * k) ?_
      rw [← Circle.linked_smul g, mul_smul, mul_smul, smul_inv_smul, smul_inv_smul]
      exact h
    rintro x y z w (h | ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) (h' | ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact M.unlinked h h'
    · exact fun e => key k h (Circle.linked_symm e)
    · exact fun e => key k h (Circle.linked_symm (Circle.linked_swap₂.1 e))
    · exact key g h'
    · exact key' g k
    · exact fun e => key' g k (Circle.linked_swap₂.1 e)
    · exact fun e => key g h' (Circle.linked_swap₁.1 e)
    · exact fun e => key' g k (Circle.linked_swap₁.1 e)
    · exact fun e => key' g k (Circle.linked_swap₁.1 (Circle.linked_swap₂.1 e))
  finite_adj x := by
    have hfin : ∀ c : V, {g : G | g • c = x}.Subsingleton := by
      intro c g hg k hk
      have : (k⁻¹ * g) • c = c := by rw [mul_smul, hg, ← hk, inv_smul_smul]
      exact (inv_mul_eq_one.1 (K.free _ _ this)).symm
    refine ((M.finite_adj x).union (((hfin a).finite.image (· • b)).union
      ((hfin b).finite.image (· • a)))).subset ?_
    rintro y (h | ⟨g, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨g, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨g, h2, h1⟩)

variable {M}

theorem numArrows_lt {M' : Family K} (h : ∀ a b, M.adj a b → M'.adj a b) (hab : M'.adj a b)
    (hnot : ¬ M.adj a b) : M.numArrows < M'.numArrows := by
  classical
  have := Fintype.ofFinite (orbitRel.Quotient G M.Arrow)
  have := Fintype.ofFinite (orbitRel.Quotient G M'.Arrow)
  let f : orbitRel.Quotient G M.Arrow → orbitRel.Quotient G M'.Arrow :=
    Quotient.map (sa := orbitRel G M.Arrow) (sb := orbitRel G M'.Arrow)
      (fun d : M.Arrow => (⟨d.1, h _ _ d.2⟩ : M'.Arrow)) (by
      rintro _ y ⟨g, rfl⟩
      exact ⟨g, rfl⟩)
  have hf : Function.Injective f := by
    refine fun x y => Quotient.inductionOn₂ x y fun d e hde => ?_
    obtain ⟨g, hg⟩ := Quotient.exact hde
    exact Quotient.sound ⟨g, Subtype.ext (congrArg (fun z : M'.Arrow => z.1) hg)⟩
  have hnotsurj : ¬ Function.Surjective f := by
    intro hs
    obtain ⟨x, hx⟩ := hs (Quotient.mk _ ⟨(a, b), hab⟩)
    induction x using Quotient.inductionOn with
    | h d =>
      obtain ⟨g, hg⟩ := Quotient.exact hx
      have e : g • (a, b) = d.1 := congrArg (fun z : M'.Arrow => z.1) hg
      have hd := d.2
      rw [← e] at hd
      exact hnot ((M.smul_iff g).1 hd)
  simp only [numArrows, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective f hf hnotsurj

variable (M)

/-- No pair can be adjoined to a maximal family. -/
def IsMaximal : Prop :=
  ∀ a b, a ≠ b → (∀ c d, M.adj c d → ¬ K.Linked a b c d) →
    (∀ g : G, ¬ K.Linked a b (g • a) (g • b)) → M.adj a b

theorem exists_isMaximal {N : ℕ} (hN : ∀ M : Family K, M.numArrows ≤ N) :
    ∃ M' : Family K, M'.IsMaximal ∧ ∀ a b, M.adj a b → M'.adj a b := by
  suffices key : ∀ k : ℕ, ∀ M : Family K, N - M.numArrows ≤ k →
      ∃ M' : Family K, M'.IsMaximal ∧ ∀ a b, M.adj a b → M'.adj a b from key _ M le_rfl
  intro k
  induction k with
  | zero =>
    refine fun M hM => ⟨M, fun a b hab h1 h2 => by_contra fun hnot => ?_, fun _ _ => id⟩
    have := numArrows_lt (M' := M.adjoin a b hab h1 h2) (fun x y => Or.inl)
      (Or.inr ⟨1, Or.inl ⟨one_smul G a, one_smul G b⟩⟩) hnot
    have := hN (M.adjoin a b hab h1 h2)
    omega
  | succ k ih =>
    intro M hM
    by_cases hmax : M.IsMaximal
    · exact ⟨M, hmax, fun _ _ => id⟩
    simp only [IsMaximal, not_forall, exists_prop] at hmax
    obtain ⟨a, b, hab, h1, h2, hnot⟩ := hmax
    have := numArrows_lt (M' := M.adjoin a b hab h1 h2) (fun x y => Or.inl)
      (Or.inr ⟨1, Or.inl ⟨one_smul G a, one_smul G b⟩⟩) hnot
    obtain ⟨M', hM', hle⟩ := ih (M.adjoin a b hab h1 h2) (by
      have := hN (M.adjoin a b hab h1 h2)
      omega)
    exact ⟨M', hM', fun x y h => hle x y (Or.inl h)⟩

end Family

end LowDimensionalTopology.Lerf.Chords
