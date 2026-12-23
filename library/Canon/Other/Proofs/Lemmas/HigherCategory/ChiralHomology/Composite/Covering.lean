import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.BarBoxes
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Mathlib.Order.Interval.Set.Infinite

/-!
# Boxes covering given points

Any finite set of points of the box over `φ` lies in the union of some system of boxes, and the
systems whose unions contain given points have a contractible nerve, as gaps may be joined.
-/

open CategoryTheory Limits Opposite Set

namespace Canon.Bordism

namespace GapSystem

variable {k : ℕ} {W : CutWindows k} {a b : Fin (k + 1)}

/-- The system of gaps consisting of the two outer ends and finitely many points in the windows,
one at least in each of them. -/
noncomputable def ofPoints (hab : a ≤ b) (c : Fin (k + 1) → ℝ)
    (hc : ∀ j, a < j → j < b → c j ∈ W.window a b j) : GapSystem W a b where
  gaps := {W.lo a, W.hi b} ∪ c '' {j | a < j ∧ j < b}
  exists_intervals := by
    classical
    refine ⟨({W.lo a, W.hi b} ∪ (Finset.univ.filter fun j ↦ a < j ∧ j < b).image c :
      Finset ℝ).image fun x ↦ (x, x), Set.ext fun x ↦ ?_⟩
    simp [eq_comm, or_assoc, or_left_comm]
  subset_windows x hx := by
    rcases hx with (rfl | rfl) | ⟨j, hj, rfl⟩
    · exact ⟨a, le_rfl, hab, le_rfl, (W.lo_lt_hi a).le, fun h ↦ absurd h (lt_irrefl _),
        fun _ ↦ W.lo_lt_hi a⟩
    · exact ⟨b, hab, le_rfl, (W.lo_lt_hi b).le, le_rfl, fun _ ↦ W.lo_lt_hi b,
        fun h ↦ absurd h (lt_irrefl _)⟩
    · exact ⟨j, hc j hj.1 hj.2⟩
  lo_mem := Or.inl (Or.inl rfl)
  hi_mem := Or.inl (Or.inr rfl)
  meets j ha hb := by
    rcases ha.eq_or_lt with rfl | ha'
    · exact ⟨_, Or.inl (Or.inl rfl), le_rfl, hb, le_rfl, (W.lo_lt_hi a).le,
        fun h ↦ absurd h (lt_irrefl _), fun _ ↦ W.lo_lt_hi a⟩
    rcases hb.eq_or_lt with rfl | hb'
    · exact ⟨_, Or.inl (Or.inr rfl), ha, le_rfl, (W.lo_lt_hi _).le, le_rfl,
        fun _ ↦ W.lo_lt_hi _, fun h ↦ absurd h (lt_irrefl _)⟩
    exact ⟨c j, Or.inr ⟨j, ⟨ha', hb'⟩, rfl⟩, hc j ha' hb'⟩

/-- Finitely many points strictly between the outer ends avoid the gaps of some system. -/
theorem exists_avoiding (hab : a ≤ b) {K : Set ℝ} (hK : K.Finite)
    (hlo : W.lo a ∉ K) (hhi : W.hi b ∉ K) : ∃ X : GapSystem W a b, Disjoint K X.gaps := by
  choose c hc hcK using fun j : Fin (k + 1) ↦ ((Ioo_infinite (W.lo_lt_hi j)).sdiff hK).nonempty
  refine ⟨ofPoints hab c fun j h h' ↦ ⟨h.le, h'.le, (hc j).1.le, (hc j).2.le, fun _ ↦ (hc j).1,
    fun _ ↦ (hc j).2⟩, Set.disjoint_left.2 fun x hxK hx ↦ ?_⟩
  rcases hx with (rfl | rfl) | ⟨j, -, rfl⟩
  exacts [hlo hxK, hhi hxK, hcK j hxK]

end GapSystem

namespace BarBoxes

variable {n : ℕ} {k : MultiSimplex n} {I : IntervalGrid (fun i ↦ (k i).len) 0}
  {φ : MultiSimplex.one n ⟶ k}

/-- Finitely many points of the box over `φ` lie in the union of some system of boxes. -/
theorem exists_subset_union {K : Set (Fin n → ℝ)} (hK : K.Finite)
    (β : Fin (∏ i, ((top I φ).index i).len)) (hKt : K ⊆ (top I φ).box β) :
    ∃ X : BarBoxes I φ, K ⊆ X.union := by
  choose X hX using fun i ↦ GapSystem.exists_avoiding (W := windows I i)
    (firstVertex_le_lastVertex φ i) (hK.image (· i))
    (by rintro ⟨t, ht, e⟩; exact (hKt ht i).1.ne' e)
    (by rintro ⟨t, ht, e⟩; exact (hKt ht i).2.ne e)
  exact ⟨X, fun t ht ↦ mem_union_iff.2 fun i ↦ ⟨⟨(hKt ht i).1.le, (hKt ht i).2.le⟩,
    Set.disjoint_left.1 (hX i) ⟨t, ht, rfl⟩⟩⟩

/-- The systems of boxes whose unions contain given points have a contractible nerve, if there are
any. -/
theorem isWeakEquivalence_terminalFrom_nerve_covering {K : Set (Fin n → ℝ)} {X₀ : BarBoxes I φ}
    (h₀ : K ⊆ X₀.union) : IsWeakEquivalence (terminal.from (nerve
      (ObjectProperty.FullSubcategory fun X : BarBoxes I φ ↦ K ⊆ X.union))) := by
  let G : (ObjectProperty.FullSubcategory fun X : BarBoxes I φ ↦ K ⊆ X.union) →
      ObjectProperty.FullSubcategory fun X : BarBoxes I φ ↦ K ⊆ X.union := fun X ↦
    ⟨fun i ↦ (X.obj i).union (X₀ i), fun t ht ↦ mem_union_iff.2 fun i ↦
      ⟨(mem_union_iff.1 (h₀ ht) i).1, fun hg ↦ hg.elim (mem_union_iff.1 (X.property ht) i).2
        (mem_union_iff.1 (h₀ ht) i).2⟩⟩
  exact isWeakEquivalence_terminalFrom_nerve_of_subsingleton G ⟨X₀, h₀⟩
    (fun _ _ ↦ ⟨fun _ _ ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩)
    (fun X ↦ ⟨ObjectProperty.homMk (homOfLE fun i ↦ GapSystem.union_le_left _ _)⟩)
    (fun X ↦ ⟨ObjectProperty.homMk (homOfLE fun i ↦ GapSystem.union_le_right _ _)⟩)
    (fun f ↦ ⟨ObjectProperty.homMk
      (homOfLE fun i ↦ GapSystem.union_mono (leOfHom f.hom i) le_rfl)⟩)

end BarBoxes

end Canon.Bordism
