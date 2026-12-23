/-
In a category labelled by all Young diagrams the object of one box is determined.
-/
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.KazhdanWenzl.BCD.BoxSquare
import Canon.Lemmas.Young.Covers

/-!
# Two labellings by all Young diagrams

A semisimple braided tensor category can be labelled by all Young diagrams, under the one-box rule,
in at most two ways as far as the diagrams of one and of two boxes are concerned.

* `StatementNotions.ncard_adjacent`: a diagram with `c` corners has `2 c + 1` neighbours.
* `StatementNotions.exists_length`: the number of simple summands is additive on classes.
* `StatementNotions.nonempty_iso_oneBox`: two labellings have the same object of one box and, up
  to an exchange, the same objects of two boxes.
-/

open CategoryTheory MonoidalCategory Limits TensorCat Module

namespace StatementNotions

open TubaWenzl YoungDiagram

universe w v u

/-- A diagram with `c` corners has `2 c + 1` neighbours. -/
theorem ncard_adjacent (μ : YoungDiagram) :
    {ν | Adjacent μ ν}.ncard = 2 * μ.removableCells.card + 1 := by
  classical
  have h : {ν | Adjacent μ ν} = ↑(μ.upperCovers ∪ μ.lowerCovers) := by
    ext ν
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, mem_upperCovers, mem_lowerCovers]
    rfl
  have hd : Disjoint μ.upperCovers μ.lowerCovers := Finset.disjoint_left.2 fun ν hu hl => by
    have h1 := (mem_upperCovers.1 hu).2
    have h2 := (mem_lowerCovers.1 hl).2
    omega
  rw [h, Set.ncard_coe_finset, Finset.card_union_of_disjoint hd, card_upperCovers_eq,
    card_lowerCovers_eq, card_addableCells]
  omega

/-- A diagram that is not empty has at least three neighbours. -/
theorem three_le_ncard_adjacent {μ : YoungDiagram} (h : μ ≠ ⊥) :
    3 ≤ {ν | Adjacent μ ν}.ncard := by
  obtain ⟨ν, hle, hc⟩ := exists_lower_adjacent (μ := μ) fun h0 => h (eq_bot_of_card_eq_zero h0)
  have : 0 < μ.lowerCovers.card := Finset.card_pos.2 ⟨ν, mem_lowerCovers.2 ⟨hle, hc⟩⟩
  rw [ncard_adjacent, ← card_lowerCovers_eq]
  omega

section Length

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C]

include k in
/-- The number of simple summands, as an additive function on the classes of objects. -/
theorem exists_length : ∃ L : GrothendieckRing C →+ ℤ,
    ∀ S : C, Simple S → L (GrothendieckRing.mk S) = 1 := by
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_range_eq_simpleClasses k (C := C)
  refine ⟨(b.constr ℤ fun _ => (1 : ℤ)).toAddMonoidHom, fun S hS => ?_⟩
  obtain ⟨i, hi⟩ := hb.ge ⟨S, hS, rfl⟩
  change b.constr ℤ (fun _ => (1 : ℤ)) _ = 1
  rw [← hi, Basis.constr_basis]

end Length

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsTensor k C] [IsSemisimple C]
  {Y Y' : YoungDiagram → C}

omit [BraidedCategory C] [IsAlgClosed k] [IsSemisimple C] in
include k in
/-- The class of the product of a labelled object with that of one box. -/
theorem mk_mul_oneBox (hY : IsBoxRuleLabelling Set.univ Y) (μ : YoungDiagram) :
    (GrothendieckRing.mk (Y μ) * GrothendieckRing.mk (Y oneBox) : GrothendieckRing C) =
      ∑ ν ∈ (finite_setOf_oneBox μ).toFinset, GrothendieckRing.mk (Y ν) := by
  have := IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨hb, ⟨e⟩⟩ := hY.2.2.2.2.2 μ (Set.mem_univ μ)
  have : Finite {ν // ν ∈ Set.univ ∧ Adjacent μ ν} :=
    ((finite_setOf_oneBox μ).subset fun ν hν => hν.2).to_subtype
  have := Fintype.ofFinite {ν // ν ∈ Set.univ ∧ Adjacent μ ν}
  rw [← GrothendieckRing.mk_tensor, GrothendieckRing.mk_eq_of_iso e, GrothendieckRing.mk_biproduct,
    finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype _ (fun ν => (Set.Finite.mem_toFinset _).trans
    ⟨fun h => ⟨Set.mem_univ _, h⟩, fun h => h.2⟩) fun ν => GrothendieckRing.mk (Y ν)).symm

omit [BraidedCategory C] [IsAlgClosed k] [IsSemisimple C] in
include k in
/-- The number of summands of the product of a labelled object with that of one box. -/
theorem length_mul_oneBox (hY : IsBoxRuleLabelling Set.univ Y) {L : GrothendieckRing C →+ ℤ}
    (hL : ∀ S : C, Simple S → L (GrothendieckRing.mk S) = 1) (μ : YoungDiagram) :
    L (GrothendieckRing.mk (Y μ) * GrothendieckRing.mk (Y oneBox)) = {ν | Adjacent μ ν}.ncard := by
  rw [mk_mul_oneBox (k := k) hY, map_sum, Finset.sum_congr rfl fun ν _ =>
    hL _ (hY.2.2.2.1 ν (Set.mem_univ ν)), Finset.sum_const, Nat.smul_one_eq_cast,
    ← Set.ncard_eq_toFinset_card _ (finite_setOf_oneBox μ)]
  rfl

include k in
/-- **Two labellings by all diagrams** have the same object of one box and, up to an exchange, the
same objects of two boxes. -/
theorem nonempty_iso_oneBox (hY : IsBoxRuleLabelling Set.univ Y)
    (hY' : IsBoxRuleLabelling Set.univ Y') :
    Nonempty (Y' oneBox ≅ Y oneBox) ∧
      (Nonempty (Y' twoRow ≅ Y twoRow) ∧ Nonempty (Y' twoCol ≅ Y twoCol) ∨
        Nonempty (Y' twoRow ≅ Y twoCol) ∧ Nonempty (Y' twoCol ≅ Y twoRow)) := by
  classical
  have hm := fun μ : YoungDiagram => Set.mem_univ μ
  have hs := IsBoxRuleLabelling.hasThreeSummandSquare k hY (hm _) (hm _)
  have hs' := IsBoxRuleLabelling.hasThreeSummandSquare k hY' (hm _) (hm _)
  obtain ⟨lam, ⟨-, ⟨e⟩⟩, -⟩ := hY.2.2.2.2.1 (Y' oneBox) hs'.simple
  obtain ⟨p⟩ := hs'.nonempty_exactPairing k
  have hlam : lam ≠ ⊥ := by
    rintro rfl
    obtain ⟨u⟩ := hY.2.2.1
    obtain ⟨u'⟩ := hY'.2.2.1
    have := IsBoxRuleLabelling.label_eq hY' (hm _) (hm _) ⟨e ≪≫ u.symm ≪≫ u'⟩
    exact absurd (congrArg YoungDiagram.card this) (by decide)
  -- the neighbours of the diagram are the common summands of the two squares
  have hn : 3 ≤ finrank k (Y' oneBox ⊗ Y' oneBox ⟶ Y oneBox ⊗ Y oneBox) := by
    let i : (Y oneBox ⊗ Y oneBox) ⊗ Y' oneBox ≅ (Y lam ⊗ Y oneBox) ⊗ Y oneBox :=
      (β_ _ _) ≪≫ whiskerRightIso e _ ≪≫ (α_ _ _ _).symm
    have h := IsBoxRuleLabelling.finrank_hom_box_box k hY (hm lam) (hm lam)
    rw [finrank_hom_tensor_right k _ (Y' oneBox) (Y' oneBox), (Linear.homCongr k e i).finrank_eq, h]
    refine (three_le_ncard_adjacent hlam).trans (Set.ncard_le_ncard ?_ ?_)
    · exact fun ν hν => ⟨⟨hm ν, hν⟩, hν.symm⟩
    · exact (finite_setOf_oneBox lam).subset fun ν hν => hν.1.2
  obtain ⟨u⟩ := hY'.2.2.1
  obtain ⟨α, ⟨-, ⟨a⟩⟩, -⟩ := hY'.2.2.2.2.1 (Y twoRow) hs.simple_left
  obtain ⟨β, ⟨-, ⟨b⟩⟩, -⟩ := hY'.2.2.2.2.1 (Y twoCol) hs.simple_right
  have key : ∀ {T : C} {μ : YoungDiagram}, (T ≅ Y' μ) →
      finrank k (Y' oneBox ⊗ Y' oneBox ⟶ T) = if Adjacent oneBox μ then 1 else 0 := fun t => by
    rw [finrank_hom_symm, (Linear.homCongr k t (Iso.refl _)).finrank_eq,
      IsBoxRuleLabelling.finrank_hom_box k hY' (hm _) (hm _)]
  rw [hs.finrank_hom k, key u, key a, key b] at hn
  have hα : Adjacent oneBox α := by
    by_contra h
    rw [if_neg h] at hn
    split_ifs at hn <;> omega
  have hβ : Adjacent oneBox β := by
    by_contra h
    rw [if_neg h] at hn
    split_ifs at hn <;> omega
  have hne : α ≠ β := by
    rintro rfl
    exact hs.left_right.false (a ≪≫ b.symm)
  have hα0 : α ≠ ⊥ := by
    rintro rfl
    exact hs.unit_left.false (u ≪≫ a.symm)
  have hβ0 : β ≠ ⊥ := by
    rintro rfl
    exact hs.unit_right.false (u ≪≫ b.symm)
  have htwo : Nonempty (Y' twoRow ≅ Y twoRow) ∧ Nonempty (Y' twoCol ≅ Y twoCol) ∨
      Nonempty (Y' twoRow ≅ Y twoCol) ∧ Nonempty (Y' twoCol ≅ Y twoRow) := by
    rcases ((oneBox_box_iff α).1 hα).resolve_left hα0 with rfl | rfl <;>
      rcases ((oneBox_box_iff β).1 hβ).resolve_left hβ0 with rfl | rfl
    · exact (hne rfl).elim
    · exact Or.inl ⟨⟨a.symm⟩, ⟨b.symm⟩⟩
    · exact Or.inr ⟨⟨b.symm⟩, ⟨a.symm⟩⟩
    · exact (hne rfl).elim
  refine ⟨?_, htwo⟩
  by_contra hcon
  have hbox : ¬ Adjacent lam ⊥ := fun h => hcon ⟨e ≪≫ eqToIso (congrArg Y
    ((oneBox_bot_iff lam).1 h.symm))⟩
  -- the two squares are equal, so the number of summands of the cube can be found in two ways
  obtain ⟨L, hL⟩ := exists_length k C
  have hsq : (GrothendieckRing.mk (Y' oneBox) * GrothendieckRing.mk (Y' oneBox) :
      GrothendieckRing C) = GrothendieckRing.mk (Y oneBox) * GrothendieckRing.mk (Y oneBox) := by
    rw [← GrothendieckRing.mk_tensor, ← GrothendieckRing.mk_tensor, hs.mk_sq, hs'.mk_sq]
    rcases htwo with ⟨⟨i⟩, ⟨j⟩⟩ | ⟨⟨i⟩, ⟨j⟩⟩
    · rw [GrothendieckRing.mk_eq_of_iso i, GrothendieckRing.mk_eq_of_iso j]
    · rw [GrothendieckRing.mk_eq_of_iso i, GrothendieckRing.mk_eq_of_iso j, add_right_comm]
  have hleft : 9 ≤ L (GrothendieckRing.mk (Y lam) * GrothendieckRing.mk (Y oneBox) *
      GrothendieckRing.mk (Y oneBox)) := by
    rw [mk_mul_oneBox (k := k) hY, Finset.sum_mul, map_sum]
    have h3 : 3 ≤ (finite_setOf_oneBox lam).toFinset.card :=
      (three_le_ncard_adjacent hlam).trans_eq (Set.ncard_eq_toFinset_card _ _)
    refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ 3 fun ν hν => ?_)
    · rw [nsmul_eq_mul]
      omega
    · rw [length_mul_oneBox (k := k) hY hL]
      have hν' : Adjacent lam ν := (Set.Finite.mem_toFinset (finite_setOf_oneBox lam)).1 hν
      exact_mod_cast three_le_ncard_adjacent fun h0 => hbox (h0 ▸ hν')
  have hright : L (GrothendieckRing.mk (Y' oneBox) * GrothendieckRing.mk (Y' oneBox) *
      GrothendieckRing.mk (Y' oneBox)) = 7 := by
    rw [← GrothendieckRing.mk_tensor, hs'.mk_sq, add_mul, add_mul, one_mul, map_add, map_add,
      hL _ hs'.simple, length_mul_oneBox (k := k) hY' hL, length_mul_oneBox (k := k) hY' hL,
      ncard_adjacent, ncard_adjacent]
    rfl
  rw [hsq, ← hsq, mul_assoc, hsq, ← mul_assoc, GrothendieckRing.mk_eq_of_iso e] at hright
  omega

end StatementNotions
