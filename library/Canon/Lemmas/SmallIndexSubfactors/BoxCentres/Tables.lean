import Canon.Lemmas.SmallIndexSubfactors.BoxCentres.InvariantMatrices
import Canon.Lemmas.SmallIndexSubfactors.FiveTransitive
import Mathlib.Algebra.Module.PUnit

/-!
# Centres of the boxes of the two group–subgroup models that are not self-dual

For the alternating and the symmetric group of degree five the invariant matrices on quadruples
of points have a centre of dimension `5` and `7`, the numbers of conjugacy classes. The invariant
matrices on quintuples that vanish unless the first and last points agree have a centre of
dimension `7` and `8`: the classes of the stabilisers of one point and of two points.

## Main results

* `SmallIndexSubfactors.finrank_center_box_four`
* `SmallIndexSubfactors.finrank_center_box_five`
* `SmallIndexSubfactors.finrank_center_box_four_ne_five`
-/

open Equiv MulAction Module

namespace SmallIndexSubfactors

/-- The elements of the alternating group of degree five for `k = 3`, all permutations else. -/
def InBigGroup (k : Fin 5) (g : Perm (Fin 5)) : Prop :=
  k = 3 → Perm.sign g = 1

instance (k : Fin 5) (g : Perm (Fin 5)) : Decidable (InBigGroup k g) :=
  inferInstanceAs (Decidable (_ → _))

/-- The two big groups, by the sign. -/
theorem mem_fivePointGroup_iff {k : Fin 5} (hk : k = 3 ∨ k = 4) (g : Perm (Fin 5)) :
    g ∈ fivePointGroup k ↔ InBigGroup k g := by
  rcases hk with rfl | rfl
  · exact ⟨fun h _ => Perm.mem_alternatingGroup.1 h,
      fun h => Perm.mem_alternatingGroup.2 (h rfl)⟩
  · exact ⟨fun _ h => absurd h (by decide), fun _ => Subgroup.mem_top g⟩

/-- A permutation of five points that fixes four of them is the identity. -/
theorem eq_one_of_fixed : ∀ g : Perm (Fin 5),
    4 ≤ (Finset.univ.filter fun x => g x = x).card → g = 1 := by
  decide +kernel

/-- Two points can be completed by three to at least four distinct ones. -/
theorem exists_four_le_card : ∀ a b : Fin 5, ∃ c d e : Fin 5,
    4 ≤ (({a, c, d, e, b} : Finset (Fin 5))).card := by
  decide +kernel

/-- The number of classes from a list of representatives. -/
theorem natCard_quotient_eq {α : Type*} (s : Setoid α) {m : ℕ} (r : Fin m → α)
    (hr : ∀ a, ∃ i, s.r (r i) a) (hinj : ∀ i j, s.r (r i) (r j) → i = j) :
    Nat.card (Quotient s) = m := by
  rw [← Nat.card_fin m]
  refine (Nat.card_eq_of_bijective (fun i => Quotient.mk s (r i))
    ⟨fun i j h => hinj i j (Quotient.exact h), fun q => ?_⟩).symm
  induction q using Quotient.inductionOn with
  | h a => exact (hr a).imp fun i hi => Quotient.sound hi

/-- The numbers of fixed points of a permutation and of its square, which cut the searches
below down to one representative or two. -/
def fixedCounts (g : Perm (Fin 5)) : ℕ × ℕ :=
  ((Finset.univ.filter fun x => g x = x).card, (Finset.univ.filter fun x => g (g x) = x).card)

/-- Representatives of the conjugacy classes. -/
def classReps (k : Fin 5) : List (Perm (Fin 5)) :=
  if k = 3 then [1, swap 0 1 * swap 2 3, swap 0 1 * swap 1 2, finRotate 5, finRotate 5 ^ 2]
  else [1, swap 0 1, swap 0 1 * swap 2 3, swap 0 1 * swap 1 2, swap 0 1 * swap 1 2 * swap 3 4,
    swap 0 1 * swap 1 2 * swap 2 3, finRotate 5]

/-- The representatives are in the group and pairwise not conjugate. -/
theorem classReps_spec : ∀ k : Fin 5, k = 3 ∨ k = 4 →
    (∀ p ∈ classReps k, InBigGroup k p) ∧
    (classReps k).Pairwise fun p q => ∀ h, h * p = q * h → ¬InBigGroup k h := by
  decide +kernel

/-- Every element is conjugate to one of the representatives with its fixed-point counts. -/
theorem classReps_complete : ∀ k : Fin 5, k = 3 ∨ k = 4 → ∀ g, InBigGroup k g →
    ∃ p ∈ classReps k, fixedCounts p = fixedCounts g ∧
      ∃ h, h * p = g * h ∧ InBigGroup k h := by
  decide +kernel

/-- Representatives of the pairs of two points and an element fixing both. -/
def loopReps (k : Fin 5) : List ((Fin 5 × Fin 5) × Perm (Fin 5)) :=
  if k = 3 then [((0, 0), 1), ((0, 0), swap 1 2 * swap 3 4), ((0, 0), swap 1 2 * swap 2 3),
    ((0, 0), swap 2 3 * swap 1 2), ((0, 1), 1), ((0, 1), swap 2 3 * swap 3 4),
    ((0, 1), swap 3 4 * swap 2 3)]
  else [((0, 0), 1), ((0, 0), swap 1 2), ((0, 0), swap 1 2 * swap 3 4),
    ((0, 0), swap 1 2 * swap 2 3), ((0, 0), swap 1 2 * swap 2 3 * swap 3 4), ((0, 1), 1),
    ((0, 1), swap 2 3), ((0, 1), swap 2 3 * swap 3 4)]

/-- The representatives are pairs, pairwise not conjugate, and meet every class. -/
theorem loopReps_spec : ∀ k : Fin 5, k = 3 ∨ k = 4 →
    (∀ p ∈ loopReps k, InBigGroup k p.2 ∧ p.2 p.1.1 = p.1.1 ∧ p.2 p.1.2 = p.1.2) ∧
    ((loopReps k).Pairwise fun p q =>
      ∀ h, (h p.1.1, h p.1.2) = q.1 → h * p.2 = q.2 * h → ¬InBigGroup k h) := by
  decide +kernel

/-- Every pair is conjugate to one of the representatives. -/
theorem loopReps_complete : ∀ k : Fin 5, k = 3 ∨ k = 4 → ∀ g, InBigGroup k g →
    ∀ a, g a = a → ∀ b, g b = b → ∃ p ∈ loopReps k,
      ((p.1.1 = p.1.2 ↔ a = b) ∧ fixedCounts p.2 = fixedCounts g) ∧
      ∃ h, h p.1.1 = a ∧ h p.1.2 = b ∧ h * p.2 = g * h ∧ InBigGroup k h := by
  decide +kernel

/-- The dimension of the centre of the invariant matrices on quadruples is the number of
conjugacy classes: `5` and `7`. -/
theorem finrank_center_box_four {k : Fin 5} (hk : k = 3 ∨ k = 4) :
    finrank ℂ (Subalgebra.center ℂ
      (invariantBlocks (fivePointGroup k) fun _ : Fin 4 → Fin 5 => PUnit.unit.{1})) =
      if k = 3 then 5 else 7 := by
  classical
  have : Fintype (fivePointGroup k) := Fintype.ofFinite _
  have hfree : ∀ h : fivePointGroup k, h • (![0, 1, 2, 3] : Fin 4 → Fin 5) = ![0, 1, 2, 3] →
      h = 1 := fun h hh => by
    refine Subtype.ext (eq_one_of_fixed _ ?_)
    have hfix : ∀ i : Fin 4, (h : Perm (Fin 5)) (![0, 1, 2, 3] i) = ![0, 1, 2, 3] i :=
      fun i => congrFun hh i
    calc 4 = ({0, 1, 2, 3} : Finset (Fin 5)).card := by decide
      _ ≤ _ := Finset.card_le_card fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl | rfl | rfl
        exacts [hfix 0, hfix 1, hfix 2, hfix 3]
  rw [finrank_center_invariantBlocks (fun _ _ => rfl) fun _ => ⟨_, rfl, hfree⟩]
  obtain ⟨hmem, hpair⟩ := classReps_spec k hk
  have hlen : (classReps k).length = if k = 3 then 5 else 7 := by
    rcases hk with rfl | rfl <;> rfl
  rw [← hlen]
  refine natCard_quotient_eq _ (fun i => ⟨(PUnit.unit, ⟨_, (mem_fivePointGroup_iff hk _).2
    (hmem _ (List.getElem_mem i.2))⟩), rfl⟩) (fun p => ?_) fun i j hij => ?_
  · obtain ⟨q, hq, -, h, e, hh⟩ :=
      classReps_complete k hk _ ((mem_fivePointGroup_iff hk _).1 p.1.2.2)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    refine ⟨⟨i, hi⟩, ⟨h, (mem_fivePointGroup_iff hk _).2 hh⟩, rfl, Subtype.ext ?_⟩
    change h * _ * h⁻¹ = (p.1.2 : Perm (Fin 5))
    rw [e, mul_inv_cancel_right]
  · obtain ⟨g, -, e⟩ := hij
    have e' : (g : Perm (Fin 5)) * (classReps k)[i] * (g : Perm (Fin 5))⁻¹ =
        (classReps k)[j] := congrArg Subtype.val e
    rw [mul_inv_eq_iff_eq_mul] at e'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.1 hpair i j i.2 j.2 hlt g e'
        ((mem_fivePointGroup_iff hk _).1 g.2)
    · refine List.pairwise_iff_getElem.1 hpair j i j.2 i.2 hgt (g⁻¹ : fivePointGroup k) ?_
        ((mem_fivePointGroup_iff hk _).1 (g⁻¹).2)
      rw [Subgroup.coe_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
      exact e'.symm

/-- The dimension of the centre of the invariant matrices on quintuples that vanish unless the
first and last points agree: `7` and `8`. -/
theorem finrank_center_box_five {k : Fin 5} (hk : k = 3 ∨ k = 4) :
    finrank ℂ (Subalgebra.center ℂ
      (invariantBlocks (fivePointGroup k) fun y : Fin 5 → Fin 5 => (y 0, y 4))) =
      if k = 3 then 7 else 8 := by
  classical
  have : Fintype (fivePointGroup k) := Fintype.ofFinite _
  have hfree : ∀ z : Fin 5 × Fin 5, ∃ y : Fin 5 → Fin 5, (y 0, y 4) = z ∧
      ∀ h : fivePointGroup k, h • y = y → h = 1 := fun z => by
    obtain ⟨c, d, e, hcard⟩ := exists_four_le_card z.1 z.2
    refine ⟨![z.1, c, d, e, z.2], rfl, fun h hh => Subtype.ext (eq_one_of_fixed _ ?_)⟩
    have hfix : ∀ i : Fin 5,
        (h : Perm (Fin 5)) (![z.1, c, d, e, z.2] i) = ![z.1, c, d, e, z.2] i :=
      fun i => congrFun hh i
    refine hcard.trans (Finset.card_le_card fun x hx => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [hfix 0, hfix 1, hfix 2, hfix 3, hfix 4]
  rw [finrank_center_invariantBlocks (fun _ _ => rfl) hfree]
  obtain ⟨hmem, hpair⟩ := loopReps_spec k hk
  have hlen : (loopReps k).length = if k = 3 then 7 else 8 := by
    rcases hk with rfl | rfl <;> rfl
  rw [← hlen]
  refine natCard_quotient_eq _ (fun i => ⟨((loopReps k)[i].1, ⟨_,
    (mem_fivePointGroup_iff hk _).2 (hmem _ (List.getElem_mem i.2)).1⟩),
      Prod.ext (hmem _ (List.getElem_mem i.2)).2.1 (hmem _ (List.getElem_mem i.2)).2.2⟩)
    (fun p => ?_) fun i j hij => ?_
  · obtain ⟨⟨⟨a, b⟩, g⟩, hg⟩ := p
    obtain ⟨q, hq, -, h, ha, hb, e, hh⟩ := loopReps_complete k hk _
      ((mem_fivePointGroup_iff hk _).1 g.2) a (congrArg Prod.fst hg) b (congrArg Prod.snd hg)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    refine
      ⟨⟨i, hi⟩, ⟨h, (mem_fivePointGroup_iff hk _).2 hh⟩, Prod.ext ha hb, Subtype.ext ?_⟩
    change h * _ * h⁻¹ = (g : Perm (Fin 5))
    rw [e, mul_inv_cancel_right]
  · obtain ⟨g, ez, e⟩ := hij
    have e' : (g : Perm (Fin 5)) * (loopReps k)[i].2 * (g : Perm (Fin 5))⁻¹ =
        (loopReps k)[j].2 := congrArg Subtype.val e
    have ea : (g : Perm (Fin 5)) (loopReps k)[i].1.1 = (loopReps k)[j].1.1 := congrArg Prod.fst ez
    have eb : (g : Perm (Fin 5)) (loopReps k)[i].1.2 = (loopReps k)[j].1.2 := congrArg Prod.snd ez
    rw [mul_inv_eq_iff_eq_mul] at e'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.1 hpair i j i.2 j.2 hlt g (Prod.ext ea eb) e'
        ((mem_fivePointGroup_iff hk _).1 g.2)
    · refine List.pairwise_iff_getElem.1 hpair j i j.2 i.2 hgt (g⁻¹ : fivePointGroup k)
        (Prod.ext ?_ ?_) ?_ ((mem_fivePointGroup_iff hk _).1 (g⁻¹).2)
      · rw [Subgroup.coe_inv, Perm.inv_eq_iff_eq]; exact ea.symm
      · rw [Subgroup.coe_inv, Perm.inv_eq_iff_eq]; exact eb.symm
      · rw [Subgroup.coe_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
        exact e'.symm

/-- The two centres differ, for both groups. -/
theorem finrank_center_box_four_ne_five {k : Fin 5} (hk : k = 3 ∨ k = 4) :
    finrank ℂ (Subalgebra.center ℂ
        (invariantBlocks (fivePointGroup k) fun _ : Fin 4 → Fin 5 => PUnit.unit.{1})) ≠
      finrank ℂ (Subalgebra.center ℂ
        (invariantBlocks (fivePointGroup k) fun y : Fin 5 → Fin 5 => (y 0, y 4))) := by
  rw [finrank_center_box_four hk, finrank_center_box_five hk]
  rcases hk with rfl | rfl <;> decide

end SmallIndexSubfactors
