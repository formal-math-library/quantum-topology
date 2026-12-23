/-
Forests with few ends.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Forests with few ends

A graph is given by its darts, the two of each edge exchanged by an involution, and the classes of
darts with one tail. Some darts end at points outside. When no edges inside make a circle there are
fewer edges inside than vertices, so with at least two darts at each vertex and at most three ends
there is one branch at most, and one exactly when there are three ends.

## Main results

* `NormalSurfaces.card_edges_lt_of_forest`: fewer edges than vertices.
* `NormalSurfaces.branches_of_forest`: the branches.
-/

namespace NormalSurfaces

open Finset

variable {D : Type*} [Fintype D] {m : D → D}

omit [Fintype D] in
/-- Two darts span the same edge when they are equal or exchanged. -/
private theorem pair_eq_pair_iff_of_involutive [DecidableEq D] (hm : Function.Involutive m)
    (d d' : D) : ({d, m d} : Finset D) = {d', m d'} ↔ d' = d ∨ d' = m d := by
  refine ⟨fun e => ?_, ?_⟩
  · have : d' ∈ ({d, m d} : Finset D) := e ▸ by simp
    simpa using this
  · rintro (rfl | rfl)
    · rfl
    · simp [hm d, Finset.pair_comm]

omit [Fintype D] in
/-- A set of whole edges has twice as many darts as edges. -/
private theorem card_eq_two_mul_card_image_pair [DecidableEq D] (hm : Function.Involutive m)
    (hne : ∀ d, m d ≠ d) {J : Finset D} (hJm : ∀ d, m d ∈ J ↔ d ∈ J) :
    J.card = 2 * (J.image fun d => ({d, m d} : Finset D)).card := by
  rw [card_eq_sum_card_image (fun d => ({d, m d} : Finset D)) J, mul_comm, ← smul_eq_mul,
    ← sum_const]
  refine sum_congr rfl fun o ho => ?_
  obtain ⟨d, hd, rfl⟩ := mem_image.1 ho
  rw [show (J.filter fun d' => ({d', m d'} : Finset D) = {d, m d}) = {d, m d} from ?_,
    card_pair (hne d).symm]
  ext d'
  simp only [mem_filter, mem_insert, mem_singleton]
  exact ⟨fun e => (pair_eq_pair_iff_of_involutive hm d d').1 e.2.symm, fun e =>
    ⟨e.elim (· ▸ hd) fun e => e ▸ (hJm d).2 hd,
      ((pair_eq_pair_iff_of_involutive hm d d').2 e).symm⟩⟩

/-- **A forest has fewer edges than vertices.** -/
theorem card_edges_lt_of_forest (hm : Function.Involutive m) (hne : ∀ d, m d ≠ d) (r : Setoid D)
    [DecidableEq D] [DecidableRel r.r] {I : Finset D}
    (hfree : ∀ A : Finset D, (∀ d ∈ A, d ∈ I ∧ m d ∈ I ∧ m d ∈ A) →
      (∀ v : Quotient r, Even (A.filter fun d => ⟦d⟧ = v).card) → A = ∅)
    (hI : I.Nonempty) :
    (I.filter fun d => m d ∈ I).card + 2 ≤
      2 * (I.image fun d => (⟦d⟧ : Quotient r)).card := by
  classical
  set J := I.filter fun d => m d ∈ I
  set V := I.image fun d => (⟦d⟧ : Quotient r)
  obtain ⟨i₀, hi₀⟩ := hI
  set v₀ : Quotient r := ⟦i₀⟧
  let edge : D → Finset D := fun d => {d, m d}
  have hedge : ∀ d d', edge d = edge d' ↔ d' = d ∨ d' = m d := pair_eq_pair_iff_of_involutive hm
  set O := J.image edge
  have hJm : ∀ d, m d ∈ J ↔ d ∈ J := fun d => by simp [J, hm d, and_comm]
  have hJ : J.card = 2 * O.card := card_eq_two_mul_card_image_pair hm hne hJm
  let lift : (O → ZMod 2) → D → ZMod 2 := fun x d =>
    if h : edge d ∈ O then x ⟨_, h⟩ else 0
  have hmem : ∀ d, edge d ∈ O → d ∈ J := fun d h => by
    obtain ⟨d', hd', e⟩ := mem_image.1 h
    rcases (hedge d' d).1 e with rfl | rfl
    exacts [hd', (hJm d').2 hd']
  have hlift : ∀ x d, lift x (m d) = lift x d := fun x d => by
    have e : edge (m d) = edge d := ((hedge d (m d)).2 (Or.inr rfl)).symm
    simp only [lift, e]
  let φ : (O → ZMod 2) → (↥(V.erase v₀) → ZMod 2) := fun x v =>
    ∑ d ∈ I.filter (fun d => ⟦d⟧ = v.1), lift x d
  have htotal : ∀ x, ∑ v ∈ V, ∑ d ∈ I.filter (fun d => ⟦d⟧ = v), lift x d = 0 := by
    intro x
    rw [sum_fiberwise_of_maps_to (fun d hd => mem_image_of_mem _ hd),
      ← sum_subset (s₁ := J) (filter_subset _ _) fun d _ hd => dif_neg fun h => hd (hmem d h)]
    exact sum_involution (fun d _ => m d) (fun d _ => by rw [hlift, CharTwo.add_self_eq_zero])
      (fun d _ _ => hne d) (fun d hd => (hJm d).2 hd) fun d _ => hm d
  have hinj : Function.Injective φ := by
    intro x y e
    have hz : ∀ v ∈ V, ∑ d ∈ I.filter (fun d => ⟦d⟧ = v), lift (x + y) d = 0 := by
      have hne' : ∀ v ∈ V.erase v₀, ∑ d ∈ I.filter (fun d => ⟦d⟧ = v), lift (x + y) d = 0 := by
        intro v hv
        have := congrFun e ⟨v, hv⟩
        simp only [φ] at this
        rw [show (fun d => lift (x + y) d) = fun d => lift x d + lift y d from
          funext fun d => by by_cases h : edge d ∈ O <;> simp [lift, h], sum_add_distrib, this,
          CharTwo.add_self_eq_zero]
      intro v hv
      by_cases h₀ : v = v₀
      · have := htotal (x + y)
        rw [← insert_erase hv, sum_insert (notMem_erase _ _)] at this
        rw [sum_eq_zero (s := V.erase v) (fun w hw => hne' w (h₀ ▸ hw)), add_zero] at this
        exact this
      · exact hne' v (mem_erase.2 ⟨h₀, hv⟩)
    set A := univ.filter fun d => lift (x + y) d ≠ 0
    have hA : A = ∅ := hfree A (fun d hd => by
      have hd' := (mem_filter.1 hd).2
      have h : edge d ∈ O := by
        by_contra h
        simp [lift, h] at hd'
      exact ⟨(mem_filter.1 (hmem d h)).1, (mem_filter.1 (hmem d h)).2,
        mem_filter.2 ⟨mem_univ _, by rwa [hlift]⟩⟩) fun v => by
      refine (ZMod.natCast_eq_zero_iff_even).1 ?_
      by_cases hv : v ∈ V
      · have := hz v hv
        have h1 : ∀ a : ZMod 2, a = if a ≠ 0 then 1 else 0 := by decide
        rw [sum_congr rfl fun d _ => h1 (lift (x + y) d), sum_boole] at this
        rw [← this]
        congr 2
        ext d
        simp only [A, mem_filter, mem_univ, true_and]
        refine ⟨fun ⟨h₁, h₂⟩ => ⟨⟨?_, h₂⟩, h₁⟩, fun ⟨⟨_, h₂⟩, h₁⟩ => ⟨h₁, h₂⟩⟩
        refine (mem_filter.1 (hmem d ?_)).1
        by_contra h
        simp [lift, h] at h₁
      · rw [filter_eq_empty_iff.2 fun d hd e => hv ?_, card_empty, Nat.cast_zero]
        have h : edge d ∈ O := by
          by_contra h
          have := (mem_filter.1 hd).2
          simp [lift, h] at this
        exact e ▸ mem_image_of_mem _ (mem_filter.1 (hmem d h)).1
    funext o
    obtain ⟨d, hd, hdo⟩ := mem_image.1 o.2
    have hd' : lift (x + y) d = 0 := by
      have := Finset.eq_empty_iff_forall_notMem.1 hA d
      simpa [A] using this
    have h : edge d ∈ O := hdo ▸ o.2
    simp only [lift, dif_pos h] at hd'
    rw [show (⟨edge d, h⟩ : O) = o from Subtype.ext hdo] at hd'
    exact CharTwo.add_eq_zero.1 hd'
  have hcard := Fintype.card_le_of_injective φ hinj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe] at hcard
  have h₁ := (Nat.pow_le_pow_iff_right (by decide)).1 hcard
  have h₀ : v₀ ∈ V := mem_image_of_mem _ hi₀
  rw [card_erase_of_mem h₀] at h₁
  have : 0 < V.card := card_pos.2 ⟨_, h₀⟩
  omega

open scoped Classical in
/-- **A forest with at most three ends** branches once at most, in threes, and exactly when it
has three ends; without ends it is empty. -/
theorem branches_of_forest (hm : Function.Involutive m) (hne : ∀ d, m d ≠ d) (r : Setoid D)
    {E : Finset D} (hE : ∀ x y, r x y → x ∈ E → y ∈ E)
    (hfree : ∀ A : Finset D, (∀ d ∈ A, d ∉ E ∧ m d ∉ E ∧ m d ∈ A) →
      (∀ v : Quotient r, Even (A.filter fun d => ⟦d⟧ = v).card) → A = ∅)
    (htwo : ∀ d, d ∉ E → 2 ≤ Nat.card {e // r d e}) (hthree : E.card ≤ 3) :
    (∀ d, d ∉ E → Nat.card {e // r d e} ≤ 3) ∧
      Nat.card {d // d ∉ E ∧ Nat.card {e // r d e} = 3} = (if E.card = 3 then 3 else 0) ∧
      (E = ∅ → IsEmpty D) := by
  set I : Finset D := univ \ E
  set V := I.image fun d => (⟦d⟧ : Quotient r)
  let deg : Quotient r → ℕ := fun v => (I.filter fun d => ⟦d⟧ = v).card
  have hI : ∀ d, d ∈ I ↔ d ∉ E := fun d => by simp [I]
  have hdeg : ∀ d, d ∉ E → Nat.card {e // r d e} = deg ⟦d⟧ := by
    intro d hd
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg card (ext fun e => ?_)
    simp only [mem_filter, mem_univ, true_and, hI, Quotient.eq]
    exact ⟨fun h => ⟨fun he => hd (hE e d (r.symm' h) he), r.symm' h⟩, fun h => r.symm' h.2⟩
  have hparity : Even (Fintype.card D) := by
    refine (ZMod.natCast_eq_zero_iff_even).1 ?_
    rw [Fintype.card, card_eq_sum_ones, Nat.cast_sum]
    exact sum_involution (fun d _ => m d) (fun _ _ => CharTwo.add_self_eq_zero _)
      (fun d _ _ => hne d) (fun _ _ => mem_univ _) fun d _ => hm d
  have hsplit : I.card + E.card = Fintype.card D := by
    rw [← card_univ, ← card_sdiff_add_card_eq_card (subset_univ E)]
  have hsum : I.card = ∑ v ∈ V, deg v := card_eq_sum_card_image _ _
  have hge : ∀ v ∈ V, 2 ≤ deg v := fun v hv => by
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hv
    exact (htwo d ((hI d).1 hd)).trans_eq (hdeg d ((hI d).1 hd))
  by_cases hne' : I.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hne'
    have hall : ∀ d, d ∈ E := fun d => by
      by_contra hd
      exact notMem_empty d (hne' ▸ (hI d).2 hd)
    refine ⟨fun d hd => absurd (hall d) hd, ?_, fun h => ⟨fun d => notMem_empty d (h ▸ hall d)⟩⟩
    rw [hne', card_empty, zero_add] at hsplit
    have : IsEmpty {d // d ∉ E ∧ Nat.card {e // r d e} = 3} := ⟨fun d => d.2.1 (hall _)⟩
    rw [Nat.card_of_isEmpty, if_neg]
    intro h3
    rw [← hsplit, h3] at hparity
    exact absurd hparity (by decide)
  have hedges := card_edges_lt_of_forest hm hne r (I := I)
    (fun A hA => hfree A fun d hd => ⟨(hI d).1 (hA d hd).1, (hI _).1 (hA d hd).2.1, (hA d hd).2.2⟩)
    hne'
  have hout : (I.filter fun d => ¬ m d ∈ I).card ≤ E.card :=
    card_le_card_of_injOn m (fun d hd => by simpa [hI] using (mem_filter.1 hd).2)
      fun _ _ _ _ e => hm.injective e
  have hIsplit := card_filter_add_card_filter_not (s := I) fun d => m d ∈ I
  have hexcess : ∑ v ∈ V, (deg v - 2) + 2 * V.card = I.card := by
    rw [hsum, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun v hv => Nat.sub_add_cancel (hge v hv)
  set t := ∑ v ∈ V, (deg v - 2)
  have ht : t + 2 ≤ E.card := by
    change _ ≤ 2 * V.card at hedges
    omega
  have hle : ∀ v ∈ V, deg v ≤ 3 := fun v hv => by
    have := single_le_sum (f := fun v => deg v - 2) (fun _ _ => Nat.zero_le _) hv
    change deg v - 2 ≤ t at this
    omega
  refine ⟨fun d hd => (hdeg d hd).trans_le (hle _ (mem_image_of_mem _ ((hI d).2 hd))), ?_,
    fun h => absurd (h ▸ ht) (by simp)⟩
  have hcount : Nat.card {d // d ∉ E ∧ Nat.card {e // r d e} = 3} = 3 * t := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      show (univ.filter fun d => d ∉ E ∧ Nat.card {e // r d e} = 3) =
        I.filter fun d => deg ⟦d⟧ = 3 from ext fun d => by
          simp only [mem_filter, mem_univ, true_and, hI]
          exact and_congr_right fun hd => by rw [hdeg d hd],
      card_eq_sum_card_fiberwise (t := V) fun d hd => mem_image_of_mem _ (mem_filter.1 hd).1,
      Finset.mul_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [filter_filter]
    have := hge v hv
    have := hle v hv
    by_cases h3 : deg v = 3
    · rw [h3, filter_congr fun d _ => and_iff_right_of_imp fun e => e ▸ h3]
      exact h3
    · rw [filter_false_of_mem fun d _ (e : deg ⟦d⟧ = 3 ∧ ⟦d⟧ = v) => h3 (e.2 ▸ e.1), card_empty]
      omega
  have hpar : Even (t + E.card) := by
    rw [← hsplit, ← hexcess, show t + 2 * V.card + E.card = t + E.card + 2 * V.card by omega,
      Nat.even_add] at hparity
    exact hparity.2 (even_two_mul _)
  rw [hcount]
  split_ifs with h3
  · obtain ⟨k, hk⟩ := hpar
    omega
  · omega

end NormalSurfaces
