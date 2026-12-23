/-
Three reflections of a mirror group give a free pair of even elements.
-/
import Canon.Lemmas.LowDimensionalTopology.Mirror.Reflection
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Solvable

/-!
# Free pairs among the even elements

The products of one reflection with two others are a free pair: the letters of a reduced word in
the pair contract to a reduced word that is not empty.  So the even part of a mirror group with
three letters contains a free pair, and a group with a free pair is not solvable.  A mirror
whose subgroup has infinite index has three letters.

## Main results

* `LowDimensionalTopology.MirrorGroup.injective_lift_reflection_pair`: the pair is free.
* `LowDimensionalTopology.MirrorGroup.exists_injective_freeGroup`: it lies in the even part.
* `LowDimensionalTopology.MirrorGroup.not_isSolvable_of_injective_freeGroup`: no solvable group holds one.
* `LowDimensionalTopology.MirrorGroup.exists_three_letters`: enough letters from an infinite index.
-/

open Group

namespace LowDimensionalTopology.MirrorGroup

variable {G ι : Type*} [Group G] {H : ι → Subgroup G}

/-- A reduced word in the pair contracts to a reduced word of letters with a known start. -/
theorem exists_reducedWord_pair {s : Letter H} {c : Bool → Letter H} (hs : ∀ x, s ≠ c x)
    (hc : Function.Injective c) (p : Bool × Bool) (L : List (Bool × Bool))
    (hL : FreeGroup.IsReduced (p :: L)) :
    ∃ l : List (Letter H), IsReducedWord l ∧
      wordVal H l = (FreeGroup.lift fun x => reflection H s * reflection H (c x))
        (FreeGroup.mk (p :: L)) ∧
      (p.2 = true → ∃ t, l = s :: c p.1 :: t) ∧ (p.2 = false → ∃ t, l = c p.1 :: t) := by
  have hinv : ∀ t : Letter H, (reflection H t)⁻¹ = reflection H t := fun t =>
    inv_eq_of_mul_eq_one_right (reflection_mul_self t)
  induction L generalizing p with
  | nil =>
    obtain ⟨x, _ | _⟩ := p
    · exact ⟨[c x, s], List.isChain_pair.2 (hs x).symm, by simp [FreeGroup.lift_mk, hinv],
        by simp, fun _ => ⟨[s], rfl⟩⟩
    · exact ⟨[s, c x], List.isChain_pair.2 (hs x), by simp [FreeGroup.lift_mk, hinv],
        fun _ => ⟨[], rfl⟩, by simp⟩
  | cons q L ih =>
    obtain ⟨hpq, hL'⟩ := FreeGroup.isReduced_cons_cons.1 hL
    obtain ⟨l, hl, hv, htrue, hfalse⟩ := ih q hL'
    have hval : (FreeGroup.lift fun x => reflection H s * reflection H (c x))
        (FreeGroup.mk (p :: q :: L)) =
        cond p.2 (reflection H s * reflection H (c p.1))
          (reflection H (c p.1) * reflection H s) * wordVal H l := by
      rw [hv]
      obtain ⟨x, _ | _⟩ := p <;> simp [FreeGroup.lift_mk, hinv]
    obtain ⟨x, _ | _⟩ := p <;> obtain ⟨y, _ | _⟩ := q
    · -- two inverses
      obtain ⟨t, rfl⟩ := hfalse rfl
      refine ⟨c x :: s :: c y :: t, ?_, ?_, by simp, fun _ => ⟨_, rfl⟩⟩
      · exact List.isChain_cons_cons.2 ⟨(hs x).symm, List.isChain_cons_cons.2 ⟨hs y, hl⟩⟩
      · rw [hval]
        simp [mul_assoc]
    · -- an inverse before a product: the first letters cancel
      obtain ⟨t, rfl⟩ := htrue rfl
      have hxy : x ≠ y := fun e => Bool.false_ne_true (hpq e)
      refine ⟨c x :: c y :: t, ?_, ?_, by simp, fun _ => ⟨_, rfl⟩⟩
      · exact List.isChain_cons_cons.2 ⟨hc.ne hxy, hl.tail⟩
      · rw [hval]
        simp only [cond_false, wordVal_cons, mul_assoc]
        rw [← mul_assoc (reflection H s), reflection_mul_self, one_mul]
    · -- a product before an inverse
      obtain ⟨t, rfl⟩ := hfalse rfl
      have hxy : x ≠ y := fun e => Bool.false_ne_true (hpq e).symm
      refine ⟨s :: c x :: c y :: t, ?_, ?_, fun _ => ⟨_, rfl⟩, by simp⟩
      · exact List.isChain_cons_cons.2 ⟨hs x, List.isChain_cons_cons.2 ⟨hc.ne hxy, hl⟩⟩
      · rw [hval]
        simp [mul_assoc]
    · -- two products
      obtain ⟨t, rfl⟩ := htrue rfl
      refine ⟨s :: c x :: s :: c y :: t, ?_, ?_, fun _ => ⟨_, rfl⟩, by simp⟩
      · exact List.isChain_cons_cons.2 ⟨hs x, List.isChain_cons_cons.2 ⟨(hs x).symm, hl⟩⟩
      · rw [hval]
        simp [mul_assoc]

/-- **The products of a reflection with two others are a free pair.** -/
theorem injective_lift_reflection_pair {s : Letter H} {c : Bool → Letter H}
    (hs : ∀ x, s ≠ c x) (hc : Function.Injective c) : 
      Function.Injective (FreeGroup.lift fun x => reflection H s * reflection H (c x)) := by
  refine (injective_iff_map_eq_one _).2 fun w hw => FreeGroup.toWord_eq_nil_iff.1 ?_
  rcases h : w.toWord with _ | ⟨p, L⟩
  · rfl
  exfalso
  obtain ⟨l, hl, hv, htrue, hfalse⟩ :=
    exists_reducedWord_pair hs hc p L (h ▸ FreeGroup.isReduced_toWord)
  rw [← h, FreeGroup.mk_toWord, hw] at hv
  have h1 := word_wordVal_mul_incl hl (1 : G)
  rw [hv, map_one, one_mul, ← map_one (incl H), word_incl] at h1
  cases hb : p.2
  · obtain ⟨t, rfl⟩ := hfalse hb
    exact List.cons_ne_nil _ _ h1.symm
  · obtain ⟨t, rfl⟩ := htrue hb
    exact List.cons_ne_nil _ _ h1.symm

/-- **With three letters the even part contains a free pair.** -/
theorem exists_injective_freeGroup {s a b : Letter H} (ha : s ≠ a) (hb : s ≠ b)
    (hab : a ≠ b) :
    ∃ f : FreeGroup Bool →* (parity H).ker, Function.Injective f := by
  let c : Bool → Letter H := fun x => bif x then a else b
  have hs : ∀ x, s ≠ c x := fun x => by cases x <;> assumption
  have hc : Function.Injective c := by
    intro x y h
    cases x <;> cases y <;> first | rfl | exact absurd h hab | exact absurd h.symm hab
  let f : FreeGroup Bool →* (parity H).ker :=
    FreeGroup.lift fun x => ⟨reflection H s * reflection H (c x), by
      rw [MonoidHom.mem_ker, map_mul, parity_reflection, parity_reflection]
      decide⟩
  have hf : (parity H).ker.subtype.comp f =
      FreeGroup.lift fun x => reflection H s * reflection H (c x) :=
    FreeGroup.ext_hom _ _ fun x => by simp [f]
  exact ⟨f, fun u v h => injective_lift_reflection_pair hs hc (by
    rw [← hf, MonoidHom.comp_apply, MonoidHom.comp_apply, h])⟩

/-- A free pair is not solvable: it maps onto the permutations of five points. -/
theorem not_isSolvable_of_injective_freeGroup {K : Type*} [Group K] {f : FreeGroup Bool →* K}
    (hf : Function.Injective f) : ¬ Group.IsSolvable K := by
  intro hK
  have hfree : Group.IsSolvable (FreeGroup Bool) := isSolvable_of_isSolvable_injective hf
  let σ : Equiv.Perm (Fin 5) := finRotate 5
  let g : FreeGroup Bool →* Equiv.Perm (Fin 5) :=
    FreeGroup.lift fun x => bif x then σ else Equiv.swap 0 (σ 0)
  have hg : Function.Surjective g := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← Equiv.Perm.closure_cycle_adjacent_swap
      (isCycle_finRotate_of_le (by norm_num))
      (support_finRotate_of_le (by norm_num)) (0 : Fin 5), Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨FreeGroup.of true, FreeGroup.lift_apply_of⟩
    · exact ⟨FreeGroup.of false, FreeGroup.lift_apply_of⟩
  exact Equiv.Perm.not_isSolvable_fin_5 (isSolvable_of_surjective hg)

/-- **A mirror of infinite index has three letters.** -/
theorem exists_three_letters {j : ι} (hj : (H j).index = 0) :
    ∃ s a b : Letter H, s ≠ a ∧ s ≠ b ∧ a ≠ b := by
  have : Infinite (G ⧸ H j) := not_finite_iff_infinite.1 fun hfin =>
    (Subgroup.index_ne_zero_of_finite (H := H j)) hj
  let e := Infinite.natEmbedding (G ⧸ H j)
  exact ⟨⟨j, e 0⟩, ⟨j, e 1⟩, ⟨j, e 2⟩, by simp, by simp, by simp⟩

end LowDimensionalTopology.MirrorGroup
