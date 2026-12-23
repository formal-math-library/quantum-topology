/-
The Euler characteristic of the components of a combinatorial surface datum under gluing.
-/
import Canon.Lemmas.OpenClosedTFT.Data.Basic
import Canon.Lemmas.Perm.CycleCount
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Euler characteristic of surface data

A component of genus `g` with `B` boundary circles has Euler characteristic `2 - 2 g - B`; here
`B` counts the circles, the windows and the cycles of the successor of the intervals.  Gluing two
circles adds the Euler characteristics of the merged components, gluing two intervals adds them
and subtracts one, as the Euler characteristic of a gluing of surfaces does.

## Main definitions

* `OpenClosedTFT.SurfaceDatum.cycleCount`: the number of cycles of a permutation that meet a set.
* `OpenClosedTFT.SurfaceDatum.boundaryCount`, `OpenClosedTFT.SurfaceDatum.eulerChar`.

## Main results

* `OpenClosedTFT.SurfaceDatum.cycleCount_gluedSucc`: the boundary cycles after gluing.
* `OpenClosedTFT.SurfaceDatum.eulerChar_glueCircles`,
  `OpenClosedTFT.SurfaceDatum.eulerChar_glueIntervals`.
-/

open Set Equiv Equiv.Perm

universe u v w

namespace OpenClosedTFT

namespace SurfaceDatum

variable {α : Type v}

section CycleCount

/-- The number of cycles of `σ` that meet `S`, fixed points included. -/
noncomputable def cycleCount (σ : Perm α) (S : Set α) : ℕ :=
  (Quotient.mk (SameCycle.setoid σ) '' S).ncard

variable [Finite α] {σ π : Perm α} {S T : Set α}

/-- A set preserved by one step of a permutation of a finite type is preserved by its cycles. -/
theorem mem_of_sameCycle (hS : ∀ x, σ x ∈ S ↔ x ∈ S) {x y : α} (h : σ.SameCycle x y) :
    x ∈ S ↔ y ∈ S := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply, hS, ih]

/-- The cycle count of a disjoint union of preserved sets is the sum. -/
theorem cycleCount_union (hS : ∀ x, σ x ∈ S ↔ x ∈ S) (h : Disjoint S T) :
    cycleCount σ (S ∪ T) = cycleCount σ S + cycleCount σ T := by
  rw [cycleCount, image_union, ncard_union_eq ?_ (toFinite _) (toFinite _)]
  · rfl
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact h.notMem_of_mem_left ((mem_of_sameCycle hS (Quotient.exact he)).2 hx) hy

omit [Finite α] in
/-- The cycles of a restriction to a preserved set are the cycles there. -/
theorem cycleCount_subtypePerm {P : α → Prop} (hP : ∀ x, P (σ x) ↔ P x) (A : Set {x // P x}) :
    cycleCount (σ.subtypePerm hP) A = cycleCount σ (Subtype.val '' A) := by
  let f : Quotient (SameCycle.setoid (σ.subtypePerm hP)) → Quotient (SameCycle.setoid σ) :=
    Quotient.map Subtype.val fun _ _ h => sameCycle_subtypePerm.1 h
  have hf : Function.Injective f := by
    intro p q
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    intro h
    exact Quotient.sound (sameCycle_subtypePerm.2 (Quotient.exact (by simpa [f] using h)))
  rw [cycleCount, cycleCount, ← ncard_image_of_injective _ hf, image_image, image_image]
  rfl

omit [Finite α] in
/-- The cycle count of a preserved set is the number of cycles of the restriction. -/
theorem cycleCount_eq_natCard (hS : ∀ x, σ x ∈ S ↔ x ∈ S) :
    cycleCount σ S = Nat.card (Quotient (SameCycle.setoid (σ.subtypePerm hS))) := by
  have h := cycleCount_subtypePerm (σ := σ) hS univ
  rw [image_univ, Subtype.range_coe] at h
  rw [← h, cycleCount, image_univ, Quotient.mk_surjective.range_eq, ncard_univ]

omit [Finite α] in
/-- Two permutations that agree on a set preserved by the first have the same cycle count on it. -/
theorem cycleCount_congr (hS : ∀ x, σ x ∈ S ↔ x ∈ S) (h : ∀ x ∈ S, π x = σ x) :
    cycleCount π S = cycleCount σ S := by
  have hπ : ∀ x, π x ∈ S ↔ x ∈ S := by
    intro x
    refine ⟨fun hx => ?_, fun hx => by rw [h x hx]; exact (hS x).2 hx⟩
    have hy : σ.symm (π x) ∈ S := (hS _).1 (by rwa [σ.apply_symm_apply])
    have := h _ hy
    rw [σ.apply_symm_apply] at this
    rwa [π.injective this] at hy
  have he : π.subtypePerm hπ = σ.subtypePerm hS := Equiv.ext fun x => Subtype.ext (h x x.2)
  rw [cycleCount_eq_natCard hπ, cycleCount_eq_natCard hS, he]

/-- A fixed point is a cycle of its own. -/
theorem cycleCount_diff_singleton_add_one {a : α} (ha : σ a = a) (haS : a ∈ S) :
    cycleCount σ (S \ {a}) + 1 = cycleCount σ S := by
  conv_rhs => rw [← sdiff_union_of_subset (singleton_subset_iff.2 haS), union_comm]
  rw [cycleCount_union (fun x => σ.injective.eq_iff' ha) disjoint_sdiff_right, add_comm]
  simp [cycleCount]

variable [DecidableEq α]

/-- Multiplying by a transposition of points of different cycles removes one cycle. -/
theorem cycleCount_swap_mul_of_not_sameCycle (hS : ∀ x, σ x ∈ S ↔ x ∈ S) {a b : α} (ha : a ∈ S)
    (hb : b ∈ S) (h : ¬ σ.SameCycle a b) :
    cycleCount (swap a b * σ) S + 1 = cycleCount σ S := by
  have hswap : ∀ x, swap a b x ∈ S ↔ x ∈ S := fun x => by
    rcases eq_or_ne x a with rfl | hxa
    · simp [ha, hb]
    rcases eq_or_ne x b with rfl | hxb
    · simp [ha, hb]
    rw [swap_apply_of_ne_of_ne hxa hxb]
  have hπ : ∀ x, (swap a b * σ) x ∈ S ↔ x ∈ S := fun x => (hswap _).trans (hS x)
  classical
  have he : (swap a b * σ).subtypePerm hπ =
      swap (⟨a, ha⟩ : S) ⟨b, hb⟩ * σ.subtypePerm hS := by
    refine Equiv.ext fun x => Subtype.ext ?_
    simp only [subtypePerm_apply, coe_mul, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all [Subtype.ext_iff]
  rw [cycleCount_eq_natCard hπ, cycleCount_eq_natCard hS, he]
  exact card_cycles_swap_mul_of_not_sameCycle _ fun hc => h (sameCycle_subtypePerm.1 hc)

/-- Multiplying by a transposition of two points of one cycle adds one cycle. -/
theorem cycleCount_swap_mul_of_sameCycle (hS : ∀ x, σ x ∈ S ↔ x ∈ S) {a b : α} (ha : a ∈ S)
    (hb : b ∈ S) (h : σ.SameCycle a b) (hab : a ≠ b) :
    cycleCount (swap a b * σ) S = cycleCount σ S + 1 := by
  have hπ : ∀ x, (swap a b * σ) x ∈ S ↔ x ∈ S := fun x => by
    rw [mul_apply, ← hS x]
    rcases eq_or_ne (σ x) a with hx | hxa
    · simp [hx, ha, hb]
    rcases eq_or_ne (σ x) b with hx | hxb
    · simp [hx, ha, hb]
    rw [swap_apply_of_ne_of_ne hxa hxb]
  have := cycleCount_swap_mul_of_not_sameCycle hπ ha hb
    (not_sameCycle_swap_mul_of_sameCycle σ h hab)
  rw [← mul_assoc, swap_mul_self, one_mul] at this
  exact this.symm

/-- Taking a point out of its cycle adds one cycle, unless it was fixed. -/
theorem cycleCount_bypass (hS : ∀ x, σ x ∈ S ↔ x ∈ S) {a : α} (ha : a ∈ S) :
    cycleCount (bypass σ a) S = cycleCount σ S + if σ a = a then 0 else 1 := by
  split_ifs with h
  · simp [bypass, h, Equiv.Perm.mul_def]
  · exact cycleCount_swap_mul_of_sameCycle hS ha ((hS a).2 ha) ⟨1, by simp⟩ (Ne.symm h)

omit [Finite α] in
/-- Taking a point out of its cycle preserves the preserved sets that contain it. -/
theorem bypass_mem_iff (hS : ∀ x, σ x ∈ S ↔ x ∈ S) {a : α} (ha : a ∈ S) (x : α) :
    bypass σ a x ∈ S ↔ x ∈ S := by
  by_cases hx : x = a
  · subst hx; rw [bypass_self]
  · by_cases h : σ x = a
    · rw [bypass_of_apply_eq σ h, hS]
      exact iff_of_true ha ((hS x).1 (h ▸ ha))
    · rw [bypass_of_apply_ne σ h hx, hS]

/-- **The boundary cycles after gluing two intervals.**  On a preserved set containing both, the
cycles of the glued successor and the new windows are one more than the cycles before if the two
intervals were on one cycle, and one less otherwise. -/
theorem cycleCount_gluedSucc (hS : ∀ x, σ x ∈ S ↔ x ∈ S) {a b : α} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) [Decidable (σ.SameCycle a b)] :
    (cycleCount (gluedSucc σ a b) (S \ {a, b}) + newWindows σ a b : ℤ) =
      cycleCount σ S + if σ.SameCycle a b then 1 else -1 := by
  have hj : jump σ a b = swap (σ a) (σ b) * σ := mul_swap_eq_swap_mul σ a b
  have hJ : ∀ x, jump σ a b x ∈ S ↔ x ∈ S := fun x => by
    rw [jump, mul_apply, hS]
    rcases eq_or_ne x a with rfl | hxa
    · simp [ha, hb]
    rcases eq_or_ne x b with rfl | hxb
    · simp [ha, hb]
    rw [swap_apply_of_ne_of_ne hxa hxb]
  have hjump : (cycleCount (jump σ a b) S : ℤ) =
      cycleCount σ S + if σ.SameCycle a b then 1 else -1 := by
    have hiff : σ.SameCycle (σ a) (σ b) ↔ σ.SameCycle a b :=
      sameCycle_apply_left.trans sameCycle_apply_right
    rw [hj]
    split_ifs with h
    · rw [cycleCount_swap_mul_of_sameCycle hS ((hS a).2 ha) ((hS b).2 hb) (hiff.2 h)
        (σ.injective.ne hab)]
      norm_num
    · have := cycleCount_swap_mul_of_not_sameCycle hS ((hS a).2 ha) ((hS b).2 hb) (mt hiff.1 h)
      omega
  have h1 := cycleCount_bypass hJ ha
  have h2 := cycleCount_bypass (bypass_mem_iff hJ ha) hb
  have h3 := cycleCount_diff_singleton_add_one (gluedSucc_left σ a b) ha
  have h4 := cycleCount_diff_singleton_add_one (S := S \ {a}) (gluedSucc_right σ a b)
    ⟨hb, Ne.symm hab⟩
  have hd : (S \ {a}) \ {b} = S \ {a, b} := by
    rw [sdiff_sdiff, insert_eq]
  rw [hd] at h4
  rw [← hjump, newWindows]
  rw [gluedSucc] at h3 h4 ⊢
  split_ifs at h1 h2 ⊢ <;> omega

end CycleCount

variable {γ : Type u} (d : SurfaceDatum.{u, v, w} γ α)

/-- The number of boundary circles of a component: its circles, its windows and the cycles of the
successor of its intervals. -/
noncomputable def boundaryCount (p : d.Comp) : ℕ :=
  (d.circ ⁻¹' {p}).ncard + d.windows p + cycleCount d.succ (d.intv ⁻¹' {p})

/-- The Euler characteristic `2 - 2 g - B` of a component. -/
noncomputable def eulerChar (p : d.Comp) : ℤ := 2 - 2 * d.genus p - d.boundaryCount p

/-- The intervals of a component are preserved by the successor. -/
theorem succ_mem_iff (P : Set d.Comp) (x : α) : d.succ x ∈ d.intv ⁻¹' P ↔ x ∈ d.intv ⁻¹' P := by
  simp [d.intv_succ]

section Merge

variable (p q : d.Comp)

open Classical in
/-- The preimage of a merged component under merging. -/
theorem merge_preimage {β : Type*} (g : β → d.Comp) (r : d.Merged p q) :
    (fun x => d.merge p q (g x)) ⁻¹' {r} =
      g ⁻¹' (if (r : d.Comp) = p then {p, q} else {(r : d.Comp)}) := by
  ext x
  have hr := r.2
  by_cases hx : g x = q <;> by_cases hrp : (r : d.Comp) = p <;>
    simp_all [merge, Subtype.ext_iff, eq_comm]

end Merge

open Classical in
/-- **Euler characteristic and gluing of circles**: the merged components add up. -/
theorem eulerChar_glueCircles [Finite γ] [Finite α] {c c' : γ} (h : c ≠ c')
    (r : (d.glueCircles c c').Comp) :
    (d.glueCircles c c').eulerChar r = d.eulerChar r.1 +
      if r.1 = d.circ c ∧ d.circ c ≠ d.circ c' then d.eulerChar (d.circ c') else 0 := by
  set p := d.circ c with hp
  set q := d.circ c' with hq
  have hcirc : ((d.glueCircles c c').circ ⁻¹' {r}).ncard =
      ((d.circ ⁻¹' (if r.1 = p then {p, q} else {r.1})) \ {c, c'}).ncard := by
    rw [← d.merge_preimage p q d.circ r, ← ncard_image_of_injective _ Subtype.val_injective]
    refine congrArg _ (Set.ext fun x => ⟨?_, fun hx => ?_⟩)
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, by simpa using y.2⟩
    · exact ⟨⟨x, by simpa using hx.2⟩, hx.1, rfl⟩
  have hintv : cycleCount (d.glueCircles c c').succ ((d.glueCircles c c').intv ⁻¹' {r}) =
      cycleCount d.succ (d.intv ⁻¹' (if r.1 = p then {p, q} else {r.1})) :=
    congrArg (cycleCount d.succ) (d.merge_preimage p q d.intv r)
  unfold eulerChar boundaryCount
  rw [hcirc, hintv]
  simp only [glueCircles, mergeCount, ← hp, ← hq]
  by_cases hr : r.1 = p
  · simp only [if_pos hr]
    have h2 : (({c, c'} : Set γ)).ncard = 2 := ncard_pair h
    have hsub : ({c, c'} : Set γ) ⊆ d.circ ⁻¹' {p, q} := by
      rintro x (rfl | rfl) <;> simp [hp, hq]
    have hdiff := ncard_sdiff_add_ncard_of_subset hsub (toFinite _)
    by_cases hpq : p = q
    · rw [hr]
      simp only [← hpq, pair_eq_singleton, and_true, ne_eq, not_true_eq_false, and_false,
        if_true, if_false] at hdiff ⊢
      omega
    · have hu : ({p, q} : Set d.Comp) = {p} ∪ {q} := insert_eq p {q}
      rw [hu, preimage_union, ncard_union_eq ((disjoint_singleton.2 hpq).preimage _) (toFinite _)
        (toFinite _)] at hdiff
      rw [hr, hu, preimage_union, preimage_union,
        cycleCount_union (d.succ_mem_iff _) ((disjoint_singleton.2 hpq).preimage _)]
      simp only [hpq, and_false, ne_eq, not_false_eq_true, and_self, if_true, if_false]
      omega
  · simp only [if_neg hr]
    have he : (d.circ ⁻¹' {r.1}) \ {c, c'} = d.circ ⁻¹' {r.1} := by
      refine sdiff_eq_left.2 (disjoint_right.2 ?_)
      rintro x (rfl | rfl)
      · exact fun hx => hr hx.symm
      · exact fun hx => (r.2.resolve_left hr) hx.symm
    simp [he, hr]

open Classical in
/-- **Euler characteristic and gluing of intervals**: the merged components add up, and the
glued component loses one. -/
theorem eulerChar_glueIntervals [Finite α] [Finite γ] {a b : α} (h : a ≠ b)
    (r : (d.glueIntervals a b).Comp) :
    (d.glueIntervals a b).eulerChar r = d.eulerChar r.1 +
      (if r.1 = d.intv a ∧ d.intv a ≠ d.intv b then d.eulerChar (d.intv b) else 0) -
      if r.1 = d.intv a then 1 else 0 := by
  set p := d.intv a with hp
  set q := d.intv b with hq
  have hcirc : ((d.glueIntervals a b).circ ⁻¹' {r}).ncard =
      (d.circ ⁻¹' (if r.1 = p then {p, q} else {r.1})).ncard :=
    congrArg Set.ncard (d.merge_preimage p q d.circ r)
  have hintv : cycleCount (d.glueIntervals a b).succ ((d.glueIntervals a b).intv ⁻¹' {r}) =
      cycleCount (gluedSucc d.succ a b)
        ((d.intv ⁻¹' (if r.1 = p then {p, q} else {r.1})) \ {a, b}) := by
    refine (cycleCount_subtypePerm (gluedSucc_mem_iff d.succ a b) _).trans (congrArg _ ?_)
    rw [← d.merge_preimage p q d.intv r]
    refine Set.ext fun x => ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, by simpa using y.2⟩
    · exact ⟨⟨x, by simpa using hx.2⟩, hx.1, rfl⟩
  unfold eulerChar boundaryCount
  rw [hcirc, hintv]
  simp only [glueIntervals, mergeCount, ← hp, ← hq]
  by_cases hr : r.1 = p
  · simp only [if_pos hr]
    rw [hr]
    have hS := d.succ_mem_iff {p, q}
    have hG := cycleCount_gluedSucc hS (a := a) (b := b) (by simp [hp]) (by simp [hq]) h
    by_cases hpq : p = q
    · simp only [← hpq, pair_eq_singleton, true_and, ne_eq, not_true_eq_false, if_false,
        and_false] at hG ⊢
      split_ifs at hG ⊢ <;> omega
    · have hns : ¬ d.succ.SameCycle a b := fun hc => hpq <| by
        have := (mem_of_sameCycle (d.succ_mem_iff {p}) hc).1 (by simp [hp])
        simpa [hq, eq_comm] using this
      have hu : ({p, q} : Set d.Comp) = {p} ∪ {q} := insert_eq p {q}
      rw [hu, preimage_union,
        cycleCount_union (d.succ_mem_iff _) ((disjoint_singleton.2 hpq).preimage _)] at hG
      rw [hu, preimage_union, preimage_union,
        ncard_union_eq ((disjoint_singleton.2 hpq).preimage _) (toFinite _) (toFinite _)]
      simp only [hns, hpq, not_false_eq_true, and_false, false_and, ne_eq, and_self, if_true,
        if_false] at hG ⊢
      omega
  · simp only [if_neg hr]
    have hA : ∀ x ∈ d.intv ⁻¹' {r.1}, x ≠ a ∧ x ≠ b := by
      intro x hx
      exact ⟨fun e => hr (by subst e; exact hx.symm),
        fun e => (r.2.resolve_left hr) (by subst e; exact hx.symm)⟩
    have he : (d.intv ⁻¹' {r.1}) \ {a, b} = d.intv ⁻¹' {r.1} := by
      refine sdiff_eq_left.2 (disjoint_left.2 fun x hx hx' => ?_)
      simp [(hA x hx).1, (hA x hx).2] at hx'
    have hagree : ∀ x ∈ d.intv ⁻¹' {r.1}, gluedSucc d.succ a b x = d.succ x := fun x hx => by
      obtain ⟨hxa, hxb⟩ := hA x hx
      obtain ⟨hsa, hsb⟩ := hA _ ((d.succ_mem_iff {r.1} x).2 hx)
      have hj : jump d.succ a b x = d.succ x := by
        rw [jump, mul_apply, swap_apply_of_ne_of_ne hxa hxb]
      have h1 : bypass (jump d.succ a b) a x = d.succ x :=
        (bypass_of_apply_ne _ (by rwa [hj]) hxa).trans hj
      exact (bypass_of_apply_ne _ (by rwa [h1]) hxb).trans h1
    rw [he, cycleCount_congr (d.succ_mem_iff _) hagree]
    simp [hr]

end SurfaceDatum

end OpenClosedTFT
