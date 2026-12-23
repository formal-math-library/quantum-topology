import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Function
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Smoothing

/-!
# Smoothing at a marker

Smoothing at a crossing of two components merges them and smoothing at a crossing of one component
with itself splits it. If the live crossings meet neither component, the skein value changes only
by the values of the trivial links.

## Main results

* `Canon.SkeinState.smoothPerm_of_not_sameCycle`
* `Canon.SkeinState.smoothPerm_of_sameCycle`
* `Canon.SkeinState.IsSkeinFunction.smoothPerm_mul_eq`
-/

namespace Canon

namespace SkeinState

variable {X : Type*} [DecidableEq X] [Finite X] {σ : Equiv.Perm (X × Bool)} {x : X}

omit [Finite X] in
/-- Smoothing twice at a crossing gives the state back. -/
lemma smoothPerm_smoothPerm (σ : Equiv.Perm (X × Bool)) (x : X) :
    smoothPerm (smoothPerm σ x) x = σ := by
  rw [smoothPerm, smoothPerm, mul_assoc, Equiv.swap_mul_self, mul_one]

/-- A smoothing at a crossing of two components merges them and leaves the others alone. -/
lemma smoothPerm_of_not_sameCycle (h : ¬ σ.SameCycle (x, false) (x, true)) :
    numCycles (smoothPerm σ x) + 1 = numCycles σ ∧
      (smoothPerm σ x).SameCycle (x, false) (x, true) ∧
      ∀ v w, σ.SameCycle v w → (smoothPerm σ x).SameCycle v w := by
  obtain ⟨ts, hts⟩ := exists_isTraversal σ
  obtain ⟨B, hB, hfB⟩ := List.mem_flatten.1 (hts.complete (x, false))
  obtain ⟨A, hA, htA⟩ := List.mem_flatten.1 (hts.complete (x, true))
  obtain ⟨ts₁, hp₁⟩ : ∃ ts₁, ts.Perm (B :: ts₁) := ⟨_, List.perm_cons_erase hB⟩
  have hAne : A ≠ B := fun e => h ((hts.isBlock B hB).sameCycle hfB (e ▸ htA))
  have hA₁ : A ∈ ts₁ := (List.mem_cons.1 (hp₁.mem_iff.1 hA)).resolve_left hAne
  obtain ⟨post, hp₂⟩ : ∃ post, ts₁.Perm (A :: post) := ⟨_, List.perm_cons_erase hA₁⟩
  have hts' : IsTraversal σ ([] ++ [B, A] ++ post) :=
    hts.perm (hp₁.trans (hp₂.cons B))
  obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hfB
  obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem htA
  have hnd : ((B₁ ++ (x, false) :: B₂) ++ (A₁ ++ (x, true) :: A₂)).Nodup := by
    have := hts'.nodup
    simp only [List.nil_append, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil] at this
    exact (List.nodup_append.1 this).1
  set M := B₁ ++ [(x, false)] ++ (A₂ ++ A₁ ++ [(x, true)]) ++ B₂
  have hM : IsBlock (smoothPerm σ x) M :=
    (hts'.isBlock _ (by simp)).smoothPerm_merge (b := false) (hts'.isBlock _ (by simp)) hnd
  have hperm : M.Perm ((B₁ ++ (x, false) :: B₂) ++ (A₁ ++ (x, true) :: A₂)) := by
    simp only [M, ← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Multiset.cons_coe]
    simp only [← Multiset.singleton_add, Multiset.coe_nil, add_zero]
    abel
  have hτ : IsTraversal (smoothPerm σ x) ([] ++ [M] ++ post) :=
    hts'.smoothPerm (fun c => by cases c <;> simp)
      (fun d hd => by rw [List.mem_singleton.1 hd]; exact hM) (by simpa using hperm)
  have hmem : ∀ {v}, v ∈ (B₁ ++ (x, false) :: B₂) ∨ v ∈ (A₁ ++ (x, true) :: A₂) → v ∈ M :=
    fun hv => hperm.mem_iff.2 (List.mem_append.2 hv)
  refine ⟨?_, hM.sameCycle (hmem (Or.inl hfB)) (hmem (Or.inr htA)), fun v w hvw => ?_⟩
  · rw [← hτ.length_eq, ← hts'.length_eq]
    simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil]
    omega
  obtain ⟨b, hb, hvb⟩ := List.mem_flatten.1 (hts'.complete v)
  have hwb : w ∈ b :=
    (mem_iff_of_sameCycle (fun _ => (hts'.isBlock b hb).apply_mem_iff) hvw).1 hvb
  simp only [List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with (rfl | rfl) | hb
  · exact hM.sameCycle (hmem (Or.inl hvb)) (hmem (Or.inl hwb))
  · exact hM.sameCycle (hmem (Or.inr hvb)) (hmem (Or.inr hwb))
  · exact (hτ.isBlock b (by simp [hb])).sameCycle hvb hwb

/-- A smoothing at a crossing of one component with itself splits it in two. -/
lemma smoothPerm_of_sameCycle (h : σ.SameCycle (x, false) (x, true)) :
    numCycles (smoothPerm σ x) = numCycles σ + 1 ∧
      ¬ (smoothPerm σ x).SameCycle (x, false) (x, true) ∧
      ∀ v w, (smoothPerm σ x).SameCycle v w → σ.SameCycle v w := by
  have hns : ¬ (smoothPerm σ x).SameCycle (x, false) (x, true) := by
    obtain ⟨ts, hts⟩ := exists_isTraversal σ
    obtain ⟨B, hB, hfB⟩ := List.mem_flatten.1 (hts.complete (x, false))
    have htB : (x, true) ∈ B :=
      (mem_iff_of_sameCycle (fun _ => (hts.isBlock B hB).apply_mem_iff) h).1 hfB
    obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hfB
    have hmem : (x, true) ∈ B₂ ++ B₁ := by
      simp only [List.mem_append, List.mem_cons] at htB ⊢
      rcases htB with h' | h' | h'
      · exact Or.inr h'
      · simp at h'
      · exact Or.inl h'
    obtain ⟨I, J, hIJ⟩ := List.append_of_mem hmem
    have hblock : IsBlock σ ((x, false) :: (I ++ (x, !false) :: J)) := by
      rw [Bool.not_false, ← hIJ]
      simpa using (hts.isBlock _ hB).rotate_append
    have hnd : ((x, false) :: (I ++ (x, !false) :: J)).Nodup := by
      rw [Bool.not_false, ← hIJ]
      refine (List.Perm.nodup_iff ?_).1 ((List.nodup_flatten.1 hts.nodup).1 _ hB)
      simpa using List.perm_append_comm (l₁ := B₁) (l₂ := (x, false) :: B₂)
    obtain ⟨hI, hJ⟩ := hblock.smoothPerm_self hnd
    intro hs
    have : (x, false) ∈ I ++ [(x, true)] :=
      (mem_iff_of_sameCycle (fun _ => hI.apply_mem_iff) hs).2 (by simp)
    simp only [List.nodup_cons, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hnd this
    rcases this with h' | h'
    · exact hnd.1 (Or.inl h')
    · simp at h'
  obtain ⟨hN, -, hsub⟩ := smoothPerm_of_not_sameCycle hns
  rw [smoothPerm_smoothPerm] at hN hsub
  exact ⟨hN.symm, hns, hsub⟩

/-- The numbers of components of two states whose smoothings at `y` behave alike differ by the
same amount after smoothing there. -/
lemma numCycles_smoothPerm_add {τ : Equiv.Perm (X × Bool)} {y : X}
    (h : σ.SameCycle (y, false) (y, true) ↔ τ.SameCycle (y, false) (y, true)) :
    numCycles (smoothPerm σ y) + numCycles τ = numCycles σ + numCycles (smoothPerm τ y) := by
  by_cases hy : σ.SameCycle (y, false) (y, true)
  · rw [(smoothPerm_of_sameCycle hy).1, (smoothPerm_of_sameCycle (h.1 hy)).1]
    omega
  · have e₁ := (smoothPerm_of_not_sameCycle hy).1
    have e₂ := (smoothPerm_of_not_sameCycle fun h' => hy (h.2 h')).1
    omega

omit [DecidableEq X] in
/-- A successor that agrees with `σ` off an invariant set has the same components there. -/
lemma SameCycle.congr_of_notMem {τ : Equiv.Perm (X × Bool)} {C : Finset (X × Bool)}
    (hC : ∀ v, σ v ∈ C ↔ v ∈ C) (he : ∀ v, v ∉ C → τ v = σ v) {v w : X × Bool} (hv : v ∉ C)
    (h : σ.SameCycle v w) : τ.SameCycle v w := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  suffices (τ ^ k) v = (σ ^ k) v from ⟨k, by simpa using this⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : (σ ^ k) v ∉ C := by
      clear ih
      induction k with
      | zero => simpa using hv
      | succ k ihk => rwa [pow_succ', Equiv.Perm.mul_apply, hC]
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, he _ hk]

variable {R : Type*} [CommRing R] {v : Rˣ} {z r a : R} {n : ℕ}
  {F : Equiv.Perm (X × Bool) → Finset X → (X → Bool) → R}

/-- Smoothing at a marker: if the values of trivial links are `a * r ^ c` and the live crossings
`U` keep away from an invariant set with both visits of `x`, the smoothing multiplies the value
by the power of `r` by which the number of components grows. -/
theorem IsSkeinFunction.smoothPerm_mul_eq (hF : IsSkeinFunction v z (fun c => a * r ^ c) n F)
    (hr : IsUnit r)
    {U : Finset X} (hU : IsFlat σ U) (hU' : IsFlat (smoothPerm σ x) U) (hn : U.card ≤ n)
    {C : Finset (X × Bool)} (hC : ∀ w, σ w ∈ C ↔ w ∈ C) (hx : ∀ b, (x, b) ∈ C)
    (hUC : ∀ y ∈ U, ∀ b, (y, b) ∉ C) (o : X → Bool) :
    r ^ numCycles σ * F (smoothPerm σ x) U o = r ^ numCycles (smoothPerm σ x) * F σ U o := by
  induction hk : U.card using Nat.strong_induction_on generalizing σ U o with
  | _ k ih =>
    set τ := smoothPerm σ x with hτ
    have hxU : x ∉ U := fun h => hUC x h false (hx false)
    have hagree : ∀ w : X × Bool, w ∉ C → τ w = σ w := fun w hw =>
      smoothPerm_apply_of_ne fun e => hw (by have := hx w.2; rwa [← e] at this)
    have hτC : ∀ w, τ w ∈ C ↔ w ∈ C := fun w => by
      by_cases hwx : w.1 = x
      · obtain ⟨y, b⟩ := w
        obtain rfl : y = x := hwx
        simp [hτ, smoothPerm_apply_visit, hC, hx]
      · rw [hτ, smoothPerm_apply_of_ne hwx, hC]
    obtain ⟨ts, hts⟩ := exists_isTraversal σ
    set keep := ts.filter fun b => decide (∀ w ∈ b, w ∉ C) with hkeep
    have hblock : ∀ b ∈ keep, IsBlock τ b := fun b hb => by
      obtain ⟨hb, hbC⟩ := List.mem_filter.1 hb
      exact (hts.isBlock b hb).congr fun w hw => hagree w (of_decide_eq_true hbC w hw)
    have hnd : keep.flatten.Nodup :=
      (List.filter_sublist.flatten).nodup hts.nodup
    obtain ⟨Rb, hτts⟩ := exists_isTraversal_append hblock hnd
    have hkeepmem : ∀ w : X × Bool, w ∉ C → w ∈ keep.flatten := fun w hw => by
      obtain ⟨b, hb, hwb⟩ := List.mem_flatten.1 (hts.complete w)
      refine List.mem_flatten.2 ⟨b, List.mem_filter.2 ⟨hb, decide_eq_true fun u hu huC => hw ?_⟩,
        hwb⟩
      exact (mem_iff_of_sameCycle (A := C.toList) (by simpa using hC)
        ((hts.isBlock b hb).sameCycle hu hwb) |>.1 (by simpa using huC) |>
          fun h => by simpa using h)
    let o₀ := ascendingPattern ts.flatten
    have hasc : IsAscending U o₀ ts.flatten := isAscending_ascendingPattern U hts.nodup
    have hascτ : IsAscending U o₀ (keep ++ Rb).flatten := by
      rw [List.flatten_append, isAscending_append]
      have hR : ∀ w ∈ Rb.flatten, w.1 ∉ U := fun w hw hwU => by
        have hdis := hτts.nodup
        rw [List.flatten_append, List.nodup_append] at hdis
        exact hdis.2.2 w (hkeepmem w (by simpa using hUC w.1 hwU w.2)) w hw rfl
      exact ⟨List.Pairwise.sublist List.filter_sublist.flatten hasc,
        List.pairwise_of_forall_mem_list fun p hp q _ _ hpU => absurd hpU (hR p hp),
        fun p _ q hq hpq hpU => absurd (hpq ▸ hpU) (hR q hq)⟩
    refine eq_of_solvesSkein (f := fun o => r ^ numCycles σ * F τ U o)
      (f' := fun o => r ^ numCycles τ * F σ U o) (U := U) (T := U) (M := U) (p := v⁻¹) (q := -v)
      (d := fun y o => r ^ numCycles σ * smoothTerm z F τ U y o)
      (d' := fun y o => r ^ numCycles τ * smoothTerm z F σ U y o) (Finset.Subset.refl U)
      (fun y hy o ho => ?_) (fun y hy o ho => ?_) (fun p q hpq => ?_) (fun p q hpq => ?_)
      (o := o₀) (fun y hy p _ _ => ?_) ?_ (fun y hy hyU => absurd hy hyU)
    · simp only []
      linear_combination r ^ numCycles σ * hF.skein τ U hU' hn y hy o ho
    · simp only []
      linear_combination r ^ numCycles τ * hF.skein σ U hU hn y hy o ho
    · simp only [hF.dependsOn τ U hU' hn hpq]
    · simp only [hF.dependsOn σ U hU hn hpq]
    · have hne : x ≠ y := fun e => hxU (e ▸ hy)
      have hyC : ∀ b, (y, b) ∉ C := hUC y hy
      have hiff : τ.SameCycle (y, false) (y, true) ↔ σ.SameCycle (y, false) (y, true) :=
        ⟨SameCycle.congr_of_notMem hτC (fun w hw => (hagree w hw).symm) (hyC false),
          SameCycle.congr_of_notMem hC hagree (hyC false)⟩
      have hcomm : smoothPerm (smoothPerm σ y) x = smoothPerm τ y :=
        (smoothPerm_comm σ hne).symm
      have hC' : ∀ w, smoothPerm σ y w ∈ C ↔ w ∈ C := fun w => by
        by_cases hwy : w.1 = y
        · obtain ⟨u, b⟩ := w
          obtain rfl : u = y := hwy
          simp [smoothPerm_apply_visit, hC, hyC]
        · rw [smoothPerm_apply_of_ne hwy, hC]
      have h' := ih _ (hk ▸ Finset.card_erase_lt_of_mem hy) (σ := smoothPerm σ y) (hU.smooth hy)
        (hcomm ▸ hU'.smooth hy) (Finset.card_erase_le.trans hn) hC'
        (fun w hw => hUC w (Finset.mem_of_mem_erase hw)) p rfl
      rw [hcomm] at h'
      simp only [smoothTerm]
      have hN := numCycles_smoothPerm_add (σ := σ) (τ := τ) hiff.symm
      rcases le_total (numCycles σ) (numCycles (smoothPerm σ y)) with hle | hle
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        have hτd : numCycles (smoothPerm τ y) = numCycles τ + d := by omega
        rw [hd, hτd, pow_add, pow_add] at h'
        refine (hr.pow d).mul_left_cancel ?_
        linear_combination z * h'
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [hd, show numCycles τ = numCycles (smoothPerm τ y) + d by omega, pow_add, pow_add]
        linear_combination r ^ d * z * h'
    · rw [hF.value τ U (keep ++ Rb) o₀ hU' hn hτts hascτ, hF.value σ U ts o₀ hU hn hts hasc]
      ring

end SkeinState

end Canon
