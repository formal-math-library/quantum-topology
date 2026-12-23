import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Transport
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.End

/-!
# Independence of the order of the components

Two adjacent components of a flat diagram may change places in a traversal. If one of them has no
crossing with itself, the crossings between the two are switched one at a time; each smoothed
diagram is a trivial link, and flatness makes the signs cancel. If it has one, it is cut into two
loops there and the other component passes them one after the other, each time comparing with
the diagram in which the idle loop is deleted.
-/

namespace Canon

namespace SkeinState

variable {X : Type*} [DecidableEq X] [Finite X] {R : Type*} [CommRing R]
  {v : Rˣ} {z : R} {g : ℕ → R} {n : ℕ}
  {F : Equiv.Perm (X × Bool) → Finset X → (X → Bool) → R}
  {σ : Equiv.Perm (X × Bool)} {S : Finset X}

/-- One step of the skein recursion as a permutation of the values. -/
def stepEquiv (v : Rˣ) (D : R) : Equiv.Perm R where
  toFun y := (↑v⁻¹ : R) * ((↑v⁻¹ : R) * y - D)
  invFun y := (v : R) * (D + (v : R) * y)
  left_inv y := by
    linear_combination y * ((v : R) * (↑v⁻¹ : R) + 1) * v.mul_inv +
      (v : R) * (-D) * v.mul_inv
  right_inv y := by
    linear_combination y * ((v : R) * (↑v⁻¹ : R) + 1) * v.mul_inv +
      (↑v⁻¹ : R) * D * v.inv_mul

/-- Two adjacent components may change places if the second has no crossing with itself. -/
lemma transports_swap_of_simple (hF : IsSkeinFunction v z g n F) (hS : IsFlat σ S)
    (hn : S.card ≤ n + 1) {pre post : List (List (X × Bool))} {A B : List (X × Bool)}
    (hts : IsTraversal σ (pre ++ B :: A :: post))
    (hA : ∀ a ∈ A, a.1 ∈ S → (a.1, !a.2) ∉ A) :
    Transports v z g F σ S (pre ++ B :: A :: post) (pre ++ A :: B :: post) := by
  intro f hf hdep o o' ho ho' hfo
  set c := numCycles σ
  set P := pre.flatten
  set Q := post.flatten
  let ε : X × Bool → ℤ := fun k =>
    if k.1 ∈ S ∧ (k.1, !k.2) ∈ A then (if k.2 then 1 else -1) else 0
  have hAblock : IsBlock σ A := hts.isBlock A (by simp)
  have hBblock : IsBlock σ B := hts.isBlock B (by simp)
  have hnd : (P ++ (B ++ A) ++ Q).Nodup := by simpa [P, Q] using hts.nodup
  have hAB : List.Disjoint B A := List.disjoint_of_nodup_append hnd.of_append_left.of_append_right
  have hcompl : ∀ u, u ∈ P ++ (B ++ A) ++ Q := fun u => by simpa [P, Q] using hts.complete u
  have hnoA : ∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a.1 ∈ S → a = b := by
    rintro ⟨y, d⟩ ha ⟨y', d'⟩ hb (rfl : y = y') hy
    rcases Bool.eq_or_eq_not d' d with rfl | rfl
    · rfl
    · exact absurd hb (hA _ ha hy)
  have claim : ∀ B₂ B₁, B = B₁ ++ B₂ → ∀ p, IsAscending S p (P ++ (B₁ ++ A ++ B₂) ++ Q) →
      f p = (stepEquiv v (z * g (c - 1)) ^ (B₂.map ε).sum) (g c) := by
    intro B₂
    induction B₂ with
    | nil =>
      intro B₁ hB p hp
      obtain rfl : B = B₁ := by simpa using hB
      have ho₀ : IsAscending S o (P ++ (B ++ A) ++ Q) := by simpa [P, Q] using ho
      rw [hdep (IsAscending.eqOn (l := P ++ (B ++ A) ++ Q) (by simpa using hp) ho₀ hcompl)]
      simpa using hfo
    | cons k B₂ ih =>
      intro B₁ hB p hp
      set q := ascendingPattern (P ++ (B₁ ++ [k] ++ A ++ B₂) ++ Q)
      have hperm : (P ++ (B₁ ++ [k] ++ A ++ B₂) ++ Q).Perm (P ++ (B ++ A) ++ Q) := by
        rw [hB]
        simp only [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Multiset.cons_coe]
        simp only [← Multiset.singleton_add, Multiset.coe_nil, add_zero]
        abel
      have hq : IsAscending S q (P ++ (B₁ ++ [k] ++ A ++ B₂) ++ Q) :=
        isAscending_ascendingPattern S (hperm.nodup_iff.2 hnd)
      have hperm' : (P ++ (B₁ ++ A ++ k :: B₂) ++ Q).Perm (P ++ (B ++ A) ++ Q) := by
        rw [hB]
        simp only [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Multiset.cons_coe]
        simp only [← Multiset.singleton_add]
        abel
      have hcompl' : ∀ u, u ∈ P ++ (B₁ ++ A ++ k :: B₂) ++ Q := fun u =>
        hperm'.mem_iff.2 (hcompl u)
      have hfq := ih (B₁ ++ [k]) (by simp [hB]) q hq
      have hkB : k ∈ B := by simp [hB]
      rw [List.map_cons, List.sum_cons, zpow_add, Equiv.Perm.mul_apply, ← hfq]
      have hpair : ∀ S' ⊆ S, (k.1 ∈ S' → (k.1, !k.2) ∉ A) →
          IsAscending S' q (P ++ (B₁ ++ A ++ k :: B₂) ++ Q) := by
        intro S' hS' hk
        have := IsAscending.swap_middle (P := P ++ B₁) (l := [k]) (m := A) (Q := B₂ ++ Q)
          (by simpa [List.append_assoc] using hq.mono hS') fun a ha b hb he hm => by
            obtain rfl : a = k := by simpa using ha
            rcases Bool.eq_or_eq_not b.2 a.2 with hb' | hb'
            · exact hAB hkB (by rwa [show a = b from Prod.ext he hb'.symm])
            · exact hk hm (by rwa [← hb', show (a.1, b.2) = b from Prod.ext he rfl])
        simpa [List.append_assoc] using this
      by_cases hk : k.1 ∈ S ∧ (k.1, !k.2) ∈ A
      swap
      · have hε : ε k = 0 := if_neg hk
        rw [hε, zpow_zero, Equiv.Perm.one_apply]
        exact hdep (hp.eqOn (hpair S subset_rfl fun h h' => hk ⟨h, h'⟩) hcompl')
      obtain ⟨hx, hkA⟩ := hk
      obtain ⟨x, bk⟩ := k
      simp only at hx hkA
      obtain ⟨A₁, A₂, hAeq⟩ := List.append_of_mem hkA
      have hqx : q x = !bk := by
        have h := (isAscending_append.1 (isAscending_append.1 hq).1).2.1
        rw [List.append_assoc, List.append_assoc] at h
        exact (isAscending_append.1 (isAscending_append.1 h).2.1).2.2 (x, bk) (by simp) (x, !bk)
          (List.mem_append_left _ hkA) rfl hx
      have hpx : p x = bk := by
        have h := (isAscending_append.1 (isAscending_append.1 hp).1).2.1
        rw [List.append_assoc] at h
        exact (isAscending_append.1 (isAscending_append.1 h).2.1).2.2 (x, !bk) hkA (x, bk)
          (by simp) rfl hx
      have hpq : ∀ i ∈ (S : Set X), p i = switchAt q x i := by
        intro i hi
        rcases eq_or_ne i x with rfl | hne
        · simp [hpx, hqx]
        · rw [switchAt_apply_of_ne hne]
          exact (hp.mono (Finset.erase_subset x S)).eqOn
            (hpair _ (Finset.erase_subset x S) fun h => absurd rfl (Finset.mem_erase.1 h).1)
            hcompl' i (Finset.mem_erase.2 ⟨hne, hi⟩)
      set τ := smoothPerm σ x
      have hndBA : (B₁ ++ (x, bk) :: B₂ ++ (A₁ ++ (x, !bk) :: A₂)).Nodup := by
        rw [← hB, ← hAeq]; exact hnd.of_append_left.of_append_right
      have hM : IsBlock τ (B₁ ++ [(x, bk)] ++ (A₂ ++ A₁ ++ [(x, !bk)]) ++ B₂) :=
        IsBlock.smoothPerm_merge (hB ▸ hBblock) (hAeq ▸ hAblock) hndBA
      have hτ : IsTraversal τ
          (pre ++ [B₁ ++ [(x, bk)] ++ (A₂ ++ A₁ ++ [(x, !bk)]) ++ B₂] ++ post) := by
        refine IsTraversal.smoothPerm (mid := [B, A]) (by simpa using hts) (fun d => ?_)
          (by simpa using hM) ?_
        · rcases Bool.eq_or_eq_not d bk with rfl | rfl <;> simp [hB, hAeq]
        · simp only [hB, hAeq, List.flatten_cons, List.flatten_nil, ← Multiset.coe_eq_coe,
            ← Multiset.coe_add, ← Multiset.cons_coe]
          simp only [← Multiset.singleton_add, Multiset.coe_nil, add_zero]
          abel
      have hascτ : IsAscending (S.erase x) q
          (pre ++ [B₁ ++ [(x, bk)] ++ (A₂ ++ A₁ ++ [(x, !bk)]) ++ B₂] ++ post).flatten := by
        have := IsAscending.swap_middle (P := P ++ B₁ ++ [(x, bk)]) (l := A₁ ++ [(x, !bk)])
          (m := A₂) (Q := B₂ ++ Q) (o := q) (S := S.erase x)
          (by simpa [hAeq, List.append_assoc] using hq.mono (Finset.erase_subset x S))
          fun a ha b hb he hm => by
            have heq := hnoA a (hAeq ▸ by simp at ha ⊢; tauto) b (hAeq ▸ by simp [hb]) he
              (Finset.mem_of_mem_erase hm)
            subst heq
            have hndA : (A₁ ++ [(x, !bk)] ++ A₂).Nodup := by
              simpa using hndBA.of_append_right
            exact (List.nodup_append.1 hndA).2.2 a ha a hb rfl
        simpa [P, Q, List.append_assoc] using this
      have hcard : (S.erase x).card ≤ n := by rw [Finset.card_erase_of_mem hx]; omega
      have hval := hF.value τ _ _ q (hS.smooth hx) hcard hτ hascτ
      have hlen : numCycles τ = c - 1 := by
        rw [← hτ.length_eq, show c = numCycles σ from rfl, ← hts.length_eq]; simp
      rw [hlen] at hval
      rw [hdep hpq]
      have hε : ε (x, bk) = if bk then 1 else -1 := if_pos ⟨hx, hkA⟩
      cases bk
      · have e := hf x hx (switchAt q x) (by simp [hqx])
        have hd : F τ (S.erase x) (switchAt q x) = F τ (S.erase x) q :=
          hF.dependsOn τ _ (hS.smooth hx) hcard fun y hy =>
            switchAt_apply_of_ne (Finset.mem_erase.1 hy).1
        rw [switchAt_switchAt] at e
        simp only [smoothTerm] at e
        rw [hd, hval, Units.val_neg] at e
        simp only [hε, Bool.false_eq_true, if_false, zpow_neg_one]
        show f (switchAt q x) = (v : R) * (z * g (c - 1) + (v : R) * f q)
        linear_combination (v : R) * e - f (switchAt q x) * v.mul_inv
      · have e := hf x hx q (by simp [hqx])
        simp only [smoothTerm] at e
        rw [hval, Units.val_neg] at e
        simp only [hε, if_true, zpow_one]
        show f (switchAt q x) = (↑v⁻¹ : R) * ((↑v⁻¹ : R) * f q - z * g (c - 1))
        linear_combination -(↑v⁻¹ : R) * e - f (switchAt q x) * v.inv_mul
  have hfinal := claim B [] (by simp) o' (by simpa [P, Q] using ho')
  have hsum : (B.map ε).sum = 0 := by
    rw [← List.sum_toFinset ε hnd.of_append_left.of_append_right.of_append_left]
    have h := hS.intersection_eq_zero (A := A.toFinset) (B := B.toFinset)
      (by simpa using fun u => hAblock.apply_mem_iff (v := u))
      (by simpa using fun u => hBblock.apply_mem_iff (v := u))
      (Finset.disjoint_left.2 fun a ha hb => hAB (List.mem_toFinset.1 hb) (List.mem_toFinset.1 ha))
    simpa [ε] using h
  rw [hsum] at hfinal
  simpa using hfinal

omit [Finite X] in
/-- A solution agrees at `o'` with the diagram in which the crossings outside `U` are markers, if
it does so at `o` and the two patterns agree outside `U`. -/
lemma eq_of_stage (hF : IsSkeinFunction v z g n F) (hS : IsFlat σ S) (hn : S.card ≤ n + 1)
    {U : Finset X} (hU : IsFlat σ U) (hUS : U ⊆ S) (hUn : U.card ≤ n) {o o' : X → Bool}
    (hT : ∀ σ' : Equiv.Perm (X × Bool), (∀ w, w.1 ∉ U → σ' w = σ w) →
      ∃ ts, IsTraversal σ' ts ∧ IsAscending (S \ U) o ts.flatten)
    {f : (X → Bool) → R} (hf : SolvesSkein v⁻¹ (-v) S (smoothTerm z F σ S) f)
    (hdep : DependsOn f (S : Set X)) (h : ∀ y ∈ S, y ∉ U → o' y = o y)
    (hfo : f o = F σ U o) : f o' = F σ U o' := by
  refine eq_of_solvesSkein (U := S) (Finset.Subset.refl U) (fun x hx => hf x (hUS hx))
    (hF.skein σ U hU hUn) hdep (fun p q hpq => hF.dependsOn σ U hU hUn fun i hi =>
      hpq i (hUS hi)) ?_ hfo h
  intro x hx p hp _
  simp only [smoothTerm]
  congr 1
  refine hF.eq_deaden (hS.smooth (hUS hx)) (hU.smooth hx) (Finset.erase_subset_erase x hUS)
    (by rw [Finset.card_erase_of_mem (hUS hx)]; omega) fun σ' hσ' => ?_
  obtain ⟨ts, hts, hasc⟩ := hT σ' fun w hw => by
    have hne : w.1 ≠ x := fun e => hw (e ▸ hx)
    rw [hσ' w fun h => hw (Finset.mem_of_mem_erase h), smoothPerm_apply_of_ne hne]
  have hdiff : S.erase x \ U.erase x = S \ U := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    refine ⟨fun h => ⟨h.1.2, fun hy => h.2 ⟨h.1.1, hy⟩⟩,
      fun h => ⟨⟨?_, h.1⟩, fun hy => h.2 hy.2⟩⟩
    rintro rfl
    exact h.2 hx
  refine ⟨ts, hts, hdiff ▸ hasc.congr fun y hy => ?_⟩
  rw [Finset.mem_sdiff] at hy
  exact hp y hy.1 hy.2

end SkeinState

end Canon
