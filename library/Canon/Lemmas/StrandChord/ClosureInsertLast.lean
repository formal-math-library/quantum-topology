/-
The closure along a permutation when the last strand is glued into the strand it is closed to.
-/
import Canon.Lemmas.StrandChord.ClosureCyclic
import Canon.Lemmas.StrandChord.ClosureGlue
import Canon.Lemmas.Braid.KnotBraid

/-!
# The closure along a permutation and the last strand

Let `τ` be a permutation of `n + 1` strands whose cycles are those of a permutation `π` of the
first `n` strands with the last strand put in after the strand `a`.  On the closed curve of `τ`
the last strand comes between the strands `π a` and `a`.  So the closure along `τ` is the
closure along `π` after the last strand is glued below the strand `π a`, or above the strand
`a` (`ChordAlgebra.closurePerm_eq_closurePerm_glue`).
-/

namespace StrandChord

open ChordDiagram

namespace ChordAlgebra

variable (R : Type*) [CommRing R] {n : ℕ} {τ : Equiv.Perm (Fin (n + 1))} {π : Equiv.Perm (Fin n)}
  {a : Fin n}

omit R in
/-- The closed curve of `τ`, followed from the strand `a`, runs through the first `n` strands as
the closed curve of `π` does and then through the last strand. -/
theorem iterate_inv_of_insert_last
    (h1 : ∀ x : Fin n, x ≠ a → τ x.castSucc = (π x).castSucc)
    (h3 : τ (Fin.last n) = (π a).castSucc) (hπ : ∀ k, k ∈ List.iterate (⇑π⁻¹) a n) :
    List.iterate (⇑τ⁻¹) a.castSucc n = (List.iterate (⇑π⁻¹) a n).map Fin.castSucc ∧
      (⇑τ⁻¹)^[n] a.castSucc = Fin.last n := by
  have hn : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hπ' : ∀ k, k ∈ List.iterate (⇑π⁻¹) a (Fintype.card (Fin n)) := by rwa [hn]
  have hnd : (List.iterate (⇑π⁻¹) a n).Nodup := by
    have := Equiv.Perm.nodup_iterate_of_mem hπ'
    rwa [hn] at this
  have hper : (⇑π⁻¹)^[n] a = a := by
    have := Equiv.Perm.iterate_card_apply_of_mem hπ'
    rwa [hn] at this
  have key : ∀ k, k < n → (⇑τ⁻¹)^[k] a.castSucc = ((⇑π⁻¹)^[k] a).castSucc := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
        Equiv.Perm.inv_eq_iff_eq]
      have hne : π⁻¹ ((⇑π⁻¹)^[k] a) ≠ a := by
        intro he
        have e1 : (List.iterate (⇑π⁻¹) a n)[k + 1]'(by rw [List.length_iterate]; exact hk) =
            (List.iterate (⇑π⁻¹) a n)[0]'(by rw [List.length_iterate]; omega) := by
          rw [List.getElem_iterate, List.getElem_iterate, Function.iterate_succ_apply', he]
          rfl
        have := (List.Nodup.getElem_inj_iff hnd).mp e1
        omega
      rw [h1 _ hne]
      exact congrArg Fin.castSucc (Equiv.apply_symm_apply π _).symm
  refine ⟨List.ext_getElem (by simp) fun k hk1 _ => ?_, ?_⟩
  · rw [List.getElem_iterate, List.getElem_map, List.getElem_iterate]
    exact key k (by simpa using hk1)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := a.isLt; omega⟩
    rw [Function.iterate_succ_apply', key m (by omega), Equiv.Perm.inv_eq_iff_eq, h3]
    congr 1
    rw [Function.iterate_succ_apply', Equiv.Perm.inv_eq_iff_eq] at hper
    exact hper

/-- **The closure and the last strand.**  Let the cycles of the permutation `τ` of `n + 1`
strands be those of the permutation `π` of the first `n` strands with the last strand put in
after the strand `a`.  Then the closure along `τ` is the closure along `π` after the last strand
is glued, without being turned, below the strand `π a` or above the strand `a`, the other
strands being kept. -/
theorem closurePerm_eq_closurePerm_glue
    (h1 : ∀ x : Fin n, x ≠ a → τ x.castSucc = (π x).castSucc)
    (h2 : τ a.castSucc = Fin.last n) (h3 : τ (Fin.last n) = (π a).castSucc)
    {p : Fin (n + 1) → Fin n × ℕ} (hp : Function.Injective p)
    (hfst : ∀ i : Fin n, (p i.castSucc).1 = i)
    (hlast : ((p (Fin.last n)).1 = π a ∧ (p (Fin.last n)).2 < (p (π a).castSucc).2) ∨
      ((p (Fin.last n)).1 = a ∧ (p a.castSucc).2 < (p (Fin.last n)).2))
    (x₀ : Fin (n + 1)) (x₁ : Fin n) (x : ChordAlgebra R (Fin (n + 1))) :
    closurePerm R τ x₀ x = closurePerm R π x₁ (glue R p (fun _ => false) x) := by
  have hn : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hn' : Fintype.card (Fin (n + 1)) = n + 1 := Fintype.card_fin (n + 1)
  have hidx : ∀ (l : List (Fin n)) (b : Fin n),
      (l.map Fin.castSucc).idxOf b.castSucc = l.idxOf b := by
    intro l b
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.map_cons]
      by_cases h : c = b
      · subst h
        rw [List.idxOf_cons_self, List.idxOf_cons_self]
      · rw [List.idxOf_cons_ne _ h,
          List.idxOf_cons_ne _ (fun e => h (Fin.castSucc_injective n e)), ih]
  have hnotMem : ∀ l : List (Fin n), Fin.last n ∉ l.map Fin.castSucc := by
    intro l hl
    obtain ⟨b, -, hb⟩ := List.mem_map.mp hl
    exact (Fin.castSucc_lt_last b).ne hb
  by_cases hπ : ∀ k, k ∈ List.iterate (⇑π⁻¹) a n
  · obtain ⟨hl, hlast'⟩ := iterate_inv_of_insert_last h1 h3 hπ
    have hπ' : ∀ k, k ∈ List.iterate (⇑π⁻¹) a (Fintype.card (Fin n)) := by rwa [hn]
    have hnd : (List.iterate (⇑π⁻¹) a n).Nodup := by
      have := Equiv.Perm.nodup_iterate_of_mem hπ'
      rwa [hn] at this
    have hpos : 0 < n := by have := a.isLt; omega
    have hlen : (List.iterate (⇑π⁻¹) a n).length = n := List.length_iterate _ _ _
    have hidxa : (List.iterate (⇑π⁻¹) a n).idxOf a = 0 := by
      have := hnd.idxOf_getElem 0 (by rw [hlen]; exact hpos)
      rwa [List.getElem_iterate] at this
    have hlt : ∀ b, (List.iterate (⇑π⁻¹) a n).idxOf b < n := fun b => by
      have := List.idxOf_lt_length_of_mem (hπ b)
      rwa [hlen] at this
    rw [closurePerm_basePoint R π x₁ a]
    rcases hlast with ⟨hb1, hb2⟩ | ⟨ha1, ha2⟩
    · -- the last strand below the strand `π a`
      rw [closurePerm_basePoint R τ x₀ a.castSucc]
      unfold closurePerm
      have e1 : List.iterate (⇑τ⁻¹) (Fin.last n) 1 = [Fin.last n] := rfl
      rw [hn, hn', List.iterate_add, hl, hlast', e1]
      have hidxπ : (List.iterate (⇑π⁻¹) a n).idxOf (π a) = n - 1 := by
        have := Equiv.Perm.idxOf_iterate_inv_apply hπ' a
        rw [inv_inv, hn, if_pos hidxa] at this
        exact this
      refine (closure_glue R hp ?_ hπ ?_ x).symm
      · intro b
        induction b using Fin.lastCases with
        | last => exact List.mem_append_right _ (List.mem_singleton_self _)
        | cast b => exact List.mem_append_left _ (List.mem_map_of_mem (hπ b))
      · intro b c hbc
        induction b using Fin.lastCases with
        | last =>
          rw [List.idxOf_append_of_notMem (hnotMem _), List.length_map, hlen,
            List.idxOf_cons_self] at hbc
          induction c using Fin.lastCases with
          | last =>
            rw [List.idxOf_append_of_notMem (hnotMem _), List.length_map, hlen,
              List.idxOf_cons_self] at hbc
            exact absurd hbc (lt_irrefl _)
          | cast c =>
            rw [List.idxOf_append_of_mem (List.mem_map_of_mem (hπ c)), hidx] at hbc
            have := hlt c
            omega
        | cast b =>
          induction c using Fin.lastCases with
          | last =>
            rw [hfst, hb1]
            by_cases e : b = π a
            · right
              refine ⟨e, ?_⟩
              rw [e]
              exact hb2
            · left
              have hne : (List.iterate (⇑π⁻¹) a n).idxOf b ≠
                  (List.iterate (⇑π⁻¹) a n).idxOf (π a) :=
                fun h => e ((List.idxOf_inj (hπ b)).1 h)
              have := hlt b
              omega
          | cast c =>
            rw [List.idxOf_append_of_mem (List.mem_map_of_mem (hπ b)),
              List.idxOf_append_of_mem (List.mem_map_of_mem (hπ c)), hidx, hidx] at hbc
            rw [hfst, hfst]
            exact Or.inl hbc
    · -- the last strand above the strand `a`
      rw [closurePerm_basePoint R τ x₀ (Fin.last n)]
      unfold closurePerm
      have e : List.iterate (⇑τ⁻¹) (Fin.last n) (n + 1) =
          Fin.last n :: (List.iterate (⇑π⁻¹) a n).map Fin.castSucc := by
        have e' : τ⁻¹ (Fin.last n) = a.castSucc := Equiv.Perm.inv_eq_iff_eq.mpr h2.symm
        rw [← hl, ← e']
        rfl
      rw [hn, hn', e]
      refine (closure_glue R hp ?_ hπ ?_ x).symm
      · intro b
        induction b using Fin.lastCases with
        | last => exact List.mem_cons_self
        | cast b => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hπ b))
      · intro b c hbc
        induction c using Fin.lastCases with
        | last =>
          rw [List.idxOf_cons_self] at hbc
          exact absurd hbc (Nat.not_lt_zero _)
        | cast c =>
          induction b using Fin.lastCases with
          | last =>
            rw [hfst, ha1]
            by_cases e : c = a
            · right
              refine ⟨e.symm, ?_⟩
              rw [e]
              exact ha2
            · left
              have hne : (List.iterate (⇑π⁻¹) a n).idxOf c ≠
                  (List.iterate (⇑π⁻¹) a n).idxOf a :=
                fun h => e ((List.idxOf_inj (hπ c)).1 h)
              omega
          | cast b =>
            rw [List.idxOf_cons_ne _ (Fin.castSucc_lt_last b).ne',
              List.idxOf_cons_ne _ (Fin.castSucc_lt_last c).ne', hidx, hidx] at hbc
            rw [hfst, hfst]
            exact Or.inl (by omega)
  · -- neither permutation is one cycle: both closures vanish
    have hπall : ¬ ∀ x y, π.SameCycle x y := by
      intro h
      apply hπ
      have := Equiv.Perm.mem_iterate_of_sameCycle (π := π⁻¹) (x₀ := a)
        (fun x => Equiv.Perm.sameCycle_inv.mpr (h a x))
      rwa [hn] at this
    have hR : ¬ ∀ k, k ∈ List.iterate (⇑π⁻¹) x₁ (Fintype.card (Fin n)) := by
      intro h
      apply hπall
      intro x y
      have hx := Equiv.Perm.sameCycle_inv.mp (Equiv.Perm.sameCycle_of_mem_iterate h x)
      have hy := Equiv.Perm.sameCycle_inv.mp (Equiv.Perm.sameCycle_of_mem_iterate h y)
      exact hx.symm.trans hy
    have hL : ¬ ∀ k, k ∈ List.iterate (⇑τ⁻¹) x₀ (Fintype.card (Fin (n + 1))) := by
      intro h
      apply hπall
      refine (Equiv.Perm.forall_sameCycle_iff_of_insert_last h1 h2 h3).mp ?_
      intro x y
      have hx := Equiv.Perm.sameCycle_inv.mp (Equiv.Perm.sameCycle_of_mem_iterate h x)
      have hy := Equiv.Perm.sameCycle_inv.mp (Equiv.Perm.sameCycle_of_mem_iterate h y)
      exact hx.symm.trans hy
    unfold closurePerm
    rw [closure_eq_zero R hL, closure_eq_zero R hR, LinearMap.zero_apply, LinearMap.zero_apply]

end ChordAlgebra

end StrandChord
