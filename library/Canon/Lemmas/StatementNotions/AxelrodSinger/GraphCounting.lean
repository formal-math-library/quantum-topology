/-
Two ways to name the edges and the slots of a trivalent graph.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.TwoVertices
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Trivalent graphs with named edges and with named slots

A bijection from the ends of `3n` named and directed edges to the slots of `2n` named vertices gives
two graphs: it tells at which vertex each edge begins and ends, and it pairs the slots.  Every
trivalent graph with named edges comes from `6^(2n)` bijections, every graph with named slots from
`2^(3n) (3n)!` of them, and so sums over the two kinds of graphs can be compared.

## Main results

* `StatementNotions.AxelrodSinger.connected_fromRel_iff`: one graph is connected when the other is.
* `StatementNotions.AxelrodSinger.finsum_slots`: the comparison of the sums.
-/

open Jacobi Jacobi.Diagram
open scoped Nat

namespace StatementNotions.AxelrodSinger

/-! ### Two sums over one set -/

/-- A sum over a set onto which another one is mapped with fibres of constant size. -/
theorem card_mul_finsum_mem {α A : Type*} [Fintype α] [Finite A] {a : α → A} {s : Set A}
    [DecidablePred fun x => a x ∈ s] {p : ℕ} (hp : ∀ y ∈ s, Nat.card {x // a x = y} = p)
    (f : A → ℝ) : p * ∑ᶠ y ∈ s, f y = ∑ x with a x ∈ s, f (a x) := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite s), Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := a) (t := (Set.toFinite s).toFinset) (by simp)]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy' : y ∈ s := by simpa using hy
  have hf : (Finset.univ.filter fun x => a x ∈ s).filter (fun x => a x = y) =
      Finset.univ.filter fun x => a x = y := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact hy'
  rw [hf, Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const,
    nsmul_eq_mul, ← hp y hy', Nat.card_eq_fintype_card, Fintype.card_subtype]

/-! ### Graphs with named edges -/

/-- A map to vertices with three preimages each comes from `6^V` bijections with the slots. -/
theorem card_equiv_slots {α ι : Type*} [Finite α] [Fintype ι] {Γ : α → ι}
    (hΓ : ∀ v, Nat.card {h // Γ h = v} = 3) :
    Nat.card {β : α ≃ ι × Fin 3 // (fun h => (β h).1) = Γ} = 6 ^ Fintype.card ι := by
  classical
  have := Fintype.ofFinite α
  let e : ∀ v, {h // Γ h = v} ≃ {s : ι × Fin 3 // s.1 = v} := fun v =>
    (Finite.equivFinOfCardEq (hΓ v)).trans
      ⟨fun i => ⟨(v, i), rfl⟩, fun s => s.1.2, fun _ => rfl, fun ⟨⟨_, _⟩, h⟩ => by cases h; rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : α ≃ ι × Fin 3, ∀ h, (ε h).1 = Γ h :=
    ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
  rw [Nat.card_congr (Equiv.subtypeEquiv ((Equiv.refl α).equivCongr ε.symm)
      (q := fun g : Equiv.Perm α => Γ ∘ g = Γ) fun β => ?_), Nat.card_eq_fintype_card,
    DomMulAct.stabilizer_card]
  rotate_left
  · simp [funext_iff, ← hε]
  simp only [← Nat.card_eq_fintype_card, hΓ, Finset.prod_const, Finset.card_univ]
  rfl

/-! ### Graphs with named slots -/

/-- The cycle type of an involution without fixed points. -/
theorem cycleType_of_involution {α : Type*} [Fintype α] [DecidableEq α] {f : Equiv.Perm α}
    (hf : ∀ h, f (f h) = h ∧ f h ≠ h) {k : ℕ} (hk : Fintype.card α = 2 * k) :
    f.cycleType = Multiset.replicate k 2 := by
  have h2 : f ^ 2 = 1 := Equiv.ext fun h => by rw [sq]; exact (hf h).1
  have := Fact.mk Nat.prime_two
  have h := Equiv.Perm.cycleType_of_pow_prime_eq_one h2
  have hs : f.cycleType.sum = 2 * k := by
    rw [Equiv.Perm.sum_cycleType, ← hk, ← Finset.card_univ]
    exact congrArg _ (Finset.eq_univ_of_forall fun x => Equiv.Perm.mem_support.2 (hf x).2)
  rw [h, Multiset.sum_replicate, smul_eq_mul] at hs
  rw [h]
  congr 1
  omega

/-- The permutations that commute with an involution without fixed points. -/
theorem card_centralizer_involution {α : Type*} [Fintype α] [DecidableEq α] {f : Equiv.Perm α}
    (hf : ∀ h, f (f h) = h ∧ f h ≠ h) {k : ℕ} (hk : Fintype.card α = 2 * k) :
    Nat.card (Subgroup.centralizer {f}) = 2 ^ k * k ! := by
  rw [Equiv.Perm.nat_card_centralizer, cycleType_of_involution hf hk, hk]
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp
  · simp [Multiset.toFinset_replicate, h.ne', mul_comm 2 k]

/-- A pairing of the slots comes from `2^k k!` bijections with the ends of `k` edges. -/
theorem card_equiv_pairing {α γ : Type*} [Finite α] [Finite γ] {s : Equiv.Perm α}
    {f : Equiv.Perm γ} (hs : ∀ h, s (s h) = h ∧ s h ≠ h) (hf : ∀ h, f (f h) = h ∧ f h ≠ h) {k : ℕ}
    (hk : Nat.card α = 2 * k) (hk' : Nat.card γ = 2 * k) :
    Nat.card {β : α ≃ γ // ∀ h, f (β h) = β (s h)} = 2 ^ k * k ! := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite γ
  obtain ⟨ε⟩ : Nonempty (α ≃ γ) := Finite.card_eq.1 (hk.trans hk'.symm)
  rw [Nat.card_eq_fintype_card] at hk hk'
  have hf' : ∀ h, ε.symm.permCongr f (ε.symm.permCongr f h) = h ∧ ε.symm.permCongr f h ≠ h :=
    fun h => by simp [Equiv.permCongr_apply, hf, Equiv.symm_apply_eq]
  obtain ⟨c, hc⟩ := isConj_iff.1 (Equiv.Perm.isConj_iff_cycleType_eq.2
    ((cycleType_of_involution hs hk).trans (cycleType_of_involution hf' hk).symm))
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : α ≃ γ, ∀ h, f (β₀ h) = β₀ (s h) := ⟨c.trans ε, fun h => by
    have := congrArg ε (Equiv.congr_fun hc (c h))
    simpa [Equiv.permCongr_apply] using this.symm⟩
  rw [← card_centralizer_involution hs hk]
  refine Nat.card_congr (Equiv.subtypeEquiv ((Equiv.refl α).equivCongr β₀.symm) fun β => ?_)
  rw [Subgroup.mem_centralizer_singleton_iff, Equiv.ext_iff]
  refine forall_congr' fun h => ?_
  have h1 : ∀ y, β₀.symm (f y) = s (β₀.symm y) := fun y => by
    rw [Equiv.symm_apply_eq, ← hβ₀, Equiv.apply_symm_apply]
  simp only [Equiv.equivCongr_apply_apply, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.refl_symm, Equiv.refl_apply, ← h1, β₀.symm.injective.eq_iff]
  exact eq_comm

/-! ### The two graphs of a bijection from the ends of the edges to the slots -/

variable {V N : ℕ}

/-- The exchange of the two ends of every edge. -/
def endSwap (N : ℕ) : Equiv.Perm (Fin N × Fin 2) := (Equiv.refl _).prodCongr (Equiv.swap 0 1)

theorem endSwap_involutive (h : Fin N × Fin 2) : endSwap N (endSwap N h) = h ∧ endSwap N h ≠ h := by
  obtain ⟨e, i⟩ := h
  fin_cases i <;> simp [endSwap]

theorem forall_endSwap_iff {β : Fin N × Fin 2 ≃ Fin V × Fin 3} {D : Diagram (Fin V) Empty} :
    (∀ h, D.slotPair (β h) = β (endSwap N h)) ↔ ∀ e, D.slotPair (β (e, 0)) = β (e, 1) := by
  refine ⟨fun h e => by simpa [endSwap] using h (e, 0), fun h => ?_⟩
  rintro ⟨e, i⟩
  fin_cases i
  · simpa [endSwap] using h e
  · have := congrArg D.slotPair (h e)
    rw [slotPair_slotPair] at this
    simpa [endSwap] using this.symm

/-- A bijection from the ends of the edges to the slots pairs the slots. -/
theorem exists_slotPair (β : Fin N × Fin 2 ≃ Fin V × Fin 3) :
    ∃ D : Diagram (Fin V) Empty, ∀ h, D.slotPair (β h) = β (endSwap N h) := by
  refine ⟨(slotsEquiv V).symm ⟨β.permCongr (endSwap N), fun h => ?_⟩, fun h => ?_⟩
  · obtain ⟨k, rfl⟩ := β.surjective h
    simp [Equiv.permCongr_apply, endSwap_involutive]
  · rw [show ∀ f, ((slotsEquiv V).symm f).slotPair = f.1 from fun f =>
      congrArg Subtype.val ((slotsEquiv V).apply_symm_apply f)]
    simp [Equiv.permCongr_apply]

/-- Three ends of edges are at each vertex. -/
theorem card_fibre_slots (β : Fin N × Fin 2 ≃ Fin V × Fin 3) (v : Fin V) :
    Nat.card {h // (β h).1 = v} = 3 := by
  rw [Nat.card_congr (β.subtypeEquiv (q := fun s => s.1 = v) fun _ => Iff.rfl),
    Nat.card_congr (β := Fin 3) ⟨fun s => s.1.2, fun i => ⟨(v, i), rfl⟩,
      fun ⟨⟨_, _⟩, h⟩ => by cases h; rfl, fun _ => rfl⟩]
  simp

/-- **The two graphs are connected together.** -/
theorem connected_fromRel_iff {β : Fin N × Fin 2 ≃ Fin V × Fin 3} {D : Diagram (Fin V) Empty}
    (hD : ∀ e, D.slotPair (β (e, 0)) = β (e, 1)) :
    (SimpleGraph.fromRel fun v w => ∃ e, (β (e, 0)).1 = v ∧ (β (e, 1)).1 = w).Connected ↔
      D.Connected := by
  have hadj : ∀ v w, D.Adj (Sum.inl v) (Sum.inl w) ↔
      (∃ e, (β (e, 0)).1 = v ∧ (β (e, 1)).1 = w) ∨ ∃ e, (β (e, 0)).1 = w ∧ (β (e, 1)).1 = v := by
    intro v w
    have hpair : ∀ s, D.pair (Sum.inl s) = Sum.inl (D.slotPair s) := fun s => by
      rcases hx : D.pair (Sum.inl s) with a | e
      · simp [slotPair, hx]
      · exact e.elim
    constructor
    · rintro ⟨s | e, h1, h2⟩
      · obtain ⟨⟨e, i⟩, rfl⟩ := β.surjective s
        rw [hpair] at h2
        fin_cases i
        · exact Or.inl ⟨e, Sum.inl_injective h1, by
            rw [← hD]; exact Sum.inl_injective h2⟩
        · refine Or.inr ⟨e, ?_, Sum.inl_injective h1⟩
          rw [← slotPair_slotPair D (β (e, 0)), hD]
          exact Sum.inl_injective h2
      · exact e.elim
    · rintro (⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
      · exact ⟨Sum.inl (β (e, 0)), rfl, by rw [hpair, hD]; rfl⟩
      · exact ⟨Sum.inl (β (e, 1)), rfl, by rw [hpair, ← hD, slotPair_slotPair]; rfl⟩
  rw [SimpleGraph.connected_iff, and_comm, Connected]
  refine and_congr ⟨fun ⟨v⟩ => ⟨Sum.inl v⟩, fun ⟨v⟩ => ⟨v.elim id Empty.elim⟩⟩
    ⟨fun h => ?_, fun h v w => ?_⟩
  · rintro (v | v) (w | w)
    · exact ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (h v w)).lift Sum.inl fun a b hab =>
        (hadj a b).2 hab.2
    all_goals exact Empty.elim ‹_›
  · refine (SimpleGraph.reachable_iff_reflTransGen _ _).2 ?_
    refine Relation.ReflTransGen.lift' (Sum.elim id Empty.elim) ?_ _ _ (h (Sum.inl v) (Sum.inl w))
    rintro (a | a) (b | b) hab
    · by_cases he : a = b
      · subst he
        exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨he, (hadj a b).1 hab⟩
    all_goals exact Empty.elim ‹_›

/-- Every trivalent graph with named edges comes from a bijection. -/
theorem exists_equiv_of_card {Γ : Fin N × Fin 2 → Fin V}
    (hΓ : ∀ v, Nat.card {h // Γ h = v} = 3) :
    ∃ β : Fin N × Fin 2 ≃ Fin V × Fin 3, (fun h => (β h).1) = Γ := by
  have h := card_equiv_slots hΓ
  have := (Nat.card_pos_iff.1 (h.symm ▸ pow_pos (by norm_num) _)).1
  exact ⟨this.some.1, this.some.2⟩

/-- Every graph with named slots comes from a bijection. -/
theorem exists_equiv_of_slotPair {n : ℕ} (D : Diagram (Fin (2 * n)) Empty) :
    ∃ β : Fin (3 * n) × Fin 2 ≃ Fin (2 * n) × Fin 3, ∀ e, D.slotPair (β (e, 0)) = β (e, 1) := by
  have h := card_equiv_pairing (k := 3 * n) (endSwap_involutive (N := 3 * n)) ((slotsEquiv _) D).2
    (by simp [mul_comm]) (by simp; omega)
  have := (Nat.card_pos_iff.1 (h.symm ▸ Nat.mul_pos (by positivity) (Nat.factorial_pos _))).1
  exact ⟨this.some.1, forall_endSwap_iff.1 this.some.2⟩

/-- **The sums over the two kinds of graphs**, for two properties and two functions that agree at the
two graphs of every bijection from the ends of the edges to the slots. -/
theorem finsum_slots {n : ℕ} {p : (Fin (3 * n) × Fin 2 → Fin (2 * n)) → Prop}
    {S : Set (Diagram (Fin (2 * n)) Empty)} {f : (Fin (3 * n) × Fin 2 → Fin (2 * n)) → ℝ}
    {g : Diagram (Fin (2 * n)) Empty → ℝ} (h3 : ∀ Γ, p Γ → ∀ v, Nat.card {h // Γ h = v} = 3)
    (hfg : ∀ (β : Fin (3 * n) × Fin 2 ≃ Fin (2 * n) × Fin 3) (D : Diagram (Fin (2 * n)) Empty),
      (∀ e, D.slotPair (β (e, 0)) = β (e, 1)) →
        (p (fun h => (β h).1) ↔ D ∈ S) ∧ (D ∈ S → f (fun h => (β h).1) = g D)) :
    6 ^ (2 * n) * ∑ᶠ (Γ) (_ : p Γ), f Γ = 2 ^ (3 * n) * (3 * n)! * ∑ᶠ D ∈ S, g D := by
  classical
  have : Finite (Diagram (Fin (2 * n)) Empty) := Finite.of_equiv _ (slotsEquiv _).symm
  choose b hb using exists_slotPair (N := 3 * n) (V := 2 * n)
  have hc := fun β => hfg β (b β) (forall_endSwap_iff.1 (hb β))
  have hp := card_mul_finsum_mem (α := Fin (3 * n) × Fin 2 ≃ Fin (2 * n) × Fin 3)
    (a := fun β h => (β h).1) (s := {Γ | p Γ}) (p := 6 ^ (2 * n))
    (fun Γ hΓ => (card_equiv_slots (h3 Γ hΓ)).trans (by simp)) f
  have hq := card_mul_finsum_mem (α := Fin (3 * n) × Fin 2 ≃ Fin (2 * n) × Fin 3) (a := b)
    (s := S) (p := 2 ^ (3 * n) * (3 * n)!) (fun D _ => ?_) g
  · push_cast at hp hq
    refine hp.trans (Eq.trans ?_ hq.symm)
    exact Finset.sum_congr (by simp [hc]) fun β hβ => (hc β).2 (by simpa using hβ)
  · rw [← card_equiv_pairing (endSwap_involutive (N := 3 * n)) ((slotsEquiv _) D).2
      (by simp [mul_comm]) (by simp; omega)]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun β => ⟨fun h => h ▸ hb β, fun h => ?_⟩)
    refine (slotsEquiv _).injective (Subtype.ext (Equiv.ext fun s => ?_))
    obtain ⟨k, rfl⟩ := β.surjective s
    exact (hb β k).trans (h k).symm

end StatementNotions.AxelrodSinger
