/-
Virtual braids in which every classical crossing has strands of its own.
-/
import Canon.Lemmas.Virtual.Word.Alexander
import Canon.Lemmas.Virtual.Word.Crossing

/-!
# Virtual braids in which every classical crossing has strands of its own

Up to isotopies and virtual moves every closed virtual braid is a row of classical crossings, no two
of which share a strand, followed by a permutation of the strands by virtual crossings that moves no
strand without a classical crossing.

## Main definitions and results

* `Virtual.WordMonoid.crosses l g ε`: the crossings of the list `l`, with the strands `g` and the
  kinds `ε`.
* `Virtual.WordMonoid.exists_normal`: the normal form.
-/

open Equiv Braid.BraidGroup

namespace Virtual.WordMonoid

variable {n : ℕ} {C : Type*}

/-- The crossings of the list `l` one after the other, the crossing `c` being that of the strands at
the positions `g (c, false)` and `g (c, true)` and of the kind `ε c`. -/
noncomputable def crosses (l : List C) (g : C × Bool → Fin n) (ε : C → Bool) : WordMonoid n :=
  (l.map fun c => cross (g (c, false)) (g (c, true)) (ε c)).prod

/-- The crossings of two lists one after the other. -/
theorem crosses_append (l₁ l₂ : List C) (g : C × Bool → Fin n) (ε : C → Bool) :
    crosses (l₁ ++ l₂) g ε = crosses l₁ g ε * crosses l₂ g ε := by
  rw [crosses, List.map_append, List.prod_append]
  rfl

/-- The product depends on the strands of the crossings in the list alone. -/
theorem crosses_congr {l : List C} {g g' : C × Bool → Fin n} (ε : C → Bool)
    (h : ∀ c ∈ l, ∀ b, g (c, b) = g' (c, b)) : crosses l g ε = crosses l g' ε :=
  congrArg List.prod (List.map_congr_left fun c hc => by rw [h c hc, h c hc])

/-- A permutation carries crossings to crossings. -/
theorem perm_mul_crosses (s : Perm (Fin n)) (l : List C) (g : C × Bool → Fin n) (ε : C → Bool) :
    perm n s * crosses l g ε = crosses l (s ∘ g) ε * perm n s := by
  induction l with
  | nil => exact (mul_one _).trans (one_mul _).symm
  | cons c l ih =>
    have h : ∀ g : C × Bool → Fin n, crosses (c :: l) g ε =
        cross (g (c, false)) (g (c, true)) (ε c) * crosses l g ε := fun g => List.prod_cons
    rw [h, h, ← mul_assoc, perm_mul_cross, mul_assoc, ih, ← mul_assoc]
    rfl

/-- The crossings on one more strand. -/
theorem lift_crosses (l : List C) (g : C × Bool → Fin n) (ε : C → Bool) :
    lift n (crosses l g ε) = crosses l (Fin.castSucc ∘ g) ε := by
  rw [crosses, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun c _ => lift_cross _ _ _)

/-- The closure does not change when the positions are permuted. -/
theorem closure_conj (s : Perm (Fin n)) (l : List C) (g : C × Bool → Fin n) (ε : C → Bool)
    (π : Perm (Fin n)) : closure (crosses l (s ∘ g) ε * perm n (s * π * s⁻¹)) =
      closure (crosses l g ε * perm n π) := by
  rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← perm_mul_crosses, closure_mul_comm, ← mul_assoc,
    ← mul_assoc, ← map_mul (perm n) s⁻¹ s, inv_mul_cancel s, map_one (perm n), one_mul]

/-- The transposition of two neighbouring strands is a virtual crossing. -/
private theorem perm_adjSwap_eq (i : Fin (n - 1)) :
    perm n (adjSwap n i) = (PresentedMonoid.of _ (i, none) : WordMonoid n) := by
  cases n with
  | zero => exact i.elim0
  | succ m => exact perm_swap m i

/-- **Virtual stabilisation at any strand.** -/
theorem closure_lift_mul_swap (a : WordMonoid n) (p : Fin n) :
    closure (lift n a * perm (n + 1) (swap p.castSucc (Fin.last n))) = closure a := by
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel p.pos
  set q : Fin n := ⟨n - 1, by omega⟩ with hq
  have hs : ∀ x : Fin n, swap p.castSucc q.castSucc x.castSucc = (swap p q x).castSucc :=
    (Fin.castSucc_injective n).map_swap p q |> fun h x => (h x).symm
  have h : swap p.castSucc (Fin.last n) = swap p.castSucc q.castSucc *
      adjSwap (n + 1) ⟨n - 1, by omega⟩ * swap p.castSucc q.castSucc := by
    have h : adjSwap (n + 1) ⟨n - 1, by omega⟩ = swap (Fin.last n) q.castSucc := by
      rw [swap_comm]
      exact congrArg (swap q.castSucc) (Fin.ext hn)
    rw [h, swap_comm p.castSucc q.castSucc,
      swap_mul_swap_mul_swap (Fin.castSucc_ne_last q).symm (Fin.castSucc_ne_last p).symm]
  have hl : ∀ b : WordMonoid n,
      closure (lift n b * perm (n + 1) (adjSwap (n + 1) ⟨n - 1, by omega⟩)) = closure b := by
    intro b
    rw [perm_adjSwap_eq]
    exact closure_lift_mul_letter _ (by simpa using hn)
  rw [h, map_mul, map_mul, ← lift_perm hs, ← mul_assoc, closure_mul_comm, ← mul_assoc,
    ← mul_assoc, ← map_mul, ← map_mul, hl, mul_assoc,
    closure_mul_comm, mul_assoc, ← map_mul, swap_mul_self, map_one, mul_one]

/-- **A strand goes round once more.**  Between two parts of a closed braid a strand may be led once
round the axis by virtual crossings; the crossings before then take place on a new strand. -/
theorem closure_append (l₁ l₂ : List C) (g : C × Bool → Fin n) (ε : C → Bool) (π : Perm (Fin n))
    (p : Fin n) : ∃ π' : Perm (Fin (n + 1)),
      closure (crosses (l₁ ++ l₂) g ε * perm n π) =
        closure (crosses l₁ (swap p.castSucc (Fin.last n) ∘ Fin.castSucc ∘ g) ε *
          crosses l₂ (Fin.castSucc ∘ g) ε * perm (n + 1) π') := by
  set s := swap p.castSucc (Fin.last n) with hs
  have h := perm_mul_crosses s l₁ (s ∘ Fin.castSucc ∘ g) ε
  rw [show s ∘ s ∘ Fin.castSucc ∘ g = Fin.castSucc ∘ g from funext fun r => swap_apply_self _ _ _]
    at h
  refine ⟨Perm.viaEmbedding π Fin.castSuccEmb * s, ?_⟩
  rw [crosses_append, mul_assoc, closure_mul_comm, ← closure_lift_mul_swap _ p, map_mul, map_mul,
    lift_crosses, lift_crosses, lift_perm (Perm.viaEmbedding_apply π Fin.castSuccEmb),
    mul_assoc _ _ (perm _ _), ← h, ← mul_assoc _ (perm _ s), closure_mul_comm, map_mul]
  simp only [mul_assoc]

/-- Every virtual braid is a sequence of crossings followed by a permutation. -/
theorem exists_eq_crosses_mul_perm (a : WordMonoid n) :
    ∃ (k : ℕ) (g : Fin k × Bool → Fin n) (ε : Fin k → Bool) (π : Perm (Fin n)),
      (∀ c, g (c, false) ≠ g (c, true)) ∧ a = crosses (List.finRange k) g ε * perm n π := by
  obtain ⟨u, rfl⟩ := PresentedMonoid.surjective_mk a
  induction u using FreeMonoid.inductionOn' with
  | one => exact ⟨0, fun r => r.1.elim0, fun c => c.elim0, 1, fun c => c.elim0, by simp [crosses]⟩
  | of_mul a u ih =>
    obtain ⟨i, x⟩ := a
    obtain ⟨k, g, ε, π, hg, h⟩ := ih
    cases x with
    | none =>
      refine ⟨k, adjSwap n i ∘ g, ε, adjSwap n i * π,
        fun c => (adjSwap n i).injective.ne (hg c), ?_⟩
      rw [map_mul, h, map_mul, ← mul_assoc, ← mul_assoc, ← perm_mul_crosses, perm_adjSwap_eq]
      rfl
    | some b =>
      refine ⟨k + 1, fun r => Fin.cases (if r.2 then ⟨i.val + 1, by omega⟩ else ⟨i.val, by omega⟩)
        (fun c => g (c, r.2)) r.1, Fin.cases b ε, π, fun c => ?_, ?_⟩
      · induction c using Fin.cases with
        | zero => simp [Fin.ext_iff]
        | succ c => exact hg c
      · have hc := cross_apply 1 i b
        rw [map_one, inv_one, map_one, one_mul, mul_one] at hc
        rw [List.finRange_succ, crosses, List.map_cons, List.prod_cons, List.map_map, map_mul, h,
          ← mul_assoc]
        exact congrArg (· * _ * _) hc.symm

/-- The crossings get strands of their own, one after the other. -/
theorem exists_ne_of_lt {k : ℕ} {g : Fin k × Bool → Fin n} (hg : ∀ c, g (c, false) ≠ g (c, true))
    (ε : Fin k → Bool) (π : Perm (Fin n)) (t : ℕ) (ht : t ≤ 2 * k) :
    ∃ (m : ℕ) (g' : Fin k × Bool → Fin m) (π' : Perm (Fin m)), (∀ c, g' (c, false) ≠ g' (c, true)) ∧
      (∀ r r', r ≠ r' → 2 * r.1.val + r.2.toNat < t → g' r ≠ g' r') ∧
      closure (crosses (List.finRange k) g ε * perm n π) =
        closure (crosses (List.finRange k) g' ε * perm m π') := by
  induction t with
  | zero => exact ⟨n, g, π, hg, fun _ _ _ h => absurd h (Nat.not_lt_zero _), rfl⟩
  | succ t ih =>
    obtain ⟨m, g', π', hg', hlt, h⟩ := ih (by omega)
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin k × Bool, 2 * r₀.1.val + r₀.2.toNat = t := by
      rcases Nat.even_or_odd' t with ⟨c, rfl | rfl⟩
      · exact ⟨(⟨c, by omega⟩, false), rfl⟩
      · exact ⟨(⟨c, by omega⟩, true), rfl⟩
    have hidx : ∀ r : Fin k × Bool, 2 * r.1.val + r.2.toNat = t → r = r₀ := fun r hr => by
      have h1 := r.2.toNat_lt
      have h2 := r₀.2.toNat_lt
      have h3 : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide
      exact Prod.ext (Fin.ext (by omega)) (h3 _ _ (by omega))
    set g'' : Fin k × Bool → Fin (m + 1) := fun r => if r = r₀ then Fin.last m else (g' r).castSucc
      with hg''
    have hne : ∀ r r', r ≠ r' → (r = r₀ ∨ r' = r₀ ∨ g' r ≠ g' r') → g'' r ≠ g'' r' := by
      intro r r' hr h
      by_cases h₁ : r = r₀
      · have h₂ : r' ≠ r₀ := fun h₂ => hr (h₁.trans h₂.symm)
        simp only [hg'', if_pos h₁, if_neg h₂]
        exact (Fin.castSucc_ne_last _).symm
      · by_cases h₂ : r' = r₀
        · simp only [hg'', if_neg h₁, if_pos h₂]
          exact Fin.castSucc_ne_last _
        · simp only [hg'', if_neg h₁, if_neg h₂]
          exact (Fin.castSucc_injective m).ne ((h.resolve_left h₁).resolve_left h₂)
    obtain ⟨π'', h'⟩ := closure_append ((List.finRange k).take (r₀.1.val + 1))
      ((List.finRange k).drop (r₀.1.val + 1)) g' ε π' (g' r₀)
    refine ⟨m + 1, g'', π'', fun c => hne _ _ (by simp) (.inr (.inr (hg' c))),
      fun r r' hr hrt => ?_, ?_⟩
    · by_cases h : r = r₀
      · exact hne _ _ hr (.inl h)
      · refine hne _ _ hr (.inr (.inr (hlt r r' hr ?_)))
        have := mt (hidx r) h
        omega
    · have h₁ : ∀ c ∈ (List.finRange k).take (r₀.1.val + 1), ∀ b,
          swap (g' r₀).castSucc (Fin.last m) (g' (c, b)).castSucc = g'' (c, b) := by
        intro c hc b
        have hc' : c.val ≤ r₀.1.val := by
          obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hc
          simp
          omega
        by_cases hr : (c, b) = r₀
        · rw [hr, swap_apply_left]
          exact (if_pos rfl).symm
        · simp only [hg'', if_neg hr]
          refine swap_apply_of_ne_of_ne ((Fin.castSucc_injective m).ne ?_) (Fin.castSucc_ne_last _)
          rcases hc'.lt_or_eq with h | h
          · refine hlt _ _ hr ?_
            have := b.toNat_lt
            simp only
            omega
          · obtain rfl : c = r₀.1 := Fin.ext h
            have hb : ∀ b b' : Bool, b ≠ b' → g' (r₀.1, b) ≠ g' (r₀.1, b') := fun b b' h => by
              cases b <;> cases b'
              exacts [absurd rfl h, hg' _, (hg' _).symm, absurd rfl h]
            exact hb _ _ fun hb => hr (Prod.ext rfl hb)
      have h₂ : ∀ c ∈ (List.finRange k).drop (r₀.1.val + 1), ∀ b,
          (g' (c, b)).castSucc = g'' (c, b) := by
        intro c hc b
        obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hc
        refine (if_neg fun h => ?_).symm
        have := congrArg (fun r : Fin k × Bool => r.1.val) h
        simp at this
        omega
      rw [List.take_append_drop] at h'
      rw [h, h', crosses_congr ε h₁, crosses_congr (g := Fin.castSucc ∘ g') ε h₂, ← crosses_append,
        List.take_append_drop]

/-- A permutation that keeps the last position permutes the others. -/
theorem exists_castSucc_eq {t : Perm (Fin (n + 1))} (ht : t (Fin.last n) = Fin.last n) :
    ∃ s : Perm (Fin n), ∀ p : Fin n, t p.castSucc = (s p).castSucc := by
  have h : ∀ p : Fin n, t p.castSucc ≠ Fin.last n := fun p h =>
    Fin.castSucc_ne_last p (t.injective (h.trans ht.symm))
  have hinj : Function.Injective fun p => (t p.castSucc).castPred (h p) := fun p q hpq =>
    Fin.castSucc_injective n (t.injective (Fin.castPred_inj.1 hpq))
  exact ⟨ofBijective _ (Finite.injective_iff_bijective.1 hinj), fun p =>
    (Fin.castSucc_castPred (t p.castSucc) (h p)).symm⟩

/-- Strands without classical crossings that move can be left out. -/
theorem exists_fixed {l : List C} {g : C × Bool → Fin n} (hg : Function.Injective g) (ε : C → Bool)
    (π : Perm (Fin n)) :
    ∃ (m : ℕ) (g' : C × Bool → Fin m) (π' : Perm (Fin m)), Function.Injective g' ∧
      (∀ p, (∀ r, g' r ≠ p) → π' p = p) ∧
      closure (crosses l g ε * perm n π) = closure (crosses l g' ε * perm m π') := by
  induction n with
  | zero => exact ⟨0, g, π, hg, fun p => p.elim0, rfl⟩
  | succ n ih =>
    by_cases hfix : ∀ p, (∀ r, g r ≠ p) → π p = p
    · exact ⟨n + 1, g, π, hg, hfix, rfl⟩
    push Not at hfix
    obtain ⟨p, hp, hπ⟩ := hfix
    rw [← closure_conj (swap p (Fin.last n))]
    set s := swap p (Fin.last n) with hs
    have hlast : ∀ r, s (g r) ≠ Fin.last n := fun r h => hp r (by
      rw [← s.injective.eq_iff, h, hs, swap_apply_left])
    obtain ⟨g₁, hg₁⟩ : ∃ g₁ : C × Bool → Fin n, s ∘ g = Fin.castSucc ∘ g₁ :=
      ⟨fun r => (s (g r)).castPred (hlast r), funext fun r => (Fin.castSucc_castPred _ _).symm⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ, s * π * s⁻¹ = ρ := ⟨_, rfl⟩
    rw [hρ, hg₁]
    have hρ' : ρ (Fin.last n) ≠ Fin.last n := by
      have h₁ : s⁻¹ (Fin.last n) = p := by rw [Perm.inv_eq_iff_eq, hs, swap_apply_left]
      rw [← hρ, Perm.mul_apply, Perm.mul_apply, h₁, Ne, ← Perm.eq_inv_iff_eq, h₁]
      exact hπ
    obtain ⟨a, ha⟩ : ∃ a : Fin n, ρ a.castSucc = Fin.last n := by
      have h : ρ⁻¹ (Fin.last n) ≠ Fin.last n := fun h => hρ' (Perm.inv_eq_iff_eq.1 h).symm
      refine ⟨(ρ⁻¹ (Fin.last n)).castPred h, ?_⟩
      rw [Fin.castSucc_castPred, ← Perm.eq_inv_iff_eq]
    obtain ⟨π₁, hπ₁⟩ := exists_castSucc_eq (t := ρ * swap a.castSucc (Fin.last n)) (by
      rw [Perm.mul_apply, swap_apply_right, ha])
    obtain ⟨m, g', π', h₁, h₂, h₃⟩ := ih (g := g₁) (fun r r' h => hg (s.injective (by
      have := congrArg Fin.castSucc h
      exact (congrFun hg₁ r).trans (this.trans (congrFun hg₁ r').symm)))) π₁
    refine ⟨m, g', π', h₁, h₂, .trans ?_ h₃⟩
    rw [← closure_lift_mul_swap _ a, map_mul, lift_crosses, lift_perm hπ₁, mul_assoc, ← map_mul,
      mul_assoc, swap_mul_self, mul_one]

/-- **The normal form.**  Up to isotopies and virtual moves a virtual link diagram is a closed braid
of classical crossings, no two of which share a strand, followed by a permutation of their strands
by virtual crossings. -/
theorem exists_normal (X : OrientedDiagram) :
    ∃ (k n : ℕ) (g : Fin k × Bool → Fin n) (ε : Fin k → Bool) (π : Perm (Fin n)),
      Function.Injective g ∧ (∀ p, (∀ r, g r ≠ p) → π p = p) ∧
        (Quot.mk _ X : DetourClass) = closure (crosses (List.finRange k) g ε * perm n π) := by
  obtain ⟨n, u, hu⟩ := exists_detourEquivalent_closure X
  obtain ⟨k, g, ε, π, hg, h⟩ :=
    exists_eq_crosses_mul_perm (PresentedMonoid.mk (LetterRel n) (FreeMonoid.ofList u))
  obtain ⟨m, g₁, π₁, -, hne, h₁⟩ := exists_ne_of_lt hg ε π (2 * k) le_rfl
  have hinj : Function.Injective g₁ := fun r r' hr => by
    by_contra hne'
    refine hne r r' hne' ?_ hr
    have := r.2.toNat_lt
    omega
  obtain ⟨m', g₂, π₂, hg₂, hfix, h₂⟩ := exists_fixed (l := List.finRange k) hinj ε π₁
  exact ⟨k, m', g₂, ε, π₂, hg₂, hfix, (mk_eq_mk_iff.2 hu).trans
    (((closure_mk u).symm.trans (congrArg closure h)).trans (h₁.trans h₂))⟩

end Virtual.WordMonoid
