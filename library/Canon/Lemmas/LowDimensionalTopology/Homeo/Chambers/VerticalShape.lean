/-
Chamber groups with non-commuting even squares have vertical shape.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Shape
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Star
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.SmallBoundary
import Canon.Lemmas.LowDimensionalTopology.Mirror.TwoReflections

/-!
# The shape of a chamber with non-commuting even squares

The vertical data of a chamber meet the conditions of a vertical shape as soon as two elements of
parity one have squares that do not commute: over a base that is not large and carries no chain,
and over a solid torus with at most two reflections round its cone, there are at most two
reflections and the squares of the bordered group lie in one boundary subgroup or in the fibre.

## Main results

* `LowDimensionalTopology.Chambers.isVerticalShape_of_not_commute`.
-/

open NormalSurfaces.SeifertClass LowDimensionalTopology.SeifertBordered LowDimensionalTopology.Fibred

namespace LowDimensionalTopology.Chambers

/-- An element whose coset and the subgroup contain the generators gives all the cosets. -/
theorem mem_or_mem_of_generators {G : Type*} [Group G] {P : Subgroup G} (hsq : ∀ g, g * g ∈ P)
    {S : Set G} (hS : Subgroup.closure S = ⊤) {c : G}
    (h : ∀ s ∈ S, s ∈ P ∨ c⁻¹ * s ∈ P) (x : G) : x ∈ P ∨ c⁻¹ * x ∈ P := by
  have hn : ∀ y p, p ∈ P → y⁻¹ * p * y ∈ P := fun y p hp => by
    rw [show y⁻¹ * p * y = y⁻¹ * p * (y⁻¹ * p) * (p⁻¹ * (y * y)) by group]
    exact mul_mem (hsq _) (mul_mem (inv_mem hp) (hsq y))
  induction (hS ▸ Subgroup.mem_top x : x ∈ Subgroup.closure S) using
    Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => exact .inl (one_mem P)
  | mul x y _ _ hx hy =>
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact .inl (mul_mem hx hy)
    · refine .inr ?_
      rw [show c⁻¹ * (x * y) = c⁻¹ * x * c * (c⁻¹ * y) by group]
      exact mul_mem (hn c x hx) hy
    · exact .inr (by rw [← mul_assoc]; exact mul_mem hx hy)
    · refine .inl ?_
      rw [show x * y = c * c * (c⁻¹ * (c⁻¹ * x) * c) * (c⁻¹ * y) by group]
      exact mul_mem (mul_mem (hsq c) (hn c _ hx)) hy
  | inv x _ hx =>
    refine hx.imp P.inv_mem fun hx => ?_
    rw [show c⁻¹ * x⁻¹ = c⁻¹ * (c⁻¹ * x)⁻¹ * c * (c⁻¹ * c⁻¹) by group]
    exact mul_mem (hn c _ (inv_mem hx)) (hsq _)

variable {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {full : Fin n → Bool}
  {len : Fin n → ℕ}

/-- **Even squares commute over a base that is not large and carries no chain.** -/
theorem commute_sq_of_not_chained (hn : 0 < n) (hα : ∀ i, 2 ≤ α i) (hg : ε = false → 0 < g)
    (hfull : ∀ j, full j = true → len j = 1) (hL : ¬ IsLarge ε g n α)
    (hch : ∀ j, ¬ Chained full len j) {a b : VerticalGroup ε g α β full len}
    (ha : MirrorGroup.parity _ a = 1) (hb : MirrorGroup.parity _ b = 1) :
    Commute (a * a) (b * b) := by
  obtain ⟨j₀, -, hsq⟩ :=
    (isLarge_or_sq_mem (β := β) hn hα fun e => (hg e).ne').resolve_left hL
  have hH : ∀ p : Σ j, Fin (len j),
      full p.1 = true ∧ reflectionSubgroup ε g α β full len p = peripheralSubgroup p.1 :=
    fun p => by
    have hf : full p.1 = true := by
      by_contra hf
      exact hch p.1 ⟨by simpa using hf, p.2.pos⟩
    exact ⟨hf, if_pos hf⟩
  have hn2 : n ≤ 2 := by
    by_contra hn2
    exact hL (IsVerticalShape.isLarge_of_three hα hg (by omega))
  have hpair : ∀ p q : Σ j, Fin (len j), p.1 = q.1 → p = q := by
    rintro ⟨j, k⟩ ⟨_, k'⟩ rfl
    have h1 := hfull j (hH ⟨j, k⟩).1
    have hk := k.isLt
    have hk' := k'.isLt
    simp only at hk hk' h1
    rw [Fin.ext (show (k : ℕ) = k' by omega)]
  obtain rfl | rfl : n = 2 ∨ n = 1 := by omega
  · obtain ⟨rfl, rfl, rfl⟩ : ε = true ∧ g = 0 ∧ r = 0 := by
      by_contra hne
      refine hL ⟨hn, hα, hg, fun _ _ => by omega, fun he hg0 => ?_, fun _ _ e => by omega⟩
      have : r ≠ 0 := fun e => hne ⟨he, hg0, e⟩
      omega
    have htop : ∀ p, reflectionSubgroup true 0 α β full len p = ⊤ := fun p =>
      (hH p).2.trans (eq_top_iff.2 fun x _ => mem_peripheralSubgroup_of_annulus p.1 x)
    have hG : ∀ x y : BorderedGroup true 0 2 α β, Commute x y := fun x y =>
      commute_of_mem_peripheralSubgroup (j := 0)
        (mem_peripheralSubgroup_of_annulus _ _)
        (mem_peripheralSubgroup_of_annulus _ _)
    rcases isEmpty_or_nonempty (Σ j, Fin (len j)) with hι | hι
    · exact MirrorGroup.commute_sq_of_two_cosets (P := ⊤) (c := 1)
        (fun x _ y _ => hG x y) (fun _ => Subgroup.mem_top _) isEmptyElim isEmptyElim ha hb
    obtain ⟨p, q, hpq⟩ : ∃ p q : Σ j, Fin (len j), ∀ k, k = p ∨ k = q := by
      obtain ⟨p⟩ := hι
      by_cases h : ∀ k : Σ j, Fin (len j), k.1 = p.1
      · exact ⟨p, p, fun k => .inl (hpair _ _ (h k))⟩
      · obtain ⟨q, hq⟩ := not_forall.1 h
        refine ⟨p, q, fun k => ?_⟩
        by_cases hk : k.1 = p.1
        · exact .inl (hpair _ _ hk)
        · exact .inr (hpair _ _ (by omega))
    exact MirrorGroup.commute_sq_of_top hpq htop hG ha hb
  · obtain rfl : j₀ = 0 := Subsingleton.elim _ _
    have : Subsingleton (Σ j, Fin (len j)) := ⟨fun p q => hpair p q (Subsingleton.elim _ _)⟩
    have hH' : ∀ p, reflectionSubgroup ε g α β full len p = peripheralSubgroup 0 := fun p => by
      rw [(hH p).2, Subsingleton.elim p.1 0]
    obtain ⟨c, hc⟩ : ∃ c : BorderedGroup ε g 1 α β,
        ∀ x, x ∈ peripheralSubgroup 0 ∨ c⁻¹ * x ∈ peripheralSubgroup 0 := by
      have hper := periph_mem_peripheralSubgroup (ε := ε) (g := g) (α := α) (β := β) (0 : Fin 1)
      have hfib : (fibre : BorderedGroup ε g 1 α β) ∈ peripheralSubgroup (0 : Fin 1) :=
        Subgroup.subset_closure (Or.inr rfl)
      cases ε with
      | false =>
        obtain ⟨rfl, rfl⟩ : g = 1 ∧ r = 0 := by
          by_contra hne
          refine hL ⟨hn, hα, hg, fun _ hg1 => ?_, fun e => by simp at e, fun e => by simp at e⟩
          have := hg rfl
          have : r ≠ 0 := fun e => hne ⟨hg1, e⟩
          omega
        refine ⟨PresentedGroup.of (some (.inr (0, ()))),
          mem_or_mem_of_generators hsq (PresentedGroup.closure_range_of _) ?_⟩
        rintro _ ⟨_ | a, rfl⟩
        · exact .inl hfib
        rcases a with i | ⟨k, ⟨⟩⟩
        · refine .inl (Fin.addCases (fun k => k.elim0) (fun k => ?_) i)
          rw [Subsingleton.elim k 0]
          exact hper
        · refine .inr ?_
          rw [Subsingleton.elim k 0]
          simp
      | true =>
        obtain rfl : g = 0 := by
          by_contra hne
          exact hL ⟨hn, hα, hg, fun e => by simp at e, fun _ e => absurd e hne,
            fun _ e => absurd e hne⟩
        rcases (by omega : r ≤ 1 ∨ 2 ≤ r) with hr | hr
        · exact ⟨1, fun x => .inl (peripheralSubgroup_eq_top_of_disc hr 0 ▸ Subgroup.mem_top x)⟩
        obtain rfl : r = 2 := by
          by_contra hne
          exact hL ⟨hn, hα, hg, fun e => by simp at e, fun _ _ => by omega,
            fun _ _ _ e => absurd e hne⟩
        set x : Fin 2 → BorderedGroup true 0 1 α β := fun i =>
          PresentedGroup.of (some (cone (Fin.castAdd 1 i))) with hx
        have hrel : x 0 * x 1 * periph 0 = 1 := by
          simpa [baseWord, surfaceWord, List.finRange, periph, hx, mul_assoc] using
            lift_baseWord_eq_one (ε := true) (g := 0) (n := 1) (α := α) (β := β)
        refine ⟨x 0, mem_or_mem_of_generators hsq (PresentedGroup.closure_range_of _) ?_⟩
        rintro _ ⟨_ | a, rfl⟩
        · exact .inl hfib
        rcases a with i | ⟨k, _⟩
        swap
        · exact k.elim0
        refine Fin.addCases (fun k => .inr ?_) (fun k => .inl ?_) i
        · match k with
          | 0 => simp [hx]
          | 1 =>
            show (x 0)⁻¹ * x 1 ∈ _
            rw [show (x 0)⁻¹ * x 1 = (x 0 * x 0)⁻¹ * (x 0 * x 1) by group,
              eq_inv_of_mul_eq_one_left hrel]
            exact mul_mem (inv_mem (hsq _)) (inv_mem hper)
        · rw [Subsingleton.elim k 0]
          exact hper
    exact MirrorGroup.commute_sq_of_two_cosets
      (fun x hx y hy => commute_of_mem_peripheralSubgroup hx hy) hsq
      (fun p => (hH' p).ge) (fun p x => (hH' p).symm ▸ hc x) ha hb

/-- **Even squares commute over a solid torus with at most two reflections round its cone.** -/
theorem commute_sq_of_solid {α : Fin r → ℕ} {β : Fin r → ℤ} {full : Fin 1 → Bool}
    {len : Fin 1 → ℕ} (hr : r ≤ 1) (hα : ∀ i, 2 ≤ α i)
    (hlt : (∏ i, α i) * len 0 < 3) {a b : VerticalGroup true 0 α β full len}
    (ha : MirrorGroup.parity _ a = 1) (hb : MirrorGroup.parity _ b = 1) :
    Commute (a * a) (b * b) := by
  have hG : ∀ x y : BorderedGroup true 0 1 α β, Commute x y := fun x y =>
    commute_of_mem_peripheralSubgroup (j := 0)
      (by rw [peripheralSubgroup_eq_top_of_disc hr]; trivial)
      (by rw [peripheralSubgroup_eq_top_of_disc hr]; trivial)
  rcases Nat.eq_zero_or_pos (len 0) with h0 | hpos
  · have : IsEmpty (Σ j, Fin (len j)) :=
      ⟨fun p => (Fin.cast (by rw [Subsingleton.elim p.1 0, h0]) p.2 : Fin 0).elim0⟩
    exact MirrorGroup.commute_sq_of_two_cosets (P := ⊤) (c := 1) (fun x _ y _ => hG x y)
      (fun _ => Subgroup.mem_top _) isEmptyElim isEmptyElim ha hb
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · have hfib : (Subgroup.zpowers fibre : Subgroup (BorderedGroup true 0 1 α β)) = ⊤ := by
      have hper : (periph 0 : BorderedGroup true 0 1 α β) = 1 := by
        simpa [baseWord, surfaceWord, List.finRange, periph] using
          lift_baseWord_eq_one (ε := true) (g := 0) (n := 1) (α := α) (β := β)
      rw [← peripheralSubgroup_eq_top_of_disc (β := β) hr 0, peripheralSubgroup, hper,
        Subgroup.closure_insert_one, Subgroup.zpowers_eq_closure]
    refine MirrorGroup.commute_sq_of_top (i := ⟨0, ⟨0, hpos⟩⟩)
      (j := ⟨0, ⟨len 0 - 1, by omega⟩⟩) (fun p => ?_) (fun p => ?_) hG ha hb
    · obtain ⟨j, k⟩ := p
      obtain rfl := Subsingleton.elim j 0
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hlt
      rcases (by omega : (k : ℕ) = 0 ∨ (k : ℕ) = len 0 - 1) with e | e
      exacts [.inl (by rw [Fin.ext (show (k : ℕ) = (⟨0, hpos⟩ : Fin (len 0)) from e)]),
        .inr (by rw [Fin.ext (show (k : ℕ) = (⟨len 0 - 1, by omega⟩ : Fin (len 0)) from e)])]
    · unfold reflectionSubgroup
      split
      exacts [peripheralSubgroup_eq_top_of_disc hr _, hfib]
  · simp only [Fin.prod_univ_one] at hlt
    obtain ⟨hl, hα2⟩ : len 0 = 1 ∧ α 0 = 2 := by
      have := hα 0
      constructor <;> nlinarith
    have : Subsingleton (Σ j, Fin (len j)) := ⟨by
      rintro ⟨j, k⟩ ⟨j', k'⟩
      obtain rfl := Subsingleton.elim j 0
      obtain rfl := Subsingleton.elim j' 0
      rw [Fin.ext (show (k : ℕ) = k' by omega)]⟩
    set x : BorderedGroup true 0 1 α β :=
      PresentedGroup.of (some (cone (Fin.castAdd 1 (0 : Fin 1)))) with hx
    have hxx : x * x ∈ Subgroup.zpowers (fibre : BorderedGroup true 0 1 α β) := by
      have hpow := cone_pow_eq (ε := true) (g := 0) (n := 1) (α := α) (β := β) 0
      rw [hα2, sq] at hpow
      rw [show x * x = fibre ^ (-β 0) by
        simpa [hx, liftWord, coneGen, PresentedGroup.of] using hpow]
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
    have hrel : x * periph 0 = 1 := by
      simpa [baseWord, surfaceWord, List.finRange, periph, hx] using
        lift_baseWord_eq_one (ε := true) (g := 0) (n := 1) (α := α) (β := β)
    have hsq : ∀ y, y * y ∈ Subgroup.zpowers (fibre : BorderedGroup true 0 1 α β) := fun y => by
      obtain ⟨p, q, rfl⟩ := mem_peripheralSubgroup.1
        (peripheralSubgroup_eq_top_of_disc (β := β) hr 0 ▸ Subgroup.mem_top y)
      rw [eq_inv_of_mul_eq_one_right hrel, show x⁻¹ ^ p * fibre ^ q * (x⁻¹ ^ p * fibre ^ q) =
          (x * x) ^ (-p) * fibre ^ (q + q) by
        rw [((hG x⁻¹ fibre).zpow_zpow p q).symm.mul_mul_mul_comm, ← zpow_add,
          (Commute.refl x).mul_zpow, inv_zpow', ← zpow_add, ← zpow_add, neg_add]]
      exact mul_mem (zpow_mem hxx _) (zpow_mem (Subgroup.mem_zpowers _) _)
    have hc : ∀ y, y ∈ Subgroup.zpowers (fibre : BorderedGroup true 0 1 α β) ∨
        x⁻¹ * y ∈ Subgroup.zpowers (fibre : BorderedGroup true 0 1 α β) :=
      mem_or_mem_of_generators hsq (PresentedGroup.closure_range_of _) (by
        rintro _ ⟨_ | a, rfl⟩
        · exact .inl (Subgroup.mem_zpowers _)
        rcases a with i | ⟨k, _⟩
        swap
        · exact k.elim0
        refine Fin.addCases (fun k => .inr ?_) (fun k => .inr ?_) i
        · rw [Subsingleton.elim k 0, ← hx, inv_mul_cancel]
          exact one_mem _
        · rw [Subsingleton.elim k 0, show PresentedGroup.of (some (cone (Fin.natAdd 1 0))) =
            (periph 0 : BorderedGroup true 0 1 α β) from rfl, eq_inv_of_mul_eq_one_right hrel,
            ← mul_inv_rev]
          exact inv_mem hxx)
    refine MirrorGroup.commute_sq_of_two_cosets (fun u _ v _ => hG u v) hsq (fun p => ?_)
      (c := x) (fun p y => ?_) ha hb
    · rw [Subgroup.zpowers_le]
      exact fibre_mem_reflectionSubgroup p
    · unfold reflectionSubgroup
      split
      exacts [.inl (peripheralSubgroup_eq_top_of_disc hr _ ▸ Subgroup.mem_top y), hc y]

/-- **Non-commuting even squares give a vertical shape.** -/
theorem isVerticalShape_of_not_commute {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}
    {full : Fin n → Bool} {len : Fin n → ℕ} (hn : 0 < n) (hα : ∀ i, 2 ≤ α i)
    (hco : ∀ i, IsCoprime (α i : ℤ) (β i)) (hg : ε = false → 0 < g)
    (hfull : ∀ j, full j = true → len j = 1)
    (hsq : ∃ a b : VerticalGroup ε g α β full len, MirrorGroup.parity _ a = 1 ∧
      MirrorGroup.parity _ b = 1 ∧ ¬ Commute (a * a) (b * b)) :
    IsVerticalShape ε g α β full len := by
  obtain ⟨a, b, ha, hb, hab⟩ := hsq
  refine ⟨hn, hα, hco, hg, hfull, ?_, fun he hg0 hn1 hr j => ?_⟩
  · by_contra! h
    exact hab (commute_sq_of_not_chained hn hα hg hfull h.1 h.2 ha hb)
  · subst he hg0 hn1
    by_contra! hlt
    rw [Subsingleton.elim j 0] at hlt
    exact hab (commute_sq_of_solid hr hα hlt ha hb)

end LowDimensionalTopology.Chambers
