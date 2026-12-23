/-
Removing neighbouring crossings of a signed Gauss code.
-/
import Canon.Lemmas.Virtual.Arrow.ClassicalCode

/-!
# Removing neighbouring crossings

Two crossings of a signed Gauss code are neighbours when the passages of either strand of one follow
those of the other or come before them.  When one of two neighbours of the same sign is removed, it
does not matter which one, up to the names of the crossings.  So of two bigons in a row between the
same two strands either one may be removed.

## Main results

* `Reidemeister.GaussCode.Embeds.exists_eq_map`: codes read on the same crossings are renamings of
  each other.
* `Reidemeister.GaussCode.Embeds.kill_swap`: removing one of two neighbours or the other one.
* `Reidemeister.GaussCode.Embeds.kill_bigon`: removing one of two neighbouring bigons or the other
  one.
-/

namespace Reidemeister

variable {α : Type*} [DecidableEq α]

/-- Taking the other one of two neighbours out of a permutation exchanges them. -/
theorem skipPoint_swap_apply {σ : Equiv.Perm α} {a b : α} (h : σ a = b ∨ σ b = a) (r : α) :
    skipPoint σ b (Equiv.swap a b r) = Equiv.swap a b (skipPoint σ a r) := by
  simp only [skipPoint, Equiv.Perm.mul_apply, ← σ.injective.swap_apply]
  rcases h with h | h
  · rw [h, Equiv.swap_apply_self, Equiv.swap_apply_self]
  · rw [h, Equiv.swap_comm b a, Equiv.swap_comm (σ a) a]

namespace GaussCode

variable {C C₀ C₁ : Type*}

/-- Embeddings of codes compose. -/
theorem Embeds.trans {A : GaussCode C₀} {B : GaussCode C₁} {K : GaussCode C} {g : C₀ → C₁}
    {h : C₁ → C} (hA : A.Embeds B g) (hB : B.Embeds K h) : A.Embeds K (h ∘ g) :=
  ⟨hB.1.comp hA.1, fun p => (hB.2.1 (g p.1, p.2)).trans (by rw [hA.2.1]; rfl),
    fun c => (hB.2.2.1 (g c)).trans (hA.2.2.1 c), hA.2.2.2.trans hB.2.2.2⟩

/-- Two codes read on the same crossings of a code are renamings of each other. -/
theorem Embeds.exists_eq_map {A : GaussCode C₀} {B : GaussCode C₁} {K : GaussCode C} {g : C₀ → C}
    {h : C₁ → C} (hA : A.Embeds K g) (hB : B.Embeds K h) (hr : Set.range g = Set.range h) :
    ∃ e : C₀ ≃ C₁, B = A.map e := by
  have hk : ∀ c, ∃ d, h d = g c := fun c => (hr ▸ Set.mem_range_self c : g c ∈ Set.range h)
  choose k hk using hk
  obtain rfl : h ∘ k = g := funext hk
  refine (Embeds.of_embeds hA hB).eq_map fun c => ?_
  obtain ⟨d, hd⟩ := (hr ▸ Set.mem_range_self c : h c ∈ Set.range (h ∘ k))
  exact ⟨d, hB.1 hd⟩

variable [DecidableEq C]

/-- A crossing both of whose passages are neighbours of passages of another crossing lies on no
component of its own. -/
theorem kill_loops_of_neighbour {K : GaussCode C} {a b : C} (hab : a ≠ b)
    (h : ∀ t, K.nxt (a, t) = (b, t) ∨ K.nxt (b, t) = (a, t)) : (K.kill a).loops = K.loops := by
  have hself : ∀ t, K.nxt (a, t) ≠ (a, t) := fun t ht => by
    rcases h t with h' | h'
    · exact hab (congrArg Prod.fst (ht.symm.trans h'))
    · exact hab (congrArg Prod.fst (K.nxt.injective (ht.trans h'.symm)))
  have hpair : ¬ (K.nxt (a, true) = (a, false) ∧ K.nxt (a, false) = (a, true)) := fun ht => by
    rcases h true with h' | h'
    · exact hab (congrArg Prod.fst (ht.1.symm.trans h'))
    · exact hab (congrArg Prod.fst (K.nxt.injective (ht.2.trans h'.symm)))
  rw [kill_loops, if_neg (hself false), if_neg fun h' => h'.elim (hself true) hpair]
  rfl

/-- Removing the other one of two neighbouring crossings of the same sign renames the code. -/
theorem Embeds.kill_swap {A : GaussCode C₁} {K : GaussCode C} {φ : C₁ → C} {a b : C} (hab : a ≠ b)
    (hA : A.Embeds (K.kill a) φ) (h : ∀ t, K.nxt (a, t) = (b, t) ∨ K.nxt (b, t) = (a, t))
    (hs : K.sgn a = K.sgn b) : A.Embeds (K.kill b) (Equiv.swap a b ∘ φ) := by
  set S : Bool → Equiv.Perm (C × Bool) := fun t => Equiv.swap (a, t) (b, t) with hS
  have hswap : ∀ q : C × Bool, (Equiv.swap a b q.1, q.2) = S false (S true q) := by
    rintro ⟨c, t⟩
    simp only [hS, Equiv.swap_apply_def]
    cases t <;> by_cases hca : c = a <;> by_cases hcb : c = b <;> simp [hca, hcb, hab.symm]
  have hstay : ∀ {c d : C}, K.nxt (c, true) = (d, true) →
      skipPoint K.nxt (a, false) (c, true) = (d, true) := fun h' => by
    rw [skipPoint_apply_of_ne _ (by simp [h']) (by simp), h']
  have h1 := skipPoint_swap_apply (h false)
  have h2 := skipPoint_swap_apply ((h true).imp hstay hstay)
  have h3 : ∀ r, (K.kill b).nxt (S false r) =
      S false (skipPoint (skipPoint K.nxt (a, false)) (b, true) r) := fun r => by
    have hfix : S false (b, true) = (b, true) :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    have := (skipList_map (S false).injective h1 [(b, true)]).1 r
    rwa [List.map_singleton, hfix] at this
  refine ⟨(Equiv.injective _).comp hA.1, fun p => ?_, fun c => ?_, ?_⟩
  · have hp := hA.2.1 p
    have h4 := hswap ((K.kill a).nxt (φ p.1, p.2))
    rw [hp] at h4
    refine (congrArg (K.kill b).nxt (hswap (φ p.1, p.2))).trans ((h3 _).trans ?_)
    rw [h2]
    exact (congrArg (fun q => S false (S true q)) hp).trans h4.symm
  · refine Eq.trans ?_ (hA.2.2.1 c)
    show K.sgn (Equiv.swap a b (φ c)) = K.sgn (φ c)
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hs]
    · rw [h2, hs]
    · rfl
  · rw [hA.2.2.2, kill_loops_of_neighbour hab h,
      kill_loops_of_neighbour hab.symm fun t => (h t).symm]

/-- The passage after a passage when a crossing is removed. -/
theorem kill_nxt_apply (K : GaussCode C) {q : C} {r : C × Bool} (hr : r.1 ≠ q) :
    (K.kill q).nxt r = if (K.nxt r).1 ≠ q then K.nxt r else
      if (K.nxt (K.nxt r)).1 ≠ q then K.nxt (K.nxt r) else K.nxt (K.nxt (K.nxt r)) := by
  have hq : ∀ r : C × Bool, r ≠ (q, false) ∧ r ≠ (q, true) ↔ r.1 ≠ q := by
    rintro ⟨c, b⟩
    cases b <;> simp
  refine (skipTwo_apply K.nxt (by simp) ((hq r).2 hr).1 ((hq r).2 hr).2).trans ?_
  simp only [hq]

/-- The neighbours of a crossing `q` next to `p`, from the neighbours of `p` without `q`. -/
theorem neighbour_of_kill {K : GaussCode C} {p q u : C} (hpq : p ≠ q) (hpu : p ≠ u) (huq : u ≠ q)
    (h : ∀ t, K.nxt (p, t) = (q, t) ∧ (K.kill q).nxt (p, t) = (u, t) ∨
      K.nxt (q, t) = (p, t) ∧ (K.kill q).nxt (u, t) = (p, t)) (t : Bool) :
    K.nxt (q, t) = (u, t) ∨ K.nxt (u, t) = (q, t) := by
  have hinj : ∀ {r s : C × Bool}, K.nxt r = K.nxt s → r.1 = s.1 := fun h' =>
    congrArg Prod.fst (K.nxt.injective h')
  have hflip : ∀ {r : C × Bool}, r.1 = q → r ≠ (q, t) → r = (q, !t) := by
    rintro ⟨c, b⟩ hc hb
    obtain rfl : c = q := hc
    cases t <;> cases b <;> simp at hb ⊢
  rcases h t with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [K.kill_nxt_apply hpq, h1, if_neg (not_not.2 rfl)] at h2
    by_cases hc : (K.nxt (q, t)).1 = q
    · have hs := hflip hc fun h' => hpq (hinj (h1.trans h'.symm))
      rw [if_neg (not_not.2 hc), hs] at h2
      rcases h (!t) with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact absurd (hinj (h3.trans hs.symm)) hpq
      · exact absurd (congrArg Prod.fst (h3.symm.trans h2)) hpu
    · rw [if_pos hc] at h2
      exact Or.inl h2
  · rw [K.kill_nxt_apply huq] at h2
    by_cases hc : (K.nxt (u, t)).1 = q
    · refine Or.inr (by_contra fun hne => ?_)
      have hs := hflip hc hne
      rcases h (!t) with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact hpu (hinj (h3.trans hs.symm))
      · rw [if_neg (not_not.2 hc), hs, h3, if_pos hpq] at h2
        cases t <;> simp at h2
    · rw [if_pos hc] at h2
      exact absurd (hinj (h2.trans h1.symm)) huq

/-- Let two crossings `p`, `q` of a code stand in front of two crossings that bound a bigon, all
four next to each other on two strands.  If the code without `p` and `q` is `A`, then so is the code
without the other two. -/
theorem Embeds.kill_bigon {A : GaussCode C₁} {K : GaussCode C} {φ : C₁ → C} {x y : C₁} {p q : C}
    (hpq : p ≠ q) (hr : ∀ c, c = p ∨ c = q ↔ ∀ d, φ d ≠ c) (hA : A.Embeds ((K.kill q).kill p) φ)
    (h : ∀ t, (A.nxt (x, t) = (y, t) ∧ K.nxt (p, t) = (q, t) ∧ K.nxt (q, t) = (φ x, t)) ∨
      (A.nxt (y, t) = (x, t) ∧ K.nxt (q, t) = (p, t) ∧ K.nxt (φ x, t) = (q, t)))
    (hxy : x ≠ y) (hsp : K.sgn p = A.sgn x) (hsq : K.sgn q = A.sgn y) :
    ∃ ψ : C₁ → C, A.Embeds ((K.kill (φ x)).kill (φ y)) ψ ∧
      ∀ c, c = φ x ∨ c = φ y ↔ ∀ d, ψ d ≠ c := by
  have hp := (hr p).1 (Or.inl rfl)
  have hq := (hr q).1 (Or.inr rfl)
  have h1 : A.Embeds ((K.kill (φ x)).kill q) (Equiv.swap p (φ x) ∘ φ) := by
    rw [K.kill_comm (hq x)]
    refine hA.kill_swap (hp x).symm (fun t => ?_) (hsp.trans (hA.2.2.1 x).symm)
    rw [K.kill_nxt_apply hpq, K.kill_nxt_apply (hq x)]
    rcases h t with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
    · simp [h2, h3, hq x]
    · simp [h2, h3, hpq]
  have hyx : φ y ≠ φ x := fun e => hxy (hA.1 e).symm
  have hx : Equiv.swap p (φ x) (φ x) = p := Equiv.swap_apply_right _ _
  have hy : Equiv.swap p (φ x) (φ y) = φ y := Equiv.swap_apply_of_ne_of_ne (hp y) hyx
  refine ⟨Equiv.swap q (φ y) ∘ Equiv.swap p (φ x) ∘ φ, h1.kill_swap (hq y).symm
    (neighbour_of_kill hpq (hp y).symm (hq y) fun t => ?_) (hsq.trans (hA.2.2.1 y).symm),
    fun c => ?_⟩
  · rw [K.kill_nxt_apply (hp x).symm, K.kill_nxt_apply (hq x).symm]
    rcases h t with ⟨h1', h2, h3⟩ | ⟨h1', h2, h3⟩
    · have h4 := h1.2.1 (x, t)
      simp only [Function.comp_apply, h1', hx, hy] at h4
      simp [h2, h4, (hq x).symm]
    · have h4 := h1.2.1 (y, t)
      simp only [Function.comp_apply, h1', hx, hy] at h4
      simp [h2, h4, (hp x).symm]
  · have h3 := hr (((Equiv.swap p (φ x)).trans (Equiv.swap q (φ y))).symm c)
    simp only [ne_eq, Equiv.eq_symm_apply, Equiv.symm_apply_eq, Equiv.trans_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hpq.symm (hq x).symm,
      Equiv.swap_apply_of_ne_of_ne (hq x) hyx.symm] at h3
    exact h3

end GaussCode

end Reidemeister
