/-
The chain of corners at a boundary cusp of a family of translates of finitely many triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.FanSequence

/-!
# The chain of corners at a boundary cusp

Let the triangles of a family of ideal triangles be the translates `(g, f)` of finitely many
triangles `f` by the elements of a group, the translations respecting the labels of the sides, as
for the universal cover of a surface with an ideal triangulation, and let the vertices of the
triangles be named by cusps, compatibly with the gluing.

At a cusp `v` with a corner that is followed by no corner, or follows no corner, the corners do
not go around the cusp for ever: they form a finite chain `s 0, …, s (n - 1)`, each corner
followed by the next one, the first one following no corner and the last one followed by no
corner; and the corners of the chain lie over pairwise different corners of the finitely many
triangles.  This is the shape of the universal cover near a cusp over a puncture on the boundary
of the surface.

## Main statements

* `Surface.IdealRealization.exists_chain_of_forall_not`: a relation with unique predecessors,
  over a finite set to which predecessors lift, has a maximal chain from every element without
  a predecessor, and the chain is injective over the finite set.
* `Surface.IdealRealization.exists_cornerNext_chain`: the chain of the corners at a boundary
  cusp.
-/

open Set

namespace Surface

namespace IdealRealization

/-- **Maximal chains from an element without predecessor.**  Let `R` be a relation on `Q` in
which an element has at most one predecessor, and `π` a map from `Q` to a finite type such that
the predecessors lift: if `p` precedes `q` and `q'` lies over the same point as `q`, then some
`p'` over the same point as `p` precedes `q'`.  Then from every element `p₀` without predecessor
starts a finite chain `s 0 = p₀, s 1, …, s m`, each term preceding the next one, whose last term
has no successor; the terms of the chain lie over pairwise different points. -/
theorem exists_chain_of_forall_not {Q B : Type*} [Finite B] {R : Q → Q → Prop} (π : Q → B)
    (hleft : ∀ p p' q, R p q → R p' q → p = p')
    (hlift : ∀ p q q', R p q → π q' = π q → ∃ p', R p' q' ∧ π p' = π p)
    {p₀ : Q} (h₀ : ∀ q, ¬ R q p₀) :
    ∃ (m : ℕ) (s : ℕ → Q), s 0 = p₀ ∧ (∀ i, i < m → R (s i) (s (i + 1))) ∧
      (∀ q, ¬ R (s m) q) ∧ ∀ i j, i ≤ m → j ≤ m → π (s i) = π (s j) → i = j := by
  -- the terms of a chain from `p₀` lie over different points
  have hinj : ∀ (m : ℕ) (s : ℕ → Q), s 0 = p₀ → (∀ i, i < m → R (s i) (s (i + 1))) →
      ∀ i j, i < j → j ≤ m → π (s i) ≠ π (s j) := by
    intro m s hs0 hstep i
    induction i with
    | zero =>
      intro j hj hjm e
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨p', hp', -⟩ := hlift _ _ _ (hstep j (by omega)) e
      rw [hs0] at hp'
      exact h₀ p' hp'
    | succ i ih =>
      intro j hj hjm e
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨p', hp', e'⟩ := hlift _ _ _ (hstep j (by omega)) e
      obtain rfl := hleft _ _ _ hp' (hstep i (by omega))
      exact ih j (by omega) (by omega) e'
  -- hence the chains from `p₀` have bounded length
  have hbound : ∀ (m : ℕ) (s : ℕ → Q), s 0 = p₀ → (∀ i, i < m → R (s i) (s (i + 1))) →
      m < Nat.card B := by
    intro m s hs0 hstep
    have hinj' : Function.Injective fun i : Fin (m + 1) => π (s i) := by
      intro i j e
      rcases lt_trichotomy (i : ℕ) j with h | h | h
      · exact absurd e (hinj m s hs0 hstep i j h (by omega))
      · exact Fin.ext h
      · exact absurd e.symm (hinj m s hs0 hstep j i h (by omega))
    have := Nat.card_le_card_of_injective _ hinj'
    rw [Nat.card_fin] at this
    omega
  -- a chain that cannot be made longer
  obtain ⟨m, s, hs0, hstep, hmax⟩ : ∃ (m : ℕ) (s : ℕ → Q), s 0 = p₀ ∧
      (∀ i, i < m → R (s i) (s (i + 1))) ∧
      ¬ ∃ s' : ℕ → Q, s' 0 = p₀ ∧ ∀ i, i < m + 1 → R (s' i) (s' (i + 1)) := by
    by_contra hcon
    have hall : ∀ m : ℕ, ∃ s : ℕ → Q, s 0 = p₀ ∧ ∀ i, i < m → R (s i) (s (i + 1)) := by
      intro m
      induction m with
      | zero => exact ⟨fun _ => p₀, rfl, fun i hi => absurd hi (by omega)⟩
      | succ m ih =>
        obtain ⟨s, hs0, hstep⟩ := ih
        by_contra hm
        exact hcon ⟨m, s, hs0, hstep, hm⟩
    obtain ⟨s, hs0, hstep⟩ := hall (Nat.card B)
    exact absurd (hbound _ s hs0 hstep) (lt_irrefl _)
  refine ⟨m, s, hs0, hstep, fun q hq => hmax ⟨fun i => if i ≤ m then s i else q, ?_, ?_⟩, ?_⟩
  · simp [hs0]
  · intro i hi
    show R (if i ≤ m then s i else q) (if i + 1 ≤ m then s (i + 1) else q)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · rw [if_pos h.le, if_pos (by omega : i + 1 ≤ m)]
      exact hstep i h
    · rw [if_pos le_rfl, if_neg (by omega)]
      exact hq
  · intro i j hi hj e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (hinj m s hs0 hstep i j h hj)
    · exact h
    · exact absurd e.symm (hinj m s hs0 hstep j i h hi)

variable {G F₀ E C : Type*} [Group G] {side' : G × F₀ → Fin 3 → E}
  {vert : G × F₀ → Fin 3 → C}

/-- **The corners at a boundary cusp form a finite chain.**  Let the triangles be the translates
`(g, f)` of finitely many triangles `f` by the elements of a group, the translations respecting
the labels of the sides, and let `v` be a cusp with a corner that is followed by no corner or
follows no corner, any two corners at `v` being joined by a chain of adjacent corners.  Then the
corners at `v` are the terms `s 0, …, s (n - 1)` of a sequence in which each of these terms is
followed by the next one, `s 0` follows no corner and `s (n - 1)` is followed by no corner; and
two different terms are never the same corner of translates of the same triangle. -/
theorem exists_cornerNext_chain [Finite F₀] (hs : SideLeTwo side')
    (hV : IsVertexLabelling side' vert)
    (hmul : ∀ (g : G) (p q : G × F₀) (k l : Fin 3), side' p k = side' q l →
      side' (g * p.1, p.2) k = side' (g * q.1, q.2) l)
    {v : C}
    (hbd : ∃ p : (G × F₀) × Fin 3, vert p.1 p.2 = v ∧
      ((∀ q, ¬ CornerNext side' p q) ∨ ∀ q, ¬ CornerNext side' q p))
    (hfan : ∀ p q : (G × F₀) × Fin 3, vert p.1 p.2 = v → vert q.1 q.2 = v →
      Relation.ReflTransGen (FanAdj side') p q) :
    ∃ (n : ℕ) (s : ℤ → (G × F₀) × Fin 3), 0 < n ∧
      (∀ i : ℤ, 0 ≤ i → i + 1 < n → CornerNext side' (s i) (s (i + 1))) ∧
      (∀ q, ¬ CornerNext side' q (s 0)) ∧ (∀ q, ¬ CornerNext side' (s (n - 1)) q) ∧
      (∀ i : ℤ, 0 ≤ i → i < n → vert (s i).1 (s i).2 = v) ∧
      (∀ q : (G × F₀) × Fin 3, vert q.1 q.2 = v → ∃ i : ℤ, 0 ≤ i ∧ i < n ∧ s i = q) ∧
      ∀ i j : ℤ, 0 ≤ i → i < n → 0 ≤ j → j < n → (s i).1.2 = (s j).1.2 → (s i).2 = (s j).2 →
        i = j := by
  -- the corner of the finitely many triangles under a corner
  let π : (G × F₀) × Fin 3 → F₀ × Fin 3 := fun p => (p.1.2, p.2)
  -- two corners over the same corner differ by a translation
  have htr : ∀ q q' : (G × F₀) × Fin 3, π q' = π q →
      q' = translateCorner (q'.1.1 * (q.1.1)⁻¹) q := by
    intro q q' e
    have e1 : q'.1.2 = q.1.2 := (Prod.mk.inj e).1
    have e2 : q'.2 = q.2 := (Prod.mk.inj e).2
    refine Prod.ext (Prod.ext ?_ e1) e2
    simp [translateCorner]
  have hπ : ∀ (g : G) (p : (G × F₀) × Fin 3), π (translateCorner g p) = π p := fun g p => rfl
  -- a corner at `v` that follows no corner
  obtain ⟨p₀, hp₀, hfirst⟩ : ∃ p₀ : (G × F₀) × Fin 3, vert p₀.1 p₀.2 = v ∧
      ∀ q, ¬ CornerNext side' q p₀ := by
    obtain ⟨p, hp, h | h⟩ := hbd
    · -- go back from a corner that is followed by no corner
      obtain ⟨m, s, hs0, hstep, hlast, -⟩ :=
        exists_chain_of_forall_not (R := fun p q => CornerNext side' q p) π
          (fun p p' q h1 h2 => h1.eq_right hs h2)
          (fun p q q' h1 e => ⟨translateCorner (q'.1.1 * (q.1.1)⁻¹) p, by
            have := h1.translate hmul (q'.1.1 * (q.1.1)⁻¹)
            rwa [← htr q q' e] at this, hπ _ _⟩)
          (p₀ := p) h
      have hvert : ∀ i, i ≤ m → vert (s i).1 (s i).2 = v := by
        intro i
        induction i with
        | zero => intro _; rw [hs0]; exact hp
        | succ i ih =>
          intro hi
          rw [(hstep i (by omega)).vert_eq hV]
          exact ih (by omega)
      exact ⟨s m, hvert m le_rfl, hlast⟩
    · exact ⟨p, hp, h⟩
  -- the chain from that corner
  obtain ⟨m, s, hs0, hstep, hlast, hinj⟩ :=
    exists_chain_of_forall_not (R := CornerNext side') π
      (fun p p' q h1 h2 => h1.eq_left hs h2)
      (fun p q q' h1 e => ⟨translateCorner (q'.1.1 * (q.1.1)⁻¹) p, by
        have := h1.translate hmul (q'.1.1 * (q.1.1)⁻¹)
        rwa [← htr q q' e] at this, hπ _ _⟩)
      (p₀ := p₀) hfirst
  have hvert : ∀ i, i ≤ m → vert (s i).1 (s i).2 = v := by
    intro i
    induction i with
    | zero => intro _; rw [hs0]; exact hp₀
    | succ i ih =>
      intro hi
      rw [← (hstep i (by omega)).vert_eq hV]
      exact ih (by omega)
  have hall : ∀ q : (G × F₀) × Fin 3, vert q.1 q.2 = v → ∃ i, i ≤ m ∧ s i = q := by
    intro q hq
    have key : ∀ q, Relation.ReflTransGen (FanAdj side') p₀ q → ∃ i, i ≤ m ∧ s i = q := by
      intro q hq
      induction hq with
      | refl => exact ⟨0, Nat.zero_le _, hs0⟩
      | tail _ hbc ih =>
        obtain ⟨i, hi, rfl⟩ := ih
        rcases fanAdj_iff.1 hbc with h' | h'
        · -- the corner before `s i`
          rcases Nat.eq_zero_or_pos i with rfl | hpos
          · rw [hs0] at h'
            exact absurd h' (hfirst _)
          · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            exact ⟨i, by omega, (hstep i (by omega)).eq_left hs h'⟩
        · -- the corner after `s i`
          rcases Nat.lt_or_ge i m with hlt | hge
          · exact ⟨i + 1, by omega, (hstep i hlt).eq_right hs h'⟩
          · obtain rfl : i = m := by omega
            exact absurd h' (hlast _)
    exact key q (hfan p₀ q hp₀ hq)
  refine ⟨m + 1, fun i => s i.toNat, Nat.succ_pos m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi hi1
    lift i to ℕ using hi
    have hlt : i < m := by
      push_cast at hi1
      omega
    have e : ((i : ℤ) + 1).toNat = i + 1 := by omega
    simp only [Int.toNat_natCast, e]
    exact hstep i hlt
  · simpa [hs0] using hfirst
  · have e : (((m + 1 : ℕ) : ℤ) - 1).toNat = m := by
      push_cast
      omega
    simp only [e]
    exact hlast
  · intro i hi hi1
    lift i to ℕ using hi
    simp only [Int.toNat_natCast]
    exact hvert i (by push_cast at hi1; omega)
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := hall q hq
    exact ⟨i, Int.natCast_nonneg i, by push_cast; omega, by simp⟩
  · intro i j hi hi1 hj hj1 e1 e2
    lift i to ℕ using hi
    lift j to ℕ using hj
    simp only [Int.toNat_natCast] at e1 e2
    have := hinj i j (by push_cast at hi1; omega) (by push_cast at hj1; omega)
      (Prod.ext e1 e2)
    rw [this]

end IdealRealization

end Surface
