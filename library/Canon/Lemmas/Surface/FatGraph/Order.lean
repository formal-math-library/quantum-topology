/-
The cyclic orders of darts and strands at a vertex of a fat graph.
-/
import Canon.Lemmas.Surface.FatGraph.Defs

/-!
# The cyclic order at a vertex

* `Surface.FatGraph.pow_steps`: the rotation carries a dart to another one of its vertex in
  `steps` steps.
* `Surface.FatGraph.Btw.rotate`, `Surface.FatGraph.btw_or_btw`, `Surface.FatGraph.Btw.asymm`:
  the darts of a vertex are cyclically ordered.
* `Surface.FatGraph.FatMap.cycBtw_rotate`, `Surface.FatGraph.FatMap.cycBtw_or_cycBtw`,
  `Surface.FatGraph.FatMap.cycBtw_asymm`: so are the strands of a fat map over a vertex.
* `Surface.FatGraph.CycBtw.rotate`, `Surface.FatGraph.CycBtw.asymm`: the same for any order of
  strands without two-cycles.
-/

namespace Surface

namespace FatGraph

variable {G H : FatGraph} {a b c : G.Dart}

/-- A dart of the same vertex is reached in a positive number of steps. -/
theorem exists_pos_pow_eq (h : G.SameVertex a b) : ∃ i, 0 < i ∧ (G.σ ^ i) a = b := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  exact ⟨orderOf G.σ + i, Nat.add_pos_left (orderOf_pos G.σ) i,
    by rw [pow_add, pow_orderOf_eq_one, one_mul]⟩

/-- A positive number of steps between two darts of one vertex. -/
theorem steps_pos (h : G.SameVertex a b) : 0 < G.steps a b := by
  classical
  rw [steps, dif_pos (exists_pos_pow_eq h)]
  exact (Nat.find_spec (exists_pos_pow_eq h)).1

/-- The rotation carries a dart to another one of its vertex in `steps` steps. -/
theorem pow_steps (h : G.SameVertex a b) : (G.σ ^ G.steps a b) a = b := by
  classical
  rw [steps, dif_pos (exists_pos_pow_eq h)]
  exact (Nat.find_spec (exists_pos_pow_eq h)).2

/-- The number of steps is the least positive one. -/
theorem steps_le {i : ℕ} (hi : 0 < i) (h : (G.σ ^ i) a = b) : G.steps a b ≤ i := by
  classical
  rw [steps, dif_pos ⟨i, hi, h⟩]
  exact Nat.find_le ⟨hi, h⟩

/-- The number of darts at the vertex of a dart. -/
noncomputable def valence (G : FatGraph) (a : G.Dart) : ℕ :=
  G.steps a a

/-- A vertex has a dart. -/
theorem valence_pos (a : G.Dart) : 0 < G.valence a :=
  steps_pos (Equiv.Perm.SameCycle.refl G.σ a)

/-- Different darts are a different number of steps away. -/
theorem eq_of_steps_eq (hb : G.SameVertex a b) (hc : G.SameVertex a c)
    (h : G.steps a b = G.steps a c) : b = c := by
  rw [← pow_steps hb, h, pow_steps hc]

/-- Darts in cyclic order are three different ones. -/
theorem Btw.ne (h : G.Btw a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c :=
  ⟨h.2.2.1, fun e => by simpa [e] using h.2.2.2.2, h.2.2.2.1⟩

/-- Only one of the two orders holds. -/
theorem Btw.asymm (h : G.Btw a b c) : ¬ G.Btw a c b :=
  fun h' => lt_asymm h.2.2.2.2 h'.2.2.2.2

/-- The cyclic order may be read from the next dart. -/
theorem Btw.rotate (h : G.Btw a b c) : G.Btw b c a := by
  obtain ⟨hab, hac, hab', hac', hlt⟩ := h
  have hbc' : b ≠ c := fun e => by simp [e] at hlt
  refine ⟨hab.symm.trans hac, hab.symm, hbc', hab'.symm, ?_⟩
  have h1 : G.steps b c ≤ G.steps a c - G.steps a b := by
    refine steps_le (by omega) ?_
    have e : (G.σ ^ (G.steps a c - G.steps a b)) ((G.σ ^ G.steps a b) a) =
        (G.σ ^ G.steps a c) a := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le]
    rwa [pow_steps hab, pow_steps hac] at e
  by_contra hle
  -- otherwise the rotation returns to `a` before it reaches `c`
  have hm : (G.σ ^ (G.steps b a + G.steps a b)) a = a := by
    rw [pow_add, Equiv.Perm.mul_apply, pow_steps hab, pow_steps hab.symm]
  have hpos := steps_pos hab.symm
  rcases Nat.lt_or_ge (G.steps b a + G.steps a b) (G.steps a c) with hl | hl
  · have h2 : G.steps a c ≤ G.steps a c - (G.steps b a + G.steps a b) := by
      refine steps_le (by omega) ?_
      have e : (G.σ ^ (G.steps a c - (G.steps b a + G.steps a b)))
          ((G.σ ^ (G.steps b a + G.steps a b)) a) = (G.σ ^ G.steps a c) a := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hl.le]
      rwa [hm, pow_steps hac] at e
    omega
  · rw [show G.steps b a + G.steps a b = G.steps a c by omega, pow_steps hac] at hm
    exact hac' hm.symm

/-- Three different darts of one vertex are in one of the two cyclic orders. -/
theorem btw_or_btw (hab : G.SameVertex a b) (hac : G.SameVertex a c) (h₁ : a ≠ b) (h₂ : a ≠ c)
    (h₃ : b ≠ c) : G.Btw a b c ∨ G.Btw a c b := by
  rcases lt_trichotomy (G.steps a b) (G.steps a c) with h | h | h
  · exact Or.inl ⟨hab, hac, h₁, h₂, h⟩
  · exact absurd (eq_of_steps_eq hab hac h) h₃
  · exact Or.inr ⟨hac, hab, h₂, h₁, h⟩

section CycBtw

variable {word : G.Dart → List H.Dart} {lt : Strand word → Strand word → Prop}
  {x y z : Strand word}

/-- The cyclic order of strands may be read from the next one. -/
theorem CycBtw.rotate (h : CycBtw lt x y z) : CycBtw lt y z x := by
  rcases h with h | ⟨e, h₁, h₂, h⟩ | ⟨e, h₁, h₂, h⟩ | ⟨e, h₁, h₂, h⟩ | ⟨e, e', h⟩
  · exact Or.inl h.rotate
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, e ▸ h₁, e ▸ h₂, h⟩)))
  · exact Or.inr (Or.inl ⟨e, h₁.symm, h₂.symm, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e, fun e' => h₁ (e'.trans e).symm, e ▸ h₂.symm, h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e', (e.trans e').symm, by tauto⟩)))

/-- For an order without two-cycles only one of the two cyclic orders holds. -/
theorem CycBtw.asymm (hlt : ∀ s t, lt s t → ¬ lt t s) (h : CycBtw lt x y z) :
    ¬ CycBtw lt x z y := by
  have hne : ∀ {p q r : H.Dart}, H.Btw p q r → p ≠ q ∧ q ≠ r ∧ p ≠ r := fun h => h.ne
  have has : ∀ {p q r : H.Dart}, H.Btw p q r → ¬ H.Btw p r q := fun h => h.asymm
  intro h'
  rcases h with h | ⟨e, h₁, -, h⟩ | ⟨e, h₁, -, h⟩ | ⟨e, h₁, -, h⟩ | ⟨e, e', h⟩ <;>
    rcases h' with k | ⟨f, k₁, -, k⟩ | ⟨f, k₁, -, k⟩ | ⟨f, k₁, -, k⟩ | ⟨f, f', k⟩ <;>
    grind

/-- For an order without two-cycles strands in cyclic order are three different ones. -/
theorem CycBtw.ne (hlt : ∀ s t, lt s t → ¬ lt t s) (h : CycBtw lt x y z) :
    x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact h.rotate.rotate.asymm hlt h.rotate.rotate
  · exact h.asymm hlt h
  · exact h.rotate.asymm hlt h.rotate

end CycBtw

namespace FatMap

variable (g : FatMap G H) {x y z : g.Strands}

/-- The order has no two-cycles. -/
theorem lt_asymm {s t : g.Strands} (h : g.lt s t) : ¬ g.lt t s :=
  fun h' => g.lt_irrefl s (g.lt_trans s t s h h')

/-- Compared strands are different. -/
theorem ne_of_lt {s t : g.Strands} (h : g.lt s t) : s ≠ t :=
  fun e => g.lt_irrefl t (e ▸ h)

/-- Strands in cyclic order lie over one vertex. -/
theorem sameVertex_over_of_cycBtw (h : CycBtw g.lt x y z) :
    H.SameVertex x.over y.over ∧ H.SameVertex x.over z.over := by
  rcases h with h | ⟨e, -, h, -⟩ | ⟨e, -, h, -⟩ | ⟨e, -, h, -⟩ | ⟨e, e', -⟩
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨e ▸ Equiv.Perm.SameCycle.refl _ _, h⟩
  · exact ⟨h, e ▸ h⟩
  · exact ⟨h, e ▸ Equiv.Perm.SameCycle.refl _ _⟩
  · rw [← e', e]
    exact ⟨Equiv.Perm.SameCycle.refl _ _, Equiv.Perm.SameCycle.refl _ _⟩

/-- Strands in cyclic order are three different ones. -/
theorem ne_of_cycBtw (h : CycBtw g.lt x y z) : x ≠ y ∧ y ≠ z ∧ x ≠ z :=
  h.ne fun _ _ => g.lt_asymm

/-- The cyclic order of the strands may be read from the next one. -/
theorem cycBtw_rotate (h : CycBtw g.lt x y z) : CycBtw g.lt y z x :=
  h.rotate

/-- Only one of the two cyclic orders holds. -/
theorem cycBtw_asymm (h : CycBtw g.lt x y z) : ¬ CycBtw g.lt x z y :=
  h.asymm fun _ _ => g.lt_asymm

/-- Three different strands over one vertex are in one of the two cyclic orders. -/
theorem cycBtw_or_cycBtw (hxy : H.SameVertex x.over y.over) (hxz : H.SameVertex x.over z.over)
    (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) : CycBtw g.lt x y z ∨ CycBtw g.lt x z y := by
  by_cases exy : x.over = y.over
  · by_cases exz : x.over = z.over
    · rcases g.lt_total x y exy h₁ with a | a <;> rcases g.lt_total x z exz h₂ with b | b <;>
        rcases g.lt_total y z (exy.symm.trans exz) h₃ with c | c <;>
        first
          | exact absurd (g.lt_trans _ _ _ a c) (g.lt_asymm b)
          | exact absurd (g.lt_trans _ _ _ b c) (g.lt_asymm a)
          | exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨exy, exy.symm.trans exz, by tauto⟩))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨exz, exz.symm.trans exy, by tauto⟩))))
    · rcases g.lt_total x y exy h₁ with a | a
      · exact Or.inl (Or.inr (Or.inl ⟨exy, exz, hxz, a⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨exy.symm, exz, hxz, a⟩))))
  · by_cases exz : x.over = z.over
    · rcases g.lt_total z x exz.symm (Ne.symm h₂) with a | a
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨exz.symm, exy, hxy, a⟩))))
      · exact Or.inr (Or.inr (Or.inl ⟨exz, exy, hxy, a⟩))
    · by_cases eyz : y.over = z.over
      · rcases g.lt_total y z eyz h₃ with a | a
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨eyz, exy, hxy, a⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨eyz.symm, exz, hxz, a⟩)))
      · exact (btw_or_btw hxy hxz exy exz eyz).imp Or.inl Or.inl

end FatMap

end FatGraph

end Surface
