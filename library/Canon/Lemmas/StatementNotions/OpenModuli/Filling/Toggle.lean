/-
Adding and removing the third side of a wedge of a filling system.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Visible

/-!
# The third side of a wedge

Let `u` and `v` be the neighbours of `x` in a filling system on the two sides of a direction. If the
lifts of the arc `uv` are not in the system, adding them cuts a triangle off a polygon; if they are,
and neither `xu` nor `xv` is one of them, removing them joins this triangle to the polygon on the
other side. In both cases the new system is filling.

## Main definitions

* `StatementNotions.OpenModuli.translates`: the translates of a pair.

## Main results

* `StatementNotions.OpenModuli.IsWedge.isFilling_union`,
  `StatementNotions.OpenModuli.IsWedge.isFilling_diff`.
-/

namespace StatementNotions.OpenModuli

open FareySet

variable {G C : Type*} [Group G] [MulAction G C]

variable (G) in
/-- The translates of the pair `u`, `v`. -/
def translates (u v : C) : Set (Sym2 C) := {s | ∃ g : G, s = s(g • u, g • v)}

theorem mem_translates_self (u v : C) : s(u, v) ∈ translates G u v := ⟨1, by simp⟩

theorem smul_mem_translates {u v p q : C} (g : G) :
    s(g • p, g • q) ∈ translates G u v ↔ s(p, q) ∈ translates G u v := by
  refine ⟨fun ⟨k, hk⟩ => ⟨g⁻¹ * k, ?_⟩, fun ⟨k, hk⟩ => ⟨g * k, ?_⟩⟩
  · have := congrArg (Sym2.map (g⁻¹ • ·)) hk
    simpa [mul_smul] using this
  · have := congrArg (Sym2.map (g • ·)) hk
    simpa [mul_smul] using this

/-- The translates of a translated pair. -/
theorem translates_smul (g : G) (u v : C) : translates G (g • u) (g • v) = translates G u v := by
  ext s
  refine ⟨fun ⟨k, hk⟩ => ⟨k * g, ?_⟩, fun ⟨k, hk⟩ => ⟨k * g⁻¹, ?_⟩⟩
  · rw [hk, mul_smul, mul_smul]
  · simp [hk, mul_smul]

/-- Translated pairs have the same translates. -/
theorem translates_eq_of_mem {u v p q : C} (h : s(p, q) ∈ translates G u v) :
    translates G p q = translates G u v := by
  obtain ⟨g, hg⟩ := h
  rw [← translates_smul g u v]
  rcases Sym2.eq_iff.1 hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · ext s
    simp only [translates, Set.mem_ofPred_eq, Sym2.eq_swap]

variable [CircularOrder C]

/-- Two chords separate `x` from `y`. A pair that crosses neither chord and does not separate `x`
from `y` does not separate an end of one chord from an end of the other. -/
theorem not_crosses_ends {x y u v u' v' p q e f : C} (h₁ : Crosses s(u, v) s(x, y))
    (h₂ : Crosses s(u', v') s(x, y)) (hp : p = u ∨ p = v) (hq : q = u' ∨ q = v')
    (h₃ : ¬ Crosses s(e, f) s(u, v)) (h₄ : ¬ Crosses s(e, f) s(u', v'))
    (h₅ : ¬ Crosses s(e, f) s(x, y)) : ¬ Crosses s(e, f) s(p, q) := by
  intro hc
  obtain ⟨L, h0, hL⟩ := exists_linearOrder_sbtw x
  have := h0 u
  have := h0 v
  have := h0 y
  have := h0 u'
  have := h0 v'
  have := h0 e
  have := h0 f
  clear h0
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  all_goals
    simp only [crosses_iff, hL] at *
    clear hL
    grind (splits := 30)

/-- A pair that does not cross `uv` but separates an end of it from a point behind it separates
this point from all points in front. -/
theorem crosses_of_crosses_end {x u v t p e f : C} (h₁ : sbtw x u v) (h₂ : sbtw u t v)
    (hp : p = u ∨ p = v) (h₃ : ¬ Crosses s(e, f) s(u, v)) (hc : Crosses s(e, f) s(p, t)) :
    Crosses s(e, f) s(x, t) := by
  obtain ⟨L, h0, hL⟩ := exists_linearOrder_sbtw x
  have := h0 u
  have := h0 v
  have := h0 t
  have := h0 e
  have := h0 f
  clear h0
  rcases hp with rfl | rfl
  all_goals
    simp only [crosses_iff, hL] at *
    clear hL
    grind (splits := 30)

/-- Two elements that carry a pair of different points to the same pair agree. -/
theorem eq_of_pair_eq [IsFareyAction G C] {g k : G} {u v : C} (huv : u ≠ v)
    (h : s(g • u, g • v) = s(k • u, k • v)) : g = k := by
  have h' := congrArg (Sym2.map (k⁻¹ • ·)) h
  simp only [Sym2.map_mk, inv_smul_smul] at h'
  have := eq_one_of_map_smul_eq (g := k⁻¹ * g) (s := s(u, v)) (by simpa using huv)
    (by simpa [mul_smul] using h')
  exact (inv_mul_eq_one.1 this).symm

namespace IsWedge

variable {b : Set (Sym2 C)} {x y u v w : C}

/-- Adding the third side of a wedge leaves a filling system. -/
theorem isFilling_union [IsFareyAction G C] (hb : IsFilling G b) (h : IsWedge b x y u v) :
    IsFilling G (b ∪ translates G u v) := by
  have huv : u ≠ v := by
    rintro rfl
    exact sbtw_irrefl_right h.cyclic
  have hxu := hb.ne _ _ h.left_mem
  have hxv := hb.ne _ _ h.right_mem
  have hsee : ∀ s ∈ b, ∀ g : G, ¬ Crosses s s(g • u, g • v) := fun s hs g =>
    hb.sees_smul g (h.sees hb) s hs
  refine ⟨?_, ?_, ?_, fun p q hpq hz => Or.inl (hb.side_mem p q hpq hz), fun p => ?_, fun p q => ?_,
    fun p q r h1 h2 h3 h4 h5 h6 => ?_⟩
  · rintro p q (hs | ⟨g, hg⟩)
    · exact hb.ne p q hs
    · rintro rfl
      rcases Sym2.eq_iff.1 hg with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact (MulAction.injective g).ne huv (e1.symm.trans e2)
      · exact (MulAction.injective g).ne huv (e2.symm.trans e1)
  · rintro g p q (hs | hs)
    · exact Or.inl (hb.smul_mem g p q hs)
    · exact Or.inr ((smul_mem_translates g).2 hs)
  · rintro s (hs | ⟨g, rfl⟩) t (ht | ⟨k, rfl⟩)
    · exact hb.not_crosses s hs t ht
    · exact hsee s hs k
    · exact fun hc => hsee t ht g hc.symm
    · intro hc
      refine h.not_crosses_smul hb (k⁻¹ * g) ?_
      rw [← crosses_map_smul_iff k]
      simpa [mul_smul] using hc
  · obtain ⟨q, hq⟩ := hb.exists_mem p
    exact ⟨q, Or.inl hq⟩
  · have hfin : {g : G | Crosses s(g • u, g • v) s(p, q)}.Finite := by
      have f0 : ∀ w, s(x, w) ∈ b → {g : G | Crosses s(g • x, g • w) s(p, q)}.Finite := fun w hw =>
        Set.Finite.of_injOn (f := fun g : G => s(g • x, g • w))
          (t := {s ∈ b | Crosses s s(p, q)}) (fun g hg => ⟨hb.smul_mem g _ _ hw, hg⟩)
          (fun g _ k _ hgk => eq_of_pair_eq (hb.ne _ _ hw) hgk) (hb.finite_crosses p q)
      have f1 := f0 u h.left_mem
      have f2 := f0 v h.right_mem
      have f3 : ∀ p q, {g : G | g • x = p ∧ IsWedge b p q (g • u) (g • v)}.Finite := fun p q =>
        Set.Subsingleton.finite fun g ⟨e, hg⟩ k ⟨e', hk⟩ => by
          have hu := (hk.unique hg).1
          exact eq_of_pair_eq hxu (by rw [e, e', hu])
      refine (((f1.union f2).union (f3 p q)).union (f3 q p)).subset fun g hg => ?_
      have hw := h.smul hb g
      have c1 := hw.cyclic
      have hg : Crosses s(g • u, g • v) s(p, q) := hg
      by_cases e1 : g • x = p
      · refine Or.inl (Or.inr ⟨e1, ?_⟩)
        rw [← e1]
        refine hw.of_sbtw ?_
        rw [← e1] at hg
        obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw (g • x)
        simp only [crosses_iff, hL] at *
        grind
      by_cases e2 : g • x = q
      · refine Or.inr ⟨e2, ?_⟩
        rw [← e2]
        refine hw.of_sbtw ?_
        rw [← e2] at hg
        obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw (g • x)
        simp only [crosses_iff, hL] at *
        grind
      refine Or.inl (Or.inl ?_)
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      clear f1 f2 f3
      obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw (g • x)
      simp only [crosses_iff, hL] at *
      grind
    refine ((hb.finite_crosses p q).union (hfin.image fun g => s(g • u, g • v))).subset ?_
    rintro s ⟨hs | ⟨g, rfl⟩, hc⟩
    · exact Or.inl ⟨hs, hc⟩
    · exact Or.inr ⟨g, hc, rfl⟩
  · have mono : ∀ {p q : C}, Sees (b ∪ translates G u v) p q → Sees b p q := fun hs s hs' =>
      hs s (Or.inl hs')
    exact (hb.finite_sees p q r h1 h2 h3 (mono h4) (mono h5) (mono h6)).subset
      fun w hw => ⟨mono hw.1, mono hw.2.1, mono hw.2.2⟩

section Remove

variable [IsFareyAction G C] (hb : IsFilling G b) (h : IsWedge b x y u v)
  (hxu : s(x, u) ∉ translates G u v) (hxv : s(x, v) ∉ translates G u v)

include hb h hxu hxv

/-- What separates two points that see each other once the third side of a wedge is removed is a
translate of that side next to one of the points. -/
theorem exists_of_crosses {p q : C} (hpq : Sees (b \ translates G u v) p q) {s : Sym2 C}
    (hs : s ∈ b) (hc : Crosses s s(p, q)) :
    ∃ g : G, s = s(g • u, g • v) ∧ (g • x = p ∨ g • x = q) := by
  have hst : s ∈ translates G u v := by
    by_contra hst
    exact hpq s ⟨hs, hst⟩ hc
  obtain ⟨g, rfl⟩ := hst
  refine ⟨g, rfl, ?_⟩
  have k1 := hpq s(g • x, g • u) ⟨hb.smul_mem g _ _ h.left_mem, fun hm =>
    hxu ((smul_mem_translates g).1 hm)⟩
  have k2 := hpq s(g • x, g • v) ⟨hb.smul_mem g _ _ h.right_mem, fun hm =>
    hxv ((smul_mem_translates g).1 hm)⟩
  have c1 := (h.smul hb g).cyclic
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw (g • x)
  simp only [crosses_iff, hL] at *
  grind

/-- Two triangles do not face each other across a polygon. -/
theorem not_facing (huv : s(u, v) ∈ b) {k : G} (h₁ : sbtw u (k • x) v)
    (h₂ : Crosses s(k • u, k • v) s(x, k • x)) (h₃ : Sees (b \ translates G u v) x (k • x)) :
    False := by
  have c1 := h.cyclic
  have hk := h.smul hb k
  have c2 := hk.cyclic
  have hkuv := hb.smul_mem k _ _ huv
  have n1 := hb.not_crosses _ hkuv _ huv
  have hk1 : k ≠ 1 := by
    rintro rfl
    rw [one_smul] at h₁
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
    simp only [hL] at *
    grind
  have hne : u ≠ v := by
    rintro rfl
    exact sbtw_irrefl_right c1
  have hnp : s(k • u, k • v) ≠ s(u, v) := fun e =>
    hk1 (eq_of_pair_eq hne (by rw [e, one_smul, one_smul]))
  have hxk : sbtw (k • u) x (k • v) := by
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
    simp only [crosses_iff, hL] at *
    grind
  -- the two sides are the only chords between `x` and `k • x`
  have only : ∀ s ∈ b, Crosses s s(x, k • x) → s = s(u, v) ∨ s = s(k • u, k • v) := by
    intro s hs hc
    obtain ⟨g, rfl, hg⟩ := exists_of_crosses hb h hxu hxv h₃ hs hc
    have hgw := h.smul hb g
    have c3 := hgw.cyclic
    rcases hg with hg | hg
    · left
      rw [hg] at hgw c3
      have := (hgw.of_sbtw (w := k • x) (by
        clear h₂
        obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
        simp only [crosses_iff, hL] at *
        grind)).unique (h.of_sbtw h₁)
      rw [← this.1, ← this.2]
    · right
      rw [hg] at hgw c3
      have := (hgw.of_sbtw (w := x) (by
        clear h₂
        obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
        simp only [crosses_iff, hL] at *
        grind)).unique (hk.of_sbtw hxk)
      rw [← this.1, ← this.2]
  -- so their ends see each other
  have see : ∀ p q, (p = u ∨ p = v) → (q = k • u ∨ q = k • v) → Sees b p q := by
    intro p q hp hq s hs hc
    have m1 := hb.not_crosses s hs _ huv
    have m2 := hb.not_crosses s hs _ hkuv
    have hx : ¬ Crosses s s(x, k • x) := by
      intro hx
      rcases only s hs hx with rfl | rfl
      · exact not_crosses_of_mem (a := p) (by simpa using hp) (by simp) hc
      · exact not_crosses_of_mem (a := q) (by simpa using hq) (by simp) hc
    have huc : Crosses s(u, v) s(x, k • x) :=
      crosses_iff.2 (Or.inr ⟨h₁, sbtw_cyclic_left (sbtw_cyclic_left c1)⟩)
    induction s using Sym2.ind with
    | _ e f => exact not_crosses_ends huc h₂ hp hq m1 m2 hx hc
  have huv' := hb.sees_of_mem huv
  have hkuv' := hb.sees_of_mem hkuv
  have main : ∀ c, (c = k • u ∨ c = k • v) → c ≠ u → c ≠ v → False := by
    intro c hc hcu hcv
    have hcm : sbtw u c v := by
      have n2 := hb.not_crosses _ hkuv _ h.left_mem
      have n3 := hb.not_crosses _ hkuv _ h.right_mem
      clear only see
      obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
      simp only [crosses_iff, hL] at *
      grind
    have huc := see u c (Or.inl rfl) hc
    have hvc := see v c (Or.inr rfl) hc
    have k1 := hb.sees_smul k huc
    have k2 := hb.sees_smul k hvc
    have k3 : sbtw (k • u) (k • c) (k • v) := (sbtw_smul_iff k).2 hcm
    have side : ∀ p, (p = k • u ∨ p = k • v ∨ sbtw (k • u) p (k • v)) → Sees b (k • u) p →
        Sees b (k • v) p → Sees b p (k • c) := by
      rintro p (rfl | rfl | hp) h4 h5
      · exact k1
      · exact k2
      · exact Sees.of_side hp k3 h4 h5 k1 k2
    have pos : ∀ p, (p = u ∨ p = v) → p = k • u ∨ p = k • v ∨ sbtw (k • u) p (k • v) := by
      clear only see side
      intro p hp
      obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
      simp only [crosses_iff, hL] at *
      grind
    have hc' : ∀ q, (q = k • u ∨ q = k • v) → Sees b c q := by
      rintro q (rfl | rfl) <;> rcases hc with rfl | rfl
      exacts [Sees.refl b _, hkuv'.symm, hkuv', Sees.refl b _]
    refine hk1 (hb.eq_one_of_sees (x := u) (y := v) (z := c) hne hcv.symm hcu huv' hvc huc.symm
      ⟨see _ _ (Or.inl rfl) (Or.inl rfl), see _ _ (Or.inr rfl) (Or.inl rfl), hc' _ (Or.inl rfl)⟩
      ⟨see _ _ (Or.inl rfl) (Or.inr rfl), see _ _ (Or.inr rfl) (Or.inr rfl), hc' _ (Or.inr rfl)⟩
      ⟨side u (pos u (Or.inl rfl)) (see _ _ (Or.inl rfl) (Or.inl rfl)).symm
        (see _ _ (Or.inl rfl) (Or.inr rfl)).symm, side v (pos v (Or.inr rfl))
        (see _ _ (Or.inr rfl) (Or.inl rfl)).symm (see _ _ (Or.inr rfl) (Or.inr rfl)).symm, ?_⟩)
    rcases hc with rfl | rfl
    exacts [k1, k2]
  by_cases e1 : k • u = u ∨ k • u = v
  · by_cases e2 : k • v = u ∨ k • v = v
    · have e3 := (MulAction.injective k).ne hne
      apply hnp
      rw [Sym2.eq_iff]
      grind
    · exact main _ (Or.inr rfl) (fun e => e2 (Or.inl e)) fun e => e2 (Or.inr e)
  · exact main _ (Or.inl rfl) (fun e => e1 (Or.inl e)) fun e => e1 (Or.inr e)

/-- If `x` sees `t ≠ x` once the side is removed, and both see a point across the side, then `t`
sees both ends of the side. -/
theorem sees_of_sees_diff (huv : s(u, v) ∈ b) {t w : C} (hxt : Sees (b \ translates G u v) x t)
    (hwt : Sees (b \ translates G u v) w t) (hw : sbtw u w v) (ht : t ≠ x) :
    Sees b u t ∧ Sees b v t := by
  have c1 := h.cyclic
  have huv' := hb.sees_of_mem huv
  have k1 := hwt s(x, u) ⟨h.left_mem, hxu⟩
  have k2 := hwt s(x, v) ⟨h.right_mem, hxv⟩
  have pos : t = u ∨ t = v ∨ sbtw u t v := by
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
    simp only [crosses_iff, hL] at *
    grind
  rcases pos with rfl | rfl | pos
  · exact ⟨Sees.refl b _, huv'.symm⟩
  · exact ⟨huv', Sees.refl b _⟩
  have key : ∀ p, (p = u ∨ p = v) → Sees b p t := by
    intro p hp s hs hc
    have m1 := hb.not_crosses s hs _ huv
    have hx : Crosses s s(x, t) := by
      induction s using Sym2.ind with
      | _ e f => exact crosses_of_crosses_end c1 pos hp m1 hc
    obtain ⟨g, rfl, hg⟩ := exists_of_crosses hb h hxu hxv hxt hs hx
    rcases hg with hg | rfl
    · have hgw := h.smul hb g
      have c3 := hgw.cyclic
      rw [hg] at hgw c3
      have := (hgw.of_sbtw (w := t) (by
        obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
        simp only [crosses_iff, hL] at *
        grind)).unique (h.of_sbtw pos)
      rw [← this.1, ← this.2] at hc
      exact not_crosses_of_mem (a := p) (by simpa using hp) (by simp) hc
    · exact not_facing hb h hxu hxv huv pos hx hxt
  exact ⟨key u (Or.inl rfl), key v (Or.inr rfl)⟩

/-- The points that see each other once the side is removed are `x` and points that see both ends of
the side, if the side separates two of them. -/
theorem finite_of_clique (huv : s(u, v) ∈ b) {R : Set C}
    (hR : ∀ z ∈ R, ∀ w ∈ R, Sees (b \ translates G u v) z w) (hx : x ∈ R) {w : C} (hw : w ∈ R)
    (hw' : sbtw u w v) : R.Finite := by
  have hne : u ≠ v := by
    rintro rfl
    exact sbtw_irrefl_right h.cyclic
  have hxw : w ≠ x := by
    rintro rfl
    exact sbtw_asymm h.cyclic (sbtw_cyclic_left (sbtw_cyclic_left hw'))
  have key : ∀ t ∈ R, t ≠ x → Sees b u t ∧ Sees b v t := fun t ht htx =>
    sees_of_sees_diff hb h hxu hxv huv (hR x hx t ht) (hR w hw t ht) hw' htx
  have hwu : w ≠ u := by
    rintro rfl
    exact sbtw_irrefl_left hw'
  have hwv : w ≠ v := by
    rintro rfl
    exact sbtw_irrefl_right hw'
  refine ((hb.finite_sees u v w hne hwv.symm hwu (hb.sees_of_mem huv) (key w hw hxw).2
    (key w hw hxw).1.symm).union (Set.finite_singleton x)).subset fun t ht => ?_
  by_cases htx : t = x
  · exact Or.inr htx
  refine Or.inl ⟨(key t ht htx).1, (key t ht htx).2, fun s hs hc => ?_⟩
  obtain ⟨g, rfl, hg⟩ := exists_of_crosses hb h hxu hxv (hR w hw t ht) hs hc
  have k1 := (key w hw hxw).1 _ hs
  have k2 := (key w hw hxw).2 _ hs
  have k3 := (key t ht htx).1 _ hs
  have k4 := (key t ht htx).2 _ hs
  have hg1 : g = 1 := by
    refine eq_of_pair_eq hne ?_
    rw [one_smul, one_smul, Sym2.eq_iff]
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw u
    simp only [crosses_iff, hL] at *
    grind
  rw [hg1, one_smul] at hg
  exact hg.elim (fun e => hxw e.symm) fun e => htx e.symm

/-- Removing the third side of a wedge leaves a filling system. -/
theorem isFilling_diff : IsFilling G (b \ translates G u v) := by
  refine ⟨fun p q hs => hb.ne p q hs.1, fun g p q hs => ⟨hb.smul_mem g p q hs.1, fun hm => hs.2
    ((smul_mem_translates g).1 hm)⟩, fun s hs t ht => hb.not_crosses s hs.1 t ht.1,
    fun p q hpq hz => ⟨hb.side_mem p q hpq hz, ?_⟩, fun p => ?_, fun p q =>
    (hb.finite_crosses p q).subset fun s hs => ⟨hs.1.1, hs.2⟩, fun p q r h1 h2 h3 h4 h5 h6 => ?_⟩
  · rintro ⟨g, hg⟩
    have hw := h.smul hb g
    rcases Sym2.eq_iff.1 hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hz _ hw.mid
    · exact hz _ (sbtw_cyclic_left (sbtw_cyclic_left hw.cyclic))
  · obtain ⟨q, hq⟩ := hb.exists_mem p
    by_cases hm : s(p, q) ∈ translates G u v
    · obtain ⟨g, hg⟩ := hm
      have hw := h.smul hb g
      refine ⟨g • x, ?_, ?_⟩
      · rcases Sym2.eq_iff.1 hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [Sym2.eq_swap]
          exact hw.left_mem
        · rw [Sym2.eq_swap]
          exact hw.right_mem
      · rcases Sym2.eq_iff.1 hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rwa [Sym2.eq_swap, smul_mem_translates]
        · rwa [Sym2.eq_swap, smul_mem_translates]
    · exact ⟨q, hq, hm⟩
  · set R := {w | Sees (b \ translates G u v) p w ∧ Sees (b \ translates G u v) q w ∧
      Sees (b \ translates G u v) r w} with hRdef
    have hR : ∀ z ∈ R, ∀ w ∈ R, Sees (b \ translates G u v) z w := fun z hz w hw =>
      Sees.of_three h1 h2 h3 hz.1 hz.2.1 hz.2.2 hw.1 hw.2.1 hw.2.2
    by_cases hR' : ∀ z ∈ R, ∀ w ∈ R, Sees b z w
    · have mp : p ∈ R := ⟨Sees.refl _ _, h4.symm, h6⟩
      have mq : q ∈ R := ⟨h4, Sees.refl _ _, h5.symm⟩
      have mr : r ∈ R := ⟨h6.symm, h5, Sees.refl _ _⟩
      exact (hb.finite_sees p q r h1 h2 h3 (hR' p mp q mq) (hR' q mq r mr) (hR' r mr p mp)).subset
        fun w hw => ⟨hR' p mp w hw, hR' q mq w hw, hR' r mr w hw⟩
    · push Not at hR'
      obtain ⟨z, hz, w, hw, hzw⟩ := hR'
      rw [Sees] at hzw
      push Not at hzw
      obtain ⟨s, hs, hc⟩ := hzw
      obtain ⟨g, rfl, hg⟩ := exists_of_crosses hb h hxu hxv (hR z hz w hw) hs hc
      have hgw := h.smul hb g
      have hc1 := hgw.cyclic
      have key : ∀ w ∈ R, g • x ∈ R → sbtw (g • u) w (g • v) → R.Finite := fun w hw hgx hw' =>
        finite_of_clique hb hgw (by rwa [translates_smul, smul_mem_translates])
          (by rwa [translates_smul, smul_mem_translates]) hs
          (by rwa [translates_smul]) hgx hw hw'
      rcases hg with rfl | rfl
      · refine key w hw hz ?_
        obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw (g • x)
        simp only [crosses_iff, hL] at *
        grind
      · refine key z hz hw ?_
        obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw (g • x)
        simp only [crosses_iff, hL] at *
        grind

end Remove

end IsWedge

end StatementNotions.OpenModuli
