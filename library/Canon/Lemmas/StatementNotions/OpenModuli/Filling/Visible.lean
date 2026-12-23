/-
Systems of chords that cut the Farey set of a surface into finite polygons.
-/
import Canon.Lemmas.FareySet.Circular

/-!
# Filling systems of chords

The deck group `G` of the universal cover of a surface acts on the cyclically ordered set `C` of the
lifts of the free parts of the boundary. A system of disjoint arcs between free parts lifts to an
invariant set of pairs of points of `C` that do not cross. The system is *filling* when it cuts the
surface into discs, that is when the lifts cut `C` into finite polygons. Two points see each other
when no lift separates them; the points that see three given points see one another, so they are the
vertices of one polygon, which no element of the group but `1` preserves.

## Main definitions

* `StatementNotions.OpenModuli.Sees`: no pair of the system separates two points.
* `StatementNotions.OpenModuli.IsFilling`: filling systems.
* `StatementNotions.OpenModuli.IsWedge`: the two neighbours of a point that enclose a direction.

## Main results

* `StatementNotions.OpenModuli.IsFilling.eq_one_of_sees`: polygons have trivial stabilisers.
* `StatementNotions.OpenModuli.IsWedge.unique`: a direction lies in one wedge.
* `StatementNotions.OpenModuli.IsWedge.not_crosses_smul`: the third side of a wedge is the lift of an
  arc without self-crossings.
-/

namespace StatementNotions.OpenModuli

open FareySet

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C]

/-- The points `x` and `y` *see* each other: no pair of `b` separates them. -/
def Sees (b : Set (Sym2 C)) (x y : C) : Prop :=
  ∀ s ∈ b, ¬ Crosses s s(x, y)

variable (G) in
/-- A *filling system*: an invariant set of pairs of distinct points, no two of which cross, that
contains the sides of the boundary and cuts the surface into finite polygons. -/
structure IsFilling (b : Set (Sym2 C)) : Prop where
  /-- The ends of a chord differ. -/
  ne : ∀ x y, s(x, y) ∈ b → x ≠ y
  /-- Translates of chords are chords. -/
  smul_mem : ∀ (g : G) (x y : C), s(x, y) ∈ b → s(g • x, g • y) ∈ b
  /-- Chords do not cross. -/
  not_crosses : ∀ s ∈ b, ∀ t ∈ b, ¬ Crosses s t
  /-- The sides of the boundary are chords. -/
  side_mem : ∀ x y, x ≠ y → (∀ z, ¬ sbtw x z y) → s(x, y) ∈ b
  /-- Every point is the end of a chord. -/
  exists_mem : ∀ x, ∃ y, s(x, y) ∈ b
  /-- Finitely many chords separate two points. -/
  finite_crosses : ∀ x y, {s ∈ b | Crosses s s(x, y)}.Finite
  /-- Polygons are finite. -/
  finite_sees : ∀ x y z, x ≠ y → y ≠ z → z ≠ x → Sees b x y → Sees b y z → Sees b z x →
    {w | Sees b x w ∧ Sees b y w ∧ Sees b z w}.Finite

/-- The neighbours `u` and `v` of `x` in `b` enclose the direction of `y`: they lie on the two sides
of `y`, and `x` has no neighbour between them. -/
structure IsWedge (b : Set (Sym2 C)) (x y u v : C) : Prop where
  left_mem : s(x, u) ∈ b
  right_mem : s(x, v) ∈ b
  left : sbtw x u y
  right : sbtw y v x
  not_mem : ∀ w, s(x, w) ∈ b → ¬ sbtw u w v

section Sees

variable {b : Set (Sym2 C)} {x y z w p q r : C}

theorem Sees.symm (h : Sees b x y) : Sees b y x := by
  intro s hs
  rw [Sym2.eq_swap]
  exact h s hs

theorem Sees.refl (b : Set (Sym2 C)) (x : C) : Sees b x x := fun s _ h =>
  h.not_isDiag_right (by simp)

/-- Points that see three different points see each other. -/
theorem Sees.of_three (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) (hp : Sees b p z) (hq : Sees b q z)
    (hr : Sees b r z) (hp' : Sees b p w) (hq' : Sees b q w) (hr' : Sees b r w) : Sees b z w := by
  intro s hs h
  have h1 := hp s hs
  have h2 := hq s hs
  have h3 := hr s hs
  have h4 := hp' s hs
  have h5 := hq' s hs
  have h6 := hr' s hs
  induction s using Sym2.ind with
  | _ e f =>
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw e
    simp only [crosses_iff, hL] at *
    grind

/-- Two points on one side of `p` and `q` that see both of them see each other. -/
theorem Sees.of_side (hz : sbtw p z q) (hw : sbtw p w q) (hpz : Sees b p z)
    (hqz : Sees b q z) (hpw : Sees b p w) (hqw : Sees b q w) : Sees b z w := by
  intro s hs hc
  have h1 := hpz s hs
  have h2 := hqz s hs
  have h3 := hpw s hs
  have h4 := hqw s hs
  induction s using Sym2.ind with
  | _ e f =>
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw p
    simp only [crosses_iff, hL] at *
    grind

/-- Translations preserve visibility if they preserve the system. -/
theorem Sees.smul [IsFareyAction G C]
    (hb : ∀ (g : G) (x y : C), s(x, y) ∈ b → s(g • x, g • y) ∈ b) {x y : C} (g : G)
    (h : Sees b x y) : Sees b (g • x) (g • y) := by
  intro s hs hc
  induction s using Sym2.ind with
  | _ e f =>
    refine h s(g⁻¹ • e, g⁻¹ • f) (hb g⁻¹ e f hs) ?_
    rw [← crosses_map_smul_iff g]
    simpa using hc

end Sees

namespace IsFilling

variable {b : Set (Sym2 C)} (hb : IsFilling G b) {x y z w p q u v : C}

include hb

/-- The two ends of a chord see each other. -/
theorem sees_of_mem (h : s(x, y) ∈ b) : Sees b x y := fun s hs => hb.not_crosses s hs _ h

/-- Translations preserve visibility. -/
theorem sees_smul [IsFareyAction G C] (g : G) (h : Sees b x y) : Sees b (g • x) (g • y) :=
  h.smul hb.smul_mem g

/-- An element that carries three vertices of a polygon to vertices of the same polygon is the
identity. -/
theorem eq_one_of_sees [IsFareyAction G C] {g : G} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (h₁ : Sees b x y) (h₂ : Sees b y z) (h₃ : Sees b z x)
    (hx : Sees b x (g • x) ∧ Sees b y (g • x) ∧ Sees b z (g • x))
    (hy : Sees b x (g • y) ∧ Sees b y (g • y) ∧ Sees b z (g • y))
    (hz : Sees b x (g • z) ∧ Sees b y (g • z) ∧ Sees b z (g • z)) : g = 1 := by
  have hinj := MulAction.injective g (β := C)
  refine eq_one_of_smul_mem_of_finite (hb.finite_sees x y z hxy hyz hzx h₁ h₂ h₃) ?_
    (a := x) (b := y) ⟨Sees.refl b x, h₁.symm, h₃⟩ ⟨h₁, Sees.refl b y, h₂.symm⟩ hxy
  rintro w ⟨h1, h2, h3⟩
  have k1 := hb.sees_smul g h1
  have k2 := hb.sees_smul g h2
  have k3 := hb.sees_smul g h3
  have e1 := hinj.ne hxy
  have e2 := hinj.ne hyz
  have e3 := hinj.ne hzx
  exact ⟨Sees.of_three e1 e2 e3 hx.1.symm hy.1.symm hz.1.symm k1 k2 k3,
    Sees.of_three e1 e2 e3 hx.2.1.symm hy.2.1.symm hz.2.1.symm k1 k2 k3,
    Sees.of_three e1 e2 e3 hx.2.2.symm hy.2.2.symm hz.2.2.symm k1 k2 k3⟩

end IsFilling

namespace IsWedge

variable {b : Set (Sym2 C)} {x y u v u' v' w : C}

/-- A direction lies in at most one wedge. -/
theorem unique (h : IsWedge b x y u v) (h' : IsWedge b x y u' v') : u' = u ∧ v' = v := by
  have h1 := h.not_mem u' h'.left_mem
  have h2 := h.not_mem v' h'.right_mem
  have h3 := h'.not_mem u h.left_mem
  have h4 := h'.not_mem v h.right_mem
  have h5 := h.left
  have h6 := h.right
  have h7 := h'.left
  have h8 := h'.right
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
  simp only [hL] at *
  grind

/-- The three corners of a wedge are in cyclic order. -/
theorem cyclic (h : IsWedge b x y u v) : sbtw x u v := by
  have h5 := h.left
  have h6 := h.right
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
  simp only [hL] at *
  grind

/-- Every direction between the two neighbours has the same wedge. -/
theorem of_sbtw (h : IsWedge b x y u v) (hw : sbtw u w v) : IsWedge b x w u v where
  left_mem := h.left_mem
  right_mem := h.right_mem
  left := by
    have h5 := h.cyclic
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
    simp only [hL] at *
    grind
  right := by
    have h5 := h.cyclic
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
    simp only [hL] at *
    grind
  not_mem := h.not_mem

/-- The direction lies between the two neighbours. -/
theorem mid (h : IsWedge b x y u v) : sbtw u y v := by
  have h5 := h.left
  have h6 := h.right
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
  simp only [hL] at *
  grind

/-- The third side of a wedge crosses the direction. -/
theorem crosses (h : IsWedge b x y u v) : Crosses s(u, v) s(x, y) := by
  have h5 := h.left
  have h6 := h.right
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
  simp only [crosses_iff, hL] at *
  grind

variable (hb : IsFilling G b)

include hb

/-- The neighbours of a wedge see each other. -/
theorem sees (h : IsWedge b x y u v) : Sees b u v := by
  intro s hs hc
  have h1 := hb.not_crosses s hs _ h.left_mem
  have h2 := hb.not_crosses s hs _ h.right_mem
  have h3 := h.cyclic
  have h4 := h.not_mem
  induction s using Sym2.ind with
  | _ e f =>
    have h5 : x = e → ¬ sbtw u f v := fun he => h4 f (by rwa [he])
    have h6 : x = f → ¬ sbtw u e v := fun hf => h4 e (by rwa [hf, Sym2.eq_swap])
    clear h4
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
    simp only [crosses_iff, hL] at *
    grind

/-- A wedge is carried to a wedge. -/
theorem smul [IsFareyAction G C] (h : IsWedge b x y u v) (g : G) :
    IsWedge b (g • x) (g • y) (g • u) (g • v) where
  left_mem := hb.smul_mem g _ _ h.left_mem
  right_mem := hb.smul_mem g _ _ h.right_mem
  left := (sbtw_smul_iff g).2 h.left
  right := (sbtw_smul_iff g).2 h.right
  not_mem w hw hw' := h.not_mem (g⁻¹ • w) (by simpa using hb.smul_mem g⁻¹ _ _ hw)
    (by rw [← sbtw_smul_iff g]; simpa using hw')

/-- The third side of a wedge crosses none of its translates. -/
theorem not_crosses_smul [IsFareyAction G C] (h : IsWedge b x y u v) (g : G) :
    ¬ Crosses s(g • u, g • v) s(u, v) := by
  intro hc
  have hg := h.smul hb g
  have huv := h.sees hb
  have hguv := hg.sees hb
  have hxu := hb.sees_of_mem h.left_mem
  have hxv := hb.sees_of_mem h.right_mem
  have hgxu := hb.sees_of_mem hg.left_mem
  have hgxv := hb.sees_of_mem hg.right_mem
  have c1 := h.cyclic
  have c2 := hg.cyclic
  have hne1 : x ≠ u := hb.ne _ _ h.left_mem
  have hne2 : x ≠ v := hb.ne _ _ h.right_mem
  have hne3 : u ≠ v := by
    rintro rfl
    exact sbtw_irrefl_right c1
  have key : (g • u = x ∨ g • v = x) ∧ (g • x = u ∨ g • x = v) ∧
      (g • u = x → sbtw u (g • v) v) ∧ (g • v = x → sbtw u (g • u) v) := by
    have k1 := hguv _ h.left_mem
    have k2 := hguv _ h.right_mem
    have k3 := huv _ hg.left_mem
    have k4 := huv _ hg.right_mem
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
    simp only [crosses_iff, hL] at *
    grind
  have one : g = 1 → False := by
    rintro rfl
    simp only [one_smul] at hc
    exact not_crosses_self _ hc
  obtain ⟨h1, h2, h3, h4⟩ := key
  have s1 := hb.sees_smul g hxu
  have s2 := hb.sees_smul g hxv
  have s3 := hb.sees_smul g huv
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact one (eq_one_of_map_smul_eq (s := s(x, u)) (by simpa using hne1)
      (by rw [Sym2.map_mk, h1, h2, Sym2.eq_swap]))
  · have hw := h3 h1
    rw [h1] at s1 s3
    rw [h2] at s1 s2
    refine one (hb.eq_one_of_sees hne1 hne3 hne2.symm hxu huv hxv.symm ?_ ?_ ?_)
    · rw [h2]
      exact ⟨hxv, huv, Sees.refl b v⟩
    · rw [h1]
      exact ⟨Sees.refl b x, hxu.symm, hxv.symm⟩
    · refine ⟨s3, Sees.of_side (p := x) (q := v) c1 ?_ hxu huv.symm s3 s2, s2⟩
      obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
      simp only [hL] at *
      grind
  · have hw := h4 h1
    rw [h1] at s2 s3
    rw [h2] at s1 s2
    refine one (hb.eq_one_of_sees hne1 hne3 hne2.symm hxu huv hxv.symm ?_ ?_ ?_)
    · rw [h2]
      exact ⟨hxu, Sees.refl b u, huv.symm⟩
    · refine ⟨s3.symm, s1, Sees.of_side (p := u) (q := x) ?_ ?_ huv hxv s1 s3.symm⟩
      · exact sbtw_cyclic_left c1
      · obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
        simp only [hL] at *
        grind
    · rw [h1]
      exact ⟨Sees.refl b x, hxu.symm, hxv.symm⟩
  · exact one (eq_one_of_map_smul_eq (s := s(x, v)) (by simpa using hne2)
      (by rw [Sym2.map_mk, h1, h2, Sym2.eq_swap]))

end IsWedge

end StatementNotions.OpenModuli
