/-
Gluing strands end to end: the rules for caps and cups.
-/
import Canon.Lemmas.StrandChord.GlueAlgebra

/-!
# Gluing strands: caps and cups

When two neighbouring pieces of a glued strand are a strand `u` going up followed by a strand `y`
going down, the tops of `u` and `y` are joined: they form a cap.  The highest end point on `u`
may then be moved to the top of `y` without changing the glued diagram, while the sign of the
gluing changes.  Hence an upper factor that is cabled along the two strands of a cap may be
replaced, under the gluing, by the same factor with the two strands deleted
(`ChordAlgebra.glue_pull_mul_of_isCap`).  The same holds for lower factors and cups, where `y`
going down is followed by `u` going up and the lowest end points are moved
(`ChordAlgebra.glue_mul_pull_of_isCup`).
-/

namespace StrandChord

namespace Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The order of the points of the strands `ι` on the glued strands: `x` comes before `y` when
its piece comes before the piece of `y`, or they lie on one piece and `x` is the lower one, the
higher one if the piece is turned. -/
def glueLT (p : ι → κ × ℕ) (r : ι → Bool) (x y : ι × ℕ) : Prop :=
  (p x.1).2 < (p y.1).2 ∨ (x.1 = y.1 ∧ if r x.1 then y.2 < x.2 else x.2 < y.2)

omit [DecidableEq ι] [DecidableEq κ] in
/-- No point comes before itself on the glued strands. -/
theorem not_glueLT_self (p : ι → κ × ℕ) (r : ι → Bool) (x : ι × ℕ) : ¬ glueLT p r x x := by
  rintro (h | ⟨-, h⟩)
  · exact lt_irrefl _ h
  · split_ifs at h <;> exact lt_irrefl _ h

omit [DecidableEq ι] [DecidableEq κ] in
/-- The coordinates `glueRaw` respect the order of the points on the glued strands. -/
theorem glueRaw_lt_of_glueLT (p : ι → κ × ℕ) (r : ι → Bool) {B : ℕ} {x y : ι × ℕ}
    (hx : x.2 < B) (hy : y.2 < B) (h : glueLT p r x y) :
    (glueRaw p r B x).2 < (glueRaw p r B y).2 := by
  rcases h with h | ⟨hxy, h⟩
  · exact glueRaw_lt_of_piece_lt p r hx hy h
  · by_cases hr : r x.1 = true
    · rw [if_pos hr] at h
      have := glueRaw_lt_of_lt p r hx hxy.symm h
      rwa [← hxy, if_pos hr] at this
    · rw [if_neg hr] at h
      have := glueRaw_lt_of_lt p r hy hxy h
      rwa [if_neg hr] at this

/-- The gluing of the diagram of a valid raw chord set is the diagram of its image under any map
of points that sends each strand to its glued strand and respects the order of the points on the
glued strands. -/
theorem glue_ofRaw_of_glueLT {U : Finset (Sym2 (ι × ℕ))} (hU : Raw.IsValid U) {p : ι → κ × ℕ}
    (hp : Function.Injective p) (r : ι → Bool) {φ : ι × ℕ → κ × ℕ}
    (h1 : ∀ x ∈ Raw.points U, (φ x).1 = (p x.1).1)
    (h2 : ∀ x ∈ Raw.points U, ∀ y ∈ Raw.points U, (p x.1).1 = (p y.1).1 → glueLT p r x y →
      (φ x).2 < (φ y).2) :
    (ofRaw U).glue p r = ofRaw (U.image (Sym2.map φ)) := by
  refine glue_ofRaw hU hp r h1 (fun x hx y hy hs hlt => h2 x hx y hy hs (Or.inl hlt)) ?_
  intro x hx y hy hxy hlt
  by_cases hr : r x.1 = true
  · rw [if_pos hr]
    refine h2 y hy x hx (by rw [hxy]) (Or.inr ⟨hxy.symm, ?_⟩)
    rw [← hxy, if_pos hr]
    exact hlt
  · rw [if_neg hr]
    refine h2 x hx y hy (by rw [hxy]) (Or.inr ⟨hxy, ?_⟩)
    rw [if_neg hr]
    exact hlt

/-- Moving an end point of a raw chord set to a free place on the same glued strand does not
change the glued diagram if the new place has the same position among the other end points, in
the order of the glued strand, as the old one. -/
theorem glue_ofRaw_image_move {U : Finset (Sym2 (ι × ℕ))} (hU : Raw.IsValid U) {p : ι → κ × ℕ}
    (hp : Function.Injective p) (r : ι → Bool) {z₀ z₁ : ι × ℕ} (hz₀ : z₀ ∈ Raw.points U)
    (hz₁ : z₁ ∉ Raw.points U) (hs : (p z₁.1).1 = (p z₀.1).1)
    (h : ∀ z ∈ Raw.points U, z ≠ z₀ → (p z.1).1 = (p z₀.1).1 →
      (glueLT p r z z₁ → glueLT p r z z₀) ∧ (glueLT p r z₁ z → glueLT p r z₀ z)) :
    (ofRaw (U.image (Sym2.map (fun z => if z = z₀ then z₁ else z)))).glue p r =
      (ofRaw U).glue p r := by
  set m : ι × ℕ → ι × ℕ := fun z => if z = z₀ then z₁ else z with hm
  have hminj : Set.InjOn m (Raw.points U : Set (ι × ℕ)) := by
    intro a ha b hb hab
    simp only [hm] at hab
    by_cases h1 : a = z₀ <;> by_cases h2 : b = z₀
    · rw [h1, h2]
    · rw [if_pos h1, if_neg h2] at hab
      exact absurd (hab ▸ hb) hz₁
    · rw [if_neg h1, if_pos h2] at hab
      exact absurd (hab.symm ▸ ha) hz₁
    · rwa [if_neg h1, if_neg h2] at hab
  obtain ⟨H, hH⟩ := exists_forall_snd_lt U
  set g := glueRaw p r H with hg
  set φ : ι × ℕ → κ × ℕ := fun z => if z = z₁ then g z₀ else g z with hφ
  have hφm : ∀ z ∈ Raw.points U, (φ ∘ m) z = g z := by
    intro z hz
    simp only [hφ, hm, Function.comp_apply]
    by_cases h1 : z = z₀
    · rw [if_pos h1, if_pos rfl, h1]
    · rw [if_neg h1, if_neg (fun e : z = z₁ => hz₁ (e ▸ hz))]
  rw [glue_ofRaw_of_glueLT (hU.image hminj) hp r (φ := φ), Raw.image_image_map,
    Raw.image_map_congr hφm, glue_ofRaw_of_lt hU hp r hH]
  · intro x' hx'
    rw [Raw.points_image] at hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    rw [← Function.comp_apply (f := φ), hφm x hx]
    simp only [hm]
    by_cases h1 : x = z₀
    · rw [if_pos h1, h1]
      exact hs.symm
    · rw [if_neg h1]
      rfl
  · intro x' hx' y' hy' hxy hlt
    rw [Raw.points_image] at hx' hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    rw [← Function.comp_apply (f := φ), hφm x hx, ← Function.comp_apply (f := φ), hφm y hy]
    simp only [hm] at hxy hlt
    by_cases h1 : x = z₀ <;> by_cases h2 : y = z₀
    · rw [if_pos h1, if_pos h2] at hlt
      exact absurd hlt (not_glueLT_self p r z₁)
    · rw [if_pos h1, if_neg h2] at hlt hxy
      rw [h1]
      exact glueRaw_lt_of_glueLT p r (hH z₀ hz₀) (hH y hy)
        ((h y hy h2 (hxy.symm.trans hs)).2 hlt)
    · rw [if_neg h1, if_pos h2] at hlt hxy
      rw [h2]
      exact glueRaw_lt_of_glueLT p r (hH x hx) (hH z₀ hz₀)
        ((h x hx h1 (hxy.trans hs)).1 hlt)
    · rw [if_neg h1, if_neg h2] at hlt
      exact glueRaw_lt_of_glueLT p r (hH x hx) (hH y hy) hlt

/-- Moving an end point of a raw chord set from a strand that is not turned to a free place on a
strand that is turned, or back, changes the sign of the gluing. -/
theorem glueSign_ofRaw_image_move {U : Finset (Sym2 (ι × ℕ))} (hU : Raw.IsValid U)
    (r : ι → Bool) {z₀ z₁ : ι × ℕ} (hz₀ : z₀ ∈ Raw.points U) (hz₁ : z₁ ∉ Raw.points U)
    (hr : r z₀.1 ≠ r z₁.1) :
    glueSign r (ofRaw (U.image (Sym2.map (fun z => if z = z₀ then z₁ else z)))) =
      -glueSign r (ofRaw U) := by
  set m : ι × ℕ → ι × ℕ := fun z => if z = z₀ then z₁ else z with hm
  have hminj : Set.InjOn m (Raw.points U : Set (ι × ℕ)) := by
    intro a ha b hb hab
    simp only [hm] at hab
    by_cases h1 : a = z₀ <;> by_cases h2 : b = z₀
    · rw [h1, h2]
    · rw [if_pos h1, if_neg h2] at hab
      exact absurd (hab ▸ hb) hz₁
    · rw [if_neg h1, if_pos h2] at hab
      exact absurd (hab.symm ▸ ha) hz₁
    · rwa [if_neg h1, if_neg h2] at hab
  rw [glueSign_ofRaw (hU.image hminj), glueSign_ofRaw hU, Raw.points_image,
    Finset.neg_one_pow_card_filter, Finset.neg_one_pow_card_filter, Finset.prod_image hminj,
    ← Finset.mul_prod_erase _ _ hz₀, ← Finset.mul_prod_erase _ _ hz₀]
  have e : ∀ z ∈ (Raw.points U).erase z₀,
      (if r (m z).1 = true then (-1 : ℤ) else 1) = if r z.1 = true then -1 else 1 := by
    intro z hz
    simp only [hm]
    rw [if_neg (Finset.ne_of_mem_erase hz)]
  rw [Finset.prod_congr rfl e]
  have e0 : m z₀ = z₁ := by simp [hm]
  rw [e0]
  cases h0 : r z₀.1 <;> cases h1 : r z₁.1 <;> simp_all

/-- The strands `u` and `y` form a cap of the gluing: they are neighbouring pieces of one glued
strand, `u` not turned and followed by `y` turned, so that the tops of `u` and `y` are joined. -/
structure IsCap (p : ι → κ × ℕ) (r : ι → Bool) (u y : ι) : Prop where
  /-- The strands `u` and `y` are pieces of the same glued strand. -/
  fst_eq : (p y).1 = (p u).1
  /-- The piece `u` comes before the piece `y`. -/
  snd_lt : (p u).2 < (p y).2
  /-- The strand `u` is not turned. -/
  up : r u = false
  /-- The strand `y` is turned. -/
  down : r y = true
  /-- No piece of the glued strand lies between `u` and `y`. -/
  between : ∀ a, (p a).1 = (p u).1 → (p a).2 ≤ (p u).2 ∨ (p y).2 ≤ (p a).2

/-- The strands `u` and `y` form a cup of the gluing: they are neighbouring pieces of one glued
strand, `y` turned and followed by `u` not turned, so that the bottoms of `y` and `u` are
joined. -/
structure IsCup (p : ι → κ × ℕ) (r : ι → Bool) (u y : ι) : Prop where
  /-- The strands `u` and `y` are pieces of the same glued strand. -/
  fst_eq : (p y).1 = (p u).1
  /-- The piece `y` comes before the piece `u`. -/
  snd_lt : (p y).2 < (p u).2
  /-- The strand `u` is not turned. -/
  up : r u = false
  /-- The strand `y` is turned. -/
  down : r y = true
  /-- No piece of the glued strand lies between `y` and `u`. -/
  between : ∀ a, (p a).1 = (p u).1 → (p a).2 ≤ (p y).2 ∨ (p u).2 ≤ (p a).2

omit [DecidableEq ι] [DecidableEq κ] in
/-- At a cap, a place above the end points on `u` and a place above the end points on `y` have
the same position among the other points of the glued strand. -/
theorem IsCap.glueLT_iff {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool} {u y : ι}
    (hc : IsCap p r u y) {h h' : ℕ} {z : ι × ℕ} (hz : (p z.1).1 = (p u).1)
    (hu : z.1 = u → z.2 < h) (hy : z.1 = y → z.2 < h') :
    (glueLT p r z (y, h') ↔ glueLT p r z (u, h)) ∧
      (glueLT p r (y, h') z ↔ glueLT p r (u, h) z) := by
  have hlt := hc.snd_lt
  have huy : u ≠ y := fun e => by
    rw [e] at hlt
    exact lt_irrefl _ hlt
  have hru : ¬ r u = true := by
    rw [hc.up]
    exact Bool.false_ne_true
  by_cases h1 : z.1 = u
  · have hzh := hu h1
    have A : glueLT p r z (y, h') := Or.inl (by rw [h1]; exact hlt)
    have B : glueLT p r z (u, h) := Or.inr ⟨h1, by rw [h1, if_neg hru]; exact hzh⟩
    have C : ¬ glueLT p r (y, h') z := by
      rintro (h'' | ⟨e, -⟩)
      · have h3 : (p y).2 < (p z.1).2 := h''
        rw [h1] at h3
        omega
      · exact huy ((e : y = z.1).trans h1).symm
    have D : ¬ glueLT p r (u, h) z := by
      rintro (h'' | ⟨-, h''⟩)
      · have h3 : (p u).2 < (p z.1).2 := h''
        rw [h1] at h3
        exact lt_irrefl _ h3
      · have h3 : if r u = true then z.2 < h else h < z.2 := h''
        rw [if_neg hru] at h3
        omega
    exact ⟨⟨fun _ => B, fun _ => A⟩, ⟨fun h => absurd h C, fun h => absurd h D⟩⟩
  · by_cases h2 : z.1 = y
    · have hzh := hy h2
      have A : ¬ glueLT p r z (y, h') := by
        rintro (h'' | ⟨-, h''⟩)
        · have h3 : (p z.1).2 < (p y).2 := h''
          rw [h2] at h3
          exact lt_irrefl _ h3
        · have h3 : if r z.1 = true then h' < z.2 else z.2 < h' := h''
          rw [h2, if_pos hc.down] at h3
          omega
      have B : ¬ glueLT p r z (u, h) := by
        rintro (h'' | ⟨e, -⟩)
        · have h3 : (p z.1).2 < (p u).2 := h''
          rw [h2] at h3
          omega
        · exact h1 e
      have C : glueLT p r (y, h') z :=
        Or.inr ⟨h2.symm, by
          show if r y = true then z.2 < h' else h' < z.2
          rw [if_pos hc.down]
          exact hzh⟩
      have D : glueLT p r (u, h) z := Or.inl (by
        show (p u).2 < (p z.1).2
        rw [h2]
        exact hlt)
      exact ⟨⟨fun h => absurd h A, fun h => absurd h B⟩, ⟨fun _ => D, fun _ => C⟩⟩
    · have ne1 : (p z.1).2 ≠ (p u).2 := fun e => h1 (hp (Prod.ext hz e))
      have ne2 : (p z.1).2 ≠ (p y).2 := fun e =>
        h2 (hp (Prod.ext (hz.trans hc.fst_eq.symm) e))
      have hb := hc.between z.1 hz
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rintro (h'' | ⟨e, -⟩)
        · have h3 : (p z.1).2 < (p y).2 := h''
          exact Or.inl (show (p z.1).2 < (p u).2 by omega)
        · exact absurd e h2
      · rintro (h'' | ⟨e, -⟩)
        · have h3 : (p z.1).2 < (p u).2 := h''
          exact Or.inl (show (p z.1).2 < (p y).2 by omega)
        · exact absurd e h1
      · rintro (h'' | ⟨e, -⟩)
        · have h3 : (p y).2 < (p z.1).2 := h''
          exact Or.inl (show (p u).2 < (p z.1).2 by omega)
        · exact absurd (e : y = z.1).symm h2
      · rintro (h'' | ⟨e, -⟩)
        · have h3 : (p u).2 < (p z.1).2 := h''
          exact Or.inl (show (p y).2 < (p z.1).2 by omega)
        · exact absurd (e : u = z.1).symm h1

omit [DecidableEq ι] [DecidableEq κ] in
/-- At a cup, a place below the end points on `u` and a place below the end points on `y` have
the same position among the other points of the glued strand. -/
theorem IsCup.glueLT_iff {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool} {u y : ι}
    (hc : IsCup p r u y) {h h' : ℕ} {z : ι × ℕ} (hz : (p z.1).1 = (p u).1)
    (hu : z.1 = u → h < z.2) (hy : z.1 = y → h' < z.2) :
    (glueLT p r z (y, h') ↔ glueLT p r z (u, h)) ∧
      (glueLT p r (y, h') z ↔ glueLT p r (u, h) z) := by
  have hlt := hc.snd_lt
  have huy : u ≠ y := fun e => by
    rw [e] at hlt
    exact lt_irrefl _ hlt
  have hru : ¬ r u = true := by
    rw [hc.up]
    exact Bool.false_ne_true
  by_cases h1 : z.1 = u
  · have hzh := hu h1
    have A : ¬ glueLT p r z (y, h') := by
      rintro (h'' | ⟨e, -⟩)
      · have h3 : (p z.1).2 < (p y).2 := h''
        rw [h1] at h3
        omega
      · exact huy (h1.symm.trans (e : z.1 = y))
    have B : ¬ glueLT p r z (u, h) := by
      rintro (h'' | ⟨-, h''⟩)
      · have h3 : (p z.1).2 < (p u).2 := h''
        rw [h1] at h3
        exact lt_irrefl _ h3
      · have h3 : if r z.1 = true then h < z.2 else z.2 < h := h''
        rw [h1, if_neg hru] at h3
        omega
    have C : glueLT p r (y, h') z := Or.inl (by
      show (p y).2 < (p z.1).2
      rw [h1]
      exact hlt)
    have D : glueLT p r (u, h) z :=
      Or.inr ⟨h1.symm, by
        show if r u = true then z.2 < h else h < z.2
        rw [if_neg hru]
        exact hzh⟩
    exact ⟨⟨fun h => absurd h A, fun h => absurd h B⟩, ⟨fun _ => D, fun _ => C⟩⟩
  · by_cases h2 : z.1 = y
    · have hzh := hy h2
      have A : glueLT p r z (y, h') :=
        Or.inr ⟨h2, by
          show if r z.1 = true then h' < z.2 else z.2 < h'
          rw [h2, if_pos hc.down]
          exact hzh⟩
      have B : glueLT p r z (u, h) := Or.inl (by
        show (p z.1).2 < (p u).2
        rw [h2]
        exact hlt)
      have C : ¬ glueLT p r (y, h') z := by
        rintro (h'' | ⟨-, h''⟩)
        · have h3 : (p y).2 < (p z.1).2 := h''
          rw [h2] at h3
          exact lt_irrefl _ h3
        · have h3 : if r y = true then z.2 < h' else h' < z.2 := h''
          rw [if_pos hc.down] at h3
          omega
      have D : ¬ glueLT p r (u, h) z := by
        rintro (h'' | ⟨e, -⟩)
        · have h3 : (p u).2 < (p z.1).2 := h''
          rw [h2] at h3
          omega
        · exact h1 (e : u = z.1).symm
      exact ⟨⟨fun _ => B, fun _ => A⟩, ⟨fun h => absurd h C, fun h => absurd h D⟩⟩
    · have ne1 : (p z.1).2 ≠ (p u).2 := fun e => h1 (hp (Prod.ext hz e))
      have ne2 : (p z.1).2 ≠ (p y).2 := fun e =>
        h2 (hp (Prod.ext (hz.trans hc.fst_eq.symm) e))
      have hb := hc.between z.1 hz
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rintro (h'' | ⟨e, -⟩)
        · have h3 : (p z.1).2 < (p y).2 := h''
          exact Or.inl (show (p z.1).2 < (p u).2 by omega)
        · exact absurd e h2
      · rintro (h'' | ⟨e, -⟩)
        · have h3 : (p z.1).2 < (p u).2 := h''
          exact Or.inl (show (p z.1).2 < (p y).2 by omega)
        · exact absurd e h1
      · rintro (h'' | ⟨e, -⟩)
        · have h3 : (p y).2 < (p z.1).2 := h''
          exact Or.inl (show (p u).2 < (p z.1).2 by omega)
        · exact absurd (e : y = z.1).symm h2
      · rintro (h'' | ⟨e, -⟩)
        · have h3 : (p u).2 < (p z.1).2 := h''
          exact Or.inl (show (p y).2 < (p z.1).2 by omega)
        · exact absurd (e : u = z.1).symm h1

section Toggle

variable {ι₀ : Type*} [DecidableEq ι₀] [Fintype ι] (f : ι → Option ι₀)

/-- The heights of the end points of a raw chord set on the strands `u` and `y`. -/
def heightsOn (u y : ι) (S : Finset (Sym2 (ι × ℕ))) : Finset ℕ :=
  ((Raw.points S).filter (fun z => z.1 = u ∨ z.1 = y)).image Prod.snd

omit [DecidableEq κ] [Fintype ι] in
/-- A raw chord set has no heights on the strands `u` and `y` exactly when none of its end points
lies on `u` or on `y`. -/
theorem heightsOn_eq_empty_iff {u y : ι} {S : Finset (Sym2 (ι × ℕ))} :
    heightsOn u y S = ∅ ↔ ∀ z ∈ Raw.points S, z.1 ≠ u ∧ z.1 ≠ y := by
  unfold heightsOn
  rw [Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  exact forall₂_congr fun z _ => not_or

omit [DecidableEq κ] in
/-- The sets of chords lying over a raw chord set when the strands `u` and `y` are deleted are
those lying over it that have no end point on `u` and `y`. -/
theorem rawLifts_delete (u y : ι) (T : Finset (Sym2 (ι₀ × ℕ))) :
    rawLifts (fun a => if a = u ∨ a = y then none else f a) T =
      (rawLifts f T).filter (fun S => heightsOn u y S = ∅) := by
  ext S
  rw [Finset.mem_filter, heightsOn_eq_empty_iff]
  have key : (∀ z ∈ Raw.points S, z.1 ≠ u ∧ z.1 ≠ y) →
      S.image (Sym2.map (Prod.map (fun a => if a = u ∨ a = y then none else f a) id)) =
        S.image (Sym2.map (Prod.map f id)) := by
    intro h
    refine Raw.image_map_congr fun z hz => ?_
    have := h z hz
    show ((if z.1 = u ∨ z.1 = y then none else f z.1), z.2) = (f z.1, z.2)
    rw [if_neg (by tauto)]
  constructor
  · intro hS
    have hno : ∀ z ∈ Raw.points S, z.1 ≠ u ∧ z.1 ≠ y := by
      intro z hz
      obtain ⟨j, hj, -⟩ := exists_of_mem_points_rawLifts _ hS hz
      by_contra hcon
      rw [if_pos (by tauto)] at hj
      exact Option.some_ne_none j hj.symm
    refine ⟨?_, hno⟩
    obtain ⟨h1, h2⟩ := (mem_rawLifts _).mp hS
    rw [key hno] at h2
    exact (mem_rawLifts f).mpr ⟨h1, h2⟩
  · rintro ⟨hS, hno⟩
    obtain ⟨h1, h2⟩ := (mem_rawLifts f).mp hS
    rw [← key hno] at h2
    exact (mem_rawLifts _).mpr ⟨h1, h2⟩

variable {f}

omit [DecidableEq κ] [DecidableEq ι₀] [Fintype ι] in
/-- Exchanging the places at the height `h` on two strands over the same strand does not change
the point that a point lies over. -/
theorem map_swap_of_eq {u y : ι} (hf : f u = f y) (h : ℕ) (z : ι × ℕ) :
    Prod.map f id (Equiv.swap ((u, h) : ι × ℕ) (y, h) z) = Prod.map f id z := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]
    exact Prod.ext hf.symm rfl
  · rw [h2]
    exact Prod.ext hf rfl
  · rfl

omit [DecidableEq κ] [Fintype ι] in
/-- Exchanging the places at the height `h` on the strands `u` and `y` keeps the height of every
point. -/
theorem snd_swap_apply (u y : ι) (h : ℕ) (z : ι × ℕ) :
    (Equiv.swap ((u, h) : ι × ℕ) (y, h) z).2 = z.2 := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]
  · rfl

omit [DecidableEq κ] [Fintype ι] in
/-- Exchanging the places at the height `h` on the strands `u` and `y` moves a point to one of
these two strands exactly when it lies on one of them. -/
theorem fst_swap_apply_mem (u y : ι) (h : ℕ) (z : ι × ℕ) :
    ((Equiv.swap ((u, h) : ι × ℕ) (y, h) z).1 = u ∨
      (Equiv.swap ((u, h) : ι × ℕ) (y, h) z).1 = y) ↔ (z.1 = u ∨ z.1 = y) := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]
    simp
  · rw [h2]
    simp
  · rfl

omit [DecidableEq κ] in
/-- Exchanging the places at one height on two strands over the same strand keeps a set of
chords lying over a raw chord set such a set. -/
theorem image_swap_mem_rawLifts {u y : ι} (hf : f u = f y) (h : ℕ)
    {T : Finset (Sym2 (ι₀ × ℕ))} {S : Finset (Sym2 (ι × ℕ))} (hS : S ∈ rawLifts f T) :
    S.image (Sym2.map (Equiv.swap ((u, h) : ι × ℕ) (y, h))) ∈ rawLifts f T := by
  obtain ⟨h1, h2⟩ := (mem_rawLifts f).mp hS
  refine (mem_rawLifts f).mpr ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (Sym2.map.injective (Equiv.injective _)), h1]
  · rw [Raw.image_image_map, ← h2]
    exact Raw.image_map_congr fun z _ => map_swap_of_eq hf h z

omit [DecidableEq κ] [Fintype ι] in
/-- Exchanging the places at the height `h` on the strands `u` and `y` keeps the heights of a raw
chord set on these two strands. -/
theorem heightsOn_image_swap (u y : ι) (h : ℕ) (S : Finset (Sym2 (ι × ℕ))) :
    heightsOn u y (S.image (Sym2.map (Equiv.swap ((u, h) : ι × ℕ) (y, h)))) =
      heightsOn u y S := by
  unfold heightsOn
  rw [Raw.points_image, Finset.filter_image, Finset.image_image]
  have e : (Raw.points S).filter (fun z => (Equiv.swap ((u, h) : ι × ℕ) (y, h) z).1 = u ∨
      (Equiv.swap ((u, h) : ι × ℕ) (y, h) z).1 = y) =
      (Raw.points S).filter (fun z => z.1 = u ∨ z.1 = y) :=
    Finset.filter_congr fun z _ => fst_swap_apply_mem u y h z
  rw [e]
  exact Finset.image_congr fun z _ => snd_swap_apply u y h z

omit [DecidableEq κ] [Fintype ι] in
/-- Exchanging the places at the height `h` on the strands `u` and `y` twice gives back the raw
chord set. -/
theorem image_swap_image_swap (u y : ι) (h : ℕ) (S : Finset (Sym2 (ι × ℕ))) :
    (S.image (Sym2.map (Equiv.swap ((u, h) : ι × ℕ) (y, h)))).image
      (Sym2.map (Equiv.swap ((u, h) : ι × ℕ) (y, h))) = S := by
  rw [Raw.image_image_map]
  exact Raw.image_map_eq_self fun z _ => Equiv.swap_apply_self _ _ z

omit [DecidableEq κ] in
/-- Let `u` and `y` be two strands over the same strand, and let a function of the sets of chords
lying over a raw chord set change its sign when one end point on `u`, chosen through its height
among the heights of the end points on `u` and `y`, is moved to `y`.  Then its sum over all these
sets is its sum over those without end point on `u` and `y`. -/
theorem sum_rawLifts_eq_sum_delete {M : Type*} [AddCommGroup M] {u y : ι} (huy : u ≠ y)
    (hf : f u = f y) {T : Finset (Sym2 (ι₀ × ℕ))} (hT : Raw.IsValid T) (sel : Finset ℕ → ℕ)
    (hsel : ∀ A : Finset ℕ, A.Nonempty → sel A ∈ A) (F : Finset (Sym2 (ι × ℕ)) → M)
    (hF : ∀ S ∈ rawLifts f T, (u, sel (heightsOn u y S)) ∈ Raw.points S →
      F (S.image (Sym2.map
        (Equiv.swap ((u, sel (heightsOn u y S)) : ι × ℕ) (y, sel (heightsOn u y S))))) = -F S) :
    ∑ S ∈ rawLifts f T, F S =
      ∑ S ∈ rawLifts (fun a => if a = u ∨ a = y then none else f a) T, F S := by
  rw [rawLifts_delete, ← Finset.sum_filter_add_sum_filter_not (rawLifts f T)
    (fun S => heightsOn u y S = ∅), add_eq_left]
  -- the chosen end point lies on exactly one of the two strands
  have hpt : ∀ S ∈ (rawLifts f T).filter (fun S => ¬ heightsOn u y S = ∅),
      ((u, sel (heightsOn u y S)) ∈ Raw.points S ∨ (y, sel (heightsOn u y S)) ∈ Raw.points S) ∧
      ¬ ((u, sel (heightsOn u y S)) ∈ Raw.points S ∧
        (y, sel (heightsOn u y S)) ∈ Raw.points S) := by
    intro S hS
    obtain ⟨hS, hne⟩ := Finset.mem_filter.mp hS
    have hmem := hsel _ (Finset.nonempty_iff_ne_empty.mpr hne)
    unfold heightsOn at hmem
    obtain ⟨z, hz, hzh⟩ := Finset.mem_image.mp hmem
    obtain ⟨hz, hz'⟩ := Finset.mem_filter.mp hz
    refine ⟨?_, ?_⟩
    · rcases hz' with e | e
      · left
        have : z = (u, sel (heightsOn u y S)) := Prod.ext e hzh
        rwa [← this]
      · right
        have : z = (y, sel (heightsOn u y S)) := Prod.ext e hzh
        rwa [← this]
    · rintro ⟨h1, h2⟩
      have := injOn_points_of_mem_rawLifts f hT hS (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2)
        (Prod.ext hf rfl)
      exact huy (Prod.mk.inj this).1
  refine Finset.sum_involution (fun S _ => S.image (Sym2.map
    (Equiv.swap ((u, sel (heightsOn u y S)) : ι × ℕ) (y, sel (heightsOn u y S))))) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hS', -⟩ := Finset.mem_filter.mp hS
    rcases (hpt S hS).1 with hu | hy
    · rw [hF S hS' hu, add_neg_cancel]
    · have hS'' := image_swap_mem_rawLifts hf (sel (heightsOn u y S)) hS'
      have hu' : (u, sel (heightsOn u y S)) ∈ Raw.points (S.image (Sym2.map
          (Equiv.swap ((u, sel (heightsOn u y S)) : ι × ℕ) (y, sel (heightsOn u y S))))) := by
        rw [Raw.points_image]
        refine Finset.mem_image.mpr ⟨_, hy, ?_⟩
        exact Equiv.swap_apply_right _ _
      have key := hF _ hS''
      rw [heightsOn_image_swap, image_swap_image_swap] at key
      rw [key hu', neg_add_cancel]
  · intro S hS _ heq
    have hP : (Raw.points S).image
        (Equiv.swap ((u, sel (heightsOn u y S)) : ι × ℕ) (y, sel (heightsOn u y S))) =
        Raw.points S := by
      rw [← Raw.points_image, heq]
    refine (hpt S hS).2 ⟨?_, ?_⟩
    · rcases (hpt S hS).1 with hu | hy
      · exact hu
      · rw [← hP]
        exact Finset.mem_image.mpr ⟨_, hy, Equiv.swap_apply_right _ _⟩
    · rcases (hpt S hS).1 with hu | hy
      · rw [← hP]
        exact Finset.mem_image.mpr ⟨_, hu, Equiv.swap_apply_left _ _⟩
      · exact hy
  · intro S hS
    obtain ⟨hS', hne⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_filter.mpr ⟨image_swap_mem_rawLifts hf _ hS', ?_⟩
    rw [heightsOn_image_swap]
    exact hne
  · intro S _
    show (S.image _).image _ = S
    rw [heightsOn_image_swap, image_swap_image_swap]

end Toggle

omit [DecidableEq ι] in
/-- Raising the heights on each strand by a constant is one-to-one. -/
theorem raise_injective (c : ι → ℕ) :
    Function.Injective (fun z : ι × ℕ => (z.1, z.2 + c z.1)) := by
  intro x y hxy
  have h1 : x.1 = y.1 := (Prod.mk.inj hxy).1
  have h2 : x.2 + c x.1 = y.2 + c y.1 := (Prod.mk.inj hxy).2
  rw [h1] at h2
  exact Prod.ext h1 (Nat.add_right_cancel h2)

variable (R : Type*) [CommRing R]

/-- Moving an end point of a raw chord set from a strand that is not turned to a free place on a
strand that is turned, or back, without changing its position on the glued strand, changes the
sign of the glued class. -/
theorem glue_of_ofRaw_image_move {U : Finset (Sym2 (ι × ℕ))} (hU : Raw.IsValid U)
    {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool) {z₀ z₁ : ι × ℕ}
    (hz₀ : z₀ ∈ Raw.points U) (hz₁ : z₁ ∉ Raw.points U) (hs : (p z₁.1).1 = (p z₀.1).1)
    (h : ∀ z ∈ Raw.points U, z ≠ z₀ → (p z.1).1 = (p z₀.1).1 →
      (glueLT p r z z₁ → glueLT p r z z₀) ∧ (glueLT p r z₁ z → glueLT p r z₀ z))
    (hr : r z₀.1 ≠ r z₁.1) :
    ChordAlgebra.glue R p r (ChordAlgebra.of R ι
        (ofRaw (U.image (Sym2.map (fun z => if z = z₀ then z₁ else z))))) =
      -ChordAlgebra.glue R p r (ChordAlgebra.of R ι (ofRaw U)) := by
  rw [ChordAlgebra.glue_of R hp, ChordAlgebra.glue_of R hp,
    glue_ofRaw_image_move hU hp r hz₀ hz₁ hs h, glueSign_ofRaw_image_move hU r hz₀ hz₁ hr,
    neg_smul]

/-- At a cap, moving the highest end point on the two strands of the cap from the strand going
up to the strand going down changes the sign of the glued class of a raw chord set stacked on a
diagram. -/
theorem glue_of_image_swap_mul_of_isCap {p : ι → κ × ℕ} (hp : Function.Injective p)
    {r : ι → Bool} {u y : ι} (hc : IsCap p r u y) {S : Finset (Sym2 (ι × ℕ))} {h₀ : ℕ}
    (hS : Raw.IsValid S)
    (hS' : Raw.IsValid (S.image (Sym2.map (Equiv.swap ((u, h₀) : ι × ℕ) (y, h₀)))))
    (hu : (u, h₀) ∈ Raw.points S) (hy : (y, h₀) ∉ Raw.points S)
    (hmax : ∀ z ∈ Raw.points S, z.1 = u ∨ z.1 = y → z.2 ≤ h₀) (E : Diagram ι) :
    ChordAlgebra.glue R p r (ChordAlgebra.of R ι
        (ofRaw (S.image (Sym2.map (Equiv.swap ((u, h₀) : ι × ℕ) (y, h₀)))) * E)) =
      -ChordAlgebra.glue R p r (ChordAlgebra.of R ι (ofRaw S * E)) := by
  set c := E.count with hc'
  set σ : ι × ℕ → ι × ℕ := fun z => (z.1, z.2 + c z.1) with hσ
  have hσinj : Function.Injective σ := raise_injective c
  have hcE : ∀ z ∈ Raw.points E.chords, z.2 < c z.1 := fun z hz =>
    (E.mem_points_iff z.1 z.2).mp hz
  set z₀ : ι × ℕ := (u, h₀ + c u) with hz₀
  set z₁ : ι × ℕ := (y, h₀ + c y) with hz₁
  set M : ι × ℕ → ι × ℕ := fun z => if z = z₀ then z₁ else z with hM
  have e1 : ofRaw S * E = ofRaw (E.chords ∪ S.image (Sym2.map σ)) := by
    rw [ofRaw_union_image_add hS E.isValid_chords c hcE, ofRaw_chords]
  have e2 : ofRaw (S.image (Sym2.map (Equiv.swap ((u, h₀) : ι × ℕ) (y, h₀)))) * E =
      ofRaw (E.chords ∪
        (S.image (Sym2.map (Equiv.swap ((u, h₀) : ι × ℕ) (y, h₀)))).image (Sym2.map σ)) := by
    rw [ofRaw_union_image_add hS' E.isValid_chords c hcE, ofRaw_chords]
  have e3 : E.chords ∪
      (S.image (Sym2.map (Equiv.swap ((u, h₀) : ι × ℕ) (y, h₀)))).image (Sym2.map σ) =
      (E.chords ∪ S.image (Sym2.map σ)).image (Sym2.map M) := by
    rw [Finset.image_union, Raw.image_image_map, Raw.image_image_map]
    congr 1
    · symm
      refine Raw.image_map_eq_self fun z hz => ?_
      have := hcE z hz
      simp only [hM]
      rw [if_neg]
      intro e
      rw [e] at this
      simp only [hz₀] at this
      omega
    · refine Raw.image_map_congr fun z hz => ?_
      simp only [Function.comp_apply, hM]
      by_cases hzu : z = (u, h₀)
      · rw [hzu, Equiv.swap_apply_left, if_pos rfl]
      · have hzy : z ≠ (y, h₀) := fun e => hy (e ▸ hz)
        rw [Equiv.swap_apply_of_ne_of_ne hzu hzy, if_neg]
        exact fun e => hzu (hσinj e)
  have hdisj : Disjoint (Raw.points E.chords) (Raw.points (S.image (Sym2.map σ))) := by
    rw [Raw.points_image, Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz'
    have := hcE _ hz
    simp only [hσ] at this
    omega
  have hU : Raw.IsValid (E.chords ∪ S.image (Sym2.map σ)) :=
    E.isValid_chords.union (hS.image hσinj.injOn) hdisj
  rw [e2, e3, e1]
  refine glue_of_ofRaw_image_move R hU hp r ?_ ?_ hc.fst_eq ?_ ?_
  · rw [Raw.points_union, Raw.points_image]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hu, rfl⟩)
  · rw [Raw.points_union, Raw.points_image, Finset.mem_union]
    rintro (h | h)
    · have := hcE _ h
      simp only [hz₁] at this
      omega
    · obtain ⟨w, hw, hw'⟩ := Finset.mem_image.mp h
      have : w = (y, h₀) := hσinj hw'
      exact hy (this ▸ hw)
  · intro z hz hne hzs
    refine ⟨(hc.glueLT_iff hp hzs ?_ ?_).1.mp, (hc.glueLT_iff hp hzs ?_ ?_).2.mp⟩
    all_goals
      rw [Raw.points_union, Raw.points_image, Finset.mem_union] at hz
      intro hz1
    · rcases hz with h | h
      · have := hcE _ h
        rw [hz1] at this
        omega
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
        have hw1 : w.1 = u := hz1
        have hle := hmax w hw (Or.inl hw1)
        have hne' : w.2 ≠ h₀ := fun e => hne (by
          have : w = (u, h₀) := Prod.ext hw1 e
          rw [this])
        show w.2 + c w.1 < h₀ + c u
        rw [hw1]
        omega
    · rcases hz with h | h
      · have := hcE _ h
        rw [hz1] at this
        omega
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
        have hw1 : w.1 = y := hz1
        have hle := hmax w hw (Or.inr hw1)
        have hne' : w.2 ≠ h₀ := fun e => hy (by
          have : w = (y, h₀) := Prod.ext hw1 e
          rw [← this]
          exact hw)
        show w.2 + c w.1 < h₀ + c y
        rw [hw1]
        omega
    · rcases hz with h | h
      · have := hcE _ h
        rw [hz1] at this
        omega
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
        have hw1 : w.1 = u := hz1
        have hle := hmax w hw (Or.inl hw1)
        have hne' : w.2 ≠ h₀ := fun e => hne (by
          have : w = (u, h₀) := Prod.ext hw1 e
          rw [this])
        show w.2 + c w.1 < h₀ + c u
        rw [hw1]
        omega
    · rcases hz with h | h
      · have := hcE _ h
        rw [hz1] at this
        omega
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
        have hw1 : w.1 = y := hz1
        have hle := hmax w hw (Or.inr hw1)
        have hne' : w.2 ≠ h₀ := fun e => hy (by
          have : w = (y, h₀) := Prod.ext hw1 e
          rw [← this]
          exact hw)
        show w.2 + c w.1 < h₀ + c y
        rw [hw1]
        omega
  · show r u ≠ r y
    rw [hc.up, hc.down]
    exact Bool.false_ne_true

/-- At a cup, moving the lowest end point on the two strands of the cup from the strand going
up to the strand going down changes the sign of the glued class of a diagram stacked on a raw
chord set. -/
theorem glue_of_mul_image_swap_of_isCup {p : ι → κ × ℕ} (hp : Function.Injective p)
    {r : ι → Bool} {u y : ι} (hc : IsCup p r u y) {S : Finset (Sym2 (ι × ℕ))} {h₀ : ℕ}
    (hS : Raw.IsValid S)
    (hS' : Raw.IsValid (S.image (Sym2.map (Equiv.swap ((u, h₀) : ι × ℕ) (y, h₀)))))
    (hu : (u, h₀) ∈ Raw.points S) (hy : (y, h₀) ∉ Raw.points S)
    (hmin : ∀ z ∈ Raw.points S, z.1 = u ∨ z.1 = y → h₀ ≤ z.2) (E : Diagram ι) :
    ChordAlgebra.glue R p r (ChordAlgebra.of R ι
        (E * ofRaw (S.image (Sym2.map (Equiv.swap ((u, h₀) : ι × ℕ) (y, h₀)))))) =
      -ChordAlgebra.glue R p r (ChordAlgebra.of R ι (E * ofRaw S)) := by
  obtain ⟨H, hH⟩ := exists_forall_snd_lt S
  set σ : ι × ℕ → ι × ℕ := fun z => (z.1, z.2 + H) with hσ
  have hσinj : Function.Injective σ := shift_injective H
  have hH' : ∀ z ∈ Raw.points (S.image (Sym2.map (Equiv.swap ((u, h₀) : ι × ℕ) (y, h₀)))),
      z.2 < H := by
    intro z hz
    rw [Raw.points_image] at hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [snd_swap_apply]
    exact hH w hw
  have hh₀ : h₀ < H := hH _ hu
  set M : ι × ℕ → ι × ℕ := fun z => if z = (u, h₀) then (y, h₀) else z with hM
  have e1 : E * ofRaw S = ofRaw (S ∪ E.chords.image (Sym2.map σ)) := by
    rw [ofRaw_union_image_add E.isValid_chords hS (fun _ => H) hH, ofRaw_chords]
  have e2 : E * ofRaw (S.image (Sym2.map (Equiv.swap ((u, h₀) : ι × ℕ) (y, h₀)))) =
      ofRaw (S.image (Sym2.map (Equiv.swap ((u, h₀) : ι × ℕ) (y, h₀))) ∪
        E.chords.image (Sym2.map σ)) := by
    rw [ofRaw_union_image_add E.isValid_chords hS' (fun _ => H) hH', ofRaw_chords]
  have e3 : S.image (Sym2.map (Equiv.swap ((u, h₀) : ι × ℕ) (y, h₀))) ∪
      E.chords.image (Sym2.map σ) = (S ∪ E.chords.image (Sym2.map σ)).image (Sym2.map M) := by
    rw [Finset.image_union]
    congr 1
    · refine Raw.image_map_congr fun z hz => ?_
      simp only [hM]
      by_cases hzu : z = (u, h₀)
      · rw [hzu, Equiv.swap_apply_left, if_pos rfl]
      · have hzy : z ≠ (y, h₀) := fun e => hy (e ▸ hz)
        rw [Equiv.swap_apply_of_ne_of_ne hzu hzy, if_neg hzu]
    · symm
      refine Raw.image_map_eq_self fun z hz => ?_
      rw [Raw.points_image] at hz
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
      simp only [hM]
      rw [if_neg]
      intro e
      have : w.2 + H = h₀ := (Prod.mk.inj e).2
      omega
  have hdisj : Disjoint (Raw.points S) (Raw.points (E.chords.image (Sym2.map σ))) := by
    rw [Raw.points_image, Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz'
    have := hH _ hz
    simp only [hσ] at this
    omega
  have hU : Raw.IsValid (S ∪ E.chords.image (Sym2.map σ)) :=
    hS.union (E.isValid_chords.image hσinj.injOn) hdisj
  rw [e2, e3, e1]
  refine glue_of_ofRaw_image_move R hU hp r ?_ ?_ hc.fst_eq ?_ ?_
  · rw [Raw.points_union]
    exact Finset.mem_union_left _ hu
  · rw [Raw.points_union, Raw.points_image, Finset.mem_union]
    rintro (h | h)
    · exact hy h
    · obtain ⟨w, _, hw'⟩ := Finset.mem_image.mp h
      have : w.2 + H = h₀ := (Prod.mk.inj hw').2
      omega
  · intro z hz hne hzs
    refine ⟨(hc.glueLT_iff hp hzs ?_ ?_).1.mp, (hc.glueLT_iff hp hzs ?_ ?_).2.mp⟩
    all_goals
      rw [Raw.points_union, Raw.points_image, Finset.mem_union] at hz
      intro hz1
    · rcases hz with h | h
      · have hle := hmin z h (Or.inl hz1)
        have hne' : z.2 ≠ h₀ := fun e => hne (Prod.ext hz1 e)
        omega
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
        show h₀ < w.2 + H
        omega
    · rcases hz with h | h
      · have hle := hmin z h (Or.inr hz1)
        have hne' : z.2 ≠ h₀ := fun e => hy (by
          have : z = (y, h₀) := Prod.ext hz1 e
          rw [← this]
          exact h)
        omega
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
        show h₀ < w.2 + H
        omega
    · rcases hz with h | h
      · have hle := hmin z h (Or.inl hz1)
        have hne' : z.2 ≠ h₀ := fun e => hne (Prod.ext hz1 e)
        omega
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
        show h₀ < w.2 + H
        omega
    · rcases hz with h | h
      · have hle := hmin z h (Or.inr hz1)
        have hne' : z.2 ≠ h₀ := fun e => hy (by
          have : z = (y, h₀) := Prod.ext hz1 e
          rw [← this]
          exact h)
        omega
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
        show h₀ < w.2 + H
        omega
  · show r u ≠ r y
    rw [hc.up, hc.down]
    exact Bool.false_ne_true

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι κ ι₀ : Type*} [DecidableEq ι] [DecidableEq κ]
  [DecidableEq ι₀] [Fintype ι]

/-- The rule for caps, for the classes of diagrams. -/
theorem glue_pull_of_mul_of_of_isCap {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {u y : ι} (hc : IsCap p r u y) {f : ι → Option ι₀} (hf : f u = f y) (T : Diagram ι₀)
    (E : Diagram ι) :
    glue R p r (pull R f (of R ι₀ T) * of R ι E) =
      glue R p r (pull R (fun a => if a = u ∨ a = y then none else f a) (of R ι₀ T) *
        of R ι E) := by
  have huy : u ≠ y := fun e => by
    have := hc.snd_lt
    rw [e] at this
    exact lt_irrefl _ this
  rw [pull_of, pull_of, sum_map_lifts, sum_map_lifts, Finset.sum_mul, Finset.sum_mul, map_sum,
    map_sum]
  refine sum_rawLifts_eq_sum_delete huy hf T.isValid_chords (fun A => A.sup id) ?_
    (fun S => glue R p r (of R ι (ofRaw S) * of R ι E)) ?_
  · intro A hA
    obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_sup A hA id
    rw [e]
    exact hi
  · intro S hS hu
    have hSv := isValid_of_mem_rawLifts f T.isValid_chords hS
    have hSv' := isValid_of_mem_rawLifts f T.isValid_chords
      (image_swap_mem_rawLifts hf ((heightsOn u y S).sup id) hS)
    have hy : (y, (heightsOn u y S).sup id) ∉ Raw.points S := by
      intro hy
      have := injOn_points_of_mem_rawLifts f T.isValid_chords hS (Finset.mem_coe.mpr hu)
        (Finset.mem_coe.mpr hy) (Prod.ext hf rfl)
      exact huy (Prod.mk.inj this).1
    have hmax : ∀ z ∈ Raw.points S, z.1 = u ∨ z.1 = y → z.2 ≤ (heightsOn u y S).sup id := by
      intro z hz hz'
      exact Finset.le_sup (f := id)
        (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hz'⟩, rfl⟩)
    show glue R p r (of R ι (ofRaw _) * of R ι E) = -glue R p r (of R ι (ofRaw S) * of R ι E)
    rw [← map_mul, ← map_mul]
    exact glue_of_image_swap_mul_of_isCap R hp hc hSv hSv' hu hy hmax E

/-- The rule for caps: under a gluing, an upper factor that is cabled along the two strands of a
cap may be replaced by the same factor with these two strands deleted. -/
theorem glue_pull_mul_of_isCap {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {u y : ι} (hc : IsCap p r u y) {f : ι → Option ι₀} (hf : f u = f y) (C : ChordAlgebra R ι₀)
    (X : ChordAlgebra R ι) :
    glue R p r (pull R f C * X) =
      glue R p r (pull R (fun a => if a = u ∨ a = y then none else f a) C * X) := by
  have hC : C ∈ Submodule.span R (Set.range (of R ι₀)) := by
    rw [span_range_of]
    exact Submodule.mem_top
  have hX : X ∈ Submodule.span R (Set.range (of R ι)) := by
    rw [span_range_of]
    exact Submodule.mem_top
  induction hC, hX using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨T, rfl⟩ := hx
    obtain ⟨E, rfl⟩ := hy
    exact glue_pull_of_mul_of_of_isCap R hp hc hf T E
  | zero_left y hy => simp only [map_zero, zero_mul]
  | zero_right x hx => simp only [mul_zero]
  | add_left x y z _ _ _ h1 h2 => simp only [map_add, add_mul, h1, h2]
  | add_right x y z _ _ _ h1 h2 => simp only [map_add, mul_add, h1, h2]
  | smul_left c x y _ _ h1 => simp only [map_smul, smul_mul_assoc, h1]
  | smul_right c x y _ _ h1 => simp only [map_smul, mul_smul_comm, h1]

/-- The rule for cups, for the classes of diagrams. -/
theorem glue_of_mul_pull_of_of_isCup {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {u y : ι} (hc : IsCup p r u y) {f : ι → Option ι₀} (hf : f u = f y) (E : Diagram ι)
    (T : Diagram ι₀) :
    glue R p r (of R ι E * pull R f (of R ι₀ T)) =
      glue R p r (of R ι E *
        pull R (fun a => if a = u ∨ a = y then none else f a) (of R ι₀ T)) := by
  have huy : u ≠ y := fun e => by
    have := hc.snd_lt
    rw [e] at this
    exact lt_irrefl _ this
  rw [pull_of, pull_of, sum_map_lifts, sum_map_lifts, Finset.mul_sum, Finset.mul_sum, map_sum,
    map_sum]
  refine sum_rawLifts_eq_sum_delete huy hf T.isValid_chords
    (fun A => if hA : A.Nonempty then A.min' hA else 0) ?_
    (fun S => glue R p r (of R ι E * of R ι (ofRaw S))) ?_
  · intro A hA
    rw [dif_pos hA]
    exact Finset.min'_mem A hA
  · intro S hS hu
    set h₀ := (fun A : Finset ℕ => if hA : A.Nonempty then A.min' hA else 0) (heightsOn u y S)
      with hh₀
    have hSv := isValid_of_mem_rawLifts f T.isValid_chords hS
    have hSv' := isValid_of_mem_rawLifts f T.isValid_chords (image_swap_mem_rawLifts hf h₀ hS)
    have hy : (y, h₀) ∉ Raw.points S := by
      intro hy
      have := injOn_points_of_mem_rawLifts f T.isValid_chords hS (Finset.mem_coe.mpr hu)
        (Finset.mem_coe.mpr hy) (Prod.ext hf rfl)
      exact huy (Prod.mk.inj this).1
    have hmin : ∀ z ∈ Raw.points S, z.1 = u ∨ z.1 = y → h₀ ≤ z.2 := by
      intro z hz hz'
      have hmem : z.2 ∈ heightsOn u y S :=
        Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hz'⟩, rfl⟩
      simp only [hh₀]
      rw [dif_pos ⟨z.2, hmem⟩]
      exact Finset.min'_le _ _ hmem
    show glue R p r (of R ι E * of R ι (ofRaw _)) = -glue R p r (of R ι E * of R ι (ofRaw S))
    rw [← map_mul, ← map_mul]
    exact glue_of_mul_image_swap_of_isCup R hp hc hSv hSv' hu hy hmin E

/-- The rule for cups: under a gluing, a lower factor that is cabled along the two strands of a
cup may be replaced by the same factor with these two strands deleted. -/
theorem glue_mul_pull_of_isCup {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {u y : ι} (hc : IsCup p r u y) {f : ι → Option ι₀} (hf : f u = f y) (X : ChordAlgebra R ι)
    (C : ChordAlgebra R ι₀) :
    glue R p r (X * pull R f C) =
      glue R p r (X * pull R (fun a => if a = u ∨ a = y then none else f a) C) := by
  have hC : C ∈ Submodule.span R (Set.range (of R ι₀)) := by
    rw [span_range_of]
    exact Submodule.mem_top
  have hX : X ∈ Submodule.span R (Set.range (of R ι)) := by
    rw [span_range_of]
    exact Submodule.mem_top
  induction hX, hC using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨E, rfl⟩ := hx
    obtain ⟨T, rfl⟩ := hy
    exact glue_of_mul_pull_of_of_isCup R hp hc hf E T
  | zero_left y hy => simp only [zero_mul]
  | zero_right x hx => simp only [map_zero, mul_zero]
  | add_left x y z _ _ _ h1 h2 => simp only [map_add, add_mul, h1, h2]
  | add_right x y z _ _ _ h1 h2 => simp only [map_add, mul_add, h1, h2]
  | smul_left c x y _ _ h1 => simp only [map_smul, smul_mul_assoc, h1]
  | smul_right c x y _ _ h1 => simp only [map_smul, mul_smul_comm, h1]

end ChordAlgebra

namespace CompletedChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι κ ι₀ : Type*} [DecidableEq ι] [DecidableEq κ]
  [DecidableEq ι₀] [Fintype ι]

/-- The rule for caps, on the completed algebras: under a gluing, an upper factor that is cabled
along the two strands of a cap may be replaced by the same factor with these two strands
deleted. -/
theorem glue_pull_mul_of_isCap {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {u y : ι} (hc : IsCap p r u y) {f : ι → Option ι₀} (hf : f u = f y)
    (C : CompletedChordAlgebra R ι₀) (X : CompletedChordAlgebra R ι) :
    glue R p r (pull R f C * X) =
      glue R p r (pull R (fun a => if a = u ∨ a = y then none else f a) C * X) := by
  apply GradedCompletion.ext
  intro d
  rw [component_glue, component_glue, GradedCompletion.component_mul,
    GradedCompletion.component_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [component_pull, component_pull]
  exact ChordAlgebra.glue_pull_mul_of_isCap R hp hc hf _ _

/-- The rule for cups, on the completed algebras: under a gluing, a lower factor that is cabled
along the two strands of a cup may be replaced by the same factor with these two strands
deleted. -/
theorem glue_mul_pull_of_isCup {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {u y : ι} (hc : IsCup p r u y) {f : ι → Option ι₀} (hf : f u = f y)
    (X : CompletedChordAlgebra R ι) (C : CompletedChordAlgebra R ι₀) :
    glue R p r (X * pull R f C) =
      glue R p r (X * pull R (fun a => if a = u ∨ a = y then none else f a) C) := by
  apply GradedCompletion.ext
  intro d
  rw [component_glue, component_glue, GradedCompletion.component_mul,
    GradedCompletion.component_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [component_pull, component_pull]
  exact ChordAlgebra.glue_mul_pull_of_isCup R hp hc hf _ _

end CompletedChordAlgebra

end StrandChord
