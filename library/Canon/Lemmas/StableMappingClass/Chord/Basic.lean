/-
Chords on a cyclically ordered set with a group action: the combinatorics of arcs on a surface.
-/
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Preorder.Finite

/-!
# Chord surfaces

The lifts to the universal cover of the marked boundary points of a compact surface form a set
with a cyclic order and a free action of the fundamental group.  We cut the cyclic order open to a
linear one, so that `Between` is a Boolean combination of inequalities, and we keep surfaces and
their pieces inside one ambient set: a chord surface is a subgroup `H` with a subset `Q`.

## Main definitions

* `Between`, `Linked`, `Crosses`: the cyclic order and separation of chords.
* `IsActing`, `IsSystem`, `IsPolygonal`, `IsSurface`: the axioms.
* `IsRegion`, `regionGroup`: the pieces of the surface cut along a system.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]

/-- In the cyclic order underlying the linear one, `b` lies strictly between `a` and `c`. -/
def Between (a b c : P) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

/-- The pairs `a, b` and `c, d` separate each other in the cyclic order. -/
def Linked (a b c d : P) : Prop :=
  (Between a c b ∧ Between b d a) ∨ (Between a d b ∧ Between b c a)

/-- Two chords cross when their pairs of ends separate each other. -/
def Crosses (c d : Sym2 P) : Prop :=
  ∃ a b e f, c = s(a, b) ∧ d = s(e, f) ∧ Linked a b e f

/-- The translate of a chord by a group element. -/
def translate (g : π) : Sym2 P → Sym2 P :=
  Sym2.map (g • ·)

/-- `y` follows `x` immediately in `Q`. -/
def IsNext (Q : Set P) (x y : P) : Prop :=
  x ∈ Q ∧ y ∈ Q ∧ x ≠ y ∧ ∀ z ∈ Q, ¬Between x z y

/-- A chord with points of `Q` strictly on both sides. -/
def IsEssential (Q : Set P) (c : Sym2 P) : Prop :=
  ∀ x y, c = s(x, y) → ∃ z ∈ Q, Between x z y

/-- The points of `Q` after `x` and before `y` that no chord of `E` hides from the chord `xy`. -/
def face (Q : Set P) (E : Set (Sym2 P)) (x y : P) : Set P :=
  {z | z ∈ Q ∧ Between x z y ∧ ∀ u v, s(u, v) ∈ E → Between u z v →
    Between u x v ∨ Between u y v ∨ (u = x ∧ v = y)}

/-- A torsion-free group acting freely and preserving the cyclic order. -/
structure IsActing (H : Subgroup π) (Q : Set P) : Prop where
  /-- The group preserves the points. -/
  smul_mem : ∀ g ∈ H, ∀ x ∈ Q, g • x ∈ Q
  /-- The action is free. -/
  eq_one_of_smul_eq : ∀ g ∈ H, ∀ x ∈ Q, g • x = x → g = 1
  /-- The group has no torsion. -/
  eq_one_of_pow_eq_one : ∀ g ∈ H, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1
  /-- The action preserves the cyclic order. -/
  between_smul : ∀ g ∈ H, ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
    Between a b c → Between (g • a) (g • b) (g • c)

/-- An invariant set of pairwise non-crossing chords with finitely many orbits. -/
structure IsSystem (H : Subgroup π) (Q : Set P) (E : Set (Sym2 P)) : Prop where
  /-- The ends of the chords are points of the surface. -/
  mem : ∀ x y, s(x, y) ∈ E → x ∈ Q
  /-- The two ends of a chord differ. -/
  ne : ∀ x y, s(x, y) ∈ E → x ≠ y
  /-- No two chords cross. -/
  not_crosses : ∀ c ∈ E, ∀ d ∈ E, ¬Crosses c d
  /-- Translates of chords are chords. -/
  translate_mem : ∀ g ∈ H, ∀ c ∈ E, translate g c ∈ E
  /-- There are finitely many orbits of chords. -/
  finite_orbits : ∃ F : Finset (Sym2 P), ∀ c ∈ E, ∃ g ∈ H, ∃ d ∈ F, translate g d = c

/-- A system that contains the boundary and cuts the surface into finite polygons along a tree. -/
structure IsPolygonal (H : Subgroup π) (Q : Set P) (E : Set (Sym2 P)) : Prop
    extends IsSystem H Q E where
  /-- Every point is followed by another along a chord, unless it is the only one. -/
  exists_next : ∀ x ∈ Q, ∀ z ∈ Q, z ≠ x → ∃ y, IsNext Q x y ∧ s(x, y) ∈ E
  /-- Every point is preceded by another along a chord, unless it is the only one. -/
  exists_prev : ∀ x ∈ Q, ∀ z ∈ Q, z ≠ x → ∃ y, IsNext Q y x ∧ s(y, x) ∈ E
  /-- Finitely many chords separate two points. -/
  finite_crosses : ∀ x ∈ Q, ∀ y ∈ Q, {c ∈ E | Crosses c s(x, y)}.Finite
  /-- Every face is finite. -/
  finite_face : ∀ x y, s(x, y) ∈ E → (face Q E x y).Finite

/-- A chord surface: the combinatorial model of a compact surface, all of whose boundary circles
carry marked points. -/
structure IsSurface (H : Subgroup π) (Q : Set P) : Prop extends IsActing H Q where
  /-- There is a marked point. -/
  nonempty : Q.Nonempty
  /-- There are finitely many orbits of marked points. -/
  finite_orbits : ∃ F : Finset P, ∀ x ∈ Q, ∃ g ∈ H, ∃ y ∈ F, g • y = x
  /-- Some polygonal system exists. -/
  exists_polygonal : ∃ E, IsPolygonal H Q E

/-- A region of `Q` cut along `E`: a maximal set of points no two of which are separated. -/
def IsRegion (Q : Set P) (E : Set (Sym2 P)) (R : Set P) : Prop :=
  Maximal (fun S => S ⊆ Q ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ E, ¬Crosses c s(a, b)) R

/-- The elements of `H` that preserve `R`. -/
def regionGroup (H : Subgroup π) (R : Set P) : Subgroup π where
  carrier := {g | g ∈ H ∧ ∀ x, g • x ∈ R ↔ x ∈ R}
  one_mem' := ⟨H.one_mem, fun x => by rw [one_smul]⟩
  mul_mem' {g k} hg hk := ⟨H.mul_mem hg.1 hk.1, fun x => by rw [mul_smul, hg.2, hk.2]⟩
  inv_mem' {g} hg := ⟨H.inv_mem hg.1, fun x => by rw [← hg.2 (g⁻¹ • x), smul_inv_smul]⟩

/-! ### The cyclic order -/

variable {a b c d e f : P}

/-- `Between` is invariant under rotation. -/
theorem Between.rotate (h : Between a b c) : Between b c a := by
  grind [Between]

/-- The three points of a `Between` are different. -/
theorem Between.ne_left (h : Between a b c) : a ≠ b := by
  grind [Between]

/-- The three points of a `Between` are different. -/
theorem Between.ne_right (h : Between a b c) : b ≠ c := by
  grind [Between]

/-- The three points of a `Between` are different. -/
theorem Between.ne_outer (h : Between a b c) : a ≠ c := by
  grind [Between]

/-- `Between` is antisymmetric. -/
theorem Between.asymm (h : Between a b c) : ¬Between c b a := by
  grind [Between]

/-- Of three different points, the middle one is on one of the two sides. -/
theorem between_total (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Between a b c ∨ Between c b a := by
  grind [Between]

/-- `Between` is transitive. -/
theorem Between.trans (h : Between a b c) (h' : Between a c d) : Between a b d := by
  grind [Between]

/-- Linking does not depend on the order of the first pair. -/
theorem linked_swap_left : Linked b a c d ↔ Linked a b c d := by
  grind [Linked]

/-- Linking does not depend on the order of the second pair. -/
theorem linked_swap_right : Linked a b d c ↔ Linked a b c d := by
  grind [Linked]

/-- Linking is symmetric. -/
theorem linked_comm : Linked c d a b ↔ Linked a b c d := by
  grind [Linked, Between]

/-- Crossing of chords given by their ends. -/
theorem crosses_mk : Crosses s(a, b) s(c, d) ↔ Linked a b c d := by
  refine ⟨?_, fun h => ⟨a, b, c, d, rfl, rfl, h⟩⟩
  rintro ⟨a', b', c', d', h₁, h₂, h⟩
  rcases Sym2.eq_iff.mp h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.mp h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact linked_swap_right.mp h
  · exact linked_swap_left.mp h
  · exact linked_swap_left.mp (linked_swap_right.mp h)

/-- Crossing is symmetric. -/
theorem crosses_comm {c d : Sym2 P} : Crosses c d ↔ Crosses d c := by
  induction c using Sym2.ind with
  | h a b =>
    induction d using Sym2.ind with
    | h e f => rw [crosses_mk, crosses_mk, linked_comm]

/-- A chord with one side empty in `Q` crosses nothing in `Q`. -/
theorem IsNext.not_crosses {Q : Set P} (h : IsNext Q a b) (hc : c ∈ Q) (hd : d ∈ Q) :
    ¬Crosses s(a, b) s(c, d) := by
  rw [crosses_mk]
  rintro (⟨h₁, -⟩ | ⟨h₁, -⟩)
  exacts [h.2.2.2 c hc h₁, h.2.2.2 d hd h₁]

/-- A point has at most one successor. -/
theorem IsNext.right_unique {Q : Set P} (h : IsNext Q a b) (h' : IsNext Q a c) : b = c := by
  by_contra hne
  rcases between_total h.2.2.1 hne h'.2.2.1 with k | k
  · exact h'.2.2.2 b h.2.1 k
  · exact h.2.2.2 c h'.2.1 (Between.rotate (Between.rotate k))

/-- A point has at most one predecessor. -/
theorem IsNext.left_unique {Q : Set P} (h : IsNext Q b a) (h' : IsNext Q c a) : b = c := by
  by_contra hne
  rcases between_total (Ne.symm h.2.2.1) hne (Ne.symm h'.2.2.1) with k | k
  · exact h.2.2.2 c h'.1 k.rotate
  · exact h'.2.2.2 b h.1 k

/-! ### Translates -/

section Translate

omit [LinearOrder P]

/-- The translate of a chord given by its ends. -/
@[simp]
theorem translate_mk (g : π) (x y : P) : translate g s(x, y) = s(g • x, g • y) :=
  rfl

/-- Translating by `1` does nothing. -/
@[simp]
theorem translate_one (c : Sym2 P) : translate (1 : π) c = c := by
  induction c using Sym2.ind with
  | h a b => simp

/-- Translations compose. -/
theorem translate_mul (g k : π) (c : Sym2 P) :
    translate (g * k) c = translate g (translate k c) := by
  induction c using Sym2.ind with
  | h a b => simp [mul_smul]

/-- Translating back and forth. -/
@[simp]
theorem translate_inv_translate (g : π) (c : Sym2 P) : translate g⁻¹ (translate g c) = c := by
  rw [← translate_mul, inv_mul_cancel, translate_one]

end Translate

namespace IsActing

variable {H : Subgroup π} {Q : Set P} (hA : IsActing H Q)

include hA

/-- The action preserves and reflects the cyclic order. -/
theorem between_smul_iff {g : π} (hg : g ∈ H) (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) :
    Between (g • a) (g • b) (g • c) ↔ Between a b c := by
  refine ⟨fun h => ?_, hA.between_smul g hg a ha b hb c hc⟩
  simpa using hA.between_smul g⁻¹ (H.inv_mem hg) _ (hA.smul_mem g hg a ha) _
    (hA.smul_mem g hg b hb) _ (hA.smul_mem g hg c hc) h

/-- The action preserves linking. -/
theorem linked_smul_iff {g : π} (hg : g ∈ H) (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q)
    (hd : d ∈ Q) : Linked (g • a) (g • b) (g • c) (g • d) ↔ Linked a b c d := by
  simp only [Linked, hA.between_smul_iff hg, ha, hb, hc, hd]

/-- The action preserves crossing. -/
theorem crosses_translate_iff {g : π} (hg : g ∈ H) (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q)
    (hd : d ∈ Q) :
    Crosses (translate g s(a, b)) (translate g s(c, d)) ↔ Crosses s(a, b) s(c, d) := by
  simp only [translate_mk, crosses_mk, hA.linked_smul_iff hg ha hb hc hd]

/-- Two group elements agree when they send a point of `Q` to the same place. -/
theorem eq_of_smul_eq {g k : π} (hg : g ∈ H) (hk : k ∈ H) {x : P} (hx : x ∈ Q)
    (h : g • x = k • x) : g = k := by
  have h1 : (k⁻¹ * g) • x = x := by rw [mul_smul, h, inv_smul_smul]
  exact (inv_mul_eq_one.mp (hA.eq_one_of_smul_eq _ (H.mul_mem (H.inv_mem hk) hg) x hx h1)).symm

/-- Only finitely many group elements send a given point into a given finite set. -/
theorem finite_setOf_smul_mem {x : P} (hx : x ∈ Q) {S : Set P} (hS : S.Finite) :
    {g : π | g ∈ H ∧ g • x ∈ S}.Finite :=
  hS.of_injOn (f := fun g => g • x) (fun _ hg => hg.2)
    fun _ hg _ hk h => hA.eq_of_smul_eq hg.1 hk.1 hx h

end IsActing

namespace IsSystem

variable {H : Subgroup π} {Q : Set P} {E : Set (Sym2 P)} (hE : IsSystem H Q E)

include hE

/-- Both ends of a chord of a system are points of the surface. -/
theorem mem_right {x y : P} (h : s(x, y) ∈ E) : y ∈ Q :=
  hE.mem y x (Sym2.eq_swap ▸ h)

/-- Two chords of a system do not link. -/
theorem not_linked (h₁ : s(a, b) ∈ E) (h₂ : s(c, d) ∈ E) : ¬Linked a b c d :=
  fun h => hE.not_crosses _ h₁ _ h₂ (crosses_mk.mpr h)

/-- Finitely many chords of a system end at a given point. -/
theorem finite_setOf_mem (hA : IsActing H Q) (x : P) : {y | s(x, y) ∈ E}.Finite := by
  classical
  obtain ⟨F, hF⟩ := hE.finite_orbits
  let K : Set π := ⋃ z ∈ {z : P | z ∈ Q ∧ ∃ d ∈ F, z ∈ d}, {g | g ∈ H ∧ g • z ∈ ({x} : Set P)}
  have hz : {z : P | z ∈ Q ∧ ∃ d ∈ F, z ∈ d}.Finite :=
    (F.finite_toSet.biUnion fun d _ =>
      (d.toFinset.finite_toSet : (d.toFinset : Set P).Finite)).subset
      fun z ⟨_, d, hd, hzd⟩ => Set.mem_biUnion hd (by simpa using hzd)
  have hK : K.Finite :=
      hz.biUnion fun z hz => hA.finite_setOf_smul_mem hz.1 (Set.finite_singleton x)
  refine (hK.biUnion fun g _ => (hz.image (g • ·))).subset fun y hy => ?_
  obtain ⟨g, hg, d, hd, hgd⟩ := hF _ hy
  induction d using Sym2.ind with
  | h p q =>
    rw [translate_mk] at hgd
    have hp : p ∈ Q := by
      have := hA.smul_mem g⁻¹ (H.inv_mem hg)
      rcases Sym2.eq_iff.mp hgd with ⟨e1, -⟩ | ⟨e1, -⟩
      · simpa [← e1] using this x (hE.mem x y hy)
      · simpa [← e1] using this y (hE.mem_right hy)
    have hq : q ∈ Q := by
      have := hA.smul_mem g⁻¹ (H.inv_mem hg)
      rcases Sym2.eq_iff.mp hgd with ⟨-, e2⟩ | ⟨-, e2⟩
      · simpa [← e2] using this y (hE.mem_right hy)
      · simpa [← e2] using this x (hE.mem x y hy)
    rcases Sym2.eq_iff.mp hgd with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Set.mem_biUnion (x := g)
        (Set.mem_biUnion (x := p) ⟨hp, _, hd, Sym2.mem_mk_left p q⟩ ⟨hg, e1⟩)
        ⟨q, ⟨hq, _, hd, Sym2.mem_mk_right p q⟩, e2⟩
    · exact Set.mem_biUnion (x := g)
        (Set.mem_biUnion (x := q) ⟨hq, _, hd, Sym2.mem_mk_right p q⟩ ⟨hg, e2⟩)
        ⟨p, ⟨hp, _, hd, Sym2.mem_mk_left p q⟩, e1⟩

end IsSystem

end StableMappingClass.Chord
