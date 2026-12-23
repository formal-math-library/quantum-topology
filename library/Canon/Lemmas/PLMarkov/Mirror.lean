/-
Markov's theorem for polygonal links: the mirror image of a polygonal link and its braid.
-/
import Canon.Lemmas.Braid.ConfLoop.Stabilise
import Canon.Lemmas.PLMarkov.Braids
import Canon.Lemmas.PLMarkov.StabForm
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.PresentedMonoid.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Sort
import Mathlib.GroupTheory.Subgroup.Center

/-!
# The mirror image of a polygonal link

The reflection of 3-space in the vertical plane `y = 0` turns a polygonal link all of whose
edges run counterclockwise about the vertical axis into one all of whose edges run clockwise;
running through every component backwards gives a link of the first kind again, the mirror image
`PolyLink.mirror P`.  Its strands are the strands of `P` read backwards, so its labelled braid
is the inverse of the braid of `P` with the same labels, and the relation of the labelled Markov
theorem between two links follows from the relation between their mirror images.  A
stabilisation (a triangle move followed by a tooth) comes in two forms, with the tooth on the
second or on the first of the two new edges; the mirror image exchanges the two forms, so that
only the first one needs a proof.

## Main definitions

* `PolyLink.flipY`: the reflection of 3-space in the vertical plane `y = 0`.
* `PolyLink.mirrorList`, `PolyLink.mirror`: the reflected vertex list run through backwards;
  the mirror image of a polygonal link.
* `PolyLink.IsRightStab P P₂ i A B C D l`: the data of a stabilisation of the right form, which
  replaces the edge `A B` of the positive embedded link `P` by `A C D B`.

## Main results

* `PolyLink.mem_edges_mirror`, `PolyLink.carrier_mirror`, `PolyLink.componentCarrier_mirror`:
  the edges, the point set and the components of the mirror image.
* `PolyLink.Embedded.mirror`, `PolyLink.Positive.mirror`: the mirror image of a positive embedded
  link is positive and embedded.
* `PolyLink.mirror_update`, `PolyLink.isRotated_mirror`: the mirror image and the vertex lists.
* `Braid.IsStrands.mirror`, `Braid.LBraids.mirror`: the strands of the reflected point set; the
  labelled braid of the mirror image of an embedded link is the inverse braid, with the same
  labels.
* `Braid.LBraidsStabEquiv P P₂`: the braid of `P₂` is one stabilisation of the braid of `P`;
  `Braid.LBraidsStabEquiv.of_mirror`: it holds as soon as it holds for the mirror images.
* `PolyLink.exists_isRightStab_or_mirror`: a stabilisation, or its mirror image, is of the right
  form.
* `Braid.LBraidsStabEquiv.stab_of_right`, `Braid.LBraidsStabEquiv.stab_of_right_update`: all
  stabilisations of polygonal links stabilise the braid once as soon as those of the right form
  do.
-/

open Real Set

namespace PolyLink

variable {n : ℕ}

/-! ### The reflection of 3-space -/

/-- The reflection of 3-space in the vertical plane `y = 0`. -/
noncomputable def flipY : R3 ≃ₗ[ℝ] R3 where
  toFun p := !₂[p 0, -p 1, p 2]
  map_add' p q := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c p := by
    ext i
    fin_cases i <;> simp
  invFun p := !₂[p 0, -p 1, p 2]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext i
    fin_cases i <;> simp

@[simp] theorem flipY_apply_zero (p : R3) : flipY p 0 = p 0 := rfl

@[simp] theorem flipY_apply_one (p : R3) : flipY p 1 = -p 1 := rfl

@[simp] theorem flipY_apply_two (p : R3) : flipY p 2 = p 2 := rfl

/-- The reflection is an involution. -/
@[simp] theorem flipY_flipY (p : R3) : flipY (flipY p) = p := by
  ext i
  fin_cases i <;> simp

theorem flipY_injective : Function.Injective flipY := flipY.injective

/-- The reflection turns counterclockwise into clockwise. -/
theorem cross2_flipY (p q : R3) : cross2 (flipY p) (flipY q) = -cross2 p q := by
  simp only [cross2, flipY_apply_zero, flipY_apply_one]
  ring

/-- The image of a segment under the reflection. -/
theorem flipY_image_segment (A B : R3) :
    flipY '' segment ℝ A B = segment ℝ (flipY A) (flipY B) :=
  image_segment ℝ flipY.toLinearMap.toAffineMap A B

theorem flipY_mem_segment_iff {A B x : R3} :
    flipY x ∈ segment ℝ (flipY A) (flipY B) ↔ x ∈ segment ℝ A B := by
  rw [← flipY_image_segment]
  exact flipY_injective.mem_set_image

/-- A point lies on the segment between two reflected points if and only if its reflection lies
on the segment between the two points. -/
theorem mem_segment_flipY_iff {A B x : R3} :
    x ∈ segment ℝ (flipY A) (flipY B) ↔ flipY x ∈ segment ℝ A B := by
  conv_rhs => rw [← flipY_mem_segment_iff, flipY_flipY]

theorem flipY_mem_triangle_iff {A B C x : R3} :
    flipY x ∈ triangle (flipY A) (flipY B) (flipY C) ↔ x ∈ triangle A B C := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hsum, h⟩
    refine ⟨a, b, c, ha, hb, hc, hsum, flipY_injective ?_⟩
    rw [h, map_add, map_add, map_smul, map_smul, map_smul]
  · rintro ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
    exact ⟨a, b, c, ha, hb, hc, hsum, by rw [map_add, map_add, map_smul, map_smul, map_smul]⟩

/-- A point lies in the triangle of three reflected points if and only if its reflection lies in
the triangle of the three points. -/
theorem mem_triangle_flipY_iff {A B C x : R3} :
    x ∈ triangle (flipY A) (flipY B) (flipY C) ↔ flipY x ∈ triangle A B C := by
  conv_rhs => rw [← flipY_mem_triangle_iff, flipY_flipY]

/-! ### Reversed and reflected vertex lists -/

/-- The reflected vertex list, run through backwards. -/
noncomputable def mirrorList (l : List R3) : List R3 := (l.map flipY).reverse

@[simp] theorem mirrorList_mirrorList (l : List R3) : mirrorList (mirrorList l) = l := by
  simp [mirrorList, Function.comp_def]

@[simp] theorem length_mirrorList (l : List R3) : (mirrorList l).length = l.length := by
  simp [mirrorList]

theorem mem_mirrorList {l : List R3} {v : R3} : v ∈ mirrorList l ↔ flipY v ∈ l := by
  simp only [mirrorList, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [flipY_flipY]
  · exact fun h => ⟨flipY v, h, flipY_flipY v⟩

theorem nodup_mirrorList {l : List R3} : (mirrorList l).Nodup ↔ l.Nodup := by
  rw [mirrorList, List.nodup_reverse, List.nodup_map_iff flipY_injective]

/-- Rotated vertex lists have rotated mirror images. -/
theorem isRotated_mirrorList {l l' : List R3} (h : l.IsRotated l') :
    (mirrorList l).IsRotated (mirrorList l') :=
  (h.map flipY).reverse

/-- The edges of the closed polygon with a reversed vertex list are the reversed edges. -/
theorem mem_edgeList_reverse {l : List R3} {e : R3 × R3} :
    e ∈ edgeList l.reverse ↔ e.swap ∈ edgeList l := by
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · rw [List.length_eq_zero_iff.1 h0]
    simp [edgeList]
  set l' := l.rotate (l.length - 1 % l.length) with hl'
  have h1 : l'.rotate 1 = l := by
    rw [hl', List.rotate_rotate, ← List.rotate_mod]
    have : (l.length - 1 % l.length + 1) % l.length = 0 := by
      rcases Nat.lt_or_ge 1 l.length with h | h
      · rw [Nat.mod_eq_of_lt h, Nat.sub_add_cancel h.le, Nat.mod_self]
      · have : l.length = 1 := by omega
        simp [this]
    rw [this, List.rotate_zero]
  have h2 : edgeList l.reverse = ((edgeList l').map Prod.swap).reverse := by
    unfold edgeList
    rw [List.rotate_reverse, ← hl', List.zip_swap]
    conv_lhs => rw [← h1]
    rw [List.zip_eq_zipWith, List.zip_eq_zipWith, List.reverse_zipWith (by simp)]
  rw [h2, List.mem_reverse, List.mem_map]
  have h3 : ∀ x : R3 × R3, x ∈ edgeList l' ↔ x ∈ edgeList l :=
    fun x => mem_edgeList_of_isRotated ⟨1, h1⟩
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Prod.swap_swap]
    exact (h3 x).1 hx
  · exact fun h => ⟨e.swap, (h3 _).2 h, Prod.swap_swap e⟩

/-- The edges of the closed polygon through the images of the vertices. -/
theorem edgeList_map (f : R3 → R3) (l : List R3) :
    edgeList (l.map f) = (edgeList l).map (Prod.map f f) := by
  unfold edgeList
  rw [← List.map_rotate, List.zip_map]

/-- The edges of the reflected polygon run through backwards are the reflected edges, from the
second end point to the first. -/
theorem mem_edgeList_mirrorList {l : List R3} {e : R3 × R3} :
    e ∈ edgeList (mirrorList l) ↔ (flipY e.2, flipY e.1) ∈ edgeList l := by
  rw [mirrorList, mem_edgeList_reverse, edgeList_map, List.mem_map]
  constructor
  · rintro ⟨x, hx, h⟩
    have h1 : flipY x.1 = e.2 := congrArg Prod.fst h
    have h2 : flipY x.2 = e.1 := congrArg Prod.snd h
    rw [← h1, ← h2, flipY_flipY, flipY_flipY]
    exact hx
  · exact fun h => ⟨_, h, by simp [Prod.map, Prod.swap]⟩

/-! ### The mirror image of a polygonal link -/

/-- The mirror image of a polygonal link in the vertical plane `y = 0`, with every component run
through backwards.  The reflection turns counterclockwise into clockwise and the reversal turns
it back: the mirror image of a link all of whose edges run counterclockwise about the vertical
axis is again such a link. -/
noncomputable def mirror (P : PolyLink n) : PolyLink n := fun i => mirrorList (P i)

@[simp] theorem mirror_mirror (P : PolyLink n) : mirror (mirror P) = P := by
  funext i
  simp [mirror]

/-- The mirror image of a link with one component replaced. -/
theorem mirror_update (P : PolyLink n) (i : Fin n) (L : List R3) :
    mirror (Function.update P i L) = Function.update (mirror P) i (mirrorList L) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [mirror]
  · simp [mirror, Function.update_of_ne hj]

/-- The edges of the mirror image are the reflected edges, from the second end point to the
first. -/
theorem mem_edges_mirror {P : PolyLink n} {e : R3 × R3} :
    e ∈ (mirror P).edges ↔ (flipY e.2, flipY e.1) ∈ P.edges :=
  exists_congr fun _ => mem_edgeList_mirrorList

/-- A point lies on the mirror image if and only if its reflection lies on the link. -/
theorem mem_carrier_mirror {P : PolyLink n} {x : R3} :
    x ∈ (mirror P).carrier ↔ flipY x ∈ P.carrier := by
  constructor
  · rintro ⟨e, he, hx⟩
    refine ⟨_, mem_edges_mirror.1 he, ?_⟩
    rw [segment_symm]
    exact flipY_mem_segment_iff.2 hx
  · rintro ⟨e, he, hx⟩
    refine ⟨(flipY e.2, flipY e.1), mem_edges_mirror.2 (by simpa using he), ?_⟩
    rw [segment_symm]
    exact mem_segment_flipY_iff.2 hx

/-- The point set of the mirror image is the reflected point set. -/
theorem carrier_mirror (P : PolyLink n) : (mirror P).carrier = flipY '' P.carrier := by
  ext x
  rw [mem_carrier_mirror]
  constructor
  · exact fun h => ⟨flipY x, h, flipY_flipY x⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [flipY_flipY]

/-- The components of the mirror image are the reflected components. -/
theorem componentCarrier_mirror (P : PolyLink n) (i : Fin n) :
    (mirror P).componentCarrier i = flipY '' P.componentCarrier i := by
  ext x
  constructor
  · rintro ⟨e, he, hx⟩
    refine ⟨flipY x, ⟨_, mem_edgeList_mirrorList.1 he, ?_⟩, flipY_flipY x⟩
    rw [segment_symm]
    exact flipY_mem_segment_iff.2 hx
  · rintro ⟨y, ⟨e, he, hy⟩, rfl⟩
    refine ⟨(flipY e.2, flipY e.1), mem_edgeList_mirrorList.2 (by simpa using he), ?_⟩
    rw [segment_symm]
    exact flipY_mem_segment_iff.2 hy

/-- The mirror image of an embedded polygonal link is embedded. -/
theorem Embedded.mirror {P : PolyLink n} (hP : P.Embedded) : (mirror P).Embedded where
  three_le i := by
    rw [PolyLink.mirror, length_mirrorList]
    exact hP.three_le i
  nodup i := nodup_mirrorList.2 (hP.nodup i)
  disjoint i j hij v hv hv' :=
    hP.disjoint i j hij (flipY v) (mem_mirrorList.1 hv) (mem_mirrorList.1 hv')
  inter e he e' he' hne x hx hx' := by
    have hne' : (flipY e.2, flipY e.1) ≠ (flipY e'.2, flipY e'.1) := by
      intro h
      rw [Prod.mk.injEq] at h
      exact hne (Prod.ext (flipY_injective h.2) (flipY_injective h.1))
    have h1 : flipY x ∈ segment ℝ (flipY e.2) (flipY e.1) := by
      rw [segment_symm]
      exact flipY_mem_segment_iff.2 hx
    have h2 : flipY x ∈ segment ℝ (flipY e'.2) (flipY e'.1) := by
      rw [segment_symm]
      exact flipY_mem_segment_iff.2 hx'
    have h3 := hP.inter _ (mem_edges_mirror.1 he) _ (mem_edges_mirror.1 he') hne' (flipY x) h1 h2
    simp only [flipY.injective.eq_iff] at h3
    exact ⟨h3.1.symm, h3.2.symm⟩

/-- The mirror image of a link all of whose edges run counterclockwise about the vertical axis
is such a link. -/
theorem Positive.mirror {P : PolyLink n} (hP : P.Positive) : (mirror P).Positive := by
  intro e he
  have h := hP _ (mem_edges_mirror.1 he)
  rw [cross2_flipY, ← cross2_antisymm] at h
  exact h

theorem embedded_mirror_iff {P : PolyLink n} : (mirror P).Embedded ↔ P.Embedded :=
  ⟨fun h => mirror_mirror P ▸ h.mirror, Embedded.mirror⟩

theorem positive_mirror_iff {P : PolyLink n} : (mirror P).Positive ↔ P.Positive :=
  ⟨fun h => mirror_mirror P ▸ h.mirror, Positive.mirror⟩

/-- The reflected list of `A, B, …` run through backwards is, up to a rotation, the list that
starts with the reflections of `B` and `A`. -/
theorem isRotated_mirrorList_cons_cons (A B : R3) (l : List R3) :
    (mirrorList (A :: B :: l)).IsRotated (flipY B :: flipY A :: mirrorList l) := by
  have h : mirrorList (A :: B :: l) = mirrorList l ++ [flipY B, flipY A] := by
    simp [mirrorList]
  rw [h]
  exact List.isRotated_append

/-- An edge `A B` of a link gives the edge from the reflection of `B` to the reflection of `A`
of the mirror image. -/
theorem isRotated_mirror {P : PolyLink n} {i : Fin n} {A B : R3} {l : List R3}
    (h : (P i).IsRotated (A :: B :: l)) :
    (mirror P i).IsRotated (flipY B :: flipY A :: mirrorList l) :=
  (isRotated_mirrorList h).trans (isRotated_mirrorList_cons_cons A B l)

end PolyLink

namespace Braid

open PolyLink

variable {n : ℕ}

/-! ### The braid of the mirror image -/

/-- The reflection in the vertical plane `y = 0` sends the half-plane at the angle `θ` to the
half-plane at the angle `2π - θ`. -/
theorem ClosedBraid.cyl_two_pi_sub (p : ℝ × ℝ) (θ : ℝ) :
    ClosedBraid.cyl p (2 * π - θ) = flipY (ClosedBraid.cyl p θ) := by
  ext i
  fin_cases i <;> simp [ClosedBraid.cyl, flipY, cos_two_pi_sub, sin_two_pi_sub]

/-- The strands of the reflected point set are the strands of the point set run through
backwards. -/
theorem IsStrands.mirror {m : ℕ} {S : Set R3} {r z : Fin (m + 1) → ℝ → ℝ} (h : IsStrands S r z) :
    IsStrands (flipY '' S) (fun a θ => r a (2 * π - θ)) (fun a θ => z a (2 * π - θ)) where
  continuous_radius a := (h.continuous_radius a).comp (continuous_const.sub continuous_id)
  continuous_height a := (h.continuous_height a).comp (continuous_const.sub continuous_id)
  radius_pos a θ := h.radius_pos a _
  injective θ a b := h.injective _ a b
  mem_iff θ ρ ζ hρ := by
    rw [← h.mem_iff (2 * π - θ) ρ ζ hρ, ClosedBraid.cyl_two_pi_sub]
    constructor
    · rintro ⟨y, hy, hy'⟩
      rwa [← hy', flipY_flipY]
    · exact fun hy => ⟨_, hy, flipY_flipY _⟩

/-- **The labelled braid of the mirror image is the inverse braid, with the same labels**: the
strands of the mirror image are the strands of the link read backwards, and a strand returns
after a full turn on the same component. -/
theorem LBraids.mirror {P : PolyLink n} (hP : P.Embedded)
    {x : (N : ℕ) × BraidGroup N × (Fin N → Fin n)} (hx : LBraids P x) :
    LBraids (mirror P) ⟨x.1, x.2.1⁻¹, x.2.2⟩ := by
  obtain ⟨m, r, z, g, L, hS, hg, hL, rfl⟩ := hx
  refine ⟨m, _, _, g⁻¹, L, carrier_mirror P ▸ hS.mirror, ?_, fun a θ => ?_, ?_⟩
  · have h := hg.comp_const_sub (2 * π)
    rwa [sub_self, sub_zero] at h
  · rw [componentCarrier_mirror]
    refine ⟨_, hL a (2 * π - θ), ?_⟩
    rw [← ClosedBraid.cyl_two_pi_sub, sub_sub_cancel]
  · -- after a full turn the strands return, numbered differently, with the same labels
    obtain ⟨τ, hτ⟩ := hS.exists_perm_add_two_pi
    have hLτ : L ∘ τ = L := by
      funext a
      by_contra hne
      have h1 : ClosedBraid.cyl (r (τ a) 0, z (τ a) 0) 0 ∈ P.componentCarrier (L (τ a)) :=
        hL (τ a) 0
      have h2 : ClosedBraid.cyl (r (τ a) 0, z (τ a) 0) 0 ∈ P.componentCarrier (L a) := by
        have h := hL a (0 + 2 * π)
        rwa [(hτ a 0).1, (hτ a 0).2, cyl_add_two_pi] at h
      exact (hP.disjoint_componentCarrier hne).le_bot ⟨h1, h2⟩
    have hpat : SamePattern (fun a => r a 0) (fun a => z a 0) (fun a => r a 0)
        (fun a => z a 0) := by
      intro a b hab
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      refine hab (hS.injective 0 a b ?_ ?_)
      · have h := mul_self_nonneg (r a 0 - r b 0)
        nlinarith [hcon.1]
      · have h := mul_self_nonneg (z a 0 - z b 0)
        nlinarith [hcon.2]
    have h1 : lbraid (fun a θ => r a (2 * π - θ)) (fun a θ => z a (2 * π - θ)) 0 g⁻¹ L =
        lbraid (fun a => r (τ a)) (fun a => z (τ a)) 0 g⁻¹ L := by
      refine lbraid_congr (fun a => ?_) (fun a => ?_) g⁻¹ L
      · have h := (hτ a 0).1
        rw [zero_add] at h
        rw [sub_zero, h]
      · have h := (hτ a 0).2
        rw [zero_add] at h
        rw [sub_zero, h]
    have h2 : lbraid (fun a => r (τ a)) (fun a => z (τ a)) 0 g⁻¹ (L ∘ τ) =
        lbraid r z 0 g⁻¹ L :=
      lbraid_relabel hpat τ g⁻¹ L
    rw [hLτ] at h2
    rw [h1, h2]
    rfl

/-- The polygonal links `P` and `P₂` are embedded and positive, and the labelled braid of `P₂`
is, up to conjugation, one stabilisation of the labelled braid of `P`. -/
def LBraidsStabEquiv (P P₂ : PolyLink n) : Prop :=
  P.Embedded ∧ P.Positive ∧ P₂.Embedded ∧ P₂.Positive ∧
    ∀ x y, LBraids P x → LBraids P₂ y → LStabEquiv y x

/-- A single stabilisation relates the labelled braids by labelled Markov equivalence. -/
theorem LBraidsStabEquiv.lBraidsMarkovEquiv {P P₂ : PolyLink n} (h : LBraidsStabEquiv P P₂) :
    LBraidsMarkovEquiv P P₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x y hx hy =>
    (h.2.2.2.2 x y hx hy).lMarkovEquiv.symm⟩

/-- **The mirror image reduces single stabilisations to themselves**: the braid of one link is
one stabilisation of the braid of another as soon as this holds for their mirror images. -/
theorem LBraidsStabEquiv.of_mirror {P P' : PolyLink n}
    (h : LBraidsStabEquiv (mirror P) (mirror P')) : LBraidsStabEquiv P P' := by
  obtain ⟨hP, hpos, hP', hpos', hbr⟩ := h
  refine ⟨embedded_mirror_iff.1 hP, positive_mirror_iff.1 hpos, embedded_mirror_iff.1 hP',
    positive_mirror_iff.1 hpos', fun x y hx hy => ?_⟩
  have h := (hbr _ _ (hx.mirror (embedded_mirror_iff.1 hP))
    (hy.mirror (embedded_mirror_iff.1 hP'))).inv
  simpa using h

end Braid

namespace PolyLink

variable {n : ℕ}

/-! ### The right form of a stabilisation -/

/-- The data of a stabilisation of the right form: a triangle move puts the vertex `C` in
between the end points of the edge `A B` of the positive embedded link `P`, the new edge `A C` is
positive and the new edge `C B` is negative, and a tooth with apex `D` replaces the edge `C B`;
the positive embedded link `P₂` is the result, up to a rotation of its vertex lists. -/
structure IsRightStab (P P₂ : PolyLink n) (i : Fin n) (A B C D : R3) (l : List R3) : Prop where
  /-- The link is embedded. -/
  embedded : P.Embedded
  /-- The link is positive. -/
  positive : P.Positive
  /-- The result is embedded. -/
  embedded₂ : P₂.Embedded
  /-- The result is positive. -/
  positive₂ : P₂.Positive
  /-- The edge `A B` is an edge of the component `i`. -/
  isRotated : (P i).IsRotated (A :: B :: l)
  /-- The edge `A B` is positive. -/
  pos_AB : 0 < cross2 A B
  /-- The new vertex is off the line of the edge. -/
  ne_line : ∀ t : ℝ, C ≠ A + t • (B - A)
  /-- The triangle of the move meets the link only in points of the edge. -/
  free : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B
  /-- The link after the triangle move is embedded. -/
  embedded₁ : Embedded (Function.update P i (A :: C :: B :: l))
  /-- The new edge `A C` is positive. -/
  pos_AC : 0 < cross2 A C
  /-- The new edge `C B` is negative. -/
  neg_CB : cross2 C B < 0
  /-- The first upper edge of the tooth is positive. -/
  pos_CD : 0 < cross2 C D
  /-- The second upper edge of the tooth is positive. -/
  pos_DB : 0 < cross2 D B
  /-- The triangle of the tooth meets the link after the triangle move only in points of the
  edge `C B`. -/
  free' : ∀ x ∈ triangle C B D, x ∈ carrier (Function.update P i (A :: C :: B :: l)) →
    x ∈ segment ℝ C B
  /-- The result has the vertices `A C D B` in place of `A B`. -/
  rot : P₂.Rot (Function.update P i (A :: C :: D :: B :: l))

/-- **A stabilisation, or its mirror image, is of the right form.**  A triangle move on a
positive embedded link followed by a tooth with a positive result replaces an edge `A B` by
`A C D B` (the tooth is on `C B`) or by `A D C B` (the tooth is on `A C`); in the second case the
mirror image of the link, run through backwards, has `B C D A` in place of `B A`. -/
theorem exists_isRightStab_or_mirror {P P₁ P₂ : PolyLink n} (hP : P.Embedded) (hpos : P.Positive)
    (h₁ : P.TriMove P₁) (h₂ : P₁.Tooth P₂) (hpos₂ : P₂.Positive) :
    (∃ i A B C D l, IsRightStab P P₂ i A B C D l) ∨
      ∃ i A B C D l, IsRightStab (mirror P) (mirror P₂) i A B C D l := by
  obtain ⟨i, A, B, C, D, l, hrot, hAB, hC, hfree, rfl, hP₁, hP₂, h | h⟩ :=
    exists_stab_normalForm hP hpos h₁ h₂ hpos₂
  · obtain ⟨hAC, hCB, hCD, hDB, hfree', hRot⟩ := h
    exact Or.inl ⟨i, A, B, C, D, l,
      ⟨hP, hpos, hP₂, hpos₂, hrot, hAB, hC, hfree, hP₁, hAC, hCB, hCD, hDB, hfree', hRot⟩⟩
  · obtain ⟨hAC, hCB, hAD, hDC, hfree', rfl⟩ := h
    -- the link after the triangle move, reflected
    have hrot₁ : (mirror (Function.update P i (A :: C :: B :: l))).Rot
        (Function.update (mirror P) i (flipY B :: flipY C :: flipY A :: mirrorList l)) := by
      rw [mirror_update]
      refine rot_update _ i ?_
      have h : mirrorList (A :: C :: B :: l) = mirrorList l ++ [flipY B, flipY C, flipY A] := by
        simp [mirrorList]
      rw [h]
      exact List.isRotated_append
    have hcar₁ : carrier (Function.update (mirror P) i
        (flipY B :: flipY C :: flipY A :: mirrorList l)) =
        carrier (mirror (Function.update P i (A :: C :: B :: l))) := by
      simp only [carrier, hrot₁.edges_eq]
    refine Or.inr ⟨i, flipY B, flipY A, flipY C, flipY D, mirrorList l,
      ⟨hP.mirror, hpos.mirror, hP₂.mirror, hpos₂.mirror, isRotated_mirror hrot, ?_, ?_, ?_,
        hrot₁.embedded hP₁.mirror, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [cross2_flipY, ← cross2_antisymm]
      exact hAB
    · intro t h
      refine hC (1 - t) (flipY_injective ?_)
      rw [h, map_add, map_smul, map_sub]
      module
    · intro x hx hx'
      rw [segment_symm]
      refine mem_segment_flipY_iff.2 (hfree _ ?_ (mem_carrier_mirror.1 hx'))
      exact mem_triangle_swap₁₂ (mem_triangle_flipY_iff.1 hx)
    · rw [cross2_flipY, ← cross2_antisymm]
      exact hCB
    · rw [cross2_flipY, ← cross2_antisymm]
      exact hAC
    · rw [cross2_flipY, ← cross2_antisymm]
      exact hDC
    · rw [cross2_flipY, ← cross2_antisymm]
      exact hAD
    · intro x hx hx'
      rw [hcar₁] at hx'
      rw [segment_symm]
      refine mem_segment_flipY_iff.2 (hfree' _ ?_ (mem_carrier_mirror.1 hx'))
      exact mem_triangle_swap₁₂ (mem_triangle_flipY_iff.1 hx)
    · rw [mirror_update]
      refine rot_update _ i ?_
      have h : mirrorList (A :: D :: C :: B :: l) =
          mirrorList l ++ [flipY B, flipY C, flipY D, flipY A] := by
        simp [mirrorList]
      rw [h]
      exact List.isRotated_append

/-- The result of a stabilisation of the right form may be taken to be the link with the
vertices `A C D B` in place of `A B` itself. -/
theorem IsRightStab.update {P P₂ : PolyLink n} {i : Fin n} {A B C D : R3} {l : List R3}
    (h : IsRightStab P P₂ i A B C D l) :
    IsRightStab P (Function.update P i (A :: C :: D :: B :: l)) i A B C D l :=
  { h with
    embedded₂ := h.rot.embedded h.embedded₂
    positive₂ := fun e he => h.positive₂ e (h.rot.edges_eq ▸ he)
    rot := Rot.refl _ }

end PolyLink

namespace Braid

open PolyLink

/-- A link with a braid conjugate to that of the stabilised link may take its place. -/
theorem LBraidsStabEquiv.trans_lBraidsConjEquiv {n : ℕ} {P P₂ P₃ : PolyLink n}
    (h : LBraidsStabEquiv P P₂) (h' : LBraidsConjEquiv P₂ P₃) : LBraidsStabEquiv P P₃ := by
  refine ⟨h.1, h.2.1, h'.2.2.1, h'.2.2.2.1, fun x y hx hy => ?_⟩
  obtain ⟨w, hw⟩ := exists_lBraids hx.braids.pos h.2.2.1 h.2.2.2.1
  exact (h'.2.2.2.2 w y hw hy).symm.trans_lStabEquiv (h.2.2.2.2 x w hx hw)

/-- **It suffices to treat the stabilisations of the right form.**  If the braid of `P₂`
is one stabilisation of the braid of `P` for all stabilisations of the right form, then they
are for all stabilisations: a triangle move on a positive embedded polygonal link followed by a
tooth with a positive result. -/
theorem LBraidsStabEquiv.stab_of_right {n : ℕ}
    (hright : ∀ {P P₂ : PolyLink n} {i : Fin n} {A B C D : R3} {l : List R3},
      IsRightStab P P₂ i A B C D l → LBraidsStabEquiv P P₂)
    {P P₁ P₂ : PolyLink n} (hP : P.Embedded) (hpos : P.Positive) (h₁ : P.TriMove P₁)
    (h₂ : P₁.Tooth P₂) (hpos₂ : P₂.Positive) : LBraidsStabEquiv P P₂ := by
  rcases exists_isRightStab_or_mirror hP hpos h₁ h₂ hpos₂ with
    ⟨i, A, B, C, D, l, h⟩ | ⟨i, A, B, C, D, l, h⟩
  · exact hright h
  · exact LBraidsStabEquiv.of_mirror (hright h)

/-- **It suffices to treat the stabilisations of the right form, with their explicit result.**
If the labelled braid of the link with the vertices `A C D B` in place of `A B` is one
stabilisation of the labelled braid of `P` for all stabilisations of the right form, then the
same holds for all stabilisations. -/
theorem LBraidsStabEquiv.stab_of_right_update {n : ℕ}
    (hright : ∀ {P : PolyLink n} {i : Fin n} {A B C D : R3} {l : List R3},
      IsRightStab P (Function.update P i (A :: C :: D :: B :: l)) i A B C D l →
      LBraidsStabEquiv P (Function.update P i (A :: C :: D :: B :: l)))
    {P P₁ P₂ : PolyLink n} (hP : P.Embedded) (hpos : P.Positive) (h₁ : P.TriMove P₁)
    (h₂ : P₁.Tooth P₂) (hpos₂ : P₂.Positive) : LBraidsStabEquiv P P₂ :=
  LBraidsStabEquiv.stab_of_right
    (fun h => (hright h.update).trans_lBraidsConjEquiv
      (LBraidsConjEquiv.of_rot h.update.embedded₂ h.update.positive₂ h.rot.symm))
    hP hpos h₁ h₂ hpos₂

end Braid
