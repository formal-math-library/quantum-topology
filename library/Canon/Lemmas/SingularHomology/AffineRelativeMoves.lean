import Canon.Lemmas.SingularHomology.AffineRelative
import Mathlib.Analysis.Convex.Segment

/-!
# Moves on relative classes of affine triangles

For a continuous map `Φ : Q → X` from a convex set and subsets `B ⊆ A` of `X` with
`Φ(Q) ⊆ A`, the ordered triples of points of `Q` give singular triangles of `X`, and a formal
sum `c` of triples whose boundary is carried by segments that `Φ` maps into `B` has a class
`relativeHomology.ofAffineChain R hQ A B h Φ 2 c` in `H_2(A, B; R)`.  This file proves the
first rules for computing with these classes.  Each rule is an identity in the complex of
ordered tuples of `Q`, read modulo `relAffineBoundaries hQ Φ B 1` (boundaries of quadruples
plus triples whose triangle `Φ` maps into `B`); those needed for single triangles are restated
for the class `relativeHomology.ofTriangle` of a triangle:

* exchanging two neighbouring vertices of a triangle changes the sign of its chain
  (`swap01_mem`, `swap12_mem`, `swap12_mem'`; for classes `relativeHomology.ofTriangle_swap01`
  and `relativeHomology.ofTriangle_swap12`), and a cyclic rotation of the vertices does not
  change it (`rot_mem`);
* the two ways of cutting a quadrilateral by a diagonal give the same chain (`flip_mem`);
* moving the three vertices of a triangle does not change it when `Φ` maps into `B` the
  tetrahedron spanned by each edge and its moved copy (`prism_mem`,
  `relativeHomology.ofTriangle_prism`).

The edges are controlled by the predicate `SegmentMapsTo Φ B a b`: `Φ` maps the points of `Q`
on the segment from `a` to `b` into `B`.

Other decompositions of polygons are handled by the criterion of
`Canon.Lemmas.SingularHomology.AffineRelative`: a chain of triangles whose boundary is a sum of
cycles, each carried by a convex set that `Φ` maps into `B`, is a boundary modulo `B`
(`mem_relAffineBoundaries_of_bdry_mem_thinCycles`).  A cycle of pairs of points of a segment
that `Φ` maps into `B` is such a cycle (`SegmentMapsTo.mem_thinCycles`).
-/

open Finsupp

universe u v w

namespace TupleComplex

variable {V : Type*}

/-- The chain of the ordered triple `(a, b, c)`. -/
noncomputable abbrev tri (a b c : V) : Chain V 3 := single ![a, b, c] 1

/-- The boundary of an ordered triple. -/
theorem bdry_tri (a b c : V) :
    bdry V 2 (tri a b c) = single ![b, c] 1 - single ![a, c] 1 + single ![a, b] 1 := by
  rw [bdry_single, Fin.sum_univ_three]
  have h0 : ![a, b, c] ∘ (0 : Fin 3).succAbove = ![b, c] := by
    funext i; fin_cases i <;> rfl
  have h1 : ![a, b, c] ∘ (1 : Fin 3).succAbove = ![a, c] := by
    funext i; fin_cases i <;> rfl
  have h2 : ![a, b, c] ∘ (2 : Fin 3).succAbove = ![a, b] := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1, h2]
  simp [sub_eq_add_neg]

/-- The boundary of an ordered pair. -/
theorem bdry_pair (a b : V) :
    bdry V 1 (single ![a, b] 1) = single ![b] 1 - single ![a] 1 := by
  rw [bdry_single, Fin.sum_univ_two]
  have h0 : ![a, b] ∘ (0 : Fin 2).succAbove = ![b] := by
    funext i; fin_cases i; rfl
  have h1 : ![a, b] ∘ (1 : Fin 2).succAbove = ![a] := by
    funext i; fin_cases i; rfl
  rw [h0, h1]
  simp [sub_eq_add_neg]

/-- The boundary of an ordered quadruple. -/
theorem bdry_single_quadruple (a b c d : V) :
    bdry V 3 (single ![a, b, c, d] 1) = tri b c d - tri a c d + tri a b d - tri a b c := by
  rw [bdry_single, Fin.sum_univ_four]
  have h0 : ![a, b, c, d] ∘ (0 : Fin 4).succAbove = ![b, c, d] := by
    funext i; fin_cases i <;> rfl
  have h1 : ![a, b, c, d] ∘ (1 : Fin 4).succAbove = ![a, c, d] := by
    funext i; fin_cases i <;> rfl
  have h2 : ![a, b, c, d] ∘ (2 : Fin 4).succAbove = ![a, b, d] := by
    funext i; fin_cases i <;> rfl
  have h3 : ![a, b, c, d] ∘ (3 : Fin 4).succAbove = ![a, b, c] := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1, h2, h3]
  simp [sub_eq_add_neg]

end TupleComplex

namespace AlgebraicTopology

open TupleComplex

variable {E : Type w} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Q : Set E} {X : Type u} [TopologicalSpace X]

section Segment

/-- The continuous map `Φ` sends the points of `Q` on the segment from `a` to `b` into `B`. -/
def SegmentMapsTo (Φ : C(Q, X)) (B : Set X) (a b : Q) : Prop :=
  ∀ x : Q, (x : E) ∈ segment ℝ (a : E) (b : E) → Φ x ∈ B

variable {Φ : C(Q, X)} {B : Set X} {a b m : Q}

omit [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- The property does not depend on the direction of the segment. -/
theorem SegmentMapsTo.symm (hab : SegmentMapsTo Φ B a b) : SegmentMapsTo Φ B b a :=
  fun x hx => hab x (segment_symm ℝ (a : E) (b : E) ▸ hx)

omit [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- If `a` and `b` lie in a convex set `S` and `Φ` maps the points of `S` into `B`, then `Φ`
maps the segment from `a` to `b` into `B`. -/
theorem SegmentMapsTo.of_convex {S : Set E} (hS : Convex ℝ S) (ha : (a : E) ∈ S)
    (hb : (b : E) ∈ S) (hB : ∀ x : Q, (x : E) ∈ S → Φ x ∈ B) : SegmentMapsTo Φ B a b :=
  fun x hx => hB x (hS.segment_subset ha hb hx)

omit [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- The property passes to a segment whose end points lie on the given segment. -/
theorem SegmentMapsTo.mono (hab : SegmentMapsTo Φ B a b) {a' b' : Q}
    (ha' : (a' : E) ∈ segment ℝ (a : E) (b : E)) (hb' : (b' : E) ∈ segment ℝ (a : E) (b : E)) :
    SegmentMapsTo Φ B a' b' :=
  SegmentMapsTo.of_convex (convex_segment _ _) ha' hb' hab

omit [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- The property passes to the part of the segment from its first end to an inner point. -/
theorem SegmentMapsTo.left (hab : SegmentMapsTo Φ B a b)
    (hm : (m : E) ∈ segment ℝ (a : E) (b : E)) : SegmentMapsTo Φ B a m :=
  hab.mono (left_mem_segment ℝ _ _) hm

omit [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- The property passes to the part of the segment from an inner point to its second end. -/
theorem SegmentMapsTo.right (hab : SegmentMapsTo Φ B a b)
    (hm : (m : E) ∈ segment ℝ (a : E) (b : E)) : SegmentMapsTo Φ B m b :=
  hab.mono hm (right_mem_segment ℝ _ _)

/-- If `Φ` maps the segment from `a` to `b` into `B`, it maps into `B` the affine simplex of
every tuple of points of that segment. -/
theorem SegmentMapsTo.affineMapsTo (hab : SegmentMapsTo Φ B a b) (hQ : Convex ℝ Q) {k : ℕ}
    {w : Fin (k + 1) → Q} (hw : ∀ i, (w i : E) ∈ segment ℝ (a : E) (b : E)) :
    AffineMapsTo hQ Φ B w :=
  AffineMapsTo.of_convex (convex_segment _ _) hw hab

/-- If `Φ` maps the segment from `a` to `b` into `B`, it maps into `B` the affine `1`-simplex
from `a` to `b`. -/
theorem SegmentMapsTo.affineMapsTo_pair (hab : SegmentMapsTo Φ B a b) (hQ : Convex ℝ Q) :
    AffineMapsTo hQ Φ B ![a, b] := by
  refine hab.affineMapsTo hQ fun i => ?_
  fin_cases i
  · exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _

/-- A triple of points of a segment that `Φ` maps into `B` is a boundary modulo `B`. -/
theorem SegmentMapsTo.tri_mem {p q : Q} (hpq : SegmentMapsTo Φ B p q) (hQ : Convex ℝ Q)
    {a b c : Q} (ha : (a : E) ∈ segment ℝ (p : E) (q : E))
    (hb : (b : E) ∈ segment ℝ (p : E) (q : E)) (hc : (c : E) ∈ segment ℝ (p : E) (q : E)) :
    tri a b c ∈ relAffineBoundaries hQ Φ B 1 := by
  refine single_mem_relAffineBoundaries (hpq.affineMapsTo hQ fun i => ?_) 1
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

/-- The boundary of a triangle whose three edges `Φ` maps into `B` is a thin chain. -/
theorem bdry_tri_mem_thinChains (hQ : Convex ℝ Q) {a b c : Q} (hab : SegmentMapsTo Φ B a b)
    (hbc : SegmentMapsTo Φ B b c) (hac : SegmentMapsTo Φ B a c) :
    bdry Q 2 (tri a b c) ∈ thinChains hQ Φ B 1 := by
  rw [bdry_tri]
  exact Submodule.add_mem _ (Submodule.sub_mem _
    (single_mem_thinChains (hbc.affineMapsTo_pair hQ) 1)
    (single_mem_thinChains (hac.affineMapsTo_pair hQ) 1))
    (single_mem_thinChains (hab.affineMapsTo_pair hQ) 1)

omit [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- A cycle of pairs of points of a segment that `Φ` maps into `B` is a thin cycle. -/
theorem SegmentMapsTo.mem_thinCycles (hab : SegmentMapsTo Φ B a b) {y : Chain Q 2}
    (hy : bdry Q 1 y = 0)
    (hyK : y ∈ Finsupp.supported ℤ ℤ
      {u : Fin 2 → Q | ∀ i, (u i : E) ∈ segment ℝ (a : E) (b : E)}) :
    y ∈ thinCycles Φ B 1 :=
  mem_thinCycles_of_convex (convex_segment _ _) hab hy hyK

end Segment

section Moves

variable (hQ : Convex ℝ Q) {Φ : C(Q, X)} {B : Set X}

/-- Cutting the quadrilateral `a b c d` along a diagonal can be done in two ways, whose chains differ
by a boundary. -/
theorem flip_mem (a b c d : Q) :
    tri a b c + tri a c d - (tri a b d + tri b c d) ∈ relAffineBoundaries hQ Φ B 1 := by
  have h1 := bdry_mem_relAffineBoundaries (hQ := hQ) (Φ := Φ) (B := B) (k := 1)
    (single ![a, b, c, d] 1)
  rw [bdry_single_quadruple] at h1
  convert Submodule.neg_mem _ h1 using 1
  abel

variable {a b c m : Q}

/-- Exchanging the first two vertices of a triangle changes the sign of its chain, modulo
boundaries, when `Φ` maps the edges `a b` and `a c` into `B`. -/
theorem swap01_mem (hab : SegmentMapsTo Φ B a b) (hac : SegmentMapsTo Φ B a c) :
    tri b a c + tri a b c ∈ relAffineBoundaries hQ Φ B 1 := by
  have h1 := bdry_mem_relAffineBoundaries (hQ := hQ) (Φ := Φ) (B := B) (k := 1)
    (single ![a, b, a, c] 1)
  rw [bdry_single_quadruple] at h1
  have h2 : tri a a c ∈ relAffineBoundaries hQ Φ B 1 :=
    hac.tri_mem hQ (left_mem_segment ℝ _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have h3 : tri a b a ∈ relAffineBoundaries hQ Φ B 1 :=
    hab.tri_mem hQ (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
  convert Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3 using 1
  abel

/-- Exchanging the last two vertices of a triangle changes the sign of its chain, modulo
boundaries, when `Φ` maps the edges `a b` and `b c` into `B`. -/
theorem swap12_mem (hab : SegmentMapsTo Φ B a b) (hbc : SegmentMapsTo Φ B b c) :
    tri a c b + tri a b c ∈ relAffineBoundaries hQ Φ B 1 := by
  have h1 := bdry_mem_relAffineBoundaries (hQ := hQ) (Φ := Φ) (B := B) (k := 1)
    (single ![a, b, c, b] 1)
  rw [bdry_single_quadruple] at h1
  have h2 : tri b c b ∈ relAffineBoundaries hQ Φ B 1 :=
    hbc.tri_mem hQ (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
  have h3 : tri a b b ∈ relAffineBoundaries hQ Φ B 1 :=
    hab.tri_mem hQ (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  convert Submodule.add_mem _ (Submodule.sub_mem _ h2 h1) h3 using 1
  abel

/-- Exchanging the last two vertices of a triangle changes the sign of its chain, modulo
boundaries, when `Φ` maps the edges `a c` and `b c` into `B`. -/
theorem swap12_mem' (hac : SegmentMapsTo Φ B a c) (hbc : SegmentMapsTo Φ B b c) :
    tri a c b + tri a b c ∈ relAffineBoundaries hQ Φ B 1 := by
  have h1 := bdry_mem_relAffineBoundaries (hQ := hQ) (Φ := Φ) (B := B) (k := 1)
    (single ![a, c, b, c] 1)
  rw [bdry_single_quadruple] at h1
  have h2 : tri c b c ∈ relAffineBoundaries hQ Φ B 1 :=
    hbc.tri_mem hQ (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have h3 : tri a c c ∈ relAffineBoundaries hQ Φ B 1 :=
    hac.tri_mem hQ (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  convert Submodule.add_mem _ (Submodule.sub_mem _ h2 h1) h3 using 1
  abel

/-- A cyclic rotation of the vertices of a triangle does not change its chain, modulo
boundaries, when `Φ` maps the edges `a b` and `a c` into `B`. -/
theorem rot_mem (hab : SegmentMapsTo Φ B a b) (hac : SegmentMapsTo Φ B a c) :
    tri b c a - tri a b c ∈ relAffineBoundaries hQ Φ B 1 := by
  have h1 : tri b c a + tri b a c ∈ relAffineBoundaries hQ Φ B 1 :=
    swap12_mem hQ hab.symm hac
  convert Submodule.sub_mem _ h1 (swap01_mem hQ hab hac) using 1
  abel

/-- Moving the vertices of a triangle: the triangles `a₀ a₁ a₂` and `b₀ b₁ b₂` differ by a
boundary modulo `B` when `Φ` maps into `B` the three tetrahedra spanned by an edge of the first
triangle and the corresponding edge of the second. -/
theorem prism_mem {a₀ a₁ a₂ b₀ b₁ b₂ : Q} (h01 : AffineMapsTo hQ Φ B ![a₀, a₁, b₀, b₁])
    (h02 : AffineMapsTo hQ Φ B ![a₀, a₂, b₀, b₂]) (h12 : AffineMapsTo hQ Φ B ![a₁, a₂, b₁, b₂]) :
    tri b₀ b₁ b₂ - tri a₀ a₁ a₂ ∈ relAffineBoundaries hQ Φ B 1 := by
  have e1 := bdry_mem_relAffineBoundaries (hQ := hQ) (Φ := Φ) (B := B) (k := 1)
    (single ![a₀, b₀, b₁, b₂] 1)
  have e2 := bdry_mem_relAffineBoundaries (hQ := hQ) (Φ := Φ) (B := B) (k := 1)
    (single ![a₀, a₁, b₁, b₂] 1)
  have e3 := bdry_mem_relAffineBoundaries (hQ := hQ) (Φ := Φ) (B := B) (k := 1)
    (single ![a₀, a₁, a₂, b₂] 1)
  rw [bdry_single_quadruple] at e1 e2 e3
  have face : ∀ {p q r s : Q} (_ : AffineMapsTo hQ Φ B ![p, q, r, s]),
      tri p r s ∈ relAffineBoundaries hQ Φ B 1 ∧ tri p q s ∈ relAffineBoundaries hQ Φ B 1 := by
    intro p q r s hpqrs
    have h1 : ![p, q, r, s] ∘ (1 : Fin 4).succAbove = ![p, r, s] := by
      funext i; fin_cases i <;> rfl
    have h2 : ![p, q, r, s] ∘ (2 : Fin 4).succAbove = ![p, q, s] := by
      funext i; fin_cases i <;> rfl
    exact ⟨single_mem_relAffineBoundaries (h1 ▸ hpqrs.comp_succAbove 1) 1,
      single_mem_relAffineBoundaries (h2 ▸ hpqrs.comp_succAbove 2) 1⟩
  obtain ⟨s1, s2⟩ := face h01
  obtain ⟨s3, s4⟩ := face h02
  obtain ⟨s5, s6⟩ := face h12
  convert Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.sub_mem _ e1 e2) e3) (Submodule.sub_mem _ s1 s2))
    (Submodule.sub_mem _ s4 s3)) (Submodule.sub_mem _ s5 s6) using 1
  abel

end Moves

section Classes

variable (R : Type v) [CommRing R] (hQ : Convex ℝ Q) (A B : Set X) (h : B ⊆ A)

/-- The class in `H_2(A, B; R)` of the affine triangle with vertices `a`, `b`, `c` of a convex
set `Q`, mapped to `X` by `Φ`: the class of the singular simplex
`Φ ∘ affineSimplex hQ ![a, b, c]`. -/
noncomputable abbrev relativeHomology.ofTriangle (Φ : C(Q, X)) (a b c : Q) :
    relativeHomology R A B h 2 :=
  relativeHomology.ofSimplex R A B h 2 (Φ.comp (affineSimplex hQ ![a, b, c]))

variable {A B} {Φ : C(Q, X)} (hΦ : ∀ x, Φ x ∈ A) {a b c m : Q}

include hΦ

/-- The class of an affine triangle is the class of the chain of its triple of vertices. -/
theorem relativeHomology.ofTriangle_eq_ofAffineChain (a b c : Q) :
    relativeHomology.ofTriangle R hQ A B h Φ a b c =
      relativeHomology.ofAffineChain R hQ A B h Φ 2 (tri a b c) :=
  (relativeHomology.ofAffineChain_single R hQ h hΦ _).symm

/-- Exchanging the first two vertices of a triangle changes the sign of its class, when `Φ`
maps the edges `a b` and `a c` into `B`. -/
theorem relativeHomology.ofTriangle_swap01 (hab : SegmentMapsTo Φ B a b)
    (hac : SegmentMapsTo Φ B a c) :
    relativeHomology.ofTriangle R hQ A B h Φ b a c =
      -relativeHomology.ofTriangle R hQ A B h Φ a b c := by
  rw [relativeHomology.ofTriangle_eq_ofAffineChain R hQ h hΦ,
    relativeHomology.ofTriangle_eq_ofAffineChain R hQ h hΦ]
  exact relativeHomology.ofAffineChain_eq_neg_of_add_mem R hQ h (swap01_mem hQ hab hac)

/-- Exchanging the last two vertices of a triangle changes the sign of its class, when `Φ`
maps the edges `a b` and `b c` into `B`. -/
theorem relativeHomology.ofTriangle_swap12 (hab : SegmentMapsTo Φ B a b)
    (hbc : SegmentMapsTo Φ B b c) :
    relativeHomology.ofTriangle R hQ A B h Φ a c b =
      -relativeHomology.ofTriangle R hQ A B h Φ a b c := by
  rw [relativeHomology.ofTriangle_eq_ofAffineChain R hQ h hΦ,
    relativeHomology.ofTriangle_eq_ofAffineChain R hQ h hΦ]
  exact relativeHomology.ofAffineChain_eq_neg_of_add_mem R hQ h (swap12_mem hQ hab hbc)

/-- **Moving a triangle.**  The triangles `a₀ a₁ a₂` and `b₀ b₁ b₂` have the same class when
`Φ` maps into `B` the three tetrahedra spanned by an edge of the first triangle and the
corresponding edge of the second. -/
theorem relativeHomology.ofTriangle_prism {a₀ a₁ a₂ b₀ b₁ b₂ : Q}
    (h01 : AffineMapsTo hQ Φ B ![a₀, a₁, b₀, b₁]) (h02 : AffineMapsTo hQ Φ B ![a₀, a₂, b₀, b₂])
    (h12 : AffineMapsTo hQ Φ B ![a₁, a₂, b₁, b₂]) :
    relativeHomology.ofTriangle R hQ A B h Φ b₀ b₁ b₂ =
      relativeHomology.ofTriangle R hQ A B h Φ a₀ a₁ a₂ := by
  rw [relativeHomology.ofTriangle_eq_ofAffineChain R hQ h hΦ,
    relativeHomology.ofTriangle_eq_ofAffineChain R hQ h hΦ]
  exact relativeHomology.ofAffineChain_eq_of_sub_mem R hQ h (prism_mem hQ h01 h02 h12)

end Classes

end AlgebraicTopology

