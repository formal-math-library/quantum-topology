/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.SimplicialComplex.Ordered
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sum.Order

/-!
# The cone cylinder over a subcomplex

Let `L` be a complex, the bottom, and `A` a complex, the top, whose vertices have carriers in a
base in which `L` sits by `ι`.  The cone cylinder has a centre for every simplex `σ` of `L`; the
cell over `σ` is the cone at its centre over `σ` at the bottom, the part of the top that is
carried in `σ`, and the cells over the boundary of `σ`.  So a simplex consists of the centres of
a chain of simplices of `L` together with a simplex of the bottom or of the top that lies in, or
over, the least member of the chain.  Subdividing the top changes the cylinder by the same
subdivision, and the bottom stays as it is.

* `PreAbstractSimplicialComplex.CollarVertex`: the vertices, ordered with the centres last.
* `PreAbstractSimplicialComplex.collar`: the cylinder.
* `PreAbstractSimplicialComplex.collared`: the top together with the cylinder below it.
* `PreAbstractSimplicialComplex.coneOff`: a complex with a cone at a new last vertex over the
  image of a complex.
* `PreAbstractSimplicialComplex.collarOrderings`: its orientation, from the set of the triangles
  `(a, b, c)` of the bottom that are induced by the part beyond the top, by the rule that
  `(a, b, c, d)` is positive for the fourth vertex `d` beyond.
-/

namespace PreAbstractSimplicialComplex

/-- The vertices of a cone cylinder: those of the top, those of the bottom and the centres of
the simplices of the bottom. -/
inductive CollarVertex (U V : Type*) : Type _
  /-- A vertex of the top. -/
  | top (v : V)
  /-- A vertex of the bottom. -/
  | bottom (u : U)
  /-- The centre of a simplex of the bottom. -/
  | centre (σ : {σ : Finset U // σ.Nonempty})
  deriving DecidableEq

namespace CollarVertex

variable {U V : Type*}

/-- The vertices of a cone cylinder as a sum. -/
def code : CollarVertex U V → V ⊕ₗ (U ⊕ₗ Colex (Finset U))
  | top v => toLex (.inl v)
  | bottom u => toLex (.inr (toLex (.inl u)))
  | centre σ => toLex (.inr (toLex (.inr (toColex σ.1))))

theorem code_injective : Function.Injective (code (U := U) (V := V)) := by
  rintro (v | u | σ) (v' | u' | σ') h <;> simp_all [code, Subtype.ext_iff]

theorem top_injective : Function.Injective (top (U := U) (V := V)) := fun _ _ h => top.inj h

theorem bottom_injective : Function.Injective (bottom (U := U) (V := V)) :=
  fun _ _ h => bottom.inj h

theorem centre_injective : Function.Injective (centre (U := U) (V := V)) :=
  fun _ _ h => centre.inj h

/-- The centres come last; within each kind the given orders are kept. -/
instance [LinearOrder U] [LinearOrder V] : LinearOrder (CollarVertex U V) :=
  { LinearOrder.lift' code code_injective with
    toDecidableEq := inferInstance
    compare_eq_compareOfLessAndEq := fun a b => by
      let := LinearOrder.lift' (code (U := U) (V := V)) code_injective
      exact (LinearOrder.compare_eq_compareOfLessAndEq a b).trans (by congr 1) }

noncomputable instance [Fintype U] [Fintype V] : Fintype (CollarVertex U V) :=
  Fintype.ofInjective (fun a => (match a with
    | top v => Sum.inl v
    | bottom u => Sum.inr (Sum.inl u)
    | centre σ => Sum.inr (Sum.inr σ.1) : V ⊕ U ⊕ Finset U))
    (by rintro (v | u | σ) (v' | u' | σ') h <;> simp_all [Subtype.ext_iff])

/-- The vertex of the bottom that stands for a vertex of a cone cylinder over the bottom itself:
the vertex, or the least vertex of the simplex of a centre. -/
def foot [LinearOrder U] : CollarVertex U U → U
  | top u => u
  | bottom u => u
  | centre σ => σ.1.min' σ.2

/-- The top and bottom exchanged. -/
def swap : CollarVertex U U → CollarVertex U U
  | top u => bottom u
  | bottom u => top u
  | centre σ => centre σ

@[simp] theorem swap_swap (a : CollarVertex U U) : a.swap.swap = a := by cases a <;> rfl

end CollarVertex

open CollarVertex

variable {U V W : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq W]

/-- The vertices of the top in a set of vertices of a cone cylinder. -/
noncomputable def topPart (t : Finset (CollarVertex U V)) : Finset V :=
  t.preimage CollarVertex.top top_injective.injOn

/-- The vertices of the bottom in a set of vertices of a cone cylinder. -/
noncomputable def bottomPart (t : Finset (CollarVertex U V)) : Finset U :=
  t.preimage CollarVertex.bottom bottom_injective.injOn

/-- The simplices whose centres lie in a set of vertices of a cone cylinder. -/
noncomputable def centrePart (t : Finset (CollarVertex U V)) :
    Finset {σ : Finset U // σ.Nonempty} :=
  t.preimage CollarVertex.centre centre_injective.injOn

omit [DecidableEq U] [DecidableEq V] in
@[simp] theorem mem_topPart {t : Finset (CollarVertex U V)} {v : V} :
    v ∈ topPart t ↔ CollarVertex.top v ∈ t := Finset.mem_preimage

omit [DecidableEq U] [DecidableEq V] in
@[simp] theorem mem_bottomPart {t : Finset (CollarVertex U V)} {u : U} :
    u ∈ bottomPart t ↔ CollarVertex.bottom u ∈ t := Finset.mem_preimage

omit [DecidableEq U] [DecidableEq V] in
@[simp] theorem mem_centrePart {t : Finset (CollarVertex U V)}
    {σ : {σ : Finset U // σ.Nonempty}} :
    σ ∈ centrePart t ↔ CollarVertex.centre σ ∈ t := Finset.mem_preimage

/-- The cone cylinder over `L` below the part of `A` that is carried in the image of `L`. -/
def collar (L : PreAbstractSimplicialComplex U) (A : Set (Finset V)) (car : V → Finset W)
    (ι : U → W) : PreAbstractSimplicialComplex (CollarVertex U V) where
  faces := {t | t.Nonempty ∧
    (∀ σ ∈ centrePart t, σ.1 ∈ L.faces ∧ ∀ τ ∈ centrePart t, σ.1 ⊆ τ.1 ∨ τ.1 ⊆ σ.1) ∧
    (bottomPart t = ∅ ∨ (topPart t = ∅ ∧ bottomPart t ∈ L.faces)) ∧
    (topPart t = ∅ ∨ (topPart t ∈ A ∧ ∃ σ ∈ L.faces, (topPart t).biUnion car ⊆ σ.image ι)) ∧
    (∀ σ ∈ centrePart t, bottomPart t ⊆ σ.1 ∧ (topPart t).biUnion car ⊆ σ.1.image ι) ∧
    ∀ s ⊆ topPart t, s.Nonempty → s ∈ A}
  isRelLowerSet_faces := by
    rintro t ⟨hne, hC, hB, hT, hle, hA⟩
    refine ⟨hne, fun s hst hs => ?_⟩
    have hc : centrePart s ⊆ centrePart t := fun _ h => mem_centrePart.2 (hst (mem_centrePart.1 h))
    have hb : bottomPart s ⊆ bottomPart t := fun _ h => mem_bottomPart.2 (hst (mem_bottomPart.1 h))
    have ht : topPart s ⊆ topPart t := fun _ h => mem_topPart.2 (hst (mem_topPart.1 h))
    refine ⟨hs, fun σ hσ => ⟨(hC σ (hc hσ)).1, fun τ hτ => (hC σ (hc hσ)).2 τ (hc hτ)⟩,
      ?_, ?_, fun σ hσ => ⟨hb.trans (hle σ (hc hσ)).1,
        (Finset.biUnion_subset_biUnion_of_subset_left car ht).trans (hle σ (hc hσ)).2⟩,
      fun r hr => hA r (hr.trans ht)⟩
    · rcases (bottomPart s).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · obtain h' | ⟨h₁, h₂⟩ := hB
        · exact absurd (Finset.subset_empty.1 (h' ▸ hb)) h.ne_empty
        · exact Or.inr ⟨Finset.subset_empty.1 (h₁ ▸ ht), mem_faces_of_subset h₂ hb h⟩
    · rcases (topPart s).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · obtain h' | ⟨-, σ, hσ, hsub⟩ := hT
        · exact absurd (Finset.subset_empty.1 (h' ▸ ht)) h.ne_empty
        · exact Or.inr ⟨hA _ ht h, σ, hσ,
            (Finset.biUnion_subset_biUnion_of_subset_left car ht).trans hsub⟩

/-- The complex `A` together with the cone cylinder below it. -/
def collared (L : PreAbstractSimplicialComplex U) (A : PreAbstractSimplicialComplex V)
    (car : V → Finset W) (ι : U → W) : PreAbstractSimplicialComplex (CollarVertex U V) where
  faces := Finset.image CollarVertex.top '' A.faces ∪ (collar L A.faces car ι).faces
  isRelLowerSet_faces := by
    rintro t (⟨a, ha, rfl⟩ | ht)
    · refine ⟨(A.isRelLowerSet_faces ha).1.image _, fun s hs hne => Or.inl ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.subset_image_iff.1 hs
      exact ⟨b, mem_faces_of_subset ha hb (Finset.image_nonempty.1 hne), rfl⟩
    · exact ⟨((collar L A.faces car ι).isRelLowerSet_faces ht).1,
        fun s hs hne => Or.inr (mem_faces_of_subset ht hs hne)⟩

/-- A complex completed by the cone at a new last vertex over the image of a complex under
`ι`. -/
def coneOff (K : PreAbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex U)
    (ι : U → V) : PreAbstractSimplicialComplex (WithTop V) where
  faces := {t | t.Nonempty ∧
    ((∃ s ∈ K.faces, s.image ((↑) : V → WithTop V) = t) ∨
      ∃ s, (s = ∅ ∨ s ∈ L.faces) ∧ t ⊆ insert ⊤ (s.image fun u => (ι u : WithTop V)))}
  isRelLowerSet_faces := by
    rintro t ⟨hne, ht⟩
    refine ⟨hne, fun u hu hu' => ⟨hu', ?_⟩⟩
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, hts⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.subset_image_iff.1 hu
      exact Or.inl ⟨b, mem_faces_of_subset hs hb (Finset.image_nonempty.1 hu'), rfl⟩
    · exact Or.inr ⟨s, hs, hu.trans hts⟩

/-- The positively ordered tetrahedra of a cone cylinder, for the set `pos` of ordered triangles
of the bottom induced from beyond the top. -/
def collarOrderings (ι : U → V) (pos : Set (Fin 3 → U)) : Set (Fin 4 → CollarVertex U V) :=
  {w | ∃ (a b c : U) (π : Equiv.Perm (Fin 4)), ![a, b, c] ∈ pos ∧ Equiv.Perm.sign π = 1 ∧
    ∃ (Z Zab Za Zb : {σ : Finset U // σ.Nonempty}), Z.1 = {a, b, c} ∧ Zab.1 = {a, b} ∧
      Za.1 = {a} ∧ Zb.1 = {b} ∧
      (w = ![.bottom a, .bottom b, .bottom c, .centre Z] ∘ π ∨
        w = ![.bottom b, .bottom a, .centre Zab, .centre Z] ∘ π ∨
        w = ![.bottom a, .centre Za, .centre Zab, .centre Z] ∘ π ∨
        w = ![.centre Zb, .bottom b, .centre Zab, .centre Z] ∘ π ∨
        w = ![.top (ι b), .top (ι a), .top (ι c), .centre Z] ∘ π ∨
        w = ![.top (ι a), .top (ι b), .centre Zab, .centre Z] ∘ π ∨
        w = ![.centre Za, .top (ι a), .centre Zab, .centre Z] ∘ π ∨
        w = ![.top (ι b), .centre Zb, .centre Zab, .centre Z] ∘ π)}

end PreAbstractSimplicialComplex
