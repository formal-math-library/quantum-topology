import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Finset.Card
import Canon.SimplicialComplex.SingularManifold

/-!
# Bistellar flips of abstract simplicial complexes

For a complex `K` and two disjoint vertex sets `s`, `t` such that `s` is a face, `t` is not a
face and the link of `s` is the boundary of the simplex `t`, the flip `K.flip s t` removes the
faces containing `s` and adds the join of the boundary of `s` with the simplex `t`.
In a complex of dimension three these are the `1-4`, `2-3`, `3-2` and `4-1` moves.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*}

/-- Faces of a complex are nonempty. -/
theorem nonempty_of_mem {K : PreAbstractSimplicialComplex V} {f : Finset V} (hf : f ∈ K) :
    f.Nonempty :=
  (K.isRelLowerSet_faces hf).1

/-- A nonempty subset of a face is a face. -/
theorem mem_of_subset {K : PreAbstractSimplicialComplex V} {f g : Finset V} (hf : f ∈ K)
    (hg : g ⊆ f) (hne : g.Nonempty) : g ∈ K :=
  (K.isRelLowerSet_faces hf).2 hg hne

variable [DecidableEq V]

/-- The flip of `K` along `s` and `t`: the faces of `K` that do not contain `s`, together with
the nonempty subsets of `s ∪ t` that do not contain `s`. Under the side conditions `Flippable`
this is the bistellar move replacing the join of `s` with the boundary of `t` by the join of
the boundary of `s` with `t`. -/
def flip (K : PreAbstractSimplicialComplex V) (s t : Finset V) :
    PreAbstractSimplicialComplex V where
  faces := {f | ¬ s ⊆ f ∧ (f ∈ K ∨ (f.Nonempty ∧ f ⊆ s ∪ t))}
  isRelLowerSet_faces := by
    intro f hf
    refine ⟨?_, ?_⟩
    · rcases hf.2 with h | h
      · exact nonempty_of_mem h
      · exact h.1
    · intro g hgf hg
      refine ⟨fun hsg => hf.1 (hsg.trans hgf), ?_⟩
      rcases hf.2 with h | h
      · exact Or.inl (mem_of_subset h hgf hg)
      · exact Or.inr ⟨hg, hgf.trans h.2⟩

/-- Membership in a flip. -/
theorem mem_flip {K : PreAbstractSimplicialComplex V} {s t f : Finset V} :
    f ∈ K.flip s t ↔ ¬ s ⊆ f ∧ (f ∈ K ∨ (f.Nonempty ∧ f ⊆ s ∪ t)) :=
  Iff.rfl

/-- The side conditions of a bistellar flip: `s` is a face, `t` is a nonempty set of vertices
disjoint from `s` which is not a face, and the link of `s` is the boundary of the simplex `t`,
that is, a nonempty `g` is disjoint from `s` with `g ∪ s` a face exactly when `g` is a proper
subset of `t`. -/
structure Flippable (K : PreAbstractSimplicialComplex V) (s t : Finset V) : Prop where
  /-- `s` is a face. -/
  mem : s ∈ K
  /-- `t` is not a face. -/
  not_mem : t ∉ K
  /-- `t` is nonempty. -/
  nonempty : t.Nonempty
  /-- `s` and `t` are disjoint. -/
  disjoint : Disjoint s t
  /-- The link of `s` is the boundary of `t`. -/
  link_iff : ∀ g : Finset V, g.Nonempty → ((Disjoint g s ∧ g ∪ s ∈ K) ↔ g ⊂ t)

namespace Flippable

variable {K : PreAbstractSimplicialComplex V} {s t : Finset V}

/-- The face `s` of a flip is nonempty. -/
theorem nonempty_left (h : K.Flippable s t) : s.Nonempty := nonempty_of_mem h.mem

/-- A face of `K` containing `s` lies in `s ∪ t`. -/
theorem subset_union_of_mem (h : K.Flippable s t) {f : Finset V} (hf : f ∈ K) (hsf : s ⊆ f) :
    f ⊆ s ∪ t := by
  by_cases hne : (f \ s).Nonempty
  · have h1 : (f \ s) ∪ s ∈ K := by
      rw [Finset.sdiff_union_of_subset hsf]; exact hf
    have h2 := (h.link_iff (f \ s) hne).1 ⟨Finset.sdiff_disjoint, h1⟩
    intro x hx
    by_cases hxs : x ∈ s
    · exact Finset.mem_union_left _ hxs
    · exact Finset.mem_union_right _ (h2.1 (Finset.mem_sdiff.2 ⟨hx, hxs⟩))
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    exact hne.trans Finset.subset_union_left

/-- A face of `K` does not contain `t`. -/
theorem not_subset_of_mem (h : K.Flippable s t) {f : Finset V} (hf : f ∈ K) : ¬ t ⊆ f :=
  fun htf => h.not_mem (mem_of_subset hf htf h.nonempty)

/-- A nonempty subset of `s ∪ t` that does not contain `t` is a face of `K`. -/
theorem mem_of_subset_union (h : K.Flippable s t) {f : Finset V} (hne : f.Nonempty)
    (hf : f ⊆ s ∪ t) (htf : ¬ t ⊆ f) : f ∈ K := by
  by_cases hne' : (f ∩ t).Nonempty
  · have h1 : f ∩ t ⊂ t := by
      refine ⟨Finset.inter_subset_right, fun h2 => htf ?_⟩
      exact fun x hx => (Finset.mem_inter.1 (h2 hx)).1
    have h2 := ((h.link_iff (f ∩ t) hne').2 h1).2
    refine mem_of_subset h2 ?_ hne
    intro x hx
    rcases Finset.mem_union.1 (hf hx) with hxs | hxt
    · exact Finset.mem_union_right _ hxs
    · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hx, hxt⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne'
    refine mem_of_subset h.mem ?_ hne
    intro x hx
    rcases Finset.mem_union.1 (hf hx) with hxs | hxt
    · exact hxs
    · exact absurd (Finset.mem_inter.2 ⟨hx, hxt⟩) (by simp [hne'])

/-- Flipping back: the flip of `K.flip s t` along `t` and `s` is `K`. -/
theorem flip_flip (h : K.Flippable s t) : (K.flip s t).flip t s = K := by
  ext f
  change f ∈ (K.flip s t).flip t s ↔ f ∈ K
  rw [mem_flip, mem_flip, Finset.union_comm t s]
  constructor
  · rintro ⟨htf, (⟨-, hK | hst⟩ | hst)⟩
    · exact hK
    · exact h.mem_of_subset_union hst.1 hst.2 htf
    · exact h.mem_of_subset_union hst.1 hst.2 htf
  · intro hf
    refine ⟨h.not_subset_of_mem hf, ?_⟩
    by_cases hsf : s ⊆ f
    · exact Or.inr ⟨nonempty_of_mem hf, h.subset_union_of_mem hf hsf⟩
    · exact Or.inl ⟨hsf, Or.inl hf⟩

/-- The side conditions of the reverse flip hold in the flipped complex. -/
theorem symm (h : K.Flippable s t) : (K.flip s t).Flippable t s where
  mem := by
    rw [mem_flip]
    refine ⟨fun hst => ?_, Or.inr ⟨h.nonempty, Finset.subset_union_right⟩⟩
    obtain ⟨x, hx⟩ := h.nonempty_left
    exact Finset.disjoint_left.1 h.disjoint hx (hst hx)
  not_mem := by
    rw [mem_flip]
    exact fun h1 => h1.1 subset_rfl
  nonempty := h.nonempty_left
  disjoint := h.disjoint.symm
  link_iff := by
    intro g hg
    rw [mem_flip]
    constructor
    · rintro ⟨hgt, hsg, h1 | h1⟩
      · exact absurd Finset.subset_union_right (h.not_subset_of_mem h1)
      · refine ⟨?_, fun hsg' => hsg (hsg'.trans Finset.subset_union_left)⟩
        intro x hx
        rcases Finset.mem_union.1 (h1.2 (Finset.mem_union_left _ hx)) with hxs | hxt
        · exact hxs
        · exact absurd hxt (Finset.disjoint_left.1 hgt hx)
    · intro hgs
      refine ⟨Finset.disjoint_of_subset_left hgs.1 h.disjoint, ?_, Or.inr ⟨hg.mono
        Finset.subset_union_left, ?_⟩⟩
      · intro hsg
        apply hgs.2
        intro x hx
        rcases Finset.mem_union.1 (hsg hx) with hxg | hxt
        · exact hxg
        · exact absurd hxt (Finset.disjoint_left.1 h.disjoint hx)
      · exact Finset.union_subset (hgs.1.trans Finset.subset_union_left)
          Finset.subset_union_right

end Flippable

end PreAbstractSimplicialComplex

/-!
# Links in a flipped complex

The link of a face in a bistellar flip `K.flip s t` is computed from the link of that face in
`K`: it is unchanged for a face outside `s ∪ t`, it is again a flip for a face of `K` inside
`s ∪ t`, and it is the boundary of a simplex for a new face.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- Membership in a link. -/
theorem mem_link {K : PreAbstractSimplicialComplex V} {s g : Finset V} :
    g ∈ K.link s ↔ g.Nonempty ∧ Disjoint g s ∧ g ∪ s ∈ K :=
  Iff.rfl

/-- The boundary of the simplex with vertex set `u`: all nonempty proper subsets of `u`. -/
def simplexBoundaryB (u : Finset V) : PreAbstractSimplicialComplex V where
  faces := {g | g.Nonempty ∧ g ⊂ u}
  isRelLowerSet_faces := by
    intro g hg
    exact ⟨hg.1, fun g' hg' hne => ⟨hne, lt_of_le_of_lt hg' hg.2⟩⟩

omit [DecidableEq V] in
/-- Membership in the boundary of a simplex. -/
theorem mem_simplexBoundary {u g : Finset V} : g ∈ simplexBoundaryB u ↔ g.Nonempty ∧ g ⊂ u :=
  Iff.rfl

/-- In a flippable position the link of `s` is the boundary of the simplex `t`. -/
theorem Flippable.link_eq {K : PreAbstractSimplicialComplex V} {s t : Finset V}
    (h : K.Flippable s t) : K.link s = simplexBoundaryB t := by
  ext g
  change g ∈ K.link s ↔ g ∈ simplexBoundaryB t
  rw [mem_link, mem_simplexBoundary]
  constructor
  · rintro ⟨hne, hd, hm⟩
    exact ⟨hne, (h.link_iff g hne).1 ⟨hd, hm⟩⟩
  · rintro ⟨hne, hg⟩
    exact ⟨hne, (h.link_iff g hne).2 hg⟩

/-- The link of a set `f ⊆ s ∪ t` in the flip of `K` along `s`, `t` is the flip of the link of
`f` in `K` along what is left of `s` and `t`. -/
theorem link_flip_of_subset (K : PreAbstractSimplicialComplex V) {s t f : Finset V}
    (hf : f ⊆ s ∪ t) : (K.flip s t).link f = (K.link f).flip (s \ f) (t \ f) := by
  ext g
  change g ∈ (K.flip s t).link f ↔ g ∈ (K.link f).flip (s \ f) (t \ f)
  rw [mem_link, mem_flip, mem_flip, mem_link]
  have e1 : s \ f ⊆ g ↔ s ⊆ g ∪ f := sdiff_le_iff'
  have e2 : g ⊆ s \ f ∪ t \ f ↔ g ⊆ s ∪ t ∧ Disjoint g f := by
    rw [← Finset.union_sdiff_distrib, Finset.subset_sdiff]
  have e3 : g ∪ f ⊆ s ∪ t ↔ g ⊆ s ∪ t := by
    rw [Finset.union_subset_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, hf⟩⟩
  rw [e1, e2, e3]
  constructor
  · rintro ⟨hne, hd, hs, h | h⟩
    · exact ⟨hs, Or.inl ⟨hne, hd, h⟩⟩
    · exact ⟨hs, Or.inr ⟨hne, h.2, hd⟩⟩
  · rintro ⟨hs, ⟨hne, hd, h⟩ | ⟨hne, h, hd⟩⟩
    · exact ⟨hne, hd, hs, Or.inl h⟩
    · exact ⟨hne, hd, hs, Or.inr ⟨hne.mono Finset.subset_union_left, h⟩⟩

/-- For a set `f ⊆ s ∪ t` containing neither `s` nor `t`, the link of `f` is again in a
flippable position, along what is left of `s` and `t`. -/
theorem Flippable.link {K : PreAbstractSimplicialComplex V} {s t f : Finset V}
    (h : K.Flippable s t) (hf : f ⊆ s ∪ t) (hsf : ¬ s ⊆ f) (htf : ¬ t ⊆ f) :
    (K.link f).Flippable (s \ f) (t \ f) where
  mem := by
    rw [mem_link]
    refine ⟨?_, Finset.sdiff_disjoint, ?_⟩
    · rw [Finset.sdiff_nonempty]
      exact hsf
    · rw [Finset.sdiff_union_self_eq_union]
      refine h.mem_of_subset_union (h.nonempty_left.mono Finset.subset_union_left)
        (Finset.union_subset Finset.subset_union_left hf) fun hts => htf ?_
      intro x hx
      rcases Finset.mem_union.1 (hts hx) with hxs | hxf
      · exact absurd hx (Finset.disjoint_left.1 h.disjoint hxs)
      · exact hxf
  not_mem := by
    rw [mem_link]
    rintro ⟨-, -, hm⟩
    rw [Finset.sdiff_union_self_eq_union] at hm
    exact h.not_subset_of_mem hm Finset.subset_union_left
  nonempty := by
    rw [Finset.sdiff_nonempty]
    exact htf
  disjoint := Finset.disjoint_of_subset_left Finset.sdiff_subset
    (Finset.disjoint_of_subset_right Finset.sdiff_subset h.disjoint)
  link_iff := by
    intro g hg
    rw [mem_link]
    constructor
    · rintro ⟨hgs, -, hd, hm⟩
      have hd1 : Disjoint g f := Finset.disjoint_of_subset_left Finset.subset_union_left hd
      have hm' : g ∪ s ∪ f ∈ K := by
        have : g ∪ s \ f ∪ f = g ∪ s ∪ f := by
          rw [Finset.union_assoc, Finset.sdiff_union_self_eq_union, Finset.union_assoc]
        rw [← this]
        exact hm
      have hsub : g ∪ s ∪ f ⊆ s ∪ t := h.subset_union_of_mem hm'
        (Finset.subset_union_right.trans Finset.subset_union_left)
      have hgs' : Disjoint g s := by
        rw [Finset.disjoint_left]
        intro x hxg hxs
        by_cases hxf : x ∈ f
        · exact Finset.disjoint_left.1 hd1 hxg hxf
        · exact Finset.disjoint_left.1 hgs hxg (Finset.mem_sdiff.2 ⟨hxs, hxf⟩)
      have hgt : g ⊆ t := by
        intro x hx
        rcases Finset.mem_union.1 (hsub (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
          with hxs | hxt
        · exact absurd hxs (Finset.disjoint_left.1 hgs' hx)
        · exact hxt
      refine ⟨?_, fun hsub' => h.not_subset_of_mem hm' ?_⟩
      · intro x hx
        exact Finset.mem_sdiff.2 ⟨hgt hx, Finset.disjoint_left.1 hd1 hx⟩
      · intro x hx
        by_cases hxf : x ∈ f
        · exact Finset.mem_union_right _ hxf
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (hsub' (Finset.mem_sdiff.2 ⟨hx, hxf⟩)))
    · intro hg'
      have hgt : g ⊆ t := hg'.1.trans Finset.sdiff_subset
      have hd1 : Disjoint g f := by
        rw [Finset.disjoint_left]
        intro x hx hxf
        exact (Finset.mem_sdiff.1 (hg'.1 hx)).2 hxf
      have hgs' : Disjoint g s := Finset.disjoint_of_subset_left hgt h.disjoint.symm
      refine ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hgs',
        hg.mono Finset.subset_union_left, ?_, ?_⟩
      · rw [Finset.disjoint_union_left]
        exact ⟨hd1, Finset.sdiff_disjoint⟩
      · have : g ∪ s \ f ∪ f = g ∪ s ∪ f := by
          rw [Finset.union_assoc, Finset.sdiff_union_self_eq_union, Finset.union_assoc]
        rw [this]
        refine h.mem_of_subset_union (hg.mono (Finset.subset_union_left.trans
          Finset.subset_union_left)) ?_ fun hts => hg'.2 ?_
        · exact Finset.union_subset (Finset.union_subset (hgt.trans Finset.subset_union_right)
            Finset.subset_union_left) hf
        · intro x hx
          have hxt := (Finset.mem_sdiff.1 hx).1
          rcases Finset.mem_union.1 (hts hxt) with hx1 | hxf
          · rcases Finset.mem_union.1 hx1 with hxg | hxs
            · exact hxg
            · exact absurd hxt (Finset.disjoint_left.1 h.disjoint hxs)
          · exact absurd hxf (Finset.mem_sdiff.1 hx).2

/-- The link of a set not contained in `s ∪ t` is not changed by the flip along `s`, `t`. -/
theorem Flippable.link_flip_of_not_subset {K : PreAbstractSimplicialComplex V}
    {s t f : Finset V} (h : K.Flippable s t) (hf : ¬ f ⊆ s ∪ t) :
    (K.flip s t).link f = K.link f := by
  ext g
  change g ∈ (K.flip s t).link f ↔ g ∈ K.link f
  rw [mem_link, mem_link, mem_flip]
  constructor
  · rintro ⟨hne, hd, -, hm | hm⟩
    · exact ⟨hne, hd, hm⟩
    · exact absurd (Finset.subset_union_right.trans hm.2) hf
  · rintro ⟨hne, hd, hm⟩
    refine ⟨hne, hd, fun hs => hf ?_, Or.inl hm⟩
    exact Finset.subset_union_right.trans (h.subset_union_of_mem hm hs)

/-- The link of a set `f ⊆ s ∪ t` that contains `t` in the flip along `s`, `t` is the boundary
of the simplex on the vertices of `s` outside `f`. -/
theorem Flippable.link_flip_of_subset_right {K : PreAbstractSimplicialComplex V}
    {s t f : Finset V} (h : K.Flippable s t) (hf : f ⊆ s ∪ t) (htf : t ⊆ f) :
    (K.flip s t).link f = simplexBoundaryB (s \ f) := by
  ext g
  change g ∈ (K.flip s t).link f ↔ g ∈ simplexBoundaryB (s \ f)
  rw [mem_link, mem_simplexBoundary, mem_flip]
  constructor
  · rintro ⟨hne, hd, hs, hm | hm⟩
    · exact absurd (htf.trans Finset.subset_union_right) (h.not_subset_of_mem hm)
    · refine ⟨hne, ?_, fun hsub => hs ?_⟩
      · intro x hx
        have hxf : x ∉ f := Finset.disjoint_left.1 hd hx
        rcases Finset.mem_union.1 (hm.2 (Finset.mem_union_left _ hx)) with hxs | hxt
        · exact Finset.mem_sdiff.2 ⟨hxs, hxf⟩
        · exact absurd (htf hxt) hxf
      · intro x hx
        by_cases hxf : x ∈ f
        · exact Finset.mem_union_right _ hxf
        · exact Finset.mem_union_left _ (hsub (Finset.mem_sdiff.2 ⟨hx, hxf⟩))
  · rintro ⟨hne, hg⟩
    have hd : Disjoint g f := by
      rw [Finset.disjoint_left]
      intro x hx hxf
      exact (Finset.mem_sdiff.1 (hg.1 hx)).2 hxf
    refine ⟨hne, hd, fun hs => hg.2 ?_, Or.inr ⟨hne.mono Finset.subset_union_left, ?_⟩⟩
    · intro x hx
      rcases Finset.mem_union.1 (hs (Finset.mem_sdiff.1 hx).1) with hxg | hxf
      · exact hxg
      · exact absurd hxf (Finset.mem_sdiff.1 hx).2
    · exact Finset.union_subset ((hg.1.trans Finset.sdiff_subset).trans
        Finset.subset_union_left) hf

/-- A flip of a complex with finitely many faces has finitely many faces. -/
theorem finite_faces_flip {K : PreAbstractSimplicialComplex V} (s t : Finset V)
    (hK : K.faces.Finite) : (K.flip s t).faces.Finite := by
  refine (hK.union (s ∪ t).powerset.finite_toSet).subset ?_
  rintro f ⟨-, hf | hf⟩
  · exact Or.inl hf
  · exact Or.inr (Finset.mem_coe.2 (Finset.mem_powerset.2 hf.2))

end PreAbstractSimplicialComplex
