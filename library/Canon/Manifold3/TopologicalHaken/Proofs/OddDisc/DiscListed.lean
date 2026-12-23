/-
The disc search on the triangulation of a listed space.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.ListTriangulation
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.DiscSearch
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.VertexDiscOff
import Canon.Other.Proofs.Lemmas.Manifold.NormalSurface.VertexBound
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.VertexVector

/-!
# The disc test of a listed space

The disc search runs on the members of a list rewritten on the numbers of its used labels, which
are the tetrahedra of the triangulation of its space.  With a disc labelling the bound on minimal
vertex solutions makes it find a disc whenever there is an odd pattern.

## Main definitions and results

* `NormalSurfaces.Haken.listRimTest`, with `NormalSurfaces.Haken.primrec_listRimTest`: the search
  with given edges left free; `NormalSurfaces.Haken.listDiscTest` leaves none free.
* `NormalSurfaces.Haken.exists_of_listRimTest`, `NormalSurfaces.Haken.listRimTest_of_exists`.
* `NormalSurfaces.Haken.exists_of_listDiscTest`.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern Manifold3

namespace NormalSurfaces.Haken

/-- Pairs of labels of a list, read in the numbering of its used labels. -/
def compactPairs (d : ℕ × List (List ℕ)) (z : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  z.map fun p => ((usedLabels d).idxOf p.1, (usedLabels d).idxOf p.2)

/-- Whether some values on the sides of a list have a disc that is odd on them and leaves the edges
at the given pairs of labels free. -/
def listRimTest (d : ℕ × List (List ℕ)) (z : List (ℕ × ℕ)) : Bool :=
  hasOddDiscList (usedLabels d).length
    (tetraList ((usedLabels d).length - 1, compactMembers d)) (compactPairs d z)

/-- Whether some values on the sides of a list have a disc that is odd on them. -/
def listDiscTest (d : ℕ × List (List ℕ)) : Bool := listRimTest d []

/-- The edges of a listed triangulation that lie at the given pairs of labels. -/
abbrev listAvoided (d : ℕ × List (List ℕ)) (z : List (ℕ × ℕ)) :
    Finset (Finset (Fin (usedLabels d).length)) :=
  avoidedEdges (usedLabels d).length (compactPairs d z)

/-- The rim test is primitive recursive. -/
theorem primrec_listRimTest : Primrec₂ listRimTest :=
  have hd : Primrec fun q : (ℕ × List (List ℕ)) × List (ℕ × ℕ) => q.1 := Primrec.fst
  have hu : Primrec fun q : (ℕ × List (List ℕ)) × List (ℕ × ℕ) => usedLabels q.1 :=
    primrec_usedLabels.comp hd
  have hn : Primrec fun q : (ℕ × List (List ℕ)) × List (ℕ × ℕ) => (usedLabels q.1).length :=
    Primrec.list_length.comp hu
  have hx : Primrec fun q : ((ℕ × List (List ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      ((usedLabels q.1.1).idxOf q.2.1, (usedLabels q.1.1).idxOf q.2.2) :=
    Primrec.pair (Primrec.list_idxOf.comp (Primrec.fst.comp Primrec.snd) (hu.comp Primrec.fst))
      (Primrec.list_idxOf.comp (Primrec.snd.comp Primrec.snd) (hu.comp Primrec.fst))
  primrec_hasOddDiscList hn (primrec_tetraList.comp
    (Primrec.pair (Primrec.nat_sub.comp hn (Primrec.const 1))
      (primrec_compactMembers.comp hd))) (Primrec.list_map Primrec.snd hx.to₂)

/-- The disc test is primitive recursive. -/
theorem primrec_listDiscTest : Primrec listDiscTest :=
  primrec_listRimTest.comp Primrec.id (Primrec.const [])

variable {d : ℕ × List (List ℕ)}

/-- The rewritten members are the tetrahedra of the triangulation. -/
theorem isMemberList_listTriangulation (hd : IsTetrahedronList d) :
    IsMemberList (tetraList ((usedLabels d).length - 1, compactMembers d))
      (listTriangulation d).tetraComplex := by
  have hlt : ∀ l ∈ d.2, ∀ v ∈ l, (usedLabels d).idxOf v < (usedLabels d).length := fun l hl v hv =>
    List.idxOf_lt_length_iff.2 (mem_usedLabels.2 ⟨((hd l hl).2.2 v hv).2, l, hl, hv⟩)
  have hsort : ∀ l ∈ d.2, ∀ x, x ∈ sortLabels ((usedLabels d).length - 1)
      (l.map (usedLabels d).idxOf) ↔ x ∈ l.map (usedLabels d).idxOf := fun l hl x => by
    rw [mem_sortLabels]
    refine ⟨fun hx => hx.2, fun hx => ⟨?_, hx⟩⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    have := hlt l hl v hv
    omega
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm v hv => ?_, nodup_tetraList _, fun q => ?_⟩ <;>
    first
      | obtain ⟨k, hk, rfl⟩ := mem_tetraList.1 hm
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hk
      | skip
  · obtain ⟨h4, hnd, -⟩ := hd l hl
    have hmap : (l.map (usedLabels d).idxOf).Nodup := hnd.map_on fun a ha b _ e =>
      (List.idxOf_inj (List.idxOf_lt_length_iff.1 (hlt l hl a ha))).1 e
    refine Eq.trans ?_ ((List.length_map _).trans h4 : (l.map (usedLabels d).idxOf).length = 4)
    rw [← List.toFinset_card_of_nodup (nodup_sortLabels _ _), ← List.toFinset_card_of_nodup hmap]
    exact congrArg Finset.card (Finset.ext fun x => by simpa using hsort l hl x)
  · exact List.pairwise_lt_range.filter _
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ((hsort l hl v).1 hv)
    exact hlt l hl u hu
  · rw [mem_tets_listTriangulation hd]
    have hset : ∀ l ∈ d.2, (Finset.univ.filter fun i : Fin (usedLabels d).length => (i : ℕ) ∈
        sortLabels ((usedLabels d).length - 1) (l.map (usedLabels d).idxOf)) =
          memberNumbers l := fun l hl => by
      rw [← filter_mem_compactMember hd hl]
      exact Finset.filter_congr fun i _ => hsort l hl i
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨_, mem_tetraList.2 ⟨_, List.mem_map_of_mem hl, rfl⟩, (hset l hl).symm⟩
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨k, hk, rfl⟩ := mem_tetraList.1 hm
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hk
      exact ⟨l, hl, (hset l hl).symm⟩

/-- **A passed rim test has a disc that is odd on values which add up on the boundary and leaves
the given edges free.** -/
theorem exists_of_listRimTest (hd : IsTetrahedronList d) {z : List (ℕ × ℕ)}
    (hK : (listTriangulation d).tetraComplex.IsPseudoManifold) (ht : listRimTest d z = true) :
    ∃ w : Fin (usedLabels d).length → Fin (usedLabels d).length → ZMod 2,
      (∀ F, (listTriangulation d).tetraComplex.IsBoundaryTriangle F →
        ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, w a b + w b c = w a c) ∧
      ∃ v, ∃ hv : (listTriangulation d).tetraComplex.IsAdmissible v,
        (ofVector hK hv).IsOddSpanning ((listTriangulation d).tetraComplex.capEdges w) ∧
          (ofVector hK hv).IsConnected ∧ ∀ e ∈ listAvoided d z, (ofVector hK hv).count e = 0 :=
  (isMemberList_listTriangulation hd).exists_of_hasOddDiscList hK ht

/-- **With a disc labelling an odd pattern off the given edges passes the rim test.** -/
theorem listRimTest_of_exists (hd : IsTetrahedronList d) {z : List (ℕ × ℕ)}
    (hK : (listTriangulation d).tetraComplex.IsPseudoManifold)
    {ε : Finset (Fin (usedLabels d).length) → ZMod 2}
    (hε : (listTriangulation d).tetraComplex.IsOrientation ε) {G : Type*} [Group G]
    {a : Fin (usedLabels d).length → Fin (usedLabels d).length → G}
    (ha : IsDiscLabelling (listTriangulation d).tetraComplex a)
    {w : Fin (usedLabels d).length → Fin (usedLabels d).length → ZMod 2}
    (hw : ∀ F, (listTriangulation d).tetraComplex.IsBoundaryTriangle F →
      ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, w x y + w y z = w x z)
    (hP : ∃ P : (listTriangulation d).tetraComplex.Pattern,
      P.IsOddSpanning ((listTriangulation d).tetraComplex.capEdges w) ∧
        ∀ e ∈ listAvoided d z, P.count e = 0) :
    listRimTest d z = true := by
  obtain ⟨v, hv, hvv, hprim, hspan, hc, hoff⟩ := exists_vertex_isOddSpanning_off hK hε ha
    (μ := (listTriangulation d).tetraComplex.capEdges w)
    (fun e he => ⟨(Finset.mem_filter.1 he).1, exists_boundary_of_mem_capEdges he⟩) hP
  have hmin := Triangulation.isMinimalVertexSolution_onDiscTypes hK hv hvv hspan.1 hc
    (exists_boundary_incidence_of_countOn_capEdges hspan.2)
  exact (isMemberList_listTriangulation hd).hasOddDiscList_of_exists hK hw hv hvv hprim hspan hc
    hoff fun t ht U hU => (hmin.le_two_pow_and_size_le _ (Triangulation.discType ht hU)).1

/-- **A passed disc test has a disc that is odd on values which add up on the boundary.** -/
theorem exists_of_listDiscTest (hd : IsTetrahedronList d)
    (hK : (listTriangulation d).tetraComplex.IsPseudoManifold) (ht : listDiscTest d = true) :
    ∃ w : Fin (usedLabels d).length → Fin (usedLabels d).length → ZMod 2,
      (∀ F, (listTriangulation d).tetraComplex.IsBoundaryTriangle F →
        ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, w a b + w b c = w a c) ∧
      ∃ v, ∃ hv : (listTriangulation d).tetraComplex.IsAdmissible v,
        (ofVector hK hv).IsOddSpanning ((listTriangulation d).tetraComplex.capEdges w) ∧
          (ofVector hK hv).IsConnected :=
  let ⟨w, hw, v, hv, hP, hc, _⟩ := exists_of_listRimTest hd hK ht
  ⟨w, hw, v, hv, hP, hc⟩

end NormalSurfaces.Haken
