import Canon.Lemmas.Links3.ThreeDIndex.EdgeHolonomy
import Canon.ThreeDIndex.Invariance.Proofs.Development

/-!
# Developments of glued tetrahedra

The proofs on the 3D index record a development by a group element for every side of every
tetrahedron, with inverse elements at the two sides of a face, and they do not ask that the lifts
close up around the edges.  The official developing data have one group element for each face.  They
are the developments of the proofs that close up, with the same change of lifts and the same
holonomy.

## Main results

* `Published3.Links.Development.bijective_toDevelopingData`
* `Published3.Links.Development.toDevelopingData_gauge`
* `Published3.Links.Development.holonomy_eq`
-/

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus

namespace Published3.Links.Development

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {G X : Type*} [Group G]
  [MulAction G X]

/-- The group element of a face is that of its first side. -/
def faceDeck (D : Development T G X) (f : T.Face) : G :=
  D.deck (T.side (f, false)).1 (T.side (f, false)).2

/-- The group elements of the sides are those of the faces and their inverses. -/
theorem sideHolonomy_faceDeck (D : Development T G X) (t : T.Tet) (b : Fin 4) :
    sideHolonomy (faceDeck D) t b = D.deck t b := by
  have h : T.side (T.side.symm (t, b)) = (t, b) := T.side.apply_symm_apply _
  rw [sideHolonomy]
  generalize T.side.symm (t, b) = y at h
  obtain ⟨f, _ | _⟩ := y <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  · rfl
  · have h' := D.deck_neighbour (T.side (f, false)).1 (T.side (f, false)).2
    rw [T.neighbourSide_side_false] at h'
    exact h'.symm

/-- The developing data of a development that closes up around the edges. -/
def toDevelopingData (D : Development T G X) (hD : ∀ x, deckHolonomy (faceDeck D) x = 1) :
    DevelopingData T G X where
  vertex := D.vertex
  deck := faceDeck D
  deck_smul_vertex f b hb := by
    have h := D.vertex_neighbour (T.side (f, false)).1 (T.side (f, false)).2 b hb
    rwa [T.neighbourSide_side_false, T.gluingPerm_side_false] at h
  deckHolonomy_eq_one := hD

/-- The group elements of the two sides of a face are inverse to each other. -/
theorem sideHolonomy_neighbourSide (deck : T.Face → G) (t : T.Tet) (b : Fin 4) :
    sideHolonomy deck (T.neighbourSide t b).1 (T.neighbourSide t b).2 =
      (sideHolonomy deck t b)⁻¹ := by
  rw [sideHolonomy, sideHolonomy, neighbourSide]
  generalize T.side.symm (t, b) = y
  obtain ⟨f, _ | _⟩ := y <;> simp

/-- **Developments** of the proofs that close up around the edges are the same as official
developing data. -/
theorem bijective_toDevelopingData : Function.Bijective
    fun D : {D : Development T G X // ∀ x, deckHolonomy (faceDeck D) x = 1} =>
      toDevelopingData D.1 D.2 := by
  constructor
  · rintro ⟨D, hD⟩ ⟨D', hD'⟩ h
    have hv : D.vertex = D'.vertex := congrArg DevelopingData.vertex h
    have hd : D.deck = D'.deck := by
      funext t b
      rw [← sideHolonomy_faceDeck, ← sideHolonomy_faceDeck,
        show faceDeck D = faceDeck D' from congrArg DevelopingData.deck h]
    obtain ⟨v, d, h1, h2⟩ := D
    obtain ⟨v', d', h1', h2'⟩ := D'
    obtain rfl : v = v' := hv
    obtain rfl : d = d' := hd
    rfl
  · intro E
    let D : Development T G X := ⟨E.vertex, sideHolonomy E.deck, sideHolonomy_neighbourSide E.deck,
      fun t b a hab => IdealShapes.sideHolonomy_smul E.deck_smul_vertex t hab⟩
    have hd : faceDeck D = E.deck := funext fun f => by simp [faceDeck, D, sideHolonomy]
    exact ⟨⟨D, hd ▸ E.deckHolonomy_eq_one⟩, DevelopingData.ext rfl hd⟩

/-- **Changes of lifts** of a development are those of its developing data. -/
theorem toDevelopingData_gauge (D : Development T G X) (hD : ∀ x, deckHolonomy (faceDeck D) x = 1)
    (k : T.Tet → G) :
    ∃ h, toDevelopingData (D.gauge k) h = (toDevelopingData D hD).changeLifts k := by
  have hd : faceDeck (D.gauge k) = ((toDevelopingData D hD).changeLifts k).deck := by
    funext f
    simp [faceDeck, SpineCalculus.Development.gauge, DevelopingData.changeLifts, toDevelopingData,
      T.neighbourSide_side_false]
  exact ⟨hd ▸ ((toDevelopingData D hD).changeLifts k).deckHolonomy_eq_one,
    DevelopingData.ext rfl hd⟩

/-- **The holonomy** of a development on the cusps is that of its developing data. -/
theorem holonomy_eq {A : Type*} [AddCommGroup A] (D : Development T G X)
    (hD : ∀ x, deckHolonomy (faceDeck D) x = 1) (ξ : Shift G X A) :
    D.holonomy ξ = (toDevelopingData D hD).peripheralHolonomy ξ.shift ξ.shift_mul := by
  refine AddMonoidHom.ext fun φ => Finset.sum_congr rfl fun f _ => ?_
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_).trans
    (Finset.sum_congr rfl fun a _ => ?_)
  · obtain rfl : a = (T.side (f, false)).2 := by simpa using ha
    rw [peripheralCycle_self φ.2, zero_smul]
  · rw [SpineCalculus.Development.crossing, T.neighbourSide_side_false, T.gluingPerm_side_false]
    rfl

end Published3.Links.Development
