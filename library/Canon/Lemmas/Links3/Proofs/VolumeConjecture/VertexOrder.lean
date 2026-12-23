/-
The compatible vertex orders of a gluing of ideal tetrahedra in the proofs are the official
branchings.
-/
import Canon.QuantumHyperbolic.DTriangulation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellOrder

/-!
# Vertex orders and branchings

The proofs on the volume conjecture order the vertices of glued ideal tetrahedra.  There a gluing is
given by a map of faces and an order by the vertex in each place.  A branching is given by the place
of each vertex, for a triangulation of a space.  The two notions agree when the faces are glued in
the same way, and every gluing of finitely many ideal tetrahedra comes from a triangulation.

## Main definitions

* `Published3.Links.VertexOrder.triangulation`: the ideal triangulation of a gluing.

## Main results

* `Published3.Links.VertexOrder.isVertexOrder_iff`: the comparison for a given triangulation.
* `Published3.Links.VertexOrder.isVertexOrder_iff_isBranching`: the comparison for a given gluing.
-/

noncomputable section

open Canon TuraevViro VolumeConjecture.Expansion

namespace Published3.Links.VertexOrder

/-- The face to which a face is glued, both named by the opposite vertex. -/
def glued {ι : Type*} (D : IdealGluing ι) (x : ι × Fin 4) : ι × Fin 4 :=
  (D.neighbour x.1 x.2, D.perm x.1 x.2 x.2)

/-- If a gluing of tetrahedra glues the faces of a triangulation, its compatible vertex orders are
the branchings of the triangulation. -/
theorem isVertexOrder_iff {W : Type*} [TopologicalSpace W] (T : GluedTetrahedra W)
    (D : IdealGluing T.Tet) (h : ∀ f b, glued D (T.side (f, b)) = T.side (f, !b))
    (h₁ : ∀ f, D.perm (T.side (f, false)).1 (T.side (f, false)).2 = T.perm f)
    (h₂ : ∀ f, D.perm (T.side (f, true)).1 (T.side (f, true)).2 = (T.perm f).symm)
    (ord : T.Tet → Equiv.Perm (Fin 4)) :
    IsVertexOrder D ord ↔ QuantumHyperbolic.IsBranching T fun t => (ord t).symm := by
  have hn : ∀ f b, D.neighbour (T.side (f, b)).1 (T.side (f, b)).2 = (T.side (f, !b)).1 :=
    fun f b => congrArg Prod.fst (h f b)
  constructor
  · intro hord f b c hb hc
    have key : ∀ b c, b ≠ (T.side (f, false)).2 → c ≠ (T.side (f, false)).2 →
        (ord (T.side (f, false)).1).symm b < (ord (T.side (f, false)).1).symm c →
          (ord (T.side (f, true)).1).symm (T.perm f b) <
            (ord (T.side (f, true)).1).symm (T.perm f c) := fun b c hb hc hbc => by
      have h' := hord (T.side (f, false)).1 (T.side (f, false)).2 b c hb hc hbc
      rw [h₁, hn] at h'
      exact h'
    refine ⟨fun hbc => ?_, key b c hb hc⟩
    refine lt_of_not_ge fun hcb => ?_
    rcases hcb.lt_or_eq with hcb | hcb
    · exact hbc.asymm (key c b hc hb hcb)
    · exact hbc.ne (congrArg (fun v => (ord (T.side (f, true)).1).symm (T.perm f v))
        ((ord _).symm.injective hcb).symm)
  · intro hT i a b c hb hc hbc
    obtain ⟨⟨f, ε⟩, hf⟩ := T.side.surjective (i, a)
    obtain rfl : (T.side (f, ε)).1 = i := congrArg Prod.fst hf
    obtain rfl : (T.side (f, ε)).2 = a := congrArg Prod.snd hf
    rw [hn]
    cases ε
    · rw [h₁]
      exact (hT f b c hb hc).2 hbc
    · rw [h₂]
      have hne : ∀ v, v ≠ (T.side (f, true)).2 → (T.perm f).symm v ≠ (T.side (f, false)).2 :=
        fun v hv e => hv (by rw [← T.perm_apex f, ← e, Equiv.apply_symm_apply])
      refine (hT f _ _ (hne b hb) (hne c hc)).1 ?_
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hbc

variable {ι : Type} {D : IdealGluing ι}

/-- Gluing twice gives the face again. -/
theorem glued_glued (hD : D.IsMatched) (x : ι × Fin 4) : glued D (glued D x) = x := by
  refine Prod.ext (hD.neighbour_neighbour x.1 x.2) ?_
  show D.perm (D.neighbour x.1 x.2) (D.perm x.1 x.2 x.2) (D.perm x.1 x.2 x.2) = x.2
  rw [hD.perm_neighbour, Equiv.symm_apply_apply]

/-- No face is glued to itself. -/
theorem glued_ne (hD : D.IsMatched) (x : ι × Fin 4) : glued D x ≠ x := fun h =>
  hD.ne_self x.1 x.2 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The pairs of glued faces, each given by the one of the two that comes first in a well-order. -/
def FacePair (D : IdealGluing ι) : Type :=
  {x : ι × Fin 4 // WellOrderingRel x (glued D x)}

/-- The two sides of the pairs of glued faces are all faces. -/
def sides (hD : D.IsMatched) : FacePair D × Bool ≃ ι × Fin 4 :=
  Equiv.ofBijective (fun p => if p.2 then glued D p.1.1 else p.1.1) (by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨⟨x, hx⟩, ε⟩ ⟨⟨y, hy⟩, δ⟩ h
      cases ε <;> cases δ
      · obtain rfl : x = y := h
        rfl
      · obtain rfl : x = glued D y := h
        rw [glued_glued hD] at hx
        exact (asymm hx hy).elim
      · obtain rfl : glued D x = y := h
        rw [glued_glued hD] at hy
        exact (asymm hx hy).elim
      · obtain rfl : x = y := by
          rw [← glued_glued hD x, ← glued_glued hD y]
          exact congrArg (glued D) h
        rfl
    · rcases trichotomous_of WellOrderingRel x (glued D x) with h | h | h
      · exact ⟨(⟨x, h⟩, false), rfl⟩
      · exact (glued_ne hD x h.symm).elim
      · exact ⟨(⟨glued D x, by rwa [glued_glued hD]⟩, true), glued_glued hD x⟩)

/-- The ideal triangulation of the space obtained by gluing finitely many ideal tetrahedra, cut off
at their vertices. -/
def triangulation [Fintype ι] (hD : D.IsMatched) :
    GluedTetrahedra (GluedSpace (sides hD) (fun f => D.perm f.1.1 f.1.2) fun _ _ => True) where
  Tet := ι
  Face := FacePair D
  fintypeFace := @Fintype.ofFinite _ (inferInstanceAs (Finite (Subtype _)))
  side := sides hD
  perm f := D.perm f.1.1 f.1.2
  perm_apex _ := rfl
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The compatible vertex orders of glued ideal tetrahedra are the branchings of their ideal
triangulation. -/
theorem isVertexOrder_iff_isBranching [Fintype ι] (hD : D.IsMatched)
    (ord : ι → Equiv.Perm (Fin 4)) :
    IsVertexOrder D ord ↔
      QuantumHyperbolic.IsBranching (triangulation hD) fun i => (ord i).symm := by
  refine isVertexOrder_iff (triangulation hD) D (fun f ε => ?_) (fun _ => rfl) (fun f => ?_) ord
  · cases ε
    · rfl
    · exact glued_glued hD f.1
  · exact hD.perm_neighbour f.1.1 f.1.2

end Published3.Links.VertexOrder
