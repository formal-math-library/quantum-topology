import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.Numbers
import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.OrderedTetrahedra
import Canon.Published3.PolyhedralGluing.NormalSurface

/-!
# The pattern of numbers of flat discs is a normal surface

Numbers of triangles and squares in ordered tetrahedra give a pattern in their complex of cells. It
is the official normal surface with these coordinates in the triangulation: it has the same
crossings with the edges, and its arcs join the same crossings.

## Main results

* `Published3.Links.NumbersPattern.count_numbersPattern`: the crossings with the edges.
* `Published3.Links.NumbersPattern.arc_numbersPattern`: the arcs of the surface.
-/

namespace Published3.Links.NumbersPattern

open NormalSurface NormalSurfaces NormalSurfaces.Knottedness NormalSurfaces.Knottedness.Simplicial
open NormalSurfaces.Retriangulate TetrahedralGluing PatternedComplex PolyhedralGluing
open CombinatorialMap OrderedTetrahedra

/-- Arcs around the corners of triangles correspond when their numbers do. -/
theorem cornerArc_eq {C : PatternedComplex} (h3 : ∀ d, C.next (C.next (C.next d)) = d)
    {count r : Fin C.size → ℕ} (hr : ∀ d, count d = r d + r (C.next d)) {D : Type*} [Finite D]
    {G : PolyhedralGluing D} {f : Fin C.size → D} (hf : ∀ d, f (C.next d) = G.next (f d))
    {w : D → ℕ} (hw : ∀ d, r d = w (f d)) (hc : ∀ d, count d = G.sideCount w (f d))
    (p : Point count) :
    G.cornerArc w ⟨f p.1, p.2.cast (hc _)⟩ =
      ⟨f (triangleArc h3 hr p).1, (triangleArc h3 hr p).2.cast (hc _)⟩ := by
  obtain hp | hp := lt_or_ge p.2.1 (r p.1)
  · obtain ⟨e₁, e₂⟩ := triangleArc_of_lt h3 hr hp
    obtain ⟨f₁, f₂⟩ := G.cornerArc_of_lt (w := w) (p := ⟨f p.1, p.2.cast (hc _)⟩)
      (hp.trans_eq (hw _))
    have hs : G.next.symm (f p.1) = f (C.next (C.next p.1)) := by
      rw [Equiv.symm_apply_eq, ← hf, h3]
    refine Crossing.ext_val (f₁.trans (hs.trans (congrArg f e₁.symm))) (f₂.trans ?_)
    simp only [Fin.val_cast, e₂, hr, h3, hs, hw]
    have := hw p.1
    omega
  · obtain ⟨e₁, e₂⟩ := triangleArc_of_le h3 hr hp
    obtain ⟨f₁, f₂⟩ := G.cornerArc_of_le (w := w) (p := ⟨f p.1, p.2.cast (hc _)⟩)
      ((hw _).symm.trans_le hp)
    refine Crossing.ext_val (f₁.trans ((hf _).symm.trans (congrArg f e₁.symm))) (f₂.trans ?_)
    simp only [Fin.val_cast, e₂, hr, hf, hw]

variable {n N : ℕ} {v : Fin n → Fin 4 → Fin N} {x : Fin n × Fin 10 → ℕ}

/-- The numbers of triangles and squares. -/
def coordinates (x : Fin n × Fin 10 → ℕ) (i : Fin n × Fin 7) : ℕ :=
  x (i.1, i.2.castLE (by norm_num))

/-- The pieces with an arc around a corner of a face. -/
theorem arcNumber_castLE : ∀ a b : Fin 4, b ≠ a → ∀ k : Fin 7,
    arcNumber (k.castLE (by norm_num)) a b = (if b.castLE (by norm_num) = k then 1 else 0) +
      if 4 ≤ k.val ∧ (a ∈ discSide k ↔ b ∈ discSide k) then 1 else 0 := by
  decide +kernel

/-- The arcs around a corner of a face. -/
theorem arcSum_eq_arcsAt (hx : IsDiscNumbers x) (t : Fin n) {a b : Fin 4} (hab : b ≠ a) :
    arcSum x (t, a) b = arcsAt (coordinates x) t a b := by
  have key (f : Fin 10 → ℕ) (h7 : f 7 = 0) (h8 : f 8 = 0) (h9 : f 9 = 0) :
      ∑ k, f k = ∑ k : Fin 7, f (k.castLE (by norm_num)) := by
    have h7' : f (Fin.last 7).castSucc.castSucc = 0 := h7
    have h8' : f (Fin.last 8).castSucc = 0 := h8
    have h9' : f (Fin.last 9) = 0 := h9
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, h7', h8', h9']
    rfl
  rw [arcSum, key _ (by simp [hx.octagon]) (by simp [hx.octagon]) (by simp [hx.octagon]), arcsAt,
    Finset.sum_filter]
  simp only [arcNumber_castLE a b hab, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

variable (h : IsStageData v) (hx : IsLabelledNumbers v x)
include hx

/-- The numbers of discs satisfy the matching equations. -/
theorem satisfiesMatching : SatisfiesMatching (triangulation h) (coordinates x) := by
  intro t a u σ hp b hb
  obtain ⟨e, rfl⟩ := (pairing_eq_some_iff h).1 hp
  have h₁ : Stage.matchPerm h e a = u.2 :=
    Stage.matchFun_opposite (v := v) (p := (t, a)) (q := u)
  rw [← arcSum_eq_arcsAt hx.numbers t hb, ← h₁,
    ← arcSum_eq_arcsAt hx.numbers u.1 ((Stage.matchPerm h e).injective.ne hb)]
  exact (IsStageData.arcSum_eq_of_matched hx (fun c hc => (Stage.matchFun_spec h e hc).2) hb).symm

/-- The number of arcs around the tail of a dart. -/
theorem cornerArcs_eq (d : Fin h.simplicialComplex.size) :
    h.cornerArcs x d = cornerNumber (coordinates x) (sideEquiv h d) := by
  refine (arcSum_eq_arcsAt hx.numbers _ (ends_ne _).2.1).trans ?_
  rw [← (side_rot_flip _).2.2]
  rfl

omit hx in
/-- The next dart gives the next side. -/
theorem sideEquiv_next (d : Fin h.simplicialComplex.size) :
    sideEquiv h (h.simplicialComplex.next d) =
      (ofTriangulation (isOrientedGluing h)).next (sideEquiv h d) :=
  (congrArg (fun y : Fin n × EdgeDart => (y.1, side y.2)) (h.dartCoord_next d)).trans
    (Prod.ext rfl (side_rot_flip _).1)

/-- **The crossings** of the pattern with a side of a face are as many as those of the surface. -/
theorem count_numbersPattern (d : Fin h.simplicialComplex.size) :
    (h.numbersPattern hx).count d =
      (normalSurface (isOrientedGluing h) (satisfiesMatching h hx)).count (sideEquiv h d) := by
  refine (h.edgePoints_eq x d).trans ?_
  rw [cornerArcs_eq h hx, cornerArcs_eq h hx, sideEquiv_next]
  rfl

/-- **The arcs** of the pattern are those of the normal surface with the given coordinates. -/
theorem arc_numbersPattern (p : Point (h.numbersPattern hx).count) :
    (normalSurface (isOrientedGluing h) (satisfiesMatching h hx)).arc
        ⟨sideEquiv h p.1, p.2.cast (count_numbersPattern h hx _)⟩ =
      ⟨sideEquiv h ((h.numbersPattern hx).arc p).1,
        ((h.numbersPattern hx).arc p).2.cast (count_numbersPattern h hx _)⟩ :=
  cornerArc_eq h.next_next_next_simplicialComplex (h.edgePoints_eq x) (sideEquiv_next h)
    (cornerArcs_eq h hx) (count_numbersPattern h hx) p

end Published3.Links.NumbersPattern
