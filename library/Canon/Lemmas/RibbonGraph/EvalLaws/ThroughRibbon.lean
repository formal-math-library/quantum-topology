/-
The places of the end points of the tangles of a ribbon diagram without coupons, and the fresh
colour of a ribbon that joins the bottom to the top.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeColours
import Canon.Lemmas.Tangle.Coloured.Naturality

/-!
# A ribbon from the bottom to the top of a diagram without coupons

The end points of a tangle of a ribbon diagram without coupons between centred boundaries lie
over the points of the bottom and of the top, in the same order. So the place of an end of a
ribbon among the end points of its face is the place of its point in the list of the points of
the boundary. For a ribbon with one end on the bottom and the other on the top, the class of
the tangles of the diagram therefore admits the colours of the boundaries with a fresh colour at
the two places of that ribbon: the hypothesis under which the value of the class is natural in
the colour of a string.

* `RibbonGraphB.Diagram.map_endPoint_faceEnds`: the first coordinates of the end points of a
  face are the second coordinates of the points of the boundary.
* `RibbonGraphB.Diagram.faceEnds_getElem?_of_strand`: the place of an end of a ribbon.
* `RibbonGraphB.Diagram.admits_none_tangleClass`: the fresh colour of a ribbon from the bottom
  to the top.
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} (D : Diagram A B) (h0 : D.graph.coupons = 0) (hA : A.IsCentred)
  (hB : B.IsCentred) {n c : ℕ}
  (ea : Fin n ≃ {r : Fin D.graph.ribbons // D.graph.annular r = false})
  (ec : Fin c ≃ {r : Fin D.graph.ribbons // D.graph.annular r = true})

/-- **The end points of a face lie over the points of the boundary, in order.** The first
coordinates of the end points of a tangle of a diagram without coupons between centred
boundaries on one face, from left to right, are the second coordinates of the points of the
boundary of that face, in the order in which they are read. -/
theorem map_endPoint_faceEnds (top : Bool) :
    ((D.tangleVia h0 hA hB ea ec).faceEnds top).map
        (fun e => ((D.tangleVia h0 hA hB ea ec).endPoint e).1) =
      (if top then B else A).pointList.map fun a => a.1.2 := by
  have hs : (if top then B else A).pointList.Pairwise fun a a' => a.1.2 < a'.1.2 := by
    cases top
    · exact hA.pairwise_pointList
    · exact hB.pairwise_pointList
  refine List.Pairwise.eq_of_mem_iff (r := fun x y : ℝ => x < y)
    (List.pairwise_map.2 (TangleB.pairwise_faceEnds _ top)) (List.pairwise_map.2 hs) fun x => ?_
  simp only [List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨top', a, ha, hpt, -, -, htop⟩ := D.exists_point_of_end h0 hA hB ea ec e
    have e3 : top' = top := by
      have := htop.symm.trans ((TangleB.mem_faceEnds _ top e).1 he)
      cases top <;> cases top' <;> simp at this ⊢
    subst e3
    exact ⟨a, (Boundary.mem_pointList _).2 ha, by rw [hpt]⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨e, hpt, -, -, htop⟩ :=
      D.exists_end_of_point h0 hA hB ea ec top ((Boundary.mem_pointList _).1 ha)
    exact ⟨e, (TangleB.mem_faceEnds _ top e).2 htop, by rw [hpt]⟩

/-- **The place of an end of a ribbon.** If the end `ε` of the ribbon number `i` of a diagram
without coupons between centred boundaries lies at the point number `k` of the boundary of a
face, then the end point number `k` of that face of the tangle of the diagram, from the left, is
the corresponding end of the arc `i`. -/
theorem faceEnds_getElem?_of_strand {top : Bool} {k : ℕ}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : (if top then B else A).pointList[k]? = some a)
    {i : Fin n} {ε : Bool} (hs : D.strand (ea i).1 (level ε) = (a.1.1, a.1.2, level top)) :
    ((D.tangleVia h0 hA hB ea ec).faceEnds top)[k]? =
      some (i, xor ε (D.graph.dir (ea i).1)) := by
  have hmem : a ∈ (if top then B else A).pts :=
    (Boundary.mem_pointList _).1 (List.mem_of_getElem? ha)
  have hc : a.1.1 = 1 / 2 := by
    cases top
    · exact (hA a hmem).1
    · exact (hB a hmem).1
  -- the end point of the tangle that is this end of the ribbon
  have hpt : (D.tangleVia h0 hA hB ea ec).endPoint (i, xor ε (D.graph.dir (ea i).1)) =
      (a.1.2, 0, level top) := by
    rw [endPoint_tangleVia]
    simp only
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, hs, hc]
    simp [toBox]
  have htop : (D.tangleVia h0 hA hB ea ec).IsTopEnd (i, xor ε (D.graph.dir (ea i).1)) ↔
      top = true := by
    rw [TangleB.IsTopEnd, hpt]
    show level top = 1 ↔ _
    cases top <;> simp [level]
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ((TangleB.mem_faceEnds _ top _).2 htop)
  have key := D.map_endPoint_faceEnds h0 hA hB ea ec top
  have h1 : (((D.tangleVia h0 hA hB ea ec).faceEnds top).map
      (fun e => ((D.tangleVia h0 hA hB ea ec).endPoint e).1))[j]? = some a.1.2 := by
    rw [List.getElem?_map, hj, Option.map_some, hpt]
  have h2 : ((if top then B else A).pointList.map fun a => a.1.2)[k]? = some a.1.2 := by
    rw [List.getElem?_map, ha, Option.map_some]
  rw [key] at h1
  have hs' : ((if top then B else A).pointList.map fun a => a.1.2).Pairwise (· < ·) := by
    refine List.pairwise_map.2 ?_
    cases top
    · exact hA.pairwise_pointList
    · exact hB.pairwise_pointList
  have hnd : ((if top then B else A).pointList.map fun a => a.1.2).Nodup :=
    hs'.imp fun h => ne_of_lt h
  have hjk : j = k := by
    have hjlt : j < ((if top then B else A).pointList.map fun a => a.1.2).length :=
      (List.getElem?_eq_some_iff.1 h1).1
    exact (List.getElem?_inj hjlt hnd).1 (h1.trans h2.symm)
  rw [← hjk]
  exact hj

/-- **The fresh colour of a ribbon from the bottom to the top.** Let a ribbon of a diagram
without coupons between centred boundaries, not an annulus, have one end at the point of the
bottom that is read after the letters `l₁` of the word of the bottom, and the other end at the
point of the top that is read after the letters `r₁` of the word of the top. Then the class of
the tangles of the diagram admits the colours of the two words with a fresh colour in place of
the colours of these two points. -/
theorem admits_none_tangleClass {ρ : Fin D.graph.ribbons} (hρ : D.graph.annular ρ = false)
    {ε : Bool} {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {l₁ l₂ r₁ r₂ : List (C × Bool)}
    {q q' : C × Bool} (hl : A.colWord = l₁ ++ q :: l₂) (hr : B.colWord = r₁ ++ q' :: r₂)
    (ha : A.pointList[l₁.length]? = some a) (hb : B.pointList[r₁.length]? = some b)
    (hsa : D.strand ρ (level ε) = (a.1.1, a.1.2, level false))
    (hsb : D.strand ρ (level (!ε)) = (b.1.1, b.1.2, level true)) :
    (D.tangleClass h0 hA hB).Admits
      ((l₁.map Prod.fst).map some ++ none :: (l₂.map Prod.fst).map some)
      ((r₁.map Prod.fst).map some ++ none :: (r₂.map Prod.fst).map some) := by
  have hT : (D.tangleClass h0 hA hB).IsClassOf (D.tangle h0 hA hB) :=
    TangleB.FramedHom.isClassOf_mk _ _
  have hi : (D.graph.arcEquiv (D.graph.arcEquiv.symm ⟨ρ, hρ⟩)).1 = ρ := by simp
  have hwb := D.map_ends_eq_map_points h0 hA hB D.graph.arcEquiv D.graph.circleEquiv false
    (TangleB.mem_faceEnds _ false) (TangleB.pairwise_faceEnds _ false)
    (fun a => A.mem_pointList) hA.pairwise_pointList
  have hwt := D.map_ends_eq_map_points h0 hA hB D.graph.arcEquiv D.graph.circleEquiv true
    (TangleB.mem_faceEnds _ true) (TangleB.pairwise_faceEnds _ true)
    (fun a => B.mem_pointList) hB.pairwise_pointList
  refine hT.admits_none_of_getElem? (fun i => D.colouring.ribbon (D.graph.arcEquiv i).1)
    (hwb.trans hl) (hwt.trans hr)
    (D.faceEnds_getElem?_of_strand h0 hA hB D.graph.arcEquiv D.graph.circleEquiv (top := false)
      ha (i := D.graph.arcEquiv.symm ⟨ρ, hρ⟩) (ε := ε) (by rw [hi]; exact hsa))
    (D.faceEnds_getElem?_of_strand h0 hA hB D.graph.arcEquiv D.graph.circleEquiv (top := true)
      hb (i := D.graph.arcEquiv.symm ⟨ρ, hρ⟩) (ε := !ε) (by rw [hi]; exact hsb))

end Diagram

end RibbonGraphB
