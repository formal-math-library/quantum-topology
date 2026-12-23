import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FillPiece
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledClasses

/-!
# A component that meets no crossing

The points at which a component meets the rims of a refined region, if it stays inside it, lie in
one loop. So in a piece whose holes hold tangles, the numbered points of a component that meets no
crossing are joined in every state, and so are they at two levels of pieces.

## Main results

* `Link.IsRefinedPiece.glueSetoid_of_component`, `Link.IsPiece.joined_of_component`
* `Link.IsRefinedPiece.nestClasses_of_component`
-/

noncomputable section

open Set Function Sum Relation

namespace Canon

namespace Link

variable {L : Link} {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {R : PictureRegion d} {A : ArcCode k l}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

section refined

variable {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ} {H' : ∀ i, Fin (d' i) → PictureHole}
  {E : ∀ i, ArcCode (k' i) (k i)} {hole' : ∀ i j, Fin (k' i j) → PictureEnd}
  {circle' : ∀ i, Fin (E i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- A place of a component leads to the outside of the refined region or is in a loop. -/
theorem IsRefinedPiece.exists_remaining_of_component
    (h : L.IsRefinedPiece R A hole rim circle H' E hole' circle')
    {z} {m : Fin L.numComponents} (hz : (glueEnd hole' hole rim z).1 ∈ range (L.curve m)) :
    (∃ a, A.glueSetoid (fun i => (E i).arc) z (ArcCode.remainingIncl k a) ∧
      (setsOff (refinedEnds hole') rim (ArcCode.compPointEquiv k' l a)).1 ∈ range (L.curve m)) ∨
    ∃ S ∈ A.loops fun i => (E i).arc, z ∈ S ∧ ∃ y ∈ S, ∃ u,
      glueEnd hole' hole rim y = (L.curve m u, true) := by
  rcases A.exists_glueSetoid_or_mem_loops (e := fun i => (E i).arc) (fun i => (E i).arc_arc) z with
    ⟨a, ha⟩ | hS
  · exact .inl ⟨a, ha, setsOff_compPointEquiv hole' hole rim a ▸
      (h.mem_range_of_glueSetoid ha m).1 hz⟩
  · have hzS := (A.mem_glueClass_iff fun i => (E i).arc_arc).2 (.refl z)
    obtain ⟨y, hy, hyz, hflag⟩ := h.exists_true_of_mem_loop hS hzS
    obtain ⟨u, hu⟩ := hz
    exact .inr ⟨_, hS, hzS, y, hy, u, Prod.ext (hyz.trans hu.symm) hflag⟩

/-- The places of a component inside the refined region are joined. -/
theorem IsRefinedPiece.glueSetoid_of_component
    (h : L.IsRefinedPiece R A hole rim circle H' E hole' circle')
    {m : Fin L.numComponents} (hm : ∀ t, L.shadow m t ∈ (R.refine H').interior) {z z'}
    (hz : (glueEnd hole' hole rim z).1 ∈ range (L.curve m))
    (hz' : (glueEnd hole' hole rim z').1 ∈ range (L.curve m)) :
    A.glueSetoid (fun i => (E i).arc) z z' := by
  have hout : ∀ a : ArcCode.Remaining l fun i => Σ j, Fin (k' i j),
      (setsOff (refinedEnds hole') rim (ArcCode.compPointEquiv k' l a)).1 ∉ range (L.curve m) :=
    fun a ⟨t, ht⟩ => h.remaining_notMem a (by
      rw [← setsOff_compPointEquiv hole' hole rim a, ← ht]; exact hm t)
  rcases h.exists_remaining_of_component hz with ⟨a, -, ha⟩ | ⟨S, hS, hzS, y, hy, u, hu⟩
  · exact absurd ha (hout a)
  rcases h.exists_remaining_of_component hz' with ⟨a, -, ha⟩ | ⟨S', hS', hzS', y', hy', u', hu'⟩
  · exact absurd ha (hout a)
  rw [← h.loop_unique hS hS' hy hy' hu hu'] at hzS'
  exact (A.mem_loop_iff (fun i => (E i).arc_arc) hS hzS).1 hzS'

end refined

variable {T : ∀ i, VirtualTangleDiagram (k i)} {point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {circle' : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- In a piece filled with tangles the points of a component that meets no crossing are joined at
every state. -/
theorem IsPiece.joined_of_component (hA : L.IsPiece R hole rim circle A.arc)
    (hT : ∀ i, (T i).IsPlanar)
    (hfill : ∀ i, L.IsFilling (R.hole i) (hole i) (T i) (point i) (ends i) (circle' i))
    {m : Fin L.numComponents} (hm : ∀ t, L.shadow m t ∈ openRoundDisc R.centre R.radius)
    (hfree : ∀ i x t, L.shadow m t ≠ point i x) {a b : ArcCode.Point k l}
    (ha : (setsOff hole rim a).1 ∈ range (L.curve m))
    (hb : (setsOff hole rim b).1 ∈ range (L.curve m))
    (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    EqvGen (BarNatan.Step [ArcCode.holePartner
      (ArcCode.stateFamily (fun i => (T i).toUnorientedVirtualTangleDiagram) hT B), A.arc]) a b := by
  obtain ⟨E, hE, hcard, hR⟩ := exists_refinedPiece hA hT hfill
  have hin : ∀ t, L.shadow m t ∈ (R.refine fun i x => .crossing (point i x)).interior := fun t =>
    ⟨hm t, fun hmem => by
      obtain ⟨p, hp⟩ := mem_iUnion.1 hmem
      exact hfree _ _ t hp⟩
  have hrel := hR.glueSetoid_of_component hin (z := inr a) (z' := inr b) ha hb
  have hrel' : A.glueSetoid (fun i => (T i).edge) (inr a) (inr b) :=
    (A.glueSetoid_placeMap (fun i => Equiv.sigmaEquivProd (Fin (T i).numCrossings) (Fin 4))
      (fun i x => edge_eq_arc (hE i) x) (x := inr a) (y := inr b)).2 hrel
  rcases A.fillClasses_cases (fun i => (T i).toUnorientedVirtualTangleDiagram) hT B
      (A.gluedClasses_of_glueSetoid (σs := ArcCode.stateSteps _ [B]) hrel') with
    ⟨i, w, w', e, -⟩ | ⟨a', b', ha', hb', hab⟩
  · cases e
  rcases ha' with ha' | ⟨i, w, o, e, -⟩
  swap; · cases e
  rcases hb' with hb' | ⟨i, w, o, e, -⟩
  swap; · cases e
  rwa [← inr.inj ha', ← inr.inj hb'] at hab

section levels

variable {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ} {H' : ∀ i, Fin (d' i) → PictureHole}
  {E : ∀ i, ArcCode (k' i) (k i)} {hole' : ∀ i j, Fin (k' i j) → PictureEnd}
  {circ : ∀ i, Fin (E i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {S : ∀ i j, VirtualTangleDiagram (k' i j)}
  {point' : ∀ i j, Fin (S i j).numCrossings → ℝ × ℝ}
  {ends' : ∀ i j, Fin (S i j).numCrossings → Fin 4 → PictureEnd}
  {circle'' : ∀ i j, Fin (S i j).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- At two levels of pieces filled with tangles the points of a component that meets no crossing
are joined at every state. -/
theorem IsRefinedPiece.nestClasses_of_component
    (h : L.IsRefinedPiece R A hole rim circle H' E hole' circ) (hS : ∀ i j, (S i j).IsPlanar)
    (hfill : ∀ i j,
      L.IsFilling (H' i j) (hole' i j) (S i j) (point' i j) (ends' i j) (circle'' i j))
    {m : Fin L.numComponents} (hm : ∀ t, L.shadow m t ∈ openRoundDisc R.centre R.radius)
    (hfree : ∀ i j x t, L.shadow m t ≠ point' i j x) {z z'}
    (hz : (glueEnd hole' hole rim z).1 ∈ range (L.curve m))
    (hz' : (glueEnd hole' hole rim z').1 ∈ range (L.curve m))
    (B : ∀ i j, Finset (Fin (S i j).numCrossings)) :
    A.nestClasses E [fun i j => UnorientedVirtualTangleDiagram.stateSmoothing (hS i j) (B i j)] z z' := by
  by_cases hin : ∀ t, L.shadow m t ∈ (R.refine H').interior
  · exact A.nestClasses_of_arcPaths E _ (h.glueSetoid_of_component hin hz hz')
  have hrem : ∀ {z}, (glueEnd hole' hole rim z).1 ∈ range (L.curve m) →
      ∃ a : ArcCode.Point (ArcCode.compHoles k') l,
        A.arcPaths E z (ArcCode.compPoint k' k l a) ∧
        (setsOff (refinedEnds hole') rim a).1 ∈ range (L.curve m) := fun {z} hz => by
    rcases h.exists_remaining_of_component hz with ⟨a, ha, ha'⟩ | ⟨S, hS', -, y, hy, u, hu⟩
    · exact ⟨_, by rwa [ArcCode.compPoint, Equiv.symm_apply_apply], ha'⟩
    · exact absurd (h.loop_inside hS' hy hu) hin
  obtain ⟨a, ha, ha'⟩ := hrem hz
  obtain ⟨b, hb, hb'⟩ := hrem hz'
  obtain ⟨ν⟩ := IsRefinedPiece.nonempty_circleNumbering (A := A) (E := E)
  have hab := (h.isPiece_comp ν).joined_of_component
    (T := fun p => S (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)
    (point := fun p => point' _ _) (ends := fun p => ends' _ _) (circle' := fun p => circle'' _ _)
    (fun p => hS _ _) (fun p => hfill _ _) hm (fun p x t => hfree _ _ x t) ha' hb'
    fun p => B _ _
  exact .trans _ _ _ (A.nestClasses_of_arcPaths E _ ha)
    (.trans _ _ _ (A.nestClasses_compPoint E _ hab)
      (.symm _ _ (A.nestClasses_of_arcPaths E _ hb)))

end levels

end Link

end Canon

end
