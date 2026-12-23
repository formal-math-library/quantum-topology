import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CrossingFree
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.TangleCut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Refinement

/-!
# Cuts along nested pieces

If the holes of a piece are cut again, the cuts of the two levels and the cut along the composite,
all given by places, form a refinement: the crossings are the same, and the spots given to a
closed curve by either side lie on one component in every state.

## Main definitions

* `ArcCode.SpotOn`, `VirtualTangleDiagram.SpotOn`: a spot lies on given points of space.

## Main results

* `Link.IsRefinedPiece.isRefinement`, `Link.IsRefinedPiece.exists_cut`
-/

noncomputable section

open Set Function Sum Relation

namespace Canon

/-- A spot of a filled arc diagram lies on a set of points of space. -/
def ArcCode.SpotOn {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (A : ArcCode k l)
    (X : Set (EuclideanSpace ℝ (Fin 3))) (hole : ∀ i, Fin (k i) → PictureEnd)
    (rim : Fin l → PictureEnd)
    (circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))) {Q : Fin d → Type}
    (P : ∀ i, Q i → Prop) : A.FillSpot Q → Prop :=
  Sum.elim (Sum.elim (fun p => P p.1 p.2) fun a => (setsOff hole rim a).1 ∈ X) fun c => circle c = X

open BarNatan BarNatan.Smoothing in
/-- Points of two levels in one class lie on one component. -/
theorem ArcCode.innerComponent_eq_of_nestClasses {d : ℕ} {k : Fin d → ℕ} {l : ℕ}
    {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ} (A : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i))
    (S : ∀ i j, Smoothing (k' i j)) {Q : ∀ i, Fin (d' i) → Type}
    (τ : ∀ i j, Q i j → (S i j).Component) {z z' : ArcCode.NestPoint k' k l}
    (h : A.nestClasses E [S] z z') :
    A.innerComponent E S τ (A.nestPointSpot E z) =
      A.innerComponent E S τ (A.nestPointSpot E z') := by
  refine Eq.trans ?_ ((A.readsClass_innerComponent E S τ z).map_eq
    ((A.readsClass_innerComponent E S τ z').of_rel (Setoid.symm' _ h)) rfl fun o o' ho => ?_)
  · generalize A.innerComponent E S τ (A.nestPointSpot E z) = c
    induction c using Quot.ind with
    | mk x => rcases x with x | x <;> simp [Component.map, Quot.map] <;> rfl
  · have h' : o' = o ∨ o' = ((A.comp E).fillSmoothing (ArcCode.compFamily S)).arc o :=
      ((A.comp E).eqvGen_inr_iff _).1 ((A.nestClasses_compPoint_iff E [S] (a := .inr o)
        (b := .inr o')).1 ho)
    rwa [Cobordism.arc_eq_of_matching (A.nest_matching E S).symm] at h'

/-- A spot of a tangle code that is off the crossings lies on a set of points of space. -/
def VirtualTangleDiagram.SpotOn {m : ℕ} (T : VirtualTangleDiagram m)
    (X : Set (EuclideanSpace ℝ (Fin 3))) (rim : Fin m → PictureEnd)
    (circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))) :
    T.toUnorientedVirtualTangleDiagram.Spot → Prop :=
  Sum.elim (Sum.elim (fun _ => False) fun o => (rim o).1 ∈ X) fun g => circle g = X

namespace Link

variable {L : Link}

/-- The numbered ends at a hole are points of the link. -/
theorem IsHoleList.exists_curve_eq {k : ℕ} {e : Fin k → PictureEnd} :
    ∀ {H : PictureHole}, L.IsHoleList H e → ∀ j, ∃ i s, L.curve i s = (e j).1
  | .disc _ _, h, j => (h.1 j).imp fun _ ⟨s, hs⟩ => ⟨s, hs.1⟩
  | .crossing _, h, j => by
    obtain ⟨hk, u, w, positive, -, -, -, -, -, -, he⟩ := h
    subst hk
    rw [he]
    fin_cases j
    exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩]

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {R : PictureRegion d} {A : ArcCode k l}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

section cut

variable {T : ∀ i, VirtualTangleDiagram (k i)}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {circle' : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {D : VirtualTangleDiagram l} {circle₀ : Fin D.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- A cut given by places gives a closed curve a spot on that curve. -/
theorem spotOn_spot (hh : ∀ i j, ∃ a s, L.curve a s = (hole i j).1) (c : BarNatan.Cut A T D)
    (hc : ∀ z, circle₀ (c.circle z) =
      L.filledCircle ends hole rim circle circle' (Equiv.sumAssoc _ _ _ z))
    {X : Set (EuclideanSpace ℝ (Fin 3))} {f : Fin D.numFreeCircles} (hf : circle₀ f = X) :
    A.SpotOn X hole rim circle (fun i => (T i).SpotOn X (hole i) (circle' i))
      (c.spot (inr f)) := by
  obtain ⟨q, rfl⟩ := c.circle.surjective f
  rw [hc] at hf
  have hspot : c.spot (inr (c.circle q)) =
      Sum.elim (Sum.elim inr fun p => inl (inl ⟨p.1, inr p.2⟩))
        (fun S => A.pieceSpot c.pieces S.point) q := by
    simp [BarNatan.Cut.spot, ArcCode.fillSpot, BarNatan.Cut.freeEquiv]
  rw [hspot]
  rcases q with (a | ⟨i, g⟩) | S
  · exact hf
  · exact hf
  have hnot : ∀ r, ArcCode.remainingIncl k r ∉ S.1 := by
    have h := S.2
    simp [ArcCode.loops] at h
    exact fun r => r.rec h.2.1 h.2.2
  have hmem := S.point_mem
  have hin : ∀ i o, ((inl ⟨i, inr o⟩ : ArcCode.FillPoint (l := l) c.pieces) ∈ S.1 ∨
      (inr (inl ⟨i, o⟩) : ArcCode.FillPoint (l := l) c.pieces) ∈ S.1) →
      (hole i o).1 ∈ X := fun i o h => by
    obtain ⟨a, s, hs⟩ := hh i o
    rw [← hf]
    refine mem_iUnion₂.2 ⟨a, ?_, s, hs⟩
    rcases h with h | h
    · refine ⟨inl ⟨i, inr o⟩, ?_, s, hs⟩
      exact Finset.mem_map.2 ⟨_, h, rfl⟩
    · refine ⟨inr (inl ⟨i, o⟩), ?_, s, hs⟩
      exact Finset.mem_map.2 ⟨_, h, rfl⟩
  show A.SpotOn X hole rim circle _ (A.pieceSpot c.pieces S.point)
  revert hmem
  generalize S.point = z
  intro hmem
  rcases z with ⟨i, x | o⟩ | ⟨i, o⟩ | o
  · exact (hnot (inl ⟨i, x⟩) hmem).elim
  · exact hin i o (.inl hmem)
  · exact hin i o (.inr hmem)
  · exact (hnot (inr o) hmem).elim

end cut

variable {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ} {H' : ∀ i, Fin (d' i) → PictureHole}
  {E : ∀ i, ArcCode (k' i) (k i)} {hole' : ∀ i j, Fin (k' i j) → PictureEnd}
  {circ : ∀ i, Fin (E i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- An open disc among the new holes lies in the open disc that it is cut from. -/
theorem RefinesHole.mem_openRoundDisc {m : ℕ} {H : PictureHole} {e : Fin m → PictureEnd} {n : ℕ}
    {q : Fin n → ℕ} {H₁ : Fin n → PictureHole} {e₁ : ∀ j, Fin (q j) → PictureEnd} {N : ℕ}
    {circ₁ : Fin N → Set (EuclideanSpace ℝ (Fin 3))}
    {arc₁ : ArcCode.Point q m → ArcCode.Point q m}
    (h : L.RefinesHole H e H₁ e₁ circ₁ arc₁) {j : Fin n} {c : ℝ × ℝ} {r : ℝ}
    (hj : H₁ j = .disc c r) {P : ℝ × ℝ} (hP : P ∈ openRoundDisc c r) :
    ∃ c' r', H = .disc c' r' ∧ P ∈ openRoundDisc c' r' := by
  rcases h with ⟨c', r', hH, hp⟩ | ⟨hk, -⟩
  · refine ⟨c', r', hH, hp.proper.subset j ?_⟩
    show P ∈ (H₁ j).carrier
    rw [hj]
    exact le_of_lt (show _ < r ^ 2 from hP)
  · exact ⟨c, r, (hk.hole_eq j).symm.trans hj, hP⟩

/-- The places of a refined piece are on the rims: in no open part of the three levels. -/
theorem IsRefinedPiece.notMem_parts (h : L.IsRefinedPiece R A hole rim circle H' E hole' circ)
    (z : ArcCode.GluePlace k l fun i => Σ j, Fin (k' i j)) {P : ℝ × ℝ}
    (hP : P = ((glueEnd hole' hole rim z).1 0, (glueEnd hole' hole rim z).1 1)) :
    P ∉ R.interior ∧
      (∀ i c r, R.hole i = .disc c r → P ∈ openRoundDisc c r → ∃ j, P ∈ (H' i j).carrier) ∧
      ∀ i j c r, H' i j = .disc c r → P ∉ openRoundDisc c r := by
  have hR := h.isPiece.proper
  have hsub : ∀ {c : ℝ × ℝ} {r : ℝ}, openRoundDisc c r ⊆ roundDisc c r :=
    fun {c r} Q hQ => le_of_lt (show _ < r ^ 2 from hQ)
  have hup : ∀ {i : Fin d} {c : ℝ × ℝ} {r : ℝ}, R.hole i = .disc c r →
      openRoundDisc c r ⊆ (R.hole i).carrier := fun {i c r} hH Q hQ => by rw [hH]; exact hsub hQ
  -- points of the holes lie in them, and on their rims
  have hmid : ∀ i o, P = ((hole i o).1 0, (hole i o).1 1) → P ∉ R.interior ∧
      (∀ i c r, R.hole i = .disc c r → P ∈ openRoundDisc c r → ∃ j, P ∈ (H' i j).carrier) ∧
      ∀ i j c r, H' i j = .disc c r → P ∉ openRoundDisc c r := by
    intro i o hPo
    have hin : P ∈ (R.hole i).carrier := hPo ▸ (h.isPiece.isHoleList i).shadow_mem o
    have hopen : ∀ i' c r, R.hole i' = .disc c r → P ∉ openRoundDisc c r := by
      intro i' c r hH hmem
      obtain rfl : i' = i := by_contra fun hne =>
        Set.disjoint_left.1 (hR.disjoint hne) (hup hH hmem) hin
      have hl := h.isPiece.isHoleList i'
      rw [hH] at hl
      exact hl.notMem_openRoundDisc o (hPo ▸ hmem)
    refine ⟨fun hint => (mem_interior_iff.1 hint).2 i hin,
      fun i' c r hH hmem => absurd hmem (hopen i' c r hH), fun i' j c r hj hmem => ?_⟩
    obtain ⟨c', r', hH, hmem'⟩ := (h.refines i').mem_openRoundDisc hj hmem
    exact hopen i' c' r' hH hmem'
  rcases z with ⟨i, ⟨j, x⟩ | o⟩ | ⟨i, o⟩ | o
  · have hlist : ∀ q : Σ i, Fin (d' i), ∀ x,
        ((hole' q.1 q.2 x).1 0, (hole' q.1 q.2 x).1 1) ∈ (H' q.1 q.2).carrier ∧
        ∀ c r, H' q.1 q.2 = .disc c r →
          ((hole' q.1 q.2 x).1 0, (hole' q.1 q.2 x).1 1) ∉ openRoundDisc c r := by
      intro q
      obtain ⟨p, rfl⟩ := finSigmaFinEquiv.symm.surjective q
      intro x
      have hl := isHoleList_refinedEnds h.isPiece.isHoleList h.refines p
      refine ⟨hl.shadow_mem x, fun c r hc => ?_⟩
      have hl' : L.IsHoleList (.disc c r) (refinedEnds hole' p) := by
        rw [← hc]; exact hl
      exact hl'.notMem_openRoundDisc x
    obtain ⟨hin, hout⟩ := hlist ⟨i, j⟩ x
    have hP' : P = ((hole' i j x).1 0, (hole' i j x).1 1) := hP
    rw [← hP'] at hin hout
    have hup' := (h.refines i).carrier_subset j hin
    refine ⟨fun hint => (mem_interior_iff.1 hint).2 i hup', fun i' c r hH hmem => ?_,
      fun i' j' c r hj hmem => ?_⟩
    · obtain rfl : i' = i := by_contra fun hne =>
        Set.disjoint_left.1 (hR.disjoint hne) (hup hH hmem) hup'
      exact ⟨j, hin⟩
    · have hmem' : P ∈ (H' i' j').carrier := by rw [hj]; exact hsub hmem
      obtain rfl : i' = i := by_contra fun hne =>
        Set.disjoint_left.1 (hR.disjoint hne) ((h.refines i').carrier_subset j' hmem') hup'
      obtain rfl : j' = j := by
        rcases h.refines i' with ⟨_, _, -, hp⟩ | ⟨hk, -⟩
        · exact by_contra fun hne => Set.disjoint_left.1 (hp.proper.disjoint hne) hmem' hin
        · exact Fin.ext (by have := j.2; have := j'.2; have := hk.eq_one; omega)
      exact hout c r hj hmem
  · exact hmid i o hP
  · exact hmid i o hP
  · have hnot : P ∉ openRoundDisc R.centre R.radius :=
      hP ▸ h.isPiece.isRimList.notMem_openRoundDisc o
    refine ⟨fun hint => hnot hint.1, fun i c r hH hmem => absurd (hR.subset i (hup hH hmem)) hnot,
      fun i j c r hj hmem => hnot (hR.subset i ((h.refines i).carrier_subset j ?_))⟩
    rw [hj]
    exact hsub hmem

variable {S : ∀ i j, VirtualTangleDiagram (k' i j)}
  {point' : ∀ i j, Fin (S i j).numCrossings → ℝ × ℝ}
  {ends' : ∀ i j, Fin (S i j).numCrossings → Fin 4 → PictureEnd}
  {circle'' : ∀ i j, Fin (S i j).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

open UnorientedVirtualTangleDiagram in
/-- Two spots of the two levels on one component without crossings lie on one component in every
state. -/
theorem IsRefinedPiece.innerComponent_eq
    (h : L.IsRefinedPiece R A hole rim circle H' E hole' circ) (hS : ∀ i j, (S i j).IsPlanar)
    (hfill : ∀ i j,
      L.IsFilling (H' i j) (hole' i j) (S i j) (point' i j) (ends' i j) (circle'' i j))
    {m : Fin L.numComponents} (hm : ∀ t, L.shadow m t ∈ openRoundDisc R.centre R.radius)
    (hfree : ∀ i j x t, L.shadow m t ≠ point' i j x) (B : ∀ i j, Finset (Fin (S i j).numCrossings))
    {s s' : A.FillSpot fun i =>
      (E i).FillSpot fun j => (S i j).toUnorientedVirtualTangleDiagram.Spot}
    (hs : A.SpotOn (range (L.curve m)) hole rim circle (fun i => (E i).SpotOn (range (L.curve m))
      (hole' i) (hole i) (circ i) fun j =>
        (S i j).SpotOn (range (L.curve m)) (hole' i j) (circle'' i j)) s)
    (hs' : A.SpotOn (range (L.curve m)) hole rim circle (fun i => (E i).SpotOn (range (L.curve m))
      (hole' i) (hole i) (circ i) fun j =>
        (S i j).SpotOn (range (L.curve m)) (hole' i j) (circle'' i j)) s') :
    A.innerComponent E (fun i j => stateSmoothing (hS i j) (B i j))
        (fun i j => stateComponent (hS i j) (B i j)) s =
      A.innerComponent E (fun i j => stateSmoothing (hS i j) (B i j))
        (fun i j => stateComponent (hS i j) (B i j)) s' := by
  set Sm := fun i j => stateSmoothing (hS i j) (B i j)
  set τ := fun i j => stateComponent (hS i j) (B i j)
  have huniq : ∀ {m' : Fin L.numComponents},
      range (L.curve m) = range (L.curve m') → m' = m := fun {m'} hmm => by
    obtain ⟨t, ht⟩ : L.curve m 0 ∈ range (L.curve m') := hmm ▸ ⟨0, rfl⟩
    exact (L.eq_imp m' m t 0 ht).1
  -- where the component is, by the kind of its spot
  have hA : ∀ c, circle c = range (L.curve m) → ∀ t, L.shadow m t ∈ R.interior := fun c hc t => by
    obtain ⟨m', hm', hin⟩ := (Set.ext_iff.1 h.isPiece.range_circle _).1 ⟨c, rfl⟩
    rw [← huniq (hc.symm.trans hm')]; exact hin t
  have hE : ∀ i g, circ i g = range (L.curve m) → ∃ c r, R.hole i = .disc c r ∧
      L.IsPiece ⟨c, r, H' i⟩ (hole' i) (hole i) (circ i) (E i).arc ∧
      ∀ t, L.shadow m t ∈ openRoundDisc c r ∧ ∀ j, L.shadow m t ∉ (H' i j).carrier :=
    fun i g hg => by
      rcases h.refines i with ⟨c, r, hH, hp⟩ | ⟨-, h0⟩
      · obtain ⟨m', hm', hin⟩ := (Set.ext_iff.1 hp.range_circle _).1 ⟨g, rfl⟩
        obtain rfl := huniq (hg.symm.trans hm')
        exact ⟨c, r, hH, hp, fun t => mem_interior_iff.1 (hin t)⟩
      · exact absurd g.isLt (by omega)
  have hF : ∀ i j g, circle'' i j g = range (L.curve m) → ∃ c r, H' i j = .disc c r ∧
      L.IsPiece ⟨c, r, fun x => .crossing (point' i j x)⟩ (fun x => ends' i j x) (hole' i j)
        (circle'' i j) (tangleArc (S i j)) ∧
      ∀ t, L.shadow m t ∈ openRoundDisc c r := fun i j g hg => by
    rcases (hfill i j).refines with ⟨c, r, hH, hp⟩ | ⟨-, h0⟩
    · obtain ⟨m', hm', hin⟩ := (Set.ext_iff.1 hp.range_circle _).1 ⟨g, rfl⟩
      obtain rfl := huniq (hg.symm.trans hm')
      exact ⟨c, r, hH, hp, fun t => (hin t).1⟩
    · exact absurd g.isLt (by omega)
  -- a spot is a circle of one part or a place on a rim
  have hcases : ∀ s, A.SpotOn (range (L.curve m)) hole rim circle
      (fun i => (E i).SpotOn (range (L.curve m)) (hole' i) (hole i) (circ i) fun j =>
        (S i j).SpotOn (range (L.curve m)) (hole' i j) (circle'' i j)) s →
      (∃ c, s = inr c ∧ circle c = range (L.curve m)) ∨
      (∃ i g, s = inl (inl ⟨i, inr g⟩) ∧ circ i g = range (L.curve m)) ∨
      (∃ i j g, s = inl (inl ⟨i, inl (inl ⟨j, inr g⟩)⟩) ∧
        circle'' i j g = range (L.curve m)) ∨
      ∃ z, (glueEnd hole' hole rim z).1 ∈ range (L.curve m) ∧
        A.innerComponent E Sm τ s = A.innerComponent E Sm τ (A.nestPointSpot E z) := by
    rintro ((⟨i, ((⟨j, (x | o) | g⟩ | w) | g)⟩ | a) | c) hs
    · exact hs.elim
    · refine .inr (.inr (.inr ⟨inl ⟨i, inl ⟨j, o⟩⟩, hs, congrArg (A.holeComponent _ i) ?_⟩))
      show (E i).holeComponent (Sm i) j (stateComponent (hS i j) (B i j) (inl (inr o))) =
        (E i).pointComponent (Sm i) (inl ⟨j, o⟩)
      rw [stateComponent_of_rim (hS i j) (B i j) (.refl _)]
      rfl
    · exact .inr (.inr (.inl ⟨i, j, g, rfl, hs⟩))
    · exact .inr (.inr (.inr ⟨inl ⟨i, w⟩, hs, rfl⟩))
    · exact .inr (.inl ⟨i, g, rfl, hs⟩)
    · exact .inr (.inr (.inr ⟨inr a, hs, rfl⟩))
    · exact .inl ⟨c, rfl, hs⟩
  -- a place of the component is on a rim
  have hplace : ∀ z, (glueEnd hole' hole rim z).1 ∈ range (L.curve m) →
      (¬ ∀ t, L.shadow m t ∈ R.interior) ∧
      (∀ i c r, R.hole i = .disc c r → ¬ ∀ t, L.shadow m t ∈ openRoundDisc c r ∧
        ∀ j, L.shadow m t ∉ (H' i j).carrier) ∧
      ∀ i j c r, H' i j = .disc c r → ¬ ∀ t, L.shadow m t ∈ openRoundDisc c r := by
    rintro z ⟨t, ht⟩
    obtain ⟨h₁, h₂, h₃⟩ := h.notMem_parts z (P := L.shadow m t) (by rw [← ht]; rfl)
    exact ⟨fun H => h₁ (H t),
      fun i c r hH H => (h₂ i c r hH (H t).1).elim fun j hj => (H t).2 j hj,
      fun i j c r hj H => h₃ i j c r hj (H t)⟩
  have hup : ∀ i c r, R.hole i = .disc c r → openRoundDisc c r ⊆ (R.hole i).carrier :=
    fun i c r hH Q hQ => by rw [hH]; exact le_of_lt (show _ < r ^ 2 from hQ)
  have hup' : ∀ i j c r, H' i j = .disc c r → openRoundDisc c r ⊆ (H' i j).carrier :=
    fun i j c r hH Q hQ => by rw [hH]; exact le_of_lt (show _ < r ^ 2 from hQ)
  have hAE : ∀ c i g, circle c = range (L.curve m) → circ i g ≠ range (L.curve m) :=
    fun c i g hc hg => by
      obtain ⟨c', r', hH, -, hin⟩ := hE i g hg
      exact (mem_interior_iff.1 (hA c hc 0)).2 i (hup i c' r' hH (hin 0).1)
  have hAF : ∀ c i j g, circle c = range (L.curve m) → circle'' i j g ≠ range (L.curve m) :=
    fun c i j g hc hg => by
      obtain ⟨c', r', hH, -, hin⟩ := hF i j g hg
      exact (mem_interior_iff.1 (hA c hc 0)).2 i
        ((h.refines i).carrier_subset j (hup' i j c' r' hH (hin 0)))
  have hEF : ∀ i g i' j g', circ i g = range (L.curve m) →
      circle'' i' j g' ≠ range (L.curve m) := fun i g i' j g' hg hg' => by
    obtain ⟨c, r, hH, -, hin⟩ := hE i g hg
    obtain ⟨c', r', hH', -, hin'⟩ := hF i' j g' hg'
    have hmem := hup' i' j c' r' hH' (hin' 0)
    obtain rfl : i' = i := by_contra fun hne =>
      Set.disjoint_left.1 (h.isPiece.proper.disjoint hne)
        ((h.refines i').carrier_subset j hmem) (hup i c r hH (hin 0).1)
    exact (hin 0).2 j hmem
  rcases hcases s hs with ⟨c, rfl, hc⟩ | ⟨i, g, rfl, hg⟩ | ⟨i, j, g, rfl, hg⟩ | ⟨z, hz, e⟩ <;>
    rcases hcases s' hs' with
      ⟨c', rfl, hc'⟩ | ⟨i', g', rfl, hg'⟩ | ⟨i', j', g', rfl, hg'⟩ | ⟨z', hz', e'⟩
  · rw [h.isPiece.circle_injective (hc.trans hc'.symm)]
  · exact absurd hg' (hAE c i' g' hc)
  · exact absurd hg' (hAF c i' j' g' hc)
  · exact absurd (hA c hc) (hplace z' hz').1
  · exact absurd hg (hAE c' i g hc')
  · obtain ⟨c, r, hH, hp, hin⟩ := hE i g hg
    obtain ⟨c', r', hH', -, hin'⟩ := hE i' g' hg'
    obtain rfl : i' = i := by_contra fun hne =>
      Set.disjoint_left.1 (h.isPiece.proper.disjoint hne) (hup i' c' r' hH' (hin' 0).1)
        (hup i c r hH (hin 0).1)
    rw [hp.circle_injective (hg.trans hg'.symm)]
  · exact absurd hg' (hEF i g i' j' g' hg)
  · obtain ⟨c, r, hH, -, hin⟩ := hE i g hg
    exact absurd hin ((hplace z' hz').2.1 i c r hH)
  · exact absurd hg (hAF c' i j g hc')
  · exact absurd hg (hEF i' g' i j g hg')
  · obtain ⟨c, r, hH, hp, hin⟩ := hF i j g hg
    obtain ⟨c', r', hH', -, hin'⟩ := hF i' j' g' hg'
    have hmem := hup' i j c r hH (hin 0)
    have hmem' := hup' i' j' c' r' hH' (hin' 0)
    obtain rfl : i' = i := by_contra fun hne =>
      Set.disjoint_left.1 (h.isPiece.proper.disjoint hne)
        ((h.refines i').carrier_subset j' hmem') ((h.refines i).carrier_subset j hmem)
    obtain rfl : j' = j := by
      rcases h.refines i' with ⟨_, _, -, hp'⟩ | ⟨hk, -⟩
      · exact by_contra fun hne => Set.disjoint_left.1 (hp'.proper.disjoint hne) hmem' hmem
      · exact Fin.ext (by have := j.2; have := j'.2; have := hk.eq_one; omega)
    rw [hp.circle_injective (hg.trans hg'.symm)]
  · obtain ⟨c, r, hH, -, hin⟩ := hF i j g hg
    exact absurd hin ((hplace z' hz').2.2 i j c r hH)
  · exact absurd (hA c' hc') (hplace z hz).1
  · obtain ⟨c, r, hH, -, hin⟩ := hE i' g' hg'
    exact absurd hin ((hplace z hz).2.1 i' c r hH)
  · obtain ⟨c, r, hH, -, hin⟩ := hF i' j' g' hg'
    exact absurd hin ((hplace z hz).2.2 i' j' c r hH)
  · rw [e, e']
    exact A.innerComponent_eq_of_nestClasses E Sm τ
      (h.nestClasses_of_component hS hfill hm hfree hz hz' B)

variable {T : ∀ i, VirtualTangleDiagram (k i)} {pointT : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {endsT : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {circleT : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {D : VirtualTangleDiagram l} {point₀ : Fin D.numCrossings → ℝ × ℝ}
  {ends₀ : Fin D.numCrossings → Fin 4 → PictureEnd}
  {circle₀ : Fin D.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- Cuts by places along the two levels and along the composite form a refinement. -/
theorem IsRefinedPiece.isRefinement
    (h : L.IsRefinedPiece R A hole rim circle H' E hole' circ)
    (hfill : ∀ i j,
      L.IsFilling (H' i j) (hole' i j) (S i j) (point' i j) (ends' i j) (circle'' i j))
    (hD : L.IsTangleIn R.centre R.radius D point₀ ends₀ rim circle₀)
    {cA : BarNatan.Cut A T D} {cE : ∀ i, BarNatan.Cut (E i) (S i) (T i)}
    {cC : BarNatan.Cut (A.comp E) (BarNatan.flatPieces S) D}
    (hA : ∀ i x, point₀ (cA.crossing ⟨i, x⟩) = pointT i x)
    (hA' : ∀ z, circle₀ (cA.circle z) =
      L.filledCircle endsT hole rim circle circleT (Equiv.sumAssoc _ _ _ z))
    (hE : ∀ i j x, pointT i ((cE i).crossing ⟨j, x⟩) = point' i j x)
    (hE' : ∀ i z, circleT i ((cE i).circle z) =
      L.filledCircle (ends' i) (hole' i) (hole i) (circ i) (circle'' i)
        (Equiv.sumAssoc _ _ _ z))
    (hC : ∀ p x, point₀ (cC.crossing ⟨p, x⟩) =
      point' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2 x)
    (hC' : ∀ z, circle₀ (cC.circle z) =
      L.filledCircle (fun p => ends' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)
        (refinedEnds hole') rim
        (L.refinedCircle hole' hole rim circle circ ∘
          (A.compFreeEquiv E).trans (Equiv.sumAssoc _ _ _))
        (fun p => circle'' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)
        (Equiv.sumAssoc _ _ _ z)) :
    BarNatan.Cut.IsRefinement cA cE cC where
  crossing_eq p x := by
    refine by_contra fun hne => Set.disjoint_left.1 (hD.isPiece.proper.disjoint hne)
      (show point₀ _ ∈ ({point₀ _} : Set (ℝ × ℝ)) from rfl) ?_
    show point₀ _ = point₀ _
    rw [hC, hA, hE]
  linked f hS B := by
    obtain ⟨m, hf, hin⟩ := (Set.ext_iff.1 hD.isPiece.range_circle _).1 ⟨f, rfl⟩
    have hfree : ∀ i j x t, L.shadow m t ≠ point' i j x := fun i j x t he => by
      refine (mem_interior_iff.1 (hin t)).2 (cA.crossing ⟨i, (cE i).crossing ⟨j, x⟩⟩) ?_
      show L.shadow m t = point₀ _
      rw [hA, hE, he]
    have hcurve : ∀ i j, ∃ a s, L.curve a s = (hole i j).1 :=
      fun i => (h.isPiece.isHoleList i).exists_curve_eq
    have hcurve' : ∀ i j x, ∃ a s, L.curve a s = (hole' i j x).1 := fun i j => by
      have key : ∀ q : Σ i, Fin (d' i), ∀ x, ∃ a s, L.curve a s = (hole' q.1 q.2 x).1 := by
        intro q
        obtain ⟨p, rfl⟩ := finSigmaFinEquiv.symm.surjective q
        exact (isHoleList_refinedEnds h.isPiece.isHoleList h.refines p).exists_curve_eq
      exact key ⟨i, j⟩
    refine h.innerComponent_eq hS hfill (fun t => (hin t).1) hfree B ?_ ?_
    · have hs := spotOn_spot (fun p => hcurve' _ _) cC hC' hf
      revert hs
      generalize cC.spot (inr f) = s
      intro hs
      rcases s with (⟨p, x⟩ | a) | g
      · exact hs
      · have hs' : (setsOff (refinedEnds hole') rim a).1 ∈ range (L.curve m) := hs
        obtain ⟨b, rfl⟩ := (ArcCode.compPointEquiv k' l).surjective a
        rw [setsOff_compPointEquiv _ hole] at hs'
        rcases b with ⟨i, ⟨j, x⟩⟩ | o <;>
          simpa [ArcCode.nestSpot, ArcCode.nestPointSpot, ArcCode.compPoint,
            ArcCode.remainingIncl, ArcCode.SpotOn, glueEnd] using hs'
      · have hg : L.refinedCircle hole' hole rim circle circ
            (Equiv.sumAssoc _ _ _ (A.compFreeEquiv E g)) = range (L.curve m) := hs
        simp only [ArcCode.nestSpot, Sum.elim_inr]
        revert hg
        generalize A.compFreeEquiv E g = q
        intro hg
        rcases q with (a | ⟨i, a⟩) | C
        · exact hg
        · exact hg
        have hon : ∀ {z}, z ∈ C.1 → (∃ a s, L.curve a s = (glueEnd hole' hole rim z).1) →
            (glueEnd hole' hole rim z).1 ∈ range (L.curve m) := fun {z} hz ⟨a, s, hs⟩ =>
          hg ▸ mem_iUnion₂.2 ⟨a, ⟨z, hz, s, hs⟩, s, hs⟩
        have hmem : C.point ∈ C.1 := C.mem_iff.2 (.refl _)
        show A.SpotOn _ hole rim circle _ (A.nestPointSpot E C.point)
        revert hmem
        generalize C.point = z
        intro hmem
        rcases z with ⟨i, ⟨j, x⟩ | o⟩ | ⟨i, o⟩ | o
        · exact (C.spec.2 (inl ⟨i, j, x⟩) hmem).elim
        · exact hon hmem (hcurve i o)
        · exact hon hmem (hcurve i o)
        · exact (C.spec.2 (inr o) hmem).elim
    · have hs := spotOn_spot hcurve cA hA' hf
      simp only [BarNatan.Cut.refinedSpot]
      revert hs
      generalize cA.spot (inr f) = s
      intro hs
      rcases s with (⟨i, (x | o) | g⟩ | a) | c
      · exact hs.elim
      · show (E i).SpotOn (range (L.curve m)) (hole' i) (hole i) (circ i)
          (fun j => (S i j).SpotOn (range (L.curve m)) (hole' i j) (circle'' i j))
          ((cE i).spot (inl (inr o)))
        rw [(cE i).spot_rim]
        exact hs
      · exact spotOn_spot (hcurve' i) (cE i) (hE' i) hs
      · exact hs
      · exact hs

/-- A tangle over a disc is cut along the composite of two levels of pieces. -/
theorem IsRefinedPiece.exists_cut
    (h : L.IsRefinedPiece R A hole rim circle H' E hole' circ) (hS : ∀ i j, (S i j).IsPlanar)
    (hfill : ∀ i j,
      L.IsFilling (H' i j) (hole' i j) (S i j) (point' i j) (ends' i j) (circle'' i j))
    (hD : L.IsTangleIn R.centre R.radius D point₀ ends₀ rim circle₀) :
    ∃ cC : BarNatan.Cut (A.comp E) (BarNatan.flatPieces S) D,
      (∀ p x, point₀ (cC.crossing ⟨p, x⟩) =
        point' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2 x) ∧
      ∀ z, circle₀ (cC.circle z) =
        L.filledCircle (fun p => ends' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)
          (refinedEnds hole') rim
          (L.refinedCircle hole' hole rim circle circ ∘
            (A.compFreeEquiv E).trans (Equiv.sumAssoc _ _ _))
          (fun p => circle'' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)
          (Equiv.sumAssoc _ _ _ z) :=
  IsTangleIn.exists_cut (R := R.refine H') hD
    (h.isPiece_comp ((A.compFreeEquiv E).trans (Equiv.sumAssoc _ _ _))) (fun _ => hS _ _)
    fun _ => hfill _ _

end Link

end Canon

end
