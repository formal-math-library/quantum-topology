import Canon.Other.Proofs.LinkHomology.Khovanov.Movie
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ThirdMoveCut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorMoveFrame

/-!
# The two third moves drawn over a disc

A drawn third move puts exactly its three corners over the disc, keeps the sides of the triangle
there and lets every other edge at the corners leave. So cuts of the two drawings differ over the
disc by a triangle move; this is the case for both configurations of the move.

## Main results

* `LinkDiagram.Drawing.IsCutBy.exists_triangle_three`,
  `LinkDiagram.Drawing.IsCutBy.exists_triangle_mirrorThree`.
-/

noncomputable section

open Set Function Sum

namespace Canon

namespace LinkDiagram.Drawing.IsCutBy

open BarNatan UnorientedVirtualTangleDiagram LinkHomology VirtualTangleDiagram
open UnorientedVirtualTangleDiagram.Triangle (Slot IsOut side slide)
open UnorientedVirtualTangleDiagram.Triangle renaming slide_slide → slide_slide_eq

variable {D D' : LinkDiagram} {L L' : Link} {d : ℕ} {k : Fin d → ℕ} {R : PictureRegion d}
  {A : ArcCode k 0} {hole : ∀ i, Fin (k i) → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {V : D.Drawing L} {T : ∀ i, VirtualTangleDiagram (k i)}
  {point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {inner : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  {V' : D'.Drawing L'} {T' : ∀ i, VirtualTangleDiagram (k i)}
  {point' : ∀ i, Fin (T' i).numCrossings → ℝ × ℝ}
  {ends' : ∀ i, Fin (T' i).numCrossings → Fin 4 → PictureEnd}
  {inner' : ∀ i, Fin (T' i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D')}
  {i₀ : Fin d} {ctr : ℝ × ℝ} {r : ℝ} {U : Set (ℝ × ℝ)}

/-- The conclusion shared by the two configurations of the move: the pieces over the disc differ by
a triangle move whose ways out reach the rim, and the cuts follow the slide. -/
abbrev HasTriangle (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
    (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D')) (hT : ∀ i, (T i).IsPlanar)
    (hsame : ∀ i, i ≠ i₀ → T i = T' i) (ε : Bool) (v : Fin 3 ↪ Fin D.numCrossings)
    (base : Fin 3 → Fin 4) (v' : Fin 3 ↪ Fin D'.numCrossings) (base' : Fin 3 → Fin 4)
    (ρ : Fin D.numCrossings → Fin D'.numCrossings)
    (φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram) : Prop :=
  ∃ (w : Fin 3 ↪ Fin (T i₀).numCrossings) (w' : Fin 3 ↪ Fin (T' i₀).numCrossings)
    (G : (T i₀).Place ≃ (T' i₀).Place)
    (τ : Fin (T i₀).numCrossings ≃ Fin (T' i₀).numCrossings)
    (hfree : (T i₀).numFreeCircles = 0) (hfree' : (T' i₀).numFreeCircles = 0),
    IsTriangleMove (D := (T i₀).toUnorientedVirtualTangleDiagram)
      (D' := (T' i₀).toUnorientedVirtualTangleDiagram) ε
      (Function.Embedding.ofIsEmpty : Fin 0 ↪ _) (Function.Embedding.ofIsEmpty : Fin 0 ↪ _)
      w base w' base' G τ ∧
    (∀ s, IsOut s → ∃ p, (T i₀).edge
      (cornerPlace (D := (T i₀).toUnorientedVirtualTangleDiagram) ε w base s) = inr p) ∧
    (∀ s, IsOut s → ∃ p, (T' i₀).edge
      (cornerPlace (D := (T' i₀).toUnorientedVirtualTangleDiagram) ε w' base' s) = inr p) ∧
    (∀ j, c.crossing ⟨i₀, w j⟩ = v j) ∧ (∀ j, c'.crossing ⟨i₀, w' j⟩ = v' j) ∧
    (∀ i (hi : i ≠ i₀) x, ρ (c.crossing ⟨i, x⟩) = c'.crossing ⟨i,
      finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i hi))
        x⟩) ∧
    (T i₀).signSum = (T' i₀).signSum ∧
    ∀ σ : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot,
      σ i₀ = Sum.map G.symm (Fin.cast (hfree'.trans hfree.symm)) →
      (∀ i (hi : i ≠ i₀), σ i = VirtualTangleDiagram.castSpot (hsame i hi)) →
      ∀ B, c.FollowsPoints c' hT B σ φ

open scoped Classical in
/-- The case of any triangle one of whose slots at each corner is a listed side. -/
private theorem exists_triangle_of_agrees {ε : Bool} {O : Type}
    {o : O ↪ Fin (VirtualTangleDiagram.ofLinkDiagram D).numCrossings}
    {o' : O ↪ Fin (VirtualTangleDiagram.ofLinkDiagram D').numCrossings}
    {v : Fin 3 ↪ Fin D.numCrossings} {v' : Fin 3 ↪ Fin D'.numCrossings}
    {base base' : Fin 3 → Fin 4}
    {F : (VirtualTangleDiagram.ofLinkDiagram D).Place ≃
      (VirtualTangleDiagram.ofLinkDiagram D').Place}
    {ρ : Fin D.numCrossings ≃ Fin D'.numCrossings}
    {eFree : Fin D.numFreeCircles → Fin D'.numFreeCircles}
    (h : V.IsCutBy R hole circle point ends inner c)
    (h' : V'.IsCutBy R hole circle point' ends' inner' c')
    (hdisc : R.hole i₀ = .disc ctr r) (hout : ∀ i, i ≠ i₀ → ∃ P, R.hole i = .crossing P)
    (hT : ∀ i, (T i).IsPlanar) (hsame : ∀ i, i ≠ i₀ → T i = T' i)
    (hbig : ∀ i s, L.shadow i s ∈ openRoundDisc R.centre R.radius)
    (hmove : IsTriangleMove
      (D := (VirtualTangleDiagram.ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
      (D' := (VirtualTangleDiagram.ofLinkDiagram D').toUnorientedVirtualTangleDiagram)
      ε o o' v base v' base' F ρ)
    (hoρ : ∀ i, ρ (o i) = o' i) (hbase : ∀ j, base' j = base j + 2)
    (hsign : ∀ j, D'.isPositive (v' j) = D.isPositive (v j))
    {S : Finset (Fin D.numCrossings)} (hS : ∀ x, x ∈ S ↔ ∃ j, v j = x)
    {S' : Finset (Fin D'.numCrossings)} (hS' : ∀ y, y ∈ S' ↔ ∃ j, v' j = y)
    (hagree : V.AgreesOutside V' U S S' ρ fun q => inr (eFree q))
    {q₁ : Fin 4} (hq : ∀ j, ¬IsOut (j, q₁)) (hcover : ∀ t : Slot, ¬IsOut t →
      ∃ j, t = (j, q₁) ∨ side t = (j, q₁))
    (hsides : ∀ j, V.EdgeInside (v j, base j + orientSlot ε q₁) U)
    (hsides' : ∀ j, V'.EdgeInside (v' (slide (j, q₁)).1,
      base' (slide (j, q₁)).1 + orientSlot ε (slide (j, q₁)).2) U)
    (hold : ∀ x, V.crossingPoint x.1 ∈ U → V.EdgeInside x (openRoundDisc ctr r) →
      ∃ j, x = (v j, base j + orientSlot ε q₁) ∨ D.edge x = (v j, base j + orientSlot ε q₁))
    (hnew : ∀ y, V'.crossingPoint y.1 ∈ U → V'.EdgeInside y (openRoundDisc ctr r) →
      ∃ j, y = (v' (slide (j, q₁)).1,
          base' (slide (j, q₁)).1 + orientSlot ε (slide (j, q₁)).2) ∨
        D'.edge y = (v' (slide (j, q₁)).1,
          base' (slide (j, q₁)).1 + orientSlot ε (slide (j, q₁)).2))
    (hU : U ⊆ openRoundDisc ctr r)
    (hV : ∀ x, V.crossingPoint x ∈ openRoundDisc ctr r → V.crossingPoint x ∈ U)
    (hV' : ∀ x, V'.crossingPoint x ∈ openRoundDisc ctr r → V'.crossingPoint x ∈ U)
    (hesc : ∀ i, ∃ u, L.shadow i u ∉ roundDisc ctr r)
    (hesc' : ∀ i, ∃ u, L'.shadow i u ∉ roundDisc ctr r)
    (hruns : ∀ x y, x ≠ y → L.RunsThrough (openRoundDisc ctr r) x y →
      L'.RunsThrough (openRoundDisc ctr r) x y)
    (horder : V.SameRunOrder V' ctr r)
    {g : Fin L.numComponents → Fin L'.numComponents}
    (hstat : ∀ i z, (z 0, z 1) ∉ U → (z ∈ range (L'.curve (g i)) ↔ z ∈ range (L.curve i)))
    {φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
    (hφ : ∀ x, ∃ y, φ (inl x) = inl y ∧ F (inl x) = inl y)
    (hφfree : ∀ q, φ (inr q) = inr (eFree q)) :
    HasTriangle c c' hT hsame ε v base v' base' ρ φ := by
  obtain ⟨hkeep, hinS, hinS', hfree, -⟩ := hagree
  have hinj : ∀ {n : ℕ} (u : Fin 3 ↪ Fin n) (b : Fin 3 → Fin 4) (s t : Slot),
      ((u s.1, b s.1 + orientSlot ε s.2) : Fin n × Fin 4) = (u t.1, b t.1 + orientSlot ε t.2) →
        s = t := fun {n} u b s t e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨j, a⟩ := s
    obtain rfl : j = t.1 := u.injective e₁
    exact Prod.ext rfl (Function.Involutive.injective (orientSlot_orientSlot ε)
      (add_left_cancel e₂))
  have hedge : ∀ t, ¬IsOut t → D.edge (v t.1, base t.1 + orientSlot ε t.2) =
      (v (side t).1, base (side t).1 + orientSlot ε (side t).2) := fun t ht =>
    inl_injective (hmove.slide.frame.edge_side t ht)
  have hedge' : ∀ t, ¬IsOut t → D'.edge (v' t.1, base' t.1 + orientSlot ε t.2) =
      (v' (side t).1, base' (side t).1 + orientSlot ε (side t).2) := fun t ht =>
    inl_injective (hmove.slide.frame'.edge_side t ht)
  have hnotOut : ∀ t, ¬IsOut t → ¬IsOut (side t) := by decide
  have hq' : ∀ j, ¬IsOut (slide (j, q₁)) := fun j =>
    mt UnorientedVirtualTangleDiagram.Triangle.isOut_slide.1 (hq j)
  -- the sides stay, the other slots at the corners lead out
  have hside : ∀ t, ¬IsOut t →
      V.EdgeInside (v t.1, base t.1 + orientSlot ε t.2) (openRoundDisc ctr r) := fun t ht => by
    obtain ⟨j, hj | hj⟩ := hcover t ht
    · subst hj; exact fun p hp => hU (hsides j p hp)
    · refine fun p hp => hU (hsides j p ?_)
      have := V.liesOn_edge hp
      rwa [hedge t ht, hj] at this
  have hside' : ∀ t, ¬IsOut t →
      V'.EdgeInside (v' t.1, base' t.1 + orientSlot ε t.2) (openRoundDisc ctr r) := fun t ht => by
    obtain ⟨j, hj | hj⟩ :=
      hcover (slide t) (mt UnorientedVirtualTangleDiagram.Triangle.isOut_slide.1 ht)
    · rw [← slide_slide_eq t, hj]; exact fun p hp => hU (hsides' j p hp)
    · refine fun p hp => hU (hsides' j p ?_)
      have := V'.liesOn_edge hp
      rw [hedge' t ht] at this
      rwa [← hj, UnorientedVirtualTangleDiagram.Triangle.slide_side t ht, slide_slide_eq]
  have hleave : ∀ t, IsOut t →
      ¬V.EdgeInside (v t.1, base t.1 + orientSlot ε t.2) (openRoundDisc ctr r) := fun t ht hE => by
    obtain ⟨j, e | e⟩ := hold _ (hinS _ ((hS _).2 ⟨_, rfl⟩)) hE
    · exact hq j (hinj v base t (j, q₁) e ▸ ht)
    · refine hnotOut _ (hq j) ?_
      rw [← hinj v base t (side (j, q₁)) (by rw [← hedge _ (hq j), ← e, D.edge_edge])]
      exact ht
  have hleave' : ∀ t, IsOut t →
      ¬V'.EdgeInside (v' t.1, base' t.1 + orientSlot ε t.2) (openRoundDisc ctr r) :=
    fun t ht hE => by
    obtain ⟨j, e | e⟩ := hnew _ (hinS' _ ((hS' _).2 ⟨_, rfl⟩)) hE
    · exact hq' j (hinj v' base' t (slide (j, q₁)) e ▸ ht)
    · refine hnotOut _ (hq' j) ?_
      rw [← hinj v' base' t (side (slide (j, q₁))) (by rw [← hedge' _ (hq' j), ← e, D'.edge_edge])]
      exact ht
  -- the crossings over the disc are the corners
  have hin : ∀ x, V.crossingPoint x ∈ openRoundDisc ctr r ↔ ∃ j, v j = x := fun x =>
    ⟨fun hx => (hS x).1 (by_contra fun hn => (hkeep x hn).2.1 (subset_closure (hV x hx))),
      fun hx => hU (hinS x ((hS x).2 hx))⟩
  have hin' : ∀ y, V'.crossingPoint y ∈ openRoundDisc ctr r ↔ ∃ j, v' j = y := fun y =>
    ⟨fun hy => by
      obtain ⟨x, rfl⟩ := ρ.surjective y
      exact (hS' _).1 (by_contra fun hn => by
        have hx : x ∉ S := fun hx => by
          obtain ⟨j, rfl⟩ := (hS x).1 hx
          exact hn ((hS' _).2 ⟨_, (hmove.map_corner j).symm⟩)
        obtain ⟨-, h₁, h₂⟩ := hkeep x hx
        exact h₁ (subset_closure (h₂ ▸ hV' _ hy))),
      fun hy => hU (hinS' y ((hS' y).2 hy))⟩
  have he : ∀ x, V.crossingPoint x ∉ openRoundDisc ctr r →
      V'.crossingPoint (ρ x) = V.crossingPoint x := fun x hx =>
    (hkeep x fun hxS => hx (hU (hinS x hxS))).2.2
  obtain ⟨w, w', G, τ, hf, hf', hm, h₁, h₂, h₃, h₄, h₅, h₆, hfollow⟩ :=
    h.exists_triangle h' hdisc hout hT hsame hbig hmove hoρ hbase hsign hin hin' hside hside'
      hleave hleave' he hesc hesc' hruns horder
  refine ⟨w, w', G, τ, hf, hf', hm, h₁, h₂, h₃, h₄, h₅, h₆, hfollow φ hφ g
    (fun i z hz hz' => (hstat i z fun hzU => hz (hU hzU)).1 hz') fun q => ⟨eFree q, hφfree q, ?_⟩⟩
  obtain ⟨p, p', hp, hp', hpU, hcurve⟩ := hfree q
  obtain ⟨u, hu⟩ := (hstat (V.freeCircle q).1 (L.curve p.1 p.2) hpU).2
    ⟨p.2, by rw [show p.1 = (V.freeCircle q).1 from hp]⟩
  exact (show p'.1 = (V'.freeCircle (eFree q)).1 from hp').symm.trans
    (L'.eq_imp _ _ _ _ (hu.trans hcurve)).1.symm

private theorem mem_three {α : Type*} (f : Fin 3 → α) (x : α) :
    x ∈ [f 0, f 1, f 2] ↔ ∃ j, x = f j := by
  simp [Fin.exists_fin_succ]

private theorem mem_three_finset {α : Type*} [DecidableEq α] (f : Fin 3 → α) (x : α) :
    x ∈ ({f 0, f 1, f 2} : Finset α) ↔ ∃ j, f j = x := by
  simp [Fin.exists_fin_succ, eq_comm]

private theorem slidCornerEmb_eq {D D' : LinkDiagram} (M : ReidemeisterThreeData D D') (j : Fin 3) :
    M.slidCornerEmb j = M.samePlace (M.corner (Equiv.swap 0 1 j)) :=
  congrArg (Fin.cast M.numCrossings_eq) (M.corner_injective.swap_apply 0 1 j)

section instances

variable (h : V.IsCutBy R hole circle point ends inner c)
  (h' : V'.IsCutBy R hole circle point' ends' inner' c')
  (hdisc : R.hole i₀ = .disc ctr r) (hout : ∀ i, i ≠ i₀ → ∃ P, R.hole i = .crossing P)
  (hT : ∀ i, (T i).IsPlanar) (hsame : ∀ i, i ≠ i₀ → T i = T' i)
  (hbig : ∀ i s, L.shadow i s ∈ openRoundDisc R.centre R.radius)
  (hU : U ⊆ openRoundDisc ctr r)
  (hV : ∀ x, V.crossingPoint x ∈ openRoundDisc ctr r → V.crossingPoint x ∈ U)
  (hV' : ∀ x, V'.crossingPoint x ∈ openRoundDisc ctr r → V'.crossingPoint x ∈ U)
  (hE : ∀ x, V.EdgeInside x (openRoundDisc ctr r) → V.EdgeInside x (closure U))
  (hE' : ∀ x, V'.EdgeInside x (openRoundDisc ctr r) → V'.EdgeInside x (closure U))
  (hesc : ∀ i, ∃ u, L.shadow i u ∉ roundDisc ctr r)
  (hesc' : ∀ i, ∃ u, L'.shadow i u ∉ roundDisc ctr r)
  (hruns : ∀ x y, x ≠ y → L.RunsThrough (openRoundDisc ctr r) x y →
    L'.RunsThrough (openRoundDisc ctr r) x y)
  (horder : V.SameRunOrder V' ctr r) {g : Fin L.numComponents → Fin L'.numComponents}
  (hstat : ∀ i z, (z 0, z 1) ∉ U → (z ∈ range (L'.curve (g i)) ↔ z ∈ range (L.curve i)))

include h h' hdisc hout hbig hU hV hV' hE hE' hesc hesc' hruns horder hstat

open scoped Classical in
/-- **A third move drawn over the disc.** The cuts differ there by a triangle move on the corners
of the move, and points follow them along the slide. -/
theorem exists_triangle_three {M : ReidemeisterThreeData D D'}
    (hm : (ReidemeisterMove.three M).IsDrawnOver V V' U) :
    HasTriangle c c' hT hsame M.clockwise M.cornerEmb M.triangleBase M.slidCornerEmb M.slidBase
      M.samePlace M.slidPoint := by
  obtain ⟨hagree, hsides, hsides', hold, hnew⟩ := hm
  have hP : ∀ t, ((M.cornerEmb t.1, M.triangleBase t.1 + orientSlot M.clockwise t.2) :
      Fin D.numCrossings × Fin 4) = M.localSlot (ReidemeisterThreeData.modelSlot t) := fun t =>
    inl_injective (M.cornerPlace_eq t)
  have hP' : ∀ t, ((M.slidCornerEmb (slide t).1,
      M.slidBase (slide t).1 + orientSlot M.clockwise (slide t).2) :
        Fin D'.numCrossings × Fin 4) =
      slidSlot M.numCrossings_eq M.three_le M.s M.t M.u
        (M.cornerEmb t.1, M.triangleBase t.1 + orientSlot M.clockwise t.2) := fun t => by
    refine (inl_injective (M.isTriangleMove.slide.map_corner t).symm).trans ?_
    exact (M.slidSlot_eq _).symm
  obtain ⟨-, hA, -, -, -, -, hB, -, -, hC, -, -⟩ := M.localSlot_eq
  let f : Fin 3 → Fin D.numCrossings × Fin 4 := fun j =>
    (M.cornerEmb j, M.triangleBase j + orientSlot M.clockwise 1)
  have hf : [f 0, f 1, f 2] = (ReidemeisterMove.three M).oldSides := by
    show [f 0, f 1, f 2] = [(M.crossingA, M.s), _, _]
    rw [show f 0 = _ from hP (0, 1), show f 1 = _ from hP (1, 1), show f 2 = _ from hP (2, 1),
      ← hA, ← hB, ← hC]
    rfl
  have hlist : ∀ x, x ∈ (ReidemeisterMove.three M).oldSides ↔ ∃ j, x = f j := fun x =>
    hf ▸ mem_three f x
  let f' : Fin 3 → Fin D'.numCrossings × Fin 4 := fun j =>
    (M.slidCornerEmb (slide (j, 1)).1,
      M.slidBase (slide (j, 1)).1 + orientSlot M.clockwise (slide (j, 1)).2)
  have hlist' : ∀ y, y ∈ (ReidemeisterMove.three M).newSides ↔ ∃ j, y = f' j := fun y => by
    have e : (ReidemeisterMove.three M).newSides =
        ((ReidemeisterMove.three M).oldSides).map
          (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u) := rfl
    rw [e, ← hf, show f' = fun j => slidSlot M.numCrossings_eq M.three_le M.s M.t M.u (f j) from
      funext fun j => hP' (j, 1)]
    exact mem_three (fun j => slidSlot M.numCrossings_eq M.three_le M.s M.t M.u (f j)) y
  refine h.exists_triangle_of_agrees h' hdisc hout hT hsame hbig (q₁ := 1) M.isTriangleMove
    (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ hagree (by decide) (by decide)
    (fun j => hsides _ ((hlist _).2 ⟨j, rfl⟩)) (fun j => hsides' _ ((hlist' _).2 ⟨j, rfl⟩))
    (fun x hx hin => ?_) (fun y hy hin => ?_) hU hV hV' hesc hesc' hruns horder hstat
    (fun x => ⟨_, M.slidPoint_inl x, rfl⟩) fun _ => rfl
  · intro j
    have := M.isPositive_eq (M.cornerEmb j)
    exact this
  · exact fun x => mem_three_finset M.corner x
  · intro y
    refine (mem_three_finset (fun j => M.samePlace (M.corner j)) y).trans ?_
    refine (Equiv.swap (0 : Fin 3) 1).exists_congr fun j => ?_
    have e : M.slidCornerEmb (Equiv.swap 0 1 j) = M.samePlace (M.corner j) := by
      rw [slidCornerEmb_eq, Equiv.swap_apply_self]
    exact ⟨fun h => e.trans h, fun h => e.symm.trans h⟩
  · rcases hold x hx (hE x hin) with e | e <;> obtain ⟨j, hj⟩ := (hlist _).1 e
    exacts [⟨j, .inl hj⟩, ⟨j, .inr hj⟩]
  · rcases hnew y hy (hE' y hin) with e | e <;> obtain ⟨j, hj⟩ := (hlist' _).1 e
    exacts [⟨j, .inl hj⟩, ⟨j, .inr hj⟩]

open scoped Classical in
/-- **A third move in the second configuration drawn over the disc.** The cuts differ there by
the slide of the switched triangle, and points follow them along it. -/
theorem exists_triangle_mirrorThree {M : ReidemeisterThreeData D.mirror D'.mirror}
    (hm : (ReidemeisterMove.mirrorThree M).IsDrawnOver V V' U)
    {φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
    (hφ : ∀ x, ∃ y, φ (inl x) = inl y ∧ M.mirrorPlaceEquiv (inl x) = inl y)
    (hφfree : ∀ q, φ (inr q) = inr (Fin.cast M.numFreeCircles_eq q)) :
    HasTriangle c c' hT hsame (!M.clockwise) M.mirrorCornerEmb M.mirrorBase M.mirrorSlidCornerEmb
      M.mirrorSlidBase M.samePlace φ := by
  obtain ⟨hagree, hsides, hsides', hold, hnew⟩ := hm
  obtain ⟨-, hA, -, -, -, -, hB, -, -, hC, -, -⟩ := M.localSlot_eq
  have hP : ∀ j, ((M.mirrorCornerEmb j, M.mirrorBase j + orientSlot (!M.clockwise) 0) :
      Fin D.numCrossings × Fin 4) =
      D.rotateSlots (mirrorShift D)
        (M.localSlot (ReidemeisterThreeData.modelSlot (Equiv.swap 0 1 j, 1))) := fun j =>
    inl_injective ((M.mirror_cornerPlace (j, 0)).trans
      (congrArg (mirrorPlace D) (M.cornerPlace_eq _)))
  have hP' : ∀ j, ((M.mirrorSlidCornerEmb (slide (j, 0)).1,
      M.mirrorSlidBase (slide (j, 0)).1 + orientSlot (!M.clockwise) (slide (j, 0)).2) :
        Fin D'.numCrossings × Fin 4) =
      D'.rotateSlots (mirrorShift D') (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u
        (M.localSlot (ReidemeisterThreeData.modelSlot (Equiv.swap 0 1 j, 1)))) := fun j => by
    refine inl_injective ((M.mirror_slidCornerPlace _).trans ?_)
    rw [← UnorientedVirtualTangleDiagram.Triangle.slide_reverse,
      ← M.isTriangleMove.slide.map_corner, M.cornerPlace_eq]
    exact congrArg (fun x => (inl (D'.rotateSlots (mirrorShift D') x) : (ofLinkDiagram D').Place))
      (M.slidSlot_eq _).symm
  let f : Fin 3 → Fin D.numCrossings × Fin 4 := fun j =>
    (M.mirrorCornerEmb j, M.mirrorBase j + orientSlot (!M.clockwise) 0)
  have hf : [f 1, f 0, f 2] = (ReidemeisterMove.mirrorThree M).oldSides := by
    rw [show f 1 = _ from hP 1, show f 0 = _ from hP 0, show f 2 = _ from hP 2]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)) <;>
      refine congrArg (D.rotateSlots (mirrorShift D)) ?_
    exacts [hA, hB, hC]
  have hswap : ∀ {α : Type} (u : Fin 3 → α) (x : α),
      x ∈ [u 1, u 0, u 2] ↔ ∃ j, x = u j := fun u x =>
    (mem_three (u ∘ Equiv.swap 0 1) x).trans
      ((Equiv.swap (0 : Fin 3) 1).exists_congr fun _ => Iff.rfl)
  have hlist : ∀ x, x ∈ (ReidemeisterMove.mirrorThree M).oldSides ↔ ∃ j, x = f j := fun x =>
    hf ▸ hswap f x
  let f' : Fin 3 → Fin D'.numCrossings × Fin 4 := fun j =>
    (M.mirrorSlidCornerEmb (slide (j, 0)).1,
      M.mirrorSlidBase (slide (j, 0)).1 + orientSlot (!M.clockwise) (slide (j, 0)).2)
  have hf' : [f' 1, f' 0, f' 2] = (ReidemeisterMove.mirrorThree M).newSides := by
    rw [show f' 1 = _ from hP' 1, show f' 0 = _ from hP' 0, show f' 2 = _ from hP' 2]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)) <;>
      refine congrArg (fun x => D'.rotateSlots (mirrorShift D')
        (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u x)) ?_
    exacts [hA, hB, hC]
  have hlist' : ∀ y, y ∈ (ReidemeisterMove.mirrorThree M).newSides ↔ ∃ j, y = f' j := fun y =>
    hf' ▸ hswap f' y
  have hsign : ∀ j, D'.isPositive (M.mirrorSlidCornerEmb j) = D.isPositive (M.mirrorCornerEmb j) :=
    fun j => Bool.not_inj (M.isPositive_eq (M.mirrorCornerEmb j))
  refine h.exists_triangle_of_agrees h' hdisc hout hT hsame hbig (q₁ := 0) M.isTriangleMove_mirror
    (fun _ => rfl) ?_ hsign ?_ ?_ hagree (by decide) (by decide)
    (fun j => hsides _ ((hlist _).2 ⟨j, rfl⟩)) (fun j => hsides' _ ((hlist' _).2 ⟨j, rfl⟩))
    (fun x hx hin => ?_) (fun y hy hin => ?_) hU hV hV' hesc hesc' hruns horder hstat hφ hφfree
  · intro j
    show M.slidBase _ + mirrorShift D' (M.mirrorSlidCornerEmb j) =
      M.triangleBase _ + mirrorShift D (M.mirrorCornerEmb j) + 2
    simp only [mirrorShift, hsign]
    exact add_right_comm _ _ _
  · intro x
    refine (mem_three_finset (fun j => (M.corner j : Fin D.numCrossings)) x).trans ?_
    refine (Equiv.swap (0 : Fin 3) 1).exists_congr fun j => ?_
    have e : M.mirrorCornerEmb (Equiv.swap 0 1 j) = M.corner j :=
      congrArg M.corner (Equiv.swap_apply_self 0 1 j)
    exact ⟨fun h => e.trans h, fun h => e.symm.trans h⟩
  · intro y
    refine (mem_three_finset (fun j => (M.samePlace (M.corner j) : Fin D'.numCrossings)) y).trans
      (exists_congr fun j => ?_)
    have e : M.mirrorSlidCornerEmb j = M.samePlace (M.corner j) :=
      (slidCornerEmb_eq M (Equiv.swap 0 1 j)).trans
        (congrArg (fun i => M.samePlace (M.corner i)) (Equiv.swap_apply_self 0 1 j))
    exact ⟨fun h => e.trans h, fun h => e.symm.trans h⟩
  · rcases hold x hx (hE x hin) with e | e <;> obtain ⟨j, hj⟩ := (hlist _).1 e
    exacts [⟨j, .inl hj⟩, ⟨j, .inr hj⟩]
  · rcases hnew y hy (hE' y hin) with e | e <;> obtain ⟨j, hj⟩ := (hlist' _).1 e
    exacts [⟨j, .inl hj⟩, ⟨j, .inr hj⟩]

end instances

end LinkDiagram.Drawing.IsCutBy

end Canon

end
