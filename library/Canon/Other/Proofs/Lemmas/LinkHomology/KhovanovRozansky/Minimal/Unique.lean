import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Prescribed
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.SaddleSides

/-!
# A step determines its least replacement

Two least replacements made by the same step differ only by renaming marks. For a saddle the
renaming is read from a side on which the free circles of the other side have different places:
after the band, except when it joins two circles into one.

## Main results

* `DiagramMatching.IsLeast.nonempty_renamed_saddle`;
* `DiagramMatching.IsLeast.nonempty_renamed`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

/-- An arc from a mark to itself is a loop on a circle. -/
lemma LinkMarking.exists_toMark_eq_inr_of_loop {D : LinkDiagram} {μ : LinkMarking D}
    {j : Fin μ.arcs.length} {m : μ.InternalMark} (h : μ.arcs.get j = (X m, X m)) :
    ∃ g, μ.toMark m = .inr g := by
  obtain ⟨l, hl, e⟩ := μ.mem_arcs.1 (List.get_mem μ.arcs j)
  rw [h] at e
  rcases l with ⟨x, k⟩ | ⟨g, k⟩
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have e₃ : (k : ℕ) = k - 1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inl.inj
      ((X_injective e₁).symm.trans (X_injective e₂)))).2)
    have : (k : ℕ) ≠ 0 := hl
    omega
  · obtain rfl : m = .inr ⟨g, k⟩ := X_injective (congrArg Prod.snd e)
    exact ⟨g, rfl⟩

namespace DiagramMatching

/-- Where both arcs inside the first diagram are on circles, a mark matched with one on a circle
is on a circle. -/
lemma IsArcSide.exists_toMark_eq_inr {D D' : LinkDiagram} {L : DiagramMatching D D'}
    {i i' : Fin D.numFreeCircles} (S : L.IsArcSide (.inr i) (.inr i'))
    {w w' : (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles}
    (S' : L.symm.IsArcSide w w') {m : L.marking.InternalMark} {m' : L.marking'.InternalMark}
    (hm : m' ∈ L.marks m) {f : Fin D'.numFreeCircles} (hf : L.marking'.toMark m' = .inr f) :
    ∃ g, L.marking.toMark m = .inr g := by
  by_cases hb : L.IsBoundary m
  · obtain ⟨l, hl, hne⟩ := S.isBoundary_iff_exists_ne.1 hb
    have h : 1 < Nat.card {x // L.marking.toMark x = L.marking.toMark m} :=
      Finite.one_lt_card_iff_nontrivial.2
        ⟨⟨l, hl⟩, ⟨m, rfl⟩, fun e => hne (congrArg Subtype.val e)⟩
    rw [S.card_toMark] at h
    obtain ⟨⟨⟨b, q⟩, hp⟩⟩ : Nonempty {p : Bool × Bool //
        pointMark D (cond p.1 (.inr i) (.inr i')) = L.marking.toMark m} :=
      (Nat.card_pos_iff.1 (by omega)).1
    cases b
    exacts [⟨i', hp.symm⟩, ⟨i, hp.symm⟩]
  · have hb' : ¬L.symm.IsBoundary m' := fun h => hb ((L.isBoundary_iff hm).1 h)
    rcases m' with ⟨⟨y | k, hy⟩, k'⟩ | ⟨g, k⟩
    · exact absurd hf Sum.inl_ne_inr
    · exact k.elim0
    obtain ⟨j', hj'⟩ := L.marking'.exists_get_eq_arcOfMark (m := .inr ⟨g, k⟩) trivial
    have hn : L.marking'.neighbour (.inr ⟨g, k⟩) = .inr ⟨g, k⟩ := by
      by_contra hne
      exact hb' (S'.isBoundary_of_arc hj' (Ne.symm hne)).1
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1
      fun h : L.arcs.symm j' = none => S'.ne_of_inner hj' h hn.symm
    obtain ⟨x, x', y, y', hx, hy, e, e'⟩ := L.arc_eq j j' ((PEquiv.eq_some_iff _).1 hj)
    obtain rfl : y' = .inr ⟨g, k⟩ := X_injective (congrArg Prod.snd (e'.symm.trans hj'))
    obtain rfl : x' = L.marking'.neighbour (.inr ⟨g, k⟩) :=
      X_injective (congrArg Prod.fst (e'.symm.trans hj'))
    obtain rfl := PEquiv.inj L.marks hy hm
    obtain rfl := PEquiv.inj L.marks hy (hn ▸ hx)
    exact LinkMarking.exists_toMark_eq_inr_of_loop e

variable {D : LinkDiagram} {b : D.SaddleBand} {L M : DiagramMatching D (D.saddle b)}

/-- The two sides of a least replacement of a saddle. -/
lemma IsSaddle.isArcSide (h : IsSaddle b L) (hL : L.IsLeast) :
    L.IsArcSide b.ends.1 b.ends.2 ∧ L.symm.IsArcSide b.newEnds.1 b.newEnds.2 := by
  obtain ⟨⟨h₁, -, h₃, h₄, h₅, h₆, -, -, h₉, h₁₀⟩, hz, hz'⟩ := h
  refine ⟨⟨hL, fun c hc => ?_, fun m hm => ?_, h₃, h₉, hz⟩,
    ⟨hL.symm, fun c hc => ?_, fun m hm => ?_, h₄, h₁₀, hz'⟩⟩
  · have := (h₁ c c).2 ⟨Finset.notMem_empty c, rfl⟩
    rw [hc] at this
    cases this
  · obtain ⟨z, h, -⟩ := (h₅ m).1 hm
    cases h
  · have : L.crossings.symm c = some c :=
      (PEquiv.eq_some_iff _).2 ((h₁ c c).2 ⟨Finset.notMem_empty (α := Fin D.numCrossings) c, rfl⟩)
    rw [show L.crossings.symm c = none from hc] at this
    cases this
  · obtain ⟨z, h, -⟩ := (h₆ m).1 hm
    cases h

/-- Least replacements with two arcs inside on each side are renamings of each other if different
circles go to different places. -/
lemma nonempty_renamed_of_isArcSide {D' : LinkDiagram} {L M : DiagramMatching D D'}
    (hcr : M.crossings = L.crossings) {z z'} {w w'} (S : L.IsArcSide z z') (T : M.IsArcSide z z')
    (S' : L.symm.IsArcSide w w') (T' : M.symm.IsArcSide w w')
    {point : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles → Prop}
    (hL : ∀ i m m', L.marking.MarkLiesOn m (.inr i) → m' ∈ L.marks m →
      ∃ z, point i z ∧ L.marking'.MarkLiesOn m' z)
    (hM : ∀ i m m', M.marking.MarkLiesOn m (.inr i) → m' ∈ M.marks m →
      ∃ z, point i z ∧ M.marking'.MarkLiesOn m' z)
    (hinj : ∀ f g z w, point f z → point g w → pointMark D' z = pointMark D' w → f = g) :
    Nonempty (L.Renamed M) := by
  obtain ⟨R, hR, harc⟩ := S'.exists_relabelling T'
  let C : L.RightComparison M :=
    ⟨R, hR, hcr, fun m => iff_of_false (T'.marks_ne_none _) (S'.marks_ne_none m), harc⟩
  obtain ⟨σ, hσ⟩ := C.exists_carries (fun m hm => absurd hm (S.marks_ne_none m))
    (fun x hx => absurd hx (T.marks_ne_none x)) (fun m _ hm => absurd hm (S.marks_ne_none m))
    (fun x _ hx => absurd hx (T.marks_ne_none x))
  exact hσ.nonempty_renamed_of_point (fun c _ hc => absurd hc (S.crossings_ne_none c))
    (fun j hj => hσ.arc_mem_of_card_le S.crossings_ne_none S.marks_ne_none S.card_eq.le
      (S.card_eq.trans T.card_eq.symm) hj)
    (S.card_eq.trans T.card_eq.symm) (fun m _ _ => S.marks_ne_none m) hL hM hinj

/-- Least replacements of one saddle are renamings of each other. -/
theorem IsLeast.nonempty_renamed_saddle (hL : L.IsLeast) (hM : M.IsLeast) (h : IsSaddle b L)
    (h' : IsSaddle b M) : Nonempty (L.Renamed M) := by
  obtain ⟨S, S'⟩ := h.isArcSide hL
  obtain ⟨T, T'⟩ := h'.isArcSide hM
  have hcr : M.crossings = L.crossings :=
    PEquiv.ext fun c => Option.ext fun c' => (h'.1.1 c c').trans (h.1.1 c c').symm
  by_cases hb : ∀ f g z w,
      (z = b.point (.inr f) ∨ b.ends.1 = .inr f ∧ z = b.newEnds.2) →
      (w = b.point (.inr g) ∨ b.ends.1 = .inr g ∧ w = b.newEnds.2) →
      pointMark (D.saddle b) z = pointMark (D.saddle b) w → f = g
  · exact nonempty_renamed_of_isArcSide hcr S T S' T' h.1.2.1 h'.1.2.1 hb
  cases b with
  | betweenEdges x u hx hu ne hface =>
    refine absurd (fun f g z w hz hw e => ?_) hb
    obtain rfl := hz.resolve_right fun h => Sum.inl_ne_inr h.1
    obtain rfl := hw.resolve_right fun h => Sum.inl_ne_inr h.1
    exact Sum.inr.inj e
  | edgeCircle x i =>
    refine absurd (fun f g z w hz hw e => ?_) hb
    obtain rfl := hz.resolve_right fun h => Sum.inl_ne_inr h.1
    obtain rfl := hw.resolve_right fun h => Sum.inl_ne_inr h.1
    simp only [LinkDiagram.SaddleBand.point, Sum.elim_inr] at e
    split_ifs at e with hf hg hg
    · exact hf.trans hg.symm
    · exact absurd e (owner_inl_ne_inr (D := D.saddle _) _ _)
    · exact absurd e.symm (owner_inl_ne_inr (D := D.saddle _) _ _)
    · exact congrArg Subtype.val ((skipEquiv i).injective (Sum.inr.inj e))
  | onEdge x =>
    refine absurd (fun f g z w hz hw e => ?_) hb
    obtain rfl := hz.resolve_right fun h => Sum.inl_ne_inr h.1
    obtain rfl := hw.resolve_right fun h => Sum.inl_ne_inr h.1
    exact Fin.castSucc_injective _ (Sum.inr.inj e)
  | onCircle i =>
    refine absurd (fun f g z w hz hw e => ?_) hb
    rcases hz with rfl | ⟨hf, rfl⟩ <;> rcases hw with rfl | ⟨hg, rfl⟩
    · exact Fin.castSucc_injective _ (Sum.inr.inj e)
    · exact absurd (Sum.inr.inj e) (Fin.castSucc_lt_last f).ne
    · exact absurd (Sum.inr.inj e).symm (Fin.castSucc_lt_last g).ne
    · exact (Sum.inr.inj hf).symm.trans (Sum.inr.inj hg)
  | betweenCircles i j ne =>
    let B : D.SaddleBand := .betweenCircles i j ne
    let back : Fin (D.saddle B).numFreeCircles →
        (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles → Prop :=
      fun k z => ∃ g, z = .inr g ∧ B.point (.inr g) = .inr k
    have key : ∀ {N : DiagramMatching D (D.saddle B)}, IsSaddle B N →
        N.IsArcSide (.inr i) (.inr j) → N.symm.IsArcSide B.newEnds.1 B.newEnds.2 →
        ∀ k m' m, N.marking'.MarkLiesOn m' (.inr k) → m ∈ N.marks.symm m' →
          ∃ z, back k z ∧ N.marking.MarkLiesOn m z := by
      intro N hN U U' k m' m hm' hm
      rw [LinkMarking.markLiesOn_iff] at hm'
      obtain ⟨g, hg⟩ :=
        U.exists_toMark_eq_inr U' ((PEquiv.mem_iff_mem N.marks).1 hm) hm'
      have hg' : N.marking.MarkLiesOn m (.inr g) := (N.marking.markLiesOn_iff _ _).2 hg
      obtain ⟨z, hz, hz'⟩ := hN.1.2.1 g m m' hg' ((PEquiv.mem_iff_mem N.marks).1 hm)
      refine ⟨.inr g, ⟨g, rfl, ?_⟩, hg'⟩
      rw [LinkMarking.markLiesOn_iff, hm'] at hz'
      obtain rfl : z = B.point (.inr g) := by
        rcases hz with hz | ⟨hi, hz⟩
        · exact hz
        · obtain rfl : i = g := Sum.inr.inj hi
          refine hz.trans (congrArg Sum.inr ?_)
          simp only [ne, ↓reduceDIte]
          rfl
      exact congrArg Sum.inr (Sum.inr.inj hz'.symm)
    obtain ⟨Q⟩ := nonempty_renamed_of_isArcSide (L := L.symm) (M := M.symm)
      (congrArg PEquiv.symm hcr) S' T' S T (point := back) (key h S S') (key h' T T')
      fun f g z w ⟨u, hz, hu⟩ ⟨v, hw, hv⟩ e => by
        subst hz hw
        obtain rfl : u = v := Sum.inr.inj e
        exact Sum.inr.inj (hu.symm.trans hv)
    exact ⟨Q.symm⟩

variable {D' : LinkDiagram} in
/-- A step determines its least replacement up to renaming marks. -/
theorem IsLeast.nonempty_renamed {L M : DiagramMatching D D'} (hL : L.IsLeast) (hM : M.IsLeast)
    {step : MovieStep D D'} (h : L.IsMadeBy step) (h' : M.IsMadeBy step) :
    Nonempty (L.Renamed M) := by
  cases step with
  | relabel e => exact hL.nonempty_renamed_relabel hM h h'
  | move m => exact hL.nonempty_renamed_move hM h h'
  | unmove m => exact (hL.symm.nonempty_renamed_move hM.symm h h').map Renamed.symm
  | birth => exact hL.nonempty_renamed_birth hM h h'
  | death => exact (hL.symm.nonempty_renamed_birth hM.symm h h').map Renamed.symm
  | saddle => exact hL.nonempty_renamed_saddle hM h h'

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
