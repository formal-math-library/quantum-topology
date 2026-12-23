import Canon.Other.Proofs.Lemmas.Knot.SaddleComponents
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.EdgeSpot

/-!
# Saddles of a movie have stable values

A saddle swept out has a column over whose disc both sides are arcs without crossings. The two
sides differ at the arcs through the ends of the band, since a saddle changes the number of
components, so discs of degree minus one join them. The points that the formal map links are
read at the rim of the disc or outside it, so the formal map is the map of the cuts by those
discs, and that is a stable value.

## Main results

* `Link.IsFilling.exists_saddle_ends`: two crossingless fillings of one rim that differ by the
  arcs through a changed part;
* `Link.IsFilling.exists_changed_ends`: the changed ends are those of two arcs, through the parts;
* `LinkDiagram.SaddleBand.exists_circleSet_eq`: a free circle away from the band stays;
* `LinkCobordism.IsSaddlePiece.exists_readOutside`,
  `LinkCobordism.IsSaddlePiece.isStableValue_saddle`.
-/

noncomputable section

open Set Function Sum

namespace Canon

open CategoryTheory BarNatan UnorientedVirtualTangleDiagram VirtualTangleDiagram LinkHomology

namespace UnorientedVirtualTangleDiagram

/-- Codes without crossings and circles that join their ends alike are one code. -/
theorem eq_of_arc_eq {n : ℕ} {P Q : UnorientedVirtualTangleDiagram n}
    [IsEmpty (Fin P.numCrossings)] [IsEmpty (Fin Q.numCrossings)]
    [IsEmpty (Fin P.numFreeCircles)] [IsEmpty (Fin Q.numFreeCircles)]
    (hP : P.IsPlanar) (hQ : Q.IsPlanar)
    (h : ∀ o, (stateSmoothing hP ∅).arc o = (stateSmoothing hQ ∅).arc o) : P = Q := by
  have key : ∀ {P : UnorientedVirtualTangleDiagram n} [IsEmpty (Fin P.numCrossings)]
      (hP : P.IsPlanar) o, P.edge (inr o) = inr ((stateSmoothing hP ∅).arc o) := by
    intro P _ hP o
    rcases hb : P.edge (inr o) with x | b
    · exact isEmptyElim x.1
    rcases (stateSetoid_inr_inr_iff hP (B := ∅)).1
        (.rel _ _ (.inl hb) : P.stateSetoid ∅ (inr o) (inr b)) with hbo | hbo
    · exact absurd (hbo ▸ hb) (P.edge_ne _)
    · rw [hbo]
  have hp := key hP
  have hq := key hQ
  obtain ⟨nc, nf, e, _, _⟩ := P
  obtain ⟨nc', nf', e', _, _⟩ := Q
  obtain rfl : nc = 0 := by
    by_contra hne
    exact isEmptyElim (α := Fin nc) ⟨0, Nat.pos_of_ne_zero hne⟩
  obtain rfl : nc' = 0 := by
    by_contra hne
    exact isEmptyElim (α := Fin nc') ⟨0, Nat.pos_of_ne_zero hne⟩
  obtain rfl : nf = 0 := by
    by_contra hne
    exact isEmptyElim (α := Fin nf) ⟨0, Nat.pos_of_ne_zero hne⟩
  obtain rfl : nf' = 0 := by
    by_contra hne
    exact isEmptyElim (α := Fin nf') ⟨0, Nat.pos_of_ne_zero hne⟩
  obtain rfl : e = e' := Equiv.ext fun x => by
    rcases x with x | o
    · exact x.1.elim0
    · exact (hp o).trans ((congrArg inr (h o)).trans (hq o).symm)
  rfl

end UnorientedVirtualTangleDiagram

namespace BarNatan.Cut

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram}

/-- A diagram cut into pieces has as many components as the filling. -/
private theorem numComponents_eq_fill (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)) :
    D.numComponents = numClassesUnder (A.fill c.pieces).edge
        (Sum.map (fun x => (x.1, x.2 + 2)) id) +
      Nat.card (A.FillFree c.pieces ⊕ A.EdgeLoop c.pieces) := by
  have hcard : Nat.card (A.FillFree c.pieces ⊕ A.EdgeLoop c.pieces) = D.numFreeCircles :=
    (Nat.card_congr c.circle).trans (Nat.card_fin _)
  refine congrArg₂ (· + ·) (numClassesUnder_congr
    ((renumberPlace (D' := (VirtualTangleDiagram.ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
      c.renumber).trans (Equiv.sumEmpty _ _)) (fun x => ?_) fun x => ?_).symm hcard.symm
  · rw [Equiv.trans_apply, c.isRenumbering x, Equiv.trans_apply]
    rcases renumberPlace c.renumber x with y | o
    · rfl
    · exact o.elim0
  · rcases x with ⟨x, j⟩ | o
    · rfl
    · exact o.elim0

/-- Diagrams cut along one arc diagram into the same codes have as many components. -/
theorem numComponents_eq_of_pieces_eq (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
    (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D'))
    (h : ∀ i, (T i).toUnorientedVirtualTangleDiagram = (T' i).toUnorientedVirtualTangleDiagram) :
    D.numComponents = D'.numComponents := by
  have h₁ := numComponents_eq_fill c
  have h₂ := numComponents_eq_fill c'
  revert h₁ h₂
  unfold pieces
  rw [funext h]
  exact fun h₁ h₂ => h₁.trans h₂.symm

end BarNatan.Cut

/-- An involution that changes a pairing somewhere, but only at the ends of two pairs, changes it
at both. -/
private theorem changed_of_subset {α : Type*} {M M' : Equiv.Perm α} (hM : ∀ x, M (M x) = x)
    (hM' : ∀ x, M' (M' x) = x) (hne : ∀ x, M' x ≠ x) {a b : α}
    (hsub : ∀ x, M' x ≠ M x → x = a ∨ x = M a ∨ x = b ∨ x = M b)
    (hex : ∃ x, M' x ≠ M x) : M' a ≠ M a := by
  intro ha
  have hMa : M' (M a) = M (M a) := by rw [hM]; nth_rewrite 1 [← ha]; exact hM' a
  have honly : ∀ x, M' x ≠ M x → x = b ∨ x = M b := fun x hx => by
    rcases hsub x hx with rfl | rfl | h | h
    exacts [absurd ha hx, absurd hMa hx, .inl h, .inr h]
  obtain ⟨x, hx⟩ := hex
  have hx' : M' (M' x) ≠ M (M' x) := fun e => hx (by
    rw [hM'] at e
    exact (hM (M' x)).symm.trans (congrArg M e.symm))
  rcases honly x hx with rfl | rfl <;> rcases honly _ hx' with e | e
  exacts [hne _ e, hx e, hx (e.trans (hM _).symm), hne _ e]

/-- Two pairings that differ, only at the ends of two pairs of either, are as before and after a
saddle, and each of the pairs of the one shares an end with each of the other. -/
private theorem exists_saddle_of_subset {α : Type*} {M M' : Equiv.Perm α}
    (hM : ∀ x, M (M x) = x) (hM' : ∀ x, M' (M' x) = x) (hne : ∀ x, M x ≠ x)
    (hne' : ∀ x, M' x ≠ x) {a b a' b' : α}
    (hsub : ∀ x, M' x ≠ M x → x = a ∨ x = M a ∨ x = b ∨ x = M b)
    (hsub' : ∀ x, M' x ≠ M x → x = a' ∨ x = M' a' ∨ x = b' ∨ x = M' b')
    (hex : ∃ x, M' x ≠ M x) :
    (∃ j₀, j₀ ≠ a ∧ j₀ ≠ M a ∧ M' a = j₀ ∧
        ∀ x, x ≠ a → x ≠ M a → x ≠ j₀ → x ≠ M j₀ → M' x = M x) ∧
      ∀ u ∈ ({a, b} : Set α), ∀ v ∈ ({a', b'} : Set α),
        ∃ o, (o = u ∨ o = M u) ∧ (o = v ∨ o = M' v) := by
  have hswap : ∀ {a b : α}, (∀ x, M' x ≠ M x → x = a ∨ x = M a ∨ x = b ∨ x = M b) →
      ∀ x, M' x ≠ M x → x = b ∨ x = M b ∨ x = a ∨ x = M a := fun h x hx => by
    rcases h x hx with e | e | e | e
    exacts [.inr (.inr (.inl e)), .inr (.inr (.inr e)), .inl e, .inr (.inl e)]
  have hclosed : ∀ x, M' x ≠ M x → M' (M' x) ≠ M (M' x) := fun x hx e => hx (by
    rw [hM'] at e
    exact (hM (M' x)).symm.trans (congrArg M e.symm))
  have ha := changed_of_subset hM hM' hne' hsub hex
  refine ⟨⟨M' a, hne' a, ha, rfl, fun x h₁ h₂ h₃ h₄ => by_contra fun hx => ?_⟩, ?_⟩
  · have hj : M' a = b ∨ M' a = M b := by
      rcases hsub _ (hclosed a ha) with e | e | e | e
      exacts [absurd e (hne' a), absurd e ha, .inl e, .inr e]
    rcases hsub x hx with e | e | e | e
    · exact h₁ e
    · exact h₂ e
    · rcases hj with e' | e'
      exacts [h₃ (e.trans e'.symm), h₄ (by rw [e', hM]; exact e)]
    · rcases hj with e' | e'
      exacts [h₄ (by rw [e']; exact e), h₃ (e.trans e'.symm)]
  have hflip : ∀ {a b : α}, (∀ x, M' x ≠ M x → x = a ∨ x = M' a ∨ x = b ∨ x = M' b) →
      ∀ x, M x ≠ M' x → x = a ∨ x = M' a ∨ x = b ∨ x = M' b := fun h x hx => h x hx.symm
  obtain ⟨x₀, hx₀⟩ := hex
  have hv : ∀ v ∈ ({a', b'} : Set α), M' v ≠ M v := by
    rintro v (rfl | rfl)
    · exact (changed_of_subset hM' hM hne (hflip hsub') ⟨x₀, hx₀.symm⟩).symm
    · refine (changed_of_subset (b := a') hM' hM hne (fun x hx => ?_) ⟨x₀, hx₀.symm⟩).symm
      rcases hflip hsub' x hx with e | e | e | e
      exacts [.inr (.inr (.inl e)), .inr (.inr (.inr e)), .inl e, .inr (.inl e)]
  intro u hu v hv'
  obtain ⟨w, hw, hsub₂⟩ : ∃ w, M' w ≠ M w ∧
      ∀ x, M' x ≠ M x → x = u ∨ x = M u ∨ x = w ∨ x = M w := by
    rcases hu with rfl | rfl
    · exact ⟨b, changed_of_subset hM hM' hne' (hswap hsub) ⟨x₀, hx₀⟩, hsub⟩
    · exact ⟨a, ha, hswap hsub⟩
  have hv₁ := hv v hv'
  rcases hsub₂ v hv₁ with e | e | e | e
  · exact ⟨v, .inl e, .inl rfl⟩
  · exact ⟨v, .inr e, .inl rfl⟩
  all_goals
    rcases hsub₂ _ (hclosed v hv₁) with e' | e' | e' | e'
  · exact ⟨M' v, .inl e', .inr rfl⟩
  · exact ⟨M' v, .inr e', .inr rfl⟩
  · exact absurd (e'.trans e.symm) (hne' v)
  · exact absurd (e'.trans (congrArg M e.symm)) hv₁
  · exact ⟨M' v, .inl e', .inr rfl⟩
  · exact ⟨M' v, .inr e', .inr rfl⟩
  · exact absurd (by rw [e', e, hM]) hv₁
  · exact absurd (e'.trans e.symm) (hne' v)

namespace Link.IsFilling

variable {L L' : Link} {c : ℝ × ℝ} {r r₀ : ℝ} {m : ℕ} {e : Fin m → PictureEnd}
  {T T' : VirtualTangleDiagram m} {point : Fin T.numCrossings → ℝ × ℝ}
  {point' : Fin T'.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
  {ends' : Fin T'.numCrossings → Fin 4 → PictureEnd}
  {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {circle' : Fin T'.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T.numFreeCircles)]
  [IsEmpty (Fin T'.numCrossings)] [IsEmpty (Fin T'.numFreeCircles)]

/-- Two links that agree off a smaller disc join the ends alike except in the parts through
given points that cover all the link over the smaller disc. -/
private theorem exists_ends_of_cover (h : L.IsFilling (.disc c r) e T point ends circle)
    (h' : L'.IsFilling (.disc c r) e T' point' ends' circle')
    (hne : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L.radialSpeed c i s ≠ 0)
    (hne' : ∀ i s, ((L'.shadow i s).1 - c.1) ^ 2 + ((L'.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L'.radialSpeed c i s ≠ 0)
    (hT : T.IsPlanar) (hT' : T'.IsPlanar) (hr₀ : 0 ≤ r₀) (hr : r₀ ≤ r)
    (hsame : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ openRoundDisc c r₀ →
      x ∈ L.image → x ∈ L'.image)
    {P Q : Fin L.numComponents × ℝ} (hP : L.shadow P.1 P.2 ∈ roundDisc c r₀)
    (hQ : L.shadow Q.1 Q.2 ∈ roundDisc c r₀)
    (hcover : L.overDisc c r₀ ⊆ connectedComponentIn (L.overDisc c r₀) (L.curve P.1 P.2) ∪
      connectedComponentIn (L.overDisc c r₀) (L.curve Q.1 Q.2)) :
    ∃ a b, (∀ o, o = a ∨ o = (stateSmoothing hT ∅).arc a →
        (e o).1 ∈ connectedComponentIn (L.overDisc c r) (L.curve P.1 P.2)) ∧
      (∀ o, o = b ∨ o = (stateSmoothing hT ∅).arc b →
        (e o).1 ∈ connectedComponentIn (L.overDisc c r) (L.curve Q.1 Q.2)) ∧
      ∀ o, (stateSmoothing hT' ∅).arc o ≠ (stateSmoothing hT ∅).arc o →
        o = a ∨ o = (stateSmoothing hT ∅).arc a ∨ o = b ∨ o = (stateSmoothing hT ∅).arc b := by
  have hmono : roundDisc c r₀ ⊆ roundDisc c r := fun _ hx =>
    le_trans (α := ℝ) hx (pow_le_pow_left₀ hr₀ hr 2)
  have hXsub : L.overDisc c r₀ ⊆ L.overDisc c r := fun x hx => ⟨hx.1, hmono hx.2⟩
  obtain ⟨a, -, -, -, -, ha⟩ := h.exists_entry hne P.1 P.2 (hmono hP)
  obtain ⟨b, -, -, -, -, hb⟩ := h.exists_entry hne Q.1 Q.2 (hmono hQ)
  refine ⟨a, b, fun o ho => ha ▸ (h.connectedComponentIn_iff hne hT a o).2 ho,
    fun o ho => hb ▸ (h.connectedComponentIn_iff hne hT b o).2 ho, fun o ho => ?_⟩
  set C := connectedComponentIn (L.overDisc c r) (e o).1
  have hoX : (e o).1 ∈ L.overDisc c r := by
    obtain ⟨i, s, hs, -⟩ := h.isPiece.isRimList.1 o
    exact ⟨mem_iUnion.2 ⟨i, s, hs⟩, h.isPiece.isRimList.mem_roundDisc o⟩
  have hoC : (e o).1 ∈ C := mem_connectedComponentIn hoX
  obtain ⟨x, hxC, hxd⟩ : ∃ x ∈ C, (x 0, x 1) ∈ roundDisc c r₀ := by
    by_contra! hmiss
    refine ho ?_
    have hsub : C ⊆ L'.overDisc c r := fun x hx =>
      ⟨hsame x (fun hd => hmiss x hx (PlaneDiagram.openRoundDisc_subset c r₀ hd))
        (connectedComponentIn_subset _ _ hx).1, (connectedComponentIn_subset _ _ hx).2⟩
    rcases (h'.connectedComponentIn_iff hne' hT' o _).1
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn hoC hsub
          ((h.connectedComponentIn_iff hne hT o _).2 (.inr rfl))) with e₁ | e₁
    · exact absurd e₁ ((stateSmoothing hT ∅).arc_ne o)
    · exact e₁.symm
  have hx₀ : x ∈ L.overDisc c r₀ := ⟨(connectedComponentIn_subset _ _ hxC).1, hxd⟩
  rcases hcover hx₀ with hx | hx
  · have hxP := connectedComponentIn_mono _ hXsub hx
    rw [← ha] at hxP
    have hCeq : C = connectedComponentIn (L.overDisc c r) (e a).1 :=
      (connectedComponentIn_eq hxC).trans (connectedComponentIn_eq hxP).symm
    exact ((h.connectedComponentIn_iff hne hT a o).1 (hCeq ▸ hoC)).imp id .inl
  · have hxQ := connectedComponentIn_mono _ hXsub hx
    rw [← hb] at hxQ
    have hCeq : C = connectedComponentIn (L.overDisc c r) (e b).1 :=
      (connectedComponentIn_eq hxC).trans (connectedComponentIn_eq hxQ).symm
    exact .inr (.inr ((h.connectedComponentIn_iff hne hT b o).1 (hCeq ▸ hoC)))

/-- Two fillings of one rim without crossings and circles, of links that agree off a smaller disc
covered on either side by two parts, that do not join the ends alike: they differ as the sides
of a saddle, and each part of the one shares an end with each of the other. -/
theorem exists_saddle_ends (h : L.IsFilling (.disc c r) e T point ends circle)
    (h' : L'.IsFilling (.disc c r) e T' point' ends' circle')
    (hne : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L.radialSpeed c i s ≠ 0)
    (hne' : ∀ i s, ((L'.shadow i s).1 - c.1) ^ 2 + ((L'.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L'.radialSpeed c i s ≠ 0)
    (hT : T.IsPlanar) (hT' : T'.IsPlanar) (hr₀ : 0 ≤ r₀) (hr : r₀ ≤ r)
    (hsame : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ openRoundDisc c r₀ →
      (x ∈ L.image ↔ x ∈ L'.image))
    {P Q : Fin L.numComponents × ℝ} (hP : L.shadow P.1 P.2 ∈ roundDisc c r₀)
    (hQ : L.shadow Q.1 Q.2 ∈ roundDisc c r₀)
    (hcover : L.overDisc c r₀ ⊆ connectedComponentIn (L.overDisc c r₀) (L.curve P.1 P.2) ∪
      connectedComponentIn (L.overDisc c r₀) (L.curve Q.1 Q.2))
    {P' Q' : Fin L'.numComponents × ℝ} (hP' : L'.shadow P'.1 P'.2 ∈ roundDisc c r₀)
    (hQ' : L'.shadow Q'.1 Q'.2 ∈ roundDisc c r₀)
    (hcover' : L'.overDisc c r₀ ⊆ connectedComponentIn (L'.overDisc c r₀) (L'.curve P'.1 P'.2) ∪
      connectedComponentIn (L'.overDisc c r₀) (L'.curve Q'.1 Q'.2))
    (hex : ∃ o, (stateSmoothing hT' ∅).arc o ≠ (stateSmoothing hT ∅).arc o) :
    (∃ i₀ j₀, j₀ ≠ i₀ ∧ j₀ ≠ (stateSmoothing hT ∅).arc i₀ ∧
      (stateSmoothing hT' ∅).arc i₀ = j₀ ∧
      ∀ x, x ≠ i₀ → x ≠ (stateSmoothing hT ∅).arc i₀ → x ≠ j₀ →
        x ≠ (stateSmoothing hT ∅).arc j₀ →
        (stateSmoothing hT' ∅).arc x = (stateSmoothing hT ∅).arc x) ∧
      ∀ Z ∈ ({P, Q} : Set _), ∀ Z' ∈ ({P', Q'} : Set _), ∃ o,
        (e o).1 ∈ connectedComponentIn (L.overDisc c r) (L.curve Z.1 Z.2) ∧
          (e o).1 ∈ connectedComponentIn (L'.overDisc c r) (L'.curve Z'.1 Z'.2) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_ends_of_cover h h' hne hne' hT hT' hr₀ hr
    (fun x hx => (hsame x hx).1) hP hQ hcover
  obtain ⟨a', b', ha', hb', hab'⟩ := exists_ends_of_cover h' h hne' hne hT' hT hr₀ hr
    (fun x hx => (hsame x hx).2) hP' hQ' hcover'
  obtain ⟨hsaddle, hcommon⟩ := exists_saddle_of_subset
    (fun x => Smoothing.arc_arc _ x) (fun x => Smoothing.arc_arc _ x)
    (fun x => Smoothing.arc_ne _ x) (fun x => Smoothing.arc_ne _ x) hab
    (fun x hx => hab' x hx.symm) hex
  refine ⟨⟨a, hsaddle⟩, fun Z hZ Z' hZ' => ?_⟩
  obtain ⟨u, hu, huZ⟩ : ∃ u ∈ ({a, b} : Set _), ∀ o, o = u ∨ o = (stateSmoothing hT ∅).arc u →
      (e o).1 ∈ connectedComponentIn (L.overDisc c r) (L.curve Z.1 Z.2) := by
    rcases hZ with rfl | rfl
    exacts [⟨a, .inl rfl, ha⟩, ⟨b, .inr rfl, hb⟩]
  obtain ⟨v, hv, hvZ⟩ : ∃ v ∈ ({a', b'} : Set _), ∀ o, o = v ∨ o = (stateSmoothing hT' ∅).arc v →
      (e o).1 ∈ connectedComponentIn (L'.overDisc c r) (L'.curve Z'.1 Z'.2) := by
    rcases hZ' with rfl | rfl
    exacts [⟨a', .inl rfl, ha'⟩, ⟨b', .inr rfl, hb'⟩]
  obtain ⟨o, h₁, h₂⟩ := hcommon u hu v hv
  exact ⟨o, huZ o h₁, hvZ o h₂⟩

/-- Of two fillings of one rim without crossings and circles, of links that agree off a smaller
disc covered by two parts, that do not join the ends alike, the changed ends are those of two
different arcs, one through each part. -/
theorem exists_changed_ends (h : L.IsFilling (.disc c r) e T point ends circle)
    (h' : L'.IsFilling (.disc c r) e T' point' ends' circle')
    (hne : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L.radialSpeed c i s ≠ 0)
    (hne' : ∀ i s, ((L'.shadow i s).1 - c.1) ^ 2 + ((L'.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L'.radialSpeed c i s ≠ 0)
    (hT : T.IsPlanar) (hT' : T'.IsPlanar) (hr₀ : 0 ≤ r₀) (hr : r₀ ≤ r)
    (hsame : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ openRoundDisc c r₀ →
      x ∈ L.image → x ∈ L'.image)
    {P Q : Fin L.numComponents × ℝ} (hP : L.shadow P.1 P.2 ∈ roundDisc c r₀)
    (hQ : L.shadow Q.1 Q.2 ∈ roundDisc c r₀)
    (hcover : L.overDisc c r₀ ⊆ connectedComponentIn (L.overDisc c r₀) (L.curve P.1 P.2) ∪
      connectedComponentIn (L.overDisc c r₀) (L.curve Q.1 Q.2))
    (hex : ∃ o, (stateSmoothing hT' ∅).arc o ≠ (stateSmoothing hT ∅).arc o) :
    ∃ a b, b ≠ a ∧ b ≠ (stateSmoothing hT ∅).arc a ∧
      (∀ o, o = a ∨ o = (stateSmoothing hT ∅).arc a →
        (e o).1 ∈ connectedComponentIn (L.overDisc c r) (L.curve P.1 P.2)) ∧
      (∀ o, o = b ∨ o = (stateSmoothing hT ∅).arc b →
        (e o).1 ∈ connectedComponentIn (L.overDisc c r) (L.curve Q.1 Q.2)) ∧
      ∀ o, (stateSmoothing hT' ∅).arc o ≠ (stateSmoothing hT ∅).arc o ↔
        o = a ∨ o = (stateSmoothing hT ∅).arc a ∨ o = b ∨ o = (stateSmoothing hT ∅).arc b := by
  obtain ⟨a, b, ha, hb, hab⟩ :=
    exists_ends_of_cover h h' hne hne' hT hT' hr₀ hr hsame hP hQ hcover
  set M := (stateSmoothing hT ∅).arc
  set M' := (stateSmoothing hT' ∅).arc
  have hM : ∀ x, M (M x) = x := fun x => Smoothing.arc_arc _ x
  have hM' : ∀ x, M' (M' x) = x := fun x => Smoothing.arc_arc _ x
  have hne₀ : ∀ x, M' x ≠ x := fun x => Smoothing.arc_ne _ x
  have hA : M' a ≠ M a := changed_of_subset hM hM' hne₀ hab hex
  have hB : M' b ≠ M b := changed_of_subset hM hM' hne₀ (fun x hx => by
    rcases hab x hx with e | e | e | e
    exacts [.inr (.inr (.inl e)), .inr (.inr (.inr e)), .inl e, .inr (.inl e)]) hex
  have hpartner : ∀ x, M' x ≠ M x → M' (M x) ≠ M (M x) := fun x hx e => hx (by
    rw [hM] at e
    exact (congrArg M' e).symm.trans (hM' _))
  have hclosed : M' (M' a) ≠ M (M' a) := fun e => hA (by
    rw [hM'] at e
    exact (hM (M' a)).symm.trans (congrArg M e.symm))
  refine ⟨a, b, ?_, ?_, ha, hb, fun o => ⟨hab o, ?_⟩⟩
  · rintro rfl
    rcases hab _ hclosed with e | e | e | e
    exacts [hne₀ _ e, hA e, hne₀ _ e, hA e]
  · rintro rfl
    rcases hab _ hclosed with e | e | e | e
    exacts [hne₀ _ e, hA e, hA e, hne₀ _ (e.trans (hM a))]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [hA, hpartner a hA, hB, hpartner b hB]

end Link.IsFilling

namespace LinkDiagram.SaddleBand

variable {D : LinkDiagram}

/-- A band end goes to a side of the band. -/
theorem point_ends (b : D.SaddleBand) {z : MarkedPoint D.toUnorientedDiagram}
    (hz : z = b.ends.1 ∨ z = b.ends.2) :
    b.point z = b.newEnds.1 ∨ b.point z = b.newEnds.2 := by
  cases b with
  | betweenEdges x u => exact hz.imp id id
  | edgeCircle x i =>
    rcases hz with rfl | rfl
    exacts [.inl rfl, .inl (dif_pos rfl)]
  | onEdge x | onCircle x => rcases hz with rfl | rfl <;> exact .inl rfl
  | betweenCircles i j h =>
    rcases hz with rfl | rfl
    exacts [.inl (congrArg inr (dif_neg h)), .inl (congrArg inr (dif_pos rfl))]

/-- A free circle away from the band stays a free circle. -/
theorem exists_point_eq_inr (b : D.SaddleBand) (k : Fin D.numFreeCircles)
    (h₁ : inr k ≠ b.ends.1) (h₂ : inr k ≠ b.ends.2) : ∃ k', b.point (inr k) = inr k' := by
  cases b with
  | edgeCircle x i =>
    refine ⟨skipEquiv i ⟨k, fun e => h₂ (by rw [e]; rfl)⟩, ?_⟩
    exact dif_neg fun e => h₂ (by rw [e]; rfl)
  | _ => exact ⟨_, rfl⟩

/-- A free circle away from a band drawn over a disc, outside which the drawings agree, stays a
free circle drawn on the same set. -/
theorem exists_circleSet_eq (b : D.SaddleBand) {L L' : Link} {V : D.Drawing L}
    {V' : (D.saddle b).Drawing L'} {c : ℝ × ℝ} {r₀ : ℝ}
    (hA : V.AgreesOutside V' (openRoundDisc c r₀) ∅ ∅ (fun x => x) fun k => b.point (inr k))
    (h2 : V.HasTwoArcsOver c r₀ b.ends.1 b.ends.2) (k : Fin D.numFreeCircles)
    (h₁ : inr k ≠ b.ends.1) (h₂ : inr k ≠ b.ends.2) :
    ∃ k', b.point (inr k) = inr k' ∧ V.circleSet k = V'.circleSet k' := by
  obtain ⟨-, -, -, hfree, himage⟩ := hA
  obtain ⟨P, Q, hPz, hQz, -, -, -, -, -, hcover⟩ := h2
  obtain ⟨k', hk'⟩ := b.exists_point_eq_inr k h₁ h₂
  refine ⟨k', hk', ?_⟩
  have hfar : ∀ {z : MarkedPoint D.toUnorientedDiagram} {Z : Fin L.numComponents × ℝ},
      V.LiesOn z Z → (inr k : MarkedPoint D.toUnorientedDiagram) ≠ z →
        Z.1 ≠ (V.freeCircle k).1 := by
    rintro (⟨x, j⟩ | k₁) Z hZ hkz e
    · exact (V.freeCircle k).2 _ (hZ.1.symm.trans e)
    · exact hkz (congrArg inr (V.freeCircle.injective (Subtype.ext (hZ.symm.trans e)))).symm
  have hmiss : ∀ t, L.shadow (V.freeCircle k).1 t ∉ roundDisc c r₀ := fun t ht => by
    have key : ∀ Z : Fin L.numComponents × ℝ, L.curve (V.freeCircle k).1 t ∈
        connectedComponentIn (L.overDisc c r₀) (L.curve Z.1 Z.2) →
        Z.1 = (V.freeCircle k).1 := fun Z hmem => by
      have hmemZ : L.curve Z.1 Z.2 ∈
          connectedComponentIn (L.overDisc c r₀) (L.curve Z.1 Z.2) :=
        mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hmem⟩)
      obtain ⟨i, hi⟩ := L.exists_subset_range isPreconnected_connectedComponentIn ⟨_, hmem⟩
        fun x hx => (connectedComponentIn_subset _ _ hx).1
      obtain ⟨u, hu⟩ := hi hmemZ
      obtain ⟨u', hu'⟩ := hi hmem
      exact (L.eq_imp _ _ _ _ hu).1.symm.trans (L.eq_imp _ _ _ _ hu').1
    rcases hcover (show L.curve (V.freeCircle k).1 t ∈ _ from
      ⟨mem_iUnion.2 ⟨_, t, rfl⟩, ht⟩) with hmem | hmem
    exacts [hfar hPz h₁ (key P hmem), hfar hQz h₂ (key Q hmem)]
  obtain ⟨p, p', hp, hp', -, hpp⟩ := hfree k
  simp only [hk'] at hp'
  obtain ⟨j, hj⟩ := L'.exists_subset_range
    (isPreconnected_range (L.smooth (V.freeCircle k).1).continuous) (range_nonempty _)
    (range_subset_iff.2 fun t => (himage.subset (show L.curve (V.freeCircle k).1 t ∈ L.image \ _
      from ⟨mem_iUnion.2 ⟨_, t, rfl⟩,
        fun hd => hmiss t (PlaneDiagram.openRoundDisc_subset c r₀ hd)⟩)).1)
  obtain ⟨u, hu⟩ := hj ⟨p.2, rfl⟩
  rw [show p.1 = (V.freeCircle k).1 from hp, ← hu,
    show p'.1 = (V'.freeCircle k').1 from hp'] at hpp
  obtain rfl : j = (V'.freeCircle k').1 := (L'.eq_imp _ _ _ _ hpp).1
  exact Link.range_eq_of_subset hj

end LinkDiagram.SaddleBand

/-- Over a disc whose piece has no crossing none is drawn, the other pieces lying outside it. -/
theorem LinkDiagram.Drawing.IsCutBy.crossingPoint_notMem_of_isEmpty {L : Link}
    {D : LinkDiagram} {V : D.Drawing L} {d : ℕ} {k : Fin d → ℕ} {R : PictureRegion d}
    {A : ArcCode k 0} {hole : ∀ i, Fin (k i) → PictureEnd}
    {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    {T : ∀ i, VirtualTangleDiagram (k i)} {point ends inner}
    {C : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
    (h : V.IsCutBy R hole circle point ends inner C) {i₀ : Fin d} {c : ℝ × ℝ} {r : ℝ}
    (hdisc : R.hole i₀ = .disc c r) (hout : ∀ i, i ≠ i₀ → ∃ P, R.hole i = .crossing P)
    [hempty : IsEmpty (Fin (T i₀).numCrossings)] (x : Fin D.numCrossings) :
    V.crossingPoint x ∉ roundDisc c r := fun hx => by
  obtain ⟨⟨i, z⟩, rfl⟩ := C.crossing.surjective x
  have hi : i ≠ i₀ := by rintro rfl; exact hempty.false z
  obtain ⟨p, hp⟩ := hout i hi
  rw [h.crossingPoint_crossing hp z] at hx
  exact disjoint_left.1 (h.isPiece.proper.disjoint hi) (by rw [hp]; rfl) (by rw [hdisc]; exact hx)

/-- The two sides of a saddle over a crossingless disc of a column do not join the ends alike. -/
theorem LinkCobordism.ColumnCut.exists_arc_ne_of_saddle {L₀ L₁ L L' : Link}
    {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {D : LinkDiagram} {band : D.SaddleBand}
    {V : D.Drawing L} {V' : (D.saddle band).Drawing L'}
    (K : T.ColumnCut c r a b (⟨L, D, V⟩ : DrawnDiagram).drawing
      (⟨L', D.saddle band, V'⟩ : DrawnDiagram).drawing)
    [IsEmpty (Fin (K.tangle K.discHole).numCrossings)]
    [IsEmpty (Fin (K.tangle K.discHole).numFreeCircles)]
    [IsEmpty (Fin (K.tangle' K.discHole).numCrossings)]
    [IsEmpty (Fin (K.tangle' K.discHole).numFreeCircles)] :
    ∃ o : Fin (K.numEnds K.discHole), (stateSmoothing (K.isPlanar' K.discHole) ∅).arc o ≠
      (stateSmoothing (K.isPlanar K.discHole) ∅).arc o := by
  by_contra! heq
  have hn : D.numComponents = (D.saddle band).numComponents :=
    K.cut.numComponents_eq_of_pieces_eq K.cut' fun i => by
      rcases eq_or_ne i K.discHole with rfl | hi
      · exact eq_of_arc_eq (K.isPlanar _) (K.isPlanar' _) fun o => (heq o).symm
      · rw [K.tangle_eq_of_ne hi]
  rcases D.numComponents_saddle band with hs | hs <;> omega

namespace LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {D : LinkDiagram}

/-- A saddle swept out has a column with no crossing over its disc outside which the points that
the formal map links are read, and discs of degree minus one over the disc. -/
theorem IsSaddlePiece.exists_readOutside {band : D.SaddleBand} {V : D.Drawing L}
    {V' : (D.saddle band).Drawing L'} (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (h : T.IsSaddlePiece a b band V V') :
    ∃ (c : ℝ × ℝ) (r : ℝ) (K : T.ColumnCut c r a b (⟨L, D, V⟩ : DrawnDiagram).drawing
      (⟨L', D.saddle band, V'⟩ : DrawnDiagram).drawing),
      T.IsColumn c r a b ∧
      (∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
        ((z, t) ∈ T.carrier ↔ z ∈ L.image)) ∧
      (∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
        S.carrier = (fun q => q + w q) '' T.carrier → S.IsElementaryColumn c r a b (-1)) ∧
      IsEmpty (Fin (K.tangle K.discHole).numCrossings) ∧
      IsEmpty (Fin (K.tangle' K.discHole).numCrossings) ∧
      (∀ i (hi : i ≠ K.discHole) x, K.cut.crossing ⟨i, x⟩ = K.cut'.crossing ⟨i, finCongr
        (congrArg (fun P : VirtualTangleDiagram _ => P.numCrossings) (K.tangle_eq_of_ne hi)) x⟩) ∧
      (∃ F : Cobordism (stateSmoothing (K.isPlanar K.discHole) ∅)
        (stateSmoothing (K.isPlanar' K.discHole) ∅), F.IsDiscs ∧ F.degree = -1) ∧
      (∀ B p, Cut.ReadOutside (fun _ => K.tangle_eq_of_ne) K.cut K.cut' (hT := K.isPlanar)
        (hT' := K.isPlanar') B p (band.point p)) ∧
      ∀ B p q, (p = band.ends.1 ∨ p = band.ends.2) →
        (q = band.newEnds.1 ∨ q = band.newEnds.2) →
        Cut.ReadOutside (fun _ => K.tangle_eq_of_ne) K.cut K.cut' (hT := K.isPlanar)
          (hT' := K.isPlanar') B p q := by
  obtain ⟨hL, hL'⟩ := h.1
  obtain ⟨c, r₀, r, hr, hcol, hinj, hwin, hext, hrest, hr₀, hA, h2, h2', hla, hlb⟩ :=
    h.exists_morseColumn hab hsub
  have hA' := hA
  have h2₀ := h2
  obtain ⟨hcross, -, -, -, himage⟩ := hA
  let X : DrawnDiagram := ⟨L, D, V⟩
  let Y : DrawnDiagram := ⟨L', D.saddle band, V'⟩
  obtain ⟨K⟩ := hcol.exists_columnCut hL hL' X.drawing Y.drawing
  have hcut := K.isCutBy
  have hcut' := K.isCutBy' hcol hrest
  have hdisc := K.hole_discHole.1
  have hfill := hcut.isFilling_disc hdisc
  have hfill' := hcut'.isFilling_disc hdisc
  obtain ⟨_, _⟩ := K.isEmpty_crossings_of_injOn hcol hL hL' hrest hinj
  have hf : (K.tangle K.discHole).numFreeCircles = 0 :=
    Nat.le_zero.1 (hla.numFreeCircles_le hL hfill)
  have hf' : (K.tangle' K.discHole).numFreeCircles = 0 :=
    Nat.le_zero.1 (hlb.numFreeCircles_le hL' hfill')
  have : IsEmpty (Fin (K.tangle K.discHole).numFreeCircles) := by rw [hf]; infer_instance
  have : IsEmpty (Fin (K.tangle' K.discHole).numFreeCircles) := by rw [hf']; infer_instance
  have hne : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L.radialSpeed c i s ≠ 0 :=
    fun i s => hcol.radialSpeed_ne_zero (left_mem_Icc.2 hab.le) hL i s
  have hne' : ∀ i s, ((L'.shadow i s).1 - c.1) ^ 2 + ((L'.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L'.radialSpeed c i s ≠ 0 :=
    fun i s => hcol.radialSpeed_ne_zero (right_mem_Icc.2 hab.le) hL' i s
  have hsame : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ openRoundDisc c r₀ →
      (x ∈ L.image ↔ x ∈ L'.image) := fun x hx =>
    ⟨fun h => (himage.subset (show x ∈ L.image \ _ from ⟨h, hx⟩)).1,
      fun h => (himage.superset (show x ∈ L'.image \ _ from ⟨h, hx⟩)).1⟩
  -- the two sides differ
  have hex := K.exists_arc_ne_of_saddle
  obtain ⟨P, Q, hPz, hQz, hPd, hQd, -, -, -, hcover⟩ := h2
  obtain ⟨P', Q', hPz', hQz', hPd', hQd', -, -, -, hcover'⟩ := h2'
  have ho₀ : openRoundDisc c r₀ ⊆ roundDisc c r₀ := PlaneDiagram.openRoundDisc_subset c r₀
  obtain ⟨⟨i₀, j₀, h₀, h₁, h₂, hothers⟩, hcommon⟩ := hfill.exists_saddle_ends hfill' hne hne'
    (K.isPlanar _) (K.isPlanar' _) hr₀.le hr.le hsame (ho₀ hPd) (ho₀ hQd) hcover (ho₀ hPd')
    (ho₀ hQd') hcover' hex
  obtain ⟨F, hF, hdeg⟩ := Cobordism.exists_isDiscs
    (stateSmoothing (K.isPlanar K.discHole) ∅) (stateSmoothing (K.isPlanar' K.discHole) ∅)
  have hdeg₁ : F.degree = -1 := by
    have hcard := card_boundaryCurve_of_saddle h₀ h₁ h₂ hothers
    rw [card_circle_of_isEmpty, card_circle_of_isEmpty, hf, hf'] at hcard
    rw [hdeg]
    omega
  have hmid : roundDisc c r₀ ⊆ roundDisc c r := fun _ hx =>
    le_trans (α := ℝ) hx (pow_le_pow_left₀ hr₀.le hr.le 2)
  -- the two band ends and the two sides are read at common ends
  have hends : ∀ B z z', (z = band.ends.1 ∨ z = band.ends.2) →
      (z' = band.newEnds.1 ∨ z' = band.newEnds.2) →
      Cut.ReadOutside (fun _ => K.tangle_eq_of_ne) K.cut K.cut' (hT := K.isPlanar)
        (hT' := K.isPlanar') B z z' := by
    intro B z z' hz hz'
    obtain ⟨Z, hZ, hzZ, hZd⟩ : ∃ Z ∈ ({P, Q} : Set _), V.LiesOn z Z ∧
        L.shadow Z.1 Z.2 ∈ roundDisc c r := by
      rcases hz with rfl | rfl
      exacts [⟨P, .inl rfl, hPz, hmid (ho₀ hPd)⟩, ⟨Q, .inr rfl, hQz, hmid (ho₀ hQd)⟩]
    obtain ⟨Z', hZ', hzZ', hZd'⟩ : ∃ Z' ∈ ({P', Q'} : Set _), V'.LiesOn z' Z' ∧
        L'.shadow Z'.1 Z'.2 ∈ roundDisc c r := by
      rcases hz' with rfl | rfl
      exacts [⟨P', .inl rfl, hPz', hmid (ho₀ hPd')⟩, ⟨Q', .inr rfl, hQz', hmid (ho₀ hQd')⟩]
    obtain ⟨o, ho, ho'⟩ := hcommon Z hZ Z' hZ'
    exact ⟨inl (inr (inl ⟨K.discHole, o⟩)),
      hcut.fillCircle_hole_eq_of_liesOn K.isPlanar
        (V.shadow_mem_of_cut hcut.isPiece hcut.isFilling K.cut hcut.crossingPoint_cut
          hcut.circleSet_cut)
        hdisc hne (hcut.crossingPoint_notMem_of_isEmpty hdisc K.hole_discHole.2) hzZ hZd ho B,
      hcut'.fillCircle_hole_eq_of_liesOn K.isPlanar'
        (V'.shadow_mem_of_cut hcut'.isPiece hcut'.isFilling K.cut' hcut'.crossingPoint_cut
          hcut'.circleSet_cut)
        hdisc hne' (hcut'.crossingPoint_notMem_of_isEmpty hdisc K.hole_discHole.2) hzZ' hZd' ho' _⟩
  have he : ∀ x, V.crossingPoint x ∉ openRoundDisc c r →
      V'.crossingPoint x = V.crossingPoint x := fun x _ =>
    (hcross x (Finset.notMem_empty _)).2.2
  -- the other points keep their places
  have hkept : ∀ B z, Cut.ReadOutside (fun _ => K.tangle_eq_of_ne) K.cut K.cut'
      (hT := K.isPlanar) (hT' := K.isPlanar') B z (band.point z) := by
    rintro B (⟨x, j⟩ | k)
    · rw [LinkHomology.point_inl]
      exact K.readOutside_slot hcol hrest (e := id) he x j
    by_cases hk : inr k = band.ends.1 ∨ inr k = band.ends.2
    · exact hends B _ _ hk (band.point_ends hk)
    push Not at hk
    obtain ⟨k', hk', hset⟩ := band.exists_circleSet_eq hA' h2₀ k hk.1 hk.2
    rw [hk']
    exact K.readOutside_circle hcol hrest k k' hset.symm (hfill.exists_notMem hne _)
  exact ⟨c, r, K, hcol, hrest,
    hwin.exists_stable_column hcol fun p hp hpc => .inr ⟨rfl, hext p hp hpc⟩,
    inferInstance, inferInstance,
    fun i hi x => hcut.crossing_eq hcut' hdisc K.hole_discHole.2 (e := id) he hi
      (K.tangle_eq_of_ne hi) x,
    ⟨F, hF, hdeg₁⟩, hkept, hends⟩

/-- A saddle swept out has its formal map as a stable value. -/
theorem IsSaddlePiece.isStableValue_saddle {band : D.SaddleBand} {V : D.Drawing L}
    {V' : (D.saddle band).Drawing L'} (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (h : T.IsSaddlePiece a b band V V') {φ : _}
    (hφ : (MovieStep.saddle D band).IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram
      V'.isPlanar_ofLinkDiagram φ) :
    T.IsStableValue a ⟨L, D, V⟩ b ⟨L', D.saddle band, V'⟩ ((toKobUpToSign ℤ).map φ) := by
  obtain ⟨c, r, K, hcol, hrest, hstable, _, _, hold, ⟨F, hF, hdeg⟩, hkept, hends⟩ :=
    h.exists_readOutside hab hsub
  obtain ⟨_, _, g, hg⟩ := hasGenerator_of_isDiscs (K.isPlanar K.discHole)
    (K.isPlanar' K.discHole) F hF
  have hg' : IsDegreeGenerator (F.degree + K.signShift) g := hg
  rw [K.signShift_eq_zero, add_zero] at hg'
  rw [Cut.toKobUpToSign_eq_map_slot_saddle (fun _ => K.tangle_eq_of_ne) hF hg' hdeg K.cut K.cut'
    hold hkept hends hφ]
  exact K.isStableValue_map hcol h.1.1 h.1.2 hrest hstable (d := -1)
    (by rwa [K.signShift_eq_zero, add_zero, ← hdeg])

end LinkCobordism

end Canon

end
