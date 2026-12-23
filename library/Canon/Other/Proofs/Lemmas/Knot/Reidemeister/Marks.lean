import Canon.Other.Proofs.Lemmas.Knot.Reidemeister
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels

/-!
# Codes with marked crossings

A marking of the parameters of a link marks each crossing by the parameter of its lower branch.
Codes with marks are compared by isomorphisms and moves that carry the marks along and act on
crossings with one chosen mark only, so that the crossings with other marks are never moved.
-/

noncomputable section

namespace Canon

/-- The code of a link diagram with a mark on each crossing. -/
structure MarkedCode (κ : Type*) where
  /-- The code. -/
  diagram : LinkDiagram
  /-- The mark of each crossing. -/
  mark : Fin diagram.numCrossings → κ

namespace MarkedCode

variable {κ : Type*} (X Y : MarkedCode κ) (R : MarkedCode κ → Prop) (free : κ)

/-- An isomorphism of codes that carries the marks. -/
def IsIso : Prop :=
  X.diagram.numFreeCircles = Y.diagram.numFreeCircles ∧
    ∃ e : Fin X.diagram.numCrossings ≃ Fin Y.diagram.numCrossings,
      (∀ c, Y.diagram.isPositive (e c) = X.diagram.isPositive c) ∧
      (∀ c, Y.mark (e c) = X.mark c) ∧
      ∀ x, Prod.map e id (X.diagram.edge x) = Y.diagram.edge (Prod.map e id x)

/-- A first move at a crossing with the free mark, the other marks carried along. -/
def IsMoveOne : Prop :=
  ∃ c s e, X.diagram.IsKink c s ∧
    X.diagram.IsErasure {c} Y.diagram.toUnorientedDiagram e ∧
    (∀ x, Y.diagram.isPositive x = X.diagram.isPositive (e x)) ∧
    (∀ x, Y.mark x = X.mark (e x)) ∧ X.mark c = free

/-- A second move at crossings with the free mark, the other marks carried along. -/
def IsMoveTwo : Prop :=
  ∃ c d s t e, X.diagram.IsBigon c d s t ∧
    X.diagram.IsErasure {c, d} Y.diagram.toUnorientedDiagram e ∧
    (∀ x, Y.diagram.isPositive x = X.diagram.isPositive (e x)) ∧
    (∀ x, Y.mark x = X.mark (e x)) ∧ X.mark c = free ∧ X.mark d = free

/-- A third move at crossings with the free mark, every mark carried along. -/
def IsMoveThree : Prop :=
  Y.diagram.numFreeCircles = X.diagram.numFreeCircles ∧
    ∃ (a b c : Fin X.diagram.numCrossings) (s t u : Fin 4)
      (e : Fin X.diagram.numCrossings ≃ Fin Y.diagram.numCrossings),
      X.diagram.IsTriangle a b c s t u ∧
      (∀ x, Y.diagram.isPositive (e x) = X.diagram.isPositive x) ∧
      (∀ x, Y.mark (e x) = X.mark x) ∧ (X.mark a = free ∧ X.mark b = free ∧ X.mark c = free) ∧
      ∀ x, Prod.map e id (X.diagram.triangleSlide a b c s t u (X.diagram.edge x)) =
        Y.diagram.edge (Prod.map e id (X.diagram.triangleSlide a b c s t u x))

/-- One of the three moves at crossings with the free mark. -/
def IsMove : Prop :=
  X.IsMoveOne Y free ∨ X.IsMoveTwo Y free ∨ X.IsMoveThree Y free

/-- Equivalence by isomorphisms and by moves at crossings with the free mark, within the class
`R` of codes. -/
def MoveEquiv : MarkedCode κ → MarkedCode κ → Prop :=
  Relation.EqvGen fun X Y => R X ∧ R Y ∧ (X.IsIso Y ∨ X.IsMove Y free)

/-- The code is that of the link, each crossing marked by its lower branch. -/
def IsProjectionOf (L : Link) (μ : Fin L.numComponents × ℝ → κ) : Prop :=
  X.diagram.IsProjectionOf L ∧
    ∃ v : Fin X.diagram.numCrossings × Bool → Fin L.numComponents × ℝ, L.IsCrossingList v ∧
      X.diagram.FollowsOrder v ∧
      X.diagram.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (v x).1 ≠ i} ∧
      (∀ c, (X.diagram.isPositive c = true ↔ 0 < Link.planeCross
        (deriv (L.shadow (v (c, true)).1) (v (c, true)).2)
        (deriv (L.shadow (v (c, false)).1) (v (c, false)).2))) ∧
      ∀ c, X.mark c = μ (v (c, false))

variable {X Y R free} {L : Link} {μ : Fin L.numComponents × ℝ → κ}

lemma MoveEquiv.of_isIso (hX : R X) (hY : R Y) (h : X.IsIso Y) : MoveEquiv R free X Y :=
  .rel _ _ ⟨hX, hY, Or.inl h⟩

lemma MoveEquiv.of_move (hX : R X) (hY : R Y) (h : X.IsMove Y free) : MoveEquiv R free X Y :=
  .rel _ _ ⟨hX, hY, Or.inr h⟩

lemma IsIso.toDiagram (h : X.IsIso Y) : X.diagram.IsIso Y.diagram :=
  let ⟨hfree, e, hs, _, he⟩ := h
  ⟨hfree, e, hs, he⟩

lemma IsMoveOne.toDiagram (h : X.IsMoveOne Y free) : X.diagram.IsReidemeisterOne Y.diagram :=
  let ⟨c, s, e, hk, he, hs, _⟩ := h
  ⟨c, s, e, hk, he, hs⟩

/-- Forgetting the marks of planar codes gives Reidemeister equivalence. -/
theorem MoveEquiv.toDiagram (hR : ∀ X, R X → X.diagram.IsPlanar)
    (h : MoveEquiv R free X Y) : X.diagram.ReidemeisterEquiv Y.diagram := by
  induction h with
  | rel X Y h =>
    obtain ⟨hX, hY, h | h⟩ := h
    · exact .rel _ _ (Or.inl h.toDiagram)
    refine .rel _ _ (Or.inr ⟨_, _, LinkDiagram.isIso_refl _, LinkDiagram.isIso_refl _, hR _ hX,
      hR _ hY, Or.inl ?_⟩)
    rcases h with h | ⟨c, d, s, t, e, hb, he, hs, -⟩ |
      ⟨hf, a, b, c, s, t, u, e, ht, hs, -, -, he⟩
    exacts [Or.inl h.toDiagram, Or.inr (Or.inl ⟨c, d, s, t, e, hb, he, hs⟩),
      Or.inr (Or.inr ⟨hf, a, b, c, s, t, u, e, ht, hs, he⟩)]
  | refl X => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The marks on any list of the crossings. -/
theorem IsProjectionOf.exists_equiv (hX : X.IsProjectionOf L μ)
    (hμ : ∀ p q, SameParam p q → μ p = μ q) {C : Type*}
    {P : C × Bool → Fin L.numComponents × ℝ} (hP : L.IsCrossingList P) :
    ∃ e : Fin X.diagram.numCrossings ≃ C, X.diagram.FollowsOrder (P ∘ Prod.map e id) ∧
      X.diagram.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (P x).1 ≠ i} ∧
      (∀ c, (X.diagram.isPositive c = true ↔ 0 < Link.planeCross
        (deriv (L.shadow (P (e c, true)).1) (P (e c, true)).2)
        (deriv (L.shadow (P (e c, false)).1) (P (e c, false)).2))) ∧
      ∀ c, X.mark c = μ (P (e c, false)) := by
  obtain ⟨-, v, hlist, hv, hfree, hsign, hmark⟩ := hX
  obtain ⟨e, he, hf, hs, hsame⟩ := LinkDiagram.exists_equiv_of_visits hv hlist hfree hsign hP
  exact ⟨e, he, hf, hs, fun c => (hmark c).trans (hμ _ _ (hsame (c, false)))⟩

/-- Every code of a link has marks. -/
theorem exists_isProjectionOf {D : LinkDiagram} (hD : D.IsProjectionOf L)
    (μ : Fin L.numComponents × ℝ → κ) :
    ∃ X : MarkedCode κ, X.diagram = D ∧ X.IsProjectionOf L μ := by
  obtain ⟨v, hlist, hv, hfree, hsign⟩ := hD.exists_crossingList
  exact ⟨⟨D, fun c => μ (v (c, false))⟩, rfl, hD, v, hlist, hv, hfree, hsign, fun _ => rfl⟩

/-- Links whose crossings are listed with the same marks, signs, components and whole parts of
the differences of parameters have isomorphic marked codes. -/
theorem isIso_of_floor {L' : Link} {μ' : Fin L'.numComponents × ℝ → κ}
    (hX : X.IsProjectionOf L μ) (hY : Y.IsProjectionOf L' μ')
    (hμ : ∀ p q, SameParam p q → μ p = μ q) (hμ' : ∀ p q, SameParam p q → μ' p = μ' q)
    (hm : L.numComponents = L'.numComponents) {C : Type*}
    {P : C × Bool → Fin L.numComponents × ℝ} {P' : C × Bool → Fin L'.numComponents × ℝ}
    (hP : L.IsCrossingList P) (hP' : L'.IsCrossingList P')
    (hcomp : ∀ x y, (P x).1 = (P y).1 ↔ (P' x).1 = (P' y).1)
    (hfloor : ∀ x y, (P x).1 = (P y).1 → x ≠ y →
      ⌊(P y).2 - (P x).2⌋ = ⌊(P' y).2 - (P' x).2⌋)
    (hsign : ∀ c, (0 < Link.planeCross (deriv (L.shadow (P (c, true)).1) (P (c, true)).2)
        (deriv (L.shadow (P (c, false)).1) (P (c, false)).2) ↔
      0 < Link.planeCross (deriv (L'.shadow (P' (c, true)).1) (P' (c, true)).2)
        (deriv (L'.shadow (P' (c, false)).1) (P' (c, false)).2)))
    (hmark : ∀ c, μ (P (c, false)) = μ' (P' (c, false))) : X.IsIso Y := by
  obtain ⟨e, he, -, hs, hms⟩ := hX.exists_equiv hμ hP
  obtain ⟨e', he', -, hs', hms'⟩ := hY.exists_equiv hμ' hP'
  have hpos : ∀ c, Y.diagram.isPositive (e.trans e'.symm c) = X.diagram.isPositive c := fun c => by
    rw [Bool.eq_iff_iff, hs', hs]
    simpa using (hsign (e c)).symm
  obtain ⟨hfree, hedge⟩ := LinkDiagram.edge_of_keepsOrder (e := e.trans e'.symm) he he' hpos
    (LinkDiagram.keepsOrder_of_floor he he'
      ((e.trans e'.symm).injective.prodMap Function.injective_id)
      (fun x y => by simpa [Prod.map] using hcomp (e x.1, x.2) (e y.1, y.2))
      fun x y h hne => by
        simpa [Prod.map] using hfloor (e x.1, x.2) (e y.1, y.2) h fun h' =>
          hne (Prod.ext (e.injective (congrArg Prod.fst h' :)) (congrArg Prod.snd h' :)))
    (by rw [hX.1.numComponents_eq, hY.1.numComponents_eq, hm])
  refine ⟨hfree, e.trans e'.symm, hpos, fun c => ?_, hedge⟩
  rw [hms', hms]
  simpa using (hmark (e c)).symm

end MarkedCode

end Canon
