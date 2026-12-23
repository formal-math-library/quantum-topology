import Canon.Lemmas.Links3.Proofs.Virtual.PairedPointMoves
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Cover
import Canon.Published3.Combinatorics.VoltageGraph

/-!
# Steps and coverings of paired points

A step of `Canon.PairedPoints`, taken in one direction or the other, is an isomorphism or a single
Reidemeister move of the Gauss diagrams that the points present.
The third move makes the same diagram in both descriptions.  A permutation of points is a directed
graph with one edge from each point to the next one; its coverings by labels are derived graphs.

## Main results

* `isIso_or_isMove_iff_step`: the steps.
* `isThirdMove_iff_triangleMoved`: the outcome of a third move.
* `switchVoltage_labelling`, `derivedGraph_hom_iff`: labels and coverings.
-/

open Canon Published3.Links.GaussDiagrams Published3.Links.PairedPointMoves

namespace Published3.Links.PairedPointSteps

section Steps

variable {A B : LinkGaussDiagram}

/-- A step of paired points is an isomorphism or a single move of the Gauss diagrams. -/
theorem isIso_or_isMove_of_step {P : Type} [Finite P] [DecidableEq P] {τ : Equiv.Perm P}
    {D D' : PairedPoints P} (h : D.Step D' τ) (hA : Presents D τ A) (hB : Presents D' τ B) :
    GaussDiagram.IsIso A B ∨ GaussDiagram.IsFirstMove A B ∨ GaussDiagram.IsSecondMove A B ∨
      GaussDiagram.IsThirdMove A B := by
  obtain ⟨⟨f, hf⟩, f', hf'⟩ := And.intro hA hB
  exact (h.virtualStep hf hf').imp (isIso_linkGaussEquiv_iff A B).1
    (.imp (isFirstMove_linkGaussEquiv_iff A B).1 (.imp (isSecondMove_linkGaussEquiv_iff A B).1
      (isThirdMove_linkGaussEquiv_iff A B).1))

/-- **Steps.**  Two Gauss diagrams are isomorphic or differ by a single Reidemeister move, in one
direction or the other, exactly when they are presented by paired points on the same circles that
differ by a `Canon.PairedPoints.Step` in one direction or the other. -/
theorem isIso_or_isMove_iff_step :
    GaussDiagram.IsIso A B ∨ (GaussDiagram.IsFirstMove A B ∨ GaussDiagram.IsFirstMove B A) ∨
      (GaussDiagram.IsSecondMove A B ∨ GaussDiagram.IsSecondMove B A) ∨
        GaussDiagram.IsThirdMove A B ↔
    ∃ (P : Type) (_ : Finite P) (_ : DecidableEq P) (τ : Equiv.Perm P) (D D' : PairedPoints P),
      (D.Step D' τ ∨ D'.Step D τ) ∧ Presents D τ A ∧ Presents D' τ B := by
  constructor
  · rintro (h | (h | h) | (h | h) | h)
    · obtain ⟨D, hD⟩ := exists_realises_inl (linkGaussEquiv A)
      exact ⟨_, inferInstance, inferInstance, _, D, D,
        .inl (.inl ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩), ⟨_, hD⟩,
        hD.of_isIso ((isIso_linkGaussEquiv_iff A B).2 h)⟩
    · obtain ⟨P, i, j, τ, D, D', t, ht, h⟩ := isFirstMove_iff_kinkData.1 h
      exact ⟨P, i, j, τ, D, D', .inl (.inr (.inl ⟨t, ht⟩)), h⟩
    · obtain ⟨P, i, j, τ, D, D', t, ht, h⟩ := isFirstMove_iff_kinkData.1 h
      exact ⟨P, i, j, τ, D', D, .inr (.inr (.inl ⟨t, ht⟩)), h.symm⟩
    · obtain ⟨P, i, j, τ, D, D', t, ht, h⟩ := isSecondMove_iff_bigonData.1 h
      exact ⟨P, i, j, τ, D, D', .inl (.inr (.inr (.inl ⟨t, ht⟩))), h⟩
    · obtain ⟨P, i, j, τ, D, D', t, ht, h⟩ := isSecondMove_iff_bigonData.1 h
      exact ⟨P, i, j, τ, D', D, .inr (.inr (.inr (.inl ⟨t, ht⟩))), h.symm⟩
    · obtain ⟨P, i, j, τ, D, D', x, y, z, oT, oM, oB, ht, h⟩ := isThirdMove_iff_triangleData.1 h
      exact ⟨P, i, j, τ, D, D', .inl (.inr (.inr (.inr (.inr ⟨x, y, z, oT, oM, oB, ht⟩)))), h⟩
  · rintro ⟨P, _, _, τ, D, D', h | h, hA, hB⟩
    · exact (isIso_or_isMove_of_step h hA hB).imp_right (.imp .inl (.imp_left .inl))
    · exact (isIso_or_isMove_of_step h hB hA).imp
        (fun h => (isIso_linkGaussEquiv_iff A B).1 ((isIso_linkGaussEquiv_iff B A).2 h).symm)
        (.imp .inr (.imp .inr fun h => (isThirdMove_linkGaussEquiv_iff A B).1
          (isThirdMove_symm ((isThirdMove_linkGaussEquiv_iff B A).2 h))))

/-- **The outcome of a third move.**  The third moves of a Gauss diagram lead to the diagrams that
`Canon.GaussDiagram.triangleMoved` makes of its triangles. -/
theorem isThirdMove_iff_triangleMoved : GaussDiagram.IsThirdMove A B ↔
    ∃ x f, A.IsTriangle x f ∧
      ((linkGaussEquiv A).triangleMoved (x 2) (x 1) (x 0)).IsIso (linkGaussEquiv B) := by
  refine exists_congr fun x => exists_congr fun f => and_congr_right fun ⟨_, hx, _⟩ => ?_
  have h := SharedLemmasB.triangle_permCongr (a := x 2) (b := x 1) (c := x 0)
    (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide)) A.next
  rw [← exchange_eq] at h
  rw [← isIso_linkGaussEquiv_iff]
  exact iff_of_eq (congrArg (fun q => Canon.GaussDiagram.IsIso ⟨A.m, A.free, q,
    (linkGaussEquiv A).isPositive⟩ (linkGaussEquiv B)) h)

end Steps

section Coverings

variable {P Γ : Type*} [Group Γ] (τ : Equiv.Perm P) (ℓ : P → Γ)

/-- The points of a permutation as a directed graph. -/
def NextGraph (_ : Equiv.Perm P) : Type _ := P

/-- There is one edge from each point to the next one. -/
instance : Quiver (NextGraph τ) where
  Hom p q := PLift (τ p = q)

/-- The labels of the points as labels of the edges that start there. -/
def labelling : Quiver.Labelling (NextGraph τ) Γ := fun p _ _ => ℓ p

/-- **Change of labels.**  A change of the labels of the points by a function is the switching of
the labels of the edges. -/
theorem switchVoltage_labelling (g : P → Γ) :
    switchVoltage (V := NextGraph τ) g (labelling τ ℓ) =
      labelling τ (PairedPoints.gaugeLabel τ ℓ g) := by
  funext p q e
  obtain rfl : τ p = q := e.down
  rfl

variable (Ω : Type*) [MulAction Γ Ω]

/-- The vertices of the derived graph are the points of the covering. -/
def vertexEquiv : DerivedGraph (labelling τ ℓ) Ω ≃ P × Ω where
  toFun x := (x.vertex, x.sheet)
  invFun x := ⟨x.1, x.2⟩

/-- **Coverings.**  In the derived graph there is one edge from each point of the covering to the
next one, and no other edge. -/
theorem derivedGraph_hom_iff (x y : DerivedGraph (labelling τ ℓ) Ω) :
    Subsingleton (x ⟶ y) ∧ (Nonempty (x ⟶ y) ↔
      PairedPoints.coverNext τ ℓ Ω (vertexEquiv τ ℓ Ω x) = vertexEquiv τ ℓ Ω y) :=
  ⟨⟨fun _ _ => Subtype.ext (PLift.down_injective rfl)⟩, fun ⟨e⟩ => Prod.ext e.1.down e.2,
    fun h => ⟨⟨⟨congrArg Prod.fst h⟩, congrArg Prod.snd h⟩⟩⟩

end Coverings

end Published3.Links.PairedPointSteps
