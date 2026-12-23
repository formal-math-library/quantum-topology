import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateComparison
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateLabels
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleMates

/-!
# The local surfaces of two triangles are read as links

Let colourings of the two diagrams agree at the points joined across, and let comparisons forget
the marks by surfaces with these colours. An allowed local surface keeps the colours and joins the
circles as outer points do. So it, and its reverse, is a unit times the entry of any link that
joins the same circles and spans a surface of degree zero.

## Main results

* `ClarkMorrisonWalker.IsFramedPair.exists_unit_ofSurface_eq_entry`,
  `ClarkMorrisonWalker.IsFramedPair.exists_unit_ofSurface_reverse_eq_entry`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan LinkHomology UnorientedVirtualTangleDiagram
open UnorientedVirtualTangleDiagram.Triangle Function Sum DisorientedSurface
open VirtualTangleDiagram (ofLinkDiagram)

/-- The classes of links turned round are those of the links with the atoms exchanged. -/
theorem linkClass_flip_eq_iff {S T : Smoothing 0} {L : S.Circle → T.Circle → Prop}
    {L' : T.Circle → S.Circle → Prop} (h : ∀ C C', L' C' C ↔ L C C') (a b : Atom T S) :
    Cobordism.linkClass L' a = Cobordism.linkClass L' b ↔
      Cobordism.linkClass L (Sum.elim (inr ∘ inl) (Sum.elim inl Fin.elim0) a) =
        Cobordism.linkClass L (Sum.elim (inr ∘ inl) (Sum.elim inl Fin.elim0) b) := by
  constructor <;> intro hab
  · exact Cobordism.label_eq_of_mem_linkClass L'
      (G := fun a => Cobordism.linkClass L (Sum.elim (inr ∘ inl) (Sum.elim inl Fin.elim0) a))
      (fun C' C hC => (Cobordism.linkClass_eq_of_link L ((h C C').1 hC)).symm)
      ((Cobordism.linkClass_eq_iff L').1 hab)
  · have key := Cobordism.label_eq_of_mem_linkClass L
      (G := fun a : Atom S T =>
        Cobordism.linkClass L' (Sum.elim (inr ∘ inl) (Sum.elim inl Fin.elim0) a))
      (fun C C' hC => (Cobordism.linkClass_eq_of_link L' ((h C C').2 hC)).symm)
      ((Cobordism.linkClass_eq_iff L).1 hab)
    rcases a with a | a | a <;> rcases b with b | b | b <;>
      first | exact key | exact a.elim0 | exact b.elim0

namespace IsFramedPair

variable {R : Type} [CommRing R] {ω : Rˣ} {D D' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {κ : FormalComparison (plainFunctor R ω) hD} {κ' : FormalComparison (plainFunctor R ω) hD'}
  {k : PointColouring D} {k' : PointColouring D'}
  {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)} {F : Frame} {i : Fin 7}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}
  {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {G : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4}
  (hP : IsFramedPair D D' B B' F (Pair.ofMove i) v base v' base' e G)
  (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles) (hω : (ω : R) ^ 2 = -1)
  (hκ : ∀ B, κ.IsColouredAt k B) (hκ' : ∀ B, κ'.IsColouredAt k' B)
  (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
  (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
  (hkk : ∀ P, IsJoinedPoint false F v base P → k' (Sum.map G φ P) = k P)
  {join : EndPoint D D' → EndPoint D D' → Prop}
  (hjoin : ∀ z z', join z z' ↔ hP.joinedPoints φ false z z')
  {K : Set (Fin D.numCrossings)} (hK : ∀ c, c ∈ K ↔ ∃ j, v j = c)
  {f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
  (hf : IsMinimalSeamSurface e K join B B' f)
  {S : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
  (hclass : circleJoins B B' S = circleJoins B B' (outerLink F v base G φ))

include hP hω hκ hκ' hk hk' hkk hjoin hK hf hclass

/-- A local surface is a unit times the entry of a link that joins as outer points do and spans a
surface of degree zero. -/
theorem exists_unit_ofSurface_eq_entry
    (hdeg : (Cobordism.spanned (S := stateSmoothing hD B) (T := stateSmoothing hD' B')
      (fun C C' => ∃ p q, S p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C')
      fun _ => 0).degree = 0) (hu : f.IsUndotted) :
    ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω)
        (X := ⟨disorientedSmoothing D B, stateShift D B⟩)
        (Y := ⟨disorientedSmoothing D' B', stateShift D' B'⟩) f hu =
      (u : R) • κ.entry κ' (pointSurface R hD hD' B B' S) := by
  obtain ⟨μ, hμ, rfl, hχ, hstrand, hkept⟩ :=
    hP.exists_mate_of_isMinimalSeamSurface φ hjoin hK hf
  obtain ⟨P, Q, h, hhom, -⟩ := hκ B
  obtain ⟨P', Q', h', -, hinv⟩ := hκ' B'
  exact κ.exists_unit_ofSurface_eq_entry κ' hω h h' hhom hinv hu (spans_stateSurface _)
    (hP.isColouredBy φ hμ (fun m hm => (hkept m hm).colour_eq) hk hk' hkk hjoin) S
    (hP.isLabelledBy_iff φ rfl hμ hstrand hjoin hclass) (hχ.trans hdeg.symm)

/-- A local surface upside down is a unit times the entry of such a link turned round. -/
theorem exists_unit_ofSurface_reverse_eq_entry
    {S' : MarkedPoint D'.toUnorientedDiagram → MarkedPoint D.toUnorientedDiagram → Prop}
    (hS' : ∀ p q, S' q p ↔ S p q)
    (hdeg : (Cobordism.spanned (S := stateSmoothing hD' B') (T := stateSmoothing hD B)
      (fun C C' => ∃ p q, S' p q ∧ closedCircleOf hD' B' p = C ∧ closedCircleOf hD B q = C')
      fun _ => 0).degree = 0) (hu : f.reverse.IsUndotted) :
    ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω)
        (X := ⟨disorientedSmoothing D' B', stateShift D' B'⟩)
        (Y := ⟨disorientedSmoothing D B, stateShift D B⟩) f.reverse hu =
      (u : R) • κ'.entry κ (pointSurface R hD' hD B' B S') := by
  obtain ⟨μ, hμ, rfl, hχ, hstrand, hkept⟩ :=
    hP.exists_mate_of_isMinimalSeamSurface φ hjoin hK hf
  obtain ⟨P, Q, h, -, hinv⟩ := hκ B
  obtain ⟨P', Q', h', hhom, -⟩ := hκ' B'
  refine κ'.exists_unit_ofSurface_eq_entry κ hω h' h hhom hinv hu (spans_stateSurface _).reverse
    (hP.isColouredBy φ hμ (fun m hm => (hkept m hm).colour_eq) hk hk' hkk hjoin).reverse S'
    (fun b a => ?_) (Eq.trans ?_ (hχ.trans hdeg.symm))
  swap
  · simp [DisorientedSurface.eulerChar, DisorientedSurface.reverse, Function.comp_def]
  refine isLabelledBy_reverse_iff.trans
    ((hP.isLabelledBy_iff (hD := hD) (hD' := hD') φ rfl hμ hstrand hjoin hclass a b).trans ?_)
  have hcell : ∀ c : ((disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool) ⊕
      ((disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool),
      Sum.elim (inr ∘ inl) (Sum.elim inl Fin.elim0) (cellCircle hD' hD c) =
        cellCircle hD hD' (B := B) (B' := B') c.swap := by
    rintro (c | c) <;> rfl
  have hflip : ∀ x y,
      Cobordism.linkClass (fun C C' => ∃ p q, S' p q ∧ closedCircleOf hD' B' p = C ∧
          closedCircleOf hD B q = C') (cellCircle hD' hD (B := B') (B' := B) x) =
        Cobordism.linkClass (fun C C' => ∃ p q, S' p q ∧ closedCircleOf hD' B' p = C ∧
          closedCircleOf hD B q = C') (cellCircle hD' hD y) ↔
      Cobordism.linkClass (circleLink hD hD' S) (cellCircle hD hD' (B := B) (B' := B') x.swap) =
        Cobordism.linkClass (circleLink hD hD' S) (cellCircle hD hD' y.swap) := fun x y => by
    rw [← hcell, ← hcell]
    exact linkClass_flip_eq_iff (fun C C' => ⟨fun ⟨q, p, hq, hC', hC⟩ =>
      ⟨p, q, (hS' p q).1 hq, hC, hC'⟩, fun ⟨p, q, hp, hC, hC'⟩ =>
      ⟨q, p, (hS' p q).2 hp, hC', hC⟩⟩) _ _
  have hval : ∀ x, Sum.elim (cellLabel a) (cellLabel b) x.swap =
      Sum.elim (b ∘ Sum.map id Prod.fst) (a ∘ Sum.map id Prod.fst) x := by
    rintro (x | x) <;> rfl
  constructor
  · intro H x y hxy
    exact (hval x).symm.trans ((H _ _ ((hflip x y).1 hxy)).trans (hval y))
  · intro H x y hxy
    have := (hval x.swap).trans
      ((H x.swap y.swap ((hflip _ _).2 (by rwa [Sum.swap_swap, Sum.swap_swap]))).trans
        (hval y.swap).symm)
    exact (congrArg (Sum.elim (cellLabel a) (cellLabel b)) (Sum.swap_swap x)).symm.trans
      (this.trans (congrArg _ (Sum.swap_swap y)))

end IsFramedPair

end Canon.ClarkMorrisonWalker

end
