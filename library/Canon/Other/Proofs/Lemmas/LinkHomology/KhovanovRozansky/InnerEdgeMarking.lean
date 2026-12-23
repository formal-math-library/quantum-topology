import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.TangleComplex
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ShiftedCopies
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# The marking with one mark on each inner edge

One mark lies on each edge between crossings and none elsewhere. The variable at a slot is then
that mark or the boundary point to which the slot is joined, and an arc is left only where an edge
joins two boundary points. Also: a degree with no resolution gives a zero term of the complex and
one with a single resolution that resolution.
-/

noncomputable section

open CategoryTheory Limits MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.Marking

open MatrixFactorization

variable {b : ℕ} (D : VirtualTangleDiagram b)

/-- One mark inside each edge between two slots of crossings, and no others. -/
def onInnerEdges : Marking D where
  edgeMarks x := if x.1.isLeft && (D.edge x.1).isLeft then 1 else 0
  circleMarks _ := 0
  edgeMarks_pos x y z hy hz := by simp [hy, show D.edge (.inl y) = .inl z from hy ▸ hz]

variable {D}

lemma edgePoints_onInnerEdges_of_inner {x : DiagramEdge D} (h : x.1.isLeft)
    (h' : (D.edge x.1).isLeft) :
    ∃ m, (onInnerEdges D).edgePoints x = [X m] := by
  have he : (onInnerEdges D).edgeMarks x = 1 := by simp [onInnerEdges, h, h']
  obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 h
  obtain ⟨z, hz⟩ := Sum.isLeft_iff.1 h'
  refine ⟨.inl ⟨x, ⟨0, he.symm ▸ Nat.one_pos⟩⟩, List.ext_getElem ?_ fun i h₁ h₂ => ?_⟩
  · simp [edgePoints, endPoint, hy, hy ▸ hz, he]
  · have hi : i = 0 := by simpa using h₂
    subst hi
    simp [edgePoints, endPoint, hy, hy ▸ hz]

lemma edgePoints_onInnerEdges_of_outer {x : DiagramEdge D}
    (h : ¬(x.1.isLeft ∧ (D.edge x.1).isLeft)) :
    (onInnerEdges D).edgePoints x =
      (onInnerEdges D).endPoint x.1 ++ (onInnerEdges D).endPoint (D.edge x.1) := by
  have he : (onInnerEdges D).edgeMarks x = 0 := by
    simp only [onInnerEdges]
    rw [if_neg]
    simpa using h
  have hl : List.ofFn (fun k => (X (.inl ⟨x, k⟩) : (onInnerEdges D).Ring)) = [] := by
    rw [List.ofFn_eq_nil_iff, he]
  rw [edgePoints, hl, List.append_nil]

/-- The variable at a slot: the mark of its edge, or the boundary point at the other end. -/
lemma rename_slotVariable_onInnerEdges {ι : Type} (f : (onInnerEdges D).InternalMark → ι) {u : ι}
    (hf : ∀ m, f m = u) (y : Fin D.numCrossings × Fin 4) :
    rename f ((onInnerEdges D).slotVariable y) =
      Sum.elim (fun _ => (X u : MvPolynomial ι (MvPolynomial (Fin b) ℚ))) (fun i => C (X i))
        (D.edge (.inl y)) := by
  have hX : ∀ m, rename f (X m : (onInnerEdges D).Ring) = X u := fun m => by rw [rename_X, hf]
  unfold slotVariable
  split
  · next h =>
    rcases hz : D.edge (.inl y) with z | i
    · obtain ⟨m, hm⟩ := edgePoints_onInnerEdges_of_inner (x := ⟨.inl y, h⟩) rfl
        (congrArg Sum.isLeft hz)
      simp [hm, hX]
    · have hp := edgePoints_onInnerEdges_of_outer (x := ⟨.inl y, h⟩) (by simp [hz])
      simp [hp, endPoint, hz]
  · next h =>
    have key : ∀ x : DiagramEdge D, D.edge x.1 = .inl y →
        rename f (((onInnerEdges D).edgePoints x).getLast ((onInnerEdges D).edgePoints_ne_nil x)) =
          Sum.elim (fun _ => (X u : MvPolynomial ι (MvPolynomial (Fin b) ℚ))) (fun i => C (X i))
            x.1 := by
      intro x he
      rcases hx : x.1 with z | i
      · obtain ⟨m, hm⟩ := edgePoints_onInnerEdges_of_inner (x := x) (by rw [hx]; rfl)
          (by rw [he]; rfl)
        simp [hm, hX]
      · have hp := edgePoints_onInnerEdges_of_outer (x := x) (by simp [hx])
        simp [hp, endPoint, hx, show D.edge (.inr i) = .inl y from hx ▸ he]
    exact key _ (D.edge_edge _)

/-- With every boundary point joined to a crossing and no free circle there is no arc. -/
lemma arcs_onInnerEdges (hb : ∀ i, (D.edge (.inr i)).isLeft) (hc : D.numFreeCircles = 0) :
    (onInnerEdges D).arcs = [] := by
  have hin : ∀ x : DiagramEdge D, (onInnerEdges D).edgeArcs x = [] := fun x => by
    rcases hx : x.1 with y | i
    · rcases hz : D.edge x.1 with z | j
      · obtain ⟨m, hm⟩ := edgePoints_onInnerEdges_of_inner (x := x) (by rw [hx]; rfl)
          (by rw [hz]; rfl)
        simp [edgeArcs, hm]
      · have hp := edgePoints_onInnerEdges_of_outer (x := x) (by simp [hz])
        simp [edgeArcs, hp, endPoint, hx, hx ▸ hz]
    · obtain ⟨z, hz⟩ := Sum.isLeft_iff.1 (hb i)
      have hp := edgePoints_onInnerEdges_of_outer (x := x) (by simp [hx])
      simp [edgeArcs, hp, endPoint, hx, hz]
  simp only [arcs, List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
  exact ⟨fun x _ => hin x, fun f _ => (hc ▸ f).elim0⟩

variable {n : ℕ} {ε : Fin b → Bool} (μ : Marking D) (hε : D.isInward = ε)

/-- A homological degree without resolutions gives a zero term. -/
lemma isZero_chainsObj {i : ℤ} (h : IsEmpty (μ.Summand n i)) :
    IsZero (μ.chainsObj n hε i) := by
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  have h0 : 𝟙 (μ.chains n hε i) = 0 :=
    MatrixFactorization.hom_ext (LinearMap.ext fun v => funext fun x => h.elim x)
  exact ((CategoryTheory.Quotient.functor _).map_id _).symm.trans
    (congrArg (CategoryTheory.Quotient.functor _).map h0)

/-- A degree with a single resolution has that resolution as its term. -/
def chainsIsoSummand {i : ℤ} (x : μ.Summand n i) (h : ∀ y, y = x) :
    μ.chains n hε i ≅ μ.summand n hε i x :=
  @piUniqueIso _ _ _ _ _ ⟨⟨x⟩, h⟩ _

lemma chainsIsoSummand_hom_apply {i : ℤ} (x : μ.Summand n i) (h : ∀ y, y = x)
    (v : (μ.chains n hε i).Carrier) : (μ.chainsIsoSummand hε x h).hom.1 v = v x := rfl

lemma chainsIsoSummand_inv_apply {i : ℤ} (x : μ.Summand n i) (h : ∀ y, y = x)
    (v : (μ.summand n hε i x).Carrier) : (μ.chainsIsoSummand hε x h).inv.1 v x = v :=
  LinearMap.congr_fun (congrArg Subtype.val (μ.chainsIsoSummand hε x h).inv_hom_id) v

end Canon.LinkHomology.KhovanovRozansky.Marking
