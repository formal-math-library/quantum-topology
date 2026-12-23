import Canon.Lemmas.StandardForms.AnySize.OnObjectsMap

/-!
# The full sub-(∞,2)-category on two objects of a small 2-fold Segal space

For a small 2-fold Segal space the full sub-(∞,2)-category on a family with two indices is
`CobordismProgram.twoObjects`, up to the names of the indices.  So two arrows between its objects
form an adjoint pair exactly when the second is right adjoint to the first in the sense of
`CobordismProgram.IsRightAdjointArrow`.
-/

open CategoryTheory HigherCat
open HigherCat.NUpleSimplicialSpace (truncation objMap homSpaceMapOfEq)

namespace StandardForms.AnySize

/-- Two arrows between the two objects of a family in a small 2-uple simplicial space form an
adjoint pair in the full sub-(∞,2)-category on the family exactly when the second is right adjoint
to the first. -/
theorem isAdjointPair_labelledArrow_iff_small (X : NUpleSimplicialSpace.{0} 2)
    (x : ULift.{0} (Fin 2) → ((truncation 1 1).obj X).Obj)
    (f : (((truncation 1 1).obj X).homSpace (x ⟨0⟩) (x ⟨1⟩)).Obj)
    (g : (((truncation 1 1).obj X).homSpace (x ⟨1⟩) (x ⟨0⟩)).Obj) :
    AdmitsAdjoints.IsAdjointPair (onObjects X fun p => ofTruncObj X (x p))
        (labelledArrow X x ⟨0⟩ ⟨1⟩ f) (labelledArrow X x ⟨1⟩ ⟨0⟩ g) ↔
      CobordismProgram.IsRightAdjointArrow X f g := by
  have e : ∀ {a b : ((truncation 1 1).obj X).Obj}
      (u : (((truncation 1 1).obj X).homSpace a b).Obj),
      objMap (homSpaceMapOfEq ((truncation 1 1).map (𝟙 X)) rfl rfl) u = u := fun {a b} u =>
    congrArg (fun t => objMap t u) (NUpleSimplicialSpace.homSpaceMapOfEq_id a b rfl rfl)
  have hx : ∀ p : Fin 2, x ⟨p⟩ = ![x ⟨0⟩, x ⟨1⟩] p := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  constructor
  · intro h
    have := isAdjointPair_labelledArrow_map (𝟙 X) (ULift.down : ULift (Fin 2) → Fin 2)
      (x := x) (y := ![x ⟨0⟩, x ⟨1⟩]) (fun p => hx p.down) (i := ⟨0⟩) (j := ⟨1⟩) h
    exact (congrArg₂ (AdmitsAdjoints.IsAdjointPair _) (congrArg _ (e f)) (congrArg _ (e g))).mp this
  · intro h
    have := isAdjointPair_labelledArrow_map (𝟙 X) (ULift.up : Fin 2 → ULift (Fin 2))
      (x := ![x ⟨0⟩, x ⟨1⟩]) (y := x) (fun p => (hx p).symm) (i := 0) (j := 1) h
    exact (congrArg₂ (AdmitsAdjoints.IsAdjointPair _) (congrArg _ (e f)) (congrArg _ (e g))).mp this

end StandardForms.AnySize
