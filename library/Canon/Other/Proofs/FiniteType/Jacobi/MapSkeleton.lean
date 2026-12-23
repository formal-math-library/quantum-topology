import Canon.Other.Proofs.FiniteType.Jacobi.Attach

/-!
# Changing the type of the components of the skeleton

A diagram is carried to another skeleton along a bijection of components, keeping the numbering
of the vertices on each; in particular an interval is closed into a circle, and a circle is cut
open before the vertex numbered `0`.

## Main definitions

* `Canon.FiniteType.intervalToCircle`: the bijection of components that closes an interval.
* `Canon.FiniteType.closingComponents`: the same next to any number of circles.
* `Canon.FiniteType.JacobiDiagram.mapSkeleton`: the diagram on the new skeleton.
-/

namespace Canon.FiniteType

/-- The only component of an interval, as the only component of a circle. -/
abbrev intervalToCircle : Skeleton.interval.Component ≃ Skeleton.circle.Component :=
  Equiv.sumComm (Fin 0) (Fin 1)

/-- The components of `k` circles and one interval as those of `k + 1` circles: the interval
becomes the last circle and the circles keep their numbers. -/
def closingComponents (k : ℕ) :
    (⟨k, 1⟩ : Skeleton).Component ≃ (Skeleton.circles (k + 1)).Component :=
  finSumFinEquiv.trans (Equiv.sumEmpty _ _).symm

theorem closingComponents_inl (k : ℕ) (z : Fin k) :
    closingComponents k (.inl z) = .inl z.castSucc :=
  rfl

theorem closingComponents_inr (k : ℕ) (z : Fin 1) :
    closingComponents k (.inr z) = .inl (Fin.last k) :=
  congrArg Sum.inl (Fin.ext (by simp))

theorem closingComponents_zero : closingComponents 0 = intervalToCircle :=
  Equiv.ext fun x => by
    rcases x with z | z
    · exact z.elim0
    · exact (closingComponents_inr 0 z).trans
        (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _))

namespace JacobiDiagram

variable {X Y : Skeleton} {C : Type*} {L : ℕ}

/-- The place of a univalent end on the new skeleton. -/
def mapSkeletonEnd (k : X.Component → ℕ) (e : X.Component ≃ Y.Component) :
    (Σ x, Fin (k x)) ⊕ Fin L → (Σ y, Fin (k (e.symm y))) ⊕ Fin L :=
  Sum.map (fun q => ⟨e q.1, Fin.cast (by simp) q.2⟩) id

theorem mapSkeletonEnd_bijective (k : X.Component → ℕ) (e : X.Component ≃ Y.Component) :
    Function.Bijective (mapSkeletonEnd (L := L) k e) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨Function.Injective.sumMap ?_ Function.injective_id, ?_⟩
  · rintro ⟨x, p⟩ ⟨x', p'⟩ h
    obtain rfl : x = x' := e.injective (congrArg Sigma.fst h)
    have h2 : Fin.cast (by simp : k x = k (e.symm (e x))) p = Fin.cast (by simp) p' :=
      eq_of_heq (Sigma.mk.inj_iff.1 h).2
    exact congrArg (Sigma.mk x) (Fin.cast_injective _ h2)
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
    exact congrArg (· + _) (e.symm.sum_comp fun x => Fintype.card (Fin (k x))).symm

/-- The diagram with every component `x` of the skeleton replaced by the component `e x` of `Y`,
the vertices on it keeping their numbers. -/
def mapSkeleton (D : JacobiDiagram X C) (e : X.Component ≃ Y.Component) : JacobiDiagram Y C :=
  D.reboundary D.colour (mapSkeletonEnd D.numPoints e) (mapSkeletonEnd_bijective D.numPoints e)

end JacobiDiagram

end Canon.FiniteType
