/-
The components of a pattern.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cost

/-!
# Components of patterns

The points joined to one point make a part, and this part is connected. The signed numbers of a
part are those of its points.

## Main results

* `PatternedComplex.Pattern.isPartition_component`,
  `PatternedComplex.Pattern.isConnected_component`.
* `PatternedComplex.Pattern.signedCount_part`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern} {keep : Point P.count → Prop}

open Classical in
/-- The signed numbers of a part. -/
theorem signedCount_part (h : P.IsPartition keep) (s : Point P.count → Bool) (d : Fin C.size) :
    (part h).signedCount (s ∘ oldPoint keep) d =
      ∑ i : Fin (P.count d) with keep ⟨d, i⟩, sideSign (s ⟨d, i⟩) := by
  show ∑ i : Fin (partCount keep d),
    sideSign (s ⟨d, (keptNumbers keep d).orderEmbOfFin rfl i⟩) = _
  conv_rhs => rw [show (Finset.univ.filter fun i : Fin (P.count d) => keep ⟨d, i⟩) =
      keptNumbers keep d by ext; simp [keptNumbers],
    ← Finset.image_orderEmbOfFin_univ (keptNumbers keep d) rfl,
    Finset.sum_image fun a _ b _ e => ((keptNumbers keep d).orderEmbOfFin rfl).injective e]
  rfl

/-- The set of points joined to a point is a union of components. -/
theorem isPartition_component (p : Point P.count) : P.IsPartition fun q =>
    Relation.EqvGen (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q where
  arc _ := ⟨fun e => .trans _ _ _ e (.symm _ _ (.rel _ _ (Or.inl rfl))),
    fun e => .trans _ _ _ e (.rel _ _ (Or.inl rfl))⟩
  flip _ := ⟨fun e => .trans _ _ _ e (.symm _ _ (.rel _ _ (Or.inr (Or.inl rfl)))),
    fun e => .trans _ _ _ e (.rel _ _ (Or.inr (Or.inl rfl)))⟩
  glue _ := ⟨fun e => .trans _ _ _ e (.symm _ _ (.rel _ _ (Or.inr (Or.inr rfl)))),
    fun e => .trans _ _ _ e (.rel _ _ (Or.inr (Or.inr rfl)))⟩

/-- A component is connected. -/
theorem isConnected_component (p : Point P.count) :
    (part (P.isPartition_component p)).IsConnected := by
  set R := fun x y : Point P.count => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x
  set h := P.isPartition_component p
  intro a b
  suffices ∀ x y, Relation.EqvGen R x y → (Relation.EqvGen R p x ↔ Relation.EqvGen R p y) ∧
      ∀ u v, oldPoint (Relation.EqvGen R p) u = x → oldPoint (Relation.EqvGen R p) v = y →
        Relation.EqvGen (fun x y => y = (part h).arc x ∨ y = (part h).flipPoint x ∨
          y = (part h).gluePoint x) u v from
    (this _ _ (.trans _ _ _ (.symm _ _ (keep_oldPoint _ a)) (keep_oldPoint _ b))).2 a b rfl rfl
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
    refine ⟨⟨fun e => .trans _ _ _ e (.rel _ _ hxy), fun e => .trans _ _ _ e (.symm _ _
      (.rel _ _ hxy))⟩, fun u v hu hv => .rel _ _ ?_⟩
    subst hu
    rcases hxy with rfl | rfl | rfl
    · exact Or.inl (oldPoint_injective _ (hv.trans (oldPoint_partArc h u).symm))
    · exact Or.inr (Or.inl (oldPoint_injective _ (hv.trans (oldPoint_flipPoint h u).symm)))
    · exact Or.inr (Or.inr (oldPoint_injective _ (hv.trans (oldPoint_gluePoint h u).symm)))
  | refl x =>
    exact ⟨Iff.rfl, fun u v hu hv => oldPoint_injective _ (hu.trans hv.symm) ▸ .refl _⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun u v hu hv => .symm _ _ (ih.2 v u hv hu)⟩
  | trans x y z _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun u v hu hv => ?_⟩
    obtain ⟨w, hw⟩ := exists_oldPoint _ (ih.1.1 (hu ▸ keep_oldPoint _ u))
    exact .trans _ _ _ (ih.2 u w hu hw) (ih'.2 w v hw hv)

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
