/-
Vertices whose bend morphisms correspond under the identification of their objects.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.BendCurves

/-!
# Common bend morphisms

The bend morphisms of two vertices can correspond under the identification of their objects. This is
a symmetric relation, and a transitive one as long as the vertex in the middle has a bend morphism.
So bend morphisms are compared in steps.

## Main definitions

* `RefinedNotions.SignedNaturality.NeckTheory.HasCommonBend`: the bend morphisms correspond.

## Main results

* `RefinedNotions.SignedNaturality.NeckTheory.HasCommonBend.symm`: the order does not matter.
* `RefinedNotions.SignedNaturality.NeckTheory.HasCommonBend.trans`: one step after another.
-/

open CategoryTheory HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherProofs.FloerNaturality
open scoped ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality.NeckTheory

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {E : PointedDiagram} {m : Fin E.k} {C : Type u}
  [Category.{v} C] {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {K : CircleTheory f m C}
  {K' : CircleTheory (E := N.model hc) f m C} (B : NeckTheory hc K K') {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hQ : IsSidedClass m S Q)
  (hR : HasReferences m Q a₀ b₀) (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀')
  (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀')
  (v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀')

/-- The identification of the objects of the two vertices carries the bend morphism of the first to
that of the second. -/
def HasCommonBend (u w : CircleVertex m f S Q a₀ b₀) : Prop :=
  ∀ (hu : u.IsGood N) (hw : w.IsGood N) g g', B.IsBendHom hB hQ' hR' hu v g →
    B.IsBendHom hB hQ' hR' hw v g' → (K.vertexIso hQ hR u w).hom ≫ g' = g

variable {B hQ hR hB hQ' hR' v} {u w z : CircleVertex m f S Q a₀ b₀}

/-- The order of the two vertices does not matter. -/
theorem HasCommonBend.symm (h : B.HasCommonBend hQ hR hB hQ' hR' v u w) :
    B.HasCommonBend hQ hR hB hQ' hR' v w u := by
  intro hw hu g g' hg hg'
  rw [← h hu hw g' g hg' hg, ← Category.assoc, K.vertexIso_comp, K.vertexIso_self]
  exact Category.id_comp g

/-- **One step after another**, if the vertex in the middle has a bend morphism. -/
theorem HasCommonBend.trans (h : B.HasCommonBend hQ hR hB hQ' hR' v u w)
    (h' : B.HasCommonBend hQ hR hB hQ' hR' v w z) {hw : w.IsGood N}
    (hg : ∃ g, B.IsBendHom hB hQ' hR' hw v g) : B.HasCommonBend hQ hR hB hQ' hR' v u z := by
  intro hu hz g₁ g₂ h₁ h₂
  obtain ⟨g, hg⟩ := hg
  rw [← h hu hw g₁ g h₁ hg, ← h' hw hz g g₂ hg h₂, ← Category.assoc, K.vertexIso_comp]

end RefinedNotions.SignedNaturality.NeckTheory
