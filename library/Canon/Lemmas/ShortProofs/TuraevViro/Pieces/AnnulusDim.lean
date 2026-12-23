/-
The dimension of the values of an annulus at simple colours.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.UnitColours
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.AnnulusValue

/-!
# The values of an annulus at simple colours

A surface whose closure by two discs is a sphere has as values the morphisms of the centre from
the unit to the product of the two colours.  For a simple colour on one disc and the dual of a
simple colour on the other this is a line when the colours agree and zero otherwise.

## Main results

* `ShortProofs.TuraevViroExtended.finrank_range_annulus`: the dimension.
-/

open CategoryTheory MonoidalCategory TensorCat StringNet TuraevViro

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

open Classical in
/-- **The dimension of the values of an annulus**: one for equal simple colours, one of them
dualised, and zero otherwise. -/
theorem finrank_range_annulus
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
    {v : ι → Fin n} (S : DiscClosure K P v) {a b : ι} (hne : a ≠ b)
    (hab : ∀ j, j = a ∨ j = b) (hS : S.toMap.HasGenus 0) (Y : ι → DrinfeldCenter C)
    (z w : SimpleClass (DrinfeldCenter C)) (ha : Y a = (HasRightDual.rightDual w.out : DrinfeldCenter C))
    (hb : Y b = z.out) :
    Module.finrank k (LinearMap.range (S.projector k (fun j => (Y j : Center C)) r)) =
      if z = w then 1 else 0 := by
  obtain ⟨Φ, -⟩ := exists_annulusValue k hdim r S hne hab hS
  rw [(Φ Y).finrank_eq, ha, hb]
  exact finrank_unit_hom_out_tensor_rightDual k hdim z w

end ShortProofs.TuraevViroExtended
