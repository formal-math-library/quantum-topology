/-
The map of a relative complex commutes with the operators of the cylinders.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Closure
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.CommonVertex
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.OneSided
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.VertexProduct

/-!
# The state sum maps commute with the operators of the cylinders

The operator of the cylinder over a surface is the product of the operators of its vertices, and
these are combinations of loops.  A loop at a common vertex commutes with the map of a relative
complex, and a loop at a vertex of one surface alone is its dimension on the map.

## Main results

* `ShortProofs.TuraevViroExtended.projector_comp_map`: the projectors intertwine with the map.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StringNet
open _root_.TuraevViro (DiscClosure RelativeComplex)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n n' m : ℕ} {ι : Type} [Fintype ι] {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {L : PreAbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)}

/-- **The state sum map of a relative complex commutes with the operators of the cylinders** over
its two surfaces, for nonzero `D`. -/
theorem projector_comp_map (W : RelativeComplex S S' L Q) (Y : ι → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0) :
    S'.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ W.map k Y r D =
      W.map k Y r D ∘ₗ S.projector k Y ⟨r.1, r.2.1⟩ := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hdim := categoryDim_ne_zero k D.2 hD₀
  exact projector_comp_map_of_vertexOperator k Y ⟨r.1, r.2.1⟩ W hdim (W.map k Y r D)
    (fun q q' hq => vertexOperator_comp_eq_comp k S Y ⟨r.1, r.2.1⟩ S' q q' _ fun i =>
      loopOperator_comp_map_eq_comp k W Y r D hq)
    (fun q hq => comp_vertexOperator_eq_self k S Y ⟨r.1, r.2.1⟩ hdim q _ fun i =>
      map_comp_loopOperator_of_source k W Y r D i.out hq)
    (fun q' hq => vertexOperator_comp_eq_self k S' Y ⟨r.1, r.2.1⟩ hdim q' _ fun i =>
      loopOperator_comp_map_of_target k W Y r D i.out hq)

end ShortProofs.TuraevViroExtended
