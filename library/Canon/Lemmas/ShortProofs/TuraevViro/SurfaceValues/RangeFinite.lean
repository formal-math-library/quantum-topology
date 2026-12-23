/-
The values of triangulated surfaces are finite dimensional.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeBijective

/-!
# Finite dimension of the values of triangulated surfaces

The image of the operator of the cylinder over a closed triangulated surface with coloured discs
lies in its state space, which is finite dimensional.

## Main results

* `ShortProofs.TuraevViroExtended.finiteDimensional_projectorRange`: the image is finite
  dimensional.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat TuraevViro

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **The values of a triangulated surface are finite dimensional.** -/
theorem finiteDimensional_projectorRange {N : ℕ} {ι : Type} [Fintype ι]
    {K : PreAbstractSimplicialComplex (Fin N)} {P : Set (Fin 3 → Fin N)} {v : ι → Fin N}
    (S : DiscClosure K P v) (Y : ι → Center C)
    (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    FiniteDimensional k (LinearMap.range (S.projector k Y r)) := by
  classical
  let _ : Fintype (TensorCat.SimpleClass C) :=
    @Fintype.ofFinite _ (TensorCat.SimpleClass.finite_of_isFiniteAbelian k C)
  have : ∀ A B : C, Module.Finite k (A ⟶ B) := IsLocallyFinite.finite_hom (k := k)
  let _ : Fintype K.OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype K.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  have := (finite_and_finrank_extendedStateSpace k S.orientation S.base (S.colours Y)).1
  exact inferInstance

end ShortProofs.TuraevViroExtended

end
