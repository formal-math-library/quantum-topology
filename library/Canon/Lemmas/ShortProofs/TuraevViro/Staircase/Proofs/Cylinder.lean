/-
The operator of the cylinder absorbs a triangulated identity class.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.Proofs.AbsorbedCylinder
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.Proofs.Push
import Canon.TuraevViro.ExtendedTheory.Proofs.Values

/-!
# The cylinder over a triangulation without chords

Every layer of the collapsed staircase over a triangulation without chords acts as the operator
of the vertex it moves, so the operator of the cylinder absorbs the state sum of the cylinder
that the staircase triangulates.

## Main results

* `ShortProofs.TuraevViroExtended.exists_cylinder_absorbed`: for every surface between circles.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory BordismB TensorCat _root_.TuraevViro

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- **Over a triangulation without chords some triangulated cylinder is absorbed** by the
operator of the cylinder, whatever the colours of the discs. -/
theorem exists_cylinder_absorbed (hD₀ : D.1 ≠ 0) {n : ℕ}
    {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    (T : SurfaceTriangulation false f (markedPoint n)) (hT : T.IsChordFree) :
    ∃ (W : TwoBordism f f) (K : CobordismTriangulation W T T),
      TwoBordism.Class.mk W = 𝟙 f ∧ ∀ Y : Fin n → Center C,
        T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
          T.closure.projector k Y ⟨r.1, r.2.1⟩ :=
  exists_absorbed_cylinder k T r D hD₀ hT fun Y _ he => layerEnds_stateSum k Y ⟨r.1, r.2.1⟩ D he

/-- Hence the operator of the cylinder absorbs the state sum of every triangulated identity
class. -/
theorem projector_comp_map_identityClass (hD₀ : D.1 ≠ 0) {n : ℕ}
    {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    {W : TwoBordism f f} (h : TwoBordism.Class.mk W = 𝟙 f)
    {T : SurfaceTriangulation false f (markedPoint n)} (K : CobordismTriangulation W T T)
    (Y : Fin n → Center C) :
    T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
      T.closure.projector k Y ⟨r.1, r.2.1⟩ :=
  projector_comp_map_of_identityClass hD₀
    (fun T hT => exists_cylinder_absorbed r D hD₀ T hT) h K Y

end ShortProofs.TuraevViroExtended

end
