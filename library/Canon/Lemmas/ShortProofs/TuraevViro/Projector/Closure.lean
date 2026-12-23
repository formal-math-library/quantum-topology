/-
The cylinder projector of a triangulated surface closed by discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.AnyCharacteristic
import Canon.TensorCat.GlobalDimension
import Canon.TuraevViro.Extended.Projector

/-!
# The projector of a triangulated extended surface

For a spherical fusion category of nonzero dimension over an algebraically closed field: the
operator of the cylinder over a closed-up triangulated surface is idempotent and commutes with
the maps induced by morphisms of colours, so these maps preserve its image.

## Main results

* `ShortProofs.TuraevViroExtended.projector_comp_self`: the operator is idempotent.
* `ShortProofs.TuraevViroExtended.colourMap_comp_projector`: it is natural in the colours.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat TuraevViro StringNet

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A square root of a nonzero dimension witnesses that the dimension of the category is not
zero. -/
theorem categoryDim_ne_zero {D : k} (hD : IsGlobalDimension k C D) (hD₀ : D ≠ 0) :
    PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0 := by
  rw [PivotalCategoryB.categoryDim, ← hD]
  exact pow_ne_zero 2 hD₀

/-- The operator of the cylinder over a triangulated surface with discs is idempotent. -/
theorem projector_comp_self
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (Y : ι → Center C) : S.projector k Y r ∘ₗ S.projector k Y r = S.projector k Y r :=
  cylinder_comp_self k S.toMap S.orientation S.base hdim (S.colours Y) r

/-- The image of the operator of the cylinder consists of the vectors that it fixes. -/
theorem mem_range_projector_iff
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (Y : ι → Center C) (x : S.space k Y) :
    x ∈ LinearMap.range (S.projector k Y r) ↔ S.projector k Y r x = x := by
  refine ⟨?_, fun h => ⟨x, h⟩⟩
  rintro ⟨y, rfl⟩
  exact LinearMap.congr_fun (projector_comp_self k S r hdim Y) y

/-- The maps of morphisms of colours commute with the operators of the cylinder. -/
theorem colourMap_comp_projector {Y Y' : ι → Center C} (g : ∀ j, Y j ⟶ Y' j) :
    S.colourMap k g ∘ₗ S.projector k Y r = S.projector k Y' r ∘ₗ S.colourMap k g :=
  extendedStateSpaceMap_comp_cylinder k S.toMap S.orientation S.base (Y := S.colours Y)
    (Y' := S.colours Y') (fun f => match f with | .inl _ => PUnit.unit | .inr j => g j) r

/-- The maps of morphisms of colours preserve the image of the operator of the cylinder. -/
theorem colourMap_mem_range_projector {Y Y' : ι → Center C} (g : ∀ j, Y j ⟶ Y' j)
    {x : S.space k Y} (hx : x ∈ LinearMap.range (S.projector k Y r)) :
    S.colourMap k g x ∈ LinearMap.range (S.projector k Y' r) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨S.colourMap k g y, (LinearMap.congr_fun (colourMap_comp_projector k S r g) y).symm⟩

end ShortProofs.TuraevViroExtended
