import Canon.Lemmas.TuraevViro.CellUnit
import Canon.TuraevViro.StateSumInvariant

/-!
# Manifolds labelled by the unit object

When every edge is labelled by the unit object, the local invariant of every 3-cell and the vector
of the manifold are the products of the colours of the empty graph.

## Main results

* `TuraevViro.CombinatorialThreeManifold.sidePairing_unitColour`, `labelledInvariant_unit`.
-/

universe w v u

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [PivotalCategoryB C] [IsFusion k C]

/-- The evaluation of an interior 2-cell on the colours of the empty graph is one. -/
theorem sidePairing_unitColour (i : Σ p, M.Face p) (h : M.partner b i ≠ i) :
    M.sidePairing o b (fun _ => 𝟙_ C) k i h (M.unitColour o b i)
      (M.unitColour o b (M.partner b i)) = 1 := by
  have key : ∀ {A A' : C} (e : A = A') (f : 𝟙_ C ⟶ A), HEq (f ≫ eqToHom e) f := by
    rintro A A' rfl f
    simp
  have hw : (walk (M.sphere (M.partner b i).1) ((b.1 _).1 (M.partner b i).2)).map
        (o.onCell (M.partner b i).1).1 =
      (walk (M.sphere i.1).mirror ((mirrorBase (M.sphere i.1) (b.1 i.1)).1 i.2)).map
        (mirrorOrientation (M.sphere i.1) (o.onCell i.1)).1 := by
    have h₁ : (M.sides b (M.partner b i)).map o.1 =
        (walk (M.sphere (M.partner b i).1) ((b.1 _).1 (M.partner b i).2)).map
          (o.onCell (M.partner b i).1).1 := by
      rw [M.sides_eq_map_walk, List.map_map]
      rfl
    rw [← h₁, M.sides_partner b h]
    change _ = (walk (M.sphere i.1).mirror ((M.sphere i.1).rot _)).map _
    rw [walk_mirror_rot (M.sphere i.1) (M' := (M.sphere i.1).mirror) rfl rfl, List.map_map,
      List.map_map]
    have hd : ∀ d ∈ (M.sides b i).reverse, (o.1 ∘ M.glue) d = !o.1 d := fun d hd =>
      o.2.2 d (M.isInterior_of_mem_sides b h (List.mem_reverse.1 hd))
    rw [List.map_congr_left hd, M.sides_eq_map_walk, ← List.map_reverse, List.map_map]
    exact congrArg (fun g => List.map g _) (funext fun d => (o.2.1 ⟨i.1, d⟩).symm)
  have hφ : (M.unitColour o b (M.partner b i) : _ ⟶ _) ≫
        eqToHom (M.partnerWord_eq o b (fun _ => 𝟙_ C) h) =
      (unitWordIso (mirrorOrientation (M.sphere i.1) (o.onCell i.1)).1
        (walk (M.sphere i.1).mirror ((mirrorBase (M.sphere i.1) (b.1 i.1)).1 i.2))).inv :=
    eq_of_heq ((key _ _).trans (heq_unitWordIso_congr hw))
  change faceDuality (M.sphere i.1) (o.onCell i.1) k (fun _ => 𝟙_ C) (b.1 i.1) i.2
    (M.unitColour o b (M.partner b i) ≫ eqToHom _) _ = 1
  exact (congrArg (fun y => faceDuality (M.sphere i.1) (o.onCell i.1) k (fun _ => 𝟙_ C)
    (b.1 i.1) i.2 y (M.unitColour o b i)) hφ).trans (faceDuality_unit k _ _ _ _)

end TuraevViro.CombinatorialThreeManifold

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)

/-- With unit labels the vector of the manifold is the product of the colours of the empty
graph. -/
theorem labelledInvariant_unit :
    M.labelledInvariant k o b (fun _ => 𝟙_ C) =
      ⨂ₜ[k] t : M.BoundaryFace, M.unitColour o b t.1 := by
  have := fun i : Σ p, M.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1
      (M.cellLabel (fun _ => 𝟙_ C) i.1) i.2)
  obtain ⟨S⟩ := M.nonempty_sideChoice b
  let _ : Fintype M.Cell := Fintype.ofFinite M.Cell
  unfold labelledInvariant
  simp only [cellVector_unit]
  rw [PiTensorProduct.sigmaProd_tprod, M.contractInterior_tprod b k o _ S,
    finprod_eq_one_of_forall_eq_one, one_smul]
  exact fun s => M.sidePairing_unitColour o b k s.1 _

end TuraevViro.CombinatorialThreeManifold
