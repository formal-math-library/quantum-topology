import Canon.Lemmas.StringNet.FaceDualityUnit
import Canon.TuraevViro.CellInvariant

/-!
# The local invariant with unit labels

When the edges of a 3-cell are labelled by the unit object, its local invariant is the product of
the colours of the empty graph.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.unitColour`: the colour of the empty graph at a 2-cell.

## Main results

* `TuraevViro.CombinatorialThreeManifold.cellVector_pairing`, `cellVector_unit`.
-/

universe w v u

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)

/-- The colour of the empty graph at a 2-cell, for edges labelled by the unit object. -/
noncomputable def unitColour (i : Σ p, M.Face p) :
    M.faceColours o b (fun _ => 𝟙_ C) i :=
  (unitWordIso (o.onCell i.1).1 (walk (M.sphere i.1) ((b.1 i.1).1 i.2))).inv

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [PivotalCategoryB C] [IsFusion k C]

omit [PivotalCategoryB C] in
/-- Every colour of a 2-cell with unit labels is a multiple of the colour of the empty graph. -/
theorem exists_smul_unitColour (i : Σ p, M.Face p)
    (x : M.faceColours o b (fun _ => 𝟙_ C) i) : ∃ c : k, c • M.unitColour o b i = x := by
  let e := unitWordIso (C := C) (o.onCell i.1).1 (walk (M.sphere i.1) ((b.1 i.1).1 i.2))
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsFusion.unit_end (k := k) (C := C)) (x ≫ e.hom)
  refine ⟨c, ?_⟩
  have hx : x = (x ≫ e.hom) ≫ e.inv :=
    ((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) e.hom_inv_id).trans (Category.comp_id x))).symm
  rw [hx, ← hc, Linear.smul_comp, Category.id_comp]
  rfl

end TuraevViro.CombinatorialThreeManifold

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)

/-- The pairings of the local invariant are the evaluations of the coloured dual graph. -/
theorem cellVector_pairing (X : M.toCellGluing.MEdge → C) (p : M.Cell)
    (φ : ∀ f, 𝟙_ C ⟶ boundaryWord (M.sphere p).mirror
      (mirrorOrientation (M.sphere p) (o.onCell p)) (mirrorBase (M.sphere p) (b.1 p)).1
      (M.cellLabel X p) f) :
    PiTensorProduct.dualDistrib (⨂ₜ[k] f, M.coFaceColours k o b X p f (φ f))
        (M.cellVector k o b X p) =
      graphEvaluation k (M.sphere p).mirror (M.hasGenus_sphere p).mirror
        (mirrorOrientation (M.sphere p) (o.onCell p)) (mirrorBase (M.sphere p) (b.1 p))
        (M.cellLabel X p) φ := by
  have := fun f : M.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere p) (o.onCell p) (b.1 p).1 (M.cellLabel X p) f)
  unfold cellVector
  rw [PiTensorProduct.ofPairing_spec]
  simp

/-- With unit labels the local invariant is the product of the colours of the empty graph. -/
theorem cellVector_unit (p : M.Cell) :
    M.cellVector k o b (fun _ => 𝟙_ C) p = ⨂ₜ[k] f, M.unitColour o b ⟨p, f⟩ := by
  have := fun f : M.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere p) (o.onCell p) (b.1 p).1 (M.cellLabel (fun _ => 𝟙_ C) p) f)
  have := Fintype.ofFinite (M.Face p)
  refine PiTensorProduct.ext_of_pairing fun φ => ?_
  let u := fun f : M.Face p => M.coFaceColours k o b (fun _ => 𝟙_ C) p f
    (unitWordIso (mirrorOrientation (M.sphere p) (o.onCell p)).1
      (walk (M.sphere p).mirror ((mirrorBase (M.sphere p) (b.1 p)).1 f))).inv
  have hu : ∀ f, u f (M.unitColour o b ⟨p, f⟩) = 1 := fun f => faceDuality_unit k _ _ _ _
  have hφ : φ = fun f => φ f (M.unitColour o b ⟨p, f⟩) • u f := funext fun f => by
    refine LinearMap.ext fun x => ?_
    obtain ⟨c, rfl⟩ := M.exists_smul_unitColour o b k ⟨p, f⟩ x
    simp [hu]
  rw [hφ, MultilinearMap.map_smul_univ, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
  refine congrArg _ ?_
  refine (M.cellVector_pairing k o b (fun _ => 𝟙_ C) p _).trans ?_
  rw [PiTensorProduct.dualDistrib_apply]
  refine Eq.trans ?_ (Finset.prod_eq_one fun f _ => hu f).symm
  exact (existsUnique_sphereFunctional k (M.hasGenus_sphere p).mirror
    (isTrivialNet_emptyNet k (C := C) (M.sphere p).mirror
      (mirrorOrientation (M.sphere p) (o.onCell p))
      (mirrorBase (M.sphere p) (b.1 p)).1)).exists.choose_spec

end TuraevViro.CombinatorialThreeManifold
