import Canon.Lemmas.TensorCat.STilde

/-!
# The matrix `S̃` does not depend on the choices

The entries of the matrix `S̃` of a braided fusion category are defined on representatives of the
classes of simple objects, with isomorphisms of these objects with their double duals.  All choices
give the same entries.

## Main results

* `TensorCat.sTildeMatrix_eq_sTildeOf`
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]

/-- The entry of the matrix `S̃` at two classes is the number `s̃_{X,Y}`, for any objects `X` and
`Y` in these classes and any isomorphisms of them with their double duals. -/
theorem sTildeMatrix_eq_sTildeOf (a b : SimpleClass C) {X Y : C} (eX : a.out ≅ X) (eY : b.out ≅ Y)
    (ψX : X ≅ ((Xᘁ : C)ᘁ : C)) (ψY : Y ≅ ((Yᘁ : C)ᘁ : C)) :
    sTildeMatrix k C a b = sTildeOf k ψX ψY := by
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : Simple X := Simple.of_iso eX.symm
  have : Simple Y := Simple.of_iso eY.symm
  let _ : ExactPairing (Yᘁ : C) Y := exactPairingCongrRight ψY
  obtain ⟨m, hm⟩ := hsplit a.out inferInstance (Pivotal.encircle Y (Yᘁ : C) a.out)
  obtain ⟨d, hd⟩ := exists_eq_smul_id_of_surjective_algebraMap
    (IsTensor.unit_end (k := k) (C := C)).2 (Pivotal.rightTrace Y (Yᘁ : C) (𝟙 Y))
  rw [sTildeMatrix_eq_div k a b eY hm hd, sTildeOf_eq_div_of_simple k hsplit ψX ψY (Iso.refl Y)
    (Pivotal.encircle_eq_smul_of_iso Y (Yᘁ : C) eX hm) hd]

end TensorCat
