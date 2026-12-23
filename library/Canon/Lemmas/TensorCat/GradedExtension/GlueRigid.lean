/-
Rigidity of the monoidal category of gluing data.
-/
import Canon.Lemmas.CategoryTheory.DualOfRetractUnit
import Canon.Lemmas.CategoryTheory.ExactPairingBiproduct
import Canon.Lemmas.TensorCat.GradedExtension.GlueMonoidal
import Canon.Lemmas.TensorCat.GradedExtension.GlueSemisimple

/-!
# Rigidity of glued bimodule categories

Over a fusion category the unit of the glued category is a retract of a product from any two
inverse degrees, and tensoring has right adjoints, so the glued category is rigid as soon as the
families of degree one have duals.

* `TensorCat.GluingData.nonempty_rigidCategory`: the glued category is rigid.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  [Finite G] {M : G → FinBimodCat k C C}

namespace GluingData

variable (Γ : GluingData M)

/-- The unit is a retract of a product from inverse degrees. -/
theorem exists_retract_unit_tensor (hC : IsFusion k C.carrier) {g h : G} (p : g * h = 1) :
    ∃ (W : (M g).carrier) (Y : (M h).carrier),
      Nonempty (Retract (𝟙_ Γ.Total) ((Γ.single g).obj W ⊗ (Γ.single h).obj Y)) := by
  obtain ⟨W, Y, ⟨r⟩⟩ := Γ.nonempty_retract_box hC p Γ.idem
  exact ⟨W, Y, ⟨(r.map (Γ.single 1)).trans (Retract.ofIso (Γ.singleTensorIso p W Y))⟩⟩

variable {Γ}

/-- An object of degree `g` has a right dual when those of degree one have one. -/
theorem nonempty_hasRightDual_single (hC : IsFusion k C.carrier)
    (hone : ∀ x : (M 1).carrier, Nonempty (HasRightDual ((Γ.single 1).obj x))) (g : G)
    (y : (M g).carrier) : Nonempty (HasRightDual ((Γ.single g).obj y)) := by
  obtain ⟨V, W, ⟨r⟩⟩ := Γ.exists_retract_unit_tensor hC (inv_mul_cancel g)
  obtain ⟨W', V', ⟨r'⟩⟩ := Γ.exists_retract_unit_tensor hC (mul_inv_cancel g)
  obtain ⟨d⟩ := hone (Γ.box (mul_inv_cancel g) y V)
  obtain ⟨d'⟩ := hone (Γ.box (inv_mul_cancel g) V' y)
  have : HasRightDual ((Γ.single g).obj y ⊗ (Γ.single g⁻¹).obj V) :=
    @HasRightDual.mk _ _ _ _ _
      (exactPairingCongrLeft (X' := (Γ.single 1).obj (Γ.box (mul_inv_cancel g) y V))
        (Y := d.rightDual)
        (Γ.singleTensorIso (mul_inv_cancel g) y V).symm)
  have : HasRightDual ((Γ.single g⁻¹).obj V' ⊗ (Γ.single g).obj y) :=
    @HasRightDual.mk _ _ _ _ _
      (exactPairingCongrLeft (X' := (Γ.single 1).obj (Γ.box (inv_mul_cancel g) V' y))
        (Y := d'.rightDual)
        (Γ.singleTensorIso (inv_mul_cancel g) V' y).symm)
  exact nonempty_hasRightDual_of_retract_unit
    (Γ.exists_rightAdjoint_tensor hC ((Γ.single g).obj y)).2 r r'

/-- An object of degree `g` has a left dual when those of degree one have one. -/
theorem nonempty_hasLeftDual_single (hC : IsFusion k C.carrier)
    (hone : ∀ x : (M 1).carrier, Nonempty (HasLeftDual ((Γ.single 1).obj x))) (g : G)
    (y : (M g).carrier) : Nonempty (HasLeftDual ((Γ.single g).obj y)) := by
  obtain ⟨V, W, ⟨r⟩⟩ := Γ.exists_retract_unit_tensor hC (inv_mul_cancel g)
  obtain ⟨W', V', ⟨r'⟩⟩ := Γ.exists_retract_unit_tensor hC (mul_inv_cancel g)
  obtain ⟨d⟩ := hone (Γ.box (mul_inv_cancel g) y V)
  obtain ⟨d'⟩ := hone (Γ.box (inv_mul_cancel g) V' y)
  have : HasLeftDual ((Γ.single g).obj y ⊗ (Γ.single g⁻¹).obj V) :=
    @HasLeftDual.mk _ _ _ _ _
      (exactPairingCongrRight (Y' := (Γ.single 1).obj (Γ.box (mul_inv_cancel g) y V))
        (X := d.leftDual)
        (Γ.singleTensorIso (mul_inv_cancel g) y V).symm)
  have : HasLeftDual ((Γ.single g⁻¹).obj V' ⊗ (Γ.single g).obj y) :=
    @HasLeftDual.mk _ _ _ _ _
      (exactPairingCongrRight (Y' := (Γ.single 1).obj (Γ.box (inv_mul_cancel g) V' y))
        (X := d'.leftDual)
        (Γ.singleTensorIso (inv_mul_cancel g) V' y).symm)
  exact nonempty_hasLeftDual_of_retract_unit
    (Γ.exists_rightAdjoint_tensor hC ((Γ.single g).obj y)).1 r r'

/-- The glued category is rigid when the families of degree one have duals. -/
theorem nonempty_rigidCategory (hC : IsFusion k C.carrier)
    (hr : ∀ x : (M 1).carrier, Nonempty (HasRightDual ((Γ.single 1).obj x)))
    (hl : ∀ x : (M 1).carrier, Nonempty (HasLeftDual ((Γ.single 1).obj x))) :
    Nonempty (RigidCategory Γ.Total) := by
  obtain ⟨I, _, d, x, -, -, -, hdec⟩ := Γ.exists_simple_family hC
  refine nonempty_rigidCategory_of_decomposition (fun i => (Γ.single (d i)).obj (x i))
    (fun i => nonempty_hasRightDual_single hC hr _ _)
    (fun i => nonempty_hasLeftDual_single hC hl _ _) fun Y => ?_
  obtain ⟨n, c, b, ⟨hb⟩, ⟨e⟩⟩ := hdec Y
  refine ⟨n, c, fun i => b.ι i ≫ e.inv, fun i => e.hom ≫ b.π i, fun i => ?_, fun i j h => ?_, ?_⟩
  · simp
  · simp [bicone_ι_π_ne b h]
  · calc ∑ i, (e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv
        = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
          simp [Preadditive.comp_sum, Preadditive.sum_comp]
      _ = 𝟙 Y := by rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]

end GluingData

end TensorCat

end
