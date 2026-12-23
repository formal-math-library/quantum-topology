/-
The centre of the representations of a finite group: invertible objects given by central elements.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Central elements in the centre of the representations

For a finite group `G` and a central element `z`, the unit representation with the half-braiding
`ρ(z)` is an object of the Drinfeld centre, and tensored with the functions on `G` it is a module
over that algebra. A Drinfeld centre of an idempotent complete category is idempotent complete.
-/

noncomputable section

namespace TensorCat.CenterFlux

open CategoryTheory MonoidalCategory

universe v w u

section Example

variable (k : Type v) [Field k] (G : Type v) [Group G] [Finite G]

/-- The embedding of the representations in their centre is braided. -/
@[instance_reducible]
def braidedOfBraided : (Center.ofBraided (Rep.FinDim k G)).Braided where
  braided X Y := Center.ext _ _
    (show 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 (Y ⊗ X) by
      rw [Category.id_comp, Category.comp_id])

variable {k G} (z : G) (hz : ∀ h : G, z * h = h * z)

/-- A central element acts on every representation by an automorphism. -/
def centralActIso (U : Rep.FinDim k G) : U ≅ U where
  hom := ObjectProperty.homMk (Rep.ofHom ⟨U.obj.ρ z, fun h => by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, hz]⟩)
  inv := ObjectProperty.homMk (Rep.ofHom ⟨U.obj.ρ z⁻¹, fun h => by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul]
    exact congrArg _ (by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hz, mul_inv_cancel_right])⟩)
  hom_inv_id := ObjectProperty.hom_ext _ (Rep.hom_ext (Representation.IntertwiningMap.ext
    (LinearMap.ext fun x => U.obj.ρ.inv_self_apply z x)))
  inv_hom_id := ObjectProperty.hom_ext _ (Rep.hom_ext (Representation.IntertwiningMap.ext
    (LinearMap.ext fun x => U.obj.ρ.self_inv_apply z x)))

omit [Finite G] in
/-- The half-braiding by `z` at a tensor product acts on both factors. -/
theorem fluxObj_monoidal_tmul (U V : Rep.FinDim k G) (c : k) (u : U.obj.V) (w : V.obj.V) :
    (TensorProduct.map (U.obj.ρ z) (V.obj.ρ z) (c • (u ⊗ₜ[k] w))) ⊗ₜ[k] (1 : k) =
      (TensorProduct.assoc k U.obj.V V.obj.V k).symm
        (U.obj.ρ z (c • u) ⊗ₜ[k] (V.obj.ρ z ((1 : k) • w) ⊗ₜ[k] (1 : k))) := by
  simp [TensorProduct.smul_tmul']

omit [Finite G] in
/-- The half-braiding by `z` is natural. -/
theorem fluxObj_naturality_tmul {U V : Rep.FinDim k G} (f : U ⟶ V) (c : k) (x : U.obj.V) :
    V.obj.ρ z (c • f.hom.hom.toLinearMap x) ⊗ₜ[k] (1 : k) =
      f.hom.hom.toLinearMap (U.obj.ρ z (c • x)) ⊗ₜ[k] (1 : k) := by
  rw [← map_smul]
  exact congrArg (· ⊗ₜ[k] (1 : k)) (f.hom.hom.isIntertwining _ _ z _).symm

/-- The unit object with the half-braiding given by a central element `z`. -/
def fluxObj : Center (Rep.FinDim k G) :=
  ⟨𝟙_ _,
    { β := fun U => λ_ U ≪≫ centralActIso z hz U ≪≫ (ρ_ U).symm
      monoidal := fun U V => by
        apply ObjectProperty.hom_ext
        refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun c x => ?_))
        induction x using TensorProduct.induction_on with
        | zero => exact (congrArg _ (TensorProduct.tmul_zero _ _)).trans ((map_zero _).trans
            ((congrArg _ (TensorProduct.tmul_zero _ _)).trans (map_zero _)).symm)
        | tmul u w => exact fluxObj_monoidal_tmul z U V (show k from c) u w
        | add p q hp hq =>
          exact (congrArg _ (TensorProduct.tmul_add c p q)).trans ((map_add _ _ _).trans (((congrArg₂ (· + ·) hp hq).trans (map_add _ _ _).symm).trans
              (congrArg _ (TensorProduct.tmul_add c p q).symm)))
      naturality := fun {U V} f => by
        apply ObjectProperty.hom_ext
        refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun c x => ?_))
        exact fluxObj_naturality_tmul z f (show k from c) x }⟩

/-- The image of the functions on `G` in the centre, as an algebra. -/
abbrev algebra : Mon (Center (Rep.FinDim k G)) :=
  (Center.ofBraided (Rep.FinDim k G)).mapMon.obj
    (@Mon.mk _ _ _ (Rep.FinDim.funAlgebra k G) (Rep.FinDim.funAlgebraMonObj k G))

/-- The algebra tensored with the unit object half-braided by `z`. -/
def fluxModule : Mod (Center (Rep.FinDim k G)) (algebra (k := k) (G := G)).X where
  X := algebra.X ⊗ fluxObj z hz
  mod :=
    { smul := (α_ _ _ _).inv ≫ MonObj.mul (X := algebra.X) ▷ fluxObj z hz
      one_smul := by
        change MonObj.one (X := algebra.X) ▷ (algebra.X ⊗ fluxObj z hz) ≫ _ = (λ_ _).hom
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
        monoidal
      mul_smul := by
        change MonObj.mul (X := algebra.X) ▷ (algebra.X ⊗ fluxObj z hz) ≫ _ =
          (α_ _ _ _).hom ≫ algebra.X ◁ ((α_ _ _ _).inv ≫ MonObj.mul (X := algebra.X) ▷ _) ≫ _
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
        monoidal }

/-- The action on the module given by `z` multiplies the functions. -/
theorem fluxModule_smul_apply (a b : G → k) (c : k) :
    (Center.Hom.f (ModObj.smul (M := (algebra (k := k) (G := G)).X)
        (X := (fluxModule z hz).X))).hom.hom.toLinearMap (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      ((a * b : G → k) ⊗ₜ[k] c) := by
  change (Center.Hom.f ((α_ algebra.X algebra.X (fluxObj z hz)).inv ≫
    MonObj.mul (X := algebra.X) ▷ fluxObj z hz)).hom.hom.toLinearMap _ = _
  rw [Center.comp_f, Center.associator_inv_f, Center.whiskerRight_f]
  rfl

omit [Finite G] in
/-- Left translation by a central element is right translation by it; scalars move across the
tensor product. -/
theorem leftRegular_central_tmul (hz : ∀ h : G, z * h = h * z) (a b : G → k) (c : k) :
    ((TannakaDuality.FiniteGroup.leftRegular (k := k) (G := G) z (c • a) * b : G → k) ⊗ₜ[k]
        (1 : k)) =
      ((LinearMap.funLeft k k (· * z⁻¹) a * b : G → k) ⊗ₜ[k] c) := by
  rw [map_smul, smul_mul_assoc, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  refine congrArg (fun f : G → k => (f * b) ⊗ₜ[k] c) (funext fun x => ?_)
  show a (z⁻¹ * x) = a (x * z⁻¹)
  exact congrArg a (by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hz, mul_inv_cancel_right])

end Example

/-- The Drinfeld centre of an idempotent complete category is idempotent complete. -/
theorem isIdempotentComplete_center {C : Type u} [Category.{w} C] [MonoidalCategory C]
    [IsIdempotentComplete C] : IsIdempotentComplete (Center C) where
  idempotents_split X p hp := by
    obtain ⟨Y, i, r, h1, h2⟩ := IsIdempotentComplete.idempotents_split X.1 p.f
      (congrArg Center.Hom.f hp)
    have hc (U : C) : r ▷ U ≫ i ▷ U ≫ (X.2.β U).hom = (X.2.β U).hom ≫ U ◁ r ≫ U ◁ i := by
      rw [← comp_whiskerRight_assoc, h2, p.comm, ← whiskerLeft_comp, h2]
    have hi (U : C) : i ▷ U ≫ (X.2.β U).hom ≫ U ◁ r ≫ U ◁ i = i ▷ U ≫ (X.2.β U).hom := by
      rw [← hc, ← comp_whiskerRight_assoc, h1, id_whiskerRight, Category.id_comp]
    have hr (U : C) : r ▷ U ≫ i ▷ U ≫ (X.2.β U).hom ≫ U ◁ r = (X.2.β U).hom ≫ U ◁ r := by
      rw [reassoc_of% (hc U), ← whiskerLeft_comp, h1, whiskerLeft_id, Category.comp_id]
    have hi' (U : C) : U ◁ i ≫ (X.2.β U).inv ≫ r ▷ U ≫ i ▷ U = U ◁ i ≫ (X.2.β U).inv := by
      rw [← cancel_mono (X.2.β U).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hc, Iso.inv_hom_id_assoc]
      rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← Category.assoc, h1, Category.id_comp]
    refine ⟨⟨Y,
      { β := fun U =>
          { hom := i ▷ U ≫ (X.2.β U).hom ≫ U ◁ r
            inv := U ◁ i ≫ (X.2.β U).inv ≫ r ▷ U
            hom_inv_id := ?_
            inv_hom_id := ?_ }
        monoidal := fun U V => ?_
        naturality := fun {U V} f => ?_ }⟩,
      { f := i, comm := fun U => ?_ }, { f := r, comm := fun U => ?_ }, Center.ext _ _ h1,
      Center.ext _ _ h2⟩
    · simp only [Category.assoc, reassoc_of% (hi U), Iso.hom_inv_id_assoc, ← comp_whiskerRight,
        h1, id_whiskerRight]
    · simp only [Category.assoc, reassoc_of% (hi' U), Iso.inv_hom_id_assoc, ← whiskerLeft_comp,
        h1, whiskerLeft_id]
    · have e := congrArg (U ◁ ·) (hr V)
      simp only [whiskerLeft_comp] at e
      have e' := fun {Z : C} (h : U ⊗ V ⊗ Y ⟶ Z) => congrArg (· ≫ h) e
      simp only [Category.assoc] at e'
      simp [e']
    · change Y ◁ f ≫ i ▷ _ ≫ _ = (i ▷ _ ≫ (X.2.β _).hom ≫ _ ◁ r) ≫ f ▷ Y
      simp only [Category.assoc]
      rw [whisker_exchange_assoc, X.2.naturality_assoc, ← whisker_exchange]
    · simp only [Category.assoc, hi]
    · simp only [hr]

end TensorCat.CenterFlux

end
