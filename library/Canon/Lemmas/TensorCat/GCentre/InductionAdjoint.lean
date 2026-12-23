import Canon.Lemmas.Center.Induction
import Canon.Lemmas.TensorCat.GCentre.Hom
import Canon.Lemmas.TensorCat.GCentre.Induction

/-!
# Induction to the `G`-centre is adjoint to the forgetful functor

Let `S` represent the simple objects of degree `1` of a pivotal graded category `C`. Morphisms of
the `G`-centre out of the induction of an object `V` are the morphisms of `C` out of `V`: one goes
down by the canonical morphism at the unit object and up by the half-braiding of the target.

* `Grading.GCentre.indDesc`: the morphism of the centre that extends a morphism out of `V`.
* `Grading.GCentre.inducedHomEquiv`: the linear equivalence `(induced h V ⟶ Y) ≃ (V ⟶ Y.1)`.
* `Grading.GCentre.finrank_induced_hom`: the two spaces have the same dimension.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading.GCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
open CenterInduction Pivotal

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] {γ : Grading G C}

section Components

variable {V : C} (Y : γ.GCentre) (Φ : V ⟶ Y.1)

/-- The part at an object `Z` of degree `1` of the morphism out of the induced object. -/
def descComp (Z Z' : C) (hZ : γ.component 1 Z) [ExactPairing Z Z'] : Z' ⊗ V ⊗ Z ⟶ Y.1 :=
  Z' ◁ (Φ ▷ Z ≫ (Y.2.β Z hZ).hom) ≫ (α_ Z' Z Y.1).inv ≫ ε_ Z Z' ▷ Y.1 ≫ (λ_ Y.1).hom

omit [MonoidalPreadditive C] [RightRigidCategory C] in
/-- The parts are dinatural in the object of degree `1`. -/
theorem descComp_dinatural (Z Z' W W' : C) (hZ : γ.component 1 Z) (hW : γ.component 1 W)
    [ExactPairing Z Z'] [ExactPairing W W'] (f : Z ⟶ W) :
    dmap V (rightMate Z Z' W W' f) (𝟙 Z) ≫ descComp Y Φ Z Z' hZ =
      dmap V (𝟙 W') f ≫ descComp Y Φ W W' hW := by
  dsimp only [dmap, descComp]
  calc
    _ = W' ◁ (Φ ▷ Z ≫ (Y.2.β Z hZ).hom) ⊗≫ (rightMate Z Z' W W' f ▷ Z ≫ ε_ Z Z') ▷ Y.1 ⊗≫
        𝟙 _ := by
      simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id]
      rw [← whisker_exchange_assoc]
      monoidal
    _ = W' ◁ (Φ ▷ Z ≫ (Y.2.β Z hZ).hom ≫ f ▷ Y.1) ⊗≫ ε_ W W' ▷ Y.1 ⊗≫ 𝟙 _ := by
      rw [rightMate_evaluation]; monoidal
    _ = W' ◁ ((Φ ▷ Z ≫ Y.1 ◁ f) ≫ (Y.2.β W hW).hom) ⊗≫ ε_ W W' ▷ Y.1 ⊗≫ 𝟙 _ := by
      rw [Category.assoc, Y.2.naturality hZ hW f]
    _ = _ := by
      rw [← whisker_exchange]; monoidal

omit [MonoidalPreadditive C] [RightRigidCategory C] in
/-- The parts commute with the half-braidings. -/
theorem descComp_whiskerRight_β (U U' Z Z' : C) (hU : γ.component 1 U) (hZ : γ.component 1 Z)
    (hZU : γ.component 1 (Z ⊗ U)) [ExactPairing U U'] [ExactPairing Z Z'] :
    descComp Y Φ Z Z' hZ ▷ U ≫ (Y.2.β U hU).hom =
      pushR V U U' Z' Z U ≫ U ◁ descComp Y Φ (Z ⊗ U) (U' ⊗ Z') hZU := by
  have hM : descComp Y Φ Z Z' hZ ▷ U ≫ (Y.2.β U hU).hom =
      𝟙 _ ⊗≫ Z' ◁ Φ ▷ Z ▷ U ⊗≫ Z' ◁ (Y.2.β Z hZ).hom ▷ U ⊗≫
        (ε_ Z Z' ▷ (Y.1 ⊗ U) ≫ 𝟙_ C ◁ (Y.2.β U hU).hom) ⊗≫ 𝟙 _ := by
    dsimp only [descComp]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ (descComp Y Φ Z Z' hZ ▷ U ≫ (Y.2.β U hU).hom) ⊗≫
          (η_ U U' ▷ U ⊗≫ U ◁ ε_ U U') ▷ Y.1 ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (descComp Y Φ Z Z' hZ ▷ U ≫ (Y.2.β U hU).hom) ≫
          η_ U U' ▷ (U ⊗ Y.1)) ⊗≫ U ◁ ε_ U U' ▷ Y.1 ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ ((Z' ⊗ V ⊗ Z) ⊗ U) ≫
          (U ⊗ U') ◁ (descComp Y Φ Z Z' hZ ▷ U ≫ (Y.2.β U hU).hom)) ⊗≫
          U ◁ ε_ U U' ▷ Y.1 ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ η_ U U' ▷ ((Z' ⊗ V ⊗ Z) ⊗ U) ⊗≫ U ◁ U' ◁ Z' ◁ Φ ▷ Z ▷ U ⊗≫
          U ◁ U' ◁ Z' ◁ (Y.2.β Z hZ).hom ▷ U ⊗≫
          U ◁ U' ◁ (ε_ Z Z' ▷ (Y.1 ⊗ U) ≫ 𝟙_ C ◁ (Y.2.β U hU).hom) ⊗≫
          U ◁ ε_ U U' ▷ Y.1 ⊗≫ 𝟙 _ := by
      rw [hM]; monoidal
    _ = 𝟙 _ ⊗≫ η_ U U' ▷ ((Z' ⊗ V ⊗ Z) ⊗ U) ⊗≫ U ◁ U' ◁ Z' ◁ Φ ▷ Z ▷ U ⊗≫
          U ◁ U' ◁ Z' ◁ (Y.2.β Z hZ).hom ▷ U ⊗≫
          U ◁ U' ◁ ((Z' ⊗ Z) ◁ (Y.2.β U hU).hom ≫ ε_ Z Z' ▷ (U ⊗ Y.1)) ⊗≫
          U ◁ ε_ U U' ▷ Y.1 ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      dsimp only [descComp, pushR]
      rw [Y.2.monoidal Z U hZ hU hZU, ExactPairing.tensor_evaluation]
      monoidal

end Components

variable {n : ℕ} {S : Fin n → C} (h : γ.IsRepresentativeSimples k 1 S) (V : C)
  [HasBiproduct (summand S (duals S) V)]

/-- The underlying morphism of the extension of a morphism out of `V`. -/
def descHom (Y : γ.GCentre) (Φ : V ⟶ Y.1) : indObj S (duals S) V ⟶ Y.1 :=
  ∑ i, prj S (duals S) V i ≫ descComp Y Φ (S i) ((S i)ᘁ : C) (h.mem i)

/-- The extension restricts to its parts along the canonical morphisms. -/
theorem indIota_descHom (Y : γ.GCentre) (Φ : V ⟶ Y.1) (Z Z' : C) (hZ : γ.component 1 Z)
    [ExactPairing Z Z'] :
    indIota h V Z hZ Z' ≫ descHom h V Y Φ = descComp Y Φ Z Z' hZ := by
  obtain ⟨D⟩ := h.nonempty_decomposition hZ
  have hinj : ∀ i, inj S (duals S) V i ≫ descHom h V Y Φ =
      descComp Y Φ (S i) ((S i)ᘁ : C) (h.mem i) := fun i =>
    map_inj_desc (duals S) V (𝟭 C) (fun i => descComp Y Φ (S i) ((S i)ᘁ : C) (h.mem i)) i
  rw [indIota_eq h V hZ D, iotaOf, Preadditive.sum_comp]
  have step : ∀ j, (dmap V (rightMate (S (D.idx j)) ((S (D.idx j))ᘁ : C) Z Z' (D.ι j)) (D.π j) ≫
      inj S (duals S) V (D.idx j)) ≫ descHom h V Y Φ =
      dmap V (rightMate Z Z' Z Z' (D.π j ≫ D.ι j)) (𝟙 Z) ≫ descComp Y Φ Z Z' hZ := by
    intro j
    have h2 : dmap V (rightMate (S (D.idx j)) ((S (D.idx j))ᘁ : C) Z Z' (D.ι j)) (D.π j) =
        dmap V (rightMate (S (D.idx j)) ((S (D.idx j))ᘁ : C) Z Z' (D.ι j)) (𝟙 Z) ≫
          dmap V (𝟙 _) (D.π j) := by
      rw [dmap_comp, Category.comp_id, Category.id_comp]
    rw [Category.assoc, hinj, h2, Category.assoc,
      ← descComp_dinatural Y Φ Z Z' (S (D.idx j)) ((S (D.idx j))ᘁ : C) hZ (h.mem _) (D.π j),
      dmap_comp_assoc, Category.comp_id, ← rightMate_comp (Y' := ((S (D.idx j))ᘁ : C))]
  rw [Finset.sum_congr rfl fun j _ => step j, ← Preadditive.sum_comp, ← dmap_sum_left,
    ← rightMate_sum, D.total, rightMate_id, dmap_id, Category.id_comp]

/-- The extension intertwines the half-braidings. -/
theorem descHom_comm (Y : γ.GCentre) (Φ : V ⟶ Y.1) (U U' : C) (hU : γ.component 1 U)
    [ExactPairing U U'] :
    descHom h V Y Φ ▷ U ≫ (Y.2.β U hU).hom = indHom h V U U' hU ≫ U ◁ descHom h V Y Φ := by
  apply indObj_whiskerRight_ext V
  intro i
  have hinj : inj S (duals S) V i ≫ descHom h V Y Φ =
      descComp Y Φ (S i) ((S i)ᘁ : C) (h.mem i) :=
    map_inj_desc (duals S) V (𝟭 C) (fun i => descComp Y Φ (S i) ((S i)ᘁ : C) (h.mem i)) i
  rw [← comp_whiskerRight_assoc, hinj, reassoc_of% (inj_indHom h V U U' hU i), indComp,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp, indIota_descHom,
    descComp_whiskerRight_β Y Φ U U' (S i) ((S i)ᘁ : C) hU (h.mem i) (mem_tensor (h.mem i) hU)]

/-- The canonical morphism of `V` into its induced object. -/
def indUnit : V ⟶ indObj S (duals S) V :=
  (λ_ V).inv ≫ 𝟙_ C ◁ (ρ_ V).inv ≫ indIota h V (𝟙_ C) γ.unit_mem (𝟙_ C)

/-- The extension of `Φ` restricts to `Φ`. -/
theorem indUnit_descHom (Y : γ.GCentre) (Φ : V ⟶ Y.1) : indUnit h V ≫ descHom h V Y Φ = Φ := by
  rw [indUnit, Category.assoc, Category.assoc, indIota_descHom]
  dsimp only [descComp]
  rw [RelativeHalfBraiding.β_unit]
  have : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  rw [this]
  monoidal

/-- The canonical morphisms at `𝟙 ⊗ Z` and at `Z` correspond under the unitors. -/
theorem indIota_leftUnitor (Z Z' : C) (hZ : γ.component 1 Z) [ExactPairing Z Z'] :
    dmap V (ρ_ Z').hom (λ_ Z).hom ≫ indIota h V Z hZ Z' =
      indIota h V (𝟙_ C ⊗ Z) (mem_tensor γ.unit_mem hZ) (Z' ⊗ 𝟙_ C) := by
  have key := indIota_dinatural h V (mem_tensor γ.unit_mem hZ) hZ (Z' ⊗ 𝟙_ C) Z' (λ_ Z).hom
  rw [rightMate_leftUnitor_hom] at key
  calc
    _ = dmap V (ρ_ Z').hom (𝟙 _) ≫ dmap V (𝟙 _) (λ_ Z).hom ≫ indIota h V Z hZ Z' := by
      rw [dmap_comp_assoc, Category.id_comp, Category.comp_id]
    _ = _ := by
      rw [← key, dmap_comp_assoc, Category.id_comp, Iso.hom_inv_id, dmap_id, Category.id_comp]

/-- A morphism that intertwines the half-braidings is the extension of its restriction. -/
theorem descHom_indUnit (Y : γ.GCentre) (Ψ : indObj S (duals S) V ⟶ Y.1)
    (hΨ : ∀ i, Ψ ▷ S i ≫ (Y.2.β (S i) (h.mem i)).hom =
      indHom h V (S i) ((S i)ᘁ : C) (h.mem i) ≫ S i ◁ Ψ) :
    descHom h V Y (indUnit h V ≫ Ψ) = Ψ := by
  apply map_indObj_hom_ext (duals S) V (𝟭 C)
  intro i
  change inj S (duals S) V i ≫ _ = inj S (duals S) V i ≫ _
  rw [← indIota_family h V i, indIota_descHom]
  have h1 : (indUnit h V ≫ Ψ) ▷ S i ≫ (Y.2.β (S i) (h.mem i)).hom =
      (((λ_ V).inv ≫ 𝟙_ C ◁ (ρ_ V).inv) ▷ S i ≫
        pushR V (S i) ((S i)ᘁ : C) (𝟙_ C) (𝟙_ C) (S i) ≫
          S i ◁ dmap V (ρ_ ((S i)ᘁ : C)).hom (λ_ (S i)).hom) ≫
        S i ◁ (indIota h V (S i) (h.mem i) ((S i)ᘁ : C) ≫ Ψ) := by
    rw [comp_whiskerRight, Category.assoc, hΨ i, indUnit, ← Category.assoc (λ_ V).inv,
      comp_whiskerRight, Category.assoc,
      reassoc_of% (indIota_indHom h V (S i) ((S i)ᘁ : C) (𝟙_ C) (𝟙_ C) (h.mem i) γ.unit_mem),
      indComp, ← indIota_leftUnitor h V (S i) ((S i)ᘁ : C) (h.mem i)]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  dsimp only [descComp]
  rw [h1]
  calc
    _ = (((S i)ᘁ : C) ◁ (((λ_ V).inv ≫ 𝟙_ C ◁ (ρ_ V).inv) ▷ S i ≫
          pushR V (S i) ((S i)ᘁ : C) (𝟙_ C) (𝟙_ C) (S i) ≫
            S i ◁ dmap V (ρ_ ((S i)ᘁ : C)).hom (λ_ (S i)).hom) ≫
          (α_ ((S i)ᘁ : C) (S i) (((S i)ᘁ : C) ⊗ V ⊗ S i)).inv) ≫
          (ε_ (S i) ((S i)ᘁ : C) ▷ (((S i)ᘁ : C) ⊗ V ⊗ S i) ≫
            𝟙_ C ◁ (indIota h V (S i) (h.mem i) ((S i)ᘁ : C) ≫ Ψ)) ≫ (λ_ Y.1).hom := by
      rw [← whisker_exchange]
      simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp,
        associator_inv_naturality_right_assoc]
    _ = (((S i)ᘁ : C) ◁ (((λ_ V).inv ≫ 𝟙_ C ◁ (ρ_ V).inv) ▷ S i ≫
          pushR V (S i) ((S i)ᘁ : C) (𝟙_ C) (𝟙_ C) (S i) ≫
            S i ◁ dmap V (ρ_ ((S i)ᘁ : C)).hom (λ_ (S i)).hom) ≫
          (α_ ((S i)ᘁ : C) (S i) (((S i)ᘁ : C) ⊗ V ⊗ S i)).inv ≫
          ε_ (S i) ((S i)ᘁ : C) ▷ (((S i)ᘁ : C) ⊗ V ⊗ S i) ≫
          (λ_ (((S i)ᘁ : C) ⊗ V ⊗ S i)).hom) ≫
            indIota h V (S i) (h.mem i) ((S i)ᘁ : C) ≫ Ψ := by
      simp only [Category.assoc, leftUnitor_naturality]
    _ = _ := by
      rw [CenterInduction.zigzag_unit, Category.id_comp]

variable [PivotalCategoryB C]

/-- The morphism of the centre out of the induced object that extends `Φ`. -/
def indDesc (Y : γ.GCentre) (Φ : V ⟶ Y.1) : induced h V ⟶ Y :=
  ⟨descHom h V Y Φ, fun U hU => descHom_comm h V Y Φ U (Uᘁ : C) hU⟩

@[simp]
theorem indDesc_f (Y : γ.GCentre) (Φ : V ⟶ Y.1) : (indDesc h V Y Φ).f = descHom h V Y Φ :=
  rfl

/-- **Induction is left adjoint to the forgetful functor.** -/
def inducedHomEquiv (Y : γ.GCentre) : (induced h V ⟶ Y) ≃ₗ[k] (V ⟶ Y.1) where
  toFun Ψ := indUnit h V ≫ Ψ.f
  invFun Φ := indDesc h V Y Φ
  map_add' Ψ Ψ' := by
    change indUnit h V ≫ (Ψ.f + Ψ'.f) = _
    exact Preadditive.comp_add _ _ _ _ _ _
  map_smul' r Ψ := by
    change indUnit h V ≫ (r • Ψ.f) = _
    exact Linear.comp_smul _ _ _ _ _ _
  left_inv Ψ := hom_ext (descHom_indUnit h V Y Ψ.f fun i => Ψ.comm (S i) (h.mem i))
  right_inv Φ := indUnit_descHom h V Y Φ

/-- The two spaces of morphisms have the same dimension. -/
theorem finrank_induced_hom (Y : γ.GCentre) :
    Module.finrank k (induced h V ⟶ Y) = Module.finrank k (V ⟶ Y.1) :=
  (inducedHomEquiv h V Y).finrank_eq

end TensorCat.Grading.GCentre
