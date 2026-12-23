import Canon.Lemmas.TensorCat.GCentre.Crossing
import Canon.Lemmas.TensorCat.GCentre.Induction

/-!
# Induced objects at the other degrees, and their crossings

For an object `V` and a representative family `S` of the simple objects of degree `a` let
`I_a = ⨁ᵢ (S i)ᘁ ⊗ V ⊗ S i`.  An object `U` of degree `g` pushes `I_a` to `I_b`, `b = a * g`:
insert a coevaluation of `U` and read `S i ⊗ U` in the family of degree `b`.  These morphisms are
natural and multiplicative in `U`, hence invertible.  For `a = b = 1` they are the half-braiding
of the induction.

* `Grading.GCentre.segHom`, `Grading.GCentre.segIso`: the morphism `I_a ⊗ U ⟶ U ⊗ I_b`.
* `Grading.GCentre.inducedAt`: the object `I_a` of the `G`-centre.
* `Grading.GCentre.segCrossing`: the crossing of degree `g` of the induction, with object `I_g⁻¹`.
* `Grading.GCentre.crossingIsoInducedAt`: every crossed induction is such an `I_g⁻¹`.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading.GCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
open CenterInduction Pivotal

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] {γ : Grading G C}

omit [MonoidalPreadditive C] [RightRigidCategory C] in
/-- Tensoring with an object of degree `g` moves degree `a` to `b = a * g`. -/
theorem mem_mul {a b g : G} (he : a * g = b) {Z U : C} (hZ : γ.component a Z)
    (hU : γ.component g U) : γ.component b (Z ⊗ U) :=
  he ▸ γ.tensor_mem hZ hU

section Hom

variable {a b c g g' g'' : G} {n m p : ℕ} {S : Fin n → C} {S' : Fin m → C} {S'' : Fin p → C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] in
/-- The endomorphisms of a member of a representative family are scalars. -/
theorem exists_eq_smul (hS : γ.IsRepresentativeSimples k a S) (i : Fin n) (f : S i ⟶ S i) :
    ∃ t : k, f = t • 𝟙 _ := by
  obtain ⟨t, ht⟩ := (hS.end_scalar i).2 f
  exact ⟨t, ht.symm.trans (Algebra.algebraMap_eq_smul_one t)⟩

variable (hS : γ.IsRepresentativeSimples k a S) (hS' : γ.IsRepresentativeSimples k b S')
  (hS'' : γ.IsRepresentativeSimples k c S'') (V : C)
  [HasBiproduct (summand S (duals S) V)] [HasBiproduct (summand S' (duals S') V)]
  [HasBiproduct (summand S'' (duals S'') V)]

/-- The canonical morphism into `I_a` at an object of degree `a`. -/
def segIota (Z : C) (hZ : γ.component a Z) (Z' : C) [ExactPairing Z Z'] :
    Z' ⊗ V ⊗ Z ⟶ indObj S (duals S) V :=
  iotaOf (duals S) V (hS.nonempty_decomposition hZ).some Z'

theorem segIota_eq {Z : C} (hZ : γ.component a Z) (D : Decomposition S Z) (Z' : C)
    [ExactPairing Z Z'] : segIota hS V Z hZ Z' = iotaOf (duals S) V D Z' := by
  have := iotaOf_dinatural (duals S) V hS.homOrthogonal (exists_eq_smul hS)
    (hS.nonempty_decomposition hZ).some D Z' Z' (𝟙 Z)
  rwa [rightMate_id, dmap_id, Category.id_comp, Category.id_comp] at this

theorem segIota_dinatural {Z W : C} (hZ : γ.component a Z) (hW : γ.component a W) (Z' W' : C)
    [ExactPairing Z Z'] [ExactPairing W W'] (f : Z ⟶ W) :
    dmap V (rightMate Z Z' W W' f) (𝟙 Z) ≫ segIota hS V Z hZ Z' =
      dmap V (𝟙 W') f ≫ segIota hS V W hW W' :=
  iotaOf_dinatural (duals S) V hS.homOrthogonal (exists_eq_smul hS) _ _ Z' W' f

theorem segIota_family (i : Fin n) :
    segIota hS V (S i) (hS.mem i) ((S i)ᘁ : C) = inj S (duals S) V i := by
  rw [segIota_eq hS V (hS.mem i) (Decomposition.ofMember S i), iotaOf]
  change ∑ _j : Fin 1, dmap V (rightMate (S i) ((S i)ᘁ : C) (S i) ((S i)ᘁ : C) (𝟙 (S i))) (𝟙 _) ≫
    inj S (duals S) V i = _
  rw [Fin.sum_univ_one, rightMate_id, dmap_id, Category.id_comp]

/-- The component at `Z` of the push by `U`. -/
def segComp (U U' Z Z' : C) (hU : γ.component g U) (he : a * g = b) (hZ : γ.component a Z)
    [ExactPairing U U'] [ExactPairing Z Z'] : (Z' ⊗ V ⊗ Z) ⊗ U ⟶ U ⊗ indObj S' (duals S') V :=
  pushR V U U' Z' Z U ≫ U ◁ segIota hS' V (Z ⊗ U) (mem_mul he hZ hU) (U' ⊗ Z')

theorem segComp_dinatural (U U' Z Z' W W' : C) (hU : γ.component g U) (he : a * g = b)
    (hZ : γ.component a Z) (hW : γ.component a W) [ExactPairing U U'] [ExactPairing Z Z']
    [ExactPairing W W'] (f : Z ⟶ W) :
    dmap V (rightMate Z Z' W W' f) (𝟙 Z) ▷ U ≫ segComp hS' V U U' Z Z' hU he hZ =
      dmap V (𝟙 W') f ▷ U ≫ segComp hS' V U U' W W' hU he hW := by
  rw [segComp, segComp, ← Category.assoc, ← Category.assoc, pushR_natural, pushR_natural,
    Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    ← rightMate_whiskerRight f U U',
    segIota_dinatural hS' V (mem_mul he hZ hU) (mem_mul he hW hU)]

/-- The push `I_a ⊗ U ⟶ U ⊗ I_b` by an object of degree `g`, where `a * g = b`. -/
def segHom (U U' : C) (hU : γ.component g U) (he : a * g = b) [ExactPairing U U'] :
    indObj S (duals S) V ⊗ U ⟶ U ⊗ indObj S' (duals S') V :=
  ∑ i, prj S (duals S) V i ▷ U ≫ segComp hS' V U U' (S i) ((S i)ᘁ : C) hU he (hS.mem i)

omit [MonoidalLinear k C] in
theorem inj_segHom (U U' : C) (hU : γ.component g U) (he : a * g = b) [ExactPairing U U']
    (i : Fin n) : inj S (duals S) V i ▷ U ≫ segHom hS hS' V U U' hU he =
      segComp hS' V U U' (S i) ((S i)ᘁ : C) hU he (hS.mem i) :=
  map_inj_desc (duals S) V (tensorRight U)
    (fun i => segComp hS' V U U' (S i) ((S i)ᘁ : C) hU he (hS.mem i)) i

theorem segIota_segHom (U U' Z Z' : C) (hU : γ.component g U) (he : a * g = b)
    (hZ : γ.component a Z) [ExactPairing U U'] [ExactPairing Z Z'] :
    segIota hS V Z hZ Z' ▷ U ≫ segHom hS hS' V U U' hU he =
      segComp hS' V U U' Z Z' hU he hZ := by
  obtain ⟨D⟩ := hS.nonempty_decomposition hZ
  rw [segIota_eq hS V hZ D, iotaOf, sum_whiskerRight, Preadditive.sum_comp]
  have step : ∀ j, (dmap V (rightMate (S (D.idx j)) ((S (D.idx j))ᘁ : C) Z Z' (D.ι j)) (D.π j) ≫
      inj S (duals S) V (D.idx j)) ▷ U ≫ segHom hS hS' V U U' hU he =
      dmap V (rightMate Z Z' Z Z' (D.π j ≫ D.ι j)) (𝟙 Z) ▷ U ≫
        segComp hS' V U U' Z Z' hU he hZ := by
    intro j
    have h2 : dmap V (rightMate (S (D.idx j)) ((S (D.idx j))ᘁ : C) Z Z' (D.ι j)) (D.π j) =
        dmap V (rightMate (S (D.idx j)) ((S (D.idx j))ᘁ : C) Z Z' (D.ι j)) (𝟙 Z) ≫
          dmap V (𝟙 _) (D.π j) := by
      rw [dmap_comp, Category.comp_id, Category.id_comp]
    rw [comp_whiskerRight, Category.assoc, inj_segHom, h2, comp_whiskerRight, Category.assoc,
      ← segComp_dinatural hS' V U U' Z Z' (S (D.idx j)) ((S (D.idx j))ᘁ : C) hU he hZ
        (hS.mem _) (D.π j),
      ← comp_whiskerRight_assoc, dmap_comp, Category.comp_id,
      ← rightMate_comp (Y' := ((S (D.idx j))ᘁ : C))]
  rw [Finset.sum_congr rfl fun j _ => step j, ← Preadditive.sum_comp, ← sum_whiskerRight,
    ← dmap_sum_left, ← rightMate_sum, D.total, rightMate_id, dmap_id, id_whiskerRight,
    Category.id_comp]

/-- The push is natural in the pushing object. -/
theorem segHom_natural (U U' W W' : C) (hU : γ.component g U) (he : a * g = b)
    (hW : γ.component g' W) (he' : a * g' = b) [ExactPairing U U'] [ExactPairing W W']
    (f : U ⟶ W) :
    indObj S (duals S) V ◁ f ≫ segHom hS hS' V W W' hW he' =
      segHom hS hS' V U U' hU he ≫ f ▷ indObj S' (duals S') V := by
  apply indObj_whiskerRight_ext V
  intro i
  rw [← whisker_exchange_assoc, inj_segHom, ← Category.assoc, inj_segHom, segComp, segComp,
    ← Category.assoc, pushR_natural_last, Category.assoc, Category.assoc, whisker_exchange,
    ← Category.assoc (pushR V U U' _ (S i) U), ← pushR_mate V U U' W W' _ (S i) U f,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, ← rightMate_whiskerLeft (S i) ((S i)ᘁ : C) f,
    segIota_dinatural hS' V (mem_mul he (hS.mem i) hU) (mem_mul he' (hS.mem i) hW)]

theorem segIota_associator (Z Z' U U' W W' : C) [ExactPairing Z Z'] [ExactPairing U U']
    [ExactPairing W W'] (h₁ : γ.component a ((Z ⊗ U) ⊗ W))
    (h₂ : γ.component a (Z ⊗ (U ⊗ W))) :
    dmap V (α_ W' U' Z').hom (α_ Z U W).inv ≫
        segIota hS V ((Z ⊗ U) ⊗ W) h₁ (W' ⊗ (U' ⊗ Z')) =
      segIota hS V (Z ⊗ (U ⊗ W)) h₂ ((W' ⊗ U') ⊗ Z') := by
  have key := segIota_dinatural hS V h₁ h₂ (W' ⊗ (U' ⊗ Z')) ((W' ⊗ U') ⊗ Z') (α_ Z U W).hom
  rw [rightMate_associator_hom] at key
  calc
    _ = dmap V (𝟙 _) (α_ Z U W).inv ≫ dmap V (α_ W' U' Z').hom (𝟙 _) ≫
          segIota hS V ((Z ⊗ U) ⊗ W) h₁ (W' ⊗ (U' ⊗ Z')) := by
      rw [dmap_comp_assoc, Category.id_comp, Category.comp_id]
    _ = _ := by
      rw [key, dmap_comp_assoc, Category.id_comp, Iso.inv_hom_id, dmap_id, Category.id_comp]

/-- The push by a tensor product is the composite of the pushes by the factors. -/
theorem segHom_tensor (U U' W W' : C) (hU : γ.component g U) (he : a * g = b)
    (hW : γ.component g' W) (he' : b * g' = c) (hUW : γ.component g'' (U ⊗ W))
    (he'' : a * g'' = c) [ExactPairing U U'] [ExactPairing W W'] :
    segHom hS hS'' V (U ⊗ W) (W' ⊗ U') hUW he'' =
      (α_ (indObj S (duals S) V) U W).inv ≫ segHom hS hS' V U U' hU he ▷ W ≫
        (α_ U (indObj S' (duals S') V) W).hom ≫ U ◁ segHom hS' hS'' V W W' hW he' ≫
          (α_ U W (indObj S'' (duals S'') V)).inv := by
  apply indObj_whiskerRight_ext V
  intro i
  rw [inj_segHom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (inj S (duals S) V i ▷ U ≫ segHom hS hS' V U U' hU he) ▷ W ⊗≫
          U ◁ segHom hS' hS'' V W W' hW he' ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (pushR V U U' ((S i)ᘁ : C) (S i) U ≫
          U ◁ segIota hS' V (S i ⊗ U) (mem_mul he (hS.mem i) hU) (U' ⊗ ((S i)ᘁ : C))) ▷ W ⊗≫
          U ◁ segHom hS' hS'' V W W' hW he' ⊗≫ 𝟙 _ := by
      rw [inj_segHom, segComp]
    _ = 𝟙 _ ⊗≫ pushR V U U' ((S i)ᘁ : C) (S i) U ▷ W ⊗≫
          U ◁ (segIota hS' V (S i ⊗ U) (mem_mul he (hS.mem i) hU) (U' ⊗ ((S i)ᘁ : C)) ▷ W ≫
            segHom hS' hS'' V W W' hW he') ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ pushR V U U' ((S i)ᘁ : C) (S i) U ▷ W ⊗≫
          U ◁ (pushR V W W' (U' ⊗ ((S i)ᘁ : C)) (S i ⊗ U) W ≫
            W ◁ segIota hS'' V ((S i ⊗ U) ⊗ W) (mem_mul he' (mem_mul he (hS.mem i) hU) hW)
              (W' ⊗ (U' ⊗ ((S i)ᘁ : C)))) ⊗≫ 𝟙 _ := by
      rw [segIota_segHom, segComp]
    _ = ((α_ (((S i)ᘁ : C) ⊗ V ⊗ S i) U W).inv ≫ pushR V U U' ((S i)ᘁ : C) (S i) U ▷ W ≫
          (α_ U ((U' ⊗ ((S i)ᘁ : C)) ⊗ V ⊗ (S i ⊗ U)) W).hom ≫
            U ◁ pushR V W W' (U' ⊗ ((S i)ᘁ : C)) (S i ⊗ U) W ≫ (α_ U W _).inv) ≫
          (U ⊗ W) ◁ segIota hS'' V ((S i ⊗ U) ⊗ W) (mem_mul he' (mem_mul he (hS.mem i) hU) hW)
            (W' ⊗ (U' ⊗ ((S i)ᘁ : C))) := by
      monoidal
    _ = _ := by
      rw [← pushR_tensor, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        segIota_associator hS'' V _ _ _ _ _ _ _ (mem_mul he'' (hS.mem i) hUW), segComp]

/-- The push at the unit object, for any dual of it, is the unit constraint. -/
theorem segHom_unit (U' : C) [ExactPairing (𝟙_ C) U'] :
    segHom hS hS V (𝟙_ C) U' γ.unit_mem (mul_one a) =
      (ρ_ (indObj S (duals S) V)).hom ≫ (λ_ (indObj S (duals S) V)).inv := by
  suffices h0 : segHom hS hS V (𝟙_ C) (𝟙_ C) γ.unit_mem (mul_one a) =
      (ρ_ (indObj S (duals S) V)).hom ≫ (λ_ (indObj S (duals S) V)).inv by
    rw [← h0]
    simpa using (segHom_natural hS hS V (𝟙_ C) U' (𝟙_ C) (𝟙_ C) γ.unit_mem (mul_one a)
      γ.unit_mem (mul_one a) (𝟙 _)).symm
  apply indObj_whiskerRight_ext V
  intro i
  rw [inj_segHom, segComp]
  have key := segIota_dinatural hS V (mem_mul (mul_one a) (hS.mem i) γ.unit_mem) (hS.mem i)
    (𝟙_ C ⊗ ((S i)ᘁ : C)) ((S i)ᘁ : C) (ρ_ (S i)).hom
  rw [rightMate_rightUnitor_hom, segIota_family] at key
  have key' : segIota hS V (S i ⊗ 𝟙_ C) (mem_mul (mul_one a) (hS.mem i) γ.unit_mem)
      (𝟙_ C ⊗ ((S i)ᘁ : C)) =
        dmap V (λ_ ((S i)ᘁ : C)).hom (ρ_ (S i)).hom ≫ inj S (duals S) V i := by
    calc _ = dmap V (λ_ ((S i)ᘁ : C)).hom (𝟙 _) ≫ dmap V (λ_ ((S i)ᘁ : C)).inv (𝟙 _) ≫
          segIota hS V (S i ⊗ 𝟙_ C) (mem_mul (mul_one a) (hS.mem i) γ.unit_mem)
            (𝟙_ C ⊗ ((S i)ᘁ : C)) := by
          rw [dmap_comp_assoc, Iso.hom_inv_id, Category.comp_id, dmap_id, Category.id_comp]
      _ = _ := by rw [key, dmap_comp_assoc, Category.comp_id, Category.id_comp]
  rw [key']
  dsimp only [pushR, dmap]
  have : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [this]
  monoidal

/-- The push by `U` and the push by `W`, as one push by `U ⊗ W` for any dual of the product. -/
theorem segHom_comp (U U' W W' T' : C) (hU : γ.component g U) (he : a * g = b)
    (hW : γ.component g' W) (he' : b * g' = c) (hUW : γ.component g'' (U ⊗ W))
    (he'' : a * g'' = c) [ExactPairing U U'] [ExactPairing W W'] [ExactPairing (U ⊗ W) T'] :
    segHom hS hS'' V (U ⊗ W) T' hUW he'' =
      (α_ (indObj S (duals S) V) U W).inv ≫ segHom hS hS' V U U' hU he ▷ W ≫
        (α_ U (indObj S' (duals S') V) W).hom ≫ U ◁ segHom hS' hS'' V W W' hW he' ≫
          (α_ U W (indObj S'' (duals S'') V)).inv := by
  rw [← segHom_tensor hS hS' hS'' V U U' W W' hU he hW he' hUW he'']
  simpa using (segHom_natural hS hS'' V (U ⊗ W) T' (U ⊗ W) (W' ⊗ U') hUW he'' hUW he'' (𝟙 _)).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- For the families of degree `1` the push is the half-braiding of the induction. -/
theorem segHom_eq_indHom {q : ℕ} {T : Fin q → C} (h : γ.IsRepresentativeSimples k 1 T)
    [HasBiproduct (summand T (duals T) V)] (U U' : C) (hU : γ.component 1 U) [ExactPairing U U'] :
    segHom h h V U U' hU (one_mul 1) = indHom h V U U' hU :=
  rfl

end Hom

section Iso

variable [PivotalCategoryB C] {a b g : G} {n m : ℕ} {S : Fin n → C} {S' : Fin m → C}
  (hS : γ.IsRepresentativeSimples k a S) (hS' : γ.IsRepresentativeSimples k b S') (V : C)
  [HasBiproduct (summand S (duals S) V)] [HasBiproduct (summand S' (duals S') V)]

/-- The inverse push: the push by the dual, bent. -/
def segInv (U : C) (hU : γ.component g U) (he : a * g = b) :
    U ⊗ indObj S' (duals S') V ⟶ indObj S (duals S) V ⊗ U :=
  letI := PivotalCategoryB.leftDualPairing U
  𝟙 _ ⊗≫ (U ⊗ indObj S' (duals S') V) ◁ η_ (Uᘁ : C) U ⊗≫
    U ◁ segHom hS' hS V (Uᘁ : C) ((Uᘁ : C)ᘁ : C) (γ.of_exactPairing_right U Uᘁ hU)
      (by rw [← he, mul_inv_cancel_right]) ▷ U ⊗≫
    ε_ (Uᘁ : C) U ▷ (indObj S (duals S) V ⊗ U) ⊗≫ 𝟙 _

theorem segHom_segInv (U : C) (hU : γ.component g U) (he : a * g = b) :
    segHom hS hS' V U (Uᘁ : C) hU he ≫ segInv hS hS' V U hU he = 𝟙 _ := by
  let _ := PivotalCategoryB.leftDualPairing U
  have hU' : γ.component g⁻¹ (Uᘁ : C) := γ.of_exactPairing_right U Uᘁ hU
  have he' : b * g⁻¹ = a := by rw [← he, mul_inv_cancel_right]
  have hUU' : γ.component (g * g⁻¹) (U ⊗ (Uᘁ : C)) := γ.tensor_mem hU hU'
  have e1 : a * (g * g⁻¹) = a := by rw [mul_inv_cancel, mul_one]
  have nat := segHom_natural hS hS V (U ⊗ (Uᘁ : C)) (((Uᘁ : C)ᘁ : C) ⊗ (Uᘁ : C)) (𝟙_ C) (𝟙_ C)
    hUU' e1 γ.unit_mem (mul_one a) (ε_ (Uᘁ : C) U)
  rw [segHom_unit hS V] at nat
  have mon := segHom_tensor hS hS' hS V U (Uᘁ : C) (Uᘁ : C) ((Uᘁ : C)ᘁ : C) hU he hU' he' hUU' e1
  dsimp only [segInv]
  calc _ = 𝟙 _ ⊗≫ (segHom hS hS' V U (Uᘁ : C) hU he ▷ 𝟙_ C ≫
          (U ⊗ indObj S' (duals S') V) ◁ η_ (Uᘁ : C) U) ⊗≫
        U ◁ segHom hS' hS V (Uᘁ : C) ((Uᘁ : C)ᘁ : C) hU' he' ▷ U ⊗≫
          ε_ (Uᘁ : C) U ▷ (indObj S (duals S) V ⊗ U) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (indObj S (duals S) V ⊗ U) ◁ η_ (Uᘁ : C) U ⊗≫
        ((α_ _ U (Uᘁ : C)).inv ≫ segHom hS hS' V U (Uᘁ : C) hU he ▷ (Uᘁ : C) ≫
          (α_ U _ (Uᘁ : C)).hom ≫ U ◁ segHom hS' hS V (Uᘁ : C) ((Uᘁ : C)ᘁ : C) hU' he' ≫
            (α_ U (Uᘁ : C) _).inv) ▷ U ⊗≫
          ε_ (Uᘁ : C) U ▷ (indObj S (duals S) V ⊗ U) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (indObj S (duals S) V ⊗ U) ◁ η_ (Uᘁ : C) U ⊗≫
        (segHom hS hS V (U ⊗ (Uᘁ : C)) (((Uᘁ : C)ᘁ : C) ⊗ (Uᘁ : C)) hUU' e1 ≫
          ε_ (Uᘁ : C) U ▷ indObj S (duals S) V) ▷ U ⊗≫ 𝟙 _ := by
        rw [← mon]; monoidal
    _ = 𝟙 _ ⊗≫ indObj S (duals S) V ◁ (U ◁ η_ (Uᘁ : C) U ⊗≫ ε_ (Uᘁ : C) U ▷ U) ⊗≫ 𝟙 _ := by
        rw [← nat]; monoidal
    _ = 𝟙 _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

theorem segInv_segHom (U : C) (hU : γ.component g U) (he : a * g = b) :
    segInv hS hS' V U hU he ≫ segHom hS hS' V U (Uᘁ : C) hU he = 𝟙 _ := by
  let _ := PivotalCategoryB.leftDualPairing U
  have hU' : γ.component g⁻¹ (Uᘁ : C) := γ.of_exactPairing_right U Uᘁ hU
  have he' : b * g⁻¹ = a := by rw [← he, mul_inv_cancel_right]
  have hU'U : γ.component (g⁻¹ * g) ((Uᘁ : C) ⊗ U) := γ.tensor_mem hU' hU
  have e1 : b * (g⁻¹ * g) = b := by rw [inv_mul_cancel, mul_one]
  have nat := segHom_natural hS' hS' V (𝟙_ C) (𝟙_ C) ((Uᘁ : C) ⊗ U) ((Uᘁ : C) ⊗ ((Uᘁ : C)ᘁ : C))
    γ.unit_mem (mul_one b) hU'U e1 (η_ (Uᘁ : C) U)
  rw [segHom_unit hS' V] at nat
  have mon := segHom_tensor hS' hS hS' V (Uᘁ : C) ((Uᘁ : C)ᘁ : C) U (Uᘁ : C) hU' he' hU he hU'U e1
  dsimp only [segInv]
  calc _ = 𝟙 _ ⊗≫ (U ⊗ indObj S' (duals S') V) ◁ η_ (Uᘁ : C) U ⊗≫
        U ◁ segHom hS' hS V (Uᘁ : C) ((Uᘁ : C)ᘁ : C) hU' he' ▷ U ⊗≫
          (ε_ (Uᘁ : C) U ▷ (indObj S (duals S) V ⊗ U) ≫
            𝟙_ C ◁ segHom hS hS' V U (Uᘁ : C) hU he) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (U ⊗ indObj S' (duals S') V) ◁ η_ (Uᘁ : C) U ⊗≫
        U ◁ ((α_ _ (Uᘁ : C) U).inv ≫ segHom hS' hS V (Uᘁ : C) ((Uᘁ : C)ᘁ : C) hU' he' ▷ U ≫
          (α_ (Uᘁ : C) _ U).hom ≫ (Uᘁ : C) ◁ segHom hS hS' V U (Uᘁ : C) hU he ≫
            (α_ (Uᘁ : C) U _).inv) ⊗≫
          ε_ (Uᘁ : C) U ▷ (U ⊗ indObj S' (duals S') V) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (indObj S' (duals S') V ◁ η_ (Uᘁ : C) U ≫
        segHom hS' hS' V ((Uᘁ : C) ⊗ U) ((Uᘁ : C) ⊗ ((Uᘁ : C)ᘁ : C)) hU'U e1) ⊗≫
          ε_ (Uᘁ : C) U ▷ (U ⊗ indObj S' (duals S') V) ⊗≫ 𝟙 _ := by
        rw [← mon]; monoidal
    _ = 𝟙 _ ⊗≫ (U ◁ η_ (Uᘁ : C) U ⊗≫ ε_ (Uᘁ : C) U ▷ U) ▷ indObj S' (duals S') V ⊗≫ 𝟙 _ := by
        rw [nat]; monoidal
    _ = 𝟙 _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The push by an object with its chosen dual is invertible. -/
@[simps]
def segIso (U : C) (hU : γ.component g U) (he : a * g = b) :
    indObj S (duals S) V ⊗ U ≅ U ⊗ indObj S' (duals S') V :=
  ⟨segHom hS hS' V U (Uᘁ : C) hU he, segInv hS hS' V U hU he, segHom_segInv hS hS' V U hU he,
    segInv_segHom hS hS' V U hU he⟩

/-- The object `I_a` of the `G`-centre. -/
def inducedAt : γ.GCentre :=
  ⟨indObj S (duals S) V,
    { β := fun U hU => segIso hS hS V U hU (mul_one a)
      monoidal := fun U W hU hW hUW => segHom_comp hS hS hS V U (Uᘁ : C) W (Wᘁ : C)
        ((U ⊗ W)ᘁ : C) hU (mul_one a) hW (mul_one a) hUW (mul_one a)
      naturality := fun {U W} hU hW f => segHom_natural hS hS V U (Uᘁ : C) W (Wᘁ : C) hU
        (mul_one a) hW (mul_one a) f }⟩

@[simp]
theorem inducedAt_fst : (inducedAt hS V).1 = indObj S (duals S) V :=
  rfl

end Iso

section Crossing

variable [PivotalCategoryB C] {g : G} {n m : ℕ} {S : Fin n → C} {S₁ : Fin m → C}
  (hS : γ.IsRepresentativeSimples k g⁻¹ S) (h₁ : γ.IsRepresentativeSimples k 1 S₁) (V : C)
  [HasBiproduct (summand S (duals S) V)] [HasBiproduct (summand S₁ (duals S₁) V)]

/-- The push from `I_g⁻¹` to the induction, inverted: a crossing of degree `g` of the induction. -/
def segCrossing : Crossing γ g (induced h₁ V) where
  pt := inducedAt hS V
  e W hW := (segIso hS h₁ V W hW (inv_mul_cancel g)).symm
  natural {W W'} hW hW' f := by
    change f ▷ indObj S₁ (duals S₁) V ≫ (segIso hS h₁ V W' hW' (inv_mul_cancel g)).inv =
      (segIso hS h₁ V W hW (inv_mul_cancel g)).inv ≫ indObj S (duals S) V ◁ f
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, segIso_hom, segIso_hom]
    exact (segHom_natural hS h₁ V W (Wᘁ : C) W' (W'ᘁ : C) hW (inv_mul_cancel g) hW'
      (inv_mul_cancel g) f).symm
  tensor_right W Y hW hY h := by
    have e : segIso hS h₁ V (W ⊗ Y) h (inv_mul_cancel g) = (α_ _ W Y).symm ≪≫
        whiskerRightIso (segIso hS h₁ V W hW (inv_mul_cancel g)) Y ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso W ((induced h₁ V).2.β Y hY) ≪≫ (α_ _ _ _).symm :=
      Iso.ext (segHom_comp hS h₁ h₁ V W (Wᘁ : C) Y (Yᘁ : C) ((W ⊗ Y)ᘁ : C) hW (inv_mul_cancel g)
        hY (one_mul 1) h (inv_mul_cancel g))
    exact (congrArg Iso.inv e).trans (by simp)
  tensor_left X W hX hW h := by
    have e : segIso hS h₁ V (X ⊗ W) h (inv_mul_cancel g) = (α_ _ X W).symm ≪≫
        whiskerRightIso ((inducedAt hS V).2.β X hX) W ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso X (segIso hS h₁ V W hW (inv_mul_cancel g)) ≪≫ (α_ _ _ _).symm :=
      Iso.ext (segHom_comp hS hS h₁ V X (Xᘁ : C) W (Wᘁ : C) ((X ⊗ W)ᘁ : C) hX (mul_one g⁻¹) hW
        (inv_mul_cancel g) h (inv_mul_cancel g))
    exact (congrArg Iso.inv e).trans (by simp)

variable (an : Anchor k γ g) (c : Crossing γ g (induced h₁ V))

/-- Every crossing of degree `g` of the induction has the object `I_g⁻¹`. -/
def crossingIsoInducedAt : c.pt ≅ inducedAt hS V :=
  Crossing.liftIso an c (segCrossing hS h₁ V) (Iso.refl _)

/-- The isomorphism with `I_g⁻¹` carries a crossing to the inverse pushes. -/
theorem e_crossingIsoInducedAt (W : C) (hW : γ.component g W) :
    (c.e W hW).hom ≫ (crossingIsoInducedAt hS h₁ V an c).hom.f ▷ W =
      (segIso hS h₁ V W hW (inv_mul_cancel g)).inv :=
  (Crossing.isOver_lift an c (segCrossing hS h₁ V) (𝟙 _) W hW).trans (by simp [segCrossing])

end Crossing

end TensorCat.Grading.GCentre
