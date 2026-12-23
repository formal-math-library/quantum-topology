import Canon.Lemmas.Center.HalfBraiding
import Canon.Lemmas.TensorCat.GCentre.Dual
import Canon.Lemmas.TensorCat.GCentre.Extend
import Canon.Lemmas.TensorCat.GradingDual
import Canon.Lemmas.TensorCat.PivotalTrace

/-!
# Induction to the `G`-centre

Let `S` represent the simple objects of degree `1` of a pivotal graded category. For an object `V`
the object `⨁ᵢ (S i)ᘁ ⊗ V ⊗ S i` has a half-braiding relative to the component of degree `1`.

* `Grading.GCentre.induced`: this object of the `G`-centre.
* `Grading.GCentre.exists_obj_ne_zero`: when a component has a non-zero object, so does the
  corresponding component of the centre.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading.GCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
open CenterInduction Pivotal

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] {γ : Grading G C}

variable {n : ℕ}

/-- The right duals of a family. -/
abbrev duals (S : Fin n → C) (i : Fin n) : C := ((S i)ᘁ : C)

variable {S : Fin n → C} (h : γ.IsRepresentativeSimples k 1 S) (V : C)
  [HasBiproduct (summand S (duals S) V)]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] in
include h in
theorem end_smul (i : Fin n) (f : S i ⟶ S i) : ∃ c : k, f = c • 𝟙 _ := by
  obtain ⟨c, hc⟩ := (h.end_scalar i).2 f
  exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩

/-- The canonical morphism into the induced object at an object of degree `1`. -/
def indIota (Z : C) (hZ : γ.component 1 Z) (Z' : C) [ExactPairing Z Z'] :
    Z' ⊗ V ⊗ Z ⟶ indObj S (duals S) V :=
  iotaOf (duals S) V (h.nonempty_decomposition hZ).some Z'

theorem indIota_eq {Z : C} (hZ : γ.component 1 Z) (D : Decomposition S Z) (Z' : C)
    [ExactPairing Z Z'] : indIota h V Z hZ Z' = iotaOf (duals S) V D Z' := by
  have := iotaOf_dinatural (duals S) V h.homOrthogonal (end_smul h) (h.nonempty_decomposition hZ).some D
    Z' Z' (𝟙 Z)
  rwa [rightMate_id, dmap_id, Category.id_comp, Category.id_comp] at this

theorem indIota_dinatural {Z W : C} (hZ : γ.component 1 Z) (hW : γ.component 1 W) (Z' W' : C)
    [ExactPairing Z Z'] [ExactPairing W W'] (f : Z ⟶ W) :
    dmap V (rightMate Z Z' W W' f) (𝟙 Z) ≫ indIota h V Z hZ Z' =
      dmap V (𝟙 W') f ≫ indIota h V W hW W' :=
  iotaOf_dinatural (duals S) V h.homOrthogonal (end_smul h) _ _ Z' W' f

theorem indIota_family (i : Fin n) :
    indIota h V (S i) (h.mem i) ((S i)ᘁ : C) = inj S (duals S) V i := by
  rw [indIota_eq h V (h.mem i) (Decomposition.ofMember S i), iotaOf]
  change ∑ _j : Fin 1, dmap V (rightMate (S i) ((S i)ᘁ : C) (S i) ((S i)ᘁ : C) (𝟙 (S i))) (𝟙 _) ≫
    inj S (duals S) V i = _
  rw [Fin.sum_univ_one, rightMate_id, dmap_id, Category.id_comp]

omit [MonoidalPreadditive C] [RightRigidCategory C] in
theorem mem_tensor {X Y : C} (hX : γ.component 1 X) (hY : γ.component 1 Y) :
    γ.component 1 (X ⊗ Y) :=
  (γ.component 1).prop_tensor hX hY

/-- The component of the half-braiding of the induced object. -/
def indComp (U U' Z Z' : C) (hU : γ.component 1 U) (hZ : γ.component 1 Z) [ExactPairing U U']
    [ExactPairing Z Z'] : (Z' ⊗ V ⊗ Z) ⊗ U ⟶ U ⊗ indObj S (duals S) V :=
  pushR V U U' Z' Z U ≫ U ◁ indIota h V (Z ⊗ U) (mem_tensor hZ hU) (U' ⊗ Z')

theorem indComp_dinatural (U U' Z Z' W W' : C) (hU : γ.component 1 U) (hZ : γ.component 1 Z)
    (hW : γ.component 1 W) [ExactPairing U U'] [ExactPairing Z Z'] [ExactPairing W W']
    (f : Z ⟶ W) :
    dmap V (rightMate Z Z' W W' f) (𝟙 Z) ▷ U ≫ indComp h V U U' Z Z' hU hZ =
      dmap V (𝟙 W') f ▷ U ≫ indComp h V U U' W W' hU hW := by
  rw [indComp, indComp, ← Category.assoc, ← Category.assoc, pushR_natural, pushR_natural,
    Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    ← rightMate_whiskerRight f U U',
    indIota_dinatural h V (mem_tensor hZ hU) (mem_tensor hW hU)]

/-- The half-braiding of the induced object. -/
def indHom (U U' : C) (hU : γ.component 1 U) [ExactPairing U U'] :
    indObj S (duals S) V ⊗ U ⟶ U ⊗ indObj S (duals S) V :=
  ∑ i, prj S (duals S) V i ▷ U ≫ indComp h V U U' (S i) ((S i)ᘁ : C) hU (h.mem i)

omit [MonoidalLinear k C] in
theorem inj_indHom (U U' : C) (hU : γ.component 1 U) [ExactPairing U U'] (i : Fin n) :
    inj S (duals S) V i ▷ U ≫ indHom h V U U' hU =
      indComp h V U U' (S i) ((S i)ᘁ : C) hU (h.mem i) :=
  map_inj_desc (duals S) V (tensorRight U)
    (fun i => indComp h V U U' (S i) ((S i)ᘁ : C) hU (h.mem i)) i

theorem indIota_indHom (U U' Z Z' : C) (hU : γ.component 1 U) (hZ : γ.component 1 Z)
    [ExactPairing U U'] [ExactPairing Z Z'] :
    indIota h V Z hZ Z' ▷ U ≫ indHom h V U U' hU = indComp h V U U' Z Z' hU hZ := by
  obtain ⟨D⟩ := h.nonempty_decomposition hZ
  rw [indIota_eq h V hZ D, iotaOf, sum_whiskerRight, Preadditive.sum_comp]
  have step : ∀ j, (dmap V (rightMate (S (D.idx j)) ((S (D.idx j))ᘁ : C) Z Z' (D.ι j)) (D.π j) ≫
      inj S (duals S) V (D.idx j)) ▷ U ≫ indHom h V U U' hU =
      dmap V (rightMate Z Z' Z Z' (D.π j ≫ D.ι j)) (𝟙 Z) ▷ U ≫
        indComp h V U U' Z Z' hU hZ := by
    intro j
    have h2 : dmap V (rightMate (S (D.idx j)) ((S (D.idx j))ᘁ : C) Z Z' (D.ι j)) (D.π j) =
        dmap V (rightMate (S (D.idx j)) ((S (D.idx j))ᘁ : C) Z Z' (D.ι j)) (𝟙 Z) ≫
          dmap V (𝟙 _) (D.π j) := by
      rw [dmap_comp, Category.comp_id, Category.id_comp]
    rw [comp_whiskerRight, Category.assoc, inj_indHom, h2, comp_whiskerRight, Category.assoc,
      ← indComp_dinatural h V U U' Z Z' (S (D.idx j)) ((S (D.idx j))ᘁ : C) hU hZ
        (h.mem _) (D.π j),
      ← comp_whiskerRight_assoc, dmap_comp, Category.comp_id,
      ← rightMate_comp (Y' := ((S (D.idx j))ᘁ : C))]
  rw [Finset.sum_congr rfl fun j _ => step j, ← Preadditive.sum_comp, ← sum_whiskerRight,
    ← dmap_sum_left, ← rightMate_sum, D.total, rightMate_id, dmap_id, id_whiskerRight,
    Category.id_comp]

theorem indObj_whiskerRight_ext {U T : C} {f g : indObj S (duals S) V ⊗ U ⟶ T}
    (hfg : ∀ i, inj S (duals S) V i ▷ U ≫ f = inj S (duals S) V i ▷ U ≫ g) : f = g :=
  map_indObj_hom_ext (duals S) V (tensorRight U) hfg

theorem indHom_natural (U U' W W' : C) (hU : γ.component 1 U) (hW : γ.component 1 W)
    [ExactPairing U U'] [ExactPairing W W'] (g : U ⟶ W) :
    indObj S (duals S) V ◁ g ≫ indHom h V W W' hW = indHom h V U U' hU ≫ g ▷ indObj S (duals S) V := by
  apply indObj_whiskerRight_ext V
  intro i
  rw [← whisker_exchange_assoc, inj_indHom, ← Category.assoc, inj_indHom, indComp, indComp,
    ← Category.assoc, pushR_natural_last, Category.assoc, Category.assoc, whisker_exchange,
    ← Category.assoc (pushR V U U' _ (S i) U), ← pushR_mate V U U' W W' _ (S i) U g,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, ← rightMate_whiskerLeft (S i) ((S i)ᘁ : C) g,
    indIota_dinatural h V (mem_tensor (h.mem i) hU) (mem_tensor (h.mem i) hW)]

theorem indIota_associator (Z Z' U U' W W' : C) (hZ : γ.component 1 Z) (hU : γ.component 1 U)
    (hW : γ.component 1 W) [ExactPairing Z Z'] [ExactPairing U U'] [ExactPairing W W'] :
    dmap V (α_ W' U' Z').hom (α_ Z U W).inv ≫
        indIota h V ((Z ⊗ U) ⊗ W) (mem_tensor (mem_tensor hZ hU) hW) (W' ⊗ (U' ⊗ Z')) =
      indIota h V (Z ⊗ (U ⊗ W)) (mem_tensor hZ (mem_tensor hU hW)) ((W' ⊗ U') ⊗ Z') := by
  have key := indIota_dinatural h V (mem_tensor (mem_tensor hZ hU) hW)
    (mem_tensor hZ (mem_tensor hU hW)) (W' ⊗ (U' ⊗ Z')) ((W' ⊗ U') ⊗ Z') (α_ Z U W).hom
  rw [rightMate_associator_hom] at key
  calc
    _ = dmap V (𝟙 _) (α_ Z U W).inv ≫ dmap V (α_ W' U' Z').hom (𝟙 _) ≫
          indIota h V ((Z ⊗ U) ⊗ W) (mem_tensor (mem_tensor hZ hU) hW) (W' ⊗ (U' ⊗ Z')) := by
      rw [dmap_comp_assoc, Category.id_comp, Category.comp_id]
    _ = _ := by
      rw [key, dmap_comp_assoc, Category.id_comp, Iso.inv_hom_id, dmap_id, Category.id_comp]

theorem indHom_tensor (U U' W W' : C) (hU : γ.component 1 U) (hW : γ.component 1 W)
    [ExactPairing U U'] [ExactPairing W W'] :
    indHom h V (U ⊗ W) (W' ⊗ U') (mem_tensor hU hW) =
      (α_ (indObj S (duals S) V) U W).inv ≫ indHom h V U U' hU ▷ W ≫ (α_ U (indObj S (duals S) V) W).hom ≫
        U ◁ indHom h V W W' hW ≫ (α_ U W (indObj S (duals S) V)).inv := by
  apply indObj_whiskerRight_ext V
  intro i
  rw [inj_indHom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (inj S (duals S) V i ▷ U ≫ indHom h V U U' hU) ▷ W ⊗≫
          U ◁ indHom h V W W' hW ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (pushR V U U' ((S i)ᘁ : C) (S i) U ≫
          U ◁ indIota h V (S i ⊗ U) (mem_tensor (h.mem i) hU) (U' ⊗ ((S i)ᘁ : C))) ▷ W ⊗≫
          U ◁ indHom h V W W' hW ⊗≫ 𝟙 _ := by
      rw [inj_indHom, indComp]
    _ = 𝟙 _ ⊗≫ pushR V U U' ((S i)ᘁ : C) (S i) U ▷ W ⊗≫
          U ◁ (indIota h V (S i ⊗ U) (mem_tensor (h.mem i) hU) (U' ⊗ ((S i)ᘁ : C)) ▷ W ≫
            indHom h V W W' hW) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ pushR V U U' ((S i)ᘁ : C) (S i) U ▷ W ⊗≫
          U ◁ (pushR V W W' (U' ⊗ ((S i)ᘁ : C)) (S i ⊗ U) W ≫
            W ◁ indIota h V ((S i ⊗ U) ⊗ W) (mem_tensor (mem_tensor (h.mem i) hU) hW)
              (W' ⊗ (U' ⊗ ((S i)ᘁ : C)))) ⊗≫ 𝟙 _ := by
      rw [indIota_indHom, indComp]
    _ = ((α_ (((S i)ᘁ : C) ⊗ V ⊗ S i) U W).inv ≫ pushR V U U' ((S i)ᘁ : C) (S i) U ▷ W ≫
          (α_ U ((U' ⊗ ((S i)ᘁ : C)) ⊗ V ⊗ (S i ⊗ U)) W).hom ≫
            U ◁ pushR V W W' (U' ⊗ ((S i)ᘁ : C)) (S i ⊗ U) W ≫ (α_ U W _).inv) ≫
          (U ⊗ W) ◁ indIota h V ((S i ⊗ U) ⊗ W) (mem_tensor (mem_tensor (h.mem i) hU) hW)
            (W' ⊗ (U' ⊗ ((S i)ᘁ : C))) := by
      monoidal
    _ = _ := by
      rw [← pushR_tensor, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        indIota_associator h V _ _ _ _ _ _ (h.mem i) hU hW, indComp]

theorem indHom_unit :
    indHom h V (𝟙_ C) (𝟙_ C) γ.unit_mem =
      (ρ_ (indObj S (duals S) V)).hom ≫ (λ_ (indObj S (duals S) V)).inv := by
  apply indObj_whiskerRight_ext V
  intro i
  rw [inj_indHom, indComp]
  have key := indIota_dinatural h V (mem_tensor (h.mem i) γ.unit_mem) (h.mem i)
    (𝟙_ C ⊗ ((S i)ᘁ : C)) ((S i)ᘁ : C) (ρ_ (S i)).hom
  rw [rightMate_rightUnitor_hom, indIota_family] at key
  have key' : indIota h V (S i ⊗ 𝟙_ C) (mem_tensor (h.mem i) γ.unit_mem)
      (𝟙_ C ⊗ ((S i)ᘁ : C)) = dmap V (λ_ ((S i)ᘁ : C)).hom (ρ_ (S i)).hom ≫ inj S (duals S) V i := by
    calc _ = dmap V (λ_ ((S i)ᘁ : C)).hom (𝟙 _) ≫ dmap V (λ_ ((S i)ᘁ : C)).inv (𝟙 _) ≫
          indIota h V (S i ⊗ 𝟙_ C) (mem_tensor (h.mem i) γ.unit_mem)
            (𝟙_ C ⊗ ((S i)ᘁ : C)) := by
          rw [dmap_comp_assoc, Iso.hom_inv_id, Category.comp_id, dmap_id, Category.id_comp]
      _ = _ := by rw [key, dmap_comp_assoc, Category.comp_id, Category.id_comp]
  rw [key']
  dsimp only [pushR, dmap]
  have : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [this]
  monoidal

/-- The half-braiding for the chosen duals is multiplicative. -/
theorem indHom_dual_tensor (W W' : C) (hW : γ.component 1 W) (hW' : γ.component 1 W')
    (hWW' : γ.component 1 (W ⊗ W')) :
    indHom h V (W ⊗ W') ((W ⊗ W')ᘁ : C) hWW' =
      (α_ (indObj S (duals S) V) W W').inv ≫ indHom h V W (Wᘁ : C) hW ▷ W' ≫
        (α_ W (indObj S (duals S) V) W').hom ≫ W ◁ indHom h V W' (W'ᘁ : C) hW' ≫
          (α_ W W' (indObj S (duals S) V)).inv := by
  rw [← indHom_tensor h V W (Wᘁ : C) W' (W'ᘁ : C) hW hW']
  simpa using (indHom_natural h V (W ⊗ W') ((W ⊗ W')ᘁ : C) (W ⊗ W') ((W'ᘁ : C) ⊗ (Wᘁ : C))
    hWW' hWW' (𝟙 _)).symm

/-- The half-braiding at the unit, for any dual of the unit, is the unit constraint. -/
theorem indHom_unit' (U' : C) [ExactPairing (𝟙_ C) U'] :
    indHom h V (𝟙_ C) U' γ.unit_mem =
      (ρ_ (indObj S (duals S) V)).hom ≫ (λ_ (indObj S (duals S) V)).inv := by
  rw [← indHom_unit h V]
  simpa using (indHom_natural h V (𝟙_ C) U' (𝟙_ C) (𝟙_ C)
    γ.unit_mem γ.unit_mem (𝟙 _)).symm

variable [PivotalCategoryB C]

/-- The induction of an object to the `G`-centre. -/
def induced : γ.GCentre :=
  ⟨indObj S (duals S) V,
    { β := fun U hU =>
        { hom := indHom h V U (Uᘁ : C) hU
          inv :=
            letI := PivotalCategoryB.leftDualPairing U
            ExactPairing.rotate (Uᘁ : C) U
              (indHom h V (Uᘁ : C) ((Uᘁ : C)ᘁ : C) (γ.rightDual_mem hU))
          hom_inv_id :=
            letI := PivotalCategoryB.leftDualPairing U
            relative_lax_hom_inv_id (D := γ.component 1)
              (fun W hW => indHom h V W (Wᘁ : C) hW)
              (fun hW hW' f => indHom_natural h V _ _ _ _ hW hW' f)
              (fun W W' hW hW' hWW' => indHom_dual_tensor h V W W' hW hW' hWW') (indHom_unit' h V _)
              (Uᘁ : C) U (γ.rightDual_mem hU) hU
          inv_hom_id :=
            letI := PivotalCategoryB.leftDualPairing U
            relative_lax_inv_hom_id (D := γ.component 1)
              (fun W hW => indHom h V W (Wᘁ : C) hW)
              (fun hW hW' f => indHom_natural h V _ _ _ _ hW hW' f)
              (fun W W' hW hW' hWW' => indHom_dual_tensor h V W W' hW hW' hWW') (indHom_unit' h V _)
              (Uᘁ : C) U (γ.rightDual_mem hU) hU }
      monoidal := fun W W' hW hW' hWW' => indHom_dual_tensor h V W W' hW hW' hWW'
      naturality := fun hW hW' f => indHom_natural h V _ _ _ _ hW hW' f }⟩

@[simp]
theorem induced_fst : (induced h V).1 = indObj S (duals S) V :=
  rfl

include h in
/-- The induction of a non-zero object of degree `g` is a non-zero object of degree `g`. -/
theorem exists_obj_ne_zero {g : G} (hV : γ.component g V) (h0 : 𝟙 V ≠ 0)
    (hu : ∃ u, Nonempty (S u ≅ 𝟙_ C)) :
    ∃ A : γ.GCentre, γ.component g A.1 ∧ 𝟙 A ≠ 0 := by
  refine ⟨induced h V, ?_, fun he => ?_⟩
  · refine γ.of_forall_hom_eq_zero fun a Z ha hZ (f : indObj S (duals S) V ⟶ Z) => ?_
    refine biproduct.hom_ext' _ _ fun i => ?_
    refine Eq.trans ?_ comp_zero.symm
    have hd : γ.component 1 ((S i)ᘁ : C) := γ.rightDual_mem (h.mem i)
    have hmem := γ.tensor_mem hd (γ.tensor_mem hV (h.mem i))
    rw [one_mul, mul_one] at hmem
    exact γ.eq_zero_of_ne (Ne.symm ha) hmem hZ _
  · obtain ⟨u, ⟨e⟩⟩ := hu
    have hz : 𝟙 (indObj S (duals S) V) = 0 := congrArg (fun f => f.f) he
    let e' : ((S u)ᘁ : C) ≅ 𝟙_ C :=
      { hom := rightMate (𝟙_ C) (𝟙_ C) (S u) ((S u)ᘁ : C) e.inv
        inv := rightMate (S u) ((S u)ᘁ : C) (𝟙_ C) (𝟙_ C) e.hom
        hom_inv_id := by rw [← rightMate_comp, e.hom_inv_id, rightMate_id]
        inv_hom_id := by rw [← rightMate_comp, e.inv_hom_id, rightMate_id] }
    let a : ((S u)ᘁ : C) ⊗ V ⊗ S u ≅ V :=
      whiskerRightIso e' _ ≪≫ λ_ _ ≪≫ whiskerLeftIso V e ≪≫ ρ_ V
    apply h0
    calc 𝟙 V = a.inv ≫ (inj S (duals S) V u ≫ 𝟙 (indObj S (duals S) V) ≫ prj S (duals S) V u) ≫ a.hom := by simp
      _ = 0 := by rw [hz]; simp

end TensorCat.Grading.GCentre
