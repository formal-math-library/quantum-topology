/-
Loops coloured by the unit object on an extended surface.
-/
import Canon.Lemmas.StringNet.ExtendedLoopThread
import Canon.Lemmas.StringNet.ExtendedLoops
import Canon.Lemmas.StringNet.LoopUnit
import Canon.Lemmas.StringNet.VertexLoopForm

/-!
# Loops coloured by the unit object on an extended surface

The strand from the marked point of a 2-cell crosses a strand coloured by the unit object by the
unitors, since a half-braiding is monoidal. So loops coloured by the unit object are invisible
on an extended surface also at the marked points.

## Main results

* `StringNet.discCross_unit`: the crossing with the unit object is the composite of the unitors.
* `StringNet.extendedCornerVertex_unit`: the vertex with loops coloured by the unit object.
* `StringNet.extendedLoops_unit`: adding these loops is the identity.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Cross

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The crossing of the strand from the marked point of a 2-cell with the unit object is the
composite of the unitors. -/
theorem discCross_unit (y : Option (Center C)) :
    discCross y (𝟙_ C) = (ρ_ (discSource y)).hom ≫ (λ_ (discSource y)).inv := by
  cases y with
  | none =>
    change (λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv
    rw [unitors_equal, unitors_inv_equal]
  | some y =>
    obtain ⟨u, hi, hβ⟩ : ∃ u : y.1 ⟶ y.1, IsIso u ∧
        (y.2.β (𝟙_ C)).hom = (ρ_ y.1).hom ≫ u ≫ (λ_ y.1).inv :=
      ⟨((ρ_ y.1).symm ≪≫ y.2.β (𝟙_ C) ≪≫ λ_ y.1).hom, inferInstance, by simp⟩
    have hnat := y.2.naturality (λ_ (𝟙_ C)).hom
    rw [y.2.monoidal, hβ] at hnat
    have hu : u ≫ u = u := by
      calc u ≫ u
          = 𝟙 _ ⊗≫ (((α_ y.1 (𝟙_ C) (𝟙_ C)).inv ≫
              ((ρ_ y.1).hom ≫ u ≫ (λ_ y.1).inv) ▷ 𝟙_ C ≫
              (α_ (𝟙_ C) y.1 (𝟙_ C)).hom ≫
              𝟙_ C ◁ ((ρ_ y.1).hom ≫ u ≫ (λ_ y.1).inv) ≫
              (α_ (𝟙_ C) (𝟙_ C) y.1).inv) ≫ (λ_ (𝟙_ C)).hom ▷ y.1) ⊗≫ 𝟙 _ := by
            monoidal
        _ = 𝟙 _ ⊗≫ (y.1 ◁ (λ_ (𝟙_ C)).hom ≫
              (ρ_ y.1).hom ≫ u ≫ (λ_ y.1).inv) ⊗≫ 𝟙 _ := by
            rw [hnat]
        _ = u := by monoidal
    have h1 : u = 𝟙 y.1 :=
      (cancel_epi u).1 (hu.trans (Category.comp_id _).symm)
    change (y.2.β (𝟙_ C)).hom = _
    rw [hβ, h1, Category.id_comp]
    rfl

/-- A strand coloured by the unit object laid around a vertex is invisible. -/
theorem crossClose_unit_strand {H W L : C} (F : W ⟶ L) (ψ : H ⟶ W) :
    crossClose ((ρ_ H).hom ≫ (λ_ H).inv) (λ_ (𝟙_ C)).inv (λ_ (𝟙_ C)).hom
        ((λ_ W).hom ≫ F ≫ (ρ_ L).inv) ψ = ψ ≫ F := by
  unfold crossClose
  monoidal

end Cross

section Loop

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The vertex in a 2-cell of an extended surface after loops coloured by the unit object have
been added is the vertex of the graph, up to the identification of every strand with the strand
between the loops. -/
theorem extendedCornerVertex_unit (X : E → C) (f : F) (y : Option (Center C))
    (ψ : discSource y ⟶ boundaryWord M o base X f) :
    extendedCornerVertex o base (fun _ : V => 𝟙_ C) (fun _ => η_ (𝟙_ C) (unitDual C)) X f y ψ =
      ψ ≫ listMap (fun d => signedHom (o.1 d) (unitLegIso C (X (M.edge d))))
        (walk M (base f)) := by
  have hleg : ∀ d : D, (unitLegIso C (leg M o X d)).hom ≫ loopConv o (fun _ : V => 𝟙_ C) X d =
      signedHom (o.1 d) (unitLegIso C (X (M.edge d))) :=
    fun d => unitLegIso_hom_comp_loopConvAux o X d (o.1 d) rfl
  have hκ : (fun _ : D => η_ (𝟙_ C) (unitDual C) ≫ (𝟙 (𝟙_ C) ⊗ₘ (unitDualIso C).hom)) =
      fun _ => (λ_ (𝟙_ C)).inv := by
    funext _
    rw [id_tensorHom, coevaluation_comp_unitDualIso_hom, unitors_inv_equal]
  have ht := thread_natural_strand (A := leg M o X) (s := ⇑(M.rot⁻¹ * M.flip))
    (P := fun _ => unitDual C) (S := fun _ => 𝟙_ C) (P₂ := fun _ => 𝟙_ C) (S₂ := fun _ => 𝟙_ C)
    (fun _ => η_ (𝟙_ C) (unitDual C)) (fun _ => (unitDualIso C).hom) (fun _ => 𝟙 (𝟙_ C))
    (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f)
  rw [hκ, thread_unit] at ht
  have key := crossClose_natural_strand (c := discCross y (unitDual C))
    (cl := pivotalCoevaluation (𝟙_ C)) (cl' := (λ_ (𝟙_ C)).inv)
    (ev := ε_ (𝟙_ C) (unitDual C)) (ev' := (λ_ (𝟙_ C)).hom)
    (unitDualIso C).hom (unitDualIso C).hom (𝟙 (𝟙_ C)) _ (discCross_natural y _)
    (by rw [tensorHom_id, pivotalCoevaluation_unit, unitors_inv_equal])
    (by rw [tensorHom_id, unitors_equal, unitDualIso_hom_whiskerRight_comp]) ht ψ
  rw [discCross_unit, crossClose_unit_strand] at key
  have hinv : ∀ d : D, ((unitDualIso C).hom ▷ leg M o X d ⊗ₘ 𝟙 (𝟙_ C)) ≫
      ((unitDualIso C).inv ▷ leg M o X d ⊗ₘ 𝟙 (𝟙_ C)) ≫ loopConv o (fun _ : V => 𝟙_ C) X d =
        loopConv o (fun _ : V => 𝟙_ C) X d := by
    intro d
    rw [tensorHom_comp_tensorHom_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
      Category.comp_id, id_tensorHom_id, Category.id_comp]
  have hstep : ∀ d : D, ((λ_ (leg M o X d)).inv ≫ (ρ_ (𝟙_ C ⊗ leg M o X d)).inv) ≫
      ((unitDualIso C).inv ▷ leg M o X d ⊗ₘ 𝟙 (𝟙_ C)) ≫ loopConv o (fun _ : V => 𝟙_ C) X d =
        signedHom (o.1 d) (unitLegIso C (X (M.edge d))) := by
    intro d
    rw [← hleg d]
    dsimp only [unitLegIso]
    rw [tensorHom_id, Category.assoc, Category.assoc, ← rightUnitor_inv_naturality_assoc,
      Category.assoc]
  dsimp only [extendedCornerVertex]
  rw [discCornerDress_eq_crossClose, eqToHom_refl, Category.id_comp,
    listMap_congr (fun d _ => (hinv d).symm), listMap_comp, ← Category.assoc, key,
    Category.assoc, ← listMap_comp]
  exact congrArg _ (listMap_congr fun d _ => hstep d)

/-- The vertex in a 2-cell of an extended surface after loops coloured by the unit object have
been added, in terms of `StringNet.unitLoopIso`. -/
theorem extendedCornerVertex_unit_eq (X : E → C) (f : F) (y : Option (Center C))
    (ψ : discSource y ⟶ boundaryWord M o base X f) :
    extendedCornerVertex o base (fun _ : V => 𝟙_ C)
        (fun z => η_ ((fun _ : V => 𝟙_ C) (M.vert ((M.rot⁻¹ * M.flip) z))) _) X f y ψ =
      ψ ≫ listMap (fun x => signedMap (o.1 x) (unitLoopIso o X (M.edge x)).hom
        (unitLoopIso o X (M.edge x)).inv) (walk M (base f)) := by
  refine (extendedCornerVertex_unit o base X f y ψ).trans ?_
  congr 2
  funext x
  exact signedHom_eq_signedMap _ _

end Loop

section Space

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- On an extended surface, adding loops coloured by the unit object around the vertices does
not change the class of a coloured graph. -/
theorem extendedLoops_unit :
    extendedLoops k M o base Y (fun _ : V => 𝟙_ C) = LinearMap.id := by
  refine extendedHom_ext fun X ψ => ?_
  rw [LinearMap.id_apply, extendedLoops_mk,
    extendedMk_comp_signedHom k o base Y (fun e => unitLegIso C (X e)) ψ]
  exact congrArg (extendedMk k M o base Y (loopColour o (fun _ : V => 𝟙_ C) X))
    (funext fun f => extendedCornerVertex_unit o base X f (Y f) (ψ f))

end Space

end StringNet
