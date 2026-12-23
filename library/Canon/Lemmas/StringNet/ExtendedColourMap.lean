/-
Morphisms of the colours of the discs act on the state spaces of an extended surface.
-/
import Canon.Lemmas.Center.Biproduct
import Canon.Lemmas.DrinfeldCenter.OfIso
import Canon.Lemmas.StringNet.ExtendedCylinder

/-!
# The cylinder operator of an extended surface is natural in the colours of the discs

The tube over an embedded disc of an extended surface is natural in the colour of the disc: a
morphism of the Drinfeld centre, applied to the leg to the marked point, commutes with the
loop around the marked point, which crosses the leg by the half-braiding. Hence morphisms of
the Drinfeld centre between the colours of the embedded discs, over any objects of the
category, induce a linear map between the state spaces that intertwines the cylinder operators
(`TuraevViro.cylinderOperator`), and isomorphic colours have conjugate cylinder operators.

## Main definitions

* `CategoryTheory.HalfBraiding.tensorUnit`: the tensor product of two half-braidings of the
  unit object, as a half-braiding of the unit object.
* `StringNet.extendedStateSpaceMap`: the linear map between the state spaces that morphisms of
  the colours induce.

## Main statements

* `StringNet.extendedStateSpaceMap_comp_cylinderOperator`: the map induced by
  morphisms of the colours intertwines the cylinder operators.
* `StringNet.exists_linearEquiv_comp_cylinderOperator_of_nonempty_iso`: isomorphic
  colours give conjugate cylinder operators.
* `StringNet.cylinderOperator_eq_add`: the cylinder operator for a direct sum of
  colours is the sum of the cylinder operators of the summands.
-/

universe w v u t

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The half-braiding of the unit object that is the half-braiding of the tensor product, in
the Drinfeld centre, of the unit object with two half-braidings, carried to the unit object
along the unit isomorphism. -/
noncomputable def HalfBraiding.tensorUnit (β₀ β₁ : HalfBraiding (𝟙_ C)) : HalfBraiding (𝟙_ C) :=
  (⟨𝟙_ C, β₀⟩ ⊗ ⟨𝟙_ C, β₁⟩ : Center C).2.ofIso (λ_ (𝟙_ C))

/-- The tensor product, in the Drinfeld centre, of the unit object with two half-braidings is
isomorphic to the unit object with the half-braiding `β₀.tensorUnit β₁`. -/
noncomputable def Center.tensorUnitIso (β₀ β₁ : HalfBraiding (𝟙_ C)) :
    (⟨𝟙_ C, β₀⟩ ⊗ ⟨𝟙_ C, β₁⟩ : Center C) ≅ ⟨𝟙_ C, β₀.tensorUnit β₁⟩ :=
  Center.isoOfIso (⟨𝟙_ C, β₀⟩ ⊗ ⟨𝟙_ C, β₁⟩ : Center C) (λ_ (𝟙_ C))

/-- The tensor product of two half-braidings of the unit object that are scalar at an object
`U` is the product of the two scalars at `U`. -/
theorem HalfBraiding.tensorUnit_hom (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {β₀ β₁ : HalfBraiding (𝟙_ C)} {U : C}
    {c₀ c₁ : k} (h₀ : (β₀.β U).hom = c₀ • ((λ_ U).hom ≫ (ρ_ U).inv))
    (h₁ : (β₁.β U).hom = c₁ • ((λ_ U).hom ≫ (ρ_ U).inv)) :
    ((β₀.tensorUnit β₁).β U).hom = (c₀ * c₁) • ((λ_ U).hom ≫ (ρ_ U).inv) := by
  have h : ((β₀.tensorUnit β₁).β U).hom =
      (λ_ (𝟙_ C)).inv ▷ U ≫ ((α_ (𝟙_ C) (𝟙_ C) U).hom ≫ 𝟙_ C ◁ (β₁.β U).hom ≫
        (α_ (𝟙_ C) U (𝟙_ C)).inv ≫ (β₀.β U).hom ▷ 𝟙_ C ≫ (α_ U (𝟙_ C) (𝟙_ C)).hom) ≫
        U ◁ (λ_ (𝟙_ C)).hom := rfl
  rw [h, h₀, h₁]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, smul_smul]
  congr 1
  monoidal

/-- A morphism of the Drinfeld centre passes through the crossing with a strand, for the
inverses of the half-braidings. -/
theorem Center.inv_β_comp_whiskerRight {y y' : Center C} (h : y ⟶ y') (P : C) :
    (y.2.β P).inv ≫ h.f ▷ P = P ◁ h.f ≫ (y'.2.β P).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact h.comm P

section Retract

open Limits TensorCat

variable [Preadditive C] [MonoidalPreadditive C]

/-- Two objects of the Drinfeld centre are retracts of an object of the Drinfeld centre over
any direct sum of their underlying objects, their direct sum: the two composites of a
projection and an inclusion have sum the identity. -/
theorem Center.exists_retracts (y₀ y₁ : Center C) (c : BinaryBicone y₀.1 y₁.1)
    (hc : c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt) :
    ∃ (y : Center C) (ψ₀ : y₀ ⟶ y) (π₀ : y ⟶ y₀) (ψ₁ : y₁ ⟶ y) (π₁ : y ⟶ y₁),
      y.1 = c.pt ∧ ψ₀ ≫ π₀ = 𝟙 y₀ ∧ ψ₁ ≫ π₁ = 𝟙 y₁ ∧
        π₀.f ≫ ψ₀.f + π₁.f ≫ ψ₁.f = 𝟙 y.1 := by
  classical
  let F : Fin 2 → DrinfeldCenter C := ![y₀, y₁]
  let b : Bicone fun j => (DrinfeldCenter.forget C).obj (F j) :=
    { pt := c.pt
      π := fun j => match j with
        | 0 => c.fst
        | 1 => c.snd
      ι := fun j => match j with
        | 0 => c.inl
        | 1 => c.inr
      ι_π := fun j j' => by
        fin_cases j <;> fin_cases j'
        · exact c.inl_fst.trans (by simp; rfl)
        · exact c.inl_snd.trans (by simp; rfl)
        · exact c.inr_fst.trans (by simp; rfl)
        · exact c.inr_snd.trans (by simp; rfl) }
  have hb : ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt := by
    rw [Fin.sum_univ_two]
    exact hc
  refine ⟨CenterBiproduct.pt F b hb, CenterBiproduct.ι F b hb 0, CenterBiproduct.π F b hb 0,
    CenterBiproduct.ι F b hb 1, CenterBiproduct.π F b hb 1, rfl, ?_, ?_, hc⟩
  · ext
    exact c.inl_fst
  · ext
    exact c.inr_snd

end Retract

end CategoryTheory

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct

section Hom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable {ι : Type t}

/-- A morphism of the Drinfeld centre passes through a strand that crosses the leg of an
embedded disc, is carried along the sides of the disc by `t` and is closed around its
vertex. -/
theorem crossing_comp_hom {y y' : Center C} (h : y ⟶ y') {P Q L L' P' : C}
    (cl : 𝟙_ C ⟶ P ⊗ Q) (ev : P' ⊗ Q ⟶ 𝟙_ C) (t : P ⊗ L ⟶ L' ⊗ P') (ψ : 𝟙_ C ⟶ y.1 ⊗ L) :
    cl ≫ ((ρ_ P).inv ≫ P ◁ (ψ ≫ h.f ▷ L) ≫ (α_ P y'.1 L).inv ≫ (y'.2.β P).inv ▷ L ≫
          (α_ y'.1 P L).hom ≫ y'.1 ◁ t ≫ (α_ y'.1 L' P').inv) ▷ Q ≫
        (α_ (y'.1 ⊗ L') P' Q).hom ≫ (y'.1 ⊗ L') ◁ ev ≫ (ρ_ (y'.1 ⊗ L')).hom =
      (cl ≫ ((ρ_ P).inv ≫ P ◁ ψ ≫ (α_ P y.1 L).inv ≫ (y.2.β P).inv ▷ L ≫
          (α_ y.1 P L).hom ≫ y.1 ◁ t ≫ (α_ y.1 L' P').inv) ▷ Q ≫
        (α_ (y.1 ⊗ L') P' Q).hom ≫ (y.1 ⊗ L') ◁ ev ≫ (ρ_ (y.1 ⊗ L')).hom) ≫ h.f ▷ L' := by
  have key : (ρ_ P).inv ≫ P ◁ (ψ ≫ h.f ▷ L) ≫ (α_ P y'.1 L).inv ≫ (y'.2.β P).inv ▷ L ≫
        (α_ y'.1 P L).hom ≫ y'.1 ◁ t ≫ (α_ y'.1 L' P').inv =
      ((ρ_ P).inv ≫ P ◁ ψ ≫ (α_ P y.1 L).inv ≫ (y.2.β P).inv ▷ L ≫
        (α_ y.1 P L).hom ≫ y.1 ◁ t ≫ (α_ y.1 L' P').inv) ≫ (h.f ▷ L') ▷ P' := by
    simp only [Category.assoc]
    rw [← associator_inv_naturality_left, whisker_exchange_assoc,
      ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
      Center.inv_β_comp_whiskerRight, comp_whiskerRight_assoc,
      ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc]
  rw [key, comp_whiskerRight]
  simp only [Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ← associator_naturality_left_assoc]

/-- A morphism of colours passes through the strands that dress the vertex of a 2-cell: the
strand that crosses the leg of an embedded disc crosses it by the half-braidings of the two
colours, with which a morphism of the Drinfeld centre commutes. -/
theorem discDressWord_comp_discWordMap {A P S : ι → C} (s : ι → ι)
    (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (n : ℕ) (i : ι) {Q : C} (cl : 𝟙_ C ⟶ P i ⊗ Q)
    (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C) :
    ∀ {y y' : Option (Center C)} (h : DiscHom y y')
      (ψ : 𝟙_ C ⟶ discWord y (listObj A (List.iterate s i n))),
      discDressWord s κ n i cl ev y' (ψ ≫ discWordMap h _) =
        discDressWord s κ n i cl ev y ψ ≫ discWordMap h _
  | none, none, _, ψ => by
      exact (congrArg (dressWord s κ n i cl ev) (Category.comp_id ψ)).trans
        (Category.comp_id _).symm
  | some y, some y', h, ψ => by
      show discDressWord s κ n i cl ev (some y') (ψ ≫ h.f ▷ _) =
        discDressWord s κ n i cl ev (some y) ψ ≫ h.f ▷ _
      exact crossing_comp_hom h cl ev (thread s κ n i) ψ
  | none, some _, h, _ => h.elim
  | some _, none, h, _ => h.elim

/-- Two ordinary 2-cells, or two embedded discs with isomorphic colours, have morphisms of
colours in both directions whose actions on the words are inverse to each other. -/
theorem exists_discHom_inverse {y y' : Option (Center C)}
    (hy : (y = none ∧ y' = none) ∨
      ∃ z z' : Center C, y = some z ∧ y' = some z' ∧ Nonempty (z ≅ z')) :
    ∃ (h : DiscHom y y') (g : DiscHom y' y),
      (∀ W, discWordMap h W ≫ discWordMap g W = 𝟙 _) ∧
        ∀ W, discWordMap g W ≫ discWordMap h W = 𝟙 _ := by
  rcases hy with ⟨rfl, rfl⟩ | ⟨z, z', rfl, rfl, ⟨e⟩⟩
  · exact ⟨PUnit.unit, PUnit.unit, fun W => Category.comp_id _, fun W => Category.comp_id _⟩
  · refine ⟨e.hom, e.inv, fun W => ?_, fun W => ?_⟩
    · show e.hom.f ▷ W ≫ e.inv.f ▷ W = 𝟙 _
      rw [← comp_whiskerRight, ← Center.comp_f, e.hom_inv_id, Center.id_f, id_whiskerRight]
    · show e.inv.f ▷ W ≫ e.hom.f ▷ W = 𝟙 _
      rw [← comp_whiskerRight, ← Center.comp_f, e.inv_hom_id, Center.id_f, id_whiskerRight]

/-- The morphisms of colours of the two faces of a surface whose first face is an embedded disc
and whose second face is an ordinary 2-cell, for a morphism of the Drinfeld centre between two
colours of the disc. -/
def discHomFirst {y y' : Center C} (h : y ⟶ y') :
    ∀ f : Fin 2, DiscHom ((![some y, none] : Fin 2 → Option (Center C)) f)
      ((![some y', none] : Fin 2 → Option (Center C)) f)
  | 0 => h
  | 1 => PUnit.unit

/-- A morphism of the colours of the disc with a retraction acts on the words of the two faces
with a retraction. -/
theorem discWordMap_discHomFirst_comp {y y' : Center C} (h : y ⟶ y') (g : y' ⟶ y)
    (hg : h ≫ g = 𝟙 y) (f : Fin 2) (W : C) :
    discWordMap (discHomFirst h f) W ≫ discWordMap (discHomFirst g f) W = 𝟙 _ := by
  fin_cases f
  · show h.f ▷ W ≫ g.f ▷ W = 𝟙 _
    rw [← comp_whiskerRight, ← Center.comp_f, hg, Center.id_f, id_whiskerRight]
  · exact Category.comp_id _

end Hom

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- A morphism of colours passes through the loops around the vertices of a 2-cell: the tube
over an embedded disc is natural in the colour of the disc. -/
theorem discCornerVertex_comp_discWordMap (a : V → C) (X : E → C) (f : F)
    {y y' : Option (Center C)} (h : DiscHom y y')
    (ψ : 𝟙_ C ⟶ discWord y (boundaryWord M o base X f)) :
    discCornerVertex o base a X f y' (ψ ≫ discWordMap h _) =
      discCornerVertex o base a X f y ψ ≫ discWordMap h _ := by
  unfold discCornerVertex
  rw [Category.assoc, discMap_comp_discWordMap, ← Category.assoc]
  exact congrArg (· ≫ _) (discDressWord_comp_discWordMap _ _ _ _ _ _ h ψ)

end Vertex

section Cells

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) {Y Y' : F → Option (Center C)}

/-- The prisms and the tubes commute with the action of morphisms of the colours. -/
theorem discWordMapTensor_comp_discLoopsTensor (h : ∀ f, DiscHom (Y f) (Y' f)) (a : V → C)
    (X : E → C) :
    discWordMapTensor k M o base h (loopColour o a X) ∘ₗ discLoopsTensor k M o base Y a X =
      discLoopsTensor k M o base Y' a X ∘ₗ discWordMapTensor k M o base h X := by
  unfold discWordMapTensor discLoopsTensor
  rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  congr 1
  funext f
  ext ψ
  exact (discCornerVertex_comp_discWordMap o base a X f (h f) ψ).symm

variable {Y₀ Y₁ : F → Option (Center C)}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- Two families of morphisms of colours whose actions on the words compose to the identity
away from the 2-cell `f₀` act on the vertex colours, one after the other, as the composite at
`f₀` and the identity elsewhere. -/
theorem discWordMap_comp_eq_update [DecidableEq F] (h : ∀ f, DiscHom (Y f) (Y' f))
    (g : ∀ f, DiscHom (Y' f) (Y f)) (f₀ : F)
    (hne : ∀ f, f ≠ f₀ → ∀ W, discWordMap (h f) W ≫ discWordMap (g f) W = 𝟙 _) (X : E → C) :
    (fun f => Linear.rightComp k (𝟙_ C) (discWordMap (g f) (boundaryWord M o base X f)) ∘ₗ
        Linear.rightComp k (𝟙_ C) (discWordMap (h f) (boundaryWord M o base X f))) =
      Function.update (fun f => (LinearMap.id :
          (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X f)) →ₗ[k] _)) f₀
        (Linear.rightComp k (𝟙_ C) (discWordMap (g f₀) (boundaryWord M o base X f₀)) ∘ₗ
          Linear.rightComp k (𝟙_ C) (discWordMap (h f₀) (boundaryWord M o base X f₀))) := by
  funext f
  by_cases hf : f = f₀
  · subst hf
    rw [Function.update_self]
  · rw [Function.update_of_ne hf]
    ext ψ
    simp only [LinearMap.comp_apply, Linear.rightComp_apply, Category.assoc, hne f hf,
      Category.comp_id, LinearMap.id_apply]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- **A colour that is a direct sum, on the vertex colours.**  If the colour of the 2-cell `f₀`
is a direct sum of two colours, with projections `π₀`, `π₁` and inclusions `ψ₀`, `ψ₁`, and the
other 2-cells keep their colours, the two composites of a projection and an inclusion act on
the vertex colours with sum the identity. -/
theorem discWordMapTensor_comp_add_comp [DecidableEq F] (ψ₀ : ∀ f, DiscHom (Y₀ f) (Y f))
    (π₀ : ∀ f, DiscHom (Y f) (Y₀ f)) (ψ₁ : ∀ f, DiscHom (Y₁ f) (Y f))
    (π₁ : ∀ f, DiscHom (Y f) (Y₁ f)) (f₀ : F)
    (hf₀ : ∀ W, discWordMap (π₀ f₀) W ≫ discWordMap (ψ₀ f₀) W +
      discWordMap (π₁ f₀) W ≫ discWordMap (ψ₁ f₀) W = 𝟙 _)
    (h₀ : ∀ f, f ≠ f₀ → ∀ W, discWordMap (π₀ f) W ≫ discWordMap (ψ₀ f) W = 𝟙 _)
    (h₁ : ∀ f, f ≠ f₀ → ∀ W, discWordMap (π₁ f) W ≫ discWordMap (ψ₁ f) W = 𝟙 _) (X : E → C) :
    discWordMapTensor k M o base ψ₀ X ∘ₗ discWordMapTensor k M o base π₀ X +
      discWordMapTensor k M o base ψ₁ X ∘ₗ discWordMapTensor k M o base π₁ X =
        LinearMap.id := by
  unfold discWordMapTensor
  rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp,
    discWordMap_comp_eq_update k M o base π₀ ψ₀ f₀ h₀,
    discWordMap_comp_eq_update k M o base π₁ ψ₁ f₀ h₁, ← PiTensorProduct.map_update_add]
  have hsum : Linear.rightComp k (𝟙_ C) (discWordMap (ψ₀ f₀) (boundaryWord M o base X f₀)) ∘ₗ
        Linear.rightComp k (𝟙_ C) (discWordMap (π₀ f₀) (boundaryWord M o base X f₀)) +
      Linear.rightComp k (𝟙_ C) (discWordMap (ψ₁ f₀) (boundaryWord M o base X f₀)) ∘ₗ
        Linear.rightComp k (𝟙_ C) (discWordMap (π₁ f₀) (boundaryWord M o base X f₀)) =
      LinearMap.id := by
    ext ψ
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Linear.rightComp_apply,
      Category.assoc, LinearMap.id_apply]
    rw [← Preadditive.comp_add, hf₀, Category.comp_id]
  rw [hsum, Function.update_eq_self, PiTensorProduct.map_id]

end Cells

section Project

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) {Y Y' : F → Option (Center C)}

/-- The vertical 2-cells commute with the action of morphisms of the colours. -/
theorem discWordMapTensor_comp_discProject (h : ∀ f, DiscHom (Y f) (Y' f)) (X X' : E → C) :
    discWordMapTensor k M o base h X' ∘ₗ discProject k M o base Y X X' =
      discProject k M o base Y' X X' ∘ₗ discWordMapTensor k M o base h X := by
  classical
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  let _ : Fintype E := Fintype.ofFinite E
  have hα : ∀ α : ∀ e, Fin (Module.finrank k (X e ⟶ X' e)),
      discWordMapTensor k M o base h X' ∘ₗ
          (PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C)
            (discMap (Y f) (listMap (fun d => signedMap (o.1 d)
                (traceBasis k (X (M.edge d)) (X' (M.edge d)) (α (M.edge d)))
                (traceDualBasis k (X (M.edge d)) (X' (M.edge d)) (α (M.edge d))))
              (walk M (base f))))) =
        (PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C)
            (discMap (Y' f) (listMap (fun d => signedMap (o.1 d)
                (traceBasis k (X (M.edge d)) (X' (M.edge d)) (α (M.edge d)))
                (traceDualBasis k (X (M.edge d)) (X' (M.edge d)) (α (M.edge d))))
              (walk M (base f))))) ∘ₗ discWordMapTensor k M o base h X := by
    intro α
    unfold discWordMapTensor
    rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
    congr 1
    funext f
    ext ψ
    simp only [LinearMap.comp_apply, Linear.rightComp_apply, Category.assoc]
    rw [discMap_comp_discWordMap]
  refine LinearMap.ext fun y => ?_
  unfold discProject
  simp only [finsum_eq_sum_of_fintype, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun α _ => LinearMap.congr_fun (hα α) y

end Project

section Space

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) {Y Y' : F → Option (Center C)}

open Classical in
/-- The linear map between the state spaces of an extended surface with two colourings of its
embedded discs that is induced by morphisms of the colours: on the summand of every labelling
of the edges, composition with the morphism at the leg of every embedded disc. -/
noncomputable def extendedStateSpaceMap (h : ∀ f, DiscHom (Y f) (Y' f)) :
    extendedStateSpace k C M o base Y →ₗ[k] extendedStateSpace k C M o base Y' :=
  DirectSum.toModule k (E → SimpleClass C) (extendedStateSpace k C M o base Y') fun l =>
    discLabelIncl k M o base Y' l ∘ₗ discWordMapTensor k M o base.1 h fun e => (l e).out

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsSpherical C] [IsFusion k C] in
/-- The map induced by morphisms of the colours, on the summand of a labelling. -/
theorem extendedStateSpaceMap_discLabelIncl (h : ∀ f, DiscHom (Y f) (Y' f))
    (l : E → SimpleClass C)
    (y : ⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))) :
    extendedStateSpaceMap k M o base h (discLabelIncl k M o base Y l y) =
      discLabelIncl k M o base Y' l
        (discWordMapTensor k M o base.1 h (fun e => (l e).out) y) := by
  classical
  exact DirectSum.toModule_lof (M := fun l : E → SimpleClass C =>
    ⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)))
    k l y

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsSpherical C] [IsFusion k C] in
/-- The map induced by morphisms of the colours is, on the summand of every labelling, the
tensor product over the 2-cells of the compositions with the morphisms on the legs. -/
theorem extendedStateSpaceMap_comp_discLabelIncl (h : ∀ f, DiscHom (Y f) (Y' f))
    (l : E → SimpleClass C) :
    extendedStateSpaceMap k M o base h ∘ₗ discLabelIncl k M o base Y l =
      discLabelIncl k M o base Y' l ∘ₗ
        discWordMapTensor k M o base.1 h fun e => (l e).out :=
  LinearMap.ext fun y => extendedStateSpaceMap_discLabelIncl k M o base h l y

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsSpherical C] [IsFusion k C] in
/-- The maps induced by two families of morphisms of the colours whose actions on the words of
the 2-cells compose to the identity compose to the identity of the state space. -/
theorem extendedStateSpaceMap_comp_eq_id (h : ∀ f, DiscHom (Y f) (Y' f))
    (g : ∀ f, DiscHom (Y' f) (Y f))
    (hg : ∀ f W, discWordMap (h f) W ≫ discWordMap (g f) W = 𝟙 _) :
    extendedStateSpaceMap k M o base g ∘ₗ extendedStateSpaceMap k M o base h =
      LinearMap.id := by
  refine discLabelIncl_hom_ext k M o base Y fun l y => ?_
  rw [LinearMap.comp_apply, extendedStateSpaceMap_discLabelIncl,
    extendedStateSpaceMap_discLabelIncl, LinearMap.id_apply]
  congr 1
  unfold discWordMapTensor
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hid : (fun f => Linear.rightComp k (𝟙_ C) (discWordMap (g f)
        (boundaryWord M o base.1 (fun e => (l e).out) f)) ∘ₗ
      Linear.rightComp k (𝟙_ C) (discWordMap (h f)
        (boundaryWord M o base.1 (fun e => (l e).out) f))) = fun _ => LinearMap.id := by
    funext f
    ext ψ
    simp only [LinearMap.comp_apply, Linear.rightComp_apply, Category.assoc, hg,
      Category.comp_id, LinearMap.id_apply]
  rw [hid, PiTensorProduct.map_id, LinearMap.id_apply]

variable {Y₀ Y₁ : F → Option (Center C)}

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsSpherical C] [IsFusion k C] in
/-- **A colour that is a direct sum, on the state spaces.**  If the colour of the 2-cell `f₀`
is a direct sum of two colours and the other 2-cells keep their colours, the maps of the state
spaces induced by the two composites of a projection and an inclusion have sum the
identity. -/
theorem extendedStateSpaceMap_comp_add_comp [DecidableEq F] (ψ₀ : ∀ f, DiscHom (Y₀ f) (Y f))
    (π₀ : ∀ f, DiscHom (Y f) (Y₀ f)) (ψ₁ : ∀ f, DiscHom (Y₁ f) (Y f))
    (π₁ : ∀ f, DiscHom (Y f) (Y₁ f)) (f₀ : F)
    (hf₀ : ∀ W, discWordMap (π₀ f₀) W ≫ discWordMap (ψ₀ f₀) W +
      discWordMap (π₁ f₀) W ≫ discWordMap (ψ₁ f₀) W = 𝟙 _)
    (h₀ : ∀ f, f ≠ f₀ → ∀ W, discWordMap (π₀ f) W ≫ discWordMap (ψ₀ f) W = 𝟙 _)
    (h₁ : ∀ f, f ≠ f₀ → ∀ W, discWordMap (π₁ f) W ≫ discWordMap (ψ₁ f) W = 𝟙 _) :
    extendedStateSpaceMap k M o base ψ₀ ∘ₗ extendedStateSpaceMap k M o base π₀ +
      extendedStateSpaceMap k M o base ψ₁ ∘ₗ extendedStateSpaceMap k M o base π₁ =
        LinearMap.id := by
  refine discLabelIncl_hom_ext k M o base Y fun l y => ?_
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    extendedStateSpaceMap_discLabelIncl, extendedStateSpaceMap_discLabelIncl,
    extendedStateSpaceMap_discLabelIncl, extendedStateSpaceMap_discLabelIncl, ← map_add,
    LinearMap.id_apply]
  congr 1
  exact LinearMap.congr_fun
    (discWordMapTensor_comp_add_comp k M o base.1 ψ₀ π₀ ψ₁ π₁ f₀ hf₀ h₀ h₁ _) y

end Space

section Operator

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) {Y Y' : F → Option (Center C)}

/-- **The cylinder operator is natural in the colours of the embedded discs.**  Morphisms of
the Drinfeld centre between the colours of the embedded discs of an extended surface induce a
linear map between the state spaces that intertwines the cylinder operators. -/
theorem extendedStateSpaceMap_comp_cylinderOperator (h : ∀ f, DiscHom (Y f) (Y' f))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    extendedStateSpaceMap k M o base h ∘ₗ TuraevViro.cylinderOperator k M o base Y r =
      TuraevViro.cylinderOperator k M o base Y' r ∘ₗ extendedStateSpaceMap k M o base h := by
  classical
  refine discLabelIncl_hom_ext k M o base Y fun l y => ?_
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype V := Fintype.ofFinite V
  rw [LinearMap.comp_apply, LinearMap.comp_apply, extendedStateSpaceMap_discLabelIncl,
    cylinderOperator_discLabelIncl, cylinderOperator_discLabelIncl, map_smul]
  congr 1
  simp only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun κ _ => ?_
  rw [extendedStateSpaceMap_discLabelIncl]
  congr 2
  exact (LinearMap.congr_fun (discWordMapTensor_comp_discProject k M o base.1 h _ _) _).trans
    (congrArg _ (LinearMap.congr_fun
      (discWordMapTensor_comp_discLoopsTensor k M o base.1 h _ _) y))

/-- **Isomorphic colours give conjugate cylinder operators.**  Let `Y` and `Y'` be two
colourings of an extended surface with the same embedded discs, the colours of every disc
isomorphic in the Drinfeld centre. Then there is an isomorphism of the state spaces that
carries the cylinder operator for `Y` to the cylinder operator for `Y'`. -/
theorem exists_linearEquiv_comp_cylinderOperator_of_nonempty_iso
    (Y Y' : F → Option (Center C))
    (hY : ∀ f, (Y f = none ∧ Y' f = none) ∨
      ∃ y y' : Center C, Y f = some y ∧ Y' f = some y' ∧ Nonempty (y ≅ y'))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    ∃ Φ : extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M o base Y',
      Φ.toLinearMap ∘ₗ TuraevViro.cylinderOperator k M o base Y r =
        TuraevViro.cylinderOperator k M o base Y' r ∘ₗ Φ.toLinearMap := by
  choose h g hhg hgh using fun f => exists_discHom_inverse (hY f)
  exact ⟨LinearEquiv.ofLinearMap (extendedStateSpaceMap k M o base h)
      (extendedStateSpaceMap k M o base g)
      (extendedStateSpaceMap_comp_eq_id k M o base g h hgh)
      (extendedStateSpaceMap_comp_eq_id k M o base h g hhg),
    extendedStateSpaceMap_comp_cylinderOperator k M o base h r⟩

/-- For two colourings with the same embedded discs and isomorphic colours, an isomorphism of
the state spaces carries the range of the cylinder operator of the first onto the range of the
cylinder operator of the second. -/
theorem exists_linearEquiv_map_range_cylinderOperator_of_nonempty_iso
    (Y Y' : F → Option (Center C))
    (hY : ∀ f, (Y f = none ∧ Y' f = none) ∨
      ∃ y y' : Center C, Y f = some y ∧ Y' f = some y' ∧ Nonempty (y ≅ y'))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    ∃ Φ : extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M o base Y',
      (LinearMap.range (TuraevViro.cylinderOperator k M o base Y r)).map Φ.toLinearMap =
        LinearMap.range (TuraevViro.cylinderOperator k M o base Y' r) := by
  obtain ⟨Φ, h⟩ :=
    exists_linearEquiv_comp_cylinderOperator_of_nonempty_iso k M o base Y Y' hY r
  refine ⟨Φ, ?_⟩
  rw [← LinearMap.range_comp, h, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

variable {Y₀ Y₁ : F → Option (Center C)}

/-- **The cylinder operator for a direct sum of colours.**  If the colour of the 2-cell `f₀` is
a direct sum of two colours and the other 2-cells keep their colours, the cylinder operator is
the sum of the cylinder operators for the two summands, carried to the state space by the
projections and the inclusions. -/
theorem cylinderOperator_eq_add [DecidableEq F] (ψ₀ : ∀ f, DiscHom (Y₀ f) (Y f))
    (π₀ : ∀ f, DiscHom (Y f) (Y₀ f)) (ψ₁ : ∀ f, DiscHom (Y₁ f) (Y f))
    (π₁ : ∀ f, DiscHom (Y f) (Y₁ f)) (f₀ : F)
    (hf₀ : ∀ W, discWordMap (π₀ f₀) W ≫ discWordMap (ψ₀ f₀) W +
      discWordMap (π₁ f₀) W ≫ discWordMap (ψ₁ f₀) W = 𝟙 _)
    (h₀ : ∀ f, f ≠ f₀ → ∀ W, discWordMap (π₀ f) W ≫ discWordMap (ψ₀ f) W = 𝟙 _)
    (h₁ : ∀ f, f ≠ f₀ → ∀ W, discWordMap (π₁ f) W ≫ discWordMap (ψ₁ f) W = 𝟙 _)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    TuraevViro.cylinderOperator k M o base Y r =
      extendedStateSpaceMap k M o base ψ₀ ∘ₗ TuraevViro.cylinderOperator k M o base Y₀ r ∘ₗ
          extendedStateSpaceMap k M o base π₀ +
        extendedStateSpaceMap k M o base ψ₁ ∘ₗ TuraevViro.cylinderOperator k M o base Y₁ r ∘ₗ
          extendedStateSpaceMap k M o base π₁ := by
  have hid := extendedStateSpaceMap_comp_add_comp k M o base ψ₀ π₀ ψ₁ π₁ f₀ hf₀ h₀ h₁
  have n₀ := extendedStateSpaceMap_comp_cylinderOperator k M o base ψ₀ r
  have n₁ := extendedStateSpaceMap_comp_cylinderOperator k M o base ψ₁ r
  rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, n₀, n₁, LinearMap.comp_assoc,
    LinearMap.comp_assoc, ← LinearMap.comp_add, hid, LinearMap.comp_id]

end Operator

end StringNet
