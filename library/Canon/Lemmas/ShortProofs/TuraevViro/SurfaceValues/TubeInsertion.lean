/-
The map of state spaces of a tube between two embedded discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.CircleVertex
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeThread
import Canon.StringNet.ExtendedStateSpace

/-!
# The states of two discs as states of the tube between them

Two embedded discs `f`, `g` coloured by objects `z₁`, `z₂` of the Drinfeld centre with a pairing
`π : z₂ ⊗ z₁ ⟶ 𝟙` are traded for the tube between them.  The vertices of the two discs give the
vertex `circleVertex` of the tube, for every colour of the new edge; the other vertices and the
other labels are kept.

## Main definitions

* `tubeColours`: the colours of the 2-cells with the tube.
* `tubeWordIso`, `oldWord`: the words of the 2-cells with the tube.
* `tubeTensor`: the map on the states of one labelling.
* `tubeInsertion`: the map on the state spaces, with the weight `r κ` of the new edge.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat
open scoped TensorProduct

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F}

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (o : Orientation M) (h : f ≠ g)

open Classical in
/-- The colours of the 2-cells with a tube between `f` and `g`: the tube is an ordinary 2-cell. -/
def tubeColours (f g : F) (Y : F → Option (Center C)) (a : {a : F // a ≠ g}) :
    Option (Center C) :=
  if a.1 = f then none else Y a.1

variable [RightRigidCategory C] (Y : F → Option (Center C)) (X : E ⊕ PUnit.{t + 1} → C)

/-- The legs of the old darts are those of the old decomposition. -/
theorem leg_tubeMap_inl (d : D) :
    leg M o (fun e => X (Sum.inl e)) d =
      leg (tubeMap M base h) (tubeOrientation base o h) X (Sum.inl d) :=
  rfl

/-- The word of the tube. -/
def tubeWordIso :
    boundaryWord M o base.1 (fun e => X (Sum.inl e)) f ⊗ (X (Sum.inr PUnit.unit) ⊗
        (boundaryWord M o base.1 (fun e => X (Sum.inl e)) g ⊗
          ((X (Sum.inr PUnit.unit))ᘁ : C))) ≅
      boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 X
        ⟨f, h⟩ :=
  tubeMapWordIso h (leg (tubeMap M base h) (tubeOrientation base o h) X)

/-- The word of a 2-cell away from the tube is the old word. -/
theorem discWord_tubeMap_of_ne (a : {a : F // a ≠ g}) (ha : a.1 ≠ f) :
    discWord (Y a.1) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) a.1) =
      discWord (tubeColours f g Y a)
        (boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 X a) := by
  classical
  exact congrArg₂ discWord (if_neg ha).symm
    ((listObj_eq_of_map (ι := Sum.inl) (leg_tubeMap_inl o h X) rfl).trans
      (congrArg (listObj _) (walk_tubeMap_of_ne M base h ha a.2).symm))

/-- The word of a 2-cell away from the tube, and zero on the tube. -/
def oldWord [Preadditive C] (a : {a : F // a ≠ g}) :
    discWord (Y a.1) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) a.1) ⟶
      discWord (tubeColours f g Y a)
        (boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 X a) :=
  open Classical in
  if ha : a.1 = f then 0 else eqToHom (discWord_tubeMap_of_ne o h Y X a ha)

omit [RightRigidCategory C] in
/-- The tube is an ordinary 2-cell. -/
theorem discWord_tubeColours (W : C) : discWord (tubeColours f g Y ⟨f, h⟩) W = W := by
  classical
  rw [tubeColours, if_pos rfl]
  rfl

variable {z₁ z₂ : Center C} (hf : Y f = some z₁) (hg : Y g = some z₂)
  (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))

/-- The vertex of the tube made from the vertices of the two discs. -/
def tubeVertex (u : 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) f))
    (v : 𝟙_ C ⟶ discWord (Y g) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) g)) :
    𝟙_ C ⟶ discWord (tubeColours f g Y ⟨f, h⟩)
      (boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 X
        ⟨f, h⟩) :=
  circleVertex z₂
      (contractLeg (A := z₁.1) (B := z₂.1) π.f (u ≫ eqToHom (congrArg (discWord · _) hf)))
      (v ≫ eqToHom (congrArg (discWord · _) hg)) (X (Sum.inr PUnit.unit)) ≫
    (tubeWordIso o h X).hom ≫ eqToHom (discWord_tubeColours h Y _).symm

end Word

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  (o : Orientation M) (h : f ≠ g) (Y : F → Option (Center C)) (X : E ⊕ PUnit.{t + 1} → C)
  {z₁ z₂ : Center C} (hf : Y f = some z₁) (hg : Y g = some z₂) (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))

/-- The vertex of the tube, bilinear in the vertices of the two discs; the first argument is
the vertex of the second disc. -/
def tubeVertexLinear :
    (𝟙_ C ⟶ discWord (Y g) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) g)) →ₗ[k]
      (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) f)) →ₗ[k]
        (𝟙_ C ⟶ discWord (tubeColours f g Y ⟨f, h⟩)
          (boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 X
            ⟨f, h⟩)) :=
  LinearMap.mk₂ k (fun v u => tubeVertex o h Y X hf hg π u v)
    (fun v v' u => by simp [tubeVertex, circleVertex, crossCup, contractLeg])
    (fun c v u => by simp [tubeVertex, circleVertex, crossCup, contractLeg])
    (fun v u u' => by simp [tubeVertex, circleVertex, crossCup, contractLeg])
    (fun c v u => by simp [tubeVertex, circleVertex, crossCup, contractLeg])

/-- The vertices outside `g`, and the vertex at `g`. -/
def tubeSplit (g : F) (N : F → Type*) [∀ a, AddCommMonoid (N a)] [∀ a, Module k (N a)] :
    (⨂[k] a, N a) →ₗ[k] (⨂[k] a : {a : F // a ≠ g}, N a.1) ⊗[k] N g :=
  PiTensorProduct.lift
    { toFun := fun ψ => PiTensorProduct.tprod k (fun a : {a : F // a ≠ g} => ψ a.1) ⊗ₜ ψ g
      map_update_add' := by
        intro _ ψ i x y
        classical
        by_cases hi : i = g
        · subst hi
          have he : ∀ z, (fun a : {a : F // a ≠ i} => Function.update ψ i z a.1) =
              fun a : {a : F // a ≠ i} => ψ a.1 :=
            fun z => funext fun a => Function.update_of_ne a.2 _ _
          simp [he, TensorProduct.tmul_add]
        · have he : ∀ z, (fun a : {a : F // a ≠ g} => Function.update ψ i z a.1) =
              Function.update (fun a : {a : F // a ≠ g} => ψ a.1) ⟨i, hi⟩ z := fun z =>
            funext fun a => by
              by_cases ha : a = ⟨i, hi⟩
              · subst ha
                simp
              · rw [Function.update_of_ne ha,
                  Function.update_of_ne (fun e => ha (Subtype.ext e))]
          simp [he, Function.update_of_ne (Ne.symm hi), TensorProduct.add_tmul]
      map_update_smul' := by
        intro _ ψ i c x
        classical
        by_cases hi : i = g
        · subst hi
          have he : ∀ z, (fun a : {a : F // a ≠ i} => Function.update ψ i z a.1) =
              fun a : {a : F // a ≠ i} => ψ a.1 :=
            fun z => funext fun a => Function.update_of_ne a.2 _ _
          simp [he]
        · have he : ∀ z, (fun a : {a : F // a ≠ g} => Function.update ψ i z a.1) =
              Function.update (fun a : {a : F // a ≠ g} => ψ a.1) ⟨i, hi⟩ z := fun z =>
            funext fun a => by
              by_cases ha : a = ⟨i, hi⟩
              · subst ha
                simp
              · rw [Function.update_of_ne ha,
                  Function.update_of_ne (fun e => ha (Subtype.ext e))]
          simp [he, Function.update_of_ne (Ne.symm hi), TensorProduct.smul_tmul'] }

omit [Finite D] in
/-- The splitting of a pure tensor. -/
theorem tubeSplit_tprod (g : F) (N : F → Type*) [∀ a, AddCommMonoid (N a)]
    [∀ a, Module k (N a)] (ψ : ∀ a, N a) :
    tubeSplit k g N (PiTensorProduct.tprod k ψ) =
      PiTensorProduct.tprod k (fun a : {a : F // a ≠ g} => ψ a.1) ⊗ₜ ψ g :=
  PiTensorProduct.lift.tprod ψ

open Classical in
/-- The states of one labelling with the tube: the vertices of the two discs become the vertex
of the tube and the others are kept. -/
def tubeTensor :
    (⨂[k] a : F, (𝟙_ C ⟶ discWord (Y a) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) a)))
      →ₗ[k] ⨂[k] a : {a : F // a ≠ g}, (𝟙_ C ⟶ discWord (tubeColours f g Y a)
        (boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 X a)) :=
  TensorProduct.lift
      (LinearMap.flip
        ((PiTensorProduct.mapMultilinear k _ _).toLinearMap
            (fun a => Linear.rightComp k (𝟙_ C) (oldWord o h Y X a)) ⟨f, h⟩ ∘ₗ
          tubeVertexLinear k o h Y X hf hg π)) ∘ₗ
    tubeSplit k g fun a =>
      (𝟙_ C ⟶ discWord (Y a) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) a))

open Classical in
/-- The states with the tube of a pure tensor: the vertex of the tube at `f`. -/
theorem tubeTensor_tprod
    (ψ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) a)) :
    tubeTensor k o h Y X hf hg π (PiTensorProduct.tprod k ψ) =
      PiTensorProduct.tprod k
        (Function.update (fun a : {a : F // a ≠ g} => ψ a.1 ≫ oldWord o h Y X a) ⟨f, h⟩
          (tubeVertex o h Y X hf hg π (ψ f) (ψ g))) := by
  rw [tubeTensor, LinearMap.comp_apply, tubeSplit_tprod, TensorProduct.lift.tmul,
    LinearMap.flip_apply, LinearMap.comp_apply, MultilinearMap.toLinearMap_apply,
    PiTensorProduct.mapMultilinear_apply, PiTensorProduct.map_tprod]
  refine congrArg _ (funext fun a => ?_)
  by_cases ha : a = ⟨f, h⟩
  · subst ha
    rw [Function.update_self, Function.update_self]
    rfl
  · rw [Function.update_of_ne ha, Function.update_of_ne ha]
    rfl

open Classical in
/-- **The states of two discs as states of the tube.** A state with the labels `l` goes to the
sum over the colours `κ` of the new edge of `r κ` times the state with the vertex of the tube. -/
def tubeInsertion [PivotalCategoryB C] (r : SimpleClass C → k) :
    extendedStateSpace k C M o base Y →ₗ[k]
      extendedStateSpace k C (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
        (tubeColours f g Y) :=
  DirectSum.toModule k (E → SimpleClass C)
    (extendedStateSpace k C (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
      (tubeColours f g Y)) fun l =>
    ∑ᶠ κ : SimpleClass C, r κ •
      (DirectSum.lof k (E ⊕ PUnit.{t + 1} → SimpleClass C)
          (fun l => extendedLabelledStateSpace k (tubeMap M base h) (tubeOrientation base o h)
            (tubeBase M base h) (tubeColours f g Y) fun e => (l e).out)
          (Sum.elim l fun _ => κ) ∘ₗ
        tubeTensor k o h Y (fun e => (Sum.elim l (fun _ => κ) e).out) hf hg π)

end Linear

end ShortProofs.TuraevViroExtended
