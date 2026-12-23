import Canon.Lemmas.CombinatorialMap.Erasure
import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.StringNet.LoopCompose
import Canon.Lemmas.StringNet.StateSpace
import Canon.Lemmas.TensorCat.SimpleClassDual
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The state space and the decoration of a cell decomposition

The state space `StringNet.stateSpace` of a cell decomposition is written with a first side of
every face, an orientation of every edge and a representative of every class of simple objects.
This file shows that these choices do not matter: another choice gives a state space which is
linearly isomorphic, summand by summand.

* Objects isomorphic to the representatives give isomorphic spaces of vertex colours.
* In a pivotal category the space of morphisms from the unit object to a tensor product only
  depends on the cyclic order of the factors, so another first side of a face gives an
  isomorphic space of vertex colours.
* In a multifusion category, reversing the orientation of an edge and passing to the dual
  class of its label gives an isomorphic space of vertex colours.

## Main results

* `Autonomous.listIso`: the tensor product of isomorphisms along a list.
* `StringNet.rotateHom`: the rotation `Hom(𝟙, P ⊗ Q) ≃ Hom(𝟙, Q ⊗ P)` in a pivotal category.
* `StringNet.exists_walk_eq_append`: the walks along a face from two of its sides are rotations
  of each other.
* `StringNet.nonempty_linearEquiv_labelSpace_of_iso`: the summand of a labelling for other
  representatives.
* `StringNet.exists_linearEquiv_stateSpace_base`: the state space for other first sides.
* `StringNet.reverseLabel`, `StringNet.exists_linearEquiv_stateSpace_orientation`: the state
  space for another orientation of the edges.
-/

universe w v u t

open CategoryTheory MonoidalCategory

namespace Autonomous

variable {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D] {o o' : L → D}

/-- The tensor product along a list of a family of isomorphisms. -/
def listIso (g : ∀ x, o x ≅ o' x) (l : List L) : listObj o l ≅ listObj o' l where
  hom := listMap (fun x => (g x).hom) l
  inv := listMap (fun x => (g x).inv) l
  hom_inv_id := by
    rw [← listMap_comp]
    simp only [Iso.hom_inv_id, listMap_id]
  inv_hom_id := by
    rw [← listMap_comp]
    simp only [Iso.inv_hom_id, listMap_id]

end Autonomous

namespace StringNet

open Autonomous TensorCat Function
open scoped TensorProduct DirectSum

section Rotate

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- In a pivotal category, the rotation of the first factor of a tensor product to the last
place, on the morphisms from the unit object: the factor `P` is bent to the left to its dual,
which, being also a left dual of `P` by the pivotal structure, is bent back on the right. -/
noncomputable def rotateHom (P Q : C) : (𝟙_ C ⟶ P ⊗ Q) ≃ₗ[k] (𝟙_ C ⟶ Q ⊗ P) :=
  letI : ExactPairing (Pᘁ : C) P := exactPairingCongrRight (PivotalCategoryB.pivotalIso P)
  { toFun := fun φ => tensorRightHomEquiv (𝟙_ C) (Pᘁ : C) P Q
      ((λ_ (Pᘁ : C)).hom ≫ (ρ_ (Pᘁ : C)).inv ≫ (tensorLeftHomEquiv (𝟙_ C) P (Pᘁ : C) Q).symm φ)
    invFun := fun ψ => tensorLeftHomEquiv (𝟙_ C) P (Pᘁ : C) Q
      ((ρ_ (Pᘁ : C)).hom ≫ (λ_ (Pᘁ : C)).inv ≫ (tensorRightHomEquiv (𝟙_ C) (Pᘁ : C) P Q).symm ψ)
    left_inv := fun φ => by
      simp only [Equiv.symm_apply_apply, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
        Equiv.apply_symm_apply]
    right_inv := fun ψ => by
      simp only [Equiv.symm_apply_apply, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
        Equiv.apply_symm_apply]
    map_add' := fun φ φ' => by
      simp only [tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
        Preadditive.add_comp, Preadditive.comp_add]
    map_smul' := fun c φ => by
      simp only [tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
        Linear.comp_smul, RingHom.id_apply] }

variable {ι : Type t}

/-- In a pivotal category, the morphisms from the unit object to the tensor product along a
list only depend on the list up to rotation. -/
noncomputable def rotateWord (A : ι → C) (L₁ L₂ : List ι) :
    (𝟙_ C ⟶ listObj A (L₁ ++ L₂)) ≃ₗ[k] (𝟙_ C ⟶ listObj A (L₂ ++ L₁)) :=
  (Linear.homCongr k (Iso.refl (𝟙_ C)) (appIso A L₁ L₂)).trans
    ((rotateHom k (listObj A L₁) (listObj A L₂)).trans
      (Linear.homCongr k (Iso.refl (𝟙_ C)) (appIso A L₂ L₁).symm))

end Rotate

section Walk

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)

/-- The walks along a face from two of its sides are rotations of each other. -/
theorem exists_walk_eq_append {d d' : D} (h : M.face d' = M.face d) :
    ∃ L₁ L₂ : List D, walk M d = L₁ ++ L₂ ∧ walk M d' = L₂ ++ L₁ := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iterate.1 ((mem_walk_iff M d d').2 h)
  have hper : d ∈ periodicPts (⇑(M.rot⁻¹ * M.flip)) :=
    (M.rot⁻¹ * M.flip).injective.mem_periodicPts d
  refine ⟨(walk M d).take m, (walk M d).drop m, (List.take_append_drop m _).symm, ?_⟩
  rw [walk, minimalPeriod_apply_iterate hper, CombinatorialMapB.iterate_iterate_minimalPeriod,
    List.rotate_eq_drop_append_take (by rw [List.length_iterate]; exact hm.le)]

end Walk

section Space

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D}

/-- Isomorphic colours of the strands that leave the faces give isomorphic tensor products,
over the faces, of the spaces of vertex colours. -/
noncomputable def legsEquiv {A A' : D → C} (g : ∀ d, A d ≅ A' d) (base : F → D) :
    (⨂[k] f : F, (𝟙_ C ⟶ listObj A (walk M (base f)))) ≃ₗ[k]
      ⨂[k] f : F, (𝟙_ C ⟶ listObj A' (walk M (base f))) :=
  PiTensorProduct.congr fun f =>
    Linear.homCongr k (Iso.refl (𝟙_ C)) (listIso g (walk M (base f)))

/-- The isomorphism of signed objects induced by an isomorphism: the isomorphism itself for the
sign `true`, the dual of its inverse for the sign `false`. -/
def signedIso (b : Bool) {X Y : C} (g : X ≅ Y) : signed b X ≅ signed b Y where
  hom := signedHom b g
  inv := signedHom b g.symm
  hom_inv_id := by
    cases b
    · exact (comp_rightAdjointMate (f := g.hom) (g := g.inv)).symm.trans
        ((congrArg rightAdjointMate g.hom_inv_id).trans rightAdjointMate_id)
    · exact g.hom_inv_id
  inv_hom_id := by
    cases b
    · exact (comp_rightAdjointMate (f := g.inv) (g := g.hom)).symm.trans
        ((congrArg rightAdjointMate g.inv_hom_id).trans rightAdjointMate_id)
    · exact g.inv_hom_id

/-- The choice of the representatives of the classes of simple objects does not matter: for
objects `X e` isomorphic to the representatives of the labels `l e`, the tensor product over
the faces of the spaces of vertex colours of the graphs with the colours `X` on the strands is
isomorphic to the summand of `l` of the state space. -/
theorem nonempty_linearEquiv_labelSpace_of_iso (l : E → SimpleClass C) (X : E → C)
    (h : ∀ e, Nonempty (X e ≅ (l e).out)) :
    Nonempty ((⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base X f)) ≃ₗ[k]
      labelSpace k C M o base l) :=
  ⟨legsEquiv k (fun d => signedIso (o.1 d) (Classical.choice (h (M.edge d)))) base⟩

end Space

section Base

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)

/-- In a pivotal category the spaces of vertex colours of a face for two first sides of the
face are isomorphic. -/
theorem nonempty_linearEquiv_hom_boundaryWord {base base' : F → D} (X : E → C) (f : F)
    (h : M.face (base' f) = M.face (base f)) :
    Nonempty ((𝟙_ C ⟶ boundaryWord M o base X f) ≃ₗ[k] (𝟙_ C ⟶ boundaryWord M o base' X f)) := by
  obtain ⟨L₁, L₂, h1, h2⟩ := exists_walk_eq_append M h
  rw [boundaryWord, boundaryWord, h1, h2]
  exact ⟨rotateWord k (leg M o X) L₁ L₂⟩

/-- The choice of the first sides of the faces does not matter: in a pivotal category, the
state spaces of a cell decomposition for two choices of a first side of every face are
isomorphic, by an isomorphism that maps the summand of every labelling to itself. -/
theorem exists_linearEquiv_stateSpace_base {base base' : F → D}
    (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M.face (base' f) = f) :
    ∃ T : labelSumSpace k C M o base ≃ₗ[k] labelSumSpace k C M o base',
      ∀ (l : E → SimpleClass C) (x : labelSpace k C M o base l),
        ∃ y, T (labelIncl k C M o base l x) = labelIncl k C M o base' l y := by
  have h : ∀ (l : E → SimpleClass C) (f : F),
      Nonempty ((𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f) ≃ₗ[k]
        (𝟙_ C ⟶ boundaryWord M o base' (fun e => (l e).out) f)) := fun l f =>
    nonempty_linearEquiv_hom_boundaryWord k M o _ f ((hbase' f).trans (hbase f).symm)
  let e : ∀ l : E → SimpleClass C,
      labelSpace k C M o base l ≃ₗ[k] labelSpace k C M o base' l := fun l =>
    PiTensorProduct.congr fun f => Classical.choice (h l f)
  refine ⟨LinearEquiv.ofBijective _ (stateSpaceMap_bijective (Equiv.refl _) e), fun l x =>
    ⟨e l x, ?_⟩⟩
  exact stateSpaceMap_labelIncl _ _ l x

end Base

section Orientation

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o o' : Orientation M)

open Classical in
/-- The labelling for the orientation `o'` of the edges that corresponds to the labelling `l`
for the orientation `o`: the label of an edge on which the two orientations agree is kept, and
the label of an edge on which they differ is replaced by the dual class. -/
noncomputable def reverseLabel (l : E → SimpleClass C) (e : E) : SimpleClass C :=
  if ∀ d, M.edge d = e → o.1 d = o'.1 d then l e else SimpleClass.dual k (l e)

/-- Two orientations that differ on one end of an edge differ on both ends. -/
theorem orientation_ne_of_edge_eq {d₀ d : D} (h₀ : o.1 d₀ ≠ o'.1 d₀)
    (h : M.edge d = M.edge d₀) : o.1 d ≠ o'.1 d := by
  rcases (M.edge_eq_iff d₀ d).1 h.symm with rfl | rfl
  · exact h₀
  · rw [o.2, o'.2]
    exact fun h' => h₀ (Bool.not_inj h')

omit [RightRigidCategory C] in
/-- The correspondence of labellings for two orientations, applied forth and back, is the
identity. -/
theorem reverseLabel_reverseLabel (l : E → SimpleClass C) :
    reverseLabel k M o' o (reverseLabel k M o o' l) = l := by
  funext e
  by_cases h : ∀ d, M.edge d = e → o.1 d = o'.1 d
  · rw [reverseLabel, if_pos fun d hd => (h d hd).symm, reverseLabel, if_pos h]
  · rw [reverseLabel, if_neg fun h' => h fun d hd => (h' d hd).symm, reverseLabel, if_neg h,
      SimpleClass.dual_dual]

/-- The correspondence of labellings for two orientations, as a bijection. -/
noncomputable def reverseLabelEquiv : (E → SimpleClass C) ≃ (E → SimpleClass C) where
  toFun := reverseLabel k M o o'
  invFun := reverseLabel k M o' o
  left_inv := reverseLabel_reverseLabel k M o o'
  right_inv := reverseLabel_reverseLabel k M o' o

/-- The colour of the strand that leaves a face across a dart, for a labelling and an
orientation, is isomorphic to the colour for another orientation and the corresponding
labelling. -/
theorem nonempty_leg_iso_leg_reverseLabel (l : E → SimpleClass C) (d : D) :
    Nonempty (leg M o (fun e => (l e).out) d ≅
      leg M o' (fun e => (reverseLabel k M o o' l e).out) d) := by
  by_cases h : ∀ d', M.edge d' = M.edge d → o.1 d' = o'.1 d'
  · rw [leg, leg, reverseLabel, if_pos h, h d rfl]
    exact ⟨Iso.refl _⟩
  · obtain ⟨d₀, hd₀, hne⟩ := not_forall₂.1 h
    have hd : o'.1 d = !o.1 d := by
      have := orientation_ne_of_edge_eq M o o' hne hd₀.symm
      cases ho : o.1 d <;> cases ho' : o'.1 d <;> simp_all
    rw [leg, leg, reverseLabel, if_neg h, hd]
    cases o.1 d
    · change Nonempty (((l (M.edge d)).outᘁ : C) ≅ (SimpleClass.dual k (l (M.edge d))).out)
      obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k (l (M.edge d))
      exact ⟨rightDualIso inferInstance p⟩
    · change Nonempty ((l (M.edge d)).out ≅ ((SimpleClass.dual k (l (M.edge d))).outᘁ : C))
      obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k
        (SimpleClass.dual k (l (M.edge d)))
      rw [SimpleClass.dual_dual] at p
      exact ⟨rightDualIso p inferInstance⟩

/-- The choice of the orientation of the edges does not matter: in a multifusion category, the
state spaces of a cell decomposition for two orientations of its edges are isomorphic, by an
isomorphism that maps the summand of a labelling `l` to the summand of the labelling with the
dual classes on the edges on which the orientations differ. -/
theorem exists_linearEquiv_stateSpace_orientation (base : F → D) :
    ∃ T : labelSumSpace k C M o base ≃ₗ[k] labelSumSpace k C M o' base,
      ∀ (l : E → SimpleClass C) (x : labelSpace k C M o base l),
        ∃ y, T (labelIncl k C M o base l x) =
          labelIncl k C M o' base (reverseLabel k M o o' l) y := by
  let e : ∀ l : E → SimpleClass C, labelSpace k C M o base l ≃ₗ[k]
      labelSpace k C M o' base (reverseLabelEquiv k M o o' l) := fun l =>
    legsEquiv k (fun d => Classical.choice (nonempty_leg_iso_leg_reverseLabel k M o o' l d)) base
  refine ⟨LinearEquiv.ofBijective _ (stateSpaceMap_bijective (reverseLabelEquiv k M o o') e),
    fun l x => ⟨e l x, ?_⟩⟩
  exact stateSpaceMap_labelIncl _ _ l x

end Orientation

end StringNet
