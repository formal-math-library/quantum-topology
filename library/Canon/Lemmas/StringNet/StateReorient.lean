/-
The state space of a cell decomposition for two orientations of the edges.
-/
import Canon.Lemmas.StringNet.CylinderLoops
import Canon.Lemmas.StringNet.Decoration
import Canon.Lemmas.StringNet.DualGraphMap
import Canon.Lemmas.StringNet.LabelSum
import Canon.Lemmas.StringNet.LoopsReorient
import Canon.Lemmas.StringNet.SpaceReorient

/-!
# The state space and the orientation of the edges

The state space `StringNet.stateSpace` of a cell decomposition is defined with an orientation
of the edges: an edge is labelled by a class of simple objects, and its two darts contribute
the representative of the class and its dual. For another orientation the same states are
written with the dual class on every edge on which the two orientations differ. This file gives
the resulting isomorphism between the state spaces for two orientations and shows that the map
to the string-net space carries it to the isomorphism `StringNet.reorient` of the string-net
spaces, when the weights of a class and of its dual class agree, and that it commutes with the
state-sum operator of the cylinder.

## Main results

* `StringNet.stateReorient`: the isomorphism between the state spaces for two orientations of
  the edges.
* `StringNet.weightedDualGraphMap_comp_stateReorient`: the map from the state space to the
  string-net space commutes with the change of orientation.
* `StringNet.weightedCylinderSum_comp_stateReorient`: the state-sum operator of the cylinder
  commutes with the change of orientation.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct DirectSum

section State

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsMultifusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o o' : Orientation M)

/-- Two orientations give the same sign to the darts of an edge exactly when they agree on the
edge. -/
theorem forall_apply_eq_iff_agree (e : E) :
    (∀ d, M.edge d = e → o.1 d = o'.1 d) ↔ agree M o o' e = true := by
  obtain ⟨d, rfl⟩ := M.edge_surjective e
  constructor
  · intro h
    rw [← beq_eq_agree, h d rfl]
    exact beq_self_eq_true _
  · intro h d' hd'
    have h' := beq_eq_agree M o o' d'
    rw [hd', h] at h'
    exact beq_iff_eq.1 h'

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The label of an edge on which the two orientations agree is kept. -/
theorem reverseLabel_of_agree (l : E → SimpleClass C) {e : E} (h : agree M o o' e = true) :
    reverseLabel k M o o' l e = l e := by
  rw [reverseLabel, if_pos ((forall_apply_eq_iff_agree M o o' e).2 h)]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The label of an edge on which the two orientations differ is replaced by the dual class. -/
theorem reverseLabel_of_agree_eq_false (l : E → SimpleClass C) {e : E}
    (h : agree M o o' e = false) : reverseLabel k M o o' l e = SimpleClass.dual k (l e) := by
  rw [reverseLabel, if_neg fun h' => by
    rw [(forall_apply_eq_iff_agree M o o' e).1 h'] at h
    exact Bool.noConfusion h]

omit [PivotalCategoryB C] in
/-- The colour of a strand of the graph of a labelling, re-read for another orientation of the
edges, is isomorphic to the representative of the label for the other orientation. -/
theorem nonempty_reverseColour_out_iso (l : E → SimpleClass C) (e : E) :
    Nonempty (reverseColour M o o' (fun e => (l e).out) e ≅ (reverseLabel k M o o' l e).out) := by
  cases h : agree M o o' e
  · rw [reverseColour, h, reverseLabel_of_agree_eq_false k M o o' l h]
    obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k (l e)
    change Nonempty (((l e).outᘁ : C) ≅ (SimpleClass.dual k (l e)).out)
    exact ⟨rightDualIso inferInstance p⟩
  · rw [reverseColour, h, reverseLabel_of_agree k M o o' l h]
    exact ⟨Iso.refl _⟩

/-- An isomorphism of the colour of a strand of the graph of a labelling, re-read for another
orientation of the edges, with the representative of the label for the other orientation. -/
noncomputable def reverseOutIso (l : E → SimpleClass C) (e : E) :
    reverseColour M o o' (fun e => (l e).out) e ≅ (reverseLabel k M o o' l e).out :=
  Classical.choice (nonempty_reverseColour_out_iso k M o o' l e)

/-- The strand that leaves a face across a dart, for a labelling and an orientation of the
edges, as the strand for another orientation and the corresponding labelling. -/
noncomputable def reverseLabelLegIso (l : E → SimpleClass C) (d : D) :
    leg M o (fun e => (l e).out) d ≅ leg M o' (fun e => (reverseLabel k M o o' l e).out) d :=
  reverseLegIso M o o' (fun e => (l e).out) d ≪≫
    signedIso (o'.1 d) (reverseOutIso k M o o' l (M.edge d))

variable (base : F → D)

/-- The isomorphism of the summand of a labelling with the summand of the corresponding
labelling for another orientation of the edges. -/
noncomputable def labelReorient (l : E → SimpleClass C) :
    labelSpace k C M o base l ≃ₗ[k] labelSpace k C M o' base (reverseLabel k M o o' l) :=
  legsEquiv k (reverseLabelLegIso k M o o' l) base

/-- The value of the isomorphism of the summands on a tensor product of vertex colours. -/
theorem labelReorient_labelTprod (l : E → SimpleClass C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f) :
    labelReorient k M o o' base l (labelTprod k M o base l ψ) =
      labelTprod k M o' base (reverseLabel k M o o' l) fun f =>
        ψ f ≫ listMap (fun d => (reverseLabelLegIso k M o o' l d).hom) (walk M (base f)) := by
  refine (PiTensorProduct.congr_tprod (fun f => Linear.homCongr k (Iso.refl (𝟙_ C))
    (listIso (reverseLabelLegIso k M o o' l) (walk M (base f)))) ψ).trans ?_
  congr 1
  funext f
  rw [Linear.homCongr_apply, Iso.refl_inv, Category.id_comp]
  rfl

/-- **The state space does not depend on the orientation of the edges.** For two orientations
of the edges the state spaces are isomorphic, by the isomorphism that maps the summand of a
labelling to the summand of the labelling with the dual classes on the edges on which the
orientations differ, and re-reads the colour of the vertex in every face for the other
orientation: on a strand whose edge is reversed, the dual of the representative of the label is
identified with the representative of the dual class, by the same isomorphism at both ends of
the strand, and the pivotal isomorphism is inserted where the strand now arrives as the dual of
the dual. -/
noncomputable def stateReorient : labelSumSpace k C M o base ≃ₗ[k] labelSumSpace k C M o' base :=
  LinearEquiv.ofBijective
    (stateSpaceMap (reverseLabelEquiv k M o o') fun l =>
      (labelReorient k M o o' base l).toLinearMap)
    (stateSpaceMap_bijective (reverseLabelEquiv k M o o') (labelReorient k M o o' base))

/-- The value of the isomorphism of the state spaces on a tensor product of vertex colours in
the summand of a labelling. -/
theorem stateReorient_labelIncl_labelTprod (l : E → SimpleClass C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f) :
    stateReorient k M o o' base (labelIncl k C M o base l (labelTprod k M o base l ψ)) =
      labelIncl k C M o' base (reverseLabel k M o o' l)
        (labelTprod k M o' base (reverseLabel k M o o' l) fun f =>
          ψ f ≫ listMap (fun d => (reverseLabelLegIso k M o o' l d).hom) (walk M (base f))) := by
  refine (stateSpaceMap_labelIncl _ _ l _).trans ?_
  exact congrArg (labelIncl k C M o' base (reverseLabel k M o o' l))
    (labelReorient_labelTprod k M o o' base l ψ)

/-- **The map from the state space to the string-net space commutes with the change of
orientation of the edges**: for weights `r` of the classes of simple objects that agree on a
class and its dual class, the isomorphism `StringNet.stateReorient` of the state spaces
followed by the map to the string-net space is that map followed by the isomorphism
`StringNet.reorient` of the string-net spaces. -/
theorem weightedDualGraphMap_comp_stateReorient (r : SimpleClass C → k)
    (hr : ∀ a, r (SimpleClass.dual k a) = r a) :
    weightedDualGraphMap k M o' base r ∘ₗ (stateReorient k M o o' base).toLinearMap =
      (reorient k M o o' base).toLinearMap ∘ₗ weightedDualGraphMap k M o base r := by
  refine stateSpace_hom_ext fun l ψ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    stateReorient_labelIncl_labelTprod, weightedDualGraphMap_labelIncl_labelTprod,
    weightedDualGraphMap_labelIncl_labelTprod, map_smul, reorient_mk,
    mk_comp_signedHom (k := k) o' base (reverseOutIso k M o o' l)]
  congr 1
  · refine finprod_congr fun e => ?_
    cases h : agree M o o' e
    · rw [reverseLabel_of_agree_eq_false k M o o' l h, hr]
    · rw [reverseLabel_of_agree k M o o' l h]
  · congr 1
    funext f
    rw [Category.assoc, ← listMap_comp]
    rfl

end State

section Cylinder

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o o' : Orientation M)
  (base : F → D)

/-- **The state-sum operator of the cylinder commutes with the change of orientation of the
edges**, for a spherical fusion category over an algebraically closed field of characteristic
zero and square roots `r` of the dimensions of the simple objects that agree on a class and its
dual class: the map to the string-net space is injective and carries the operator to the
product of the operators `B_p`, which commute with the change of orientation. Here `base f` is
a side of the face `f` for every face `f`. -/
theorem weightedCylinderSum_comp_stateReorient (hbase : ∀ f, M.face (base f) = f)
    (r : SimpleClass C → k) (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out)
    (hr' : ∀ a, r (SimpleClass.dual k a) = r a) :
    weightedCylinderSum k M o' base r ∘ₗ (stateReorient k M o o' base).toLinearMap =
      (stateReorient k M o o' base).toLinearMap ∘ₗ weightedCylinderSum k M o base r := by
  classical
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  have hr0 : ∀ i, r i ≠ 0 := fun i hri => by
    have h := hr i
    rw [hri, zero_pow two_ne_zero] at h
    exact scalarDim_ne_zero_of_simple k ‹_› i.out h.symm
  have hinj := (bijective_weightedDualGraphMap k M o' base hbase r hr0).1
  have hmem : ∀ p : V, p ∈ Finset.univ.toList := fun p => Finset.mem_toList.2 (Finset.mem_univ p)
  have hL := weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M o base
    hbase r hr Finset.univ.toList (Finset.nodup_toList _) hmem
  have hL' := weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M o'
    base hbase r hr Finset.univ.toList (Finset.nodup_toList _) hmem
  have hS := weightedDualGraphMap_comp_stateReorient k M o o' base r hr'
  refine LinearMap.ext fun x => hinj ?_
  have h1 := LinearMap.congr_fun hL' (stateReorient k M o o' base x)
  have h2 := LinearMap.congr_fun hS x
  have h3 := LinearMap.congr_fun hL x
  have h4 := LinearMap.congr_fun hS (weightedCylinderSum k M o base r x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2 h3 h4 ⊢
  rw [h1, h2, ← reorient_list_prod_plaquette, ← h3, h4]

end Cylinder

end StringNet
