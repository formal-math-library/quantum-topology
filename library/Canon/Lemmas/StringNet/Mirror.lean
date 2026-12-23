import Canon.Lemmas.StringNet.Decoration
import Canon.Lemmas.StringNet.Walk
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.Lemmas.TensorCat.UnitPairing

/-!
# The surface with the opposite orientation

The combinatorial map of a cell decomposition of a closed oriented surface has a mirror image,
the same cell decomposition of the surface with the opposite orientation: the darts at every
vertex follow each other in the opposite order. The sides of a face of a combinatorial map
with the same darts on the same edges, in the opposite order at the vertices, are the other
darts of the sides of a face of the given map, in the opposite order. So the product of the
labels along a face of the surface with the opposite orientation is a dual of the product
along the face, and the spaces of morphisms from the unit object to the two products are dual
to each other. Hence the state space of the surface with the opposite orientation is
isomorphic to the dual of the state space of the surface, labelling by labelling.

## Main definitions and results

* `CombinatorialMapB.mirror`: the combinatorial map of the surface with the opposite
  orientation.
* `StringNet.walk_mirror_rot`: the sides of a face of the surface with the opposite
  orientation.
* `StringNet.exists_linearEquiv_dual_stateSpace_mirror`: the state space of the surface with
  the opposite orientation is isomorphic to the dual of the state space.
-/

universe w v u t

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D]

/-- The mirror image of a combinatorial map: the same cell decomposition of the surface with
the opposite orientation. The darts, with their vertices and edges, are the same; the darts at
a vertex follow each other in the opposite order; and the face to the left of a dart is the
face that was to its right, the face of the other dart of its edge. -/
def mirror (M : CombinatorialMapB D V E F) : CombinatorialMapB D V E F where
  rot := M.rot⁻¹
  flip := M.flip
  vert := M.vert
  edge := M.edge
  face d := M.face (M.flip d)
  flip_flip := M.flip_flip
  flip_ne := M.flip_ne
  vert_surjective := M.vert_surjective
  edge_surjective := M.edge_surjective
  face_surjective f := by
    obtain ⟨d, hd⟩ := M.face_surjective f
    exact ⟨M.flip d, (congrArg M.face (M.flip_flip d)).trans hd⟩
  vert_eq_iff d d' := (M.vert_eq_iff d d').trans Equiv.Perm.sameCycle_inv.symm
  edge_eq_iff := M.edge_eq_iff
  face_eq_iff d d' := by
    have hflip : M.flip⁻¹ = M.flip :=
      inv_eq_of_mul_eq_one_left (Equiv.ext fun d => M.flip_flip d)
    have hsq : M.flip * M.flip = 1 := Equiv.ext fun d => M.flip_flip d
    have h : M.rot⁻¹⁻¹ * M.flip = M.flip * (M.rot⁻¹ * M.flip)⁻¹ * M.flip⁻¹ := by
      rw [mul_inv_rev, inv_inv, hflip, ← mul_assoc, hsq, one_mul]
    rw [M.face_eq_iff, h, Equiv.Perm.sameCycle_conj, Equiv.Perm.sameCycle_inv, hflip]

end CombinatorialMapB

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat Function

section Walk

variable {D V E F V' F' : Type t} [Finite D] (M : CombinatorialMapB D V E F)
  {M' : CombinatorialMapB D V' E F'} (hrot : M'.rot = M.rot⁻¹) (hflip : M'.flip = M.flip)

include hrot hflip in
/-- A step of the walk along a face of the surface with the opposite orientation. -/
theorem mirror_step (x : D) : (M'.rot⁻¹ * M'.flip) x = M.rot (M.flip x) := by
  rw [hrot, hflip, inv_inv]
  rfl

/-- The dart that follows the other dart of a side of a face, at the vertex of that dart, is
the other dart of the side before. -/
theorem rot_step (x : D) : M.rot ((M.rot⁻¹ * M.flip) x) = M.flip x := by
  change M.rot (M.rot⁻¹ (M.flip x)) = _
  exact M.rot.apply_symm_apply _

include hrot hflip in
/-- The `j`-th dart of the walk along a face of the surface with the opposite orientation,
from the dart that follows `d` at its vertex, is the other dart of the `j`-th side of the face
of `d` counted backwards from the last one. -/
theorem iterate_mirror_rot (d : D) {j : ℕ}
    (hj : j < minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d) :
    (⇑(M'.rot⁻¹ * M'.flip))^[j] (M.rot d) =
      M.flip ((⇑(M.rot⁻¹ * M.flip))^[minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - 1 - j] d) := by
  induction j with
  | zero =>
    have hn := walk_period_pos M d
    have h := isPeriodicPt_minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d
    have h' : (⇑(M.rot⁻¹ * M.flip))
        ((⇑(M.rot⁻¹ * M.flip))^[minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - 1] d) = d := by
      have e := iterate_succ_apply' (⇑(M.rot⁻¹ * M.flip))
        (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - 1) d
      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hn] at e
      exact e.symm.trans h
    rw [iterate_zero, id_eq, Nat.sub_zero, ← rot_step, h']
  | succ j ih =>
    have hj' : j < minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d := Nat.lt_of_succ_lt hj
    have hsub : minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - 1 - j =
        (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - 1 - (j + 1)) + 1 := by omega
    rw [iterate_succ_apply', ih hj', mirror_step M hrot hflip, M.flip_flip, hsub,
      iterate_succ_apply', rot_step]

include hrot hflip in
/-- The walk along a face of the surface with the opposite orientation, from the dart that
follows `d` at its vertex: the other darts of the sides of the face of `d`, in the opposite
order. -/
theorem walk_mirror_rot (d : D) :
    walk M' (M.rot d) = ((walk M d).reverse).map M.flip := by
  have hn := walk_period_pos M d
  have hlast : (⇑(M'.rot⁻¹ * M'.flip))^[minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - 1]
      (M.rot d) = M.flip d := by
    rw [iterate_mirror_rot M hrot hflip d (Nat.sub_lt hn Nat.one_pos), Nat.sub_self,
      iterate_zero, id_eq]
  have hper : (⇑(M'.rot⁻¹ * M'.flip))^[minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d]
      (M.rot d) = M.rot d := by
    have h := iterate_succ_apply' (⇑(M'.rot⁻¹ * M'.flip))
      (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - 1) (M.rot d)
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hn] at h
    rw [h, hlast, mirror_step M hrot hflip, M.flip_flip]
  have hmin : ∀ m < minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d, 0 < m →
      (⇑(M'.rot⁻¹ * M'.flip))^[m] (M.rot d) ≠ M.rot d := by
    intro m hm hm0 h
    have h0 := iterate_mirror_rot M hrot hflip d hn
    rw [iterate_zero, id_eq, Nat.sub_zero] at h0
    rw [iterate_mirror_rot M hrot hflip d hm, h0] at h
    have h1 := M.flip.injective h
    have hsplit : (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - 1 - m) + m =
        minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - 1 := by omega
    have h1' : (⇑(M.rot⁻¹ * M.flip))^[minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - 1 - m] d =
        (⇑(M.rot⁻¹ * M.flip))^[minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - 1 - m]
          ((⇑(M.rot⁻¹ * M.flip))^[m] d) := by
      rw [← iterate_add_apply, hsplit]
      exact h1
    have h2 : d = (⇑(M.rot⁻¹ * M.flip))^[m] d :=
      ((M.rot⁻¹ * M.flip).injective.iterate _) h1'
    exact absurd (IsPeriodicPt.minimalPeriod_le hm0 h2.symm) (not_le.mpr hm)
  rw [walk_eq_iterate M' hn hper hmin]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hi : i < minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d := by simpa using h₁
  rw [List.getElem_iterate, List.getElem_map, List.getElem_reverse, List.getElem_iterate,
    iterate_mirror_rot M hrot hflip d hi]
  simp

include hrot hflip in
/-- Two darts are sides of the same face exactly when the darts that follow them at their
vertices are sides of the same face of the surface with the opposite orientation. -/
theorem mirror_face_rot_eq_iff (d d' : D) :
    M'.face (M.rot d) = M'.face (M.rot d') ↔ M.face d = M.face d' := by
  have hinv : M.flip⁻¹ = M.flip :=
    inv_eq_of_mul_eq_one_left (Equiv.ext fun d => M.flip_flip d)
  have h : M'.rot⁻¹ * M'.flip = M.rot * (M.rot⁻¹ * M.flip)⁻¹ * M.rot⁻¹ := by
    rw [hrot, hflip, inv_inv, mul_inv_rev, inv_inv, hinv, mul_assoc, mul_assoc,
      mul_inv_cancel, mul_one]
  have hd : ∀ x, M.rot⁻¹ (M.rot x) = x := fun x => M.rot.symm_apply_apply x
  rw [M'.face_eq_iff, M.face_eq_iff, h, Equiv.Perm.sameCycle_conj, Equiv.Perm.sameCycle_inv,
    hd, hd]

include hrot hflip in
/-- The faces of the surface with the opposite orientation correspond to the faces of the
surface: the face of the dart that follows a side of a face at its vertex. -/
theorem bijective_mirror_face_rot {base : F → D} (hbase : ∀ f, M.face (base f) = f) :
    Bijective fun f => M'.face (M.rot (base f)) := by
  refine ⟨fun f f₂ h => ?_, fun f' => ?_⟩
  · have h' := (mirror_face_rot_eq_iff M hrot hflip _ _).1 h
    rwa [hbase, hbase] at h'
  · obtain ⟨d', rfl⟩ := M'.face_surjective f'
    refine ⟨M.face (M.rot⁻¹ d'), ?_⟩
    have h' := (mirror_face_rot_eq_iff M hrot hflip (base (M.face (M.rot⁻¹ d')))
      (M.rot⁻¹ d')).2 (hbase _)
    rwa [show M.rot (M.rot⁻¹ d') = d' from M.rot.apply_symm_apply d'] at h'

end Walk

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of a reversed list with a first entry: the product of the reversed rest, then
the object of the entry. -/
def listObjReverseCons {L : Type*} (g : L → C) (x : L) (w : List L) :
    listObj g (x :: w).reverse ≅ listObj g w.reverse ⊗ g x :=
  castIso g List.reverse_cons ≪≫ appIso g w.reverse [x] ≪≫ whiskerLeftIso _ (ρ_ (g x))

/-- The product of the objects `g x₁, …, g xₙ` is in duality with the product of objects
`g' xₙ, …, g' x₁` that are in duality with them, by the nested pairings. -/
@[instance_reducible]
def listObjPairing {L : Type*} (g g' : L → C) (p : ∀ x, ExactPairing (g x) (g' x)) :
    ∀ w : List L, ExactPairing (listObj g w) (listObj g' w.reverse)
  | [] => exactPairingUnit
  | x :: w =>
    letI := listObjPairing g g' p w
    letI := p x
    exactPairingCongrRight (X := g x ⊗ listObj g w) (Y' := listObj g' w.reverse ⊗ g' x)
      (listObjReverseCons g' x w)

/-- The product of the objects of the images of a list under a map. -/
theorem listObj_map {L L' : Type*} (g : L' → C) (φ : L → L') (w : List L) :
    listObj g (w.map φ) = listObj (fun x => g (φ x)) w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [List.map_cons, listObj, listObj, ih]

end Pairing

section Leg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F V' F' : Type t} [Finite D] (M : CombinatorialMapB D V E F)
  (o : Orientation M)

/-- The label of a dart is in duality with the label of the other dart of its edge: a label
with its right dual, and the right dual with the label by the pivotal structure. -/
theorem nonempty_exactPairing_leg (l : E → C) (d : D) :
    Nonempty (ExactPairing (leg M o l d) (leg M o l (M.flip d))) := by
  have he : M.edge (M.flip d) = M.edge d := ((M.edge_eq_iff d (M.flip d)).mpr (Or.inr rfl)).symm
  unfold leg
  rw [o.2 d, he]
  cases o.1 d
  · exact ⟨PivotalCategoryB.leftDualPairing (l (M.edge d))⟩
  · exact ⟨inferInstanceAs (ExactPairing (l (M.edge d)) (l (M.edge d))ᘁ)⟩

/-- The product of the labels along a face of the surface with the opposite orientation and
the same positive darts, read from the dart that follows the first side `d` of the face at its
vertex, is in duality with the product of the labels along the face. -/
theorem nonempty_exactPairing_boundaryWord_mirror {M' : CombinatorialMapB D V' E F'}
    (hrot : M'.rot = M.rot⁻¹) (hflip : M'.flip = M.flip) (hedge : M'.edge = M.edge)
    (o' : Orientation M') (ho : o'.1 = o.1) (l : E → C) (d : D) :
    Nonempty (ExactPairing (listObj (leg M o l) (walk M d))
      (listObj (leg M' o' l) (walk M' (M.rot d)))) := by
  have h : (fun x => leg M' o' l (M.flip x)) = fun x => leg M o l (M.flip x) := by
    funext x
    rw [leg, leg, ho, hedge]
  rw [walk_mirror_rot M hrot hflip, listObj_map, h]
  exact ⟨listObjPairing (leg M o l) (fun x => leg M o l (M.flip x))
    (fun x => (nonempty_exactPairing_leg M o l x).some) _⟩

end Leg

section StateSpace

open scoped DirectSum

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F V' F' : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  {M' : CombinatorialMapB D V' E F'} (hrot : M'.rot = M.rot⁻¹) (hflip : M'.flip = M.flip)
  (hedge : M'.edge = M.edge) (o' : Orientation M')

include hrot hflip hedge in
variable {C} in
/-- The space of morphisms from the unit object to the product of the labels along a face of
the surface with the opposite orientation has the dimension of the space for the face itself,
of which it is the dual. -/
theorem finrank_unit_hom_boundaryWord_mirror (ho : o'.1 = o.1) (l : E → C) (d : D) :
    Module.finrank k (𝟙_ C ⟶ listObj (leg M' o' l) (walk M' (M.rot d))) =
      Module.finrank k (𝟙_ C ⟶ listObj (leg M o l) (walk M d)) := by
  obtain ⟨p⟩ := nonempty_exactPairing_boundaryWord_mirror M o hrot hflip hedge o' ho l d
  obtain ⟨e, -⟩ := exists_linearEquiv_dual_unit_hom (k := k) (listObj (leg M o l) (walk M d))
    (listObj (leg M' o' l) (walk M' (M.rot d)))
  rw [e.finrank_eq, Subspace.dual_finrank_eq]

include hrot hflip hedge in
/-- The summand of a labelling in the state space of the surface with the opposite orientation
and the same positive darts has the dimension of the summand of the labelling in the state
space of the surface. -/
theorem finrank_labelSpace_mirror (ho : o'.1 = o.1) {base : F → D} {base' : F' → D}
    (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f)
    (l : E → SimpleClass C) :
    Module.finrank k (labelSpace k C M' o' base' l) =
      Module.finrank k (labelSpace k C M o base l) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have : Finite F' := Finite.of_surjective _ M'.face_surjective
  have := Fintype.ofFinite F
  have := Fintype.ofFinite F'
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  rw [finrank_labelSpace, finrank_labelSpace]
  refine (Fintype.prod_bijective _ (bijective_mirror_face_rot M hrot hflip hbase) _ _
    fun f => ?_).symm
  obtain ⟨T⟩ := nonempty_linearEquiv_hom_boundaryWord k M' o' (base := base')
    (base' := fun _ => M.rot (base f)) (fun e => (l e).out) (M'.face (M.rot (base f)))
    (hbase' _).symm
  rw [T.finrank_eq]
  exact (finrank_unit_hom_boundaryWord_mirror k M o hrot hflip hedge o' ho _ (base f)).symm

include hrot hflip hedge in
/-- **The state space of the surface with the opposite orientation** and the same positive
darts is isomorphic to the dual of the state space of the surface, by an isomorphism that pairs
the summand of a labelling with the summand of the same labelling only. -/
theorem exists_linearEquiv_dual_stateSpace_mirror (ho : o'.1 = o.1) {base : F → D}
    {base' : F' → D} (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f) :
    ∃ T : labelSumSpace k C M' o' base' ≃ₗ[k] Module.Dual k (labelSumSpace k C M o base),
      ∀ l l' : E → SimpleClass C, l ≠ l' →
        ∀ (x : labelSpace k C M' o' base' l) (y : labelSpace k C M o base l'),
          T (labelIncl k C M' o' base' l x) (labelIncl k C M o base l' y) = 0 := by
  classical
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (E → SimpleClass C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have e : ∀ l : E → SimpleClass C, labelSpace k C M' o' base' l ≃ₗ[k]
      Module.Dual k (labelSpace k C M o base l) := fun l =>
    Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
      ((finrank_labelSpace_mirror k C M o hrot hflip hedge o' ho hbase hbase' l).trans
        (Subspace.dual_finrank_eq (K := k) (V := labelSpace k C M o base l)).symm))
  refine ⟨(DirectSum.linearEquivFunOnFintype k (E → SimpleClass C)
    fun l => labelSpace k C M' o' base' l).trans ((LinearEquiv.piCongrRight e).trans
      (DFinsupp.lsum k (M := fun l => labelSpace k C M o base l) (N := k))), fun l l' hl x y => ?_⟩
  have h0 : DirectSum.linearEquivFunOnFintype k (E → SimpleClass C)
      (fun l => labelSpace k C M' o' base' l)
      (DirectSum.lof k (E → SimpleClass C) (fun l => labelSpace k C M' o' base' l) l x) l' =
        0 := by
    rw [DirectSum.linearEquivFunOnFintype_lof]
    exact Pi.single_eq_of_ne hl.symm x
  change DFinsupp.lsum k (M := fun l => labelSpace k C M o base l) (N := k)
    (fun l'' => e l'' (DirectSum.linearEquivFunOnFintype k (E → SimpleClass C)
      (fun l => labelSpace k C M' o' base' l)
      (DirectSum.lof k (E → SimpleClass C) (fun l => labelSpace k C M' o' base' l) l x) l''))
    (DFinsupp.single l' y) = 0
  rw [DFinsupp.lsum_single, h0, map_zero, LinearMap.zero_apply]

end StateSpace

end StringNet
