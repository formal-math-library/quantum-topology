/-
Filling in a puncture, for any orientations and first sides.
-/
import Canon.Lemmas.StringNet.LoopsRebase
import Canon.Lemmas.StringNet.LoopsReorient
import Canon.Lemmas.StringNet.MoveClosed
import Canon.Lemmas.StringNet.PlaquetteAlgebra
import Canon.Lemmas.StringNet.VertexNet
import Canon.Lemmas.StringNet.VertexNetLoop
import Canon.Lemmas.StringNet.VertexNetSurjective
import Canon.Lemmas.StringNet.VertexPassing

/-!
# Filling in a puncture, for any orientations and first sides

The map `StringNet.eraseVertexNet` is defined for all orientations of the edges and all first
sides of the faces. This file carries its properties over from graphs written with compatible
data. It is onto; it commutes with loops around the vertices that are kept; a loop around the
filled puncture becomes the dimension of its colour; and for a spherical fusion category it
restricts to a bijection on the vectors that the operator `B_p` of the filled puncture `p` fixes,
as Lemma 3.7 and Theorem 3.9 of Kirillov say for one puncture.

## Main results

* `StringNet.eraseVertexNet_surjective`.
* `StringNet.eraseVertexNet_comp_loops_vertMap`, `StringNet.eraseVertexNet_comp_loops_vert`.
* `StringNet.eraseVertexNet_comp_plaquette_vert`, `StringNet.ker_eraseVertexNet`.
* `StringNet.bijective_eraseVertexNet_comp_subtype`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

section Pivotal

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsVertexErasure M' ι d) (hbase : ∀ f, M.face (base f) = f)
  (hbase' : ∀ f, M'.face (base' f) = f)

/-- Filling in a puncture is onto. -/
theorem eraseVertexNet_surjective :
    Function.Surjective (eraseVertexNet k (C := C) (o := o) (o' := o') h hbase hbase') :=
  (eraseVertexNetOfCompatible_surjective k h (liftOrientation_apply h o')
    (liftBase_face h hbase') hbase').comp (LinearEquiv.surjective _)

/-- Changing the orientation and the first sides commutes with adding loops around vertices. -/
theorem reorientRebase_loops (o₁ : Orientation M) {base₁ : F → D}
    (hF : ∀ f, M.face (base f) = M.face (base₁ f)) (a : V → C) (x : space k C M o base) :
    reorientRebase k o o₁ hF (loops k M o base a x) =
      loops k M o₁ base₁ a (reorientRebase k o o₁ hF x) := by
  rw [reorientRebase, LinearEquiv.trans_apply, reorient_loops, rebase_loops,
    LinearEquiv.trans_apply]

/-- A loop around a vertex that is kept is the same loop after the puncture is filled in. -/
theorem eraseVertexNet_comp_loops_vertMap (p' : V') (X : C) :
    eraseVertexNet k (o' := o') h hbase hbase' ∘ₗ loops k M o base (loopAt (h.vertMap p') X) =
      loops k M' o' base' (loopAt p' X) ∘ₗ eraseVertexNet k h hbase hbase' := by
  refine LinearMap.ext fun x => ?_
  simp only [eraseVertexNet, LinearMap.comp_apply, LinearEquiv.coe_coe, reorientRebase_loops]
  exact LinearMap.congr_fun (eraseVertexNetOfCompatible_comp_loops_loopAt_vertMap k h
    (liftOrientation_apply h o') (liftBase_face h hbase') hbase' p' X) _

/-- A loop around the filled puncture bounds a disc: it becomes the dimension of its colour. -/
theorem eraseVertexNet_comp_loops_vert [IsSpherical C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) :
    eraseVertexNet k (o' := o') h hbase hbase' ∘ₗ loops k M o base (loopAt (M.vert d) X) =
      PivotalCategoryB.scalarDim k X • eraseVertexNet k h hbase hbase' := by
  refine LinearMap.ext fun x => ?_
  simp only [eraseVertexNet, LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
    reorientRebase_loops]
  exact LinearMap.congr_fun (eraseVertexNetOfCompatible_comp_loops_loopAt_vert k h
    (liftOrientation_apply h o') (liftBase_face h hbase') hbase' hunit X) _

end Pivotal

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsVertexErasure M' ι d) (hbase : ∀ f, M.face (base f) = f)
  (hbase' : ∀ f, M'.face (base' f) = f)

/-- Filling in the puncture `p` does not see the operator `B_p`. -/
theorem eraseVertexNet_comp_plaquette_vert :
    eraseVertexNet k (o' := o') h hbase hbase' ∘ₗ plaquette k (C := C) M o base (M.vert d) =
      eraseVertexNet k h hbase hbase' :=
  comp_plaquette_eq_self k _ (M.vert d)
    (eraseVertexNet_comp_loops_vert k h hbase hbase' IsFusion.unit_end)

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] in
/-- Filling in a puncture carries the operator `B_q` of another vertex `q` to `B_q`. -/
theorem eraseVertexNet_comp_plaquette_vertMap (p' : V') :
    eraseVertexNet k (o' := o') h hbase hbase' ∘ₗ plaquette k (C := C) M o base (h.vertMap p') =
      plaquette k M' o' base' p' ∘ₗ eraseVertexNet k h hbase hbase' :=
  comp_plaquette_eq_plaquette_comp k _ (h.vertMap p') p'
    (eraseVertexNet_comp_loops_vertMap k h hbase hbase' p')

/-- **The kernel of filling in a puncture `p`** is the kernel of `B_p`: two string nets become
equal exactly when a loop around `p`, coloured by the regular colour, makes them equal, since a
strand passes through such a loop. -/
theorem ker_eraseVertexNet :
    LinearMap.ker (eraseVertexNet k (C := C) (o := o) (o' := o') h hbase hbase') =
      LinearMap.ker (plaquette k M o base (M.vert d)) := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · rw [LinearMap.mem_ker] at hx ⊢
    have h1 := ker_eraseVertexNetOfCompatible_le_ker_plaquette k h (liftOrientation_apply h o')
      (liftBase_face h hbase') hbase' (LinearMap.mem_ker.2 hx)
    rw [LinearMap.mem_ker, LinearEquiv.coe_coe, reorientRebase, LinearEquiv.trans_apply,
      ← rebase_plaquette, LinearEquiv.map_eq_zero_iff, ← reorient_plaquette,
      LinearEquiv.map_eq_zero_iff] at h1
    exact h1
  · rw [LinearMap.mem_ker] at hx ⊢
    rw [← eraseVertexNet_comp_plaquette_vert, LinearMap.comp_apply, hx, map_zero]

/-- **One puncture of Theorem 3.9.** The vectors fixed by the operator `B_p` of a puncture `p`
map bijectively to the string-net space of the surface with the puncture filled in. -/
theorem bijective_eraseVertexNet_comp_subtype :
    Function.Bijective (eraseVertexNet k (C := C) (o' := o') h hbase hbase' ∘ₗ
      (LinearMap.ker (plaquette k M o base (M.vert d) - 1)).subtype) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · have h1 : x.1 ∈ LinearMap.ker (plaquette k M o base (M.vert d)) := by
      rw [← ker_eraseVertexNet k (o' := o') h hbase hbase']
      exact LinearMap.mem_ker.2 hx
    have h2 : plaquette k M o base (M.vert d) x.1 - x.1 = 0 := LinearMap.mem_ker.1 x.2
    rw [LinearMap.mem_ker.1 h1, zero_sub, neg_eq_zero] at h2
    exact Subtype.ext h2
  · obtain ⟨x, rfl⟩ := eraseVertexNet_surjective k (o := o) (o' := o') h hbase hbase' y
    have hid := isIdempotentElem_plaquette k (C := C) M o base hbase (M.vert d)
    refine ⟨⟨plaquette k M o base (M.vert d) x, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
      exact LinearMap.congr_fun hid.eq x
    · exact LinearMap.congr_fun (eraseVertexNet_comp_plaquette_vert k h hbase hbase') x

end Fusion

end StringNet
