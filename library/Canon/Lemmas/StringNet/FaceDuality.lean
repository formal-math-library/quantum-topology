import Canon.Lemmas.StringNet.Mirror

/-!
# The duality of the two words of a 2-cell

A 2-cell read with one orientation and with the other one has two words of labels; the duals of
the letters of one, in the opposite order, are the letters of the other.

## Main definitions

* `StringNet.signedDuality`: the duality of an object with a sign.
* `StringNet.mirrorBase`: the first sides of the faces seen from the other side of the surface.
-/

universe v u t

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D]

/-- The mirror image of a map of genus `g` has genus `g`. -/
theorem HasGenus.mirror {M : CombinatorialMapB D V E F} {g : ℕ} (h : M.HasGenus g) :
    M.mirror.HasGenus g := by
  refine ⟨h.1, fun d d' => ?_, h.2.2⟩
  obtain ⟨s, hs, hd⟩ := h.2.1 d d'
  refine ⟨s, ?_, hd⟩
  have hle : Subgroup.closure {M.rot, M.flip} ≤
      Subgroup.closure {M.mirror.rot, M.mirror.flip} := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact inv_inv M.rot ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inl rfl))
    · exact Subgroup.subset_closure (Or.inr rfl)
  exact hle hs

end CombinatorialMapB

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- An object with a sign is in duality with the object with the other sign: with its right dual,
or, through the pivotal structure, the right dual with the object. -/
@[instance_reducible]
def signedDuality : ∀ (b : Bool) (Z : C), ExactPairing (signed b Z) (signed (!b) Z)
  | true, Z => inferInstanceAs (ExactPairing Z (Zᘁ : C))
  | false, Z => PivotalCategoryB.leftDualPairing Z

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)

/-- The orientation of the edges, on the surface with the opposite orientation. -/
def mirrorOrientation : Orientation M.mirror :=
  ⟨o.1, o.2⟩

/-- The first sides of the faces on the surface with the opposite orientation: the other dart
of the last side of the face. -/
def mirrorBase (base : {b : F → D // ∀ f, M.face (b f) = f}) :
    {b : F → D // ∀ f, M.mirror.face (b f) = f} :=
  ⟨fun f => M.rot (base.1 f), fun f => by
    change M.face (M.flip (M.rot (base.1 f))) = f
    refine Eq.trans ((M.face_eq_iff _ _).2 ⟨1, ?_⟩) (base.2 f)
    rw [zpow_one, Equiv.Perm.mul_apply, M.flip_flip]
    exact M.rot.symm_apply_apply _⟩

omit [PivotalCategoryB C] in
/-- The word of a face on the surface with the opposite orientation is the word of the other
darts of its sides, backwards. -/
theorem boundaryWord_mirror (X : E → C) (base : {b : F → D // ∀ f, M.face (b f) = f}) (f : F) :
    boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f =
      listObj (fun d => leg M o X (M.flip d)) (walk M (base.1 f)).reverse := by
  change listObj (leg M.mirror (mirrorOrientation M o) X) (walk M.mirror (M.rot (base.1 f))) = _
  rw [walk_mirror_rot M (M' := M.mirror) rfl rfl, listObj_map]
  rfl

end StringNet
