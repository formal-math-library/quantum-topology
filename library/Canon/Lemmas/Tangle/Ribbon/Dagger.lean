/-
Mirror images in the presented ribbon category.
-/
import Canon.Lemmas.Autonomous.WordPivot
import Canon.Lemmas.CategoryTheory.Dagger.MonoidalQuotient
import Canon.Lemmas.Pivotal.BraidedTwist
import Canon.Lemmas.Tangle.Ribbon.Twist

/-!
# The presented ribbon category with adjoints

The adjoint of a diagram of crossings, cups and caps is its mirror image: it is read from the top to
the bottom, cups and caps change places, and a crossing becomes its inverse.  With these adjoints
`TangleB.RibbonCat` is a dagger pivotal category with unitary braiding and unitary twist.

## Main results

* `TangleB.RibbonCat.dagger_cup`, `TangleB.RibbonCat.dagger_cap`: the adjoints of cups and caps.
* `TangleB.RibbonCat.isUnitary_braiding`, `TangleB.RibbonCat.isUnitary_braidedTwist`: the braiding
  and the twist are unitary.
-/

open CategoryTheory MonoidalCategory Autonomous.WordCat

namespace TangleB.RibbonCat

/-- The mirror image of a crossing is the opposite crossing of the two strands. -/
instance : Mirror sig where
  dual_dual := Bool.not_not
  box g := (!g.1, g.2.2, g.2.1)
  box_box g := by simp
  dom_box _ := rfl

open BraidedCategory in
/-- The mirror images of related diagrams agree in the presented category. -/
theorem map_dagger_eq {v w : Diag} {f g : v ⟶ w} (h : Rel f g) : proj.map f† = proj.map g† := by
  cases h with
  | inv p s t => cases p <;> exact MonoidalQuotient.functor_map_eq (Rel.inv _ s t)
  | yangBaxter s t u =>
    exact congrArg Iso.inv (Iso.ext (yang_baxter s t u) :
      (α_ (pt s) (pt t) (pt u)).symm ≪≫ whiskerRightIso (X s t) (pt u) ≪≫
        α_ (pt t) (pt s) (pt u) ≪≫ whiskerLeftIso (pt t) (X s u) ≪≫
        (α_ (pt t) (pt u) (pt s)).symm ≪≫ whiskerRightIso (X t u) (pt s) ≪≫
        α_ (pt u) (pt t) (pt s) =
      whiskerLeftIso (pt s) (X t u) ≪≫ (α_ (pt s) (pt u) (pt t)).symm ≪≫
        whiskerRightIso (X s u) (pt t) ≪≫ α_ (pt u) (pt s) (pt t) ≪≫
        whiskerLeftIso (pt u) (X s t))
  | cupRight s t =>
    have h := braiding_inv_naturality_left (cap' s) (pt t)
    rw [braiding_tensor_right_inv, braiding_inv_tensorUnit_right, braiding_pt_pt,
      braiding_pt_pt] at h
    exact h.symm
  | cupLeft s t =>
    have h := braiding_inv_naturality_right (pt t) (cap' s)
    rw [braiding_tensor_left_inv, braiding_inv_tensorUnit_left, braiding_pt_pt,
      braiding_pt_pt] at h
    exact h.symm
  | capRight s t =>
    have h := braiding_inv_naturality_left (cup' s) (pt t)
    rw [braiding_tensor_right_inv, braiding_inv_tensorUnit_right, braiding_pt_pt,
      braiding_pt_pt] at h
    exact h
  | capLeft s t =>
    have h := braiding_inv_naturality_right (pt t) (cup' s)
    rw [braiding_tensor_left_inv, braiding_inv_tensorUnit_left, braiding_pt_pt,
      braiding_pt_pt] at h
    exact h
  | curlL_pos s => cases s <;> exact MonoidalQuotient.functor_map_eq (Rel.curlL_neg _)
  | curlL_neg s => cases s <;> exact MonoidalQuotient.functor_map_eq (Rel.curlL_pos _)
  | curlR_pos_neg s => cases s <;> exact MonoidalQuotient.functor_map_eq (Rel.curlR_pos_neg _)
  | curlR_neg_pos s => cases s <;> exact MonoidalQuotient.functor_map_eq (Rel.curlR_neg_pos _)

/-- The adjoint of a diagram is its mirror image. -/
instance : DaggerCategory RibbonCat := MonoidalQuotient.daggerCategory map_dagger_eq

instance : IsDaggerMonoidal RibbonCat := MonoidalQuotient.isDaggerMonoidal map_dagger_eq

/-- The crossings are unitary. -/
theorem isUnitary_X (s t : Bool) : IsUnitary (X s t).hom :=
  ⟨(X s t).hom_inv_id, (X s t).inv_hom_id⟩

/-- The adjoint of a cup is a cap. -/
theorem dagger_cup (s : Bool) : (cup s)† = cap' s := rfl

/-- The adjoint of a cap is a cup. -/
theorem dagger_cap (s : Bool) : (cap s)† = cup' s := rfl

/-- The isomorphism between a word and its double dual, the same word. -/
def pivotIso (w : RibbonCat) : w ≅ ᘁ(ᘁw) := proj.mapIso (Autonomous.WordCat.pivotIso w.as)

/-- The pivot is compatible with tensor products. -/
theorem pivotIso_tensor (v w : RibbonCat) : (pivotIso (v ⊗ w)).hom =
    ((pivotIso v).hom ⊗ₘ (pivotIso w).hom) ≫ DoubleDual.comparison v w := by
  refine (congrArg proj.map (Autonomous.WordCat.pivotIso_tensor v.as w.as)).trans ?_
  rw [Functor.map_comp, MonoidalQuotient.functor_map_tensorHom]
  rfl

/-- The pivot is natural. -/
theorem pivotIso_naturality {v w : RibbonCat} (f : v ⟶ w) :
    f ≫ (pivotIso w).hom = (pivotIso v).hom ≫ ᘁ(ᘁf) := by
  have hX : ∀ s t, (X s t).hom ≫ (pivotIso (pt t ⊗ pt s)).hom =
      (pivotIso (pt s ⊗ pt t)).hom ≫ ᘁ(ᘁ(X s t).hom) := fun s t => by
    rw [← braiding_pt_pt]
    exact DoubleDual.naturality_braiding (p := fun w => (pivotIso w).hom) pivotIso_tensor _ _
  induction f using hom_induction_gen with
  | id w => simp
  | cross s t => exact hX s t
  | crossInv s t =>
    rw [← cancel_epi (X s t).hom, Iso.hom_inv_id_assoc, ← Category.assoc, hX, Category.assoc,
      ← comp_leftAdjointMate, ← comp_leftAdjointMate, Iso.hom_inv_id, leftAdjointMate_id,
      leftAdjointMate_id, Category.comp_id]
  | cup s => exact congrArg proj.map (pivotIso_naturality_cup (S := sig) s)
  | cap s => exact congrArg proj.map (pivotIso_naturality_cap (S := sig) s)
  | whiskerLeft u f h =>
    exact DoubleDual.naturality_whiskerLeft (p := fun w => (pivotIso w).hom) pivotIso_tensor u h
  | whiskerRight f u h =>
    exact DoubleDual.naturality_whiskerRight (p := fun w => (pivotIso w).hom) pivotIso_tensor h u
  | comp f g hf hg =>
    rw [Category.assoc, hg, reassoc_of% hf, comp_leftAdjointMate, comp_leftAdjointMate]

/-- Turned twice by half a turn, a diagram is as before. -/
instance : PivotalCategory RibbonCat where
  pivot := pivotIso
  pivot_naturality := pivotIso_naturality
  pivot_tensor := pivotIso_tensor

instance : IsDaggerPivotal RibbonCat where
  dagger_coevaluation w := congrArg proj.map (Autonomous.WordCat.dagger_coevaluation w.as)

/-- The braiding is unitary. -/
theorem isUnitary_braiding (v w : RibbonCat) : IsUnitary (β_ v w).hom := by
  have hr : ∀ {a b : RibbonCat} {f : a ⟶ b} (_ : IsUnitary f) (c : RibbonCat),
      IsUnitary (f ▷ c) := fun hf c => by
    rw [← tensorHom_id]
    exact hf.tensorHom (IsUnitary.id c)
  have hα := IsDaggerMonoidal.isUnitary_associator (C := RibbonCat)
  have hpt : ∀ s, IsUnitary (β_ (pt s) w).hom := fun s => by
    induction w using obj_induction with
    | unit =>
      rw [braiding_tensorUnit_right]
      exact (IsDaggerMonoidal.isUnitary_rightUnitor _).comp
        (IsDaggerMonoidal.isUnitary_leftUnitor _).inv
    | tensor t w ih =>
      rw [BraidedCategory.braiding_tensor_right_hom, braiding_pt_pt]
      exact (hα _ _ _).inv.comp ((hr (isUnitary_X s t) w).comp
        ((hα _ _ _).comp ((ih.whiskerLeft _).comp (hα _ _ _).inv)))
  induction v using obj_induction with
  | unit =>
    rw [braiding_tensorUnit_left]
    exact (IsDaggerMonoidal.isUnitary_leftUnitor _).comp
      (IsDaggerMonoidal.isUnitary_rightUnitor _).inv
  | tensor s v ih =>
    rw [BraidedCategory.braiding_tensor_left_hom]
    exact (hα _ _ _).comp ((ih.whiskerLeft _).comp
      ((hα _ _ _).inv.comp ((hr (hpt s) v).comp (hα _ _ _))))

/-- The twist of a strand is unitary. -/
theorem isUnitary_twistPt (s : Bool) : IsUnitary (twistPt s).hom := by
  have h : (twistPt s).hom† = (twistPt s).inv := by cases s <;> rfl
  exact ⟨by rw [h, Iso.hom_inv_id], by rw [h, Iso.inv_hom_id]⟩

/-- The twist that belongs to the pivot is that of the presented category on strands. -/
theorem braidedTwist_pt (s : Bool) : PivotalCategory.braidedTwist (pt s) = (twistPt s).hom := by
  refine Eq.trans ?_ (curlL_pos s)
  rw [PivotalCategory.braidedTwist_eq_curl, braiding_pt_pt]
  cases s <;> rfl

/-- The twist is unitary. -/
theorem isUnitary_braidedTwist (w : RibbonCat) : IsUnitary (PivotalCategory.braidedTwist w) := by
  induction w using obj_induction with
  | unit =>
    have h : PivotalCategory.braidedTwist (𝟙_ RibbonCat) = 𝟙 _ := by rfl
    rw [h]
    exact IsUnitary.id _
  | tensor s w ih =>
    rw [PivotalCategory.braidedTwist_tensor, braidedTwist_pt]
    exact ((isUnitary_braiding _ _).comp (isUnitary_braiding _ _)).comp
      ((isUnitary_twistPt s).tensorHom ih)

end TangleB.RibbonCat
