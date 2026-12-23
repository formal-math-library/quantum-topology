/-
The classes of a clasp and of its mirror image.
-/
import Canon.Lemmas.FurtherTheory.CylinderValues.ClaspWords
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.ClaspRow
import Canon.Lemmas.Tangle.Ribbon.AlternatingTensor

/-!
# The classes of a clasp and of its mirror image

The mirror image of a word of slabs is the word with each crossing changed, so the two clasps of a
cup and a cap are mirror images of each other.  The tangle of one clasp belongs to the class of one
of them and its mirror image to the class of the other.

## Main results

* `StatementNotions.mirrorClass_wordClass`: the mirror image of a word.
* `StatementNotions.isMember_claspTangle`, `StatementNotions.isMember_claspTangle_mirror`.
-/

open CategoryTheory TangleB TangleB.RibbonCat FurtherTheory.CylinderValues FiniteTypeFoundations
open Autonomous.WordCat (Slab IsPath)

noncomputable section

namespace StatementNotions

variable {v w : List Bool}

theorem mirrorClass_eq_mk {a c : ℕ} {T T' : FramedTangleB a c} (h : T.HasEnds v w)
    (h' : T'.HasEnds v w) (e : T.mirror = T') :
    FramedHom.mirrorClass (FramedHom.mk T h) = FramedHom.mk T' h' := by
  subst e
  rfl

theorem mirrorVec_back : FramedTangleB.mirrorVec (0, -1, 0) = (0, -1, 0) := by
  simp [FramedTangleB.mirrorVec]

theorem mirrorClass_crossing (p s t : Bool) :
    FramedHom.mirrorClass (FramedHom.crossing p s t) = FramedHom.crossing (!p) s t :=
  mirrorClass_eq_mk _ _ (FramedTangleB.ext_of (TangleB.mirror_crossing p _ _)
    (fun _ _ => mirrorVec_back) fun j => j.elim0)

theorem mirrorClass_cup (s : Bool) : FramedHom.mirrorClass (FramedHom.cup s) = FramedHom.cup s :=
  mirrorClass_eq_mk _ _ (FramedTangleB.ext_of (TangleB.mirror_cup s)
    (fun _ _ => mirrorVec_back) fun j => j.elim0)

theorem mirrorClass_cap (s : Bool) : FramedHom.mirrorClass (FramedHom.cap s) = FramedHom.cap s :=
  mirrorClass_eq_mk _ _ (FramedTangleB.ext_of (TangleB.mirror_cap s)
    (fun _ _ => mirrorVec_back) fun j => j.elim0)

/-- A slab with its crossing changed. -/
def mirrorSlab : Slab sig → Slab sig
  | ⟨l, .box (p, s, t), r⟩ => ⟨l, .box (!p, s, t), r⟩
  | ⟨l, .cup s, r⟩ => ⟨l, .cup s, r⟩
  | ⟨l, .cap s, r⟩ => ⟨l, .cap s, r⟩

theorem mirrorClass_slabClass (s : Slab sig) :
    FramedHom.mirrorClass (FramedHom.stacking.slabClass s) =
      FramedHom.tensor (FramedHom.strands s.left) (FramedHom.tensor
        (FramedHom.mirrorClass (genClass s.gen)) (FramedHom.strands s.right)) :=
  (FramedHom.mirrorClass_tensor _ _).trans (congrArg₂ FramedHom.tensor
    (FramedHom.mirrorClass_strands _) ((FramedHom.mirrorClass_tensor _ _).trans
      (congrArg _ (FramedHom.mirrorClass_strands _))))

/-- **The mirror image of a word** is the word with each crossing changed. -/
theorem mirrorClass_wordClass : ∀ (W : List (Slab sig)) {v : List Bool} (h : IsPath v W w)
    (h' : IsPath v (W.map mirrorSlab) w),
    FramedHom.mirrorClass (FramedHom.stacking.wordClass W h) =
      FramedHom.stacking.wordClass (W.map mirrorSlab) h'
  | [], v, h, h' => by
    obtain rfl : v = w := h
    exact FramedHom.mirrorClass_strands v
  | ⟨l, .box (p, s, t), r⟩ :: W, v, h, h' => by
    obtain ⟨rfl, h⟩ := h
    exact (FramedHom.mirrorClass_comp _ _).trans (congrArg₂ FramedHom.comp
      ((mirrorClass_slabClass _).trans (congrArg (fun g => FramedHom.tensor (FramedHom.strands l)
        (FramedHom.tensor g (FramedHom.strands r))) (mirrorClass_crossing p s t)))
      (mirrorClass_wordClass W h h'.2))
  | ⟨l, .cup s, r⟩ :: W, v, h, h' => by
    obtain ⟨rfl, h⟩ := h
    exact (FramedHom.mirrorClass_comp _ _).trans (congrArg₂ FramedHom.comp
      ((mirrorClass_slabClass _).trans (congrArg (fun g => FramedHom.tensor (FramedHom.strands l)
        (FramedHom.tensor g (FramedHom.strands r))) (mirrorClass_cup s)))
      (mirrorClass_wordClass W h h'.2))
  | ⟨l, .cap s, r⟩ :: W, v, h, h' => by
    obtain ⟨rfl, h⟩ := h
    exact (FramedHom.mirrorClass_comp _ _).trans (congrArg₂ FramedHom.comp
      ((mirrorClass_slabClass _).trans (congrArg (fun g => FramedHom.tensor (FramedHom.strands l)
        (FramedHom.tensor g (FramedHom.strands r))) (mirrorClass_cap s)))
      (mirrorClass_wordClass W h h'.2))

/-- The two clasps of a cup and a cap are mirror images of each other. -/
theorem mirrorClass_mirrorHook (s t : Bool) :
    FramedHom.mirrorClass (FT.classFunctor.map (mirrorHook s t)) = FT.classFunctor.map (hook s t) :=
  (congrArg FramedHom.mirrorClass ((congrArg FT.classFunctor.map
    (ofWord_claspWord_true s t)).symm.trans (FramedHom.stacking.real_ofWord _ _))).trans
    ((mirrorClass_wordClass _ (isPath_claspWord true s t) (isPath_claspWord false s t)).trans
      ((FramedHom.stacking.real_ofWord _ _).symm.trans
        (congrArg FT.classFunctor.map (ofWord_claspWord_false s t))))

variable {S : FramedTangleB (1 + 1) 0}

/-- **The class of the tangle of one clasp.** -/
theorem isMember_claspTangle (hS : IsClaspTangle S) : FT.IsMember (v := FT.of [true, false])
    (w := FT.of [true, false]) (FT.classFunctor.map (mirrorHook true true)) S := by
  have h := (presents_tangleT hS).isClassOf_slabWord
  rw [← FramedHom.stacking.real_ofWord _ (QTangleDecomposition.isPath_slabWord _)] at h
  exact (congrArg (FT.IsMember (v := FT.of [true, false]) (w := FT.of [true, false]) · S)
    (congrArg FT.classFunctor.map (ofWord_claspWord_true true true))).mp h

/-- **The class of the mirror image of one clasp.** -/
theorem isMember_claspTangle_mirror (hS : IsClaspTangle S) : FT.IsMember (v := FT.of [true, false])
    (w := FT.of [true, false]) (FT.classFunctor.map (hook true true)) S.mirror := by
  obtain ⟨h, e⟩ := isMember_claspTangle hS
  exact ⟨h.mirror, (mirrorClass_mirrorHook true true).symm.trans (congrArg FramedHom.mirrorClass e)⟩

end StatementNotions

end
