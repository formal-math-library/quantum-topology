/-
The seam between two cylinders of diffeomorphisms, and moved seams.
-/
import Canon.Lemmas.Bordism.Oriented.Companions
import Canon.Lemmas.Bordism.Oriented.NaturalCells
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.UnitSqueeze

/-!
# The seam of two cylinders of diffeomorphisms

The cylinders of two diffeomorphisms glued with a cylinder between are the cylinder of the
composite, by two squeezes.  A diffeomorphism of the first source carries three cylinders glued in
a row to such a gluing, commuting with the squeezes.

## Main definitions

* `companionSeam θ δ`: the isomorphism.

## Main results

* `isOver_cylinderCongr_companion`: a cylinder carried to that of a diffeomorphism.
* `exists_seamMap`: **the three cylinders carried, over the squeezes.**
-/

open scoped Manifold ContDiff
open Set Function Manifold BordismB Oriented.CobBicat

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {X Y Z W : Oriented.CobBicat 1}

/-- **The cylinders of two diffeomorphisms, glued with a cylinder between, as the cylinder of the
composite**: the squeeze of the middle cylinder, then that of the second. -/
def companionSeam (θ : Tight X Y) (δ : Tight Y Z) :
    CollarDiffeo (glue (glue (ofDiffeo θ.1 θ.2) (cylinder Y.as)) (ofDiffeo δ.1 δ.2))
      (ofDiffeo (θ.trans δ).1 (θ.trans δ).2) :=
  (glueDiffeo (rightUnitDiffeo (ofDiffeo θ.1 θ.2) 1 one_pos) (CollarDiffeo.refl _)).trans
    ((rightUnitDiffeo (ofDiffeo θ.1 θ.2) 1 one_pos).relabelOut δ)

/-- The seam on the first cylinders. -/
theorem companionSeam_glueL (θ : Tight X Y) (δ : Tight Y Z)
    (x : (glue (ofDiffeo θ.1 θ.2) (cylinder Y.as)).carrier) :
    companionSeam θ δ (glueL _ (ofDiffeo δ.1 δ.2) x) =
      rightUnitDiffeo (ofDiffeo θ.1 θ.2) 1 one_pos
        (glueL (ofDiffeo θ.1 θ.2) (cylinder Y.as)
          (rightUnitDiffeo (ofDiffeo θ.1 θ.2) 1 one_pos x)) :=
  congrArg (rightUnitDiffeo (ofDiffeo θ.1 θ.2) 1 one_pos)
    (glueDiffeo_glueL (rightUnitDiffeo (ofDiffeo θ.1 θ.2) 1 one_pos)
      (CollarDiffeo.refl (ofDiffeo δ.1 δ.2)) x)

/-- The seam on the last cylinder. -/
theorem companionSeam_glueR (θ : Tight X Y) (δ : Tight Y Z)
    (p : (cylinder Y.as).carrier) :
    companionSeam θ δ (glueR (glue (ofDiffeo θ.1 θ.2) (cylinder Y.as)) (ofDiffeo δ.1 δ.2) p) =
      rightUnitDiffeo (ofDiffeo θ.1 θ.2) 1 one_pos (glueR (ofDiffeo θ.1 θ.2) (cylinder Y.as) p) :=
  congrArg (rightUnitDiffeo (ofDiffeo θ.1 θ.2) 1 one_pos)
    (glueDiffeo_glueR (rightUnitDiffeo (ofDiffeo θ.1 θ.2) 1 one_pos)
      (CollarDiffeo.refl (ofDiffeo δ.1 δ.2)) p)

/-- The product of the segment with a diffeomorphism carries the outgoing collar to that of the
cylinder of a diffeomorphism after it, at every height. -/
theorem cylinderCongr_outCollar (α : Tight W X) (θ : Tight X Y) (t : EuclideanHalfSpace 1)
    (w : W.as.carrier) :
    cylinderCongrDiffeomorph α.1 ((cylinder W.as).outCollar (t, w)) =
      (ofDiffeo θ.1 θ.2).outCollar (t, θ.1 (α.1 w)) := by
  show _ = (cylinder X.as).outCollar (t, θ.1.symm (θ.1 (α.1 w)))
  rw [θ.1.symm_apply_apply]
  rfl

/-- **A cylinder carried to the cylinder of a diffeomorphism**: over `α` and `α` followed by it. -/
theorem isOver_cylinderCongr_companion (α : Tight W X) (θ : Tight X Y) :
    BordismB.IsOver (S := cylinder W.as) (T := ofDiffeo θ.1 θ.2) α.1 (α.trans θ).1
      (cylinderCongrDiffeomorph α.1) :=
  ⟨preserves_cylinderCongrDiffeomorph α, 1, one_pos, fun _ _ => rfl,
    fun q _ => cylinderCongr_outCollar α θ q.1 q.2⟩

/-- **Three cylinders carried along diffeomorphisms of their middles, over the squeezes.** -/
theorem exists_seamMap (α : Tight W X) (θ : Tight X Y) (δ : Tight Y Z) :
    ∃ Φ : (glue (glue (cylinder W.as) (cylinder W.as)) (cylinder W.as)).carrier ≃ₘ^∞⟮𝓡∂ 2,
        𝓡∂ 2⟯ (glue (glue (ofDiffeo θ.1 θ.2) (cylinder Y.as)) (ofDiffeo δ.1 δ.2)).carrier,
      BordismB.IsOver (S := glue (glue (cylinder W.as) (cylinder W.as)) (cylinder W.as))
        (T := glue (glue (ofDiffeo θ.1 θ.2) (cylinder Y.as)) (ofDiffeo δ.1 δ.2))
        α.1 ((α.trans θ).trans δ).1 Φ ∧
      (∀ p, Φ (glueL _ _ (glueL (cylinder W.as) (cylinder W.as) p)) =
        glueL _ (ofDiffeo δ.1 δ.2) (glueL (ofDiffeo θ.1 θ.2) (cylinder Y.as)
          (cylinderCongrDiffeomorph α.1 p))) ∧
      (∀ p, Φ (glueL _ _ (glueR (cylinder W.as) (cylinder W.as) p)) =
        glueL _ (ofDiffeo δ.1 δ.2) (glueR (ofDiffeo θ.1 θ.2) (cylinder Y.as)
          (cylinderCongrDiffeomorph (α.trans θ).1 p))) ∧
      (∀ p, Φ (glueR (glue (cylinder W.as) (cylinder W.as)) (cylinder W.as) p) =
        glueR (glue (ofDiffeo θ.1 θ.2) (cylinder Y.as)) (ofDiffeo δ.1 δ.2)
          (cylinderCongrDiffeomorph (α.trans θ).1 p)) ∧
      ∀ z, companionSeam θ δ (Φ z) =
        cylinderCongrDiffeomorph α.1 (companionSeam (Tight.refl W) (Tight.refl W) z) := by
  let h₁ := squareOfIsOver (f := cylinder W.as) (g := ofDiffeo θ.1 θ.2)
    (isOver_cylinderCongr_companion α θ)
  let h₂ := squareOfIsOver (X := W) (X' := Y) (φ := α.trans θ) (ψ := α.trans θ)
    (f := cylinder W.as) (g := cylinder Y.as) (p := cylinderCongrDiffeomorph (α.trans θ).1)
    ⟨preserves_cylinderCongrDiffeomorph _, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩
  let h₃ := squareOfIsOver (f := cylinder W.as) (g := ofDiffeo δ.1 δ.2)
    (isOver_cylinderCongr_companion (α.trans θ) δ)
  let G := glueSquare (glueSquare h₁ h₂) h₃
  have eL : ∀ p, G (glueL _ _ (glueL (cylinder W.as) (cylinder W.as) p)) =
      glueL _ (ofDiffeo δ.1 δ.2) (glueL (ofDiffeo θ.1 θ.2) (cylinder Y.as)
        (cylinderCongrDiffeomorph α.1 p)) := fun p =>
    (glueSquare_glueL _ _ _).trans (congrArg (glueL _ _) (glueSquare_glueL _ _ _))
  have eM : ∀ p, G (glueL _ _ (glueR (cylinder W.as) (cylinder W.as) p)) =
      glueL _ (ofDiffeo δ.1 δ.2) (glueR (ofDiffeo θ.1 θ.2) (cylinder Y.as)
        (cylinderCongrDiffeomorph (α.trans θ).1 p)) := fun p =>
    (glueSquare_glueL _ _ _).trans (congrArg (glueL _ _) (glueSquare_glueR _ _ _))
  have eR : ∀ p, G (glueR (glue (cylinder W.as) (cylinder W.as)) (cylinder W.as) p) =
      glueR (glue (ofDiffeo θ.1 θ.2) (cylinder Y.as)) (ofDiffeo δ.1 δ.2)
        (cylinderCongrDiffeomorph (α.trans θ).1 p) := fun p => glueSquare_glueR _ _ _
  refine ⟨G.toDiffeomorph, ⟨G.preserves, ?_⟩, eL, eM, eR, ?_⟩
  · obtain ⟨εi, hεi, hi⟩ := G.inCollar
    obtain ⟨εo, hεo, ho⟩ := G.outCollar
    refine ⟨min εi εo, lt_min hεi hεo, fun q hq => hi q (hq.trans_le (min_le_left _ _)),
      fun q hq => ?_⟩
    have h := ho (q.1, ((α.trans θ).trans δ).1 q.2) (hq.trans_le (min_le_right _ _))
    exact (congrArg (fun y => G ((glue (glue (cylinder W.as) (cylinder W.as))
      (cylinder W.as)).outCollar (q.1, y)))
        (((α.trans θ).trans δ).1.symm_apply_apply q.2)).symm.trans h
  let e := cylinderCongrDiffeomorph α.1
  have hL : ∀ p, e (rightUnitDiffeo (cylinder W.as) 1 one_pos (glueL _ (cylinder W.as) p)) =
      rightUnitDiffeo (ofDiffeo θ.1 θ.2) 1 one_pos (glueL _ (cylinder Y.as) (e p)) :=
    map_rightUnitDiffeo_glueL one_pos (W := cylinder W.as) (W' := ofDiffeo θ.1 θ.2) (e := e)
      (ψ := (α.trans θ).1) e.injective
      (α.trans θ).1.surjective (cylinderCongr_outCollar α θ)
  have hR : ∀ p, e (rightUnitDiffeo (cylinder W.as) 1 one_pos (glueR _ (cylinder W.as) p)) =
      rightUnitDiffeo (ofDiffeo θ.1 θ.2) 1 one_pos
        (glueR _ (cylinder Y.as) (cylinderCongrDiffeomorph (α.trans θ).1 p)) := fun p => by
    obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph W.as).symm.surjective p
    exact map_rightUnitDiffeo_glueR one_pos (W := cylinder W.as) (W' := ofDiffeo θ.1 θ.2)
      (e := e) (ψ := (α.trans θ).1)
      (cylinderCongr_outCollar α θ) u y
  intro z
  rcases glue_cases _ _ z with ⟨x, rfl⟩ | ⟨p, rfl⟩
  · rcases glue_cases _ _ x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · refine (congrArg (companionSeam θ δ) (eL p)).trans ((companionSeam_glueL θ δ _).trans ?_)
      refine Eq.trans ?_ (congrArg e (companionSeam_glueL (Tight.refl W) (Tight.refl W) _)).symm
      exact (congrArg (fun w => rightUnitDiffeo (ofDiffeo θ.1 θ.2) 1 one_pos
        (glueL _ (cylinder Y.as) w)) (hL p).symm).trans (hL _).symm
    · refine (congrArg (companionSeam θ δ) (eM p)).trans ((companionSeam_glueL θ δ _).trans ?_)
      refine Eq.trans ?_ (congrArg e (companionSeam_glueL (Tight.refl W) (Tight.refl W) _)).symm
      exact (congrArg (fun w => rightUnitDiffeo (ofDiffeo θ.1 θ.2) 1 one_pos
        (glueL _ (cylinder Y.as) w)) (hR p).symm).trans (hL _).symm
  · refine (congrArg (companionSeam θ δ) (eR p)).trans ((companionSeam_glueR θ δ _).trans ?_)
    exact (hR p).symm.trans
      (congrArg e (companionSeam_glueR (Tight.refl W) (Tight.refl W) p)).symm

end ShortProofs.TuraevViroExtended

end
