import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFrontLoop
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.DiscLift

/-!
# The classes of the canonical paths

The class of the canonical path joins a family to the standard family of its order. It absorbs
every path with continuous positions, one order and framings in the slit plane, and at a standard
family it is the identity. By definition it turns the crossing of the first point into the loop
round the handle.

## Main definitions

* `Canon.GluingPattern.canonicalHom`: the class of the canonical path.

## Main results

* `Canon.GluingPattern.pathHom_comp_canonicalHom`, `Canon.GluingPattern.canonicalHom_standardFamily`
* `Canon.GluingPattern.crossingPath_comp_canonicalHom`: the crossing of the first point is the loop.
-/

open CategoryTheory Set Topology Complex
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- The class of the canonical path of a family of a given order. -/
def canonicalHom (c : P.PointFamily r) {ν : Equiv.Perm (Fin r)} (h : P.order c = ν) :
    (FundamentalGroupoid.mk c : FundamentalGroupoid (P.PointFamily r)) ⟶ ⟨P.standardFamily ν⟩ :=
  pathHom ((P.canonicalPath c).cast rfl (congrArg P.standardFamily h.symm))

/-- A path with continuous positions, framings in the slit plane and one order is absorbed by the
canonical classes. -/
theorem pathHom_comp_canonicalHom {c c' : P.PointFamily r} (p : Path c c')
    (hpos : ∀ i, Continuous fun t => P.position ((p t).point i))
    (hs : ∀ t i, (p t).framing i ∈ slitPlane) {ν : Equiv.Perm (Fin r)}
    (hord : ∀ t, P.order (p t) = ν) (h : P.order c = ν) (h' : P.order c' = ν) :
    pathHom p ≫ P.canonicalHom c' h' = P.canonicalHom c h := by
  subst h
  rw [canonicalHom, canonicalHom, ← pathHom_trans]
  exact pathHom_eq (P.canonicalPath_natural p hpos hs hord h')

/-- The canonical class of a standard family is the identity. -/
theorem canonicalHom_standardFamily (ν : Equiv.Perm (Fin r)) :
    P.canonicalHom (P.standardFamily ν) (P.order_standardFamily ν) = 𝟙 _ := by
  refine pathHom_eq (P.homotopic_of_inHalfPlane _ (Path.refl _) (fun t => ?_)
    (fun _ => ⟨P.inHalfPlane_standardFamily ν, fun _ => one_mem_slitPlane⟩) fun t => ?_)
  all_goals simp only [Path.cast_coe, canonicalPath, Path.trans_apply, Path.refl_apply]
  · split_ifs with ht
    · refine ⟨fun i => ?_, fun _ => one_mem_slitPlane⟩
      rw [show P.raisePath (P.standardFamily ν) _ = P.raise (P.standardFamily ν) _ from rfl,
        position_raise, position_standardFamily]
      simp
      linarith [t.2.1]
    · refine ⟨fun i => ?_, fun i => ?_⟩
      · change 0 < (P.position (P.unfold (lineMapPoint _ _ _))).im
        rw [P.position_unfold_of_im_pos] <;>
          exact im_lineMapPoint_pos (P.inHalfPlane_raise _ i) (P.inHalfPlane_standardFamily _ i) _
      · change Complex.exp (lineMapPoint (log 1) (log 1) _) ∈ slitPlane
        simp [lineMapPoint]
  · split_ifs
    · exact P.order_raise _ _
    · refine P.order_eq_order fun i j hij => ?_
      simp only [key, straightPath, straight, Path.coe_mk', ContinuousMap.coe_mk,
        PointFamily.point]
      rw [P.position_unfold_of_im_pos (im_lineMapPoint_pos (P.inHalfPlane_raise _ i)
          (P.inHalfPlane_standardFamily _ i) _),
        P.position_unfold_of_im_pos (im_lineMapPoint_pos (P.inHalfPlane_raise _ j)
          (P.inHalfPlane_standardFamily _ j) _)]
      refine lexKey_lineMapPoint_lt ?_ (by rw [order_standardFamily]; exact hij) _
      have := (lexKey_add_lt_lexKey_add (((3 * ((1 : I) : ℝ) : ℝ) : ℂ) * Complex.I)).2 hij
      rw [← position_raise, ← position_raise] at this
      exact this

/-- Between the canonical classes of its ends the crossing of the first point is the loop round
the handle. -/
theorem crossingPath_comp_canonicalHom (a : Fin n) (r : ℕ) :
    pathHom (P.crossingPath a (isBystander_frontBystanders n r)) ≫
        P.canonicalHom _ (P.order_crossingFamily_front a 1) =
      P.canonicalHom _ (P.order_crossingFamily_front a 0) ≫ pathHom (P.frontLoop a r) := by
  have e : pathHom (P.frontLoop a r) =
      pathHom (((P.canonicalPath _).cast rfl
        (congrArg P.standardFamily (P.order_crossingFamily_front a 0).symm)).symm) ≫
      pathHom (P.crossingPath a (isBystander_frontBystanders n r)) ≫
      P.canonicalHom _ (P.order_crossingFamily_front a 1) := by
    rw [canonicalHom, ← pathHom_trans, ← pathHom_trans]
    refine pathHom_eq (Path.Homotopic.trans ?_ ⟨Path.Homotopy.transAssoc _ _ _⟩)
    rfl
  rw [e, canonicalHom, canonicalHom, ← Category.assoc (pathHom _)]
  conv_rhs => rw [← pathHom_trans, show pathHom (((P.canonicalPath _).cast rfl
    (congrArg P.standardFamily (P.order_crossingFamily_front a 0).symm)).trans
    ((P.canonicalPath _).cast rfl
      (congrArg P.standardFamily (P.order_crossingFamily_front a 0).symm)).symm) = 𝟙 _ from
    pathHom_eq ⟨(Path.Homotopy.reflTransSymm _).symm⟩, Category.id_comp]

end Canon.GluingPattern

end
