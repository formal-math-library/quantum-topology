/-
Relabelling the vertices and interior points of a surface given by chord systems.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Flags
import Canon.Lemmas.NormalSurfaces.Pattern.Birth

/-!
# Relabelling

A permutation of the vertices and one of the interior points act on the points of all levels.  When
the images of the chords still have no crossings, they form a sheet on the relabelled rim, with the
same flags: it is as heavy, and spherical when the old one is.

## Main definitions

* `LowDimensionalTopology.Matching.Rim.relabel`: the rim with permuted vertices.
* `LowDimensionalTopology.Matching.relabelPt`: the action on points.
* `LowDimensionalTopology.Matching.Sheet.relabel`: the relabelled sheet.

## Main results

* `LowDimensionalTopology.Matching.Sheet.weight_relabel`, `isSpherical_relabel`.
-/

namespace LowDimensionalTopology.Matching

open Equiv FlagSurface NormalSurfaces.Knottedness

variable {n : ℕ}

/-- The rim with its vertices moved along the binding by a permutation. -/
def Rim.relabel (R : Rim n) (σ : Perm (Fin n)) : Rim n where
  lo s := R.lo (σ.symm s)
  hi s := R.hi (σ.symm s)
  desc s := R.desc (σ.symm s)
  loMate s := σ (R.loMate (σ.symm s))
  hiMate s := σ (R.hiMate (σ.symm s))
  lo_lt_hi s := R.lo_lt_hi _
  loMate_loMate s := by simp [R.loMate_loMate]
  loMate_ne s h := R.loMate_ne (σ.symm s) (by simpa using congrArg σ.symm h)
  hiMate_hiMate s := by simp [R.hiMate_hiMate]
  hiMate_ne s h := R.hiMate_ne (σ.symm s) (by simpa using congrArg σ.symm h)
  lo_loMate s := by simp [R.lo_loMate]
  hi_hiMate s := by simp [R.hi_hiMate]
  eq_or_eq_of_lo s t h :=
    (R.eq_or_eq_of_lo _ _ h).imp σ.symm.injective.eq_iff.1 fun h => by
      rw [← h, apply_symm_apply]
  eq_or_eq_of_hi s t h :=
    (R.eq_or_eq_of_hi _ _ h).imp σ.symm.injective.eq_iff.1 fun h => by
      rw [← h, apply_symm_apply]
  lo_ne_hi s t := R.lo_ne_hi _ _

/-- The action on points of a permutation of the vertices and one of the interior points. -/
def relabelPt (σ : Perm (Fin n)) (π : Perm (Fin n × ℤ)) : Perm (Point n) :=
  Equiv.sumCongr π (Equiv.prodCongr σ (Equiv.refl ℤ))

variable (σ : Perm (Fin n)) (π : Perm (Fin n × ℤ))

/-- A relabelled inner point. -/
@[simp]
theorem relabelPt_inl (x : Fin n × ℤ) : relabelPt σ π (.inl x) = .inl (π x) := rfl

/-- A relabelled vertex with its level. -/
@[simp]
theorem relabelPt_inr (x : Fin n × ℤ) : relabelPt σ π (.inr x) = .inr (σ x.1, x.2) := rfl

/-- Relabelling commutes with going on one level. -/
theorem next_relabelPt (p : Point n) : next (relabelPt σ π p) = relabelPt σ π (next p) := by
  rcases p with x | x <;> rfl

/-- Relabelling commutes with going back one level. -/
theorem next_symm_relabelPt (p : Point n) :
    next.symm (relabelPt σ π p) = relabelPt σ π (next.symm p) := by
  rcases p with x | x <;> rfl

namespace Rim

variable (R : Rim n)

/-- Relabelling keeps the starts of the surface. -/
@[simp]
theorem isStart_relabel (p : Point n) :
    (R.relabel σ).IsStart (relabelPt σ π p) ↔ R.IsStart p := by
  rcases p with x | x <;> simp [relabel]

/-- Relabelling keeps the stops of the surface. -/
@[simp]
theorem isEnd_relabel (p : Point n) : (R.relabel σ).IsEnd (relabelPt σ π p) ↔ R.IsEnd p := by
  rcases p with x | x <;> simp [relabel]

/-- Relabelling keeps the sides that a point meets. -/
@[simp]
theorem meets_relabel (p : Point n) (b : Bool) :
    (R.relabel σ).Meets (relabelPt σ π p) b ↔ R.Meets p b := by
  cases b <;> simp [Meets]

/-- Relabelling keeps the points of a level. -/
@[simp]
theorem relabelPt_mem_levelPts (pts : Finset (Fin n × ℤ)) (k : ZMod n) (p : Point n) :
    relabelPt σ π p ∈ (R.relabel σ).levelPts (pts.map π.toEmbedding) k ↔
      p ∈ R.levelPts pts k := by
  rcases p with x | x <;> simp [relabel]

/-- The points of a relabelled level are the images of the old ones. -/
theorem symm_mem_levelPts {pts : Finset (Fin n × ℤ)} {k : ZMod n} {p : Point n}
    (hp : p ∈ (R.relabel σ).levelPts (pts.map π.toEmbedding) k) :
    (relabelPt σ π).symm p ∈ R.levelPts pts k := by
  rwa [← R.relabelPt_mem_levelPts σ π, apply_symm_apply]

end Rim

namespace Sheet

variable {R : Rim n} (S : Sheet R)

/-- The chords stay free of crossings under the relabelling. -/
def NoCrossingUnder : Prop :=
  ∀ k, ∀ p ∈ R.levelPts S.pts k, ∀ q ∈ R.levelPts S.pts k, q ≠ p → q ≠ S.mate k p →
    (R.relabel σ).side (relabelPt σ π p) (relabelPt σ π (S.mate k p))
        (relabelPt σ π (S.mate k q)) =
      (R.relabel σ).side (relabelPt σ π p) (relabelPt σ π (S.mate k p)) (relabelPt σ π q)

variable {σ π} (h : S.NoCrossingUnder σ π)

/-- The relabelled sheet. -/
def relabel : Sheet (R.relabel σ) where
  pts := S.pts.map π.toEmbedding
  mate k p := relabelPt σ π (S.mate k ((relabelPt σ π).symm p))
  mate_mem k p hp := (R.relabelPt_mem_levelPts σ π _ _ _).2
    (S.mate_mem k _ (R.symm_mem_levelPts σ π hp))
  mate_mate k p hp := by
    simp [S.mate_mate k _ (R.symm_mem_levelPts σ π hp)]
  mate_ne k p hp e := S.mate_ne k _ (R.symm_mem_levelPts σ π hp)
    ((relabelPt σ π).injective (by simpa using e))
  noncrossing k p hp q hq h₁ h₂ := by
    refine (R.relabel σ).noncrossing_of_side (A := (R.relabel σ).levelPts _ k)
      (m := fun p => relabelPt σ π (S.mate k ((relabelPt σ π).symm p))) (fun p hp => ?_)
      (fun p hp q hq hqp hqm => ?_) hp hq h₁ h₂
    · simp [S.mate_mate k _ (R.symm_mem_levelPts σ π hp)]
    · have := h k _ (R.symm_mem_levelPts σ π hp) _ (R.symm_mem_levelPts σ π hq)
        ((relabelPt σ π).symm.injective.ne hqp)
        fun e => hqm (by rw [← e, apply_symm_apply])
      simpa using this
  mate_start s := by
    show relabelPt σ π (S.mate (R.lo (σ.symm s)) ((relabelPt σ π).symm (.inr (s, _)))) = _
    rw [show (relabelPt σ π).symm (.inr (s, (R.relabel σ).lo s)) = R.startPt (σ.symm s) from rfl,
      S.mate_start]
    exact congrArg Sum.inr (Prod.ext rfl (by simp [Rim.relabel]))
  mate_end s := by
    show relabelPt σ π (S.mate (R.hi (σ.symm s)) ((relabelPt σ π).symm (.inr (s, _)))) = _
    rw [show (relabelPt σ π).symm (.inr (s, (R.relabel σ).hi s)) = R.endPt (σ.symm s) from rfl,
      S.mate_end]
    exact congrArg Sum.inr (Prod.ext rfl (by simp [Rim.relabel]))

/-- The mates in the relabelled sheet. -/
@[simp]
theorem relabel_mate (k : ZMod n) (p : Point n) :
    (S.relabel h).mate k (relabelPt σ π p) = relabelPt σ π (S.mate k p) := by
  simp [relabel]

/-- The inner points of the relabelled sheet. -/
@[simp]
theorem pts_relabel : (S.relabel h).pts = S.pts.map π.toEmbedding := rfl

/-- Relabelling keeps the weight. -/
theorem weight_relabel : (S.relabel h).weight = S.weight := by
  simp [weight]

/-- The flags of the relabelled sheet. -/
def flagEquiv : R.Flag S.pts ≃ (R.relabel σ).Flag (S.relabel h).pts where
  toFun u := ⟨(u.1.1, relabelPt σ π u.1.2.1, u.1.2.2),
    (R.relabelPt_mem_levelPts σ π _ _ _).2 u.2.1, (R.meets_relabel σ π _ _).2 u.2.2⟩
  invFun u := ⟨(u.1.1, (relabelPt σ π).symm u.1.2.1, u.1.2.2), R.symm_mem_levelPts σ π u.2.1, by
    rw [← R.meets_relabel σ π, apply_symm_apply]; exact u.2.2⟩
  left_inv u := Subtype.ext (by simp)
  right_inv u := Subtype.ext (by simp)

/-- The relabelled flag. -/
theorem flagEquiv_val (u : R.Flag S.pts) :
    (S.flagEquiv h u).1 = (u.1.1, relabelPt σ π u.1.2.1, u.1.2.2) := rfl

/-- Relabelling commutes with the change of end. -/
theorem flagEquiv_changeEnd (u : R.Flag S.pts) :
    S.flagEquiv h (S.changeEnd u) = (S.relabel h).changeEnd (S.flagEquiv h u) :=
  Subtype.ext (by simp only [flagEquiv_val, changeEnd_val, relabel_mate])

/-- Relabelling commutes with the change of side. -/
theorem flagEquiv_changeSide (u : R.Flag S.pts) :
    S.flagEquiv h (R.changeSide S.pts u) =
      (R.relabel σ).changeSide (S.relabel h).pts (S.flagEquiv h u) := by
  obtain ⟨⟨k, p, b⟩, hu⟩ := u
  cases b <;> exact Subtype.ext (by
    simp only [flagEquiv_val, Rim.changeSide_val, Rim.stepFlag, next_relabelPt,
      next_symm_relabelPt])

/-- Relabelling commutes with the change of polygon. -/
theorem flagEquiv_changePolygon (u : R.Flag S.pts) :
    S.flagEquiv h (R.changePolygon S.pts u) =
      (R.relabel σ).changePolygon (S.relabel h).pts (S.flagEquiv h u) := by
  refine Subtype.ext ?_
  simp only [flagEquiv_val, Rim.changePolygon_val, Rim.meets_relabel]
  by_cases hu : R.Meets u.1.2.1 (!u.1.2.2)
  · simp only [if_pos hu]
  · simp only [if_neg hu]

/-- **Relabelling keeps discs and spheres.** -/
theorem isSpherical_relabel (hs : S.IsSpherical) : (S.relabel h).IsSpherical := by
  refine Eq.trans (NormalSurfaces.FlagMove.defect_congr
    ((S.flagEquiv h).prodCongr (Equiv.refl Bool)) (fun x => ?_) (fun x => ?_) fun x => ?_).symm hs
  · exact Prod.ext (S.flagEquiv_changeEnd h x.1) rfl
  · exact Prod.ext (S.flagEquiv_changeSide h x.1) rfl
  · simp only [doubleSwap_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id_eq]
    by_cases hx : R.changePolygon S.pts x.1 = x.1
    · rw [if_pos hx, if_pos (by rw [← flagEquiv_changePolygon, hx])]
    · rw [if_neg hx, if_neg fun e => hx ((S.flagEquiv h).injective
        (by rw [flagEquiv_changePolygon]; exact e)), flagEquiv_changePolygon]

end Sheet

end LowDimensionalTopology.Matching
