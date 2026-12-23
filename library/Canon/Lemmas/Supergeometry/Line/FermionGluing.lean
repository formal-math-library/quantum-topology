import Canon.Lemmas.Supergeometry.Line.Arcs
import Canon.Lemmas.Supergeometry.Line.FermionClosed
import Canon.Lemmas.Supergeometry.Line.NoClosedSpinors
import Canon.Lemmas.Supergeometry.Line.SpinorCoordinates

/-!
# The fermionic twist on a circle glued from two arcs

## Main definitions

* `Supermanifold.LineFamily.GlobalCoords.ZeroTime.gluing`: the circle over the point, glued from two
  arcs, and `Supermanifold.LineFamily.GlobalCoords.ZeroTime.firstVacuum`,
  `Supermanifold.LineFamily.GlobalCoords.ZeroTime.secondVacuum`, their vacua.

## Main results

* `Supermanifold.LineFamily.GlobalCoords.ZeroTime.glue_vacuum_ne_zero`: the vacua of the arcs are
  glued to a generator of the line of the circle, if the odd coordinate changes its sign on it.
* `Supermanifold.LineFamily.GlobalCoords.ZeroTime.glue_vacuum_eq_zero`: otherwise they are glued to
  zero.
* `Supermanifold.LineFamily.GlobalCoords.ZeroTime.exists_glue_spinor_ne_zero`: but to a generator if
  a suitable spinor is inserted where the arcs meet.
-/

open TopologicalSpace Set Module
open scoped Manifold

noncomputable section

universe u

namespace Supermanifold

open LineBordism.Over

/-- A product of even sections vanishes if it is odd. -/
theorem ModuleSheaf.Bilinear.app_eq_zero {S : Supermanifold.{u}} {V V' W : ModuleSheaf S}
    (m : Bilinear V V' W) {U : Opens S.space} {x : V.sections U} {y : V'.sections U}
    (hx : V.HasDegree x 0) (hy : V'.HasDegree y 0) (h : W.HasDegree (m.app U x y) 1) :
    m.app U x y = 0 := by
  rw [HasDegree, pow_zero, one_smul] at hx hy
  rw [HasDegree, m.app_parity, hx, hy, pow_one, neg_one_smul] at h
  simpa [← two_smul ℝ] using eq_neg_iff_add_eq_zero.1 h

namespace LineFamily.GlobalCoords.ZeroTime

variable {S : Supermanifold.{0}} {Y : LineFamily S} {c : GlobalCoords Y} (z : c.ZeroTime) {ℓ : ℝ}
  (hℓ : 0 < ℓ) (ε : ℤˣ)

theorem nonempty_arc [Nonempty S.space] {a b : ℝ} (h : a < b) :
    (c.arc hℓ ε (Ioo a b)).Nonempty := by
  obtain ⟨s⟩ := ‹Nonempty S.space›
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 h
  refine ⟨_, c.homeomorph.symm (s, t), ?_, rfl⟩
  exact (congrArg (·.2 ∈ Ioo a b) (c.homeomorph.apply_symm_apply (s, t))).mpr ht

theorem closedSpinors_firstArc (hS : S.IsPoint) : (z.firstArc hℓ ε).closedSpinors = ⊥ := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  have : Nonempty S.space := hS.2.2.elim fun _ => inferInstance
  have : PreconnectedSpace (z.firstArc hℓ ε).family.total.space :=
    (c.connectedSpace_circle _ (length_constantIsometry_pos hℓ ε)).toPreconnectedSpace
  obtain ⟨y, hy⟩ := nonempty_arc (c := c) hℓ ε (half_lt_self hℓ)
  exact LineBordism.closedSpinors_eq_bot hS fun h : y ∈ (z.firstArc hℓ ε).core =>
    ((core_cutFirst ..).trans (image_id' _)).subset h hy

theorem closedSpinors_secondArc (hS : S.IsPoint) : (z.secondArc hℓ ε).closedSpinors = ⊥ := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  have : Nonempty S.space := hS.2.2.elim fun _ => inferInstance
  have : PreconnectedSpace (z.secondArc hℓ ε).family.total.space :=
    (c.connectedSpace_circle _ (length_constantIsometry_pos hℓ ε)).toPreconnectedSpace
  obtain ⟨y, hy⟩ := nonempty_arc (c := c) hℓ ε (half_pos hℓ)
  exact LineBordism.closedSpinors_eq_bot hS fun h : y ∈ (z.secondArc hℓ ε).core =>
    ((core_cutSecond ..).trans (image_id' _)).subset h hy

/-- The circles over the point, glued from two arcs. -/
def gluing : Gluing (z.firstArc hℓ ε).overPoint (z.secondArc hℓ ε).overPoint
    (c.spinCircleBordism hℓ ε).overPoint where
  first := _
  second := _
  isGluing := isGluing_cut (z.toCircle hℓ ε) (Homeomorph.refl _).isHomeomorph
    (c.isProperMap_circle _)
  isOver_first := Germ.isOver_point _ _ _
  isOver_second := Germ.isOver_point _ _ _

theorem rank_firstArc (hS : S.IsPoint) :
    Module.rank ℝ (z.firstArc hℓ ε).overPoint.closedSpinors = (0 : ℕ) := by
  have h : (z.firstArc hℓ ε).overPoint.closedSpinors = ⊥ := z.closedSpinors_firstArc hℓ ε hS
  rw [h, rank_bot, Nat.cast_zero]

theorem rank_secondArc (hS : S.IsPoint) :
    Module.rank ℝ (z.secondArc hℓ ε).overPoint.closedSpinors = (0 : ℕ) := by
  have h : (z.secondArc hℓ ε).overPoint.closedSpinors = ⊥ := z.closedSpinors_secondArc hℓ ε hS
  rw [h, rank_bot, Nat.cast_zero]

theorem rank_circle (hS : S.IsPoint) : Module.rank ℝ
    (c.spinCircleBordism hℓ ε).overPoint.closedSpinors = (if ε = 1 then 1 else 0 : ℕ) := by
  obtain ⟨-, hS', ⟨_⟩⟩ := id hS
  exact c.rank_closedSpinors_spinCircleBordism hS' hℓ ε

instance : IsEmpty (emptyObject S).overPoint.1.core.space :=
  inferInstanceAs (IsEmpty (emptyObject S).core.space)

variable {T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}} (F : Fermion T) (hS : S.IsPoint)

/-- The vacuum of the first arc. -/
def firstVacuum : (T.obj (z.firstArc hℓ ε).overPoint).sections ⊤ :=
  F.vacuum hS (z.firstArc hℓ ε).overPoint 0 (z.rank_firstArc hℓ ε hS) (.constOfIsEmpty ℝ _ _ 1)

/-- The vacuum of the second arc. -/
def secondVacuum : (T.obj (z.secondArc hℓ ε).overPoint).sections ⊤ :=
  F.vacuum hS (z.secondArc hℓ ε).overPoint 0 (z.rank_secondArc hℓ ε hS) (.constOfIsEmpty ℝ _ _ 1)

/-- If the odd coordinate changes its sign on the circle, the vacua of the arcs are glued to a
generator of the line of the circle. -/
theorem glue_vacuum_ne_zero : (T.glue (z.gluing hℓ (-1))).app ⊤ (z.secondVacuum hℓ (-1) F hS)
    (z.firstVacuum hℓ (-1) F hS) ≠ 0 := by
  have hk := rank_circle (c := c) hℓ (-1) hS
  rw [if_neg (by decide)] at hk
  have h := F.glue_vacuum hS (z.gluing hℓ (-1)) (.reflRight _) (.reflRight _) rfl rfl 0
    (z.rank_firstArc hℓ (-1) hS) (z.rank_secondArc hℓ (-1) hS) hk Fin.elim0
    (.constOfIsEmpty ℝ _ _ 1) fun _ _ _ _ _ => Matrix.det_isEmpty.symm
  refine fun h0 => ?_
  have := (F.bijective_vacuum hS _ inferInstance inferInstance _ hk).injective
    ((h.symm.trans h0).trans (map_zero _).symm)
  exact one_ne_zero (DFunLike.congr_fun this Fin.elim0)

/-- Otherwise they are glued to zero. -/
theorem glue_vacuum_eq_zero : (T.glue (z.gluing hℓ 1)).app ⊤ (z.secondVacuum hℓ 1 F hS)
    (z.firstVacuum hℓ 1 F hS) = 0 :=
  (T.glue (z.gluing hℓ 1)).app_eq_zero (F.hasDegree_vacuum hS _ 0 _ _)
    (F.hasDegree_vacuum hS _ 0 _ _) ((F.isLine_spinCircle hS c hℓ 1).2 _)

/-- But they are glued to a generator if a suitable spinor is inserted where the arcs meet. -/
theorem exists_glue_spinor_ne_zero : ∃ b : (z.cutCircle hℓ 1).Spinor,
    (T.glue (z.gluing hℓ 1)).app ⊤ (z.secondVacuum hℓ 1 F hS)
      ((T.glue (.reflRight _)).app ⊤ (F.spinor hS (z.cutCircle hℓ 1).overPoint b)
        (z.firstVacuum hℓ 1 F hS)) ≠ 0 := by
  have : Nonempty S.space := hS.2.2.elim fun _ => inferInstance
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  have : PreconnectedSpace (z.cutCircle hℓ 1).total.space :=
    (c.connectedSpace_circle _ (length_constantIsometry_pos hℓ 1)).toPreconnectedSpace
  have : Nonempty (z.cutCircle hℓ 1).core.space := by
    obtain ⟨s⟩ := ‹Nonempty S.space›
    obtain ⟨k, -⟩ := z.range_incl.superset
      (congrArg Prod.snd (c.homeomorph.apply_symm_apply (s, 0)))
    exact ⟨.inl k⟩
  have hk := rank_circle (c := c) hℓ 1 hS
  rw [if_pos rfl] at hk
  let B := (c.spinCircleBordism hℓ 1).overPoint
  let r : B.closedSpinors →ₗ[ℝ] (z.cutCircle hℓ 1).Spinor := (z.cutCircle hℓ 1).restrictCore.comp
    (Submodule.inclusion fun a ha => ⟨ha.1.1, fun d hd => ha.1.2 d hd.1⟩)
  have := Module.nontrivial_of_finrank_pos (one_pos.trans_eq (finrank_eq_of_rank_eq hk).symm)
  obtain ⟨θ, hθ⟩ := exists_ne (0 : B.closedSpinors)
  have hr : r θ ≠ 0 :=
    LineObject.restrictCore_ne_zero hS _ fun h => hθ (Subtype.ext (congrArg (·.1) h))
  obtain ⟨Q, hQ, -⟩ := (z.cutCircle hℓ 1).existsUnique_isGreenForm hS
  obtain ⟨b, hb⟩ := hQ.exists_polar_ne_zero hr
  let d : B.closedSpinors [⋀^Fin 1]→ₗ[ℝ] ℝ :=
    .ofSubsingleton ℝ B.closedSpinors ℝ 0 ((QuadraticMap.polarBilin Q b).comp r)
  refine ⟨b, fun h0 => ?_⟩
  have h := F.glue_vacuum hS (z.gluing hℓ 1) (.reflRight _) (.reflRight _) rfl rfl 1
    (z.rank_firstArc hℓ 1 hS) (z.rank_secondArc hℓ 1 hS) hk (fun _ => b) d fun a a' M h hM => ?_
  · have := (F.bijective_vacuum hS B inferInstance inferInstance _ hk).injective
      ((h.symm.trans h0).trans (map_zero _).symm)
    exact hb (DFunLike.congr_fun this fun _ => θ)
  · have h₁ : range (z.cutCircle hℓ 1).incl ⊆ (z.firstArc hℓ 1).core := fun x hx =>
      (core_cutFirst ..).superset ⟨x, (z.cutCircle hℓ 1).plus_union_core.subset (.inr hx), rfl⟩
    have h₂ : (z.firstArc hℓ 1).core ⊆ B.core :=
      (subset_univ _).trans (core_closedBordism _ (c.isProperMap_circle _)).superset
    have h' : (z.cutCircle hℓ 1).inclGerm.IsPullback (a 0).1 (a' 0).1 :=
      (Germ.isPullback_ofSubset_comp h₁).1 ((Germ.isPullback_ofSubset_comp h₂).1 (h 0))
    have e : r (a 0) = a' 0 := Subtype.ext ((LineObject.isPullback_restrictCore _ _).unique h')
    rw [Matrix.det_fin_one, (F.isCliffordAlgebra hS (.reflRight _) rfl).eq_polar hQ (hM 0 0)]
    exact congrArg (QuadraticMap.polar Q b) e

end LineFamily.GlobalCoords.ZeroTime

end Supermanifold

end
