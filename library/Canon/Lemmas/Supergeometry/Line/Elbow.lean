import Canon.Lemmas.Supergeometry.Line.Arcs

/-!
# Elbows of length zero

The incoming ends of a bordism may meet: the double covering of a circle maps the two points of a
circle cut into two arcs to one point, and the positive side to the rest.  This is a bordism to the
empty object whose core is one point.

## Main definitions

* `Supermanifold.foldedBordism φ`: a bordism to the empty object from an isometry that is injective
  on the positive side.
* `Supermanifold.LineFamily.GlobalCoords.doubleCover`: the double covering of a family of circles.
* `Supermanifold.LineFamily.GlobalCoords.ZeroTime.elbow`: the bordism of length zero.

## Main results

* `Supermanifold.LineFamily.GlobalCoords.ZeroTime.elbow_incoming_eq`: its incoming ends meet.
* `Supermanifold.LineFamily.GlobalCoords.ZeroTime.core_elbow`: its core.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

section Fold

variable {S : Supermanifold.{u}} {Y : LineObject S} {X : LineFamily S}
  (φ : LineFamily.Isometry (.id S) Y.toLineFamily X)

theorem isOpen_image_plus : IsOpen (φ.map '' (Y.plus : Set Y.total.space)) := by
  rw [← LocalHom.image_ofHom]
  exact φ.isIsometry.isOpenMap _ (Y.plus.2.preimage continuous_subtype_val)

/-- An isometry to a compact family that is injective on the positive side of the object `Y`, which
consists of circles, is a bordism from `Y` to the empty object, even if it identifies points of the
core. -/
def foldedBordism (hφ : InjOn φ.map (Y.plus : Set Y.total.space)) (hY : IsProperMap Y.proj)
    (hX : IsProperMap X.proj) : LineBordism Y (emptyObject S) where
  family := X
  source := .ofHom φ.map
  target := default
  isIsometry_source := φ.isIsometry
  isIsometry_target := LineFamily.isIsometry_default _ _ _
  core_subset_source _ _ := trivial
  core_subset_target := range_subset_iff.2 isEmptyElim
  injOn_source x hx y hy e := Subtype.ext (hφ hx hy e)
  injOn_target x := isEmptyElim x
  disjoint_source := LocalHom.image_default _ ▸ disjoint_empty _
  disjoint_target := LocalHom.image_default _ ▸ empty_disjoint _
  isProperMap_core := hX.comp (IsClosed.isClosedEmbedding_subtypeVal (by
    rw [LineBordism.remainder, LocalHom.image_default, LocalHom.image_ofHom, union_empty]
    exact (isOpen_image_plus φ).isClosed_compl)).isProperMap
  isThickening V₀ V₁ h₀ _ := by
    rw [LineBordism.remainder, LocalHom.image_default, LocalHom.image_ofHom, LocalHom.image_ofHom,
      union_empty, LocalHom.image_default, union_empty]
    have hc : IsClosedMap φ.map := (isProperMap_of_comp_of_t2 φ.map.toContinuousMap.continuous
      X.proj.toContinuousMap.continuous ((congrArg (fun k : Hom Y.total S => IsProperMap k)
        φ.proj_comp).mpr hY)).isClosedMap
    have hK := hc _ ((Y.minus.2.isClosed_compl).inter V₀.2.isClosed_compl)
    have hp : (Y.plus : Set Y.total.space) ⊆ (Y.minus : Set Y.total.space)ᶜ :=
      fun _ h h' => disjoint_left.1 Y.disjoint_sides h h'
    refine Subset.trans ?_ (interior_maximal ?_ hK.isOpen_compl)
    · refine compl_subset_compl.2 (image_mono fun y ⟨hy, hy'⟩ => ?_)
      exact (Y.plus_union_core.superset hy).resolve_right fun h => hy' (h₀ h)
    · intro x hx
      refine or_iff_not_imp_left.2 fun h => ?_
      obtain ⟨y, hy, rfl⟩ := not_not.1 h
      exact ⟨y, ⟨by_contra fun h' => hx ⟨y, ⟨hp hy, h'⟩, rfl⟩, hy⟩, rfl⟩

theorem core_foldedBordism (hφ : InjOn φ.map (Y.plus : Set Y.total.space)) (hY : IsProperMap Y.proj)
    (hX : IsProperMap X.proj) :
    (foldedBordism φ hφ hY hX).core = (φ.map '' (Y.plus : Set Y.total.space))ᶜ := by
  rw [← LocalHom.image_ofHom]
  exact congrArg compl ((congrArg (_ ∪ ·) (LocalHom.image_default _)).trans (union_empty _))

end Fold

namespace LineFamily.GlobalCoords

open SuperCommAlgebra (LineIsometry)

variable {S : Supermanifold.{0}} {Y : LineFamily S} (c : GlobalCoords Y) {ℓ : ℝ} (hℓ : 0 < ℓ)

theorem toSpinCircle_comp_act (n : Multiplicative ℤ) :
    ((c.toSpinCircle (half_pos hℓ) 1).comp (c.isometry c (.id S) 1).map).comp
        ((c.circleCovering _ (length_constantIsometry_pos hℓ 1)).act n) =
      (c.toSpinCircle (half_pos hℓ) 1).comp (c.isometry c (.id S) 1).map := by
  have h : constantIsometry (S.functions ⊤) (.ofAdd ℓ, 1) ^ n.toAdd =
      constantIsometry _ (.ofAdd (ℓ / 2), 1) ^ (2 * n.toAdd) := by
    rw [zpow_mul, zpow_ofNat, ← map_pow]
    refine congrArg (constantIsometry _ · ^ n.toAdd) (Prod.ext ?_ (one_pow 2).symm)
    exact Multiplicative.toAdd.injective ((two_nsmul _).trans (add_halves ℓ)).symm
  have h' : (c.isometry c (.id S) 1).map = .id Y.total := c.move_one
  rw [h']
  exact (congrArg (fun g => (c.toSpinCircle (half_pos hℓ) 1).comp (c.move c (.id S) g)) h).trans
    ((c.circleCovering _ (length_constantIsometry_pos (half_pos hℓ) 1)).toQuotient_comp_act
      (.ofAdd (2 * n.toAdd)))

/-- The double covering of the circles of half the length. -/
def doubleCover : Isometry (.id S) (c.spinCircle hℓ 1) (c.spinCircle (half_pos hℓ) 1) :=
  quotientMap (hr := fun _ => ⟨⊤, trivial, isOpenEmbeddingOn_id ⊤⟩)
    (hr' := fun _ => ⟨⊤, trivial, isOpenEmbeddingOn_id ⊤⟩) (c.isometry c (.id S) 1)
    (c.toSpinCircle_comp_act hℓ)

theorem doubleCover_apply (y : Y.total.space) : (c.doubleCover hℓ).map (c.toSpinCircle hℓ 1 y) =
    c.toSpinCircle (half_pos hℓ) 1 y := by
  refine (congrArg (fun k : Hom Y.total (c.spinCircle (half_pos hℓ) 1).total => k y)
    ((c.circleCovering _ (length_constantIsometry_pos hℓ 1)).desc_comp _
      (c.toSpinCircle_comp_act hℓ))).trans ?_
  exact congrArg (fun k : Hom Y.total Y.total => c.toSpinCircle (half_pos hℓ) 1 (k y)) c.move_one

theorem image_doubleCover (A : Set ℝ) :
    (c.doubleCover hℓ).map '' c.arc hℓ 1 A = c.arc (half_pos hℓ) 1 A :=
  (image_image _ _ _).trans (image_congr fun y _ => c.doubleCover_apply hℓ y)

theorem injOn_doubleCover : InjOn (c.doubleCover hℓ).map (c.arc hℓ 1 (Ioo 0 (ℓ / 2))) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
  rw [doubleCover_apply, doubleCover_apply] at e
  obtain ⟨e, n, hn⟩ := (c.toSpinCircle_eq_iff (half_pos hℓ) 1).1 e
  have hx' : c.time x ∈ Ioo 0 (ℓ / 2) := hx
  have hy' : c.time y ∈ Ioo 0 (ℓ / 2) := hy
  have h : |(n : ℝ) * (ℓ / 2)| < ℓ / 2 :=
    abs_lt.2 ⟨by linarith [hx'.2, hy'.1], by linarith [hx'.1, hy'.2]⟩
  rw [abs_mul, abs_of_pos (half_pos hℓ), mul_lt_iff_lt_one_left (half_pos hℓ)] at h
  obtain rfl := Int.abs_lt_one_iff.1 (show |n| < 1 by exact_mod_cast h)
  rw [Int.cast_zero, zero_mul, zero_add] at hn
  exact congrArg _ (c.ext e hn.symm)

namespace ZeroTime

variable {c} (z : ZeroTime c)

/-- The elbow of length zero: the circles of length `ℓ`, cut into two arcs, are laid twice round
those of half the length. -/
def elbow : LineBordism (z.cutCircle hℓ 1) (emptyObject S) :=
  foldedBordism ⟨(c.doubleCover hℓ).map, (c.doubleCover hℓ).proj_comp,
    fun d hd => (c.doubleCover hℓ).isometricAt d hd.1⟩ (c.injOn_doubleCover hℓ)
    (c.isProperMap_circle _) (c.isProperMap_circle _)

theorem core_elbow : (z.elbow hℓ).core = c.arc (half_pos hℓ) 1 {0} := by
  refine (core_foldedBordism _ _ _ _).trans ((congrArg compl (c.image_doubleCover hℓ _)).trans
    ((c.compl_arc _ _ Ioo_subset_Ico_self).trans (congrArg _ ?_)))
  exact Ico_sdiff_Ioo_same (half_pos hℓ)

theorem elbow_incoming_eq (k : z.core.space) : ((z.elbow hℓ).incoming.toFun
    ⟨z.ends hℓ 1 (.inl k), mem_range_self _⟩) = (z.elbow hℓ).incoming.toFun
      ⟨z.ends hℓ 1 (.inr k), mem_range_self _⟩ := by
  refine Subtype.ext ((c.doubleCover_apply hℓ _).trans
    (Eq.trans ?_ (c.doubleCover_apply hℓ _).symm))
  refine (c.toSpinCircle_eq_iff _ _).2 ⟨?_, 1, ?_⟩
  · exact (c.proj_translate _ _).trans (c.proj_translate _ _).symm
  · rw [time_line, time_line, Int.cast_one, one_mul, add_zero]

end ZeroTime

end LineFamily.GlobalCoords

end Supermanifold

end
