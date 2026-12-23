/-
An orientation of an open subset compared with an orientation of the manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# An orientation of an open subset against an orientation of the manifold

* `Manifold.Orientation.preservesAt_subtype_val_iff`: the inclusion of an open subset preserves
  orientation at a point exactly when the two orientations agree there.
* `Manifold.Orientation.preservesAt_or_preservesAt_neg_of_isPreconnected`: on a preconnected set
  an orientation of an open subset agrees with that of the manifold everywhere or nowhere.
-/

open scoped Manifold Topology
open Module

namespace Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {U : TopologicalSpace.Opens M}

/-- The inclusion of an open subset preserves orientation at a point exactly when the
orientation of the subset is the restricted orientation there. -/
theorem preservesAt_subtype_val_iff (oU : Orientation I U) (o : Orientation I M) (p : U) :
    oU.PreservesAt o Subtype.val p ↔ oU.toFun p = (o.restrictOpens U).toFun p := by
  constructor
  · rintro ⟨A, hA, hAo⟩
    have hA' : A = LinearEquiv.refl ℝ E := by
      apply LinearEquiv.ext
      intro v
      rw [hA v, mfderiv_opens_subtype_val]
      rfl
    subst hA'
    have h := (reindex_finCongr_self _ _).symm.trans hAo
    exact (map_refl_apply (V := E) (oU.toFun p)).symm.trans h
  · intro h
    refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, ?_⟩
    · rw [mfderiv_opens_subtype_val]
      rfl
    · exact (reindex_finCongr_self _ _).trans ((map_refl_apply (V := E) (oU.toFun p)).trans h)

/-- Against the reversed orientation of the manifold the inclusion preserves orientation at a
point exactly when the orientation of the subset is opposite to the restricted one there. -/
theorem preservesAt_neg_subtype_val_iff (oU : Orientation I U) (o : Orientation I M) (p : U) :
    oU.PreservesAt (-o) Subtype.val p ↔ oU.toFun p = -(o.restrictOpens U).toFun p :=
  preservesAt_subtype_val_iff oU (-o) p

/-- On a preconnected set an orientation of an open subset agrees with the orientation of the
manifold at every point, or is opposite to it at every point. -/
theorem preservesAt_or_preservesAt_neg_of_isPreconnected [FiniteDimensional ℝ E]
    (oU : Orientation I U) (o : Orientation I M) {s : Set U} (hs : IsPreconnected s) :
    (∀ p ∈ s, oU.PreservesAt o Subtype.val p) ∨
      (∀ p ∈ s, oU.PreservesAt (-o) Subtype.val p) := by
  simp only [preservesAt_subtype_val_iff]
  by_contra hne
  push Not at hne
  obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := hne
  have hq2 := (toFun_eq_or_eq_neg oU (o.restrictOpens U) q).resolve_right hq'
  have hp2 := (toFun_eq_or_eq_neg oU (o.restrictOpens U) p).resolve_left hp'
  obtain ⟨x, -, hx, hx'⟩ := hs _ _ (isOpen_setOf_eq oU (o.restrictOpens U))
    (isOpen_setOf_eq_neg oU (o.restrictOpens U))
    (fun x _ => toFun_eq_or_eq_neg oU (o.restrictOpens U) x) ⟨q, hq, hq2⟩ ⟨p, hp, hp2⟩
  have h : (o.restrictOpens U).toFun x = -(o.restrictOpens U).toFun x := hx.symm.trans hx'
  exact Module.Ray.ne_neg_self _ h

end Manifold.Orientation
