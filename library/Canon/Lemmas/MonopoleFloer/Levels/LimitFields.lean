/-
The limits of operators at monopoles which move, as fields of linear maps.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SpinorReferences
import Canon.Lemmas.MonopoleFloer.Levels.TermFields
import Canon.Lemmas.MonopoleFloer.Signs.LimitSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.Adjoint

/-!
# The limits of moving monopoles as fields of linear maps

The limit of a monopole for a one-form is the multiplication with a field of linear maps.  If the
monopole moves continuously with the data of a family, then so does this field.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitAt.term_eq_fieldTerm`: one limit.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitAt.adjoint_sub_term`: the limits are symmetric.
* `FurtherProofs.MonopoleKnot.DataPath.exists_term_eq_fieldTerm`: **moving limits.**
-/

open ContinuousLinearMap (adjoint)
open MonopoleFloer SeibergWitten
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Limits

variable {D : SliceDatum} {m : D.Slice → Fin 3 → ℝ} {x : MonopoleFloer.Field D.Slice} {s : D.Limit}
  (h : D.IsLimitAt m x s)
include h

/-- **The limit of a monopole** is a field of linear maps. -/
theorem SliceDatum.IsLimitAt.term_eq_fieldTerm {T : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
    (hT : ∀ y v, T y v = VortexSurface.fieldTerm 1 (direction D.isLocalFrameOn D.field y)
      (imQ (x.1 y)) (x.2 y) v) : s.term = D.fieldTerm T := by
  obtain ⟨hm, hx, t, ht, rfl⟩ := h
  exact (congrArg Prod.snd ht).trans
    (limitTerm_eq_fieldTerm (D := D.perturb hm) (a := (m, 0)) rfl hx hT)

/-- **The equations at the limit of a monopole** are symmetric. -/
theorem SliceDatum.IsLimitAt.adjoint_sub_term {β : D.ZeroTerm} (hβ : β.toLinearMap.IsSymmetric) :
    adjoint (β - s.term) = β - s.term := by
  obtain ⟨hm, hx, t, ht, rfl⟩ := h
  have h1 : Limit.term (.inl t) = (D.perturb hm).limitTerm hx := congrArg Prod.snd ht
  rw [h1]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
    (hβ.sub (isSymmetric_limitTerm (D := D.perturb hm) hx))

end Limits

/-- **The limits of monopoles** which move continuously are fields of linear maps which do so. -/
theorem DataPath.exists_term_eq_fieldTerm {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V}
    {W : Type*} [TopologicalSpace W] {γ : W → V} {m : W → Y → Fin 3 → ℝ}
    {z : W → MonopoleFloer.Field Y} (hz₁ : Continuous fun p : W × Y => (z p.1).1 p.2)
    (hz₂ : Continuous fun p : W × Y => (z p.1).2 p.2) {x : ∀ w, (Q.datum (γ w)).Limit}
    (hx : ∀ w, (Q.datum (γ w)).IsLimitAt (m w) (z w) (x w)) :
    ∃ T : C(W, C(Y, SpinorPair →L[ℝ] SpinorPair)),
      ∀ w, (x w).term = (Q.datum (γ w)).fieldTerm (T w) := by
  have hs (w : W) : IsSmoothField (z w) := (hx w).elim fun _ h => h.elim fun h _ => h
  choose T _ hT using fun w => Q.exists_limitTerm_eq (hs w)
  have h1 : Continuous fun p : W × Y => T p.1 p.2 := continuous_clm_apply.2 fun v => by
    obtain ⟨n, hn, h⟩ : ∃ n : Y → Fin 3 → ℝ, Continuous n ∧ ∀ w y,
        T w y v = VortexSurface.fieldTerm 1 (n y) (imQ ((z w).1 y)) ((z w).2 y) v :=
      ⟨_, (SeibergWitten.contMDiff_direction (Q.isLocalFrameOn 0) (Q.datum 0).field
        (Q.datum 0).contMDiff_field (Q.datum 0).field_ne_zero).continuous, fun w y => hT w 0 y v⟩
    have h1 : Continuous fun p : W × Y => imQ ((z p.1).1 p.2) := imQCLM.continuous.comp hz₁
    have h2 : Continuous fun p : W × Y => (n p.2, imQ ((z p.1).1 p.2), (z p.1).2 p.2, v) :=
      (hn.comp continuous_snd).prodMk (h1.prodMk (hz₂.prodMk continuous_const))
    have h3 := (VortexSurface.contDiff_fieldTerm 1).continuous.comp h2
    exact h3.congr fun p => (h p.1 p.2).symm
  exact ⟨.curry ⟨_, h1⟩, fun w => (hx w).term_eq_fieldTerm (hT w (γ w))⟩

end FurtherProofs.MonopoleKnot
