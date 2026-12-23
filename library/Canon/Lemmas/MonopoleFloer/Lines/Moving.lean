/-
Moving cylinders over a path of data as lines between two data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearTerms
import Canon.Lemmas.MonopoleFloer.Lines.Basic

/-!
# Moving cylinders as lines

A path of data of monopole Floer theory leads from one time to another one.  Its moving cylinder is
a line between the data at both times.  The one-forms of the path act wherever the perturbations of
the data do not.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.toLine`: the lines.
-/

open MonopoleFloer Set Manifold
open Real (smoothTransition)
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {s s' : V}

/-- The weight of the one-forms of a path.  The perturbations of the ends have the other part. -/
def TimeLine.baseWeight (L : TimeLine s s') (τ : ℝ) : ℝ :=
  1 - smoothTransition (-τ - L.bound - 21) - smoothTransition (τ - L.bound - 21)

namespace TimeLine

variable (L : TimeLine s s')

theorem contDiff_baseWeight : ContDiff ℝ ∞ L.baseWeight :=
  (contDiff_const.sub (smoothTransition.contDiff.comp (by fun_prop))).sub
    (smoothTransition.contDiff.comp (by fun_prop))

theorem baseWeight_eq_zero {τ : ℝ} (h : L.bound + 22 ≤ |τ|) : L.baseWeight τ = 0 := by
  have h0 := L.one_le_bound
  unfold baseWeight
  rcases abs_cases τ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [smoothTransition.zero_of_nonpos (by linarith), smoothTransition.one_of_one_le (by linarith)]
    norm_num
  · rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.zero_of_nonpos (by linarith)]
    norm_num

end TimeLine

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y V)
  (L : TimeLine s s')

/-- One-forms of the path with a weight of bounded support. -/
theorem tsupport_form_subset {φ : ℝ → ℝ} {r : ℝ} (hr : ∀ τ, r ≤ |τ| → φ τ = 0) :
    tsupport (((P.comp L.contDiff).datum 0).pathEquiv
      (0, fun τ => (φ τ • P.form (L.toFun τ), 0))) ⊆ Icc (-r) r ×ˢ univ := by
  refine closure_minimal (fun x hx => ⟨?_, mem_univ _⟩) (isClosed_Icc.prod isClosed_univ)
  by_contra h
  have h1 : φ x.1 = 0 := hr x.1 (not_lt.1 fun h1 => h ⟨(abs_lt.1 h1).1.le, (abs_lt.1 h1).2.le⟩)
  refine hx (norm_le_zero_iff.1 ((SliceDatum.norm_pathEquiv_zero_le _ _ x).trans_eq ?_))
  exact (congrArg (‖· • P.form (L.toFun x.1) x.2‖ + ‖(0 : ℍ[ℝ])‖) h1).trans (by simp)

/-- The one-forms of the path with a weight. -/
theorem pathEquiv_form {w : ℝ → ℝ} {x : ℝ × Y} {u : V} (h : L.toFun x.1 = u) (t : ℝ) :
    ((P.comp L.contDiff).datum 0).pathEquiv (0, fun τ => (w τ • P.form (L.toFun τ), 0)) x =
      w x.1 • (P.datum u).pathEquiv (0, fun _ => (P.form u, 0)) (t, x.2) := by
  subst h
  have h1 := pathEquiv_datum (P := P.comp L.contDiff) (Q := P) rfl (L.toFun x.1) 0
  refine Eq.trans ?_ ((congrFun (((P.comp L.contDiff).datum 0).pathLinear.map_smul (w x.1)
    (0, fun _ => (P.form (L.toFun x.1), 0))) x).trans (congrArg (w x.1 • ·) (congrFun (congrFun
      (congrArg DFunLike.coe h1) (0, fun _ => (P.form (L.toFun x.1), 0))) (t, x.2)).symm))
  exact SliceDatum.pathEquiv_congr _ (show (0 : Y → ℝ) = w x.1 • (0 : Y → ℝ) from
    (smul_zero _).symm) (Prod.ext rfl (smul_zero _).symm)

/-- The moving cylinder as a line between the data at both times. -/
def toLine : (P.datum s).Line (P.datum s') (.refl (𝓡 3) Y ∞) (.refl (𝓡 3) Y ∞) where
  frame := P.lineFrame L
  bundle := P.line L
  base := ((P.comp L.contDiff).datum 0).pathEquiv
    (0, fun τ => (L.baseWeight τ • P.form (L.toFun τ), 0))
  isForm_base := P.isForm_form L L.contDiff_baseWeight
    (.intro (isCompact_Icc (a := -(L.bound + 22)) (b := L.bound + 22)) fun τ hτ =>
      L.baseWeight_eq_zero (not_lt.1 fun h => hτ (abs_le.1 h.le)))
  start := -L.bound
  stop := L.bound
  start_lt_stop := by linarith [L.one_le_bound]
  cylinders := (P.comp L.contDiff).lineEnds (Q := P) rfl L.one_le_bound
    (fun τ hτ => congrArg P.frame (L.eq_left τ hτ)) (fun τ hτ => congrArg P.frame (L.eq_right τ hτ))
    (P.isTame s) (P.isTame s')
  map_inl t y _ := Prod.ext (show t + -1 * L.bound = -L.bound + t by ring) rfl
  map_inr t y _ := Prod.ext (show t + 1 * L.bound = L.bound + t by ring) rfl
  tsupport_base_subset := by
    rw [show -L.bound - 22 = -(L.bound + 22) by ring]
    exact P.tsupport_form_subset L fun _ => L.baseWeight_eq_zero

end DataPath

end FurtherProofs.MonopoleKnot
