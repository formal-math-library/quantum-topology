import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.NestedMotion
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Window

/-!
# The motion of a column apart from a window

The pictures of a cobordism lie in all sufficiently large discs about the origin. For such discs
a column has a motion, and a column whose disc is apart from that of a window has, during the
time of the window, one that keeps the disc of the window as well.

## Main results

* `LinkCobordism.IsColumn.eventually_nonempty_motion`;
* `LinkCobordism.IsWindow.eventually_exists_motion_keeping`.
-/

noncomputable section

open Set Filter

namespace Canon

/-- A compact set of the plane lies in all large discs about the origin. -/
theorem eventually_subset_openRoundDisc_of_isCompact {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∀ᶠ ρ in atTop, K ⊆ openRoundDisc (0, 0) ρ := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun P : ℝ × ℝ => (P.1 - 0) ^ 2 + (P.2 - 0) ^ 2) (by fun_prop)
  filter_upwards [eventually_gt_atTop (|B| + 1)] with ρ hρ P hP
  have h := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hB P hP))
  show _ < ρ ^ 2
  nlinarith [abs_nonneg B, le_abs_self B]

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c x : ℝ × ℝ} {r r' a b s t : ℝ}

variable (T c r) in
/-- The pictures and a given disc lie in all large discs about the origin. -/
theorem eventually_forall_mem_openRoundDisc : ∀ᶠ ρ in atTop,
    (∀ p ∈ T.carrier, shadowPoint p ∈ openRoundDisc (0, 0) ρ) ∧
      roundDisc c r ⊆ openRoundDisc (0, 0) ρ :=
  ((eventually_subset_openRoundDisc_of_isCompact (T.isCompact.image (f := shadowPoint)
    (by unfold shadowPoint; fun_prop))).and
      (eventually_subset_openRoundDisc_of_isCompact (isCompact_roundDisc c r))).mono
    fun _ h => ⟨fun p hp => h.1 ⟨p, hp, rfl⟩, h.2⟩

/-- A column has motions within all large discs about the origin. -/
theorem IsColumn.eventually_nonempty_motion (hcol : T.IsColumn c r a b) :
    ∀ᶠ ρ in atTop, Nonempty (T.ColumnMotion c r (0, 0) ρ a b) :=
  (eventually_forall_mem_openRoundDisc T c r).mono fun _ h =>
    hcol.exists_motion (fun p hp _ => h.1 p hp) h.2

/-- A column apart from the disc of a window has, within all large discs about the origin, motions
that keep that disc. -/
theorem IsWindow.eventually_exists_motion_keeping (hw : T.IsWindow c r a b)
    (hcol : T.IsColumn x r' s t) (has : a ≤ s) (htb : t ≤ b)
    (hdisj : Disjoint (roundDisc x r') (roundDisc c r)) :
    ∀ᶠ ρ in atTop, ∃ M : T.ColumnMotion x r' (0, 0) ρ s t,
      (∀ u y, (M.planeFlow u y).1 ∈ openRoundDisc c r ↔ y.1 ∈ openRoundDisc c r) ∧
      (∀ u y, (M.planeFlow u y).1 ∈ roundDisc c r ↔ y.1 ∈ roundDisc c r) ∧
      ∀ y θ, y.1 = circlePlanePoint c r θ → ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧
        ∀ u, (M.planeFlow u y).1 = circlePlanePoint c r (φ u) := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  filter_upwards [eventually_forall_mem_openRoundDisc T c r,
    eventually_forall_mem_openRoundDisc T x r'] with ρ h h'
  exact hcol.exists_motion_keeping hw.radius_pos
    (fun p hp hpt => hw.rim_transverse p hp (hsub hpt))
    (fun p hp q hq hpt => hw.rim_injective p hp q hq (hsub hpt))
    (fun P hP hP' => disjoint_left.1 hdisj (le_of_eq (α := ℝ) hP) (le_of_eq (α := ℝ) hP'))
    (fun p hp _ => h.1 p hp) h.2 h'.2

end LinkCobordism

end Canon

end
