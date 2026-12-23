/-
Monopole equations on moving cylinders whose perturbations are near those of a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineSolution
import Canon.Lemmas.MonopoleFloer.Levels.Nearby

/-!
# Equations on moving cylinders

A function which is constant far out leads from one time of a path of data to another one.  It moves
the metric of the cylinder, and perturbations which are regular at both times give a continuation
map.  If the function moves slowly, all equations on this cylinder are near those at one time.

## Main definitions

* `FurtherProofs.MonopoleKnot.TimeLine`: the functions.
* `FurtherProofs.MonopoleKnot.TimeLine.IsSlow`: those which move slowly, near one time.
* `FurtherProofs.MonopoleKnot.TimeLine.between`: the functions between two others.
* `FurtherProofs.MonopoleKnot.DataPath.ends`: the ends of the moving cylinder.
* `FurtherProofs.MonopoleKnot.DataPath.IsNearTerm`: perturbations near the one-forms of the path.
-/

open MonopoleFloer Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {s s' t : V}

/-- A smooth function on the line with the values `s` and `s'` far out. -/
structure TimeLine (s s' : V) where
  /-- The function. -/
  toFun : ℝ → V
  contDiff : ContDiff ℝ ∞ toFun
  /-- The time from which on it is constant. -/
  bound : ℝ
  one_le_bound : 1 ≤ bound
  eq_left (τ : ℝ) : τ < -bound → toFun τ = s
  eq_right (τ : ℝ) : bound < τ → toFun τ = s'

/-- The function is near `t`, and moves slowly and only during `m` intervals of length one. -/
structure TimeLine.IsSlow (L : TimeLine s s') (t : V) (ρ : ℝ) (m : ℕ) : Prop where
  norm_sub_le (τ : ℝ) : ‖L.toFun τ - t‖ ≤ ρ
  norm_deriv_le (τ : ℝ) : ‖deriv L.toFun τ‖ ≤ ρ
  exists_eq : ∃ c : Fin m → ℝ, ∀ a b, (∀ i, c i + 1 < a ∨ b < c i) →
    ∀ τ ∈ Icc a b, L.toFun τ = L.toFun a

theorem TimeLine.IsSlow.mono {ρ ρ' : ℝ} {n : ℕ} {L : TimeLine s s'} (h : L.IsSlow t ρ n)
    (hρ : ρ ≤ ρ') : L.IsSlow t ρ' n where
  norm_sub_le τ := (h.norm_sub_le τ).trans hρ
  norm_deriv_le τ := (h.norm_deriv_le τ).trans hρ
  exists_eq := h.exists_eq

/-- More intervals are allowed. -/
theorem TimeLine.IsSlow.of_le {ρ : ℝ} {m n : ℕ} {L : TimeLine s s'} (h : L.IsSlow t ρ m)
    (hm : m ≤ n) : L.IsSlow t ρ n where
  norm_sub_le := h.norm_sub_le
  norm_deriv_le := h.norm_deriv_le
  exists_eq := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨c, hc⟩ := h.exists_eq
    exact ⟨Fin.append c fun _ => 0, fun a b hab => hc a b fun i => by
      simpa using hab (Fin.castAdd k i)⟩

/-- The functions between two others. -/
def TimeLine.between (L L' : TimeLine s s') (h : L.bound = L'.bound) (l : ℝ) :
    TimeLine s s' where
  toFun τ := (1 - l) • L.toFun τ + l • L'.toFun τ
  contDiff := (contDiff_const.smul L.contDiff).add (contDiff_const.smul L'.contDiff)
  bound := L.bound
  one_le_bound := L.one_le_bound
  eq_left τ hτ := by
    rw [L.eq_left τ hτ, L'.eq_left τ (h ▸ hτ)]
    module
  eq_right τ hτ := by
    rw [L.eq_right τ hτ, L'.eq_right τ (h ▸ hτ)]
    module

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y V)
  (L : TimeLine s s')

/-- The metric of the moving cylinder. -/
abbrev lineFrame :=
  ((P.comp L.contDiff).datum 0).metric.cylinder.stretch (P.comp L.contDiff).stretch

/-- The spin-c structure of the moving cylinder. -/
abbrev line : SpincBundle (P.lineFrame L) := (P.comp L.contDiff).lineSpinors

variable {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

section Ends

variable {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
  {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'}
  (hr : ((P.datum s).perturb hq).IsRegular) (d : ((P.datum s).perturb hq).OrientationData)
  (hr' : ((P.datum s').perturb hq').IsRegular) (d' : ((P.datum s').perturb hq').OrientationData)

/-- The ends of the moving cylinder. -/
def ends : (P.line L).Continuation (P.counted hr d) (P.counted hr' d') :=
  (P.comp L.contDiff).lineEnds (Q := P) rfl L.one_le_bound
    (fun τ hτ => congrArg P.frame (L.eq_left τ hτ)) (fun τ hτ => congrArg P.frame (L.eq_right τ hτ))
    hq hq'

end Ends

/-- The perturbation `T` of the equations is given by maps of pairs on the slices, near the
one-forms of the path up to `ρ`.  The equations change during `n` intervals of length one only;
before and after these the maps are `q` and `q'`. -/
def IsNearTerm (q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y) (ρ : ℝ) (n : ℕ)
    (T : (ℝ × Y → PairSpace) → ℝ × Y → PairSpace) : Prop :=
  ∃ p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y,
    (∀ v, (P.line L).theory.IsField v → T v = ((P.comp L.contDiff).datum 0).pathEquiv
      (0, fun τ => p τ ((P.comp L.contDiff).slice v τ))) ∧
    (∀ τ x, IsSmoothField x → P.IsNearForm (L.toFun τ) ρ x (p τ x)) ∧
    ∃ c : Fin n → ℝ, (∀ a, (∀ i, a < c i) → P.IsRest L.toFun p s q (Iic a)) ∧
      (∀ b, (∀ i, c i + 1 < b) → P.IsRest L.toFun p s' q' (Ici b)) ∧
      ∀ a b, a ≤ b → (∀ i, c i + 1 < a ∨ b < c i) → ∃ u r, P.IsRest L.toFun p u r (Icc a b)

end DataPath

end FurtherProofs.MonopoleKnot
