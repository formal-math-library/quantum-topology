/-
Signs of monopoles for perturbations near one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.MonopoleFloer.Signs.ChangedLimits
import Canon.Lemmas.MonopoleFloer.Signs.JoinedLimits
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine

/-!
# Signs at monopoles for one-forms

A monopole for a one-form gives a limit of operators over the cylinder.  A generator of a changed
datum whose term is near this limit has a sign: that of the segment between the two limits.  The
linearised equations at a path between two such monopoles, with clocks, have a sign, too.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitAt`: the limit at a pair for a one-form.
* `FurtherProofs.MonopoleKnot.SliceDatum.HasClockSign`: the sign of the linearised equations.
* `FurtherProofs.MonopoleKnot.SliceDatum.Change.HasEndSign`: the sign of a generator.
-/

open MeasureTheory MonopoleFloer SeibergWitten.VortexSurface

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

section Limits

variable (D : SliceDatum)

/-- The linearised equations at the smooth pair `x`, perturbed by the one-form `v`, give the limit of
operators `s`.  It is not asked that `x` solves the equations, so that it is a monopole. -/
def IsLimitAt (v : D.Slice → Fin 3 → ℝ) (x : MonopoleFloer.Field D.Slice) (s : D.Limit) : Prop :=
  ∃ (h : IsTame D.isLocalFrameOn D.field fun _ => (v, 0)) (hx : IsSmoothField x) (t : D.PlacedTerm),
    t.1 = (blowUp D.frame x, (D.perturb h).limitTerm hx) ∧ s = .inl t

/-- The linearised equations at the path `z` with the clocks `b i η i` have the sign `n`, as
operators which lead from `s` to `t`. -/
def HasClockSign (ρ : D.Limit → D.Limit →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)) {m : ℕ}
    (b : Fin m → ℝ → ℝ) (η : Fin m → D.Slice → Fin 3 → ℝ) (s t : D.Limit)
    (z : ℝ → MonopoleFloer.Field D.Slice) (n : ℤ) : Prop :=
  ∃ L : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × (Fin m → ℝ),
    ((D.family Unit).problem fun _ v i => curvatureMean D.isLocalFrameOn D.field (b i) (η i)
      (D.pathEquiv.symm v).2).IsLinearization ((), D.pathEquiv (0, z)) L ∧
    L.IsInvertible ∧ ρ t s (bordered L) = n

end Limits

variable {D : SliceDatum}

namespace Change

/-- The generator `g` of the changed datum `c` has a term within `r` of the limit `s`, and `E` is
the product of its sign `e` with the sign `κ` of the segment from `s`. -/
def HasEndSign (c : D.Change) (hc : c.datum.HasRegularLines) (κ : D.LimitPath → ℤ)
    (e : c.datum.Label → ℤ) (r : ℝ) (s : D.Limit) (g : c.datum.CriticalClass) (E : ℤ) : Prop :=
  ∃ (y : c.datum.Monopole) (T T' : D.PlacedTerm) (ε : ℤ), s = .inl T ∧ g.IsRepresentedBy y.1 ∧
    c.toLimit hc (.inl y) = .inl T' ∧ ‖T'.1.2 - T.1.2‖ ≤ r ∧ AreJoined κ T T' ε ∧
    E = e (.inl y) * ε

variable {c : D.Change} {hc : c.datum.HasRegularLines} {κ : D.LimitPath → ℤ}
  {e : c.datum.Label → ℤ} {r r' : ℝ} {s : D.Limit} {E : ℤ}

/-- Larger neighbourhoods of the limit. -/
theorem HasEndSign.mono {g : c.datum.CriticalClass} (h : c.HasEndSign hc κ e r s g E)
    (hr : r ≤ r') : c.HasEndSign hc κ e r' s g E :=
  let ⟨y, T, T', ε, h1, h2, h3, h4, h5, h6⟩ := h
  ⟨y, T, T', ε, h1, h2, h3, h4.trans hr, h5, h6⟩

/-- Signs of generators that gauge transformations keep. -/
theorem HasEndSign.mul (he : ∀ (g : c.datum.turns) s, e (g • s) = e s) {x : c.datum.Monopole}
    (h : c.HasEndSign hc κ (fun _ => 1) r s x.toClass E) :
    c.HasEndSign hc κ e r s x.toClass (e (.inl x) * E) := by
  obtain ⟨y, T, T', ε, h1, h2, h3, h4, h5, rfl⟩ := h
  obtain ⟨g, hg, hgy⟩ := (CriticalClass.IsRepresentedBy.iff x.isRepresentedBy).1 h2
  have h6 : e (.inl y) = e (.inl x) := by
    have h7 := he ⟨fun p => ⟨g p, mem_sphere_zero_iff_norm.2 (hg.2 p)⟩, hg.1⟩ (.inl x)
    rwa [show _ • (.inl x : c.datum.Label) = .inl y from congrArg Sum.inl (Subtype.ext hgy.symm)]
      at h7
  exact ⟨y, T, T', ε, h1, h2, h3, h4, h5, by rw [h6, one_mul]⟩

end Change

end FurtherProofs.MonopoleKnot.SliceDatum
