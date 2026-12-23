/-
Short steps between data with labels.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ClusterClasses
import Canon.Lemmas.MonopoleFloer.Lines.LowLabels
import Canon.Lemmas.MonopoleFloer.Lines.Restrictions
import Canon.Lemmas.MonopoleFloer.Lines.ShortMaps

/-!
# Short steps between data with labels

Let the stationary pairs of a family of data lie in clusters.  Continuation maps of short steps lead
from data near one member of the family to data near another one.  Only pairs of small values are
allowed, and a step may raise the bound for these values, so it ends with a restriction.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.IsStop`: the data.
* `FurtherProofs.MonopoleKnot.DataPath.IsLabelledStep`: the steps.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.eventually_isStop`: late data are stops.
-/

open Filter Manifold MonopoleFloer Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- The datum `X` is near the one-form of the family, up to `ρ`.  Its stationary pairs have the
right levels, up to `θ`.  Those with labels have values less than `α`, and with the pairs of values
less than `α'` the datum is regular. -/
structure IsStop (P : DataPath Y V) (ρ κ b θ α α' : ℝ) {t : V}
    (X : (P.datum t).LabelledDatum lab a) : Prop where
  isNearChange : P.IsNearChange ρ X.toChange
  isLevelled : X.toChange.datum.IsLevelled lab κ b a θ
  mem_allowed {x : MonopoleFloer.Field Y} {m : GradedLabel A} :
    IsStationary (P.datum t).isLocalFrameOn (P.datum t).field X.perturbation x → x ∈ lab m →
      A m.label ≤ a → x ∈ ((P.datum t).lowChange X.isTame α).allowed
  isRegular : ((P.datum t).lowChange X.isTame α').datum.IsRegular

/-- The map `F` is a step between data with labels: the continuation map of a short step from pairs
of values less than `α` to pairs of values less than `β`, between restrictions. -/
def IsLabelledStep (P : DataPath Y V) (ρ α β : ℝ) {s s' : V} (X : (P.datum s).LabelledDatum lab a)
    (X' : (P.datum s').LabelledDatum lab a)
    (F : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)) :
    Prop :=
  ∃ (Z : (P.datum s).LabelledDatum lab a) (Z' : (P.datum s').LabelledDatum lab a) (E : _) (G : _)
    (E' : _), X.IsRestriction Z E ∧ Z'.IsRestriction X' E' ∧
      Z.toChange = (P.datum s).lowChange X.isTame α ∧
      Z'.toChange = (P.datum s').lowChange X'.isTame β ∧
      P.IsShortMap s ρ Z.isRegular Z.orientation Z'.isRegular Z'.orientation G ∧ F = E' ∘ₗ G ∘ₗ E

/-- The ends of a step are near each other. -/
theorem IsLabelledStep.dist_le {P : DataPath Y V} {ρ α β : ℝ} {s s' : V}
    {X : (P.datum s).LabelledDatum lab a} {X' : (P.datum s').LabelledDatum lab a} {F}
    (hF : P.IsLabelledStep ρ α β X X' F) : dist s' s ≤ ρ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨L, -, hL, -⟩, -⟩ := hF
  rw [dist_eq_norm, ← L.eq_right (L.bound + 1) (lt_add_one _)]
  exact hL.norm_sub_le _

/-- Shorter steps are steps. -/
theorem IsLabelledStep.mono {P : DataPath Y V} {ρ ρ' α β : ℝ} {s s' : V}
    {X : (P.datum s).LabelledDatum lab a} {X' : (P.datum s').LabelledDatum lab a} {F}
    (hF : P.IsLabelledStep ρ α β X X' F) (hρ : ρ ≤ ρ') : P.IsLabelledStep ρ' α β X X' F := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨Z, Z', E, G, E', h1, h2, h3, h4, ⟨L, hL1, hL, e, he, hG⟩, h5⟩ := hF
  exact ⟨Z, Z', E, G, E', h1, h2, h3, h4, ⟨L, hL1, hL.mono hρ, e, he, hG.mono fun ζ hζ =>
    ⟨hζ.1, hζ.2.1, fun x => (hζ.2.2 x).trans hρ⟩⟩, h5⟩

/-- **Late data** near the one-form of a family are stops, if the reducible zeros for the one-form
have larger values than the pairs with labels. -/
theorem eventually_isStop {P : DataPath Y V} {t : V} {κ b η E : ℝ}
    (h : (P.datum t).IsClusterLabelling lab (fun _ => P.form t) κ (fun _ => b) a η E) {v v' : ℝ}
    (hT : HasFlatConnection (P.datum t).isLocalFrameOn (P.datum t).field →
      ∀ x : MonopoleFloer.Field Y, IsStationary (P.datum t).isLocalFrameOn (P.datum t).field
        (fun _ => (P.form t, 0)) x →
      ((∃ m, x ∈ lab m ∧ A m.label ≤ a) → ((P.datum t).perturb (P.isTame t)).value x 0 ≤ v) ∧
        (x.2 = 0 → v' ≤ ((P.datum t).perturb (P.isTame t)).value x 0)) {q}
    (hq : (P.datum t).TendsToForm q (P.form t)) {ρ : ℝ} (hρ : 0 < ρ) {θ : ℝ} (hθ : 0 < θ)
    (hηθ : η < θ) {α α' : ℝ} (hα : α ∈ Ioo v v') (hα' : α' ∈ Ioo v v') :
    ∀ᶠ n in atTop, ∀ X : (P.datum t).LabelledDatum lab a, X.perturbation = q n →
      P.IsStop ρ κ b θ α α' X := by
  have h1 : ∀ᶠ n in atTop, ∀ c : (P.datum t).Change, c.perturbation = q n → P.IsNearChange ρ c := by
    let : MeasurableSpace Y := borel Y
    have : BorelSpace Y := ⟨rfl⟩
    obtain ⟨E, _, _, _, Q, ε, hε, hq⟩ := hq
    obtain ⟨C, hC⟩ := Q.exists_fieldNorm_le
    have h1 : Tendsto (fun n => C * ‖ε n‖) atTop (𝓝 0) := by simpa using hε.norm.const_mul C
    filter_upwards [h1.eventually_le_const hρ] with n hn c hc x hx
    have h2 (x : MonopoleFloer.Field (P.datum t).Slice) :
        c.perturbation x - ((P.form t, 0) : MonopoleFloer.Field (P.datum t).Slice) =
          Q.map (ε n) x := by
      rw [hc, hq, add_sub_cancel_left]
    exact (congrArg (fieldNorm (P.frame t) 0) (h2 x)).trans_le ((hC _ x hx).trans
      (mul_le_mul_of_nonneg_right hn (by positivity)))
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  filter_upwards [h1, h.eventually_isLevelled rfl h0 hq hηθ hθ,
    h.eventually_isRegular_lowChange h0 hT hq hα, h.eventually_isRegular_lowChange h0 hT hq hα']
    with n h1 h2 h3 h4 X hX
  generalize q n = p at h1 h2 h3 h4 hX
  subst hX
  exact ⟨h1 _ rfl, ⟨(h2 X.isTame).1, (h2 X.isTame).2, (h2 X.isTame).3⟩,
    (h3 X.isTame X.isAdmissible).2, (h4 X.isTame X.isAdmissible).1⟩

end FurtherProofs.MonopoleKnot.DataPath
