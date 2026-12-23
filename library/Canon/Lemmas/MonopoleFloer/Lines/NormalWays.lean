/-
Maps between data with labels along ways of short steps.
-/
import Canon.Lemmas.MonopoleFloer.Levels.GridMaps
import Canon.Lemmas.MonopoleFloer.Lines.StepParameters

/-!
# Normal maps over families of data

Over a family of data short steps lead from data near one member to data near another one.  For all
late data to be allowed, and only these, a net says which perturbations are good, and how short the
steps are.  Normal maps are composites of such steps.  Over a compact convex set of parameters they
should exist for each net, and for a fine net they should depend on their ends only.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.Net`: good perturbations.
* `FurtherProofs.MonopoleKnot.DataPath.IsNormalWay`: normal maps.
* `FurtherProofs.MonopoleKnot.DataPath.Net.IsFine`: nets whose normal maps depend on their ends
  only.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.Net.exists_comp`: other parameters.
-/

open Filter Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

/-- The perturbations `q k` are admissible and tend to the one-form `v`. -/
def FurtherProofs.MonopoleKnot.SliceDatum.TendsTo (D : SliceDatum)
    (q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice) (v : D.Slice → Fin 3 → ℝ) :
    Prop :=
  D.TendsToForm q v ∧ ∀ k, IsAdmissiblePerturbation D.isLocalFrameOn D.field (q k)

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {Λ : Type*}
  {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- The perturbations `q k` are admissible and tend to the one-form at the point `p`. -/
abbrev TendsTo (P : DataPath Y V) (p : V)
    (q : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) : Prop :=
  (P.datum p).TendsTo q (P.form p)

/-- The data over the points of `C` that short steps may compare: those with good perturbations.
All late perturbations are good. -/
structure Net (P : DataPath Y V) (C : Set V) where
  /-- The steps are shorter. -/
  size : ℝ
  size_pos : 0 < size
  /-- The good perturbations at a point. -/
  good : V → Set (MonopoleFloer.Field Y → MonopoleFloer.Field Y)
  eventually_mem {p : V} (hp : p ∈ C) {q} (hq : P.TendsTo p q) : ∀ᶠ k in atTop, q k ∈ good p

variable {P : DataPath Y V} {C : Set V}

/-- **Normal maps** are composites of short steps between data of a net.  The pairs of values less
than `h` are allowed before a step, and those of values less than `2 * h` after it. -/
inductive IsNormalWay (N : P.Net C) (h : ℝ) : ∀ {p p' : V} (X : (P.datum p).LabelledDatum lab a)
    (X' : (P.datum p').LabelledDatum lab a),
    ((X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)) → Prop
  | step {p p'} {X : (P.datum p).LabelledDatum lab a} {X' : (P.datum p').LabelledDatum lab a} {F}
      (hp : p ∈ C) (hp' : p' ∈ C) (hX : X.perturbation ∈ N.good p)
      (hX' : X'.perturbation ∈ N.good p') (hF : P.IsLabelledStep N.size h (2 * h) X X' F) :
      IsNormalWay N h X X' F
  | refl {p} {X : (P.datum p).LabelledDatum lab a} (hp : p ∈ C) (hX : X.perturbation ∈ N.good p) :
      IsNormalWay N h X X .id
  | comp {p p' p''} {X : (P.datum p).LabelledDatum lab a} {X' : (P.datum p').LabelledDatum lab a}
      {X'' : (P.datum p'').LabelledDatum lab a} {F F'} (hF : IsNormalWay N h X X' F)
      (hF' : IsNormalWay N h X' X'' F') : IsNormalWay N h X X'' (F' ∘ₗ F)

/-- The normal maps of the net `N` are chain maps which depend on their ends only, on the generators
of action at most `a`, up to a homotopy that does not raise the action. -/
structure Net.IsFine (N : P.Net C) (h : ℝ) (lab : GradedLabel A → Set (MonopoleFloer.Field Y))
    (a : ℝ) : Prop where
  isFilteredMap {p p'} {X : (P.datum p).LabelledDatum lab a} {X' : (P.datum p').LabelledDatum lab a}
    {F} (hF : IsNormalWay N h X X' F) : IsFilteredMap A a X.label X'.label F
  map_eq {p p'} {X : (P.datum p).LabelledDatum lab a} {X' : (P.datum p').LabelledDatum lab a} {F}
    (hF : IsNormalWay N h X X' F) (g) (hg : A (X.label g) ≤ a) :
      X'.counted.differential (F (single g 1)) = F (X.counted.differential (single g 1))
  areFilteredHomotopic {p p'} {X : (P.datum p).LabelledDatum lab a}
    {X' : (P.datum p').LabelledDatum lab a} {F F'} (hF : IsNormalWay N h X X' F)
    (hF' : IsNormalWay N h X X' F') :
      AreFilteredHomotopic A a X.label X'.label X.counted.differential X'.counted.differential F F'

variable {h : ℝ} {N N' : P.Net C} {p p' : V} {X : (P.datum p).LabelledDatum lab a}
  {X' : (P.datum p').LabelledDatum lab a}
  {F : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)}

/-- Finer nets have fewer normal maps. -/
theorem IsNormalWay.mono (hF : IsNormalWay N h X X' F) (hs : N.size ≤ N'.size)
    (hg : ∀ p ∈ C, N.good p ⊆ N'.good p) : IsNormalWay N' h X X' F := by
  induction hF with
  | step hp hp' hX hX' hF => exact .step hp hp' (hg _ hp hX) (hg _ hp' hX') (hF.mono hs)
  | refl hp hX => exact .refl hp (hg _ hp hX)
  | comp _ _ h h' => exact h.comp h'

/-- The perturbations that are good for two nets. -/
def Net.inf (N N' : P.Net C) : P.Net C where
  size := min N.size N'.size
  size_pos := lt_min N.size_pos N'.size_pos
  good p := N.good p ∩ N'.good p
  eventually_mem hp _ hq := (N.eventually_mem hp hq).and (N'.eventually_mem hp hq)

theorem IsNormalWay.left (hF : IsNormalWay (N.inf N') h X X' F) : IsNormalWay N h X X' F :=
  hF.mono (min_le_left _ _) fun _ _ => inter_subset_left

theorem IsNormalWay.right (hF : IsNormalWay (N.inf N') h X X' F) : IsNormalWay N' h X X' F :=
  hF.mono (min_le_right _ _) fun _ _ => inter_subset_right

/-- **Other parameters**: for each net over a set of parameters `C` there is one over parameters in
another space, whose normal maps are normal maps of the first net. -/
theorem Net.exists_comp (N : P.Net C) (h : ℝ) (lab : GradedLabel A → Set (MonopoleFloer.Field Y))
    (a : ℝ) {τ : W → V} (hτ : ContDiff ℝ ∞ τ) {C' : Set W} (hC' : IsCompact C')
    (hC : MapsTo τ C' C) : ∃ N' : (P.comp hτ).Net C', ∀ {u u'}
      {X : ((P.comp hτ).datum u).LabelledDatum lab a}
      {X' : ((P.comp hτ).datum u').LabelledDatum lab a} {F}, IsNormalWay N' h X X' F →
        IsNormalWay (p := τ u) (p' := τ u') N h X X' F := by
  have h1 := (hτ.continuous_fderiv (by simp)).norm
  obtain ⟨K, hK⟩ := hC'.exists_bound_of_continuousOn h1.continuousOn
  obtain ⟨δ, hδ, hδK⟩ := hC'.exists_cthickening_subset_open (isOpen_lt h1 continuous_const)
    (t := {u | ‖fderiv ℝ τ u‖ < K + 1}) fun u hu =>
      (le_abs_self _).trans_lt ((hK u hu).trans_lt (lt_add_one K))
  have hρ : 0 < min (min δ N.size) (N.size / (|K| + 1)) :=
    lt_min (lt_min hδ N.size_pos) (div_pos N.size_pos (by positivity))
  refine ⟨⟨_, hρ, fun u => N.good (τ u), fun hu _ hq => N.eventually_mem (hC hu) hq⟩,
    fun hF => ?_⟩
  induction hF with
  | @step u u' X X' F hp hp' hX hX' hF =>
    refine .step (hC hp) (hC hp') hX hX' (hF.of_comp ((min_le_left _ _).trans (min_le_right _ _))
      (K := |K| + 1) ?_ fun w hw => ?_)
    · rw [mul_comm, ← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    · refine (hδK (Metric.mem_cthickening_of_dist_le w u δ C' hp ?_)).le.trans ?_
      · rw [dist_eq_norm]
        exact hw.trans ((min_le_left _ _).trans (min_le_left _ _))
      · linarith [le_abs_self K]
  | refl hp hX => exact .refl (hC hp) hX
  | comp _ _ h h' => exact h.comp h'

end FurtherProofs.MonopoleKnot.DataPath
