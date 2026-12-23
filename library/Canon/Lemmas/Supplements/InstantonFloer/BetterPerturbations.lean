/-
Perturbations which are good up to a given index, with the same trajectories of small index.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.SmallIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.MarkedExistence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.NearMarked
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.OneBundle

/-!
# Perturbations which are as good as one likes

The auxiliary data of instanton homology are regular for trajectories of index at most five.  For
each `m` further cylinder functions make their perturbation `m`-good, and there is one series of
cylinder functions whose partial sums become `m`-good for all `m`.  The critical connections and the
trajectories of index at most five stay the same.

## Main definition

* `Supplements.InstantonFloer.HasSameTrajectories`: two perturbations with the same critical
  connections and the same trajectories of small index.

## Main results

* `Supplements.InstantonFloer.exists_isGoodUpTo_append`: `m`-good perturbations.
* `Supplements.InstantonFloer.exists_series`: the series.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis GaugeAnalysis.Marking InstantonFloer.Admissible InstantonWeb
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open GaugeAnalysis.BifoldConnection (isCompatible_symm carries_symm)
open FurtherProofs.InstantonKnot.Official

noncomputable section

namespace Supplements.InstantonFloer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M}

/-- Two perturbations have the same critical connections on all marked bundles, and the same
trajectories of index at most `k` between them. -/
def HasSameTrajectories {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} (g : BifoldMetric A)
    (π π' : Perturbation A univ w) (k : ℤ) : Prop :=
  ∀ c : MarkedConnection A univ w, criticalForms g π' c.spin = criticalForms g π c.spin ∧
    ∀ α ∈ criticalForms g π c.spin, ∀ β ∈ criticalForms g π c.spin, ∀ B, ∀ j ≤ k,
      IsFlowLine g π' c.spin α β B ∧ HasIndex g π' c.spin B j ↔
        IsFlowLine g π c.spin α β B ∧ HasIndex g π c.spin B j

omit [IsManifold (𝓡 3) ∞ M] in
/-- The relation is transitive. -/
theorem HasSameTrajectories.trans {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {g : BifoldMetric A}
    {π π' π'' : Perturbation A univ w} {k : ℤ} (h : HasSameTrajectories g π π' k)
    (h' : HasSameTrajectories g π' π'' k) : HasSameTrajectories g π π'' k := fun c =>
  ⟨(h' c).1.trans (h c).1, fun α hα β hβ B j hj =>
    ((h' c).2 α ((h c).1.superset hα) β ((h c).1.superset hβ) B j hj).trans
      ((h c).2 α hα β hβ B j hj)⟩

section

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}
  {g : BifoldMetric A} {π : Perturbation A univ w}

/-- **Further cylinder functions make a perturbation `m`-good** and keep its critical connections
and its trajectories of index at most `k ≤ 7`. -/
theorem exists_isGoodUpTo_hasSameTrajectories (e : InstantonFloer.Closed.OrientedFrame o)
    (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {θ : M → ℂ}
    (hw : IsTransverseCurve (𝓡 3) θ w) {k : ℤ} (hk0 : 0 ≤ k) (hk : k < 8) (hg : IsGoodUpTo g π k)
    (m : ℤ) :
    ∃ π' : Perturbation A univ w, IsGoodUpTo g (List.append π π') m ∧
      HasSameTrajectories g π (List.append π π') k := by
  obtain ⟨c⟩ := nonempty_markedConnection o hw hA
  obtain ⟨π', hm, hc, -, hB⟩ := exists_isGoodUpTo_agreeNear e ho hA hw c hk0 hk hg m
  refine ⟨π', hm, fun c' => ?_⟩
  obtain ⟨τ, hτ, hL⟩ := exists_isBundleIso_of_isTransverseCurve hw c'.isMarking c.isMarking
  have hτ' := isBundleIso_star hτ
  have hL' := isCompatible_symm hτ hL
  have h1 {ρ ρ' : Perturbation A univ w}
      (h : criticalForms g ρ c.spin ⊆ criticalForms g ρ' c.spin) :
      criticalForms g ρ c'.spin ⊆ criticalForms g ρ' c'.spin := fun B hB => by
    rw [← carriedForm_star hτ hB.1]
    exact mem_criticalSet_carriedForm (h (mem_criticalSet_carriedForm hB hτ hL)) hτ' hL'
  refine ⟨(h1 hc.subset).antisymm (h1 hc.superset), fun α hα β hβ B j hj => ?_⟩
  have h2 (h : IsFlowLine g π c'.spin α β B ∧ HasIndex g π c'.spin B j ∨
      IsFlowLine g (List.append π π') c'.spin α β B ∧
        HasIndex g (List.append π π') c'.spin B j) (t : ℝ) :
      AgreeNear g π (List.append π π') c'.spin (B t) := by
    have h3 : c'.bundle.IsConnection (B t) := h.elim (fun h => h.1.1 t) fun h => h.1.1 t
    exact AgreeNear.of_carries hτ' (carries_symm hτ.1 hτ.2.1 (carries_carriedForm hτ))
      (isConnection_carriedForm hτ h3) h3 hL'
      (hB _ (mem_criticalSet_carriedForm hα hτ hL) _ (mem_criticalSet_carriedForm hβ hτ hL)
        (fun t => carriedForm τ (B t)) j hj (h.imp
          (fun h => have h5 := isFlowLine_carriedForm _ hτ hL hα.1 hβ.1 h.1; ⟨h5.1, h5.2 j h.2⟩)
          fun h => have h5 := isFlowLine_carriedForm _ hτ hL hα.1 hβ.1 h.1; ⟨h5.1, h5.2 j h.2⟩) t)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h3 t := (h2 (.inr h) t).symm
    exact ⟨isFlowLine_of_agreeNear h3 h.1, hasIndex_of_agreeNear h3 h.2⟩
  · have h3 := h2 (.inl h)
    exact ⟨isFlowLine_of_agreeNear h3 h.1, hasIndex_of_agreeNear h3 h.2⟩

end

/-- **The data of instanton homology become as good as one likes** if further cylinder functions are
added to the perturbation.  The critical connections and the trajectories of index at most five stay
the same. -/
theorem exists_isGoodUpTo_append (e : InstantonFloer.Closed.OrientedFrame o)
    (a : InstantonFloer.Admissible.FloerData o w) (m : ℤ) :
    ∃ π : Perturbation a.atlas univ w, IsGoodUpTo a.metric (List.append a.perturbation π) m ∧
      HasSameTrajectories a.metric a.perturbation (List.append a.perturbation π) 5 := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  obtain ⟨R, hw, -⟩ := a.isAdmissible
  exact exists_isGoodUpTo_hasSameTrajectories e a.isOriented (fun i => (a.isPositive i).1) hw
    (by norm_num) (by norm_num) a.isGood m

/-- **One series of cylinder functions** begins with the perturbation of given data, and its partial
sums `ρ n` become `m`-good for all `m`.  They have the same critical connections and the same
trajectories of index at most five. -/
theorem exists_series (e : InstantonFloer.Closed.OrientedFrame o)
    (a : InstantonFloer.Admissible.FloerData o w) :
    ∃ ρ : ℕ → Perturbation a.atlas univ w, ρ 0 = a.perturbation ∧
      (∀ n, List.IsPrefix (ρ n) (ρ (n + 1))) ∧ ∀ n : ℕ, IsGoodUpTo a.metric (ρ n) n ∧
        HasSameTrajectories a.metric a.perturbation (ρ n) 5 := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  obtain ⟨R, hw, -⟩ := a.isAdmissible
  have h (ρ : {ρ : Perturbation a.atlas univ w // IsGoodUpTo a.metric ρ 5}) (n : ℕ) :
      ∃ ρ' : {ρ : Perturbation a.atlas univ w // IsGoodUpTo a.metric ρ 5},
        List.IsPrefix ρ.1 ρ'.1 ∧ IsGoodUpTo a.metric ρ'.1 n ∧
          HasSameTrajectories a.metric ρ.1 ρ'.1 5 := by
    obtain ⟨π, h1, h2⟩ := exists_isGoodUpTo_hasSameTrajectories e a.isOriented
      (fun i => (a.isPositive i).1) hw (by norm_num) (by norm_num) ρ.2 (max 5 n)
    exact ⟨⟨_, isGoodUpTo_mono (le_max_left _ _) h1⟩, ⟨π, rfl⟩,
      isGoodUpTo_mono (le_max_right _ _) h1, h2⟩
  choose f hf using h
  let ρ (n : ℕ) : {ρ : Perturbation a.atlas univ w // IsGoodUpTo a.metric ρ 5} :=
    n.rec ⟨a.perturbation, a.isGood⟩ fun n ρ => f ρ (n + 1)
  refine ⟨fun n => (ρ n).1, rfl, fun n => (hf (ρ n) (n + 1)).1, fun n => ?_⟩
  induction n with
  | zero => exact ⟨isGoodUpTo_mono (by norm_num) a.isGood, fun c => ⟨rfl, fun _ _ _ _ _ _ _ => .rfl⟩⟩
  | succ n ih => exact ⟨(hf (ρ n) (n + 1)).2.1, ih.2.trans (hf (ρ n) (n + 1)).2.2⟩

end Supplements.InstantonFloer

end
