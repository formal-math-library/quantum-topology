/-
Normal maps over a convex set of parameters depend on their ends only.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LabelledGrids
import Canon.Lemmas.MonopoleFloer.Lines.SquareEntries
import Canon.Lemmas.MonopoleFloer.Lines.WaysExist

/-!
# Fine nets

Normal maps between late data are composites of short steps.  Over a compact convex set of
parameters the short steps form a grid.  So the normal maps of a fine net do not raise the action,
and they depend on their ends only, up to a homotopy that does not raise the action.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.exists_isFine`: there is a fine net.
* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.hasWays`: **normal maps exist**, and those of a
  fine net depend on their ends only.
-/

open Filter Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace MonopoleFloer.IsGrid

variable {N Λ : Type*} {G : N → Type*} {A : Λ → ℝ} {a : ℝ} {lab : ∀ n, G n → Λ}
  {D : ∀ n, (G n →₀ ℤ) →ₗ[ℤ] (G n →₀ ℤ)} {n₀ n : N} {V : Type*} [NormedAddCommGroup V] {pt : N → V}
  {δ : ℝ} {S : ∀ n n', ((G n →₀ ℤ) →ₗ[ℤ] (G n' →₀ ℤ)) → Prop}

/-- Ways are chain maps that do not raise the action. -/
private theorem isFilteredMap_of_isWay (h : IsGrid A a lab D pt δ S) {F}
    (hF : IsWay (fun n n' F => dist (pt n) (pt n') ≤ δ ∧ S n n' F) n₀ n F) :
    IsFilteredMap A a (lab n₀) (lab n) F ∧
      ∀ g, A (lab n₀ g) ≤ a → D n (F (single g 1)) = F (D n₀ (single g 1)) := by
  induction hF with
  | refl =>
    refine ⟨fun g _ g' h0 => ?_, fun _ _ => rfl⟩
    obtain rfl | h1 := eq_or_ne g g'
    · exact le_rfl
    · exact (h0 (by simp [h1.symm])).elim
  | @comp n n' F F' _ hF' ih =>
    refine ⟨ih.1.comp (h.isFilteredMap hF'.2), fun g hg => ?_⟩
    have h3 := ih.1.congr (X := D n' ∘ₗ F') (Y := F' ∘ₗ D n) (h.map_eq hF'.2) hg
    exact h3.trans (congrArg F' (ih.2 g hg))

end MonopoleFloer.IsGrid

namespace MonopoleFloer

/-- One way after the other. -/
private theorem IsWay.trans {N : Type*} {G : N → Type*}
    {S : ∀ n n', ((G n →₀ ℤ) →ₗ[ℤ] (G n' →₀ ℤ)) → Prop} {n₀ n n' : N} {F F'}
    (h : IsWay S n₀ n F) (h' : IsWay S n n' F') : IsWay S n₀ n' (F' ∘ₗ F) := by
  induction h' with
  | refl => exact h
  | comp _ hs ih => exact (ih.comp hs :)

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : Type*}
  {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {P : DataPath Y V} {C : Set V}
  {a κ γ η E i : ℝ} {b : V → ℝ} (h : P.HasClusters C lab a κ b γ η E i)
include h

/-- **One net for all normal maps**: over a compact convex set of parameters the normal maps of some
net depend on their ends only. -/
theorem HasClusters.exists_isFine (hC : IsCompact C) (hC' : Convex ℝ C) :
    ∃ N : P.Net C, N.IsFine i lab a := by
  obtain ⟨l₀, h₀⟩ := h.exists_lt
  have hi := h.pos
  have hγ := h.gap_pos
  have hθ : 0 < γ / 5 := by positivity
  obtain ⟨ρ, hρ, h1⟩ := exists_isGrid (fun t ht => h.isClusterLabelling ht) h₀ h.factor_pos h.gap
    h.factor_le hθ (by linarith) h.continuousOn (α := i) (β := 2 * i) (α' := 3 * i) (by linarith)
    (by linarith) hC
  let N : P.Net C :=
    { size := ρ / 16
      size_pos := by positivity
      good := fun p => {q | ∀ X : (P.datum p).LabelledDatum lab a, X.perturbation = q →
        P.IsStop ρ κ (b p) (γ / 5) i (3 * i) X}
      eventually_mem := fun {p} hp q hq => (eventually_isStop (h.isClusterLabelling hp) (h.value hp)
        hq.1 hρ hθ (by linarith [h.error_le]) (α := i) (α' := 3 * i) ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩).mono fun _ h => h }
  let M := {n : Σ p : V, (P.datum p).LabelledDatum lab a // n.1 ∈ C ∧ n.2.perturbation ∈ N.good n.1}
  let S (n n' : M) (F : (n.1.2.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ]
    (n'.1.2.toChange.datum.CriticalClass →₀ ℤ)) : Prop :=
      P.IsLabelledStep ρ i (2 * i) n.1.2 n'.1.2 F
  have h2 : IsGrid A a (fun n : M => n.1.2.label) (fun n => n.1.2.counted.differential)
      (fun n => n.1.1) (ρ / 16) S := h1 ρ ⟨hρ, le_rfl⟩ (fun n => n.2.1) fun n => n.2.2 _ rfl
  -- there are stops over all points
  have h3 (p : V) (hp : p ∈ C) : ∃ n : M, dist n.1.1 p ≤ ρ / 16 := by
    obtain ⟨q, hq, h3⟩ := h.exists_labelledDatum hp
    obtain ⟨k, ⟨X, hX⟩, h4⟩ := (h3.and (N.eventually_mem hp hq)).exists
    exact ⟨⟨⟨p, X⟩, hp, hX ▸ h4⟩, (dist_self p).trans_le (by positivity)⟩
  have h4 {p p'} {X : (P.datum p).LabelledDatum lab a} {X' : (P.datum p').LabelledDatum lab a} {F}
      (hF : IsNormalWay N i X X' F) : ∃ (hX : p ∈ C ∧ X.perturbation ∈ N.good p)
        (hX' : p' ∈ C ∧ X'.perturbation ∈ N.good p'),
        IsWay (fun n n' F => dist n.1.1 n'.1.1 ≤ ρ / 16 ∧ S n n' F) (⟨⟨p, X⟩, hX⟩ : M)
          ⟨⟨p', X'⟩, hX'⟩ F := by
    induction hF with
    | step hp hp' hX hX' hF =>
      exact ⟨⟨hp, hX⟩, ⟨hp', hX'⟩, .comp (n := (⟨⟨_, _⟩, hp, hX⟩ : M)) .refl
        ⟨(dist_comm _ _).trans_le hF.dist_le, hF.mono (show ρ / 16 ≤ ρ by linarith)⟩⟩
    | refl hp hX => exact ⟨⟨hp, hX⟩, ⟨hp, hX⟩, .refl⟩
    | comp _ _ h h' =>
      obtain ⟨hX, hX', h⟩ := h
      obtain ⟨_, hX'', h'⟩ := h'
      exact ⟨hX, hX'', h.trans h'⟩
  refine ⟨N, fun hF => ?_, fun hF => ?_, fun hF hF' => ?_⟩
  · obtain ⟨_, _, h5⟩ := h4 hF
    exact (h2.isFilteredMap_of_isWay h5).1
  · obtain ⟨_, _, h5⟩ := h4 hF
    exact (h2.isFilteredMap_of_isWay h5).2
  · obtain ⟨hX, hX', h5⟩ := h4 hF
    obtain ⟨_, _, h6⟩ := h4 hF'
    have h7 := h2.areFilteredHomotopic_of_isWay (by positivity) hC' hC.isBounded (fun n => n.2.1) h3
      h5 h6
    exact h7

/-- **Normal maps exist** between late data, and those of a fine net depend on their ends only. -/
theorem HasClusters.hasWays (hC : IsCompact C) (hC' : Convex ℝ C) : P.HasWays C i lab a where
  exists_isFine := h.exists_isFine hC hC'
  eventually_isClusterMap hp _ hq := h.eventually_isClusterMap hp hq.1
  exists_isNormalWay N _ _ hp hp' _ _ hq hq' :=
    h.exists_isNormalWay hC'.isPreconnected N hp hp' hq hq'

/-- The same holds along each path of parameters. -/
theorem HasClusters.hasPathWays (hC : IsCompact C) (hC' : Convex ℝ C) :
    P.HasPathWays C i lab a where
  hasWays := h.hasWays hC hC'
  hasWays_comp hτ hτC := (h.comp hτ hτC).hasWays isCompact_Icc (convex_Icc 0 1)

end FurtherProofs.MonopoleKnot.DataPath
