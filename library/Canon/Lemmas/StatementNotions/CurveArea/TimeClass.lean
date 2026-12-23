/-
Classes of chains in the track of a moving submanifold.
-/
import Canon.Lemmas.SingularHomology.HomotopyBoundary
import Canon.Lemmas.SingularHomology.RelativeChainClass
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Canon.Lemmas.SkeinCount.TrackProjection

/-!
# Relative classes at one time

The track of a moving submanifold deforms to each of its times, so a relative chain of `X` at time
`s` that is null-homologous in the track is null-homologous at time `s`.

## Main results

* `StatementNotions.CurveArea.relativeClass_eq_zero_of_track`.
-/

open Set AlgebraicTopology SingularSubdivision
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.CurveArea

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- The space at time `s`. -/
def atTime (X : Type) [TopologicalSpace X] (s : ℝ) : C(X, X × ℝ) :=
  ⟨fun x => (x, s), continuous_id.prodMk continuous_const⟩

/-- The simplices of an image are the images of simplices. -/
theorem exists_eq_comp_of_mem_support_push {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    {f : C(A, Y)} {n : ℕ} {c : SChain A n} {υ : C(Splx n, Y)} (h : υ ∈ (push f n c).support) :
    ∃ τ ∈ c.support, f.comp τ = υ := by
  classical
  exact Finset.mem_image.1 (Finsupp.mapDomain_support h)

/-- The image of a simplex under an injective map. -/
theorem comp_mem_support_push {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    {f : C(A, Y)} (hf : Function.Injective f) {n : ℕ} {c : SChain A n} {τ : C(Splx n, A)}
    (h : τ ∈ c.support) : f.comp τ ∈ (push f n c).support := by
  have h1 : push f n c (f.comp τ) = c τ := Finsupp.mapDomain_apply (fun _ _ h =>
    ContinuousMap.ext fun t => hf (DFunLike.congr_fun h t)) c τ
  rw [Finsupp.mem_support_iff, h1]
  exact Finsupp.mem_support_iff.1 h

/-- A chain with boundary on the submanifold at time `s` has boundary in the track. -/
theorem range_subset_track {X M : Type} [TopologicalSpace X] {i : ℝ → M → X} {s : ℝ}
    {c : SChain X 2} (hc : ∀ υ ∈ (sbdry X 1 c).support, range υ ⊆ range (i s)) :
    ∀ υ ∈ (sbdry _ 1 (push (atTime X s) 2 c)).support, range υ ⊆ SkeinsOnBranes.track i := by
  intro υ hυ
  rw [← push_sbdry] at hυ
  obtain ⟨τ, hτ, rfl⟩ := exists_eq_comp_of_mem_support_push hυ
  rintro _ ⟨t, rfl⟩
  exact hc τ hτ (mem_range_self t)

/-- **A chain at one time is null-homologous when it is so in the track.** -/
theorem relativeClass_eq_zero_of_track (B : SkeinsOnBranes.BraneFamily σ IM M) (s : ℝ)
    {c : SChain X 2} (hc : ∀ υ ∈ (sbdry X 1 c).support, range υ ⊆ range (B.map s))
    (h : relativeClass (SkeinsOnBranes.track B.map) (push (atTime X s) 2 c) = 0) :
    relativeClass (range (B.map s)) c = 0 := by
  obtain ⟨b, e, hbe, he⟩ := (relativeClass_eq_zero_iff _ (range_subset_track hc)).1 h
  obtain ⟨e, rfl⟩ := exists_push_val_eq he
  obtain ⟨p, hp⟩ := SkeinsOnBranes.exists_trackProj B
  have hmap : Continuous fun q : ℝ × M => B.map q.1 q.2 := B.contMDiff_map.continuous
  let ι : C(SkeinsOnBranes.track B.map, X × ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let q : C(X × ℝ, X) := ContinuousMap.fst
  let H : C(SkeinsOnBranes.track B.map × unitInterval, X) :=
    ⟨fun y => B.map (y.1.1.2 + y.2 * (s - y.1.1.2)) (p y.1),
      hmap.comp (Continuous.prodMk (by fun_prop) (p.continuous.comp continuous_fst))⟩
  let f : C(SkeinsOnBranes.track B.map, X) := ⟨fun y => B.map s (p y),
    hmap.comp (continuous_const.prodMk p.continuous)⟩
  let T : Set (SkeinsOnBranes.track B.map) := {y | y.1.2 = s}
  have hT : ∀ υ ∈ (sbdry _ 1 e).support, range υ ⊆ T := fun υ hυ => by
    have h1 : ι.comp υ ∈ (push (atTime X s) 1 (sbdry X 1 c)).support := by
      rw [push_sbdry, hbe, map_add, sbdry_sbdry, zero_add, ← push_sbdry]
      exact comp_mem_support_push Subtype.val_injective hυ
    obtain ⟨τ, hτ, h2⟩ := exists_eq_comp_of_mem_support_push h1
    rintro _ ⟨t, rfl⟩
    exact congrArg Prod.snd (DFunLike.congr_fun h2 t).symm
  have h0 : MapsTo (q.comp ι) T (range (B.map s)) := fun y hy =>
    (show y.1.2 = s from hy) ▸ (show y.1.1 ∈ range (B.map y.1.2) from y.2)
  have h1 : MapsTo f T (range (B.map s)) := fun y _ => mem_range_self _
  have key : relativeClass (range (B.map s)) (push (q.comp ι) 2 e) =
      relativeClass (range (B.map s)) (push f 2 e) := by
    rw [← map_relativeClass (q.comp ι) h0 e hT, ← map_relativeClass f h1 e hT,
      relativeHomology.map_eq_of_homotopy ℤ h0 h1 H (fun y => ?_) (fun y => ?_) fun y hy t => ?_]
    · obtain ⟨m, hm⟩ := y.2
      have h3 : (⟨(B.map y.1.2 m, y.1.2), ⟨m, rfl⟩⟩ : SkeinsOnBranes.track B.map) = y :=
        Subtype.ext (Prod.ext hm rfl)
      have h4 : p y = m := by rw [← h3]; exact hp _ _ _
      simp [H, h4, hm, q, ι]
    · simp [H, f]
    · have h3 : y.1.2 = s := hy
      exact ⟨p y, by simp [H, h3]⟩
  have hf : ∀ n (d : SChain (SkeinsOnBranes.track B.map) n), ∀ υ ∈ (push f n d).support,
      range υ ⊆ range (B.map s) := fun n d υ hυ => by
    obtain ⟨τ, -, rfl⟩ := exists_eq_comp_of_mem_support_push hυ
    rintro _ ⟨t, rfl⟩
    exact mem_range_self _
  rw [(relativeClass_eq_zero_iff (push f 2 e) (by rw [← push_sbdry]; exact hf 1 _)).2
    ⟨0, _, by rw [map_zero, zero_add], hf 2 e⟩] at key
  obtain ⟨b', e', hb', he'⟩ := (relativeClass_eq_zero_iff _ fun υ hυ => by
    rw [← push_sbdry] at hυ
    obtain ⟨τ, hτ, rfl⟩ := exists_eq_comp_of_mem_support_push hυ
    rintro _ ⟨t, rfl⟩
    exact h0 (hT τ hτ (mem_range_self t))).1 key
  refine (relativeClass_eq_zero_iff c hc).2 ⟨push q 3 b + b', e', ?_, he'⟩
  have h2 := congrArg (push q 2) hbe
  rw [map_add, push_sbdry, push_push, push_push] at h2
  rw [map_add, add_assoc, ← hb', ← h2]
  exact (push_id c).symm

end StatementNotions.CurveArea
