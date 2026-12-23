/-
The shrinking criterion for maps between compact metric spaces.
-/
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The shrinking criterion

A continuous surjection `f` of compact metric spaces is a uniform limit of homeomorphisms exactly
when its point preimages can be made small by homeomorphisms `h` of the source with `f ∘ h` close
to `f`.  One direction is composition of two approximating homeomorphisms.  The other is Baire's
argument: in the closure `E` of the maps `f ∘ h` the maps with point preimages smaller than a
given bound form an open dense set, so some map of `E` near `f` is injective; it is surjective
too, as surjectivity passes to uniform limits.

* `TopologicalFour.exists_shrinking_of_forall_exists_homeomorph`: near homeomorphisms give
  shrinking homeomorphisms.
* `TopologicalFour.exists_homeomorph_eqOn_of_forall_exists_shrinking`: shrinking by homeomorphisms
  that fix a set gives near homeomorphisms that agree with the map on it.
* `TopologicalFour.exists_homeomorph_of_forall_exists_shrinking`: shrinking gives near
  homeomorphisms.
* `TopologicalFour.forall_exists_homeomorph_iff_exists_tendstoUniformly`: nearness to
  homeomorphisms as uniform convergence of a sequence.
-/

open Filter Metric Set
open scoped Topology

namespace TopologicalFour

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]

omit [CompactSpace X] in
/-- A uniform limit of homeomorphisms shrinks: some homeomorphism of the source moves `f` less
than `ε` and makes every point preimage smaller than `ε`. -/
theorem exists_shrinking_of_forall_exists_homeomorph [CompactSpace Y] {f : X → Y}
    (hf : ∀ ε > 0, ∃ g : X ≃ₜ Y, ∀ x, dist (g x) (f x) < ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X, (∀ x, dist (f (h x)) (f x) < ε) ∧
      ∀ y, diam (h '' (f ⁻¹' {y})) < ε := by
  obtain ⟨g₁, h₁⟩ := hf (ε / 3) (by positivity)
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous g₁.symm.continuous) (ε / 2) (half_pos hε)
  obtain ⟨g₂, h₂⟩ := hf (min (ε / 3) (η / 3)) (lt_min (by positivity) (by positivity))
  refine ⟨g₂.trans g₁.symm, fun x => ?_, fun y => ?_⟩
  · have e₁ : dist (g₂ x) (f (g₁.symm (g₂ x))) < ε / 3 := by
      simpa using h₁ (g₁.symm (g₂ x))
    have e₂ := (h₂ x).trans_le (min_le_left _ _)
    calc dist (f ((g₂.trans g₁.symm) x)) (f x)
        ≤ dist (f (g₁.symm (g₂ x))) (g₂ x) + dist (g₂ x) (f x) := dist_triangle _ _ _
      _ < ε := by rw [dist_comm (f (g₁.symm (g₂ x)))]; linarith
  · refine (diam_le_of_forall_dist_le (half_pos hε).le ?_).trans_lt (half_lt_self hε)
    rintro _ ⟨x, rfl : f x = y, rfl⟩ _ ⟨x', hx' : f x' = f x, rfl⟩
    refine (hmod ?_).le
    have e₁ := (h₂ x).trans_le (min_le_right _ _)
    have e₂ := (h₂ x').trans_le (min_le_right _ _)
    calc dist (g₂ x) (g₂ x') ≤ dist (g₂ x) (f x) + dist (g₂ x') (f x') := by
          rw [hx']; exact dist_triangle_right _ _ _
      _ < η := by linarith

/-- The maps which join no two points at distance at least `c` form an open set. -/
theorem isOpen_setOf_forall_ne_of_le_dist (c : ℝ) :
    IsOpen {g : C(X, Y) | ∀ x x', c ≤ dist x x' → g x ≠ g x'} := by
  refine Metric.isOpen_iff.2 fun g hg => ?_
  have hK : IsCompact {p : X × X | c ≤ dist p.1 p.2} :=
    (isClosed_le continuous_const continuous_dist).isCompact
  obtain hempty | hne := {p : X × X | c ≤ dist p.1 p.2}.eq_empty_or_nonempty
  · exact ⟨1, one_pos, fun g' _ x x' hx => absurd (hempty ▸ hx : (x, x') ∈ (∅ : Set (X × X))) id⟩
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne
    (f := fun p => dist (g p.1) (g p.2)) (by fun_prop)
  refine ⟨dist (g p.1) (g p.2) / 2, half_pos (dist_pos.2 (hg _ _ hp)), fun g' hg' x x' hx he => ?_⟩
  have h0 : dist (g p.1) (g p.2) ≤ dist (g x) (g x') := hmin (show (x, x') ∈ _ from hx)
  have h1 := (ContinuousMap.dist_apply_le_dist (f := g') (g := g) x).trans_lt (mem_ball.1 hg')
  have h2 := (ContinuousMap.dist_apply_le_dist (f := g') (g := g) x').trans_lt (mem_ball.1 hg')
  have h3 : dist (g x) (g x') ≤ dist (g' x) (g x) + dist (g' x') (g x') := by
    rw [← he]; exact dist_triangle_left _ _ _
  linarith

/-- A uniform limit of surjections from a compact space is surjective. -/
theorem surjective_of_mem_closure {g : C(X, Y)} {S : Set C(X, Y)}
    (hS : ∀ g' ∈ S, Function.Surjective g') (hg : g ∈ closure S) : Function.Surjective g := by
  intro y
  have hy : y ∈ closure (range g) := Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨g', hg', hd⟩ := Metric.mem_closure_iff.1 hg ε hε
    obtain ⟨x, rfl⟩ := hS g' hg' y
    exact ⟨g x, mem_range_self x,
      (dist_comm _ _).trans_lt ((ContinuousMap.dist_apply_le_dist x).trans_lt hd)⟩
  rwa [(isCompact_range g.continuous).isClosed.closure_eq] at hy

/-- A surjection that is shrunk by homeomorphisms which fix a set `A` pointwise is as near as one
likes to homeomorphisms which agree with it on `A`. -/
theorem exists_homeomorph_eqOn_of_forall_exists_shrinking [CompactSpace Y] {f : X → Y}
    (hc : Continuous f) (hs : Function.Surjective f) {A : Set X}
    (hf : ∀ ε > 0, ∃ h : X ≃ₜ X, EqOn h id A ∧ (∀ x, dist (f (h x)) (f x) < ε) ∧
      ∀ y, diam (h '' (f ⁻¹' {y})) < ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X ≃ₜ Y, EqOn g f A ∧ ∀ x, dist (g x) (f x) < ε := by
  let F : C(X, Y) := ⟨f, hc⟩
  let S : Set C(X, Y) := (fun h : X ≃ₜ X => F.comp h) '' {h | EqOn h id A}
  let E : Set C(X, Y) := closure S
  have hFE : F ∈ E := subset_closure ⟨Homeomorph.refl X, fun _ _ => rfl, ContinuousMap.ext fun _ => rfl⟩
  have : CompleteSpace E := isClosed_closure.completeSpace_coe
  let U : ℕ → Set E := fun n =>
    Subtype.val ⁻¹' {g : C(X, Y) | ∀ x x', 1 / ((n : ℝ) + 1) ≤ dist x x' → g x ≠ g x'}
  have hUo : ∀ n, IsOpen (U n) := fun n =>
    (isOpen_setOf_forall_ne_of_le_dist _).preimage continuous_subtype_val
  have hUd : ∀ n, Dense (U n) := fun n => by
    refine Metric.dense_iff.2 fun G r hr => ?_
    obtain ⟨_, ⟨h, hA, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 G.2 (r / 2) (half_pos hr)
    obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous h.symm.continuous) (1 / ((n : ℝ) + 1))
      (by positivity)
    obtain ⟨k, hkA, hk, hkd⟩ := hf (min (r / 2) η) (lt_min (half_pos hr) hη)
    refine ⟨⟨F.comp (h.trans k.symm), subset_closure ⟨_, fun a ha => k.injective ?_, rfl⟩⟩, ?_,
      fun x x' hxx' he => ?_⟩
    · rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, id_eq, hkA ha, hA ha]
    · rw [mem_ball, dist_comm]
      change dist (G : C(X, Y)) (F.comp (h.trans k.symm)) < r
      have hle : dist (F.comp (h : C(X, X))) (F.comp (h.trans k.symm : C(X, X))) ≤ r / 2 :=
        (ContinuousMap.dist_le (half_pos hr).le).2 fun x => by
          change dist (f (h x)) (f (k.symm (h x))) ≤ r / 2
          simpa using (hk (k.symm (h x))).le.trans (min_le_left _ _)
      linarith [dist_triangle (G : C(X, Y)) (F.comp (h : C(X, X)))
        (F.comp (h.trans k.symm : C(X, X)))]
    · refine hxx'.not_gt ?_
      have hsmall : dist (h x) (h x') < η := by
        refine lt_of_le_of_lt ?_ ((hkd (f (k.symm (h x)))).trans_le (min_le_right _ _))
        exact dist_le_diam_of_mem (Bornology.IsBounded.all _)
          ⟨k.symm (h x), rfl, k.apply_symm_apply _⟩ ⟨k.symm (h x'), he.symm, k.apply_symm_apply _⟩
      simpa using hmod hsmall
  obtain ⟨G, hG, hGd⟩ : ∃ G ∈ ⋂ n, U n, dist (⟨F, hFE⟩ : E) G < ε :=
    (dense_iInter_of_isOpen hUo hUd).exists_dist_lt _ hε
  rw [mem_iInter] at hG
  have hinj : Function.Injective (G : C(X, Y)) := fun x x' he => by
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
    exact hG n x x' hn.le he
  have hsurj : Function.Surjective (G : C(X, Y)) :=
    surjective_of_mem_closure (by rintro _ ⟨h, -, rfl⟩; exact hs.comp h.surjective) G.2
  have hEA : E ⊆ {g : C(X, Y) | ∀ a ∈ A, g a = f a} := by
    refine closure_minimal ?_ ?_
    · rintro _ ⟨h, hA, rfl⟩ a ha
      exact congrArg f (hA ha)
    · simp only [Set.ofPred_forall]
      exact isClosed_biInter fun a _ => isClosed_eq (ContinuousEvalConst.continuous_eval_const a)
        continuous_const
  refine ⟨(map_continuous (G : C(X, Y))).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩), fun a ha => hEA G.2 a ha, fun x => ?_⟩
  calc dist ((G : C(X, Y)) x) (F x) = dist (F x) ((G : C(X, Y)) x) := dist_comm _ _
    _ ≤ dist F (G : C(X, Y)) := ContinuousMap.dist_apply_le_dist x
    _ < ε := hGd

/-- A shrinkable surjection is as near as one likes to homeomorphisms. -/
theorem exists_homeomorph_of_forall_exists_shrinking [CompactSpace Y] {f : X → Y}
    (hc : Continuous f) (hs : Function.Surjective f)
    (hf : ∀ ε > 0, ∃ h : X ≃ₜ X, (∀ x, dist (f (h x)) (f x) < ε) ∧
      ∀ y, diam (h '' (f ⁻¹' {y})) < ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X ≃ₜ Y, ∀ x, dist (g x) (f x) < ε :=
  (exists_homeomorph_eqOn_of_forall_exists_shrinking hc hs (A := ∅)
    (fun r hr => (hf r hr).imp fun _ h => ⟨eqOn_empty _ _, h⟩) hε).imp fun _ h => h.2

omit [CompactSpace X] in
/-- Being as near as one likes to homeomorphisms is being the uniform limit of a sequence of
them. -/
theorem forall_exists_homeomorph_iff_exists_tendstoUniformly {f : X → Y} :
    (∀ ε > 0, ∃ g : X ≃ₜ Y, ∀ x, dist (g x) (f x) < ε) ↔
      ∃ g : ℕ → X ≃ₜ Y, TendstoUniformly (fun n => ⇑(g n)) f atTop := by
  constructor
  · intro hf
    choose g hg using fun n : ℕ => hf (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨g, Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat).eventually_lt_const hε] with n hn x
    rw [dist_comm]
    exact (hg n x).trans hn
  · rintro ⟨g, hg⟩ ε hε
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 hg ε hε).exists
    exact ⟨g n, fun x => by rw [dist_comm]; exact hn x⟩

end TopologicalFour
