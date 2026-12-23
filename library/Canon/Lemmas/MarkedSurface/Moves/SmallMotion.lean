/-
A homeomorphism close to the identity moves a simple diagram by one homeomorphism near the marked
points and crosscut moves.
-/
import Canon.Lemmas.MarkedSurface.Moves.EdgeChain
import Canon.Lemmas.MarkedSurface.Moves.Crosscut
import Canon.Lemmas.MarkedSurface.Moves.VertexMovePlanar
import Canon.Lemmas.MarkedSurface.Moves.VertexMoveHalfPlanar
import Canon.Lemmas.MarkedSurface.Moves.DiagramArcs
import Canon.Lemmas.MarkedSurface.SphereDiagrams
import Canon.Lemmas.Logic.RelationChain

/-!
# Small motions of a simple diagram

A homeomorphism `σ` of a compact Hausdorff space which fixes the marked points and is close to
the identity moves a simple diagram `L` to `σ '' L` by one homeomorphism supported near the
marked points, followed by finitely many crosscut moves.

The diagram comes with a *chart system*: vertices (the marked points on `L` and further points)
with pairwise disjoint star chart discs, and edges between them, each with a line chart whose
closed unit disc is the edge disc.  First `L` is moved at each vertex, by a homeomorphism
supported in the vertex disc of radius `2`, so that it agrees with `σ '' L` near the vertex;
at an unmarked vertex this is a crosscut move.  Then each edge is moved onto its image in the
image of its edge disc under `σ`.

## Main results

* `MarkedSurface.mem_nhdsSet_diagonal_of_subset`, `MarkedSurface.mem_nhdsSet_diagonal_of_subset'`:
  the pairs `(y, z)` for which `y` in a closed set forces `z` into a given open set around it, or
  the other way round, form a neighbourhood of the diagonal.
* `MarkedSurface.exists_homeomorph_of_disjoint_supports`: the product of finitely many
  homeomorphisms with pairwise disjoint supports.
* `MarkedSurface.exists_chain_isCrosscutMove_of_chartSystem`: the small motion, for a set with
  a chart system whose vertices admit vertex moves.
* `MarkedSurface.exists_nhdsSet_forall_chain_isCrosscutMove_of`: the small motion, for a set
  with a chart system whose vertex charts are planar or half-planar.
* `MarkedSurface.exists_nhdsSet_forall_chain_isCrosscutMove`: the small motion of a simple
  diagram on a compact Hausdorff space with finitely many marked points.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-! ### Neighbourhoods of the diagonal -/

/-- The pairs whose second member lies in the open set `B` whenever the first lies in the closed
subset `A` of `B` form a neighbourhood of the diagonal. -/
theorem mem_nhdsSet_diagonal_of_subset {A B : Set S} (hA : IsClosed A) (hB : IsOpen B)
    (hAB : A ⊆ B) : {p : S × S | p.1 ∈ A → p.2 ∈ B} ∈ 𝓝ˢ (diagonal S) := by
  rw [mem_nhdsSet_iff_forall]
  rintro ⟨y, y'⟩ hy
  obtain rfl : y = y' := hy
  by_cases hyA : y ∈ A
  · exact Filter.mem_of_superset
      (continuous_snd.continuousAt.preimage_mem_nhds (hB.mem_nhds (hAB hyA))) fun p hp _ => hp
  · exact Filter.mem_of_superset
      (continuous_fst.continuousAt.preimage_mem_nhds (hA.isOpen_compl.mem_nhds hyA))
      fun p hp hpA => absurd hpA hp

/-- The pairs whose first member lies in the open set `B` whenever the second lies in the closed
subset `A` of `B` form a neighbourhood of the diagonal. -/
theorem mem_nhdsSet_diagonal_of_subset' {A B : Set S} (hA : IsClosed A) (hB : IsOpen B)
    (hAB : A ⊆ B) : {p : S × S | p.2 ∈ A → p.1 ∈ B} ∈ 𝓝ˢ (diagonal S) := by
  rw [mem_nhdsSet_iff_forall]
  rintro ⟨y, y'⟩ hy
  obtain rfl : y = y' := hy
  by_cases hyA : y ∈ A
  · exact Filter.mem_of_superset
      (continuous_fst.continuousAt.preimage_mem_nhds (hB.mem_nhds (hAB hyA))) fun p hp _ => hp
  · exact Filter.mem_of_superset
      (continuous_snd.continuousAt.preimage_mem_nhds (hA.isOpen_compl.mem_nhds hyA))
      fun p hp hpA => absurd hpA hp

/-! ### Homeomorphisms with disjoint supports -/

/-- **The product of homeomorphisms with disjoint supports.**  Finitely many homeomorphisms, each
fixing every point outside a set of its own, these sets being pairwise disjoint, are the
restrictions to these sets of one homeomorphism which fixes every point outside their union. -/
theorem exists_homeomorph_of_disjoint_supports {ι : Type*} (T : Finset ι) (D : ι → Set S)
    (G : ι → S ≃ₜ S) (hD : ∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → Disjoint (D v) (D v'))
    (hG : ∀ v ∈ T, ∀ y, y ∉ D v → G v y = y) :
    ∃ H : S ≃ₜ S, (∀ v ∈ T, ∀ y ∈ D v, H y = G v y) ∧ ∀ y, (∀ v ∈ T, y ∉ D v) → H y = y := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨Homeomorph.refl S, fun v hv => absurd hv (Finset.notMem_empty v), fun _ _ => rfl⟩
  | insert a T ha ih =>
    obtain ⟨H, hH1, hH2⟩ := ih
      (fun v hv v' hv' => hD v (Finset.mem_insert_of_mem hv) v' (Finset.mem_insert_of_mem hv'))
      fun v hv => hG v (Finset.mem_insert_of_mem hv)
    have haG := hG a (Finset.mem_insert_self a T)
    refine ⟨H.trans (G a), fun v hv y hy => ?_, fun y hy => ?_⟩
    · rw [Homeomorph.trans_apply]
      rcases Finset.mem_insert.1 hv with rfl | hvT
      · rw [hH2 y fun v' hv' hy' => Set.disjoint_left.1
          (hD v (Finset.mem_insert_self v T) v' (Finset.mem_insert_of_mem hv')
            fun h => ha (h ▸ hv')) hy hy']
      · rw [hH1 v hvT y hy]
        have hmem : G v y ∈ D v :=
          apply_mem_of_forall_notMem (G v) (hG v (Finset.mem_insert_of_mem hvT)) hy
        exact haG _ fun h => Set.disjoint_left.1
          (hD v (Finset.mem_insert_of_mem hvT) a (Finset.mem_insert_self a T)
            fun h' => ha (h' ▸ hvT)) hmem h
    · rw [Homeomorph.trans_apply, hH2 y fun v hv => hy v (Finset.mem_insert_of_mem hv)]
      exact haG y (hy a (Finset.mem_insert_self a T))

/-! ### Segments from the origin -/

/-- The points of the segment from the origin to `r • w`. -/
theorem mem_segment_zero_smul {w z : ℂ} {r : ℝ} :
    z ∈ segment ℝ 0 (r • w) ↔ ∃ t ∈ Icc (0 : ℝ) 1, z = (t * r) • w := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by simp only [smul_zero, zero_add, smul_smul]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by simp only [smul_zero, zero_add, smul_smul]⟩

/-- A point of a star of unit directions within distance `r` of the origin lies on the segment
from the origin to the point at distance `r` in one of the directions. -/
theorem exists_mem_segment_of_mem_star {dirs : Finset ℂ} (hd : ∀ w ∈ dirs, ‖w‖ = 1) {z : ℂ}
    (hz : z ∈ star dirs) {r : ℝ} (hr : ‖z‖ ≤ r) : ∃ w ∈ dirs, z ∈ segment ℝ 0 (r • w) := by
  obtain ⟨w, hw, t, ht, rfl⟩ := hz
  refine ⟨w, hw, mem_segment_zero_smul.2 ?_⟩
  rw [norm_mul, hd w hw, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at hr
  rcases eq_or_lt_of_le (ht.trans hr) with h0 | h0
  · have ht0 : t = 0 := le_antisymm (h0 ▸ hr) ht
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [ht0]⟩
  · refine ⟨t / r, ⟨div_nonneg ht h0.le, (div_le_one h0).2 hr⟩, ?_⟩
    rw [div_mul_cancel₀ _ h0.ne', Complex.real_smul]

/-- The segment from the origin to the point at distance `r` in a direction of a star lies in
the star. -/
theorem segment_zero_smul_subset_star {dirs : Finset ℂ} {w : ℂ} (hw : w ∈ dirs) {r : ℝ}
    (hr : 0 ≤ r) : segment ℝ 0 (r • w) ⊆ star dirs := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := mem_segment_zero_smul.1 hz
  exact ⟨w, hw, t * r, mul_nonneg ht.1 hr, Complex.real_smul⟩

/-- The norm of a point of the segment from the origin to `r • w`, for a unit vector `w` and
`0 ≤ r`, is at most `r`. -/
theorem norm_le_of_mem_segment {w : ℂ} (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 ≤ r) {z : ℂ}
    (hz : z ∈ segment ℝ 0 (r • w)) : ‖z‖ ≤ r := by
  obtain ⟨t, ht, rfl⟩ := mem_segment_zero_smul.1 hz
  rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 hr)]
  exact mul_le_of_le_one_left hr ht.2

/-- A point of the segment from the origin to `2 • w`, for a unit vector `w`, lies on the segment
from the origin to `(1 / 2) • w` if its norm is at most `1 / 2`, and on the segment from
`(1 / 2) • w` to `2 • w` if its norm is at least `1 / 2`. -/
theorem mem_segment_half_or {w : ℂ} (hw : ‖w‖ = 1) {z : ℂ}
    (hz : z ∈ segment ℝ 0 ((2 : ℝ) • w)) :
    (‖z‖ ≤ 1 / 2 → z ∈ segment ℝ 0 ((1 / 2 : ℝ) • w)) ∧
      (1 / 2 ≤ ‖z‖ → z ∈ segment ℝ ((1 / 2 : ℝ) • w) ((2 : ℝ) • w)) := by
  obtain ⟨t, ht, rfl⟩ := mem_segment_zero_smul.1 hz
  have hnorm : ‖(t * 2) • w‖ = 2 * t := by
    rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [ht.1]), mul_comm]
  rw [hnorm]
  constructor
  · intro h
    refine mem_segment_zero_smul.2 ⟨4 * t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
    congr 1
    ring
  · intro h
    rw [segment_eq_image]
    refine ⟨(4 * t - 1) / 3, ⟨div_nonneg (by linarith) (by norm_num), ?_⟩, ?_⟩
    · rw [div_le_one (by norm_num)]
      linarith [ht.2]
    · simp only [smul_smul, ← add_smul]
      congr 1
      ring

/-! ### The small motion -/

/-- **Small motions of a diagram with a chart system.**  Let `L` be a subset of a compact
Hausdorff space with a chart system: finitely many vertices `v ∈ 𝒱`, each with a coordinate
`c v` on an open set `Ω v` in which `L` is the star of the unit directions `dirs v`, the sets
`Ω v` pairwise disjoint, inside `W` at a marked vertex and without other marked points; edges
`Z j`, arcs between vertices whose union is `L`, each leaving its two end vertices along arms
of their stars; and line charts `φ j` of `L` whose closed unit discs, the edge discs, are
pairwise disjoint, contain the part of the edge outside the vertex discs of radius `2` and the
part of its two arms beyond the radius `1 / 2`, and whose diameters end in vertex discs of radius
`1 / 2`.  Suppose that every vertex admits vertex moves (`hmove`) and that the coordinates at
unmarked vertices are planar charts in which `L` is the real axis (`hline`).  Then every
homeomorphism `σ` which fixes the marked points and is close to the identity moves `L` to
`σ '' L` by one homeomorphism fixing the marked points and supported in a compact subset of `W`,
followed by finitely many crosscut moves. -/
theorem exists_chain_isCrosscutMove_of_chartSystem [T2Space S] [CompactSpace S] {L W : Set S}
    (𝒱 : Finset S) (Ω : S → Set S) (c : S → S → ℂ) (dirs : S → Finset ℂ) {k : ℕ}
    (x : Fin k → Bool → S) (u : Fin k → Bool → ℂ) (Z : Fin k → Set S)
    (φ : Fin k → OpenPartialHomeomorph S ℂ)
    (hΩ : ∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, v ≠ v' → Disjoint (Ω v) (Ω v'))
    (hv : ∀ v ∈ 𝒱, v ∈ Ω v ∧ c v v = 0 ∧ Ω v ∩ M ⊆ {v} ∧ (v ∈ M → Ω v ⊆ W) ∧
      (∀ w ∈ dirs v, ‖w‖ = 1) ∧ L ∩ Ω v = Ω v ∩ c v ⁻¹' star (dirs v))
    (htop : ∀ v ∈ 𝒱, IsOpen (Ω v) ∧ ContinuousOn (c v) (Ω v) ∧
      IsCompact (Ω v ∩ c v ⁻¹' closedBall 0 2))
    (hmove : ∀ v ∈ 𝒱, ∀ O : ℂ → Set S, (∀ w ∈ dirs v, IsOpen (O w)) →
      (∀ w ∈ dirs v, Ω v ∩ c v ⁻¹' segment ℝ 0 ((2 : ℝ) • w) ⊆ O w) →
      ∃ V ∈ 𝓝ˢ (diagonal S), ∀ σ : S ≃ₜ S, (∀ y, (y, σ y) ∈ V) → (v ∈ M → σ v = v) →
        ∃ G : S ≃ₜ S, (∀ y, y ∉ Ω v ∩ c v ⁻¹' closedBall 0 2 → G y = y) ∧ G v = σ v ∧
          (∀ w ∈ dirs v, σ '' (Ω v ∩ c v ⁻¹' segment ℝ 0 ((1 / 2 : ℝ) • w)) ⊆
              G '' (Ω v ∩ c v ⁻¹' segment ℝ 0 ((2 : ℝ) • w)) ∧
            G '' (Ω v ∩ c v ⁻¹' segment ℝ 0 ((2 : ℝ) • w)) ⊆ O w) ∧
          G '' (L ∩ (Ω v ∩ c v ⁻¹' closedBall 0 2)) ∩
            σ '' (Ω v ∩ c v ⁻¹' closedBall 0 (1 / 2)) ⊆ σ '' L)
    (hline : ∀ v ∈ 𝒱, v ∉ M → dirs v = {1, -1} ∧ ∃ e : OpenPartialHomeomorph S ℂ,
      e.source = Ω v ∧ (∀ y ∈ Ω v, e y = c v y) ∧ closedBall 0 3 ⊆ e.target)
    (hZ : ⋃ j, Z j = L)
    (hxy : ∀ j, x j false ∈ 𝒱 ∧ x j true ∈ 𝒱 ∧ Jordan.IsArc (Z j) (x j false) (x j true))
    (hu : ∀ j b, u j b ∈ dirs (x j b) ∧
      Ω (x j b) ∩ c (x j b) ⁻¹' segment ℝ 0 ((2 : ℝ) • u j b) ⊆ Z j)
    (hZD : ∀ j, ∀ v ∈ 𝒱, Z j ∩ (Ω v ∩ c v ⁻¹' closedBall 0 2) ⊆
      {y | ∃ b, x j b = v ∧ c v y ∈ segment ℝ 0 ((2 : ℝ) • u j b)})
    (hφ : ∀ j, closedBall 0 1 ⊆ (φ j).target ∧ (φ j).source ∩ M = ∅ ∧
      φ j '' (L ∩ (φ j).source) = {z | z.im = 0} ∩ (φ j).target ∧
      (φ j).symm '' (closedBall 0 1 ∩ {z | z.im = 0}) ⊆ Z j ∧
      (∀ v ∈ 𝒱, v ∉ (φ j).symm '' closedBall 0 1) ∧
      (∀ s ∈ ({1, -1} : Set ℂ), ∃ v ∈ 𝒱, (φ j).symm s ∈ Ω v ∧
        ‖c v ((φ j).symm s)‖ < 1 / 2) ∧
      (∀ b, Ω (x j b) ∩ c (x j b) ⁻¹' segment ℝ ((1 / 2 : ℝ) • u j b) ((2 : ℝ) • u j b) ⊆
        (φ j).symm '' ball 0 1) ∧
      Z j \ ⋃ v ∈ 𝒱, Ω v ∩ c v ⁻¹' ball 0 2 ⊆ (φ j).symm '' ball 0 1)
    (hdisj : ∀ j j', j ≠ j' → Disjoint ((φ j).symm '' closedBall 0 1)
      ((φ j').symm '' closedBall 0 1)) :
    ∃ V ∈ 𝓝ˢ (diagonal S), ∀ σ : S ≃ₜ S, (∀ x ∈ M, σ x = x) → (∀ x, (x, σ x) ∈ V) →
      ∃ (G : S ≃ₜ S) (n : ℕ) (Λ : ℕ → Set S), (∀ x ∈ M, G x = x) ∧
        (∃ A : Set S, IsCompact A ∧ A ⊆ W ∧ ∀ x, x ∉ A → G x = x) ∧
        Λ 0 = G '' L ∧ Λ n = σ '' L ∧
        ∀ i < n, ∃ B C, IsCrosscutMove M B C (Λ i) (Λ (i + 1)) := by
  classical
  have : Nonempty (S ≃ₜ S) := ⟨Homeomorph.refl S⟩
  -- the vertex discs
  have hDc : ∀ v ∈ 𝒱, IsClosed (Ω v ∩ c v ⁻¹' closedBall 0 2) := fun v hv' =>
    (htop v hv').2.2.isClosed
  have hopen : ∀ v ∈ 𝒱, ∀ r : ℝ, IsOpen (Ω v ∩ c v ⁻¹' ball 0 r) := fun v hv' r =>
    (htop v hv').2.1.isOpen_inter_preimage (htop v hv').1 isOpen_ball
  have hDD : ∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, v ≠ v' → Disjoint (Ω v ∩ c v ⁻¹' closedBall 0 2)
      (Ω v' ∩ c v' ⁻¹' closedBall 0 2) := fun v hv₁ v' hv₂ hne =>
    (hΩ v hv₁ v' hv₂ hne).mono inter_subset_left inter_subset_left
  have hclosed : ∀ v ∈ 𝒱, ∀ T : Set ℂ, IsClosed T → T ⊆ closedBall 0 2 →
      IsClosed (Ω v ∩ c v ⁻¹' T) := by
    intro v hv' T hT hT2
    have h1 : Ω v ∩ c v ⁻¹' T = (Ω v ∩ c v ⁻¹' closedBall 0 2) ∩ c v ⁻¹' T := by
      ext y
      exact ⟨fun h => ⟨⟨h.1, hT2 h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [h1]
    exact ((htop v hv').2.1.mono inter_subset_left).preimage_isClosed_of_isClosed (hDc v hv') hT
  have hseg : ∀ (w : ℂ) (r : ℝ), IsClosed (segment ℝ (0 : ℂ) (r • w)) := fun w r => by
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  have hnorm : ∀ v ∈ 𝒱, ∀ w ∈ dirs v, ‖w‖ = 1 := fun v hv' => (hv v hv').2.2.2.2.1
  have hseg2 : ∀ v ∈ 𝒱, ∀ w ∈ dirs v, segment ℝ (0 : ℂ) ((2 : ℝ) • w) ⊆ closedBall 0 2 :=
    fun v hv' w hw z hz =>
      mem_closedBall_zero_iff.2 (norm_le_of_mem_segment (hnorm v hv' w hw) zero_le_two hz)
  have hR'o : ∀ j, IsOpen ((φ j).symm '' ball 0 1) := fun j =>
    (φ j).isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans (hφ j).1)
  -- the open sets into which the arms must be moved
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : S → ℂ → Set S, Θ = fun v w => (Ω v ∩ c v ⁻¹' ball 0 (1 / 2)) ∪
      ⋂ (j : Fin k) (b : Bool) (_ : x j b = v ∧ u j b = w), (φ j).symm '' ball 0 1 := ⟨_, rfl⟩
  have hΘo : ∀ v ∈ 𝒱, ∀ w, IsOpen (Θ v w) := fun v hv' w => by
    rw [hΘ]
    exact (hopen v hv' _).union (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun b =>
      isOpen_iInter_of_finite fun _ => hR'o j)
  have hFΘ : ∀ v ∈ 𝒱, ∀ w ∈ dirs v, Ω v ∩ c v ⁻¹' segment ℝ 0 ((2 : ℝ) • w) ⊆ Θ v w := by
    intro v hv' w hw y hy
    rw [hΘ]
    by_cases hlt : ‖c v y‖ < 1 / 2
    · exact Or.inl ⟨hy.1, mem_ball_zero_iff.2 hlt⟩
    · refine Or.inr (mem_iInter.2 fun j => mem_iInter.2 fun b => mem_iInter.2 fun hjb => ?_)
      obtain ⟨rfl, rfl⟩ := hjb
      exact (hφ j).2.2.2.2.2.2.1 b
        ⟨hy.1, (mem_segment_half_or (hnorm _ hv' _ hw) hy.2).2 (not_lt.1 hlt)⟩
  -- the neighbourhoods of the arms
  have hO : ∀ v ∈ 𝒱, ∀ w ∈ dirs v, ∃ O : Set S, IsOpen O ∧
      Ω v ∩ c v ⁻¹' segment ℝ 0 ((2 : ℝ) • w) ⊆ O ∧ closure O ⊆ Θ v w := fun v hv' w hw =>
    normal_exists_closure_subset (hclosed v hv' _ (hseg w 2) (hseg2 v hv' w hw)) (hΘo v hv' w)
      (hFΘ v hv' w hw)
  choose! O hOo hFO hOΘ using hO
  -- the neighbourhoods of the diagonal of the vertex moves
  have hV := fun v (hv' : v ∈ 𝒱) => hmove v hv' (O v) (hOo v hv') (hFO v hv')
  choose! Vv hVv hVG using hV
  -- the middle parts of the edges
  obtain ⟨K, hK⟩ : ∃ K : Fin k → Set S,
      K = fun j => Z j \ ⋃ v ∈ 𝒱, Ω v ∩ c v ⁻¹' ball 0 2 := ⟨_, rfl⟩
  have hKc : ∀ j, IsClosed (K j) := fun j => by
    rw [hK]
    exact (hxy j).2.2.isClosed.sdiff (isOpen_biUnion fun v hv' => hopen v hv' 2)
  have hKR : ∀ j, K j ⊆ (φ j).symm '' ball 0 1 := fun j => by
    rw [hK]
    exact (hφ j).2.2.2.2.2.2.2
  refine ⟨(⋂ v ∈ 𝒱, Vv v) ∩
      (⋂ v ∈ 𝒱, {p : S × S | p.1 ∈ Ω v ∩ c v ⁻¹' closedBall 0 (1 / 2) →
        p.2 ∈ Ω v ∩ c v ⁻¹' ball 0 2}) ∩
      (⋂ v ∈ 𝒱, ⋂ w ∈ dirs v, {p : S × S | p.2 ∈ closure (O v w) → p.1 ∈ Θ v w}) ∩
      ⋂ j, {p : S × S | p.2 ∈ K j → p.1 ∈ (φ j).symm '' ball 0 1}, ?_, ?_⟩
  · refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem ?_ ?_) ?_) ?_
    · exact (Filter.biInter_finset_mem 𝒱).2 fun v hv' => hVv v hv'
    · exact (Filter.biInter_finset_mem 𝒱).2 fun v hv' => mem_nhdsSet_diagonal_of_subset
        (hclosed v hv' _ isClosed_closedBall (closedBall_subset_closedBall (by norm_num)))
        (hopen v hv' 2) fun y hy =>
          ⟨hy.1, mem_ball_zero_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hy.2)
            (by norm_num))⟩
    · exact (Filter.biInter_finset_mem 𝒱).2 fun v hv' =>
        (Filter.biInter_finset_mem (dirs v)).2 fun w hw =>
          mem_nhdsSet_diagonal_of_subset' isClosed_closure (hΘo v hv' w) (hOΘ v hv' w hw)
    · exact Filter.iInter_mem.2 fun j => mem_nhdsSet_diagonal_of_subset' (hKc j) (hR'o j) (hKR j)
  intro σ hσM hσV
  have hσ1 : ∀ v ∈ 𝒱, ∀ y, (y, σ y) ∈ Vv v := fun v hv' y =>
    mem_iInter₂.1 (hσV y).1.1.1 v hv'
  have hσ2 : ∀ v ∈ 𝒱, ∀ y ∈ Ω v ∩ c v ⁻¹' closedBall 0 (1 / 2),
      σ y ∈ Ω v ∩ c v ⁻¹' ball 0 2 := fun v hv' y hy =>
    mem_iInter₂.1 (hσV y).1.1.2 v hv' hy
  have hσ3 : ∀ v ∈ 𝒱, ∀ w ∈ dirs v, ∀ y, σ y ∈ closure (O v w) → y ∈ Θ v w :=
    fun v hv' w hw y hy => mem_iInter₂.1 (mem_iInter₂.1 (hσV y).1.2 v hv') w hw hy
  have hσ4 : ∀ j y, σ y ∈ K j → y ∈ (φ j).symm '' ball 0 1 := fun j y hy =>
    mem_iInter.1 (hσV y).2 j hy
  -- the vertex moves
  have hG := fun v (hv' : v ∈ 𝒱) => hVG v hv' σ (hσ1 v hv') fun hvM => hσM v hvM
  choose! G hG1 hG2 hG3 hG5 using hG
  have hGmem : ∀ v ∈ 𝒱, ∀ y ∈ Ω v ∩ c v ⁻¹' closedBall 0 2,
      G v y ∈ Ω v ∩ c v ⁻¹' closedBall 0 2 := fun v hv' y hy =>
    apply_mem_of_forall_notMem (G v) (hG1 v hv') hy
  -- the product of all vertex moves
  obtain ⟨G₁, hG₁a, hG₁b⟩ := exists_homeomorph_of_disjoint_supports 𝒱
    (fun v => Ω v ∩ c v ⁻¹' closedBall 0 2) G hDD hG1
  have hG₁mem : ∀ v ∈ 𝒱, ∀ y, G₁ y ∈ Ω v ∩ c v ⁻¹' closedBall 0 2 →
      y ∈ Ω v ∩ c v ⁻¹' closedBall 0 2 := by
    intro v hv' y hy
    by_contra hyD
    by_cases h : ∃ v' ∈ 𝒱, y ∈ Ω v' ∩ c v' ⁻¹' closedBall 0 2
    · obtain ⟨v', hv'', hy'⟩ := h
      have hne : v' ≠ v := fun h' => hyD (h' ▸ hy')
      rw [hG₁a v' hv'' y hy'] at hy
      exact Set.disjoint_left.1 (hDD v' hv'' v hv' hne) (hGmem v' hv'' y hy') hy
    · rw [hG₁b y fun v' hv'' hy' => h ⟨v', hv'', hy'⟩] at hy
      exact hyD hy
  -- the homeomorphism `σ⁻¹ ∘ G₁`
  obtain ⟨τ, hτ⟩ : ∃ τ : S ≃ₜ S, τ = G₁.trans σ.symm := ⟨_, rfl⟩
  have hτσ : ∀ y, σ (τ y) = G₁ y := fun y => by
    rw [hτ, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  have hτeq : ∀ y p, G₁ y = σ p → τ y = p := fun y p h => by
    rw [hτ, Homeomorph.trans_apply, h, Homeomorph.symm_apply_apply]
  have h0D : ∀ v ∈ 𝒱, v ∈ Ω v ∩ c v ⁻¹' closedBall 0 2 := fun v hv' =>
    ⟨(hv v hv').1, by rw [mem_preimage, (hv v hv').2.1]; exact mem_closedBall_self zero_le_two⟩
  have hτv : ∀ v ∈ 𝒱, τ v = v := fun v hv' =>
    hτeq v v (by rw [hG₁a v hv' v (h0D v hv'), hG2 v hv'])
  -- the open set around the vertices
  obtain ⟨U, hU⟩ : ∃ U : Set S, U = ⋃ v ∈ 𝒱, Ω v ∩ c v ⁻¹' ball 0 (1 / 2) := ⟨_, rfl⟩
  have hUo : IsOpen U := hU ▸ isOpen_biUnion fun v hv' => hopen v hv' _
  have hUmem : ∀ p, p ∈ U ↔ ∃ v ∈ 𝒱, p ∈ Ω v ∩ c v ⁻¹' ball 0 (1 / 2) := fun p => by
    rw [hU]
    simp only [mem_iUnion, exists_prop]
  -- each edge is moved into its disc and the vertex discs
  have hτZ : ∀ j, τ '' Z j ⊆ U ∪ (φ j).symm '' ball 0 1 := by
    rintro j _ ⟨y, hy, rfl⟩
    by_cases h : ∃ v ∈ 𝒱, y ∈ Ω v ∩ c v ⁻¹' closedBall 0 2
    · obtain ⟨v, hv', hyD⟩ := h
      obtain ⟨b, rfl, hb⟩ := hZD j v hv' ⟨hy, hyD⟩
      have hw := (hu j b).1
      have h1 : G₁ y ∈ closure (O (x j b) (u j b)) := by
        rw [hG₁a _ hv' y hyD]
        exact subset_closure ((hG3 _ hv' _ hw).2 (mem_image_of_mem _ ⟨hyD.1, hb⟩))
      have h2 := hσ3 _ hv' _ hw (τ y) (by rw [hτσ]; exact h1)
      rw [hΘ] at h2
      rcases h2 with h2 | h2
      · exact Or.inl ((hUmem _).2 ⟨_, hv', h2⟩)
      · exact Or.inr (mem_iInter.1 (mem_iInter.1 (mem_iInter.1 h2 j) b) ⟨rfl, rfl⟩)
    · have hyK : y ∈ K j := by
        rw [hK]
        refine ⟨hy, fun hmem => ?_⟩
        obtain ⟨v, hv', hyv⟩ := mem_iUnion₂.1 hmem
        exact h ⟨v, hv', hyv.1, ball_subset_closedBall hyv.2⟩
      refine Or.inr (hσ4 j (τ y) ?_)
      rw [hτσ, hG₁b y fun v hv' hyD => h ⟨v, hv', hyD⟩]
      exact hyK
  -- near the vertices the moved set is `L`
  have hτU : τ '' L ∩ U = L ∩ U := by
    ext p
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hpU⟩
      refine ⟨?_, hpU⟩
      obtain ⟨v, hv', hpN⟩ := (hUmem _).1 hpU
      have hpN' : τ q ∈ Ω v ∩ c v ⁻¹' closedBall 0 (1 / 2) := ⟨hpN.1, ball_subset_closedBall hpN.2⟩
      have h1 : G₁ q ∈ Ω v ∩ c v ⁻¹' ball 0 2 := by
        rw [← hτσ]
        exact hσ2 v hv' _ hpN'
      have hqD := hG₁mem v hv' q ⟨h1.1, ball_subset_closedBall h1.2⟩
      have h2 : G₁ q ∈ σ '' L := hG5 v hv'
        ⟨by rw [hG₁a v hv' q hqD]; exact mem_image_of_mem _ ⟨hq, hqD⟩,
          by rw [← hτσ]; exact mem_image_of_mem _ hpN'⟩
      obtain ⟨p', hp', hp'eq⟩ := h2
      rw [hτeq q p' hp'eq.symm]
      exact hp'
    · rintro ⟨hpL, hpU⟩
      refine ⟨?_, hpU⟩
      obtain ⟨v, hv', hpN⟩ := (hUmem _).1 hpU
      have hstar : p ∈ Ω v ∩ c v ⁻¹' star (dirs v) := (hv v hv').2.2.2.2.2 ▸ ⟨hpL, hpN.1⟩
      obtain ⟨w, hw, hsegp⟩ := exists_mem_segment_of_mem_star (hnorm v hv') hstar.2
        (le_of_lt (mem_ball_zero_iff.1 hpN.2))
      obtain ⟨q, hq, hqp⟩ := (hG3 v hv' w hw).1 (mem_image_of_mem σ ⟨hpN.1, hsegp⟩)
      have hqD : q ∈ Ω v ∩ c v ⁻¹' closedBall 0 2 := ⟨hq.1, hseg2 v hv' w hw hq.2⟩
      have hqL : q ∈ L := by
        have : q ∈ Ω v ∩ c v ⁻¹' star (dirs v) :=
          ⟨hq.1, segment_zero_smul_subset_star hw zero_le_two hq.2⟩
        rw [← (hv v hv').2.2.2.2.2] at this
        exact this.1
      exact ⟨q, hqL, hτeq q p (by rw [hG₁a v hv' q hqD, hqp])⟩
  -- the part of `L` near a vertex in an edge disc belongs to the moved edge
  have hLU : ∀ j, L ∩ U ∩ (φ j).symm '' closedBall 0 1 ⊆ τ '' Z j := by
    rintro j p ⟨⟨hpL, hpU⟩, hpR⟩
    obtain ⟨v, hv', hpN⟩ := (hUmem _).1 hpU
    have hpZ : p ∈ Z j := by
      refine (hφ j).2.2.2.1 ?_
      obtain ⟨z, hz, rfl⟩ := hpR
      refine mem_image_of_mem _ ⟨hz, ?_⟩
      have hzt := (hφ j).1 hz
      have := ((image_inter_source_eq_iff (φ j)).1 (hφ j).2.2.1 _ ((φ j).map_target hzt)).1 hpL
      rwa [(φ j).right_inv hzt] at this
    obtain ⟨b, rfl, hb⟩ := hZD j v hv'
      ⟨hpZ, hpN.1, ball_subset_closedBall (ball_subset_ball (by norm_num) hpN.2)⟩
    have hw := (hu j b).1
    have hsegp := (mem_segment_half_or (hnorm _ hv' _ hw) hb).1
      (le_of_lt (mem_ball_zero_iff.1 hpN.2))
    obtain ⟨q, hq, hqp⟩ := (hG3 _ hv' _ hw).1 (mem_image_of_mem σ ⟨hpN.1, hsegp⟩)
    have hqD : q ∈ Ω (x j b) ∩ c (x j b) ⁻¹' closedBall 0 2 := ⟨hq.1, hseg2 _ hv' _ hw hq.2⟩
    exact ⟨q, (hu j b).2 hq, hτeq q p (by rw [hG₁a _ hv' q hqD, hqp])⟩
  have hends : ∀ j, (φ j).symm (-1) ∈ U ∧ (φ j).symm 1 ∈ U := fun j => by
    have h := (hφ j).2.2.2.2.2.1
    obtain ⟨v, hv', h1, h2⟩ := h 1 (by simp)
    obtain ⟨v', hv'', h3, h4⟩ := h (-1) (by simp)
    exact ⟨(hUmem _).2 ⟨v', hv'', h3, mem_ball_zero_iff.2 h4⟩,
      (hUmem _).2 ⟨v, hv', h1, mem_ball_zero_iff.2 h2⟩⟩
  have hcov : L ⊆ U ∪ ⋃ j, (φ j).symm '' ball 0 1 := by
    intro p hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hZ ▸ hp : p ∈ ⋃ j, Z j)
    by_cases h : ∃ v ∈ 𝒱, p ∈ Ω v ∩ c v ⁻¹' closedBall 0 2
    · obtain ⟨v, hv', hpD⟩ := h
      obtain ⟨b, rfl, hb⟩ := hZD j v hv' ⟨hj, hpD⟩
      have hw := (hu j b).1
      by_cases hlt : ‖c (x j b) p‖ < 1 / 2
      · exact Or.inl ((hUmem _).2 ⟨_, hv', hpD.1, mem_ball_zero_iff.2 hlt⟩)
      · exact Or.inr (mem_iUnion.2 ⟨j, (hφ j).2.2.2.2.2.2.1 b
          ⟨hpD.1, (mem_segment_half_or (hnorm _ hv' _ hw) hb).2 (not_lt.1 hlt)⟩⟩)
    · refine Or.inr (mem_iUnion.2 ⟨j, hKR j ?_⟩)
      rw [hK]
      refine ⟨hj, fun hmem => ?_⟩
      obtain ⟨v, hv', hpv⟩ := mem_iUnion₂.1 hmem
      exact h ⟨v, hv', hpv.1, ball_subset_closedBall hpv.2⟩
  -- the chain of edge moves
  obtain ⟨Λ', hΛ'0, hΛ'k, hΛ'⟩ := exists_chain_isCrosscutMove_of_discs (M := M) τ φ Z
    (fun j => x j false) (fun j => x j true) hUo
    (fun j => ⟨(hφ j).1, (hφ j).2.1, (hφ j).2.2.1⟩) hdisj hZ (fun j => (hxy j).2.2)
    (fun j => by rw [hτv _ (hxy j).1]; exact (hφ j).2.2.2.2.1 _ (hxy j).1)
    (fun j => by rw [hτv _ (hxy j).2.1]; exact (hφ j).2.2.2.2.1 _ (hxy j).2.1)
    hτZ hτU hLU hends hcov
  obtain ⟨r, hr⟩ : ∃ r : Set S → Set S → Prop,
      r = fun X Y => ∃ B C, IsCrosscutMove M B C X Y := ⟨_, rfl⟩
  have hedge : Relation.ReflTransGen r (G₁ '' L) (σ '' L) := by
    have h1 : Relation.ReflTransGen r (τ '' L) L :=
      Relation.reflTransGen_iff_exists_nat.2
        ⟨k, Λ', hΛ'0, hΛ'k, fun i hi => by rw [hr]; exact hΛ' i hi⟩
    have h2 : Relation.ReflTransGen r (σ '' (τ '' L)) (σ '' L) :=
      h1.lift (σ '' ·) fun X Y hXY => by
        rw [hr] at hXY ⊢
        obtain ⟨B, C, hBC⟩ := hXY
        exact ⟨σ '' B, σ '' C, hBC.image σ hσM⟩
    have h3 : σ '' (τ '' L) = G₁ '' L := by
      rw [← image_comp]
      exact image_congr fun y _ => hτσ y
    rwa [h3] at h2
  -- the product of the moves at the marked vertices
  have hsubm : ∀ v ∈ 𝒱.filter (· ∈ M), v ∈ 𝒱 := fun v hv' => (Finset.mem_filter.1 hv').1
  obtain ⟨Gm, hGma, hGmb⟩ := exists_homeomorph_of_disjoint_supports (𝒱.filter (· ∈ M))
    (fun v => Ω v ∩ c v ⁻¹' closedBall 0 2) G
    (fun v hv₁ v' hv₂ => hDD v (hsubm v hv₁) v' (hsubm v' hv₂)) fun v hv' => hG1 v (hsubm v hv')
  -- the moves at the unmarked vertices, one after the other
  have hvert : ∀ T : Finset S, T ⊆ 𝒱.filter (· ∉ M) → ∀ H : S ≃ₜ S,
      (∀ v ∈ 𝒱.filter (· ∈ M) ∪ T, ∀ y ∈ Ω v ∩ c v ⁻¹' closedBall 0 2, H y = G v y) →
      (∀ y, (∀ v ∈ 𝒱.filter (· ∈ M) ∪ T, y ∉ Ω v ∩ c v ⁻¹' closedBall 0 2) → H y = y) →
      Relation.ReflTransGen r (Gm '' L) (H '' L) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ H hHa hHb
      rw [Finset.union_empty] at hHa hHb
      have hHG : ∀ y, H y = Gm y := by
        intro y
        by_cases h : ∃ v ∈ 𝒱.filter (· ∈ M), y ∈ Ω v ∩ c v ⁻¹' closedBall 0 2
        · obtain ⟨v, hv', hyD⟩ := h
          rw [hHa v hv' y hyD, hGma v hv' y hyD]
        · rw [hHb y fun v hv' hyD => h ⟨v, hv', hyD⟩, hGmb y fun v hv' hyD => h ⟨v, hv', hyD⟩]
      rw [image_congr fun y _ => hHG y]
    | insert a T ha ih =>
      intro hsub H hHa hHb
      have ha𝒱 : a ∈ 𝒱 := (Finset.mem_filter.1 (hsub (Finset.mem_insert_self a T))).1
      have haM : a ∉ M := (Finset.mem_filter.1 (hsub (Finset.mem_insert_self a T))).2
      have hTsub : T ⊆ 𝒱.filter (· ∉ M) := fun v hv' => hsub (Finset.mem_insert_of_mem hv')
      have hsub𝒱 : ∀ v ∈ 𝒱.filter (· ∈ M) ∪ T, v ∈ 𝒱 := fun v hv' =>
        (Finset.mem_union.1 hv').elim (hsubm v) fun h => (Finset.mem_filter.1 (hTsub h)).1
      have hane : ∀ v ∈ 𝒱.filter (· ∈ M) ∪ T, v ≠ a := fun v hv' h =>
        (Finset.mem_union.1 hv').elim (fun h' => haM (h ▸ (Finset.mem_filter.1 h').2))
          fun h' => ha (h ▸ h')
      have hins : ∀ v ∈ 𝒱.filter (· ∈ M) ∪ T, v ∈ 𝒱.filter (· ∈ M) ∪ insert a T := fun v hv' =>
        (Finset.mem_union.1 hv').elim (fun h => Finset.mem_union_left _ h)
          fun h => Finset.mem_union_right _ (Finset.mem_insert_of_mem h)
      have hains : a ∈ 𝒱.filter (· ∈ M) ∪ insert a T :=
        Finset.mem_union_right _ (Finset.mem_insert_self a T)
      have hcases : ∀ v ∈ 𝒱.filter (· ∈ M) ∪ insert a T, v = a ∨ v ∈ 𝒱.filter (· ∈ M) ∪ T :=
        fun v hv' => (Finset.mem_union.1 hv').elim (fun h => Or.inr (Finset.mem_union_left _ h))
          fun h => (Finset.mem_insert.1 h).imp id fun h' => Finset.mem_union_right _ h'
      obtain ⟨H', hH'a, hH'b⟩ := exists_homeomorph_of_disjoint_supports
        (𝒱.filter (· ∈ M) ∪ T) (fun v => Ω v ∩ c v ⁻¹' closedBall 0 2) G
        (fun v hv₁ v' hv₂ => hDD v (hsub𝒱 v hv₁) v' (hsub𝒱 v' hv₂))
        fun v hv' => hG1 v (hsub𝒱 v hv')
      have hchain := ih hTsub H' hH'a hH'b
      -- the new homeomorphism is the old one followed by the move at `a`
      have hHH' : ∀ y, H y = G a (H' y) := by
        intro y
        by_cases h1 : y ∈ Ω a ∩ c a ⁻¹' closedBall 0 2
        · rw [hHa a hains y h1, hH'b y fun v hv' hyD =>
            Set.disjoint_left.1 (hDD v (hsub𝒱 v hv') a ha𝒱 (hane v hv')) hyD h1]
        by_cases h2 : ∃ v ∈ 𝒱.filter (· ∈ M) ∪ T, y ∈ Ω v ∩ c v ⁻¹' closedBall 0 2
        · obtain ⟨v, hv', hyD⟩ := h2
          rw [hHa v (hins v hv') y hyD, hH'a v hv' y hyD]
          exact (hG1 a ha𝒱 _ fun h => Set.disjoint_left.1
            (hDD v (hsub𝒱 v hv') a ha𝒱 (hane v hv')) (hGmem v (hsub𝒱 v hv') y hyD) h).symm
        · rw [hHb y fun v hv' hyD => (hcases v hv').elim (fun h => h1 (h ▸ hyD))
            fun h => h2 ⟨v, h, hyD⟩, hH'b y fun v hv' hyD => h2 ⟨v, hv', hyD⟩, hG1 a ha𝒱 y h1]
      have himg : H '' L = G a '' (H' '' L) := by
        rw [← image_comp]
        exact image_congr fun y _ => hHH' y
      rw [himg]
      refine hchain.tail ?_
      rw [hr]
      -- the crosscut move at the vertex `a`
      obtain ⟨hdir, e, hes, hec, het⟩ := hline a ha𝒱 haM
      have hH'Ω : ∀ q ∈ Ω a, (q ∈ H' '' L ↔ q ∈ L) := by
        intro q hq
        have hqfix : ∀ q' : S, (∃ v ∈ 𝒱.filter (· ∈ M) ∪ T,
            q' ∈ Ω v ∩ c v ⁻¹' closedBall 0 2) → H' q' ∉ Ω a := by
          rintro q' ⟨v, hv', hq'D⟩ hmem
          rw [hH'a v hv' q' hq'D] at hmem
          exact Set.disjoint_left.1 (hΩ v (hsub𝒱 v hv') a ha𝒱 (hane v hv'))
            (hGmem v (hsub𝒱 v hv') q' hq'D).1 hmem
        constructor
        · rintro ⟨q', hq'L, rfl⟩
          by_cases h : ∃ v ∈ 𝒱.filter (· ∈ M) ∪ T, q' ∈ Ω v ∩ c v ⁻¹' closedBall 0 2
          · exact absurd hq (hqfix q' h)
          · rw [hH'b q' fun v hv' hyD => h ⟨v, hv', hyD⟩]
            exact hq'L
        · intro hqL
          refine ⟨q, hqL, hH'b q fun v hv' hqD => ?_⟩
          exact Set.disjoint_left.1 (hΩ v (hsub𝒱 v hv') a ha𝒱 (hane v hv')) hqD.1 hq
      refine ⟨_, _, isCrosscutMove_image_of_chart e (r := 2) (r' := 5 / 2) two_pos (by norm_num)
        ((closedBall_subset_closedBall (by norm_num)).trans het) ?_ ?_ (G a) ?_⟩
      · rw [hes]
        refine eq_empty_of_forall_notMem fun m hm => haM ?_
        have := (hv a ha𝒱).2.2.1 hm
        rw [mem_singleton_iff] at this
        exact this ▸ hm.2
      · rw [image_inter_source_eq_iff, hes]
        intro q hq
        rw [hH'Ω q hq, hec q hq]
        have h1 : q ∈ L ↔ q ∈ Ω a ∩ c a ⁻¹' star (dirs a) := by
          rw [← (hv a ha𝒱).2.2.2.2.2]
          exact ⟨fun h => ⟨h, hq⟩, fun h => h.1⟩
        rw [h1, hdir, star_pair_eq_line]
        exact ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩
      · intro y hy
        refine hG1 a ha𝒱 y fun hyD => hy ?_
        rw [e.symm_image_eq_source_inter_preimage
          ((closedBall_subset_closedBall (by norm_num)).trans het), hes]
        exact ⟨hyD.1, by rw [mem_preimage, hec y hyD.1]; exact hyD.2⟩
  have hfull : Relation.ReflTransGen r (Gm '' L) (G₁ '' L) := by
    have hall : ∀ v, v ∈ 𝒱.filter (· ∈ M) ∪ 𝒱.filter (· ∉ M) ↔ v ∈ 𝒱 := fun v => by
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun h => h.elim (fun h' => h'.1) fun h' => h'.1,
        fun h => (em (v ∈ M)).elim (fun h' => Or.inl ⟨h, h'⟩) fun h' => Or.inr ⟨h, h'⟩⟩
    exact hvert (𝒱.filter (· ∉ M)) subset_rfl G₁ (fun v hv' => hG₁a v ((hall v).1 hv'))
      fun y hy => hG₁b y fun v hv' => hy v ((hall v).2 hv')
  obtain ⟨n, Λ, hΛ0, hΛn, hΛ⟩ := Relation.reflTransGen_iff_exists_nat.1 (hfull.trans hedge)
  refine ⟨Gm, n, Λ, ?_, ⟨⋃ v ∈ 𝒱.filter (· ∈ M), Ω v ∩ c v ⁻¹' closedBall 0 2, ?_, ?_, ?_⟩,
    hΛ0, hΛn, fun i hi => ?_⟩
  · intro m hm
    by_cases h : ∃ v ∈ 𝒱.filter (· ∈ M), m ∈ Ω v ∩ c v ⁻¹' closedBall 0 2
    · obtain ⟨v, hv', hmD⟩ := h
      have hmv : m = v := (hv v (hsubm v hv')).2.2.1 ⟨hmD.1, hm⟩
      subst hmv
      rw [hGma m hv' m hmD, hG2 m (hsubm m hv'), hσM m hm]
    · exact hGmb m fun v hv' hmD => h ⟨v, hv', hmD⟩
  · exact (𝒱.filter (· ∈ M)).isCompact_biUnion fun v hv' => (htop v (hsubm v hv')).2.2
  · exact iUnion₂_subset fun v hv' =>
      inter_subset_left.trans ((hv v (hsubm v hv')).2.2.2.1 (Finset.mem_filter.1 hv').2)
  · intro y hy
    exact hGmb y fun v hv' hyD => hy (mem_iUnion₂.2 ⟨v, hv', hyD⟩)
  · have := hΛ i hi
    rwa [hr] at this

/-- **Small motions of a set with a chart system.**  Given a chart system of the subset `L` of a
compact Hausdorff space (`hsys`), every homeomorphism `σ` which fixes the marked points and is
close to the identity moves `L` to `σ '' L` by one homeomorphism fixing the marked points and
supported in a compact subset of `W`, followed by finitely many crosscut moves. -/
theorem exists_nhdsSet_forall_chain_isCrosscutMove_of [T2Space S] [CompactSpace S] {L W : Set S}
    (hsys : ∃ (𝒱 : Finset S) (Ω : S → Set S) (c : S → S → ℂ) (dirs : S → Finset ℂ) (k : ℕ)
      (x : Fin k → Bool → S) (u : Fin k → Bool → ℂ) (Z : Fin k → Set S)
      (φ : Fin k → OpenPartialHomeomorph S ℂ),
      (∀ v ∈ 𝒱, v ∈ L) ∧ (∀ m ∈ L ∩ M, m ∈ 𝒱) ∧
      (∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, v ≠ v' → Disjoint (Ω v) (Ω v')) ∧
      (∀ v ∈ 𝒱, v ∈ Ω v ∧ c v v = 0 ∧ Ω v ∩ M ⊆ {v} ∧ (v ∈ M → Ω v ⊆ W) ∧
        (∀ w ∈ dirs v, ‖w‖ = 1) ∧ (v ∉ M → dirs v = {1, -1}) ∧
        L ∩ Ω v = Ω v ∩ c v ⁻¹' star (dirs v) ∧
        ((∃ e : OpenPartialHomeomorph S ℂ, e.source = Ω v ∧ (∀ y ∈ Ω v, e y = c v y) ∧
            closedBall 0 3 ⊆ e.target) ∨
          (v ∈ M ∧ (∀ w ∈ dirs v, 0 < w.im) ∧ ∃ e : OpenPartialHomeomorph S halfPlane,
            e.source = Ω v ∧ (∀ y ∈ Ω v, (e y : ℂ) = c v y) ∧
            {z : halfPlane | ‖(z : ℂ)‖ ≤ 3} ⊆ e.target))) ∧
      ⋃ j, Z j = L ∧
      (∀ j, x j false ∈ 𝒱 ∧ x j true ∈ 𝒱 ∧ Jordan.IsArc (Z j) (x j false) (x j true)) ∧
      (∀ j b, u j b ∈ dirs (x j b) ∧
        Ω (x j b) ∩ c (x j b) ⁻¹' segment ℝ 0 ((2 : ℝ) • u j b) ⊆ Z j) ∧
      (∀ j, ∀ v ∈ 𝒱, Z j ∩ (Ω v ∩ c v ⁻¹' closedBall 0 2) ⊆
        {y | ∃ b, x j b = v ∧ c v y ∈ segment ℝ 0 ((2 : ℝ) • u j b)}) ∧
      (∀ j, closedBall 0 1 ⊆ (φ j).target ∧ (φ j).source ∩ M = ∅ ∧
        φ j '' (L ∩ (φ j).source) = {z | z.im = 0} ∩ (φ j).target ∧
        (φ j).symm '' (closedBall 0 1 ∩ {z | z.im = 0}) ⊆ Z j ∧
        (∀ v ∈ 𝒱, v ∉ (φ j).symm '' closedBall 0 1) ∧
        (∀ s ∈ ({1, -1} : Set ℂ), ∃ v ∈ 𝒱, (φ j).symm s ∈ Ω v ∧
          ‖c v ((φ j).symm s)‖ < 1 / 2) ∧
        (∀ b, Ω (x j b) ∩ c (x j b) ⁻¹' segment ℝ ((1 / 2 : ℝ) • u j b) ((2 : ℝ) • u j b) ⊆
          (φ j).symm '' ball 0 1) ∧
        Z j \ ⋃ v ∈ 𝒱, Ω v ∩ c v ⁻¹' ball 0 2 ⊆ (φ j).symm '' ball 0 1) ∧
      ∀ j j', j ≠ j' → Disjoint ((φ j).symm '' closedBall 0 1)
        ((φ j').symm '' closedBall 0 1)) :
    ∃ V ∈ 𝓝ˢ (diagonal S), ∀ σ : S ≃ₜ S, (∀ x ∈ M, σ x = x) → (∀ x, (x, σ x) ∈ V) →
      ∃ (G : S ≃ₜ S) (n : ℕ) (Λ : ℕ → Set S), (∀ x ∈ M, G x = x) ∧
        (∃ A : Set S, IsCompact A ∧ A ⊆ W ∧ ∀ x, x ∉ A → G x = x) ∧
        Λ 0 = G '' L ∧ Λ n = σ '' L ∧
        ∀ i < n, ∃ B C, IsCrosscutMove M B C (Λ i) (Λ (i + 1)) := by
  obtain ⟨𝒱, Ω, c, dirs, k, x, u, Z, φ, -, -, hΩ, hv, hZ, hxy, hu, hZD, hφ, hdisj⟩ := hsys
  refine exists_chain_isCrosscutMove_of_chartSystem 𝒱 Ω c dirs x u Z φ hΩ
    (fun v hv' => ⟨(hv v hv').1, (hv v hv').2.1, (hv v hv').2.2.1, (hv v hv').2.2.2.1,
      (hv v hv').2.2.2.2.1, (hv v hv').2.2.2.2.2.2.1⟩) ?_ ?_ ?_ hZ hxy hu hZD hφ hdisj
  · -- the topology of a vertex disc
    intro v hv'
    rcases (hv v hv').2.2.2.2.2.2.2 with ⟨e, hes, hec, het⟩ | ⟨-, -, e, hes, hec, het⟩
    · refine ⟨hes ▸ e.open_source, ?_, ?_⟩
      · exact (e.continuousOn.congr fun y hy => (hec y (hes ▸ hy)).symm).mono hes.ge
      · have h2 : closedBall (0 : ℂ) 2 ⊆ e.target :=
          (closedBall_subset_closedBall (by norm_num)).trans het
        have hset : Ω v ∩ c v ⁻¹' closedBall 0 2 = e.symm '' closedBall 0 2 := by
          rw [e.symm_image_eq_source_inter_preimage h2, hes]
          ext y
          exact ⟨fun h => ⟨h.1, by rw [mem_preimage, hec y h.1]; exact h.2⟩,
            fun h => ⟨h.1, by rw [mem_preimage, ← hec y h.1]; exact h.2⟩⟩
        rw [hset]
        exact (isCompact_closedBall 0 2).image_of_continuousOn (e.continuousOn_symm.mono h2)
    · refine ⟨hes ▸ e.open_source, ?_, ?_⟩
      · exact ((continuous_subtype_val.comp_continuousOn e.continuousOn).congr
          fun y hy => (hec y (hes ▸ hy)).symm).mono hes.ge
      · have h2 : {z : halfPlane | ‖(z : ℂ)‖ ≤ 2} ⊆ e.target := fun z hz =>
          het (le_trans (show ‖(z : ℂ)‖ ≤ 2 from hz) (by norm_num))
        have hset : Ω v ∩ c v ⁻¹' closedBall 0 2 = e.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 2} := by
          rw [e.symm_image_eq_source_inter_preimage h2, hes]
          ext y
          simp only [mem_inter_iff, mem_preimage, mem_closedBall_zero_iff, mem_ofPred_eq]
          exact ⟨fun h => ⟨h.1, by rw [hec y h.1]; exact h.2⟩,
            fun h => ⟨h.1, by rw [← hec y h.1]; exact h.2⟩⟩
        rw [hset]
        have hcomp : IsCompact {z : halfPlane | ‖(z : ℂ)‖ ≤ 2} := by
          have hcl : IsClosed halfPlane := isClosed_le continuous_const Complex.continuous_im
          have : {z : halfPlane | ‖(z : ℂ)‖ ≤ 2} = Subtype.val ⁻¹' closedBall (0 : ℂ) 2 := by
            ext z
            simp only [mem_preimage, mem_closedBall_zero_iff, mem_ofPred_eq]
          rw [this]
          exact hcl.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall 0 2)
        exact hcomp.image_of_continuousOn (e.continuousOn_symm.mono h2)
  · -- the vertex moves
    intro v hv' O hO hO'
    rcases (hv v hv').2.2.2.2.2.2.2 with ⟨e, hes, hec, het⟩ | ⟨hvM, hpos, e, hes, hec, het⟩
    · obtain ⟨V, hV, hVσ⟩ := exists_nhdsSet_forall_homeomorph_of_planar e hes hec (hv v hv').1
        (hv v hv').2.1 het (hv v hv').2.2.2.2.1 (hv v hv').2.2.2.2.2.2.1 hO hO'
      exact ⟨V, hV, fun σ hσ _ => hVσ σ hσ⟩
    · obtain ⟨V, hV, hVσ⟩ := exists_nhdsSet_forall_homeomorph_of_halfPlanar e hes hec
        (hv v hv').1 (hv v hv').2.1 het (hv v hv').2.2.2.2.1 hpos (hv v hv').2.2.2.2.2.2.1 hO hO'
      exact ⟨V, hV, fun σ hσ hσv => hVσ σ hσ (hσv hvM)⟩
  · -- the unmarked vertices
    intro v hv' hvM
    refine ⟨(hv v hv').2.2.2.2.2.1 hvM, ?_⟩
    rcases (hv v hv').2.2.2.2.2.2.2 with h | ⟨hvM', -⟩
    · exact h
    · exact absurd hvM' hvM

/-- **Small motions of a simple diagram.**  Let `L` be a simple diagram on a compact Hausdorff
space with finitely many marked points, and `W` an open set that contains the marked points.
Then every homeomorphism `σ` which fixes the marked points and whose graph lies in a suitable
neighbourhood of the diagonal moves `L` to `σ '' L` by one homeomorphism fixing the marked points
and supported in a compact subset of `W`, followed by finitely many crosscut moves. -/
theorem exists_nhdsSet_forall_chain_isCrosscutMove [T2Space S] [CompactSpace S] (hM : M.Finite)
    {L : Set S} (hL : IsSimpleDiagram M L) {W : Set S} (hW : IsOpen W) (hMW : M ⊆ W) :
    ∃ V ∈ 𝓝ˢ (Set.diagonal S), ∀ σ : S ≃ₜ S, (∀ x ∈ M, σ x = x) → (∀ x, (x, σ x) ∈ V) →
      ∃ (G : S ≃ₜ S) (n : ℕ) (Λ : ℕ → Set S), (∀ x ∈ M, G x = x) ∧
        (∃ A : Set S, IsCompact A ∧ A ⊆ W ∧ ∀ x, x ∉ A → G x = x) ∧
        Λ 0 = G '' L ∧ Λ n = σ '' L ∧ ∀ i < n, ∃ B C, IsCrosscutMove M B C (Λ i) (Λ (i + 1)) :=
  exists_nhdsSet_forall_chain_isCrosscutMove_of (hL.exists_vertices_edges hM hW hMW)

end MarkedSurface
