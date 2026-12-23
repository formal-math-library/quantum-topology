/-
The maps seen at the vertices of a tree of bubbles.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.Frames

/-!
# The vertices of a tree of bubbles in absolute coordinates

At the centre and the scale of a vertex the maps converge to its bubble off its points, on a
domain that fills its side, and the part of the plane between a vertex and the point of its
parent maps close to the value there.  So a bubble takes that value at infinity.

## Main results

* `Symplectic.GromovCompactness.IsBubbleNode.tendsto_limit_cocompact`: the value at infinity.
* `BubbleTree.eventually_mem_side`, `BubbleTree.tendsto`, `BubbleTree.hasMassAt`: the maps seen
  at a vertex.
* `BubbleTree.tendsto_limit_cocompact`: the values agree at the nodes.
-/

open Filter Topology Set Metric MeasureTheory
open scoped Manifold

noncomputable section

namespace Symplectic.GromovCompactness

/-- Two rescalings make one rescaling. -/
theorem affineMap_comp_affineMap (c c' : ℝ × ℝ) (r r' : ℝ) :
    affineMap c r ∘ affineMap c' r' = affineMap (affineMap c r c') (r * r') := by
  funext x
  simp [affineMap, smul_add, mul_smul, add_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {ħ : ℝ} {S : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X}

/-- **The value at infinity.**  A bubble tends at infinity to the value of its neck. -/
theorem IsBubbleNode.tendsto_limit_cocompact {q : X} {m : ℝ} {p : ℕ → ℝ × ℝ} {δ : ℕ → ℝ}
    {u : ℝ × ℝ → X} {B : Finset (ℝ × ℝ)} {mass : ℝ × ℝ → ℝ}
    (h : IsBubbleNode L e Ω J₀ ħ S v q m p δ u B mass) (he : IsInducing e) :
    Tendsto u (cocompact (ℝ × ℝ) ⊓ 𝓟 S) (𝓝 q) := by
  rw [he.tendsto_nhds_iff, Metric.tendsto_nhds]
  intro η hη
  obtain ⟨R, ε, hε, hneck⟩ := h.neck (η / 2) (half_pos hη)
  rw [eventually_inf_principal]
  filter_upwards [(isCompact_closedBall (0 : ℝ × ℝ) R).compl_mem_cocompact,
    B.finite_toSet.isCompact.compl_mem_cocompact] with ζ hζR hζB hζS
  have hlim : Tendsto (fun k => e (v k (affineMap (p k) (δ k) ζ))) atTop (𝓝 (e (u ζ))) := by
    have h1 := ((continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) W).continuous.tendsto _).comp
      ((h.tendsto 0).tendsto_at (show ζ ∈ ((B : Set (ℝ × ℝ))ᶜ ∩ S) from ⟨hζB, hζS⟩))
    simpa [Function.comp_def, iteratedFDerivWithin_zero_eq_comp] using h1
  have hle : dist (e (u ζ)) (e q) ≤ η / 2 := by
    refine le_of_tendsto (hlim.dist tendsto_const_nhds) ?_
    have hsmall : Tendsto (fun k => δ k * ‖ζ‖) atTop (𝓝 0) := by
      simpa using h.tendsto_scale.mul_const ‖ζ‖
    filter_upwards [hneck, hsmall.eventually_le_const hε] with k hk hkε
    have hd : dist (affineMap (p k) (δ k) ζ) (p k) = δ k * ‖ζ‖ := by
      simp [affineMap, dist_eq_norm, norm_smul, abs_of_pos (h.scale_pos k)]
    refine hk _ ((h.centre_mem k (δ k) (h.scale_pos k) ζ).2 hζS) ?_ (hd.trans_le hkε)
    rw [hd, mul_comm R]
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hζR
    exact mul_le_mul_of_nonneg_left hζR.le (h.scale_pos k).le
  exact hle.trans_lt (half_lt_self hη)

namespace BubbleTree

variable {w : ℝ × ℝ → X} {m : ℝ} (T : BubbleTree L e Ω J₀ ħ S v w m)

/-- The side at a point of a vertex is that of the child there. -/
theorem exists_mem_side_iff {i j : T.vertex} (h : T.parent i = some j) :
    ∃ ρ > 0, ∀ ζ ∈ ball (0 : ℝ × ℝ) ρ, affineMap (T.attach i) 1 ζ ∈ T.side j ↔ ζ ∈ T.side i := by
  obtain ⟨S', -, hin, hout, hρ⟩ :=
    (T.isCurveSide j).exists_side_at ((T.node_data j).1 (T.attach_mem i j h))
  obtain rfl : S' = T.side i := by
    by_cases hc : T.attach i ∈ scalingCentres (T.side j)
    · rw [hin hc, T.side_of_mem i j h hc]
    · rw [hout hc, T.side_of_notMem i j h hc]
  exact hρ

/-- The centres of a vertex seen from the point of its parent. -/
theorem affineMap_centre {i j : T.vertex} (h : T.parent i = some j) (k : ℕ) (ζ : ℝ × ℝ) :
    affineMap (T.centre i k) (T.scale i k) ζ =
      affineMap (T.centre j k) (T.scale j k)
        (affineMap (T.attach i) 1 (affineMap (T.relCentre i k) (T.relScale i k) ζ)) := by
  simp [T.centre_eq i j h k, T.scale_eq i j h k, affineMap, smul_add, mul_smul, add_assoc]

/-- The absolute centres and scales tend to zero. -/
theorem tendsto_centre_scale (i : T.vertex) :
    Tendsto (T.centre i) atTop (𝓝 0) ∧ Tendsto (T.scale i) atTop (𝓝 0) := by
  refine T.induction (P := fun i => Tendsto (T.centre i) atTop (𝓝 0) ∧
    Tendsto (T.scale i) atTop (𝓝 0)) ?_ (fun i j h hj => ⟨?_, ?_⟩) i
  · rw [T.centre_root, T.scale_root]
    exact T.tendsto_rel _
  · have := ((hj.2.smul_const (T.attach i)).const_add 0).add (hj.2.smul (T.tendsto_rel i).1)
    simp only [zero_smul, add_zero, smul_zero] at this
    simpa [funext (T.centre_eq i j h), affineMap, add_assoc] using hj.1.add this
  · simpa [funext (T.scale_eq i j h)] using hj.2.mul (T.tendsto_rel i).2

/-- **The domain of a vertex fills its side**: on each square the rescaling eventually carries
exactly the side of the vertex into `S`. -/
theorem eventually_mem_side (i : T.vertex) :
    ∀ R : ℝ, ∀ᶠ k in atTop, ∀ ζ ∈ ball (0 : ℝ × ℝ) R,
      affineMap (T.centre i k) (T.scale i k) ζ ∈ S ↔ ζ ∈ T.side i := by
  refine T.induction (P := fun i => ∀ R : ℝ, ∀ᶠ k in atTop, ∀ ζ ∈ ball (0 : ℝ × ℝ) R,
    affineMap (T.centre i k) (T.scale i k) ζ ∈ S ↔ ζ ∈ T.side i) ?_ (fun i j h hj R => ?_) i
  · refine fun R => Eventually.of_forall fun k ζ _ => ?_
    have := (T.rel_pos_and_mem T.root k).2 _ (T.rel_pos_and_mem T.root k).1 ζ
    rw [T.centre_root, T.scale_root]
    simp only [T.side_root] at this ⊢
    exact this
  obtain ⟨ρ, hρ, hside⟩ := T.exists_mem_side_iff h
  have hsmall : Tendsto (fun k => ‖T.relCentre i k‖ + T.relScale i k * R) atTop (𝓝 0) := by
    simpa using (T.tendsto_rel i).1.norm.add ((T.tendsto_rel i).2.mul_const R)
  filter_upwards [hj (‖T.attach i‖ + ρ), hsmall.eventually_lt_const hρ] with k hk hkρ ζ hζ
  obtain ⟨hr, hc⟩ := T.rel_pos_and_mem i k
  set x := affineMap (T.relCentre i k) (T.relScale i k) ζ with hx
  have hxρ : x ∈ ball (0 : ℝ × ℝ) ρ := by
    rw [mem_ball_zero_iff, hx, affineMap_apply]
    refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) hkρ
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hζ).le hr.le
  have hxR : affineMap (T.attach i) 1 x ∈ ball (0 : ℝ × ℝ) (‖T.attach i‖ + ρ) := by
    rw [mem_ball_zero_iff, affineMap_apply, one_smul]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith [mem_ball_zero_iff.1 hxρ])
  rw [T.affineMap_centre h, hk _ hxR, hside x hxρ, hx]
  exact hc _ hr ζ

/-- The bubble at a vertex, and the maps seen there. -/
theorem node_limit (i : T.vertex) :
    TendstoSmoothlyOn e (T.side i) ((T.points i : Set (ℝ × ℝ))ᶜ)
        (fun k => v k ∘ affineMap (T.centre i k) (T.scale i k)) (T.limit i) ∧
      ∀ z ∈ T.points i, HasMassAt Ω e (T.side i)
        (fun k => v k ∘ affineMap (T.centre i k) (T.scale i k)) z (T.pointMass i z) := by
  rcases h : T.parent i with _ | j
  · obtain rfl := (T.parent_eq_none i).1 h
    simp only [T.centre_root, T.scale_root]
    exact ⟨T.node_root.tendsto, T.node_root.hasMassAt⟩
  · have heq : (fun k => (v k ∘ affineMap (affineMap (T.centre j k) (T.scale j k) (T.attach i))
        (T.scale j k)) ∘ affineMap (T.relCentre i k) (T.relScale i k)) =
        fun k => v k ∘ affineMap (T.centre i k) (T.scale i k) := by
      funext k
      rw [Function.comp_assoc, affineMap_comp_affineMap, ← T.centre_eq i j h k,
        ← T.scale_eq i j h k]
    rw [← heq]
    exact ⟨(T.node i j h).tendsto, (T.node i j h).hasMassAt⟩

/-- Seen at a vertex the maps converge to its bubble off its points. -/
theorem tendsto (i : T.vertex) :
    TendstoSmoothlyOn e (T.side i) ((T.points i : Set (ℝ × ℝ))ᶜ)
      (fun k => v k ∘ affineMap (T.centre i k) (T.scale i k)) (T.limit i) :=
  (T.node_limit i).1

/-- Seen at a vertex the amount of each point concentrates there. -/
theorem hasMassAt (i : T.vertex) {z : ℝ × ℝ} (hz : z ∈ T.points i) :
    HasMassAt Ω e (T.side i) (fun k => v k ∘ affineMap (T.centre i k) (T.scale i k)) z
      (T.pointMass i z) :=
  (T.node_limit i).2 z hz

/-- **The values agree at the nodes.** -/
theorem tendsto_limit_cocompact (he : IsInducing e) {i j : T.vertex} (h : T.parent i = some j) :
    Tendsto (T.limit i) (cocompact (ℝ × ℝ) ⊓ 𝓟 (T.side i)) (𝓝 (T.limit j (T.attach i))) :=
  (T.node i j h).tendsto_limit_cocompact he

/-- The root tends at infinity to the value of the outer limit at the origin. -/
theorem tendsto_limit_cocompact_root (he : IsInducing e) :
    Tendsto (T.limit T.root) (cocompact (ℝ × ℝ) ⊓ 𝓟 (T.side T.root)) (𝓝 (w 0)) :=
  T.node_root.tendsto_limit_cocompact he

end BubbleTree

end Symplectic.GromovCompactness
