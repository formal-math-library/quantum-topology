/-
Frames of a three-manifold which are prescribed on several balls.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BallFrame

/-!
# Frames on several balls

A frame of a three-manifold can be turned into given ones on finitely many disjoint balls if their
lengths are right. The frames are joined by a path, which changes nothing outside larger balls, nor
near their centres if the frame is the given one there.

## Main result

* `SeibergWitten.HeegaardPlug.IsPositiveFrame.exists_eq_on_balls`: the path.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Frames on several balls**: they can be prescribed if their lengths are right. -/
theorem IsPositiveFrame.exists_eq_on_balls [T2Space M]
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : IsPositiveFrame o e) {J : Type*} [Finite J]
    {φ : J → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}
    (hφ : ∀ j, IsSmoothChart (𝓡 3) (𝓡 3) (φ j)) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hR : ∀ j, (φ j).source = ball 0 R)
    (hd : Pairwise fun i j => Disjoint (φ i).target (φ j).target)
    {f : J → Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hf : ∀ j, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f j) (φ j).target)
    (hpos : ∀ j, ∀ x ∈ (φ j).target, 0 < (frameMatrix he.isFrame (f j) x).det)
    (hef : ∀ j, ∀ x ∈ (φ j).target, HasSameLengths e (f j) x) :
    ∃ Q : ℝ × M → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => Q p i j) ∧
        (∀ p, Q p * (Q p)ᵀ = 1 ∧ (Q p).det = 1) ∧ (∀ x, Q (0, x) = 1) ∧
          (∀ s x, (∀ j, x ∉ φ j '' closedBall 0 ((r + R) / 2)) → Q (s, x) = 1) ∧
            (∀ j, ∀ x ∈ φ j '' closedBall 0 r, ∀ k, f j k x = ∑ l, Q (1, x) k l • e l x) ∧
              ∀ j, (∀ᶠ x in 𝓝 (φ j 0), ∀ k, f j k x = e k x) →
                ∀ᶠ x in 𝓝 (φ j 0), ∀ s, Q (s, x) = 1 := by
  cases nonempty_fintype J
  choose Q hQ hQ1 hQ0 hQK hQf hQe using fun j =>
    he.exists_eq_on_ball (hφ j) hr hrR (hR j) (hf j) (hpos j) (hef j)
  have hK (j : J) : φ j '' closedBall 0 ((r + R) / 2) ⊆ (φ j).target :=
    image_subset_iff.2 fun x hx => (φ j).map_source (hR j ▸ closedBall_subset_ball (by linarith) hx)
  -- at each point at most one of the paths is not constant
  have h1 (p : ℝ × M) (j : J) (hp : p.2 ∈ φ j '' closedBall 0 ((r + R) / 2)) :
      1 + ∑ i, (Q i p - 1) = Q j p := by
    rw [Finset.sum_eq_single j (fun i _ hi => sub_eq_zero.2 (hQK i p.1 p.2 fun h =>
      disjoint_left.1 (hd hi) (hK i h) (hK j hp))) (by simp), add_sub_cancel]
  have h2 (p : ℝ × M) (hp : ∀ j, p.2 ∉ φ j '' closedBall 0 ((r + R) / 2)) :
      1 + ∑ i, (Q i p - 1) = 1 := by
    rw [Finset.sum_eq_zero fun i _ => sub_eq_zero.2 (hQK i p.1 p.2 (hp i)), add_zero]
  refine ⟨fun p => 1 + ∑ i, (Q i p - 1), fun i j => ?_, fun p => ?_, fun x => ?_,
    fun s x hx => h2 (s, x) hx, fun j x hx k => ?_, fun j hj => ?_⟩
  · simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply]
    exact contMDiff_const.add (contMDiff_finsetSum fun l _ => (hQ l i j).sub contMDiff_const)
  · beta_reduce
    by_cases hp : ∃ j, p.2 ∈ φ j '' closedBall 0 ((r + R) / 2)
    · obtain ⟨j, hj⟩ := hp
      rw [h1 p j hj]
      exact hQ1 j p
    · rw [h2 p (not_exists.1 hp)]
      simp
  · simp [hQ0]
  · have h3 := image_mono (f := φ j) (closedBall_subset_closedBall (x := 0)
      (show r ≤ (r + R) / 2 by linarith)) hx
    simp only [h1 (1, x) j h3]
    exact hQf j x hx k
  · have h3 : closedBall 0 r ⊆ (φ j).source := hR j ▸ closedBall_subset_ball hrR
    have h4 : φ j '' closedBall 0 ((r + R) / 2) ∈ 𝓝 (φ j 0) :=
      mem_of_superset (((φ j).isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans h3)).mem_nhds ⟨0, mem_ball_self hr, rfl⟩)
          (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
    filter_upwards [hQe j hj, h4] with x hx hxj s
    exact (h1 (s, x) j hxj).trans (hx s)

end SeibergWitten.HeegaardPlug
