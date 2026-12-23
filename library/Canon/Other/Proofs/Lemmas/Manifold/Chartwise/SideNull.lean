import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SidePi1
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc

/-!
# Circles and spheres in a side of an end surface

A circle of the lower side of an end surface which is null-homotopic below height one is
null-homotopic in that side, and if smooth spheres below height one bound smooth balls there,
those in the lower side bound smooth balls in the lower side, as the connected upper side reaches
height one.

## Main results

* `Canon.IsSideFunction.nullhomotopic_nonpos`
* `Canon.IsSideFunction.spheresBoundBalls`
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

variable {Sig : Type*} [TopologicalSpace Sig] [CompactSpace Sig] {N : Type*}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [CompactSpace N] [PreconnectedSpace N] {f : C(N, ℝ)} {e : Sig × ℝ → N}
  {H g : N → ℝ}

omit [CompactSpace Sig] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  [PreconnectedSpace N] in
/-- The lower side lies below height one. -/
theorem IsSideFunction.nonneg_subset (hl : IsLevelProduct f e) (hg : IsSideFunction f e H g) :
    {x | 0 ≤ -(g x)} ⊆ f ⁻¹' Iio 1 := fun x hx => lt_of_le_of_ne (hl.mem x).2 fun h1 => by
  have h := neg_nonneg.1 (show 0 ≤ -(g x) from hx)
  rw [hg.one x h1] at h
  exact absurd h (by norm_num)

/-- A circle in the lower side which is null-homotopic below height one is null-homotopic in the
side. -/
theorem IsSideFunction.nullhomotopic_nonpos (hl : IsLevelProduct f e) (h : IsEndSurface e H)
    (hg : IsSideFunction f e H g)
    {R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x | 0 ≤ -(g x)})}
    (hR : ((⟨inclusion (hg.nonneg_subset hl), continuous_inclusion _⟩ :
      C({x | 0 ≤ -(g x)}, f ⁻¹' Iio 1)).comp R).Nullhomotopic) : R.Nullhomotopic := by
  refine nullhomotopic_of_rim_homotopic_refl (Path.Homotopic.Quotient.eq.1 ?_)
  refine (fundamentalGroup_map_injective_iff _ _).1
    (hg.injective_nonpos hl h (hg.nonneg_subset hl) _) _ (Path.Homotopic.Quotient.eq.2 ?_)
  exact homotopic_refl_of_rim_nullhomotopic hR fun θ => rfl

/-- If smooth spheres below height one bound smooth balls there, those in the lower side bound
smooth balls in that side. -/
theorem IsSideFunction.spheresBoundBalls (hl : IsLevelProduct f e) (h : IsEndSurface e H)
    (hg : IsSideFunction f e H g) (hB : Chartwise.SpheresBoundBalls (f ⁻¹' Iio 1))
    (hne : ∃ x, f x = 1) : Chartwise.SpheresBoundBalls {x | 0 < -(g x)} := by
  intro U u hU hu hureg hsub hsphere
  have hsub' : {x | 0 < -(g x)} ⊆ {x | 0 ≤ -(g x)} := fun x hx => le_of_lt (α := ℝ) hx
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ :=
    hB U u hU hu hureg ((hsub.trans hsub').trans (hg.nonneg_subset hl)) hsphere
  refine ⟨Φ, h1, h2, h3, h4, ?_⟩
  -- the upper side is connected, misses the sphere and reaches height one
  have hP : IsConnected {x | 0 ≤ -((-g) x)} :=
    (hg.reverse.isRegularSide hl.reverse h.reverse).isConnected
  set B := Φ.symm '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  set O := Φ.symm '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hO : IsOpen O :=
    Φ.symm.isOpen_image_of_subset_source isOpen_ball (by simp [h3])
  have hB' : IsClosed B := ((isCompact_closedBall _ _).image_of_continuousOn
    (Φ.continuousOn_symm.mono (by simp [h3]))).isClosed
  have hBO : B = O ∪ Φ.symm '' sphere 0 1 := by
    rw [← image_union, ball_union_sphere]
  have hmiss : Disjoint {x | 0 ≤ -((-g) x)} B := by
    have hsplit : {x | 0 ≤ -((-g) x)} ⊆ Bᶜ := by
      refine hP.isPreconnected.subset_left_of_subset_union hB'.isOpen_compl hO
        (disjoint_compl_left.mono_right (image_mono ball_subset_closedBall)) (fun x hx => ?_) ?_
      · by_cases hxB : x ∈ B
        · rw [hBO] at hxB
          refine hxB.elim Or.inr fun hxS => absurd (hsub (h4 ▸ hxS)) ?_
          have h0 : 0 ≤ g x := by simpa using hx
          exact fun h' => absurd (show 0 < -(g x) from h') (by linarith)
        · exact .inl hxB
      · obtain ⟨x, hx⟩ := hne
        exact ⟨x, by simp [hg.one x hx], fun hxB => (ne_of_lt (show f x < 1 from h5 hxB)) hx⟩
    exact subset_compl_iff_disjoint_right.1 hsplit
  intro x hx
  by_contra hxg
  refine disjoint_left.1 hmiss ?_ hx
  simpa using hxg

end Canon
