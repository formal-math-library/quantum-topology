/-
Oriented Dehn surgery glues solid tori to the exterior of a link.
-/
import Canon.Lemmas.FloerTheory.PoincareTopology.Proofs.Tube
import Canon.Lemmas.Knot.ExteriorDouble
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold3.DehnSurgeryUnique
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Oriented surgery as a gluing of the exterior with solid tori

In a closed connected 3-manifold, oriented surgery along a tube is the same as taking the exterior
of the link and closed solid tori, gluing them along the boundary tori so that the meridians go to
the surgery curves, and orienting the result by the exterior.

## Main results

* `Manifold3.isOrientedDehnSurgery_iff_exists_via`: the two descriptions agree.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {L : Knot.Link (𝓡 3) Y n}
  {T : Knot.Tube L} {p q : Fin n → ℤ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oY : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation (𝓡 3) M}

/-- The result of an oriented surgery consists of the exterior of the link and of closed solid
tori, and the exterior keeps its orientation. -/
theorem IsOrientedDehnSurgery.exists_via (h : IsOrientedDehnSurgery oY T p q oM) :
    ∃ (f : Y → M) (g : Fin n → closedBall (0 : ℂ) 1 × Circle → M),
      IsDehnSurgeryVia T p q (fun x : T.exterior => f x) g ∧
        ∀ x ∉ T.closedTube, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x ∧ oY.PreservesAt oM f x := by
  obtain ⟨_, -, e, u, r, s, he, hes, ⟨oU, hUY, hUM⟩, hus, huo, hcov, hdet, hglue⟩ := h
  have hbu : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (u i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (huo i x)
  obtain ⟨K, T', hT'⟩ := SurgeryData.exists_tube he.isEmbedding hus hbu hdet hglue
  have hf : ∀ x : Y, ∃ m : M, ∀ hx : x ∈ L.complement, m = e ⟨x, hx⟩ := fun x => by
    by_cases hx : x ∈ L.complement
    · exact ⟨e ⟨x, hx⟩, fun _ => rfl⟩
    · have hx' := hx
      rw [L.mem_complement] at hx'
      push Not at hx'
      obtain ⟨i, -⟩ := hx'
      exact ⟨u i (0, 0), fun h => absurd h hx⟩
  choose f hf using hf
  refine ⟨f, fun i => T'.solidTorusMap i, ?_, fun x hx => ?_⟩
  · have h1 : (fun x : T.exterior => f x) = SurgeryData.exteriorMap T e :=
      funext fun x => hf x _
    rw [h1]
    exact SurgeryData.isDehnSurgeryVia T' hT' he.isEmbedding hus hbu hcov hdet hglue
  · have hx' : x ∈ L.complement := by
      rw [L.mem_complement]
      rintro i t rfl
      exact hx (mem_iUnion.2 ⟨i, (t, 0), ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, T.core i t⟩)
    have h1 : f ∘ (Subtype.val : L.complement → Y) = e := funext fun y => hf y y.2
    have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x := by
      refine (contMDiffAt_subtype_iff (x := ⟨x, hx'⟩)).1 ?_
      change ContMDiffAt (𝓡 3) (𝓡 3) ∞ (f ∘ Subtype.val) _
      exact h1.symm ▸ hes ⟨x, hx'⟩
    exact ⟨h2, (hUY ⟨x, hx'⟩).of_comp_right (h1 ▸ hUM ⟨x, hx'⟩) (h2.mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))⟩

/-- **Oriented surgery as a gluing.**  In a closed connected 3-manifold, an oriented manifold is the
result of surgery along a positively oriented tube exactly if it is made of the exterior of the link
and of closed solid tori, glued along the boundary tori so that the meridians go to the surgery
curves, and carries the orientation of the exterior. -/
theorem isOrientedDehnSurgery_iff_exists_via [CompactSpace Y] [ConnectedSpace Y]
    (hT : T.PreservesOrientation oY) : IsOrientedDehnSurgery oY T p q oM ↔
      ∃ (f : Y → M) (g : Fin n → closedBall (0 : ℂ) 1 × Circle → M),
        IsDehnSurgeryVia T p q (fun x : T.exterior => f x) g ∧
          ∀ x ∉ T.closedTube, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x ∧ oY.PreservesAt oM f x := by
  refine ⟨fun h => h.exists_via, fun ⟨f, g, hfg, hf⟩ => ?_⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨r, s, hdet⟩ := exists_det_eq_one_of_isCoprime hfg.isDehnSurgery.isCoprime
  obtain ⟨oN, hN⟩ := exists_isOrientedDehnSurgery oY T hT hdet
  obtain ⟨f', g', hfg', hf'⟩ := hN.exists_via
  obtain ⟨Φ, hΦ, -⟩ := hfg'.exists_homeomorph_image_union hfg ∅
  obtain ⟨c, -, hj, hg, -, hcov, -⟩ := id hfg
  have : CompactSpace T.exterior := isCompact_iff_compactSpace.1 T.isClosed_exterior.isCompact
  have : CompactSpace M := ⟨hcov ▸ (isCompact_range hj.continuous).union
    (isCompact_iUnion fun i => isCompact_range (hg i).continuous)⟩
  have := hN.1
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := hN.pathConnectedSpace
  have := Φ.t2Space
  have := Φ.symm.compactSpace
  have hA : IsOpen (T.closedTubeᶜ) := T.isClosed_closedTube.isOpen_compl
  obtain ⟨y⟩ := T.nonempty_interior_exterior
  have hy : (y : Y) ∈ T.closedTubeᶜ := T.range_interior_exterior ▸ mem_range_self y
  -- near the image of `y` the homeomorphism `Φ` is a diffeomorphism and preserves orientation
  have h1 : ∀ᶠ x in 𝓝 (y : Y), Φ (f' x) = f x := by
    filter_upwards [hA.mem_nhds hy] with x hx
    exact hΦ ⟨x, fun hx' => hx (T.closedTube_eq ▸ Or.inl hx')⟩
  have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ (f' y) :=
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      ((hf' y hy).2.isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
        (eventually_of_mem (hA.mem_nhds hy) fun x hx => (hf' x hx).1))
      ((hf y hy).2.isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
        (eventually_of_mem (hA.mem_nhds hy) fun x hx => (hf x hx).1)) h1
  have h3 : oN.PreservesAt oM Φ (f' y) :=
    (hf' y hy).2.of_comp_right ((hf y hy).2.congr_of_eventuallyEq (h1.mono fun _ h => h.symm))
      (h2.mdifferentiableAt (by simp)) ((hf' y hy).1.mdifferentiableAt (by simp))
  obtain ⟨Ψ, hyΨ, hΨ⟩ := h2
  obtain ⟨C, hC, hCc, hCΨ⟩ := exists_mem_nhds_isClosed_subset (Ψ.open_source.mem_nhds hyΨ)
  obtain ⟨D, hD, -⟩ := SmoothUniqueness.exists_diffeomorph_eqOn_homotopic Φ hCc
    fun x hx => ⟨Ψ, hCΨ hx, hΨ⟩
  exact FloerTheory.PoincareTopology.isOrientedDehnSurgery_of_diffeomorph hN D fun x =>
    Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun x _ => D.isLocalDiffeomorph x) (mem_univ (f' y))
      (h3.congr_of_eventuallyEq (eventually_of_mem hC fun x hx => (hD hx).symm)) (mem_univ x)

end Manifold3
