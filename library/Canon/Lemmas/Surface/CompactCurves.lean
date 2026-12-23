/-
Compact subsets of a surface which are smooth arcs near each of their points.
-/
import Canon.Lemmas.Export.Skein.CompactCurve
import Canon.Lemmas.Skein.Wall.LevelChart
import Canon.Lemmas.Surface.NormalCurveDisc
import Canon.Lemmas.Surface.SmoothCurveTopology
import Canon.Lemmas.SurfaceDiagram.Components

/-!
# Compact curves of a surface

A compact subset of a surface which is a smooth arc near each of its points is the union of finitely
many disjoint smooth simple closed curves.  A regular level set of a smooth function is an example.

## Main results

* `Surface.exists_eq_iUnion_of_isArcAt`: the curves of a compact set of arcs.
* `Surface.isArcAt_of_level`: a regular level set.
* `Surface.exists_isCurveSystem_of_pairwise_disjoint`: disjoint curves form a curve system.
* `Surface.IsCurveSystem.isArcAt`: the curves of a curve system are a set of arcs.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Skein Skein.SurfaceDiagram

noncomputable section

namespace Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **Compact curves.**  A compact set which is a smooth arc near each of its points is the union
of finitely many disjoint smooth simple closed curves. -/
theorem exists_eq_iUnion_of_isArcAt {K : Set F} (hK : IsCompact K) (h : ∀ p ∈ K, IsArcAt K p) :
    ∃ (n : ℕ) (c : Fin n → Set F), (∀ i, IsSmoothSimpleClosedCurve (c i)) ∧
      Pairwise (Disjoint on c) ∧ K = ⋃ i, c i := by
  have h' : ∀ p ∈ K, IsArcAt K p ∨ (∃ m, IsCrossingAt K p m) ∨ IsEndAt K p :=
    fun p hp => .inl (h p hp)
  have hfin := finite_components hK h'
  set f := hfin.toFinset.equivFin
  choose q hq hqc using fun i => hfin.mem_toFinset.1 (f.symm i).2
  refine ⟨_, fun i => connectedComponentIn K (q i), fun i => ?_, fun i j hij => ?_, ?_⟩
  · obtain ⟨W, hW, hWeq⟩ := exists_isOpen_connectedComponentIn_eq h' (q i)
    refine Export.isSmoothSimpleClosedCurve_of_isArcAt (hK.of_isClosed_subset
      (isClosed_connectedComponentIn hK (q i)) (connectedComponentIn_subset _ _))
      (isConnected_connectedComponentIn_iff.2 (hq i)) fun x hx => ?_
    dsimp only at hx ⊢
    rw [hWeq] at hx ⊢
    exact (isArcAt_congr hW hx.2 (K' := K) (by rw [inter_assoc, inter_self])).2 (h x hx.1)
  · rw [onFun, Set.disjoint_left]
    intro x hxi hxj
    refine hij (f.symm.injective (Subtype.ext ?_))
    rw [hqc, hqc, connectedComponentIn_eq hxi, connectedComponentIn_eq hxj]
  · refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => connectedComponentIn_subset _ _)
    have hx' : connectedComponentIn K x ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨x, hx, rfl⟩
    refine mem_iUnion.2 ⟨f ⟨_, hx'⟩, ?_⟩
    rw [← hqc, f.symm_apply_apply]
    exact mem_connectedComponentIn hx

omit [T2Space F] in
/-- A regular level set is a smooth arc near each of its points. -/
theorem isArcAt_of_level {K : Set F} {g : F → ℝ} (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ g) {p : F}
    (hp : (𝓡∂ 2).IsInteriorPoint p) (hd : mfderiv (𝓡∂ 2) 𝓘(ℝ) g p ≠ 0)
    (hK : ∀ᶠ q in 𝓝 p, q ∈ K ↔ g q = g p) : IsArcAt K p := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hsm : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ fun q => g q - g p := hg.sub contMDiff_const
  have hd' : mfderiv (𝓡∂ 2) 𝓘(ℝ) (fun q => g q - g p) p ≠ 0 := fun h0 => hd <|
    (sub_zero (mfderiv (𝓡∂ 2) 𝓘(ℝ) g p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).symm.trans <|
      ((hg.mdifferentiableAt (by simp)).hasMFDerivAt.sub
        (hasMFDerivAt_const (g p) p)).mfderiv.symm.trans h0
  obtain ⟨e, hpe, hep, heU, -, hes, hesymm, -, hez⟩ :=
    Manifold.exists_openPartialHomeomorph_levelSet hE hp hK hsm.contMDiffOn (sub_self _) hd'
  let S := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1))
  have hS : ∀ v, S v 1 = v 0 := fun v => by
    simp [S]
  refine ⟨e.transHomeomorph S.toHomeomorph, ⟨?_, ?_⟩, hpe, ?_, ?_⟩
  · exact S.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn hes
  · exact (hesymm.comp S.symm.toContinuousLinearEquiv.contDiff.contMDiff).contMDiffOn
  · show S (e p) = 0
    rw [hep, map_zero]
  · refine (image_inter_source_eq_iff _ _ _).2 fun y hy => ?_
    rw [show y ∈ K ↔ g y = g p from heU hy, ← sub_eq_zero, hez y hy]
    exact (congrArg (· = 0) (hS (e y))).symm.to_iff

/-- Disjoint smooth simple closed curves are the curves of a curve system. -/
theorem exists_isCurveSystem_of_pairwise_disjoint {n : ℕ} {c : Fin n → Set F}
    (hc : ∀ i, IsSmoothSimpleClosedCurve (c i)) (hd : Pairwise (Disjoint on c)) :
    ∃ γ : Fin n → ℝ → F, IsCurveSystem γ ∧ ∀ i, range (γ i) = c i := by
  choose γ hγ hγp hγd hγi hγint hγr using hc
  refine ⟨γ, ⟨hγ, hγp, fun i t h0 => ?_, fun i j t t' h => ?_, hγint⟩, hγr⟩
  · have h1 : (1 : ℝ) = 0 := hγd i t (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) (by rw [h0]; rfl)
    exact one_ne_zero h1
  · obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) ((hγr i).subset ⟨t, rfl⟩) ((hγr j).subset ⟨t', h.symm⟩)
    exact ⟨rfl, hγi i t t' h⟩

/-- A system of smooth closed curves is a smooth arc near each of its points. -/
theorem IsCurveSystem.isArcAt {n : ℕ} {γ : Fin n → ℝ → F} (h : IsCurveSystem γ) {p : F}
    (hp : p ∈ ⋃ i, range (γ i)) : IsArcAt (⋃ i, range (γ i)) p := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  have h1 : ⋃ j, range (γ j) = range (γ i) ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin n)), range (γ j) := by
    rw [← biUnion_singleton i fun j => range (γ j), ← biUnion_union, union_compl_self, biUnion_univ]
  rw [h1]
  refine isArcAt_union_left ((toFinite _).isClosed_biUnion fun j _ =>
    (h.isSmoothSimpleClosedCurve j).isSimpleClosedCurve.isCompact.isClosed) (fun hq => ?_)
    ((h.isSmoothSimpleClosedCurve i).isArcAt hi)
  obtain ⟨j, hj, hq⟩ := mem_iUnion₂.1 hq
  exact disjoint_left.1 (h.pairwise_disjoint_range hj) hq hi

end Surface
