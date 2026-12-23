/-
A path from a reaching curve to an edge, off the whole surface.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Sides

/-!
# Paths to the edges off the surface

A reaching curve for the family of all bad curves in a part has a path from its outer side to an
edge outside that family.  Where such a path first meets the surface, it meets a curve that leaves
the interior of the part.  Following that curve, pushed off to the side one comes from, gives a
path to an edge that misses the surface altogether.

## Main results

* `Sutured.GoodSurface.exists_path_to_edge`: the path.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Topology

noncomputable section

namespace Sutured.GoodSurface

attribute [local instance] boundaryCharts curveCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (S : DecomposingSurface γ)

/-- Pushed off along a curve that leaves the interior of a part, a point there is joined to an
edge off the surface. -/
theorem exists_edge_along_curve {σ : ℤˣ} {y w : (𝓡∂ 2).boundary S.Surface}
    (hw : w ∈ connectedComponent y) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hs0 : s ≠ 0)
    (hmem : S.tube (w.1, s) ∈ openPart γ σ) (hout : ¬ curve S y ⊆ openPart γ σ) :
    ∃ i z, γ.collar i (z, ((σ : ℤ) : ℝ)) ∉ S.carrier ∧
      JoinedIn ((signedPart γ σ \ (γ.annuli ∪ S.carrier)) ∪ {γ.collar i (z, ((σ : ℤ) : ℝ))})
        (S.tube (w.1, s)) (γ.collar i (z, ((σ : ℤ) : ℝ))) := by
  have hfib : ∀ v : (𝓡∂ 2).boundary S.Surface, S.tube (v.1, s) ∈ signedPart γ σ ↔
      curvePoint S v ∈ signedPart γ σ := by
    intro v
    obtain ⟨hp, hm, -⟩ := S.isDecomposingTube.2.2.2.2.2.1 v.1 v.2 s hs
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simpa [curvePoint] using hp
    · simpa [curvePoint] using hm
  have hfibA : ∀ v : (𝓡∂ 2).boundary S.Surface, S.tube (v.1, s) ∈ γ.annuli ↔
      curvePoint S v ∈ γ.annuli := fun v => (S.isDecomposingTube.2.2.2.2.2.1 v.1 v.2 s hs).2.2
  have : LocallyPathConnectedSpace ((𝓡∂ 2).boundary S.Surface) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  obtain ⟨_, ⟨w₁, hw₁, rfl⟩, hw₁out⟩ := not_subset.1 hout
  have hw₁' : w₁ ∈ pathComponent w := by
    rwa [pathComponent_eq_connectedComponent, ← connectedComponent_eq hw]
  set c : ℝ → (𝓡∂ 2).boundary S.Surface := fun r => hw₁'.somePath.extend r
  have hcq : Continuous fun r => curvePoint S (c r) :=
    (isEmbedding_curvePoint S).continuous.comp hw₁'.somePath.continuous_extend
  obtain ⟨L, hL, hdisj, hcov⟩ := exists_isClosed_compl_openPart (γ := γ) σ
  have hbd : ∀ v, curvePoint S v ∈ (𝓡∂ 3).boundary M := fun v => tube_mem_boundary S v 0
  obtain ⟨τ, hτ, hτL, hfirst⟩ := exists_first_hit hL hcq.continuousOn
    (show curvePoint S (c 1) ∈ L by
      simpa [c] using (hcov (hbd w₁)).resolve_left hw₁out)
  have hstart : curvePoint S (c 0) ∈ openPart γ σ := by
    simpa [c, openPart, hfib, hfibA] using hmem
  have hin : ∀ r, 0 ≤ r → r < τ → curvePoint S (c r) ∈ openPart γ σ := fun r h0 h1 =>
    (hcov (hbd _)).resolve_right (hfirst r h0 h1)
  have hτ0 : 0 < τ := hτ.1.lt_of_ne fun h => disjoint_left.1 hdisj hτL (h ▸ hstart)
  have hτpart : curvePoint S (c τ) ∈ signedPart γ σ := by
    refine (isClosed_signedPart σ).mem_of_tendsto
      ((hcq.tendsto τ).mono_left (nhdsWithin_le_nhds (s := Iio τ))) ?_
    filter_upwards [Ioo_mem_nhdsLT hτ0] with r hr
    exact (hin r hr.1.le hr.2).1
  have hτA : curvePoint S (c τ) ∈ γ.annuli :=
    by_contra fun h => disjoint_left.1 hdisj hτL ⟨hτpart, h⟩
  obtain ⟨i, z, hiz⟩ := eq_edge_of_mem ((hfib _).2 hτpart) ((hfibA _).2 hτA)
  refine ⟨i, z, hiz ▸ tube_notMem_carrier S _ hs0, ?_⟩
  have h := joinedIn_of_continuousOn
    (G := (signedPart γ σ \ (γ.annuli ∪ S.carrier)) ∪ {γ.collar i (z, ((σ : ℤ) : ℝ))})
    (c := fun r => S.tube ((c r).1, s)) hτ.1
    (S.isDecomposingTube.1.continuous.comp ((continuous_subtype_val.comp
      hw₁'.somePath.continuous_extend).prodMk continuous_const)).continuousOn fun r hr => by
    rcases hr.2.eq_or_lt with rfl | hlt
    · exact Or.inr (by simp [hiz])
    · have h := hin r hr.1 hlt
      exact Or.inl ⟨(hfib _).2 h.1, fun hh =>
        hh.elim (fun hA => h.2 ((hfibA _).1 hA)) (tube_notMem_carrier S _ hs0)⟩
  rw [← hiz] at h
  simpa [c] using h

/-- **A path to an edge:** if some bad curve lies in the interior of a part, one of them has its
outer side joined to an edge inside the part, off the surface and, before the end, the annuli. -/
theorem exists_path_to_edge (h : HasReachingCurves S) (σ : ℤˣ)
    (hne : ∃ C ∈ badCurves S, C ⊆ signedPart γ σ \ γ.annuli) :
    ∃ (x : (𝓡∂ 2).boundary S.Surface) (i : Fin γ.numAnnuli) (z : Circle),
      curve S x ∈ badCurves S ∧ curve S x ⊆ signedPart γ σ \ γ.annuli ∧
      γ.collar i (z, ((σ : ℤ) : ℝ)) ∉ S.carrier ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), JoinedIn
        ((signedPart γ σ \ (γ.annuli ∪ S.carrier)) ∪ {γ.collar i (z, ((σ : ℤ) : ℝ))})
        (S.tube (x.1, -((σ : ℤ) : ℝ) * t)) (γ.collar i (z, ((σ : ℤ) : ℝ))) := by
  obtain ⟨C₀, hC₀, hC₀σ⟩ := hne
  set F : Set (Set M) := {C ∈ badCurves S | C ⊆ signedPart γ σ \ γ.annuli}
  obtain ⟨C, ⟨hC, hCσ⟩, x, hxC, hev⟩ := h σ F subset_rfl ⟨C₀, hC₀, hC₀σ⟩
  obtain ⟨x₀, rfl, -⟩ := id hC
  have hxx := curve_eq_of_mem S hxC
  rw [← hxx] at hC hCσ
  have hx : curve S x ⊆ openPart γ σ := hCσ
  -- it is enough to find the path from one point of the side
  suffices ∃ i z, γ.collar i (z, ((σ : ℤ) : ℝ)) ∉ S.carrier ∧ ∃ u ∈ Ioc (0 : ℝ) 1,
      JoinedIn ((signedPart γ σ \ (γ.annuli ∪ S.carrier)) ∪ {γ.collar i (z, ((σ : ℤ) : ℝ))})
        (sidePoint S (-σ) x u) (γ.collar i (z, ((σ : ℤ) : ℝ))) by
    obtain ⟨i, z, hz, u, hu, hj⟩ := this
    refine ⟨x, i, z, hC, hCσ, hz, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
    have hsub : openPart γ σ \ S.carrier ⊆
        (signedPart γ σ \ (γ.annuli ∪ S.carrier)) ∪ {γ.collar i (z, ((σ : ℤ) : ℝ))} :=
      fun q hq => Or.inl ⟨hq.1.1, fun hh => hh.elim hq.1.2 hq.2⟩
    have hjs := ((joinedIn_side S (-σ) hx mem_connectedComponent mem_connectedComponent
      (Ioo_subset_Ioc_self ht) hu).mono hsub).trans hj
    simpa [sidePoint] using hjs
  obtain ⟨t, ⟨e, he, hj⟩, ht⟩ := (hev.and (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  set p := S.tube (x.1, -((σ : ℤ) : ℝ) * t)
  have hp : p = sidePoint S (-σ) x t := by simp [p, sidePoint]
  have hpO : p ∈ openPart γ σ \ S.carrier :=
    hp ▸ sidePoint_mem S hx mem_connectedComponent (Ioo_subset_Ioc_self ht)
  set c : ℝ → M := fun r => hj.somePath.extend r
  have hc : Continuous c := hj.somePath.continuous_extend
  obtain ⟨τ, hτ, hτX, hfirst⟩ := exists_first_hit (isClosed_annuli.union (isClosed_carrier S))
    hc.continuousOn (show c 1 ∈ γ.annuli ∪ S.carrier from Or.inl (by simpa [c] using he.2))
  have hc0 : c 0 = p := by simp [c]
  have hτ0 : 0 < τ := hτ.1.lt_of_ne fun h0 => by
    rw [← h0, hc0] at hτX
    exact hτX.elim hpO.1.2 hpO.2
  have hG : ∀ r ∈ Icc (0 : ℝ) 1, c r ∈ signedPart γ σ \ ⋃₀ F := fun r hr => by
    simp [c, hj.somePath.extend_apply hr]
  have hbefore : ∀ r, 0 ≤ r → r < τ → c r ∈ signedPart γ σ \ (γ.annuli ∪ S.carrier) :=
    fun r h0 h1 => ⟨(hG r ⟨h0, h1.le.trans hτ.2⟩).1, hfirst r h0 h1⟩
  by_cases hcar : c τ ∈ S.carrier
  swap
  · obtain ⟨i, z, hiz⟩ := eq_edge_of_mem (hG τ hτ).1 (hτX.resolve_right hcar)
    refine ⟨i, z, hiz ▸ hcar, t, Ioo_subset_Ioc_self ht, ?_⟩
    rw [← hp, ← hc0, hiz]
    exact joinedIn_of_continuousOn hτ.1 hc.continuousOn fun r hr =>
      hr.2.eq_or_lt.elim (fun h1 => Or.inr (by simp [h1])) fun h1 => Or.inl (hbefore r hr.1 h1)
  -- the path meets a curve, which leaves the part
  obtain ⟨y, hy⟩ : c τ ∈ range (curvePoint S) := by
    rw [range_curvePoint]
    exact ⟨hcar, signedPart_subset_boundary σ (hG τ hτ).1⟩
  have hyout : ¬ curve S y ⊆ openPart γ σ := fun hsub => by
    refine (hG τ hτ).2 ⟨curve S y, ⟨⟨y, rfl, ?_⟩, hsub⟩, hy ▸ mem_curve_self S y⟩
    rintro ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact disjoint_left.1 γ.disjoint_rPlus_rMinus (by simpa using (hsub hb).1) hb'
    · exact disjoint_left.1 γ.disjoint_rPlus_rMinus ha' (by simpa using (hsub ha).1)
  obtain ⟨r, hr, w, hw, ε, u, hu, hru⟩ := exists_side_before S hτ0 hc.continuousOn
    (fun r hr => signedPart_subset_boundary σ (hG r ⟨hr.1, hr.2.trans hτ.2⟩).1) hy.symm
    fun r h0 h1 hmem => hfirst r h0 h1 (Or.inr (curve_subset S y hmem).1)
  have hεu : ((ε : ℤ) : ℝ) * u ∈ Icc (-1 : ℝ) 1 ∧ ((ε : ℤ) : ℝ) * u ≠ 0 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> linarith [hu.1, hu.2]
  have hq : S.tube (w.1, ((ε : ℤ) : ℝ) * u) = c r := hru.symm
  have hcr := hbefore r hr.1.le hr.2
  obtain ⟨i, z, hz, hjz⟩ := exists_edge_along_curve S (σ := σ) hw hεu.1 hεu.2
    (hq ▸ ⟨hcr.1, fun h => hcr.2 (Or.inl h)⟩) hyout
  refine ⟨i, z, hz, t, Ioo_subset_Ioc_self ht, ?_⟩
  rw [hq] at hjz
  refine JoinedIn.trans ?_ hjz
  rw [← hp, ← hc0]
  exact joinedIn_of_continuousOn hr.1.le hc.continuousOn fun v hv =>
    Or.inl (hbefore v hv.1 (hv.2.trans_lt hr.2))

end Sutured.GoodSurface
