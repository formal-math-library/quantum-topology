/-
Half-space charts on sets cut out by monotone functions.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.SubtypeChart
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Sets cut out by a function that increases in a direction

Near a point at which a continuous function vanishes and near which it strictly increases in the
direction of a vector, the set where the function is not negative is a manifold with boundary, and
the point lies on the boundary.  No differentiability is needed: the function and the projection
along the vector are coordinates, by invariance of domain.

## Main results

* `TopManifold.exists_halfSpaceChart_of_increasing`: the chart.
* `TopManifold.exists_halfSpaceChart_of_forall_le`: the chart for finitely many functions that
  increase in a common direction, their minimum cutting out the set.
* `TopManifold.exists_chart_of_mem_nhds`: a chart at an interior point.
-/

open Set Filter Topology Module

namespace TopManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {S : Set E} {p : S}

/-- A point with a neighbourhood inside the set has a chart into Euclidean space. -/
theorem exists_chart_of_mem_nhds (hn : finrank ℝ E = n) (h : S ∈ 𝓝 (p : E)) :
    ∃ Φ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin n)), p ∈ Φ.source := by
  obtain ⟨U, hUS, hU, hpU⟩ := mem_nhds_iff.1 h
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearEquiv.ofFinrankEq (by simp [hn])
  have : Nonempty U := ⟨⟨p, hpU⟩⟩
  have hi : IsOpenEmbedding (Set.inclusion hUS) :=
    ⟨Topology.IsEmbedding.inclusion hUS, by
      rw [Set.range_inclusion]
      exact hU.preimage continuous_subtype_val⟩
  refine ⟨(hi.toOpenPartialHomeomorph _).symm.trans
    (((e.toHomeomorph.isOpenEmbedding).comp hU.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph
      _), ?_⟩
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage]
  exact ⟨⟨⟨p, hpU⟩, mem_univ _, rfl⟩, mem_univ _⟩

/-- Where a continuous function increases in the direction of a vector, the set of its
non-negative values has a half-space chart, which sends its zeros to the bounding hyperplane. -/
theorem exists_halfSpaceChart_of_increasing [NeZero n] (hn : finrank ℝ E = n) {v : E} (hv : v ≠ 0)
    {h : E → ℝ} (hc : Continuous h) {U : Set E} (hU : IsOpen U) (hpU : (p : E) ∈ U)
    (hmono : ∀ q ∈ U, ∀ t : ℝ, 0 < t → q + t • v ∈ U → h q < h (q + t • v))
    (hS : ∀ q ∈ U, q ∈ S ↔ 0 ≤ h q) (hp : h p = 0) :
    ∃ Φ : OpenPartialHomeomorph S (EuclideanHalfSpace n), p ∈ Φ.source ∧ (Φ p).1 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨W, hW⟩ := (ℝ ∙ v).exists_isCompl
  let π : E →ₗ[ℝ] W := W.projectionOnto (ℝ ∙ v) hW.symm
  have hπker : ∀ a, π a = 0 → a ∈ ℝ ∙ v := fun a ha => by
    rw [← Submodule.ker_projectionOnto hW.symm]
    exact LinearMap.mem_ker.2 ha
  have hWk : finrank ℝ W = k := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_span_singleton hv, hn] at h1
    omega
  let eW : W ≃L[ℝ] EuclideanSpace ℝ (Fin k) := ContinuousLinearEquiv.ofFinrankEq (by simp [hWk])
  let g : E → EuclideanSpace ℝ (Fin (k + 1)) := fun q =>
    WithLp.toLp 2 (Fin.cons (h q) fun i => eW (π q) i)
  have hg0 : ∀ q, g q 0 = h q := fun q => rfl
  have hgc : Continuous g := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (k + 1) => ℝ)).comp (continuous_pi fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hc
    · simpa [Function.comp_def] using (PiLp.continuous_apply 2 _ j).comp
        (eW.continuous.comp π.continuous_of_finiteDimensional)
  have hinj : InjOn g U := by
    intro a ha b hb hab
    have h0 : h a = h b := by rw [← hg0 a, ← hg0 b, hab]
    have h1 : π a = π b := eW.injective <| by
      ext j
      simpa [g] using congrArg (fun z : EuclideanSpace ℝ (Fin (k + 1)) => z j.succ) hab
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hπker (b - a) (by simp [h1]))
    rcases lt_trichotomy t 0 with ht0 | ht0 | ht0
    · have e : a = b + (-t) • v := by rw [neg_smul, ht]; abel
      exact absurd h0 (ne_of_gt (e ▸ hmono b hb (-t) (neg_pos.2 ht0) (e ▸ ha)))
    · rw [ht0, zero_smul] at ht
      exact (sub_eq_zero.1 ht.symm).symm
    · have e : b = a + t • v := by rw [ht]; abel
      exact absurd h0 (ne_of_lt (e ▸ hmono a ha t ht0 (e ▸ hb)))
  have hfr : finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) := by simp [hn]
  have hemb : IsOpenEmbedding (U.domRestrict g) := by
    refine .of_continuous_injective_isOpenMap (hgc.comp continuous_subtype_val)
      (injOn_iff_injective.1 hinj) fun O hO => ?_
    rw [show U.domRestrict g = g ∘ Subtype.val from rfl, image_comp]
    exact Brouwer.isOpen_image_of_injOn_of_finrank_eq hfr (hU.isOpenMap_subtype_val O hO)
      hgc.continuousOn (hinj.mono (by rintro _ ⟨x, -, rfl⟩; exact x.2))
  have : Nonempty U := ⟨⟨p, hpU⟩⟩
  set G := hemb.toOpenPartialHomeomorph _
  have hGS : ∀ y ∈ range (U.domRestrict g), g (G.symm y : E) = y := fun y ⟨x, hx⟩ => by
    subst hx
    rw [hemb.toOpenPartialHomeomorph_left_inv]
    rfl
  have hGleft : ∀ q (hq : q ∈ U), (G.symm (g q) : E) = q := fun q hq =>
    congrArg Subtype.val (hemb.toOpenPartialHomeomorph_left_inv (x := ⟨q, hq⟩))
  have hq0 : (0 : ℝ) ≤ g p 0 := by rw [hg0, hp]
  refine ⟨subtypeChart g (fun y => (G.symm y : E)) U (range (U.domRestrict g)) p ⟨g p, hq0⟩ hU
    hemb.isOpen_range (fun q hq hqU => ⟨by simpa [hg0] using (hS q hqU).1 hq, ⟨⟨q, hqU⟩, rfl⟩⟩)
    (fun y hy hyV => ⟨(hS _ (G.symm y).2).2 (by rw [← hg0, hGS y hyV]; exact hy), (G.symm y).2⟩)
    (fun q _ hqU => hGleft q hqU) (fun y _ hyV => hGS y hyV) hgc.continuousOn ?_, hpU, ?_⟩
  · refine (continuous_subtype_val.comp_continuousOn (G.continuousOn_symm.mono ?_))
    intro y hy
    simpa [G] using hy.2
  · simp [subtypeChart, hpU, hg0, hp]

/-- Where finitely many continuous functions increase in the direction of one vector, the set
where all of them are non-negative has a half-space chart at each common point at which one of
them vanishes. -/
theorem exists_halfSpaceChart_of_forall_le [NeZero n] (hn : finrank ℝ E = n) {v : E} (hv : v ≠ 0)
    {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → E → ℝ} (hc : ∀ i, Continuous (f i)) {U : Set E}
    (hU : IsOpen U) (hpU : (p : E) ∈ U)
    (hmono : ∀ i, ∀ q ∈ U, ∀ t : ℝ, 0 < t → q + t • v ∈ U → f i q < f i (q + t • v))
    (hS : ∀ q ∈ U, q ∈ S ↔ ∀ i, 0 ≤ f i q) {i : ι} (hp : f i p = 0) :
    ∃ Φ : OpenPartialHomeomorph S (EuclideanHalfSpace n), p ∈ Φ.source ∧ (Φ p).1 0 = 0 := by
  refine exists_halfSpaceChart_of_increasing hn hv
    (h := fun q => Finset.univ.inf' Finset.univ_nonempty fun j => f j q) ?_ hU hpU ?_ ?_ ?_
  · exact Continuous.finset_inf'_apply _ fun j _ => hc j
  · intro q hq t ht hqt
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j => f j (q + t • v)
    rw [hj]
    exact (Finset.inf'_le _ (Finset.mem_univ j)).trans_lt (hmono j q hq t ht hqt)
  · intro q hq
    rw [hS q hq, Finset.le_inf'_iff]
    simp
  · refine le_antisymm (hp ▸ Finset.inf'_le _ (Finset.mem_univ i)) ?_
    rw [Finset.le_inf'_iff]
    exact fun j _ => ((hS p hpU).1 p.2) j

end TopManifold
