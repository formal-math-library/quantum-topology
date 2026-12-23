import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Propagation
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LocalDegree
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalGenerator
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalClass
import Canon.Other.Proofs.Manifold.FundamentalClass
import Mathlib.Geometry.Manifold.Metrizable

/-!
# The homology class of a fundamental cycle

Around an inner point a straight simplex of the dimension is, modulo the chains missing the point,
no proper multiple of a cycle and of infinite order: an affine map carries it to the affine simplex
around the origin. So a local orientation simplex generates the cycles modulo the chains missing
its point, and the class of a fundamental cycle of a closed connected oriented manifold is a
fundamental class.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology

namespace Canon

variable {m : ℕ}

/-- If a multiple of a straight simplex spanning the space differs from `p` times a cycle by a
chain null away from an inner point, then `p` divides the multiplier. -/
theorem dvd_of_isNullAway_straightSimplex_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = m + 1) {v : Fin (m + 2) → E}
    (hind : LinearIndependent ℝ (simplexEdges v)) {t₀ : stdSimplex ℝ (Fin (m + 2))}
    (ht₀ : ∀ k, 0 < t₀ k) {n p : ℤ} {z : singularChains E (m + 1)}
    (hz : IsCycleAway {straightSimplex v t₀} z)
    (h : IsNullAway {straightSimplex v t₀} (n • (straightSimplex v).toChain - p • z)) : p ∣ n := by
  let B := basisOfLinearIndependentOfCardEqFinrank hind (by rw [Fintype.card_fin, hE])
  have hB : ⇑B = simplexEdges v := coe_basisOfLinearIndependentOfCardEqFinrank hind _
  let c : stdSimplex ℝ (Fin (m + 2)) := stdSimplex.barycenter
  have hc : ∀ k, c k = ((m : ℝ) + 2)⁻¹ := fun k ↦ by
    show ((Fintype.card (Fin (m + 2)) : ℝ))⁻¹ = _
    simp
  set q := straightSimplex v t₀
  -- the translate with barycentre at the point
  let w : Fin (m + 2) → E := fun k ↦ v k + (q - straightSimplex v c)
  have hw : ∀ t, straightSimplex w t = straightSimplex v t + (q - straightSimplex v c) := fun t ↦ by
    simp only [straightSimplex_apply, w, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      stdSimplex.sum_eq_one, one_smul]
  have hedges : simplexEdges w = simplexEdges v := funext fun k ↦ by simp [simplexEdges, w]
  have hwv := (isNullAway_straight B convex_univ (p := (⟨q, mem_univ _⟩ : (univ : Set E)))
    univ_mem (fun _ ↦ mem_univ _) (fun _ ↦ mem_univ _)
    (by
      rw [hedges, ← hB, B.det_self]
      norm_num) (fun k ↦ (by rw [hc]; positivity : 0 < c k)) ht₀
    (show straightSimplex w c = q by rw [hw, add_sub_cancel]) rfl).pushChain
    (subtypeInclusion (univ : Set E)) (B := {q}) fun y hy h' ↦
      hy (Subtype.ext (show y.1 = q from h'))
  rw [map_sub, pushChain_toChain, pushChain_toChain] at hwv
  have hn : IsNullAway {q} (n • (straightSimplex w).toChain - p • z) := by
    have := (hwv.zsmul n).add h
    rw [zsmul_sub] at this
    erw [sub_add_sub_cancel] at this
    exact this
  -- the affine coordinates centred at the point
  let A : C(E, Fin (m + 1) → ℝ) := ⟨fun y ↦ B.equivFun (y - q),
    (B.equivFun.toLinearMap.continuous_of_finiteDimensional).comp
      (continuous_id.sub continuous_const)⟩
  have hA : A.comp (straightSimplex w) = offsetSimplex (m + 1) := by
    refine ContinuousMap.ext fun t ↦ funext fun k ↦ ?_
    show B.equivFun (straightSimplex w t - q) k = _
    rw [show straightSimplex w t - q = straightSimplex w t - straightSimplex w c by
        rw [hw c, add_sub_cancel], straightSimplex_eq_edges, straightSimplex_eq_edges,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    simp only [hedges, ← hB, ← sub_smul, Basis.equivFun_apply, B.repr_sum_self]
    rw [offsetSimplex_apply, hc]
    show t k.succ - _ = t k.succ - _
    push_cast
    ring
  have hAq : MapsTo A ({q}ᶜ : Set E) ({0}ᶜ : Set (Fin (m + 1) → ℝ)) := fun y hy h' ↦
    hy (sub_eq_zero.1 (B.equivFun.map_eq_zero_iff.1 h'))
  have h0 := hn.pushChain A hAq
  rw [map_sub, map_zsmul, map_zsmul, pushChain_toChain, hA] at h0
  exact dvd_of_isNullAway_offsetSimplex_sub _ n p _ (hz.pushChain A hAq) h0

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) 1 M]
  {o : ManifoldOrientation (𝓡 (m + 1)) M}

/-- If a multiple of a local orientation simplex differs from `p` times a cycle by a chain null
away from its point, then `p` divides the multiplier. -/
theorem IsLocalOrientationSimplex.dvd_of_isNullAway_sub {x : M}
    {σ : SingularSimplex M (m + 1)} {s : ℤ} (h : IsLocalOrientationSimplex o x σ s) {n p : ℤ}
    {z : singularChains M (m + 1)} (hz : IsCycleAway {x} z)
    (h0 : IsNullAway {x} (n • σ.toChain - p • z)) : p ∣ n := by
  obtain ⟨hE, v, hv, ⟨t₀, ht₀, hp⟩, hσ, hs⟩ := h
  obtain ⟨b, ε, hε, hsign⟩ := exists_basis_isPositiveFrame (o.orient x) hE
  have hdet : b.det (simplexEdges v) ≠ 0 := fun hd ↦ by
    rcases hs with ⟨-, h1⟩ | ⟨-, h1⟩
    · simpa [hd] using (hsign (simplexEdges v)).1.1 h1
    · simpa [hd] using (hsign (simplexEdges v)).2.1 h1
  have hind := linearIndependent_of_det_ne_zero b hdet
  let φ := chartAt (EuclideanSpace ℝ (Fin (m + 1))) x
  have hx : x ∈ φ.source := mem_chart_source _ x
  have htgt : (extChartAt (𝓡 (m + 1)) x).target = φ.target := by simp [extChartAt, φ]
  have hint : ({x} : Set M) ⊆ interior φ.source :=
    singleton_subset_iff.2 (by rwa [φ.open_source.interior_eq])
  have hmem : ∀ t, straightSimplex v t ∈ φ.target := fun t ↦ htgt ▸ hv
    (straightSimplex_mem (convex_convexHull ℝ _)
      (fun k ↦ subset_convexHull ℝ _ (mem_range_self k)) t)
  have hσmem : ∀ t, σ t ∈ φ.source := fun t ↦ by
    rw [hσ]
    exact φ.map_target (hmem t)
  let σ₁ : SingularSimplex φ.source (m + 1) :=
    ⟨fun t ↦ ⟨σ t, hσmem t⟩, σ.continuous.subtype_mk hσmem⟩
  let f : C(φ.source, EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨fun y ↦ φ y, φ.continuousOn.comp_continuous continuous_subtype_val fun y ↦ y.2⟩
  have hf : f.comp σ₁ = straightSimplex v := ContinuousMap.ext fun t ↦ by
    show φ (σ t) = _
    rw [hσ]
    exact φ.right_inv (hmem t)
  have hfx : MapsTo f ((Subtype.val : φ.source → M) ⁻¹' {x})ᶜ
      ({straightSimplex v t₀}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))) := fun y hy h' ↦
    hy (φ.injOn y.2 hx ((show φ y.1 = straightSimplex v t₀ from h').trans hp))
  have hσc : IsCycleAway ((Subtype.val : φ.source → M) ⁻¹' {x}) σ₁.toChain := by
    rw [isCycleAway_succ, ← ContinuousMap.comp_id σ₁, ← pushChain_toChain,
      ← pushChain_singularBoundary]
    refine pushChain_mem_chainsWithin σ₁ ?_ (singularBoundary_id_mem_simplexFrontier m)
    intro t ht h'
    refine straightSimplex_ne_of_interior hind ht₀ ht ?_
    refine (DFunLike.congr_fun hf t).symm.trans ?_
    show φ (σ₁ t).1 = straightSimplex v t₀
    rw [show (σ₁ t).1 = x from h']
    exact hp.symm
  obtain ⟨z', hz', hzz'⟩ := exists_pushChain_isNullAway_sub (U := φ.source) isClosed_singleton
    hint hz
  have h1 : IsNullAway {x}
      (pushChain (subtypeInclusion φ.source) _ (n • σ₁.toChain - p • z')) := by
    rw [map_sub, map_zsmul, map_zsmul, pushChain_toChain]
    have := h0.add (hzz'.zsmul p)
    rw [zsmul_sub, sub_add_sub_cancel] at this
    exact this
  have h2 := (IsNullAway.of_pushChain isClosed_singleton hint
    ((hσc.zsmul n).sub (hz'.zsmul p)) h1).pushChain f hfx
  rw [map_sub, map_zsmul, map_zsmul, pushChain_toChain, hf] at h2
  exact dvd_of_isNullAway_straightSimplex_sub finrank_euclideanSpace_fin hind ht₀
    (hz'.pushChain f hfx) h2

/-- The class of a fundamental cycle of a closed connected oriented manifold is a fundamental
class. -/
theorem IsFundamentalCycle.isFundamentalClass [CompactSpace M] [ConnectedSpace M]
    {c : singularCycles M m} (h : IsFundamentalCycle o c.1) :
    IsFundamentalClass (m + 1) M (cycleClass M m c) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (m + 1))) M
  refine IsClosedTopologicalManifold.isFundamentalClass ⟨inferInstance, inferInstance,
    inferInstance, manifoldInterior_eq_univ_of_chartedSpace⟩ ⟨?_, ?_⟩
  · suffices ∀ n : ℤ, n • cycleClass M m c = 0 → n = 0 from fun k l hkl ↦
      sub_eq_zero.1 (this (k - l) (by rw [sub_zsmul, ← sub_eq_add_neg]; exact sub_eq_zero.2 hkl))
    intro n hn
    rw [← map_zsmul, cycleClass_eq_zero_iff] at hn
    obtain ⟨w, hw⟩ := hn
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    obtain ⟨σ, s, hσ, hc⟩ := h.hasLocalOrientationClass x
    have hn0 : IsNullAway {x} (n • c.1) := by
      rw [← show singularBoundary M (m + 1) w = n • c.1 from hw]
      exact isNullAway_boundary w
    have := hn0.sub (hc.zsmul n)
    rw [zsmul_sub, sub_sub_cancel, ← mul_zsmul] at this
    have hdvd := hσ.dvd_of_isNullAway_sub (p := 0) (n := n * s) (z := 0)
      (by simp [IsCycleAway, zero_mem]) (by simpa using this)
    rcases Int.mul_eq_zero.1 (zero_dvd_iff.1 hdvd) with h' | h'
    · exact h'
    · obtain ⟨-, -, -, -, -, ⟨hs, -⟩ | ⟨hs, -⟩⟩ := hσ <;> omega
  · intro a
    obtain ⟨z, rfl⟩ := cycleClass_surjective a
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    obtain ⟨K, hK, γ, hγ, hgen⟩ := exists_nhds_generator (m := m) x
    have hcyc : ∀ w : singularCycles M m, IsCycleAway {x} w.1 := fun w ↦ by
      rw [isCycleAway_succ, show singularBoundary M m w.1 = 0 from w.2]
      exact zero_mem _
    obtain ⟨b, hb⟩ := hgen x (mem_of_mem_nhds hK) c.1 (hcyc c)
    obtain ⟨j, hj⟩ := hgen x (mem_of_mem_nhds hK) z.1 (hcyc z)
    obtain ⟨σ, s, hσ, hc⟩ := h.hasLocalOrientationClass x
    have hbs : b ∣ s := hσ.dvd_of_isNullAway_sub (n := s) (p := b)
      (hγ.mono (singleton_subset_iff.2 (mem_of_mem_nhds hK))) (by
        have := hb.sub hc
        rwa [sub_sub_sub_cancel_left] at this)
    have hb2 : b * b = 1 := by
      have hb1 : IsUnit b := isUnit_of_dvd_unit hbs (by
        obtain ⟨-, -, -, -, -, ⟨hs, -⟩ | ⟨hs, -⟩⟩ := hσ <;> simp [hs])
      rcases Int.isUnit_iff.1 hb1 with rfl | rfl <;> norm_num
    refine ⟨j * b, ?_⟩
    show (j * b) • cycleClass M m c = cycleClass M m z
    symm
    rw [← map_zsmul, ← sub_eq_zero, ← map_sub, cycleClass_eq_zero_iff]
    have hcy : IsSingularCycle (z - (j * b) • c : singularCycles M m).1 :=
      (z - (j * b) • c : singularCycles M m).2
    have hx : IsNullAway {x} (z - (j * b) • c : singularCycles M m).1 := by
      have := hj.sub (hb.zsmul (j * b))
      rw [zsmul_sub, ← mul_zsmul, mul_assoc, hb2, mul_one, sub_sub_sub_cancel_right] at this
      exact this
    exact (isTopExact_univ (M := M) (n := m + 1) (Nat.succ_ne_zero m) (m + 1)
      (z - (j * b) • c : singularCycles M m).1 le_rfl (by
        rw [isCycleAway_succ, compl_univ, chainsWithin_empty, AddSubgroup.mem_bot]
        exact (z - (j * b) • c : singularCycles M m).2)
      fun _ y _ ↦ IsNullAway.of_preconnected hcy hx y).exists_eq_boundary

end Canon

end
