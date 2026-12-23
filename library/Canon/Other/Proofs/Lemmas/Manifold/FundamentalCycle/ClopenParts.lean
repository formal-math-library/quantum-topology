import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.HomologyClass
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ClopenPart
import Canon.Other.Proofs.Manifold.Oriented

/-!
# The parts of a fundamental cycle over the components

The parts of a fundamental cycle of a closed oriented manifold over its components generate the
homology of top degree.
-/

noncomputable section

open Module Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

section Manifold

variable {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) 1 M]
  {o : ManifoldOrientation (𝓡 (m + 1)) M}

/-- Near a point a cycle is a multiple of a cycle with the local orientation class there. -/
theorem HasLocalOrientationClass.exists_zsmul_isNullAway_sub {x : M}
    {c w : singularChains M (m + 1)}
    (h : HasLocalOrientationClass o x c) (hc : IsCycleAway {x} c) (hw : IsCycleAway {x} w) :
    ∃ k : ℤ, IsNullAway {x} (w - k • c) := by
  obtain ⟨K, hK, γ, hγ, hgen⟩ := exists_nhds_generator (m := m) x
  obtain ⟨b, hb⟩ := hgen x (mem_of_mem_nhds hK) c hc
  obtain ⟨j, hj⟩ := hgen x (mem_of_mem_nhds hK) w hw
  obtain ⟨σ, s, hσ, hcl⟩ := h
  have hbs : b ∣ s := hσ.dvd_of_isNullAway_sub (n := s) (p := b)
    (hγ.mono (singleton_subset_iff.2 (mem_of_mem_nhds hK))) (by
      have := hb.sub hcl
      rwa [sub_sub_sub_cancel_left] at this)
  have hb2 : b * b = 1 := by
    have hb1 : IsUnit b := isUnit_of_dvd_unit hbs (by
      obtain ⟨-, -, -, -, -, ⟨hs, -⟩ | ⟨hs, -⟩⟩ := hσ <;> simp [hs])
    rcases Int.isUnit_iff.1 hb1 with rfl | rfl <;> norm_num
  refine ⟨j * b, ?_⟩
  have := hj.sub (hb.zsmul (j * b))
  rwa [zsmul_sub, ← mul_zsmul, mul_assoc, hb2, mul_one, sub_sub_sub_cancel_right] at this

omit [IsManifold (𝓡 (m + 1)) 1 M] in
/-- A cycle of top degree of a compact manifold that is null away from a point of each component
is a boundary. -/
theorem exists_boundary_eq_of_isNullAway [CompactSpace M] {z : singularChains M (m + 1)}
    (hz : singularBoundary M m z = 0)
    (h : ∀ c : ConnectedComponents M, ∃ x : M, ConnectedComponents.mk x = c ∧ IsNullAway {x} z) :
    ∃ w, singularBoundary M (m + 1) w = z := by
  have hz' : IsSingularCycle z := hz
  refine (isTopExact_univ (M := M) (n := m + 1) (Nat.succ_ne_zero m) (m + 1) z le_rfl
    (by rw [isCycleAway_succ, hz]; exact zero_mem _) fun _ y _ ↦ ?_).exists_eq_boundary
  have hloc : IsLocallyConstant fun y : M ↦ IsNullAway {y} z :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun y ↦ by
      obtain ⟨K, hK, hiff⟩ := exists_nhds_isNullAway_iff hz' y
      filter_upwards [hK] with y' hy'
      exact propext ⟨hiff y' hy' y (mem_of_mem_nhds hK), hiff y (mem_of_mem_nhds hK) y' hy'⟩
  obtain ⟨x, hx, hxn⟩ := h (ConnectedComponents.mk y)
  exact (hloc.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    mem_connectedComponent (ConnectedComponents.coe_eq_coe'.1 hx.symm)).mp hxn

end Manifold

/-- A homomorphism on the chains of top degree of a closed oriented manifold that kills
boundaries and the parts of a fundamental cycle over all clopen sets kills every cycle. -/
theorem ClosedOrientedManifold.eval_eq_zero_of_clopen_parts {m : ℕ}
    (X : ClosedOrientedManifold (m + 1)) {A : Type} [AddCommGroup A]
    {f : singularChains X.carrier (m + 1) →+ A}
    (hf : ∀ w, f (singularBoundary X.carrier (m + 1) w) = 0) {z₀ : singularChains X.carrier (m + 1)}
    (h₀ : IsFundamentalCycle X.orientation z₀)
    (h : ∀ U, IsClopen U → f (chainPart U (m + 1) z₀) = 0)
    {z : singularChains X.carrier (m + 1)} (hz : singularBoundary X.carrier m z = 0) : f z = 0 := by
  classical
  have : IsManifold (𝓡 (m + 1)) 1 X.carrier := IsManifold.of_le (n := ∞) (by simp)
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin (m + 1))) X.carrier
  have := Fintype.ofFinite (ConnectedComponents X.carrier)
  have hz₀ : singularBoundary X.carrier m z₀ = 0 := h₀.isSingularCycle
  let U : ConnectedComponents X.carrier → Set X.carrier := fun c ↦ ConnectedComponents.mk ⁻¹' {c}
  have hU : ∀ c, IsClopen (U c) := fun c ↦ by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp only [U, connectedComponents_preimage_singleton]
    exact isClopen_connectedComponent
  choose x hx using fun c : ConnectedComponents X.carrier ↦ ConnectedComponents.surjective_coe c
  have hcyc : ∀ (y : X.carrier) {w}, singularBoundary X.carrier m w = 0 → IsCycleAway {y} w :=
    fun y w hw ↦ by rw [isCycleAway_succ, hw]; exact zero_mem _
  choose k hk using fun c ↦ (h₀.hasLocalOrientationClass (x c)).exists_zsmul_isNullAway_sub
    (hcyc (x c) hz₀) (hcyc (x c) hz)
  let z' := z - ∑ c, k c • chainPart (U c) (m + 1) z₀
  have hnull : ∀ c, IsNullAway {x c} z' := fun c ↦ by
    have hsum : IsNullAway {x c} (∑ d ∈ Finset.univ.erase c, k d • chainPart (U d) (m + 1) z₀) :=
      isNullAway_of_mem (sum_mem fun d hd ↦ zsmul_mem (chainsWithin_mono
        (fun y (hy : ConnectedComponents.mk y = d) (e : y = x c) ↦
          Finset.ne_of_mem_erase hd (hy.symm.trans ((congrArg _ e).trans (hx c))))
        (chainPart_mem_chainsWithin (hU d) z₀)) _)
    have hc : IsNullAway {x c} (k c • (z₀ - chainPart (U c) (m + 1) z₀)) :=
      isNullAway_of_mem (zsmul_mem (chainsWithin_mono
        (fun y (hy : y ∉ U c) (e : y = x c) ↦ hy (show ConnectedComponents.mk y = c from
          (congrArg _ e).trans (hx c)))
        (sub_chainPart_mem_chainsWithin (hU c) z₀)) _)
    have e : z' = z - k c • z₀ + k c • (z₀ - chainPart (U c) (m + 1) z₀) -
        ∑ d ∈ Finset.univ.erase c, k d • chainPart (U d) (m + 1) z₀ := by
      simp only [z']
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), zsmul_sub]
      abel
    rw [e]
    exact ((hk c).add hc).sub hsum
  obtain ⟨w, hw⟩ := exists_boundary_eq_of_isNullAway (z := z') (by
      simp only [z', map_sub, map_sum, map_zsmul, singularBoundary_chainPart (hU _), hz, hz₀,
        map_zero, zsmul_zero, Finset.sum_const_zero, sub_zero])
    fun c ↦ ⟨x c, hx c, hnull c⟩
  have e : f z' = 0 := by rw [← hw, hf]
  simpa [z', map_sum, h _ (hU _)] using e

end Canon

end
