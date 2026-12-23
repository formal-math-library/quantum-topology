/-
The branched cover of a filling of the sphere along a slice disc.
-/
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.BoundaryCover
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CompletionManifold
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.HomologyBranching
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.Meridian

/-!
# The branched cover of a filling

Let the compact four-manifold `Q` without first homology be bounded by the sphere, and let the
knot `K` bound a slice disc `D` in it.  The meridian carries the first homology of `Q ∖ D`, so
every connected cyclic covering of it is totally branched along `D`: its completion is a manifold
whose boundary is the branched cover of the knot.

## Main results

* `FarTopology.CG.exists_branchedFilling`.
-/

open scoped Manifold ContDiff unitInterval
open Metric Set Topology CategoryTheory AlgebraicTopology CassonGordon TopManifold
open SingularHomology
open Knot (IsSmoothCyclicBranchedCover)

noncomputable section

namespace FarTopology.CG

variable {Q : Type} [TopologicalSpace Q] [CompactSpace Q] {D : Set Q}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {e : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Q)}

/-- **Total branching along a slice disc.** -/
theorem isTotallyBranched_of_isSliceDisc (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' K.carrier))
    (h1 : Subsingleton (integralH1 Q)) {E : Type} [TopologicalSpace E] [PathConnectedSpace E]
    {π : E → ↥Dᶜ} (hπ : IsCoveringMap π) (hsurj : Function.Surjective π) {τ : E ≃ₜ E}
    (hτ : ∀ a, π (τ a) = π a) (htrans : ∀ a b, π a = π b → ∃ k : ℤ, (τ ^ k) a = b) :
    IsTotallyBranched π τ := by
  obtain ⟨T, -, -, -⟩ :=
    Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  have hK := hD.boundary_eq_inter_boundary
  obtain ⟨hprop, d, hd⟩ := id hD
  have hpre : ∀ x, e x ∈ D ↔ x ∈ K.carrier := fun x =>
    ⟨fun h => by
      obtain ⟨a, ha, hae⟩ := hK.superset ⟨h, heb.subset (mem_range_self x)⟩
      exact he.injective hae ▸ ha,
    fun h => hD.subset ⟨x, h, rfl⟩⟩
  have hconn : IsPreconnected D := by
    have : PathConnectedSpace ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_closedBall _ _).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [show D = range fun x => (d x : Q) from Set.ext fun x =>
      ⟨fun hx => ⟨d.symm ⟨x, hx⟩, by simp⟩, by rintro ⟨a, rfl⟩; exact (d a).2⟩]
    exact isPreconnected_range (continuous_subtype_val.comp d.continuous)
  -- the meridians
  have hne : ∀ (r : ℝ) (u : Circle), r ≠ 0 → e (T 0 (0, r • (u : ℂ))) ∉ D := fun r u hr h =>
    T.mem_complement 0 _ (smul_ne_zero hr (Circle.coe_ne_zero u)) ((hpre _).1 h)
  let μ : C(Circle, T.exterior) := ⟨fun u => ⟨T 0 (0, (u : ℂ)),
    T.apply_mem_exterior_iff.2 (Circle.norm_coe u).ge⟩,
    ((T.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _⟩
  let m : ∀ r : ℝ, r ≠ 0 → C(Circle, ↥Dᶜ) := fun r hr => ⟨fun u =>
    ⟨e (T 0 (0, r • (u : ℂ))), hne r u hr⟩,
    (e.continuous.comp ((T.contMDiff 0).continuous.comp (by fun_prop))).subtype_mk _⟩
  have hm1 : Function.Surjective (integralH1.map (m 1 one_ne_zero)) :=
    surjective_map_meridian_compl hQ he heb T hD h1 (μ := μ) (fun _ => rfl) fun u => by
      show e (T 0 (0, (1 : ℝ) • (u : ℂ))) = e (T 0 (0, (u : ℂ)))
      rw [one_smul]
  refine isTotallyBranched_of_isPreconnected hπ hτ htrans hprop.2.2 hconn
    (z₀ := e (T 0 (0, 0))) ((hpre _).2 ?_) fun U hU => ?_
  · rw [T.core, K.carrier_fin_one]
    exact mem_range_self _
  have hcont : Continuous fun w : ℂ => e (T 0 (0, w)) :=
    e.continuous.comp ((T.contMDiff 0).continuous.comp (by fun_prop))
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (hcont.continuousAt.preimage_mem_nhds hU)
  have hr : ε / 2 ≠ 0 := (half_pos hε).ne'
  have hrs : ∀ s : I, (1 - (s : ℝ)) * 1 + s * (ε / 2) ≠ 0 := fun s => by
    rcases s.2.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have h1 : 0 ≤ (1 - (s : ℝ)) * 1 := mul_nonneg (sub_nonneg.2 s.2.2) zero_le_one
      have h2 : 0 < (s : ℝ) * (ε / 2) := mul_pos h (half_pos hε)
      linarith
  have hhom : (m 1 one_ne_zero).Homotopic (m (ε / 2) hr) := ⟨
    { toFun := fun x => ⟨e (T 0 (0, ((1 - (x.1 : ℝ)) * 1 + x.1 * (ε / 2)) • (x.2 : ℂ))),
        hne _ _ (hrs x.1)⟩
      continuous_toFun :=
        (e.continuous.comp ((T.contMDiff 0).continuous.comp (by fun_prop))).subtype_mk _
      map_zero_left := fun u => Subtype.ext (by simp [m])
      map_one_left := fun u => Subtype.ext (by simp [m]) }⟩
  have hsurj' : Function.Surjective (integralH1.map (m (ε / 2) hr)) := by
    rw [← integralH1.map_eq_of_homotopic hhom]
    exact hm1
  obtain ⟨a, ha⟩ := exists_joinedIn_of_surjective_homology hπ hsurj hτ htrans (m (ε / 2) hr)
    ((surjective_integralH1_map_iff _).1 hsurj')
  refine ⟨a, ha.mono (preimage_mono ?_)⟩
  rintro _ ⟨u, rfl⟩
  refine hεU ?_
  rw [mem_ball_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (half_pos hε).le]
  exact half_lt_self hε

/-- **The branched cover of the filling**: a compact manifold with the branched cover of the knot
as boundary. -/
theorem exists_branchedFilling (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' K.carrier))
    (h1 : Subsingleton (integralH1 Q)) {E : Type} [TopologicalSpace E] [PathConnectedSpace E]
    {π : E → ↥Dᶜ} (hπ : IsCoveringMap π) {n : ℕ} (hn : 0 < n)
    (hcard : ∀ y, Nat.card (π ⁻¹' {y}) = n) {τ : E ≃ₜ E} (hτ : ∀ a, π (τ a) = π a)
    (htrans : ∀ a b, π a = π b → ∃ k : ℤ, (τ ^ k) a = b)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hc : IsSmoothCyclicBranchedCover n K o p) :
    IsTotallyBranched π τ ∧ IsTopologicalManifold 4 (Completion π) ∧
      ∃ Φ : C(M, Completion π), IsEmbedding Φ ∧ range Φ = boundary 4 (Completion π) ∧
        ∀ x, Completion.proj (Φ x) = e (p x) := by
  have := hQ.t2Space
  have hsurj : Function.Surjective π := fun y => by
    obtain ⟨⟨a, ha⟩⟩ := (Nat.card_pos_iff.1 ((hcard y).symm ▸ hn)).1
    exact ⟨a, ha⟩
  have hb := isTotallyBranched_of_isSliceDisc hQ he heb hD h1 hπ hsurj hτ htrans
  have hK := hD.boundary_eq_inter_boundary
  have hpre : e ⁻¹' D = K.carrier := Set.ext fun x =>
    ⟨fun h => by
      obtain ⟨a, ha, hae⟩ := hK.superset ⟨h, heb.subset (mem_range_self x)⟩
      exact he.injective hae ▸ ha,
    fun h => hD.subset ⟨x, h, rfl⟩⟩
  have hKne : K 0 0 ∈ K.carrier := K.carrier_fin_one ▸ mem_range_self _
  have hb0 : ∃ y ∈ K.carrier, HasBoundaryChartAt 4 2 D (e y) := by
    refine ⟨K 0 0, hKne, ?_⟩
    exact (hD.isProperSubmanifold.hasBoundaryChartAt_iff_mem_boundary (hD.subset ⟨_, hKne, rfl⟩)).2
      (heb.subset (mem_range_self _))
  obtain ⟨Φ, hΦ, hΦr, hΦp⟩ := hb.exists_boundary_cover hπ hn hcard hD.isProperSubmanifold.2.1 he
    heb hpre hb0 hc
  refine ⟨hb, hb.isTopologicalManifold hπ hn hcard hQ hD.isProperSubmanifold, Φ, hΦ, ?_, hΦp⟩
  rw [hΦr]
  exact Set.ext fun v => (hb.mem_boundary_iff hπ hn hcard hQ hD.isProperSubmanifold v).symm

end FarTopology.CG
