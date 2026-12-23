/-
Tubes that are embedded near every point are embedded for a uniform radius.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform radius of tubes

Let `F (t, m, b)` be a point with the coordinates `b` in the tube around the value `F (t, m, 0)`
of an injective map.  If the tubes are embedded near every point of a compact space, then they are
embedded for one radius.  Near a point this follows from the derivative.

## Main results

* `StatementNotions.KhovanovFlow.exists_nhds_tube_injective`: the uniform radius.
* `StatementNotions.KhovanovFlow.exists_nhds_eq_of_sub_mem`: a map is injective near a point in the
  directions of a subspace on which its derivative is injective.
-/

open Set Topology Filter

namespace StatementNotions.KhovanovFlow

/-- **Uniform radius.**  Let `F a`, for finitely many `a`, be continuous families of tubes around
the points of compact spaces `M a`.  If different points have different values at the centres of the
tubes, and the tubes are embedded near the centre of each of them, then all tubes of one radius are
embedded together. -/
theorem exists_nhds_tube_injective {A T D V : Type*} {M : A → Type*} [Finite A]
    [TopologicalSpace T] [CompactSpace T] [∀ a, TopologicalSpace (M a)] [∀ a, CompactSpace (M a)]
    [TopologicalSpace D] [Zero D] [TopologicalSpace V] [T2Space V] {F : ∀ a, T × M a × D → V}
    (hF : ∀ a, Continuous (F a)) (hinj : ∀ t a m a' m', F a (t, m, 0) = F a' (t, m', 0) →
      (⟨a, m⟩ : Σ a, M a) = ⟨a', m'⟩)
    (hloc : ∀ a t m, ∃ N ∈ 𝓝 (t, m, (0 : D)), ∀ s m₁ b₁ m₂ b₂, (s, m₁, b₁) ∈ N →
      (s, m₂, b₂) ∈ N → F a (s, m₁, b₁) = F a (s, m₂, b₂) → m₁ = m₂ ∧ b₁ = b₂) :
    ∃ U ∈ 𝓝 (0 : D), ∀ t a m a' m', ∀ b ∈ U, ∀ b' ∈ U, F a (t, m, b) = F a' (t, m', b') →
      (⟨a, m⟩ : Σ a, M a) = ⟨a', m'⟩ ∧ b = b' := by
  have h : ∀ a a', ∀ᶠ b : D × D in 𝓝 (0, 0), ∀ z ∈ (Set.univ : Set (T × M a × M a')),
      F a (z.1, z.2.1, b.1) = F a' (z.1, z.2.2, b.2) →
        (⟨a, z.2.1⟩ : Σ a, M a) = ⟨a', z.2.2⟩ ∧ b.1 = b.2 := by
    intro a a'
    refine isCompact_univ.eventually_forall_of_forall_eventually ?_
    rintro ⟨t, m, m'⟩ -
    have hc : Continuous fun z : (D × D) × T × M a × M a' => (z.2.1, z.2.2.1, z.1.1) := by fun_prop
    have hc' : Continuous fun z : (D × D) × T × M a × M a' => (z.2.1, z.2.2.2, z.1.2) := by fun_prop
    by_cases hm : (⟨a, m⟩ : Σ a, M a) = ⟨a', m'⟩
    · obtain rfl : a = a' := congrArg Sigma.fst hm
      obtain rfl : m = m' := eq_of_heq (Sigma.mk.inj hm).2
      obtain ⟨N, hN, hN'⟩ := hloc a t m
      filter_upwards [hc.continuousAt.preimage_mem_nhds hN,
        hc'.continuousAt.preimage_mem_nhds hN] with z hz hz' hzz
      obtain ⟨h1, h2⟩ := hN' _ _ _ _ _ hz hz' hzz
      exact ⟨by rw [h1], h2⟩
    · have hne : F a (t, m, 0) ≠ F a' (t, m', 0) := fun h => hm (hinj t a m a' m' h)
      have := (isOpen_ne_fun ((hF a).comp hc) ((hF a').comp hc')).mem_nhds
        (x := (((0 : D), (0 : D)), t, m, m')) hne
      exact mem_of_superset this fun z hz h => absurd h hz
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1
    (eventually_all.2 fun a => eventually_all.2 fun a' => h a a')
  exact ⟨U ∩ W, inter_mem hU hW, fun t a m a' m' b hb b' hb' =>
    hUW (mk_mem_prod hb.1 hb'.2) a a' (t, m, m') (mem_univ _)⟩

/-- If the strict derivative of a map at a point is injective on a subspace, then different points
near this point that differ by a vector of the subspace have different values. -/
theorem exists_nhds_eq_of_sub_mem {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : X → Y} {G' : X →L[ℝ] Y} {a : X}
    (hG : HasStrictFDerivAt G G' a) (K : Submodule ℝ X) [FiniteDimensional ℝ K]
    (hK : ∀ v ∈ K, G' v = 0 → v = 0) :
    ∃ N ∈ 𝓝 a, ∀ z ∈ N, ∀ z' ∈ N, z - z' ∈ K → G z = G z' → z = z' := by
  obtain ⟨c, hc, hanti⟩ := ((G' : X →ₗ[ℝ] Y).comp K.subtype).exists_antilipschitzWith
    (LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext (hK v v.2 hv))
  have hc' : (0 : ℝ) < c := hc
  have hev := hG.isLittleO.def (show (0 : ℝ) < 1 / (2 * c) by positivity)
  obtain ⟨N, hN, N', hN', hNN⟩ := mem_nhds_prod_iff.1 hev
  refine ⟨N ∩ N', inter_mem hN hN', fun z hz z' hz' hzz h => ?_⟩
  have h1 : ‖G z - G z' - G' (z - z')‖ ≤ 1 / (2 * c) * ‖z - z'‖ := hNN (mk_mem_prod hz.1 hz'.2)
  rw [h, sub_self, zero_sub, norm_neg] at h1
  have h2 : ‖z - z'‖ ≤ c * ‖G' (z - z')‖ := by
    have := hanti.le_mul_dist ⟨z - z', hzz⟩ 0
    simpa [dist_eq_norm] using this
  have h3 : ‖z - z'‖ ≤ ‖z - z'‖ / 2 := by
    calc ‖z - z'‖ ≤ c * ‖G' (z - z')‖ := h2
      _ ≤ c * (1 / (2 * c) * ‖z - z'‖) := by gcongr
      _ = ‖z - z'‖ / 2 := by field_simp
  have h4 : ‖z - z'‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

end StatementNotions.KhovanovFlow
