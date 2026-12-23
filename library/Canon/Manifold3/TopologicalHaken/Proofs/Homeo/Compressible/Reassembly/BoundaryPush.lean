/-
Isotopies of the boundary pushed into the manifold.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.LowDimensionalTopology.Topology.MovedWithin
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Pushing a motion of the boundary into the manifold

A homeomorphism of the boundary moved within a set of a compact manifold is the restriction of a
homeomorphism of the manifold that fixes everything off a given neighbourhood of the moved part:
the isotopy is run down a short collar.

## Main results

* `LowDimensionalTopology.exists_homeomorph_boundaryPush`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology

/-- **A homeomorphism of the boundary moved within a set extends by the identity off a
neighbourhood of the moved part.** -/
theorem exists_homeomorph_boundaryPush {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (hX : Canon.IsTopologicalManifoldWithBoundary n X)
    {U : Set (Canon.manifoldBoundary n X)}
    {H : Canon.manifoldBoundary n X ≃ₜ Canon.manifoldBoundary n X} (hH : IsMovedWithin U H)
    {N : Set X} (hN : IsOpen N) (hUN : ∀ p ∈ U, (p : X) ∈ N) :
    ∃ ψ : X ≃ₜ X, (∀ p : Canon.manifoldBoundary n X, ψ p = H p) ∧ ∀ x ∉ N, ψ x = x := by
  have := hX.t2Space
  have heq := TopManifold.boundary_eq_other_of_other hX
  obtain ⟨k₀, hk₀, hk₀0, -, hop₀⟩ :=
    TopManifold.exists_boundaryCollar (TopManifold.IsTopologicalManifold.ofOther hX)
  let e : Canon.manifoldBoundary n X × I ≃ₜ TopManifold.boundary n X × I :=
    (Homeomorph.setCongr heq.symm).prodCongr (Homeomorph.refl I)
  let k : Canon.manifoldBoundary n X × I → X := k₀ ∘ e
  have hk : IsClosedEmbedding k := hk₀.comp e.isClosedEmbedding
  have hk0 : ∀ p : Canon.manifoldBoundary n X, k (p, 0) = p := fun p => hk₀0 _
  have hop : IsOpen (k '' {q | (q.2 : ℝ) < 1}) := by
    rw [image_comp]
    convert hop₀ using 2
    exact subset_antisymm (image_subset_iff.2 fun q hq => hq) fun q hq =>
      ⟨e.symm q, hq, e.apply_symm_apply q⟩
  obtain ⟨F, K, hK, hKU, hFc, hF0, hF1, hout'⟩ := hH
  let Φ : C(I × Canon.manifoldBoundary n X, Canon.manifoldBoundary n X) :=
    ⟨fun p => F p.1 p.2, hFc⟩
  have hbij : ∀ t, Bijective fun p => Φ (t, p) := fun t => (F t).bijective
  have hΦ0 : ∀ p, Φ (0, p) = p := fun p => DFunLike.congr_fun hF0 p
  have hΦ1 : ∀ p, Φ (1, p) = H p := fun p => DFunLike.congr_fun hF1 p
  have hout : ∀ t, ∀ p ∉ K, Φ (t, p) = p := hout'
  -- the height of the collar that stays in the neighbourhood
  obtain ⟨u, v, -, hv, hKu, hv0, huv⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := (0 : I))) (hN.preimage hk.continuous) (by
      rintro ⟨p, s⟩ ⟨hp, rfl : s = 0⟩
      show k (p, 0) ∈ N
      rw [hk0]
      exact hUN p (hKU hp))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv _ (hv0 rfl)
  set ε := min δ 1 with hεdef
  have hε : 0 < ε := lt_min hδ one_pos
  let c : C(I, I) := ⟨fun s => projIcc 0 1 zero_le_one (1 - (s : ℝ) / ε), by fun_prop⟩
  have hc0 : c 0 = 1 := Subtype.ext (by simp [c])
  have hc : ∀ s : I, ε ≤ s → c s = 0 := fun s hs =>
    projIcc_of_le_left zero_le_one (sub_nonpos.2 ((one_le_div hε).2 hs))
  -- the motion of the collar
  let g : Canon.manifoldBoundary n X × I → Canon.manifoldBoundary n X × I :=
    fun q => (Φ (c q.2, q.1), q.2)
  have hg : Bijective g := by
    refine ⟨fun q r h => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp only [g] at h1 h2
      rw [h2] at h1
      exact Prod.ext ((hbij _).1 h1) h2
    · obtain ⟨p, hp⟩ := (hbij (c q.2)).2 q.1
      exact ⟨(p, q.2), Prod.ext hp rfl⟩
  let f : X → X := extend k (k ∘ g) id
  have hf : ∀ q, f (k q) = k (g q) := fun q => hk.injective.extend_apply _ _ q
  have hf' : ∀ x, x ∉ range k → f x = x := fun x hx => extend_apply' _ _ _ hx
  have hfix : ∀ q : Canon.manifoldBoundary n X × I, (q.1 ∉ K ∨ ε ≤ q.2) → g q = q := fun q h => by
    refine Prod.ext ?_ rfl
    show Φ (c q.2, q.1) = q.1
    rcases h with h | h
    · exact hout _ _ h
    · rw [hc _ h, hΦ0]
  have hcont : Continuous f := by
    rw [← continuousOn_univ, show (univ : Set X) = range k ∪ (k '' {q | (q.2 : ℝ) < 1})ᶜ from
      (eq_univ_of_forall fun x => (em (x ∈ range k)).imp id fun h h' =>
        h (image_subset_range _ _ h')).symm]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr fun x hx => ?_)
      hk.isClosed_range hop.isClosed_compl
    · rw [← image_univ]
      refine (hk.isInducing.continuousOn_image_iff).2 (Continuous.continuousOn ?_)
      rw [show f ∘ k = k ∘ g from funext hf]
      exact hk.continuous.comp ((Φ.continuous.comp
        ((c.continuous.comp continuous_snd).prodMk continuous_fst)).prodMk continuous_snd)
    · by_cases hx' : x ∈ range k
      · obtain ⟨q, rfl⟩ := hx'
        rw [hf, hfix q (Or.inr ?_), id]
        exact (min_le_right _ _).trans (not_lt.1 fun h => hx ⟨q, h, rfl⟩)
      · exact hf' x hx'
  have hfbij : Bijective f := by
    refine ⟨fun x y h => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ range k <;> by_cases hy : y ∈ range k
      · obtain ⟨q, rfl⟩ := hx
        obtain ⟨r, rfl⟩ := hy
        rw [hf, hf] at h
        rw [hg.1 (hk.injective h)]
      · obtain ⟨q, rfl⟩ := hx
        rw [hf, hf' y hy] at h
        exact absurd ⟨_, h⟩ hy
      · obtain ⟨r, rfl⟩ := hy
        rw [hf' x hx, hf] at h
        exact absurd ⟨_, h.symm⟩ hx
      · rwa [hf' x hx, hf' y hy] at h
    · by_cases hx : x ∈ range k
      · obtain ⟨q, rfl⟩ := hx
        obtain ⟨r, rfl⟩ := hg.2 q
        exact ⟨k r, hf r⟩
      · exact ⟨x, hf' x hx⟩
  refine ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfbij), fun p => ?_,
    fun x hx => ?_⟩
  · show f p = H p
    conv_lhs => rw [← hk0 p, hf]
    show k (Φ (c 0, p), 0) = H p
    rw [hc0, hΦ1, hk0]
  · show f x = x
    by_cases hx' : x ∈ range k
    · obtain ⟨q, rfl⟩ := hx'
      rw [hf, hfix q (Classical.or_iff_not_imp_left.2 fun hq => not_lt.1 fun hs => hx ?_)]
      refine huv ⟨hKu (not_not.1 hq), hball ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, show ((0 : I) : ℝ) = 0 from rfl, sub_zero,
        abs_of_nonneg q.2.2.1]
      exact hs.trans_le (min_le_left _ _)
    · exact hf' x hx'

end LowDimensionalTopology
