/-
The pages of limits of solutions whose zeros stay near a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageTuple
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaysNear
import Canon.Lemmas.SymmetricProduct.NearTuples

/-!
# Pages near a disc

The zeros of a sequence of solutions for one field of the plug may stay near a holomorphic disc, at
all times, apart from a small disc about the basepoint. Then so do the pages of its limits.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_exists_near`
-/

open Complex EmbeddedContact Filter FloerAnalysis HeegaardFloer Manifold Metric Set
open SymmetricProductSpace Topology Uniformity
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}
  [RiemannSurface S] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace S] [ConnectedSpace S]

open Classical in
/-- **The pages near a disc.** If the zeros of a sequence stay near a disc, the pages of the limits
of moved sequences are given by holomorphic maps to the symmetric product near the moved disc. -/
theorem exists_forall_exists_near (hD : IsPlugDiagram a b c T)
    {O : Set (SymmetricProductSpace S g × SymmetricProductSpace S g)}
    (hO : O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g))) :
    ∃ O₁ ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)), ∃ r ∈ Ioc (0 : ℝ) 1,
      ∀ (thin : Set (S × ℝ)) (F : PlugField o ι a b c thin T L) (P : PathSequence o)
        (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (ε s₀ : ℝ)
        (W : Fin g ⊕ Fin g → Set S) (Z : Set M), P.StaysNear F u ε r s₀ O₁ W Z → ε ∈ Ioo 0 (1 / 8) →
        (∀ j, Disjoint (W j) (c.symm '' closedBall 0 1)) →
      ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ) (A : Set M) (D : ℝ) (N : ℂ → S → ℕ∞)
        (B E : ℂ → ℂ → ℕ∞), IsFieldSequence F A ε D ((P.comp hφ).shift s) →
        HasFieldLimit ((P.comp hφ).shift s) F ε N B E →
      ∀ (ε₁ : ℝ) (y : SymmetricProductSpace S g) (l : ℕ) (R : ℝ), F.IsFine ε₁ →
        y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) → l < T →
        (∀ t, ∀ᶠ n in atTop, ∀ t' ∈ Ioo R t, IsNearLabel ((P.comp hφ).shift s) F ε₁ y l n t') →
      ∀ q : ℂ → SymmetricProductSpace S g,
        (∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) →
          Tendsto (fun n => stripForm u (ζ.re, ζ.im + s n)) atTop (𝓝 (q ζ))) →
      ∃ U : ℂ → SymmetricProductSpace S g, ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) →
        (ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ ∧
          ∀ p ≠ c.symm 0, N ζ p = (points (U ζ)).count p) ∧
        (ζ.re ∈ Icc s₀ (1 - s₀) → (U ζ, q ζ) ∈ O) ∧
        (ζ.re < s₀ → U ζ ∈ SymmetricProductSpace.mk '' univ.pi fun j => W (.inr j)) ∧
        (1 - s₀ < ζ.re → U ζ ∈ SymmetricProductSpace.mk '' univ.pi fun j => W (.inl j)) := by
  have : CompactSpace (SymmetricProductSpace S g) :=
    mk_surjective.compactSpace isQuotientMap_mk.continuous
  let := uniformSpaceOfCompactR1 (γ := SymmetricProductSpace S g)
  rw [nhdsSet_diagonal_eq_uniformity] at hO
  obtain ⟨O₂, hO₂, hOO⟩ := comp_mem_uniformity_sets hO
  obtain ⟨O₁, hO₁, hO₁c, hO₁₂⟩ := mem_uniformity_isClosed hO₂
  have hO₁' := hO₁
  rw [← nhdsSet_diagonal_eq_uniformity] at hO₁'
  obtain ⟨V, hV, hVO⟩ := exists_mem_nhds_forall_count_eq (c.symm 0) hO₁'
  have h0 : (0 : ℂ) ∈ c.target := hD.closedBall_subset (by simp)
  obtain ⟨r, hr, hrV⟩ :=
    nhds_basis_closedBall.mem_iff.1 ((c.symm.continuousAt h0).preimage_mem_nhds hV)
  refine ⟨O₁, hO₁', min r 1, ⟨lt_min hr one_pos, min_le_right _ _⟩, ?_⟩
  intro thin F P u ε s₀ W Z hP hε hW φ hφ s A D N B E h hL ε₁ y l R hF hy hl hn q hq
  have hN := hP.exists_tuple φ hφ s N hL.page
  have hr1 : c.symm '' closedBall 0 (min r 1) ⊆ c.symm '' closedBall 0 1 :=
    image_mono (closedBall_subset_closedBall (min_le_right _ _))
  have h2 : (2 : ℂ) ∈ c.target := hD.closedBall_subset (by simp)
  have h3 : c.symm 2 ∉ c.symm '' closedBall 0 1 := by
    rintro ⟨z, hz, h⟩
    have hz1 : z ∈ c.target :=
      hD.closedBall_subset (closedBall_subset_closedBall one_le_two hz)
    rw [c.symm.injOn hz1 h2 h] at hz
    norm_num at hz
  obtain ⟨U, hU⟩ := hL.exists_contMDiffAt hD h hε hF hy hl hn fun ζ hζ => by
    obtain ⟨v, hv, -⟩ := hN ζ hζ
    refine ⟨c.symm 2, fun h4 => h3 ⟨0, by simp, h4.symm⟩, ?_⟩
    rw [hv _ fun h4 => h3 (hr1 h4)]
    exact ENat.natCast_ne_top _
  refine ⟨U, fun ζ hζ => ⟨hU ζ hζ, ?_⟩⟩
  obtain ⟨v, hv, hv1, hv2, hv3⟩ := hN ζ hζ
  have h4 (p : S) (hp : p ∉ c.symm '' closedBall 0 (min r 1)) :
      (points (U ζ)).count p = (points v).count p := by
    have h5 := hv p hp
    rw [(hU ζ hζ).2 p fun h6 => hp ⟨0, by simpa using hr.le, h6.symm⟩] at h5
    exact_mod_cast h5
  have h5 {W' : Fin g → Set S} (hW' : ∀ j, Disjoint (W' j) (c.symm '' closedBall 0 1))
      (hvW : v ∈ SymmetricProductSpace.mk '' univ.pi W') :
      U ζ ∈ SymmetricProductSpace.mk '' univ.pi W' := by
    suffices h6 : U ζ = v by rwa [h6]
    obtain ⟨p, p', hp, hp', h6⟩ := exists_mk_eq_of_count_eq h4
    rw [← hp, ← hp']
    refine congrArg _ (funext fun i => (h6 i).resolve_right fun h7 => ?_)
    obtain ⟨x, hx, hx'⟩ := hvW
    have h8 : p' i ∈ points v := hp' ▸ mem_points_mk.2 ⟨i, rfl⟩
    rw [← hx'] at h8
    obtain ⟨j, hj⟩ := mem_points_mk.1 h8
    exact (hW' j).notMem_of_mem_left (hx j trivial) (hj ▸ hr1 h7.2)
  refine ⟨fun h6 => hOO ⟨v, hO₁₂ (hVO _ _ fun p hp => h4 p fun h7 => hp ?_),
    hO₁₂ (hO₁c.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds (hq ζ hζ)) (hv1 h6))⟩,
    fun h6 => h5 (fun j => hW _) (hv2 h6), fun h6 => h5 (fun j => hW _) (hv3 h6)⟩
  obtain ⟨z, hz, rfl⟩ := h7
  exact hrV (closedBall_subset_closedBall (min_le_left _ _) hz)

end SeibergWitten.HeegaardPlug
