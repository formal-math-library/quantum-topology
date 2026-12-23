/-
General position in the interior of a manifold with boundary.
-/
import Canon.Lemmas.Manifold.FundamentalChainSplit
import Canon.Lemmas.Manifold.InteriorManifold

/-!
# General position in the interior of a manifold with boundary

Let `Φ` be a smooth map of a manifold `W` with boundary to a manifold, and let it be transverse to a
map `i` at the interior points of `W`.  A locally finite chain of `W` whose boundary lies in the
boundary of `W` is moved into general position: up to the boundary of a locally finite chain, it is
the sum of a chain near the boundary of `W` and of one whose image under `Φ` is transverse to `i`.

## Main results

* `Manifold.exists_transverse_add_add_boundary`: general position in the interior.
-/

open AlgebraicTopology CategoryTheory Function Set Simplicial Topology
open scoped ContDiff Manifold

universe u

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}

/-- The simplices of the image of a locally finite chain are the images of its simplices. -/
theorem exists_of_locallyFinitePush_ne_zero {f : C(X, Y)} {hf : IsProperMap f}
    {c : locallyFiniteChains X k} {t : (TopCat.toSSet.obj (TopCat.of Y)) _⦋k⦌}
    (ht : (locallyFinitePush k hf c).1 t ≠ 0) : ∃ s, c.1 s ≠ 0 ∧ singularSimplexMap k f s = t := by
  obtain ⟨s, hs, h⟩ := exists_of_extendChainMap_ne_zero ht
  rw [singularChainPush_single] at h
  exact ⟨s, hs, by_contra fun h' => h (Finsupp.single_eq_of_ne' h')⟩

/-- A chain lies in the preimage of a set if its image lies in the set. -/
theorem mem_preimage_of_locallyFinitePush_mem {f : C(X, Y)} {hf : IsProperMap f}
    (hf' : Injective f) {c : locallyFiniteChains X k} {S : Set Y}
    (hc : locallyFinitePush k hf c ∈ locallyFiniteChainsIn S k) :
    c ∈ locallyFiniteChainsIn (f ⁻¹' S) k := fun s hs t => by
  have h := hc (singularSimplexMap k f s) (by rwa [locallyFinitePush_apply hf hf']) t
  rwa [toMap_singularSimplexMap] at h

end AlgebraicTopology

namespace Manifold

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] [SigmaCompactSpace W]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F HM M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [SecondCountableTopology M] {k : ℕ}

/-- **General position in the interior.** Let the smooth map `Φ` of a manifold with boundary be
transverse to `i` at interior points, and let `O` be a neighbourhood of the boundary.  Up to the
boundary of a locally finite chain, every locally finite chain whose boundary lies in that of the
manifold is the sum of a chain in `O` and of a chain of the interior whose simplices are transverse
to `i`, after `Φ`, on all their faces if they meet `i`. -/
theorem exists_transverse_add_add_boundary {Φ : W → X} (hΦ : ContMDiff I 𝓘(ℝ, E) ∞ Φ)
    {i : M → X} (hi : ContMDiff IM 𝓘(ℝ, E) ∞ i) (hΦi : ∀ x, I.IsInteriorPoint x → ∀ m, Φ x = i m →
      Surjective (sumDeriv I IM 𝓘(ℝ, E) Φ i x m)) (hiL : IsClosed (range i)) {O : Set W}
    (hO : IsOpen O) (hOW : I.boundary W ⊆ O) {c : locallyFiniteChains W (k + 2)}
    (hc : locallyFiniteBoundary (k + 1) c ∈ locallyFiniteChainsIn (I.boundary W) (k + 1)) :
    ∃ c₁ ∈ locallyFiniteChainsIn O (k + 2), ∃ c₂ ∈ locallyFiniteChainsIn (I.boundary W)ᶜ (k + 2),
      ∃ d, c = c₁ + c₂ + locallyFiniteBoundary (k + 2) d ∧
        ∀ s, c₂.1 s ≠ 0 → SimplexMeets s (Φ ⁻¹' range i) →
          IsTransverseSimplex E IM i (Φ ∘ SingularSimplex.toMap s) := by
  have : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional I
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology W := ChartedSpace.secondCountable_of_sigmaCompact H W
  obtain ⟨G₁, hG₁, hBG₁, hG₁O⟩ :=
    normal_exists_closure_subset (I.isClosed_boundary (n := ∞) (by simp)) hO hOW
  obtain ⟨a₁, ha₁O, a₂, ha₂G, d₀, rfl⟩ := exists_eq_add_add_boundary isClosed_closure hO hG₁O
    (fun s hs t => subset_closure (hBG₁ (hc s hs t)))
  have hbd : locallyFiniteBoundary (k + 1) a₂ ∈
      locallyFiniteChainsIn (O ∩ (closure G₁)ᶜ) (k + 1) := by
    rw [map_add, map_add, locallyFiniteBoundary_boundary, add_zero] at hc
    have h1 : locallyFiniteBoundary (k + 1) a₂ ∈ locallyFiniteChainsIn O (k + 1) := by
      rw [← add_sub_cancel_left (locallyFiniteBoundary (k + 1) a₁)
        (locallyFiniteBoundary (k + 1) a₂)]
      exact sub_mem (fun s hs t => hOW (hc s hs t)) (locallyFiniteBoundary_mem ha₁O)
    exact fun s hs t => ⟨h1 s hs t, locallyFiniteBoundary_mem ha₂G s hs t⟩
  -- the interior, and a closed part of it
  obtain ⟨U, _, _, _, _, ι, hι, hιo, hιr⟩ := exists_interiorManifold I W
  have : SecondCountableTopology U := hιo.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace E₀ U
  let f : C((G₁ᶜ : Set W), W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf : IsClosedEmbedding f := hG₁.isClosed_compl.isClosedEmbedding_subtypeVal
  have hfU (x : (G₁ᶜ : Set W)) : ∃ y, ι y = x := by
    change (x : W) ∈ range ι
    rw [hιr]
    exact by_contra fun h =>
      x.2 (hBG₁ ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 h))
  choose g₀ hg₀ using hfU
  let g : C((G₁ᶜ : Set W), U) := ⟨g₀, hιo.isEmbedding.continuous_iff.2
    (continuous_subtype_val.congr fun x => (hg₀ x).symm)⟩
  have hιg (x : (G₁ᶜ : Set W)) (S : Set W) : g x ∈ ι ⁻¹' S ↔ f x ∈ S := by
    change ι (g₀ x) ∈ S ↔ (x : W) ∈ S
    rw [hg₀]
  have hgr : range g = ι ⁻¹' G₁ᶜ := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => hx ▸ (hιg x _).2 x.2, fun h => ⟨⟨ι y, h⟩, hιo.injective (hg₀ _)⟩⟩
  have hg : IsClosedEmbedding g :=
    ⟨.of_comp g.continuous hιo.continuous (by convert hf.isEmbedding using 1; exact funext hg₀),
      hgr ▸ hG₁.isClosed_compl.preimage hιo.continuous⟩
  have hfg {S : Set W} {n : ℕ} {b : locallyFiniteChains (G₁ᶜ : Set W) n}
      (hb : locallyFinitePush n hf.isProperMap b ∈ locallyFiniteChainsIn S n) :
      locallyFinitePush n hg.isProperMap b ∈ locallyFiniteChainsIn (ι ⁻¹' S) n :=
    locallyFinitePush_mem _ (fun x hx => (hιg x S).2 hx)
      (mem_preimage_of_locallyFinitePush_mem hf.injective hb)
  have hgf {S : Set W} {n : ℕ} {b : locallyFiniteChains (G₁ᶜ : Set W) n}
      (hb : locallyFinitePush n hg.isProperMap b ∈ locallyFiniteChainsIn (ι ⁻¹' S) n) :
      locallyFinitePush n hf.isProperMap b ∈ locallyFiniteChainsIn S n :=
    locallyFinitePush_mem _ (fun x hx => (hιg x S).1 hx)
      (mem_preimage_of_locallyFinitePush_mem hg.injective hb)
  have hlift {n : ℕ} {b : locallyFiniteChains U n}
      (hb : b ∈ locallyFiniteChainsIn (ι ⁻¹' (closure G₁)ᶜ) n) :
      ∃ b', locallyFinitePush n hg.isProperMap b' = b :=
    exists_locallyFinitePush_eq hg fun s hs t => hgr ▸ fun h => hb s hs t (subset_closure h)
  obtain ⟨b, hb⟩ := exists_locallyFinitePush_eq hf (c := a₂) fun s hs t =>
    ⟨⟨_, fun h => ha₂G s hs t (subset_closure h)⟩, rfl⟩
  -- general position in the interior
  have hΨ : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E) ∞ (Φ ∘ ι) := hΦ.comp hι.contMDiff
  have hΨi (x : U) (m : M) (hxm : Φ (ι x) = i m) :
      Surjective (sumDeriv 𝓘(ℝ, E₀) IM 𝓘(ℝ, E) (Φ ∘ ι) i x m) := fun e => by
    obtain ⟨⟨v, u⟩, hvu⟩ := hΦi (ι x) (hιr.le (mem_range_self x)) m hxm e
    obtain ⟨v', hv'⟩ := (hι.mfderivToContinuousLinearEquiv (by simp) x).surjective v
    refine ⟨(v', u), Eq.trans ?_ hvu⟩
    rw [sumDeriv, sumDeriv, LinearMap.coprod_apply, LinearMap.coprod_apply,
      mfderiv_comp x (hΦ.mdifferentiableAt (by simp)) (hι.mdifferentiable (by simp) x)]
    exact congrArg (· + _) (congrArg (mfderiv I 𝓘(ℝ, E) Φ (ι x)) hv')
  have h1 : IsOpen (ι ⁻¹' (closure G₁)ᶜ) := isClosed_closure.isOpen_compl.preimage hιo.continuous
  obtain ⟨β, e, he, hβ, -, heβ⟩ := exists_transverse_locallyFiniteChain_of_transverse hΨ hi hΨi hiL
    ((hO.preimage hιo.continuous).inter h1) (c := locallyFinitePush (k + 1) hg.isProperMap
      (locallyFiniteBoundary (k + 1) b)) (hfg (by rwa [← locallyFiniteBoundary_push, hb]))
    fun s hs => by
      rw [locallyFiniteBoundary_push, locallyFiniteBoundary_boundary, map_zero] at hs
      exact (hs rfl).elim
  obtain ⟨e, rfl⟩ := hlift fun s hs t => (he s hs t).2
  have h2 : locallyFiniteBoundary (k + 1) (locallyFinitePush (k + 2) hg.isProperMap (b + e)) =
      β := by
    rw [map_add, map_add, heβ, locallyFiniteBoundary_push, add_sub_cancel]
  obtain ⟨γ, d, hd, hγ, -, hdγ⟩ := exists_transverse_locallyFiniteChain_of_transverse hΨ hi hΨi hiL
    h1 (c := locallyFinitePush (k + 2) hg.isProperMap (b + e)) (by
      rw [map_add]
      exact add_mem (hfg (hb ▸ ha₂G)) fun s hs t => (he s hs t).2) (h2 ▸ hβ)
  obtain ⟨d, rfl⟩ := hlift hd
  have h3 : γ = locallyFinitePush (k + 2) hg.isProperMap
      (b + e + locallyFiniteBoundary (k + 2) d) := by
    rw [map_add, ← locallyFiniteBoundary_push, hdγ, add_sub_cancel]
  refine ⟨a₁ - locallyFinitePush (k + 2) hf.isProperMap e,
    sub_mem ha₁O (hgf fun s hs t => (he s hs t).1),
    locallyFinitePush (k + 2) hf.isProperMap (b + e + locallyFiniteBoundary (k + 2) d),
    locallyFinitePush_mem _ (S := univ) (fun x _ hx => x.2 (hBG₁ hx)) fun _ _ _ => mem_univ _,
    d₀ - locallyFinitePush (k + 3) hf.isProperMap d, ?_, fun s hs ⟨t, ht⟩ => ?_⟩
  · rw [← hb, map_add, map_add, map_sub, locallyFiniteBoundary_push]
    abel
  · obtain ⟨m, hm⟩ := ht
    obtain ⟨r, hr, rfl⟩ := exists_of_locallyFinitePush_ne_zero hs
    have h4 := hγ (singularSimplexMap (k + 2) g r) (by
      rwa [h3, locallyFinitePush_apply hg.isProperMap hg.injective])
    have h5 : (Φ ∘ ι) ∘ SingularSimplex.toMap (singularSimplexMap (k + 2) g r) =
        Φ ∘ SingularSimplex.toMap (singularSimplexMap (k + 2) f r) := by
      rw [toMap_singularSimplexMap, toMap_singularSimplexMap]
      exact funext fun p => congrArg Φ (hg₀ _)
    exact h5 ▸ (h4 ⟨t, m, hm.trans (congrFun h5 t).symm⟩).2

end Manifold
