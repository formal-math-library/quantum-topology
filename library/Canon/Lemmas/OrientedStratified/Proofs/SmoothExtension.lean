/-
Smooth structures on oriented topological manifolds of dimension at most three.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.Proofs.StratumSmoothing
import Canon.Lemmas.OrientedStratified.SmoothExtension
import Canon.Lemmas.OrientedStratified.Topological

/-!
# Extension of smooth structures in dimension at most three

## Main results

* `Manifold.exists_homeomorph_isLocalDiffeomorph`: a homeomorphism of a bounded open set of `ℝ^j`
  onto a smooth manifold becomes a local diffeomorphism after a homeomorphism of `ℝ^j`.
* `MaximalAtlas.exists_smooth`: smooth families of oriented charts lie in smooth oriented atlases.
-/

open Set Filter Topology TopologicalSpace SignedModel OrientedStratified Metric DecompositionSpace
open scoped ContDiff Manifold

universe u

namespace Manifold

/-- A homeomorphism of a closed set that rests on the points that are not inside extends by the
identity. -/
theorem exists_homeomorph_extend {E : Type*} [TopologicalSpace E] {B : Set E} (hB : IsClosed B)
    (f : B ≃ₜ B) (hf : ∀ x : B, (x : E) ∉ interior B → f x = x) :
    ∃ T : E ≃ₜ E, (∀ x : B, T x = f x) ∧ ∀ x ∉ B, T x = x := by
  classical
  let F (f : B ≃ₜ B) (x : E) : E := if h : x ∈ B then f ⟨x, h⟩ else x
  have hF : ∀ (f : B ≃ₜ B) (x : B), F f x = f x := fun f x => dif_pos x.2
  have hF' : ∀ (f : B ≃ₜ B), ∀ x ∉ B, F f x = x := fun f x hx => dif_neg hx
  have hc : ∀ f : B ≃ₜ B, (∀ x : B, (x : E) ∉ interior B → f x = x) → Continuous (F f) := by
    intro f hf
    rw [← continuousOn_univ, ← union_compl_self B]
    refine (ContinuousOn.union_of_isClosed ?_ ?_ hB isClosed_closure).mono
      (union_subset_union_right B subset_closure)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp f.continuous).congr fun x => (hF f x).symm
    · refine continuousOn_id.congr fun x hx => ?_
      rw [closure_compl] at hx
      by_cases hxB : x ∈ B
      · exact (hF f ⟨x, hxB⟩).trans (congrArg Subtype.val (hf ⟨x, hxB⟩ hx))
      · exact hF' f x hxB
  have hinv : ∀ (f : B ≃ₜ B) x, F f.symm (F f x) = x := fun f x => by
    by_cases hx : x ∈ B
    · rw [hF f ⟨x, hx⟩, hF, f.symm_apply_apply]
    · rw [hF' f x hx, hF' _ x hx]
  exact ⟨⟨⟨F f, F f.symm, hinv f, hinv f.symm⟩, hc f hf, hc f.symm fun x hx =>
    f.symm_apply_eq.2 (hf x hx).symm⟩, hF f, hF' f⟩

/-- **Smoothing a bounded open set.**  A homeomorphism of a bounded open set of `ℝ^j`, `j ≤ 3`, onto
a smooth manifold becomes a local diffeomorphism after a homeomorphism of `ℝ^j` that rests on the
other points. -/
theorem exists_homeomorph_isLocalDiffeomorph {j : ℕ} (hj : j ≤ 3)
    (N : Opens (EuclideanSpace ℝ (Fin j))) {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin j)) S] [IsManifold (𝓡 j) ∞ S] (b : N ≃ₜ S)
    (hN : Bornology.IsBounded (N : Set (EuclideanSpace ℝ (Fin j)))) :
    ∃ (T : EuclideanSpace ℝ (Fin j) ≃ₜ EuclideanSpace ℝ (Fin j)) (hT : ∀ x ∈ N, T x ∈ N),
      (∀ x ∉ N, T x = x) ∧ IsLocalDiffeomorph (𝓡 j) (𝓡 j) ∞ fun x : N => b ⟨T x, hT x x.2⟩ := by
  rcases (N : Set (EuclideanSpace ℝ (Fin j))).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · exact ⟨.refl _, fun _ hx => hx, fun _ _ => rfl, fun x => (h0.subset x.2).elim⟩
  obtain ⟨r, hr⟩ := hN.subset_closedBall 0
  -- the open set as a stratum of a ball
  let X := closedBall (0 : EuclideanSpace ℝ (Fin j)) r
  let D : Unit → Set X := fun _ => Subtype.val ⁻¹' N
  have hX : CompactSpace X := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hDo : IsOpen (D ()) := N.isOpen.preimage continuous_subtype_val
  let κ : D () ≃ₜ N :=
    { toFun := fun x => ⟨x, x.2⟩
      invFun := fun x => ⟨⟨x, hr x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hκ : IsOpenEmbedding (Subtype.val ∘ κ) :=
    N.isOpen.isOpenEmbedding_subtypeVal.comp κ.isOpenEmbedding
  have : Nonempty (D ()) := ⟨κ.symm ⟨x₀, hx₀⟩⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin j)) (D ()) := hκ.singletonChartedSpace
  have _ : IsManifold (𝓡 j) ∞ (D ()) := hκ.isManifold_singleton
  have hκs : IsLocalDiffeomorph (𝓡 j) (𝓡 j) ∞ κ := fun w =>
    .of_comp_left κ.continuous.continuousAt (isLocalDiffeomorph_subtype_val N (κ w))
      ((partialDiffeomorphOfChartSymm (chartAt _ w)
        (IsManifold.chart_mem_maximalAtlas w)).symm.isLocalDiffeomorphAt (𝓡 j) (𝓡 j) ∞
          (mem_chart_source _ w))
  have hloc : ∀ x ∈ D (), IsProductAlong (D ()) D x := fun x hx => ⟨N, Unit, inferInstance,
    inferInstance, fun q => κ.symm q.1, (), hDo.isOpenEmbedding_subtypeVal.comp
      (κ.symm.isOpenEmbedding.comp (Homeomorph.prodPUnit _).isOpenEmbedding), ⟨(⟨x, hx⟩, ()), rfl⟩,
    fun u _ => iff_of_true u.2 rfl, fun _ u v _ => iff_of_true u.2 v.2⟩
  obtain ⟨Φ, hΦ, hs⟩ := exists_isotopy_isLocalDiffeomorph_stratum hj
    (e := fun x : X => WithLp.ofLp x.1) ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
    ((WithLp.ofLp_injective 2).comp Subtype.val_injective) (κ.trans b) (F := (D ())ᶜ) (A := ∅)
    (P := ∅) hDo.isClosed_compl (by rw [union_compl_self]; exact isClosed_univ)
    disjoint_compl_right hloc isClosed_empty isClosed_empty (empty_subset _)
    fun x hx => hx.elim
  have hΦN : ∀ x ∉ D (), Φ.slice 1 x = x := fun x hx => Φ.slice_of_notMem 1 (by simpa using hx)
  obtain ⟨T, hT, hTo⟩ := exists_homeomorph_extend isClosed_closedBall (Φ.slice 1) fun x hx =>
    hΦN x fun h => hx (interior_maximal hr N.isOpen h)
  have hTN : ∀ x ∈ N, T x ∈ N := fun x hx => by
    have : Φ.slice 1 ⟨x, hr hx⟩ ∈ D () := (hΦ 1 () _).2 hx
    rw [hT ⟨x, hr hx⟩]
    exact this
  refine ⟨T, hTN, fun x hx => ?_, fun x => ?_⟩
  · by_cases h : x ∈ X
    · exact (hT ⟨x, h⟩).trans (congrArg Subtype.val (hΦN ⟨x, h⟩ hx))
    · exact hTo x h
  · refine isLocalDiffeomorphAt_of_comp_right (j := κ) (w := κ.symm x) (hκs _) ?_
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hs (κ.symm x)) (.of_forall fun w => ?_)
    exact congrArg b (Subtype.ext (hT w.1).symm)

end Manifold

namespace MaximalAtlas

variable {j : ℕ} {X : Type u} {V : Type*} [TopologicalSpace X] [TopologicalSpace V]

/-- A smooth atlas of oriented charts determines the oriented topological manifold. -/
theorem topological_eq {s : MaximalAtlas (smoothGroupoid (fullSpace j)) X}
    {o : MaximalAtlas (degreeGroupoid (fullSpace j)) X} (h : s.charts ⊆ o.charts) :
    s.topological = o :=
  MaximalAtlas.ext (Set.ext fun e => ⟨fun he => o.mem_of_cover h s.exists_mem_source he,
    fun he f hf => o.compatible e he f (h hf)⟩)

/-- **Extension of smooth structures in dimension at most three.**  A smooth family of oriented
charts of an oriented topological manifold lies in a smooth oriented atlas. -/
theorem exists_smooth (hj : j ≤ 3) (o : MaximalAtlas (degreeGroupoid (fullSpace j)) X)
    {𝒜 : Set (OpenPartialHomeomorph X (SignedModel (fullSpace j)))} (h𝒜o : 𝒜 ⊆ o.charts)
    (h𝒜 : ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, e.symm ≫ₕ e' ∈ smoothGroupoid (fullSpace j)) :
    ∃ s : MaximalAtlas (smoothGroupoid (fullSpace j)) X, 𝒜 ⊆ s.charts ∧ s.topological = o := by
  obtain ⟨s, hs, hso⟩ := exists_smooth_of_subset (fun N _ _ _ _ b hN =>
    Manifold.exists_homeomorph_isLocalDiffeomorph hj N b hN) o h𝒜o h𝒜
  exact ⟨s, hs, topological_eq hso⟩

/-- **Extension of a smooth structure from an open piece.**  An oriented smooth structure of an open
piece of an oriented topological manifold of dimension at most three extends to the manifold. -/
theorem exists_smooth_of_isOpenEmbedding (hj : j ≤ 3)
    (o : MaximalAtlas (degreeGroupoid (fullSpace j)) X)
    (t : MaximalAtlas (smoothGroupoid (fullSpace j)) V) {f : V → X} (hf : IsOpenEmbedding f)
    (hfo : ∀ y, t.topological.IsIsoAt o f y) :
    ∃ s : MaximalAtlas (smoothGroupoid (fullSpace j)) X, s.topological = o ∧
      ∀ y, t.IsIsoAt s f y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · obtain ⟨s, -, hs⟩ := exists_smooth hj o (empty_subset _) fun _ h => h.elim
    exact ⟨s, hs, hV.elim⟩
  let ψ := hf.toOpenPartialHomeomorph f
  have hψ : ∀ y, ψ.symm (f y) = y := fun y => ψ.left_inv (show y ∈ ψ.source from trivial)
  have h₁ : (fun c => ψ.symm ≫ₕ c) '' t.charts ⊆ o.charts := by
    rintro _ ⟨c, hc, rfl⟩
    refine o.mem_of_compatible _ fun d hd => StructureGroupoid.mem_of_eventuallyEq fun p hp => ?_
    have hpc : p ∈ c.target := hp.1.1
    have hpd : f (c.symm p) ∈ d.source := hp.2
    obtain ⟨c₀, hc₀, e₀, he₀, hy, hm, heq⟩ := hfo (c.symm p)
    have h₀ : ∀ z ∈ c₀.source, e₀.symm (c₀ z) = f z := fun z hz => by
      rw [← heq hz]
      exact e₀.left_inv (hm hz)
    refine ⟨(c.symm ≫ₕ c₀) ≫ₕ (e₀.symm ≫ₕ d), StructureGroupoid.trans _
      (t.topological.compatible c (t.subset_topological hc) c₀ hc₀) (o.compatible e₀ he₀ d hd),
      ⟨⟨hpc, hy⟩, ?_, ?_⟩, ?_⟩
    · change c₀ (c.symm p) ∈ e₀.target
      rw [← heq hy]
      exact e₀.map_source (hm hy)
    · change e₀.symm (c₀ (c.symm p)) ∈ d.source
      rwa [h₀ _ hy]
    · filter_upwards [(c.symm.continuousAt hpc).preimage_mem_nhds (c₀.open_source.mem_nhds hy)]
        with q hq
      exact congrArg d (h₀ _ hq).symm
  have h₂ : ∀ e ∈ (fun c => ψ.symm ≫ₕ c) '' t.charts, ∀ e' ∈ (fun c => ψ.symm ≫ₕ c) '' t.charts,
      e.symm ≫ₕ e' ∈ smoothGroupoid (fullSpace j) := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
    refine StructureGroupoid.mem_of_eventuallyEq fun p hp => ⟨_, t.compatible c hc c' hc', ?_, ?_⟩
    · have h := hp.2.2
      change ψ.symm (f (c.symm p)) ∈ c'.source at h
      rw [hψ] at h
      exact ⟨hp.1.1, h⟩
    · exact .of_forall fun q => congrArg c' (hψ (c.symm q))
  obtain ⟨s, hts, hs⟩ := exists_smooth hj o h₁ h₂
  refine ⟨s, hs, fun y => ?_⟩
  obtain ⟨c, hc, hy⟩ := t.exists_mem_source y
  refine ⟨c, hc, _, hts (mem_image_of_mem _ hc), hy, fun z hz =>
    ⟨ψ.map_source (show z ∈ ψ.source from trivial), ?_⟩, fun z _ => congrArg c (hψ z)⟩
  change ψ.symm (f z) ∈ c.source
  rwa [hψ]

end MaximalAtlas

namespace OrientedStratified.Stratification

/-- **Smooth structures on all strata.**  Let the strata of a space with a filtration be oriented
topological manifolds of dimension at most three, and let an open piece be a manifold with smooth
oriented strata.  Then all strata have smooth structures that extend those of the piece. -/
theorem exists_strataAtlas {n : ℕ} (hn : n ≤ 3) {U V : Type u} [TopologicalSpace U] [T2Space U]
    [SecondCountableTopology U] [TopologicalSpace V] {F : ℕ → Set U} (hF : Monotone F)
    (hFn : F n = univ) (a : MaximalAtlas (degreeGroupoid (fullSpace n)) U)
    (o : ∀ j, MaximalAtlas (degreeGroupoid (fullSpace j)) (stratumOf F j))
    (T : Stratification fullSpace n V) {f : V → U} (hf : IsOpenEmbedding f)
    (hfF : ∀ j y, f y ∈ F j ↔ y ∈ T.skeleton j) (hfa : ∀ y, T.orientation.IsIsoAt a f y)
    (hfs : ∀ {j y}, y ∈ T.stratum j → f y ∈ stratumOf F j)
    (hfo : ∀ j y, (T.strataAtlas j).topological.IsIsoAt (o j) (fun y => ⟨f y, hfs y.2⟩) y) :
    ∃ S : ∀ j, MaximalAtlas (smoothGroupoid (fullSpace j)) (stratumOf F j),
      (∀ j, (S j).topological = o j) ∧
        ∀ y, T.IsOrientedIsoAt ⟨F, hF, hFn, a, S, .inl rfl⟩ f y := by
  have hfs' : ∀ j, T.stratum j = f ⁻¹' stratumOf F j := fun j => Set.ext fun y => by
    simp only [stratum, stratumOf, mem_preimage, mem_ofPred_eq, hfF]
  have key : ∀ j, ∃ s : MaximalAtlas (smoothGroupoid (fullSpace j)) (stratumOf F j),
      s.topological = o j ∧ ∀ y, (T.strataAtlas j).IsIsoAt s (fun y => ⟨f y, hfs y.2⟩) y := by
    intro j
    by_cases hj : j ≤ n
    · exact (o j).exists_smooth_of_isOpenEmbedding (hj.trans hn) (T.strataAtlas j)
        ((hf.restrictPreimage (stratumOf F j)).comp
          (Homeomorph.setCongr (hfs' j)).isOpenEmbedding) (hfo j)
    · have h0 : ∀ x : stratumOf F j, False := fun x => x.2.2 n (not_le.1 hj) (hFn ▸ trivial)
      exact ⟨.generate ∅ (fun x => (h0 x).elim) fun _ h => h.elim, MaximalAtlas.topological_eq
        fun e _ => (o j).mem_of_compatible e fun _ _ =>
          StructureGroupoid.mem_of_eventuallyEq fun p _ => (h0 (e.symm p)).elim,
        fun y => (h0 ⟨f y, hfs y.2⟩).elim⟩
  choose s hs hso using key
  exact ⟨s, hs, fun y => ⟨hfa y, .of_forall fun z j => hfF j z, fun j hy =>
    ⟨_, .of_forall fun _ => rfl, hso j ⟨y, hy⟩⟩⟩⟩

end OrientedStratified.Stratification
