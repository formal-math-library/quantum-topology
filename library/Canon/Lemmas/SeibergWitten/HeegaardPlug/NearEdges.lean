/-
The zeros of solutions near the edges of the pages of a plug.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.SeparatedPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearPoints
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Zeros near the edges of the pages

Let sequences of solutions follow a holomorphic disc. Near the edges of the pages their zeros are
near the curves of the Heegaard diagram, with one zero near each of them: there are no zeros far
from the curves, and the number of zeros near a curve does not change between the edge and the
middle of the page.

## Main results

* `SeibergWitten.HeegaardPlug.HasDiagonals.exists_forall_edge`: the zeros near an edge.
* `SeibergWitten.HeegaardPlug.exists_edge`: neighbourhoods of the curves.
-/

open Complex EmbeddedContact Filter FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily Manifold
open MeasureTheory Metric Set SymmetricProductSpace Topology
open scoped ContDiff Function Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **Near an edge** of the strip the points of a disc are near those of the edge, at all times. -/
theorem eventually_forall_stripForm_mem {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u) {e : ℝ}
    (he : e ∈ Icc (0 : ℝ) 1) {V : Set X} (hx : V ∈ 𝓝 x) (hy : V ∈ 𝓝 y)
    (hV : ∀ t, V ∈ 𝓝 (stripForm u (e, t))) :
    ∀ᶠ r in 𝓝[Icc 0 1] e, ∀ t, stripForm u (r, t) ∈ V := by
  obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top hu hy
  obtain ⟨R', hR'⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu hx
  have h1 : ∀ᶠ r in 𝓝 e, ∀ t ∈ Icc (-R') R, r ∈ Icc (0 : ℝ) 1 → stripForm u (r, t) ∈ V := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have h2 := StripDisc.continuousOn_stripForm u (e, t) ⟨he, trivial⟩ (hV t)
    rw [Filter.mem_map, mem_nhdsWithin_iff_eventually] at h2
    exact h2.mono fun z hz hz' => hz ⟨hz', trivial⟩
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hr' t
  obtain h2 | h2 := le_or_gt t (-R')
  · simpa using hR' (x := (r, -t)) ⟨hr', by simpa using le_neg.1 h2⟩
  obtain h3 | h3 := le_or_gt R t
  · exact hR ⟨hr', h3⟩
  · exact hr t ⟨h2.le, h3.le⟩ hr'

/-- Disjoint compact sets have disjoint neighbourhoods. -/
theorem exists_disjoint_neighbourhoods {S : Type*} [TopologicalSpace S] [T2Space S] [NormalSpace S]
    {g : ℕ} {γ W : Fin g → Set S} (hγ : ∀ j, IsCompact (γ j)) (hd : Pairwise (Disjoint on γ))
    (hW : ∀ j, IsOpen (W j) ∧ γ j ⊆ W j) : ∃ V C : Fin g → Set S, Pairwise (Disjoint on V) ∧
      ∀ j, IsOpen (V j) ∧ V j ⊆ W j ∧ IsClosed (C j) ∧ C j ⊆ V j ∧ γ j ⊆ interior (C j) := by
  have h1 : Pairwise (Disjoint on fun j => 𝓝ˢ (γ j)) := fun i j hij =>
    (SeparatedNhds.of_isCompact_isCompact (hγ i) (hγ j) (hd hij)).disjoint_nhdsSet
  obtain ⟨V, hV, hVd⟩ := h1.exists_mem_filter_of_disjoint
  have h2 (j : Fin g) := normal_exists_closure_subset (hγ j).isClosed
    (isOpen_interior.inter (hW j).1)
      (subset_inter (subset_interior_iff_mem_nhdsSet.2 (hV j)) (hW j).2)
  choose C hC hγC hCV using h2
  have h3 (j : Fin g) : interior (V j) ∩ W j ⊆ V j := inter_subset_left.trans interior_subset
  exact ⟨fun j => interior (V j) ∩ W j, fun j => closure (C j), fun i j hij =>
    (hVd hij).mono (h3 i) (h3 j), fun j => ⟨isOpen_interior.inter (hW j).1, inter_subset_right,
      isClosed_closure, hCV j, (hγC j).trans (interior_maximal subset_closure (hC j))⟩⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] [RiemannSurface S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D ε : ℝ} {U : Set ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {x y : SymmetricProductSpace S g × ℕ}
  {G : ℕ → ℕ → PathSequence o → Prop} [CompactSpace S] [ConnectedSpace S] {δ : ℕ → ℝ}

open Classical in
/-- **Near an edge** of the pages there is one zero near each curve, and there are no others. -/
theorem HasDiagonals.exists_forall_edge (h : HasDiagonals F A D ε U u x y G) (hF : IsThinning F)
    {ρ : ℝ} (hρ : 0 < ρ) (hc : closedBall 0 ρ ⊆ c.target)
    (hδ : ∀ᶠ n in atTop, 0 < δ n ∧ ∀ q ∈ (F 0).page.source, q.2 ∈ Ioo (1 + δ n) (2 - δ n) →
      (F 0).page q ∉ A n) {V C : Fin g → Set S} (hV : ∀ j, IsOpen (V j))
    (hVd : Pairwise (Disjoint on V)) (hVc : Disjoint (⋃ j, V j) (c.symm '' closedBall 0 ρ))
    (hC : ∀ j, IsClosed (C j)) (hCV : ∀ j, C j ⊆ V j) {α β : ℝ}
    (hu : ∀ r ∈ Icc α β, ∀ t, stripForm u (r, t) ∈ SymmetricProductSpace.mk '' univ.pi C)
    (hp : ∀ r ∈ Icc α β, ∀ p ∉ ⋃ j, V j, p ≠ c.symm 0 → (p, 2 - r) ∈ (F 0).page.source) {r₁ : ℝ}
    (hr₁ : r₁ ∈ Ioo α β) (hr₁' : r₁ ∈ Ioo (0 : ℝ) 1) :
    ∃ m, ∀ᶠ n in atTop, ∀ P, G m n P → ∀ (s : ℕ → ℝ) N, (P.shift s).TendstoOver (F 0) (δ n) N →
      r₁ ∈ Ioo (δ n) (1 - δ n) → ∀ ζ : ℂ, ζ.re ∈ Ioo (δ n) (1 - δ n) → ζ.re ∈ Ioo α β →
        ∃ w ∈ SymmetricProductSpace.mk '' univ.pi V, ∀ p ∉ c.symm '' closedBall 0 ρ,
          N ζ p = (points w).count p := by
  have hz : IsOpen (c.symm '' ball 0 ρ) :=
    c.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hc)
  have hz0 : c.symm 0 ∈ c.symm '' ball 0 ρ := ⟨0, mem_ball_self hρ, rfl⟩
  have hVo : IsOpen (⋃ j, V j) := isOpen_iUnion hV
  have hmem {V : Fin g → Set S} {w : SymmetricProductSpace S g}
      (hw : w ∈ SymmetricProductSpace.mk '' univ.pi V) (p : S) (hp : p ∈ points w) :
      p ∈ ⋃ j, V j := by
    obtain ⟨f, hf, rfl⟩ := hw
    obtain ⟨j, rfl⟩ := mem_points_mk.1 hp
    exact mem_iUnion.2 ⟨j, hf j trivial⟩
  have hCc : IsClosed (SymmetricProductSpace.mk '' univ.pi C) :=
    ((isCompact_univ_pi fun j => (hC j).isCompact).image
      SymmetricProductSpace.mk.continuous).isClosed
  have hCV' : SymmetricProductSpace.mk '' univ.pi C ⊆ SymmetricProductSpace.mk '' univ.pi V :=
    image_mono (pi_mono fun j _ => hCV j)
  have hVo' : IsOpen (SymmetricProductSpace.mk '' univ.pi V) :=
    isOpenQuotientMap_mk.isOpenMap _ (isOpen_set_pi finite_univ fun i _ => hV i)
  let K : Set S := ((⋃ j, V j) ∪ c.symm '' ball 0 ρ)ᶜ
  -- there are no zeros far from the curves
  obtain ⟨m₁, hm₁⟩ : ∃ m, ∀ᶠ n in atTop, ∀ P, G m n P → ∀ (s : ℕ → ℝ) N,
      (P.shift s).TendstoOver (F 0) (δ n) N → ∀ ζ : ℂ, ζ.re ∈ Ioo (δ n) (1 - δ n) →
        ζ.re ∈ Icc α β → ∀ p ∈ K, N ζ p = 0 := by
    by_contra! h1
    obtain ⟨φ, P, s, N, ζ, r, hr, w, h2, h3⟩ := h.exists_isFollowedAt hδ isCompact_Icc
      (B := fun s N ζ => ∃ p ∈ K, N ζ p ≠ 0) (fun s N ζ θ h => h) fun m =>
        (h1 m).mono fun n ⟨P, hP, s, N, hN, ζ, hζ, hζs, hpK⟩ =>
          ⟨P, s, N, ζ, hP, hN, ⟨hζ, hζs⟩, hpK⟩
    have hw : w ∈ SymmetricProductSpace.mk '' univ.pi C := by
      by_contra hw
      obtain ⟨m, hm⟩ := (h2.eventually_mem _ (hCc.isOpen_compl.mem_nhds hw)).exists
      obtain ⟨i, hi⟩ := hm.exists
      exact hi (hu _ (h3 m).1 _)
    obtain ⟨m, hm⟩ := (h2.eventually_eq_zero h hF (K := K) (hVo.union hz).isClosed_compl.isCompact
      (fun p hpK => hp r hr p (fun h => hpK (.inl h)) fun h => hpK (.inr (h ▸ hz0)))
        fun p hp hpK => hpK (.inl (hmem (hCV' hw) p hp))).exists
    obtain ⟨p, hpK, hp0⟩ := (h3 m).2
    exact hp0 (hm p hpK)
  -- in the middle the zeros are near the points of the disc
  obtain ⟨m₂, hm₂⟩ := h.exists_forall_near hF hρ hc
    (O := {z | z.2 ∈ SymmetricProductSpace.mk '' univ.pi C →
      z.1 ∈ SymmetricProductSpace.mk '' univ.pi V}) (fun w => by
        by_cases hw : w ∈ SymmetricProductSpace.mk '' univ.pi C
        · filter_upwards [continuousAt_fst.eventually_mem (hVo'.mem_nhds (hCV' hw))] with z hz _
            using hz
        · filter_upwards [continuousAt_snd.eventually_mem (hCc.isOpen_compl.mem_nhds hw)]
            with z hz hz' using absurd hz' hz) hδ (lt_min hr₁'.1 (sub_pos.2 hr₁'.2))
  refine ⟨max m₁ m₂, ?_⟩
  filter_upwards [hm₁, hm₂] with n h1 h2 P hP s N hN hr₁δ ζ hζ hζs
  obtain ⟨w₁, hw₁, hw₁'⟩ := h2 P (h.mono (le_max_right _ _) hP) s N hN (r₁ + ζ.im * I)
    (by simpa using hr₁δ) (by
      simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
      exact ⟨min_le_left _ _, le_sub_comm.1 (min_le_right r₁ (1 - r₁))⟩)
  replace hw₁' : w₁ ∈ SymmetricProductSpace.mk '' univ.pi V := by
    obtain ⟨i, hi⟩ := hw₁'.exists
    exact hi (by simpa using hu r₁ (Ioo_subset_Icc_self hr₁) _)
  replace h1 (σ : ℂ) (hσ : σ ∈ re ⁻¹' (Ioo (δ n) (1 - δ n) ∩ Ioo α β)) :=
    h1 P (h.mono (le_max_left _ _) hP) s N hN σ hσ.1 (Ioo_subset_Icc_self hσ.2)
  -- points near the sets
  have h3 {p : S} (hp : p ∈ closure (⋃ j, V j)) : p ∉ c.symm '' ball 0 ρ := fun h3 => by
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 hp _ hz h3
    exact disjoint_left.1 hVc hq' (image_mono ball_subset_closedBall hq)
  obtain ⟨w, hw, hwN⟩ := exists_forall_eq_count_of_frontier hV hVd (z := c.symm 0)
    (fun h => h3 (subset_closure h) hz0)
    ((isOpen_Ioo.inter isOpen_Ioo).preimage continuous_re)
    (((convex_Ioo _ _).inter (convex_Ioo _ _)).linear_preimage reLm).isPreconnected
    (fun σ hσ p hp => (hN (σ, p) (fun h => h3 hp ((show p = _ from h) ▸ hz0)) hσ.1).isSheetCurveAt)
    (fun σ hσ p hp => h1 σ hσ p fun h => h.elim (hVo.frontier_eq ▸ hp).2
      (h3 (frontier_subset_closure hp))) (σ₁ := r₁ + ζ.im * I) (by simpa using ⟨hr₁δ, hr₁⟩) hw₁'
    (fun p hp => hw₁ p (disjoint_left.1 hVc hp)) (σ := ζ) ⟨hζ, hζs⟩
  refine ⟨w, hw, fun p hp => ?_⟩
  by_cases hpV : p ∈ ⋃ j, V j
  · exact hwN p hpV
  · rw [h1 ζ ⟨hζ, hζs⟩ p fun h => h.elim hpV fun h => hp (image_mono ball_subset_closedBall h),
      Multiset.count_eq_zero_of_notMem fun h => hpV (hmem hw p h), Nat.cast_zero]

omit [ConnectedSpace S] in
/-- **The curves of an edge** have disjoint neighbourhoods in which the points of the disc are near
this edge, at all times. -/
theorem exists_edge {γ : Fin g → Circle → S} (hγ : IsCurveFamily γ)
    (hγc : ∀ j, Disjoint (range (γ j)) (c.symm '' closedBall 0 1))
    (hc : IsClosed (c.symm '' closedBall 0 1)) {W : Fin g → Set S}
    (hW : ∀ j, IsOpen (W j) ∧ range (γ j) ⊆ W j) {Tα Tβ : Set (SymmetricProductSpace S g)}
    {x y : SymmetricProductSpace S g} (hu : IsWhitneyDisk Tα Tβ x y u)
    (hx : x ∈ torus fun j => range (γ j)) (hy : y ∈ torus fun j => range (γ j)) {e : ℝ}
    (he : e ∈ Icc (0 : ℝ) 1) (h : ∀ t, stripForm u (e, t) ∈ torus fun j => range (γ j)) :
    ∃ V C : Fin g → Set S, Pairwise (Disjoint on V) ∧
      Disjoint (⋃ j, V j) (c.symm '' closedBall 0 1) ∧ (∀ j, IsOpen (V j) ∧ V j ⊆ W j ∧
        IsClosed (C j) ∧ C j ⊆ V j ∧ range (γ j) ⊆ V j) ∧
      ∀ᶠ r in 𝓝[Icc 0 1] e, ∀ t, stripForm u (r, t) ∈ SymmetricProductSpace.mk '' univ.pi C := by
  obtain ⟨V, C, hVd, hVC⟩ := exists_disjoint_neighbourhoods
    (W := fun j => W j \ c.symm '' closedBall 0 1) (fun j => isCompact_range (hγ.continuous j))
    hγ.disjoint fun j => ⟨(hW j).1.sdiff hc, subset_sdiff.2 ⟨(hW j).2, hγc j⟩⟩
  have h1 {w : SymmetricProductSpace S g} (hw : w ∈ torus fun j => range (γ j)) :
      SymmetricProductSpace.mk '' univ.pi C ∈ 𝓝 w := by
    obtain ⟨f, hf, rfl⟩ := hw
    refine isOpenQuotientMap_mk.isOpenMap.image_mem_nhds (set_pi_mem_nhds finite_univ fun j _ => ?_)
    exact mem_interior_iff_mem_nhds.1 ((hVC j).2.2.2.2 (hf j))
  exact ⟨V, C, hVd, disjoint_iUnion_left.2 fun j => disjoint_sdiff_left.mono_left (hVC j).2.1,
    fun j => ⟨(hVC j).1, (hVC j).2.1.trans sdiff_subset, (hVC j).2.2.1, (hVC j).2.2.2.1,
      (hVC j).2.2.2.2.trans (interior_subset.trans (hVC j).2.2.2.1)⟩,
    eventually_forall_stripForm_mem hu he (h1 hx) (h1 hy) fun t => h1 (h t)⟩

end SeibergWitten.HeegaardPlug
