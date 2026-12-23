/-
Closed three-manifolds with finite fundamental group covered by necks and caps.
-/
import Canon.Lemmas.Riemannian.Elliptisation.OrbitQuotient
import Canon.Lemmas.Riemannian.Elliptisation.Proofs.Covered
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Manifolds covered by necks and caps

Topological data of a cover by canonical neighbourhoods: finitely many neck charts `S² × ℝ → M`
and any number of caps, whose rims are the slices at height `1` or `-1` of necks, such that every
point lies in the middle of a neck or in a cap off its rim, and a neck whose middle meets the part
of height at most `4` of another lies in it, its two boundary slices being graphs there which
oscillate by less than one.

* `NecksCaps.exists_homeomorph_model_of_necks`: if spheres separate, the manifold is the model of
  one of the caps, if the models are covered by the sphere and are simply connected or its
  fundamental group is finite.
* `NecksCaps.isSphericalSpaceForm_of_necks`: so it is a spherical space form if they are.

Route: among the sides of slices one is minimal, and it would shrink if only necks met it, so
there is a cap; among the caps with slices as rims one contains most slices, and it would grow if a
neck lay beyond its rim, so a second cap contains all that lies beyond it, and
`NecksCaps.exists_homeomorph_of_two_caps_cover` applies.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace NecksCaps

private abbrev S2 : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1

private theorem connectedSpace_S2 : ConnectedSpace S2 :=
  Subtype.connectedSpace (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  {J : Type*} {c : J → S2 × ℝ → M}

omit [T2Space M] in
/-- A graph with compact image in a product chart is the graph of a continuous function. -/
theorem continuous_of_range_graph {d : S2 × ℝ → M} (hd : IsEmbedding d) {e : S2 → M}
    (he : Continuous e) {u : S2 → ℝ} (h : range e = range fun v => d (v, u v)) : Continuous u := by
  let G : Set (S2 × ℝ) := range fun v => (v, u v)
  have hG : IsCompact G := by
    rw [hd.isCompact_iff, show d '' G = range e by rw [h, ← range_comp]; rfl]
    exact isCompact_range he
  have : CompactSpace G := isCompact_iff_compactSpace.1 hG
  let eG : G ≃ S2 :=
    { toFun := fun p => p.1.1
      invFun := fun v => ⟨(v, u v), v, rfl⟩
      left_inv := by rintro ⟨_, v, rfl⟩; rfl
      right_inv := fun _ => rfl }
  have hh : Continuous eG.symm :=
    ((continuous_fst.comp continuous_subtype_val : Continuous eG).homeoOfEquivCompactToT2
      (f := eG)).symm.continuous
  exact continuous_snd.comp (continuous_subtype_val.comp hh)

omit [T2Space M] in
/-- A chart at the slice `{s}` of the neck `j`, with height growing in the direction `σ`: another
neck that meets its part between heights `0` and `3` has both boundary slices as graphs in it. -/
theorem exists_chart_at_slice (hc : ∀ j, IsOpenEmbedding (c j))
    (hnear : ∀ j k, (c k '' univ ×ˢ Icc (-1) 1 ∩ c j '' univ ×ˢ Icc (-4) 4).Nonempty →
      c k '' univ ×ˢ Icc (-1) 1 ⊆ range (c j) ∧ ∀ s ∈ ({-1, 1} : Set ℝ), ∃ u : S2 → ℝ,
        (range fun v => c k (v, s)) = (range fun v => c j (v, u v)) ∧ ∀ v w, |u v - u w| < 1)
    (j : J) {s σ : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    ∃ d : S2 × ℝ → M, IsOpenEmbedding d ∧ (∀ v t, d (v, t) = c j (v, s + σ * t)) ∧
      (range fun v => d (v, 0)) = (range fun v => c j (v, s)) ∧
      ∀ k, (c k '' univ ×ˢ Icc (-1) 1 ∩ d '' univ ×ˢ Icc 0 3).Nonempty →
        c k '' univ ×ˢ Icc (-1) 1 ⊆ range d ∧ ∀ r ∈ ({-1, 1} : Set ℝ), ∃ u : S2 → ℝ,
          Continuous u ∧ (range fun v => c k (v, r)) = (range fun v => d (v, u v)) ∧
            ∀ v w, |u v - u w| < 1 := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let a : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ σ hσ0).trans (Homeomorph.addLeft s)
  refine ⟨fun q => c j (q.1, a q.2), (hc j).comp (IsOpenEmbedding.id.prodMap a.isOpenEmbedding),
    fun v t => rfl, congrArg range (funext fun v => by simp [a]), fun k ⟨x, hxk, hxd⟩ => ?_⟩
  obtain ⟨⟨v, t⟩, ⟨-, ht₀, ht₁⟩, rfl⟩ := hxd
  obtain ⟨hsub, hgr⟩ := hnear j k ⟨_, hxk, (v, a t), ⟨mem_univ v, (by
    show s + σ * t ∈ Icc (-4 : ℝ) 4
    simp only [mem_insert_iff, mem_singleton_iff] at hs hσ
    rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;> constructor <;> linarith)⟩, rfl⟩
  refine ⟨hsub.trans ?_, fun r hr => ?_⟩
  · rintro _ ⟨⟨w, t'⟩, rfl⟩
    exact ⟨(w, a.symm t'), congrArg (c j) (Prod.ext rfl (a.apply_symm_apply t'))⟩
  obtain ⟨u, hu, hosc⟩ := hgr r hr
  have hr' : (range fun v => c k (v, r)) = range fun v => c j (v, a (σ * (u v - s))) := by
    rw [hu]
    refine congrArg range (funext fun v => congrArg (c j) (Prod.ext rfl ?_))
    show u v = s + σ * (σ * (u v - s))
    rw [← mul_assoc, hσ2, one_mul]; ring
  refine ⟨fun v => σ * (u v - s), ?_, hr', fun v w => ?_⟩
  · exact continuous_of_range_graph
      ((hc j).comp (IsOpenEmbedding.id.prodMap a.isOpenEmbedding)).isEmbedding
      ((hc k).continuous.comp (continuous_id.prodMk continuous_const)) hr'
  · rw [← mul_sub, abs_mul, hσabs, one_mul, sub_sub_sub_cancel_right]
    exact hosc v w

omit [T2Space M] in
/-- A neck through the point at height two of a chart at a slice has a boundary slice above the
whole of that slice. -/
theorem exists_slice_above (hc : ∀ j, IsOpenEmbedding (c j)) {d : S2 × ℝ → M}
    (hd : IsOpenEmbedding d)
    (hnd : ∀ k, (c k '' univ ×ˢ Icc (-1) 1 ∩ d '' univ ×ˢ Icc 0 3).Nonempty →
      c k '' univ ×ˢ Icc (-1) 1 ⊆ range d ∧ ∀ r ∈ ({-1, 1} : Set ℝ), ∃ u : S2 → ℝ,
        Continuous u ∧ (range fun v => c k (v, r)) = (range fun v => d (v, u v)) ∧
          ∀ v w, |u v - u w| < 1)
    {v₀ : S2} {k : J} (hk : d (v₀, 2) ∈ c k '' univ ×ˢ Ioo (-1) 1) :
    ∃ r ∈ ({-1, 1} : Set ℝ), ∃ u : S2 → ℝ, Continuous u ∧
      (range fun v => c k (v, r)) = (range fun v => d (v, u v)) ∧ ∀ v, 0 < u v := by
  obtain ⟨hsub, hgr⟩ := hnd k ⟨_, image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) hk,
    (v₀, 2), ⟨mem_univ _, by norm_num⟩, rfl⟩
  set B := c k '' univ ×ˢ Icc (-1 : ℝ) 1
  have hB : IsCompact B := (isCompact_univ.prod isCompact_Icc).image (hc k).continuous
  have hBd : IsCompact (d ⁻¹' B) := hd.isInducing.isCompact_preimage' hB hsub
  let T : Set ℝ := Prod.snd '' (d ⁻¹' B ∩ {v₀} ×ˢ univ)
  have hT : IsCompact T :=
    (hBd.inter_right (isClosed_singleton.prod isClosed_univ)).image continuous_snd
  have h2 : (2 : ℝ) ∈ T :=
    ⟨(v₀, 2), ⟨image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) hk, rfl, trivial⟩, rfl⟩
  obtain ⟨t₀, ⟨⟨v, t'⟩, ⟨hB', rfl : v = v₀, -⟩, rfl⟩, hmax⟩ := hT.exists_isGreatest ⟨2, h2⟩
  have h2t : (2 : ℝ) ≤ t' := hmax h2
  obtain ⟨⟨θ, r⟩, ⟨-, hr⟩, hθ⟩ := hB'
  have hr' : r ∈ ({-1, 1} : Set ℝ) := by
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    have hopen : IsOpen (c k '' univ ×ˢ Ioo (-1 : ℝ) 1) :=
      (hc k).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
    have hmem : d (v, t') ∈ c k '' univ ×ˢ Ioo (-1 : ℝ) 1 :=
      ⟨(θ, r), ⟨trivial, lt_of_le_of_ne hr.1 (Ne.symm hne.1), lt_of_le_of_ne hr.2 hne.2⟩, hθ⟩
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1
      (hopen.preimage (hd.continuous.comp (continuous_const.prodMk continuous_id))) t' hmem
    have : t' + δ / 2 ∈ T := ⟨(v, t' + δ / 2),
      ⟨image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) (hδsub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)), rfl, trivial⟩, rfl⟩
    linarith [hmax this]
  obtain ⟨u, hu, hug, hosc⟩ := hgr r hr'
  obtain ⟨w, hw⟩ := hug.subset ⟨θ, rfl⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hd.injective (hw.trans hθ))
  exact ⟨r, hr', u, hu, hug, fun x => by linarith [(abs_lt.1 (hosc x w)).1]⟩

variable [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A preconnected set which misses the boundary of an open side and meets it lies in it. -/
theorem subset_side {U A S : Set M} (hU : IsOpen U) (hUA : IsClosed (U ∪ A))
    (hS : IsPreconnected S) (hSA : Disjoint S A) (hne : (S ∩ U).Nonempty) : S ⊆ U :=
  hS.subset_left_of_subset_union hU hUA.isOpen_compl
    (disjoint_compl_right.mono_left subset_union_left)
    (fun _ hx => or_iff_not_imp_left.2 fun hxU h => h.elim hxU (disjoint_left.1 hSA hx)) hne

section Necks

variable [Finite J] (hc : ∀ j, IsOpenEmbedding (c j))
  (hnear : ∀ j k, (c k '' univ ×ˢ Icc (-1) 1 ∩ c j '' univ ×ˢ Icc (-4) 4).Nonempty →
    c k '' univ ×ˢ Icc (-1) 1 ⊆ range (c j) ∧ ∀ s ∈ ({-1, 1} : Set ℝ), ∃ u : S2 → ℝ,
      (range fun v => c k (v, s)) = (range fun v => c j (v, u v)) ∧ ∀ v w, |u v - u w| < 1)

include hc hnear

omit [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The middles of necks alone do not cover a manifold in which spheres separate. -/
theorem exists_notMem_necks [Nonempty J]
    (hsep : ∀ d : S2 × ℝ → M, IsOpenEmbedding d → ¬IsPreconnected (range fun v => d (v, 0))ᶜ) :
    ∃ x, ∀ j, x ∉ c j '' univ ×ˢ Ioo (-1 : ℝ) 1 := by
  classical
  have := connectedSpace_S2
  obtain ⟨v₀⟩ : Nonempty S2 := inferInstance
  by_contra hcon
  push Not at hcon
  let slices : Set (Set M) :=
    (fun p : J × Bool => range fun v => c p.1 (v, cond p.2 1 (-1))) '' univ
  have hfin : slices.Finite := (toFinite univ).image _
  have hmem : ∀ j, ∀ s ∈ ({-1, 1} : Set ℝ), (range fun v => c j (v, s)) ∈ slices := by
    intro j s hs
    rcases hs with rfl | rfl
    exacts [⟨(j, false), trivial, rfl⟩, ⟨(j, true), trivial, rfl⟩]
  -- every side of a slice properly contains another
  suffices step : ∀ n : ℕ, ∀ j, ∀ s ∈ ({-1, 1} : Set ℝ), ∀ σ ∈ ({-1, 1} : Set ℝ), ∀ U : Set M,
      IsOpen U → IsPreconnected U → Disjoint U (range fun v => c j (v, s)) →
      IsClosed (U ∪ range fun v => c j (v, s)) → (∀ v t, 0 < t → c j (v, s + σ * t) ∈ U) →
      {B ∈ slices | B ⊆ U}.ncard = n → False by
    obtain ⟨j⟩ := ‹Nonempty J›
    obtain ⟨d, hd, hdv, hd0, -⟩ :=
      exists_chart_at_slice hc hnear j (s := 1) (σ := 1) (by simp) (by simp)
    obtain ⟨U, V, hU, hV, hUV, hu, hUc, -, hpos, -⟩ := KneserMilnor.exists_sides hd
      (hsep d hd)
    rw [hd0] at hu
    refine step _ j 1 (by simp) 1 (by simp) U hU hUc ?_ ?_ (fun v t ht => hdv v t ▸ hpos v t ht) rfl
    · exact disjoint_left.2 fun x hx => hu.subset (Or.inl hx)
    · rw [show (U ∪ range fun v => c j (v, (1 : ℝ))) = Vᶜ from ext fun x =>
        ⟨fun hx hxV => hx.elim (fun h => disjoint_left.1 hUV h hxV) (hu.subset (Or.inr hxV)),
        fun hx => or_iff_not_imp_right.2 fun hA => (hu.symm.subset hA).resolve_right hx⟩]
      exact hV.isClosed_compl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j s hs σ hσ U hU hUc hUA hUcl hpos hcard
    obtain ⟨d, hd, hdv, hd0, hnd⟩ := exists_chart_at_slice hc hnear j hs hσ
    obtain ⟨k, hk⟩ := hcon (d (v₀, 2))
    obtain ⟨r, hr, u, hu, hug, hupos⟩ := exists_slice_above hc hd hnd hk
    set A := range fun v => c j (v, s)
    set A' := range fun v => c k (v, r)
    have hA'U : A' ⊆ U := by
      rintro _ hx
      obtain ⟨v, rfl⟩ := hug.subset hx
      show d (v, u v) ∈ U
      rw [hdv]
      exact hpos v _ (hupos v)
    let e : S2 × ℝ → M := fun q => c k (q.1, r + q.2)
    have he : IsOpenEmbedding e :=
      (hc k).comp (IsOpenEmbedding.id.prodMap (Homeomorph.addLeft r).isOpenEmbedding)
    have he0 : (range fun v => e (v, 0)) = A' :=
      congrArg range (funext fun v => by simp [e])
    obtain ⟨P, N, hP, hN, hPN, hcov, hPc, hNc, hpP, hnN⟩ := KneserMilnor.exists_sides he
      (hsep e he)
    rw [he0] at hcov
    have hA : IsPreconnected A := isPreconnected_range
      ((hc j).continuous.comp (continuous_id.prodMk continuous_const))
    have hAA' : Disjoint A A' := disjoint_left.2 fun x hx hx' => disjoint_left.1 hUA (hA'U hx') hx
    -- the side away from the first slice
    have finish : ∀ P N : Set M, IsOpen P → IsOpen N → Disjoint P N → P ∪ N = A'ᶜ →
        IsPreconnected P → A ⊆ N → ∀ τ ∈ ({-1, 1} : Set ℝ),
        (∀ v t, 0 < t → c k (v, r + τ * t) ∈ P) → False := by
      intro P N hP hN hPN hcov hPc hAN τ hτ hτP
      have hPA' : Disjoint P A' := disjoint_left.2 fun x hx => hcov.subset (Or.inl hx)
      have hPcl : IsClosed (P ∪ A') := by
        rw [show P ∪ A' = Nᶜ from ext fun x =>
          ⟨fun hx hxN => hx.elim (fun h => disjoint_left.1 hPN h hxN) (hcov.subset (Or.inr hxN)),
          fun hx => or_iff_not_imp_right.2 fun hA => (hcov.symm.subset hA).resolve_right hx⟩]
        exact hN.isClosed_compl
      have hPU : P ⊆ U := by
        refine subset_side hU hUcl hPc
          (disjoint_left.2 fun x hx hxA => disjoint_left.1 hPN hx (hAN hxA)) ?_
        obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 (hU.preimage ((hc k).continuous.comp
          (show Continuous fun t : ℝ => (v₀, r + τ * t) by fun_prop))) 0 (by
            show c k (v₀, r + τ * 0) ∈ U
            rw [mul_zero, add_zero]
            exact hA'U (mem_range_self v₀))
        exact ⟨_, hτP v₀ (δ / 2) (by linarith), hδU (by
          rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)⟩
      refine ih _ ?_ k r hr τ hτ P hP hPc hPA' hPcl hτP rfl
      rw [← hcard]
      refine ncard_lt_ncard ⟨fun B hB => ⟨hB.1, hB.2.trans hPU⟩, fun hsub => ?_⟩
        (hfin.subset fun B hB => hB.1)
      exact disjoint_left.1 hPA' ((hsub ⟨hmem k r hr, hA'U⟩).2 (mem_range_self v₀))
        (mem_range_self v₀)
    have hAcov : A ⊆ P ∪ N := fun x hx => hcov.symm.subset (disjoint_left.1 hAA' hx)
    rcases isPreconnected_iff_subset_of_disjoint.1 hA P N hP hN hAcov
      (by rw [hPN.inter_eq, inter_empty]) with hAP | hAN
    · exact finish N P hN hP hPN.symm ((union_comm N P).trans hcov) hNc hAP (-1) (by simp)
        fun v t ht => by simpa [e] using hnN v (-t) (neg_lt_zero.2 ht)
    · exact finish P N hP hN hPN hcov hPc hAN 1 (by simp)
        fun v t ht => by simpa [e] using hpP v t ht

variable {I : Type*} {Q : I → Type*} [∀ i, TopologicalSpace (Q i)]
  [∀ i, T2Space (Q i)] [∀ i, CompactSpace (Q i)] [∀ i, PathConnectedSpace (Q i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Q i)] {body rim : I → Set M}

/-- **A manifold covered by necks and caps** in which spheres separate is the model of one of the
caps, if these models are covered by the sphere and either are simply connected or the fundamental
group of the manifold is finite. -/
theorem exists_homeomorph_model_of_necks
    (hcap : ∀ i, IsPuncturedWith (Q i) (EuclideanSpace ℝ (Fin 3)) (body i) (rim i))
    (hrim : ∀ i, ∃ j, ∃ s ∈ ({-1, 1} : Set ℝ), rim i = range fun v => c j (v, s))
    (hcover : ∀ x, (∃ j, x ∈ c j '' univ ×ˢ Ioo (-1 : ℝ) 1) ∨ ∃ i, x ∈ body i \ rim i)
    (hQ : ∀ i, ∃ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Q i,
      IsCoveringMap p ∧ Function.Surjective p)
    (hsep : ∀ d : S2 × ℝ → M, IsOpenEmbedding d → ¬IsPreconnected (range fun v => d (v, 0))ᶜ)
    (hπ : (∃ m : M, Finite (FundamentalGroup M m)) ∨ ∀ i, SimplyConnectedSpace (Q i)) :
    ∃ i, Nonempty (M ≃ₜ Q i) := by
  classical
  have := connectedSpace_S2
  obtain ⟨v₀⟩ : Nonempty S2 := inferInstance
  let slices : Set (Set M) :=
    (fun p : J × Bool => range fun v => c p.1 (v, cond p.2 1 (-1))) '' univ
  have hfin : slices.Finite := (toFinite univ).image _
  have hmem : ∀ j, ∀ s ∈ ({-1, 1} : Set ℝ), (range fun v => c j (v, s)) ∈ slices := by
    intro j s hs
    rcases hs with rfl | rfl
    exacts [⟨(j, false), trivial, rfl⟩, ⟨(j, true), trivial, rfl⟩]
  obtain ⟨m₀⟩ := ‹ConnectedSpace M›.toNonempty
  have hJ : Nonempty J := by
    rcases hcover m₀ with ⟨j, -⟩ | ⟨i, -⟩
    exacts [⟨j⟩, ⟨(hrim i).choose⟩]
  obtain ⟨i₁, hi₁⟩ : ∃ i : I, True := by
    obtain ⟨x, hx⟩ := exists_notMem_necks hc hnear hsep
    obtain ⟨i, -⟩ := (hcover x).resolve_left fun ⟨j, hj⟩ => hx j hj
    exact ⟨i, trivial⟩
  -- caps with slices as rims, and the slices inside them
  let caps : Set (Set (Set M)) := {T | ∃ i K j, ∃ s ∈ ({-1, 1} : Set ℝ),
    IsPuncturedWith (Q i) (EuclideanSpace ℝ (Fin 3)) K (range fun v => c j (v, s)) ∧
      T = {B ∈ slices | B ⊆ K \ range fun v => c j (v, s)}}
  have hcaps : caps.Finite := hfin.finite_subsets.subset fun T ⟨i, K, j, s, _, _, hT⟩ =>
    hT ▸ fun B hB => hB.1
  obtain ⟨j₁, s₁, hs₁, hr₁⟩ := hrim i₁
  obtain ⟨T, hTmem, hTmax⟩ := hcaps.exists_maximal
    ⟨_, i₁, body i₁, j₁, s₁, hs₁, hr₁ ▸ hcap i₁, rfl⟩
  obtain ⟨i, K, j, s, hs, hK, rfl⟩ := hTmem
  set A := range fun v => c j (v, s) with hAdef
  -- no cap contains `K` off its own rim
  have hmax : ∀ (i' : I) (K' : Set M) (j' : J), ∀ s' ∈ ({-1, 1} : Set ℝ),
      IsPuncturedWith (Q i') (EuclideanSpace ℝ (Fin 3)) K' (range fun v => c j' (v, s')) →
      K ⊆ K' \ (range fun v => c j' (v, s')) → False := by
    intro i' K' j' s' hs' hK' hsub
    have hle := hTmax ⟨i', K', j', s', hs', hK', rfl⟩ fun B hB =>
      ⟨hB.1, hB.2.trans (sdiff_subset.trans hsub)⟩
    exact (hle ⟨hmem j s hs, (hK.rim_subset).trans hsub⟩).2 (mem_range_self v₀) |>.2
      (mem_range_self v₀)
  let e₀ : S2 × ℝ → M := fun q => c j (q.1, s + q.2)
  have he₀ : IsOpenEmbedding e₀ :=
    (hc j).comp (IsOpenEmbedding.id.prodMap (Homeomorph.addLeft s).isOpenEmbedding)
  obtain ⟨-, e, -, -, he, hepos, heneg⟩ := hK.exists_sides he₀
    (congrArg range (funext fun v => by simp [e₀])) (hsep e₀ he₀)
  obtain ⟨σ, hσ, hσK, hσN⟩ : ∃ σ ∈ ({-1, 1} : Set ℝ),
      (∀ v t, t < 0 → c j (v, s + σ * t) ∈ K \ A) ∧ ∀ v t, 0 < t → c j (v, s + σ * t) ∈ Kᶜ := by
    rcases he with rfl | rfl
    · exact ⟨-1, by simp, fun v t ht => by simpa [e₀] using hepos v (-t) (neg_pos.2 ht),
        fun v t ht => by simpa [e₀] using heneg v (-t) (neg_lt_zero.2 ht)⟩
    · exact ⟨1, by simp, fun v t ht => by simpa [e₀] using hepos v (-t) (neg_pos.2 ht),
        fun v t ht => by simpa [e₀] using heneg v (-t) (neg_lt_zero.2 ht)⟩
  obtain ⟨d, hd, hdv, hd0, hnd⟩ := exists_chart_at_slice hc hnear j hs hσ
  have hband : ∀ w : S2 → ℝ, Continuous w → (∀ v, 0 < w v) → ∃ L,
      IsPuncturedWith (Q i) (EuclideanSpace ℝ (Fin 3)) (K ∪ L) (range fun v => d (v, w v)) ∧
      K ⊆ (K ∪ L) \ range fun v => d (v, w v) := by
    intro w hw hwpos
    have hband := isProductBetween_band hd.continuous hd.injective continuous_const hw hwpos
    rw [hd0] at hband
    have hKL : K ∩ d '' {q | q.2 ∈ Icc ((fun _ : S2 => (0 : ℝ)) q.1) (w q.1)} = A := by
      refine subset_antisymm ?_ (fun x hx => ⟨hK.rim_subset hx, hband.left_subset hx⟩)
      rintro x ⟨hxK, ⟨v, t⟩, ⟨ht, -⟩, rfl⟩
      rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | ht'
      · exact hd0.subset (mem_range_self v)
      · exact absurd hxK (hdv v t ▸ hσN v t ht')
    refine ⟨_, hK.union_product hband hKL, fun x hx => ⟨Or.inl hx, ?_⟩⟩
    rintro ⟨v, rfl⟩
    exact hσN v _ (hwpos v) (hdv v (w v) ▸ hx)
  rcases hcover (d (v₀, 2)) with ⟨k, hk⟩ | ⟨i', hi'⟩
  · -- a neck beyond the rim enlarges the cap
    obtain ⟨r, hr, u, hu, hug, hupos⟩ := exists_slice_above hc hd hnd hk
    obtain ⟨L, hL, hKL⟩ := hband u hu hupos
    rw [← hug] at hL hKL
    exact (hmax i _ k r hr hL hKL).elim
  obtain ⟨k, r, hr, hk⟩ := hrim i'
  set C := body i'
  set A' := rim i'
  have hC := hcap i'
  obtain ⟨hCo, -⟩ := hC.exists_isOpenEmbedding_sdiff
  have hCcl : IsClosed ((C \ A') ∪ A') := by
    rw [sdiff_union_of_subset hC.rim_subset]
    exact hC.isCompact.isClosed
  -- a rim with the cap's interior beyond
  have conclude : ∀ (K₁ A₁ : Set M), IsPuncturedWith (Q i) (EuclideanSpace ℝ (Fin 3)) K₁ A₁ →
      ∀ d₁ : S2 × ℝ → M, IsOpenEmbedding d₁ → (range fun v => d₁ (v, 0)) = A₁ →
      K ⊆ K₁ → A₁ ⊆ C \ A' → ∃ i, Nonempty (M ≃ₜ Q i) := by
    intro K₁ A₁ hK₁ d₁ hd₁ hd₁A hKK₁ hA₁
    let f : S2 × ℝ → M := fun q => c k (q.1, r + q.2)
    have hf : IsOpenEmbedding f :=
      (hc k).comp (IsOpenEmbedding.id.prodMap (Homeomorph.addLeft r).isOpenEmbedding)
    have hfA : (range fun v => f (v, 0)) = A' :=
      hk ▸ congrArg range (funext fun v => by simp [f])
    obtain ⟨hV, e₁, he₁, he₁A, -, he₁K, he₁N⟩ := hK₁.exists_sides hd₁ hd₁A (hsep d₁ hd₁)
    have hAA : Disjoint A₁ A' := disjoint_left.2 fun x hx hx' => (hA₁ hx).2 hx'
    by_cases hout : K₁ᶜ ⊆ C \ A'
    · obtain ⟨p, hp, hps⟩ := hQ i
      obtain ⟨q, hq, hqs⟩ := hQ i'
      rcases hπ with ⟨m, hm⟩ | hπ
      · rcases exists_homeomorph_of_two_caps_cover hK₁ hC hm hd₁ hd₁A hf hfA hA₁ hout hp hps hq hqs
          with h | h
        exacts [⟨i, h⟩, ⟨i', h⟩]
      · exact ⟨i, hK₁.nonempty_homeomorph_of_compl_subset hC hd₁ hd₁A (hsep d₁ hd₁) hA₁ hout hq hqs
          (Or.inr (hπ i'))⟩
    -- otherwise the second cap contains the first
    exfalso
    obtain ⟨δ, hδ, hδC⟩ := Metric.isOpen_iff.1 (hCo.preimage (he₁.continuous.comp
      (show Continuous fun t : ℝ => (v₀, t) by fun_prop))) 0
      (hA₁ (he₁A.subset (mem_range_self v₀)))
    have hnear₁ : ∀ t : ℝ, |t| < δ → e₁ (v₀, t) ∈ C \ A' := fun t ht =>
      hδC (by rwa [mem_ball_zero_iff, Real.norm_eq_abs])
    obtain ⟨y, hyA, hyV⟩ : (A' ∩ K₁ᶜ).Nonempty := by
      by_contra hno
      refine hout (subset_side hCo hCcl hV ?_ ⟨e₁ (v₀, -(δ / 2)), he₁N v₀ _ (by linarith),
        hnear₁ _ (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)⟩)
      exact disjoint_left.2 fun x hx hxA => hno ⟨x, hxA, hx⟩
    have hA'V : A' ⊆ K₁ᶜ := by
      rw [← hfA]
      refine (isPreconnected_range (hf.continuous.comp
        (continuous_id.prodMk continuous_const))).subset_left_of_subset_union
        hK₁.isCompact.isClosed.isOpen_compl hK₁.exists_isOpenEmbedding_sdiff.1
        (disjoint_left.2 fun x hx hx' => hx hx'.1) (fun x hx => ?_) ⟨y, hfA.symm ▸ hyA, hyV⟩
      rw [hfA] at hx
      exact (em (x ∈ K₁)).symm.imp id fun h => ⟨h, fun h1 => disjoint_left.1 hAA h1 hx⟩
    have hK₁C : K₁ ⊆ C \ A' := by
      rw [show K₁ = (K₁ \ A₁) ∪ A₁ from (sdiff_union_of_subset hK₁.rim_subset).symm]
      refine union_subset (subset_side hCo hCcl ?_ ?_ ⟨e₁ (v₀, δ / 2), he₁K v₀ _ (by linarith),
        hnear₁ _ (by rw [abs_of_pos (by linarith)]; linarith)⟩) hA₁
      · exact hK₁.isPuncturedAt.isPreconnected_sdiff
          (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
          (mem_singleton A₁)
      · exact disjoint_left.2 fun x hx hxA => hA'V hxA hx.1
    exact hmax i' C k r hr (hk ▸ hC) (hk ▸ hKK₁.trans hK₁C)
  have inC : ∀ S : Set (S2 × ℝ), IsPreconnected S → (∀ q ∈ S, d q ∉ A') → ((v₀, 2) : S2 × ℝ) ∈ S →
      d '' S ⊆ C \ A' := fun S hS hSA hmemS => subset_side hCo hCcl
    (hS.image d hd.continuous.continuousOn)
    (disjoint_left.2 fun _ ⟨q, hq, hqx⟩ hxA => hSA q hq (hqx ▸ hxA)) ⟨_, ⟨_, hmemS, rfl⟩, hi'⟩
  by_cases hmeet : (A' ∩ d '' univ ×ˢ Icc 0 3).Nonempty
  · -- the rim of the second cap is a graph near the first
    obtain ⟨u, hu, hug, hosc⟩ : ∃ u : S2 → ℝ, Continuous u ∧
        A' = (range fun v => d (v, u v)) ∧ ∀ v w, |u v - u w| < 1 := by
      obtain ⟨x, hx, hxd⟩ := hmeet
      obtain ⟨v, rfl⟩ := hk.subset hx
      obtain ⟨-, hgr⟩ := hnd k ⟨_, ⟨(v, r), ⟨mem_univ _, by
        rcases hr with rfl | rfl <;> norm_num⟩, rfl⟩, hxd⟩
      obtain ⟨u, hu, hug, hosc⟩ := hgr r hr
      exact ⟨u, hu, hk.trans hug, hosc⟩
    obtain ⟨v₁, hv₁⟩ : ∃ v, u v ∈ Icc (0 : ℝ) 3 := by
      obtain ⟨x, hx, ⟨v, t⟩, ⟨-, ht⟩, rfl⟩ := hmeet
      obtain ⟨w, hw⟩ := hug.subset hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hd.injective hw)
      exact ⟨w, ht⟩
    have hu2 : u v₀ ≠ 2 := fun h => hi'.2 (hug.symm.subset ⟨v₀, congrArg (fun t => d (v₀, t)) h⟩)
    have hgraph : ∀ q : S2 × ℝ, d q ∈ A' → q.2 = u q.1 := fun q hq => by
      obtain ⟨w, hw⟩ := hug.subset hq
      rw [← hd.injective hw]
    rcases lt_or_gt_of_ne hu2 with h2 | h2
    · -- the interior lies above
      have hu4 : ∀ v, u v < 4 := fun v => by linarith [(abs_lt.1 (hosc v v₁)).2, hv₁.2]
      obtain ⟨L, hL, hKL⟩ := hband (fun _ => 4) continuous_const fun _ => by norm_num
      refine conclude _ _ hL (fun q => d (q.1, 4 + q.2)) (hd.comp (IsOpenEmbedding.id.prodMap
        (Homeomorph.addLeft (4 : ℝ)).isOpenEmbedding)) (by simp) subset_union_left ?_
      have hS : range (fun q : S2 × ℝ => (q.1, u q.1 + Real.exp q.2)) = {q | u q.1 < q.2} := by
        refine subset_antisymm ?_ fun q hq => ⟨(q.1, Real.log (q.2 - u q.1)), ?_⟩
        · rintro _ ⟨q, rfl⟩; show u q.1 < u q.1 + _; linarith [Real.exp_pos q.2]
        · show (q.1, u q.1 + Real.exp (Real.log (q.2 - u q.1))) = q
          rw [Real.exp_log (by simpa using hq)]
          exact Prod.ext rfl (by ring)
      have hin := inC {q | u q.1 < q.2} (hS ▸ isPreconnected_range (by fun_prop))
        (fun q hq h => (ne_of_gt hq) (hgraph q h)) h2
      rintro _ ⟨v, rfl⟩
      exact hin ⟨(v, 4), hu4 v, rfl⟩
    · -- the interior lies below
      have hu0 : ∀ v, 0 < u v := fun v => by linarith [(abs_lt.1 (hosc v v₀)).1]
      have hS : range (fun q : S2 × ℝ => (q.1, u q.1 - Real.exp q.2)) = {q | q.2 < u q.1} := by
        refine subset_antisymm ?_ fun q hq => ⟨(q.1, Real.log (u q.1 - q.2)), ?_⟩
        · rintro _ ⟨q, rfl⟩; show u q.1 - _ < u q.1; linarith [Real.exp_pos q.2]
        · show (q.1, u q.1 - Real.exp (Real.log (u q.1 - q.2))) = q
          rw [Real.exp_log (by simpa using hq)]
          exact Prod.ext rfl (by ring)
      have hin := inC {q | q.2 < u q.1} (hS ▸ isPreconnected_range (by fun_prop))
        (fun q hq h => (ne_of_lt hq) (hgraph q h)) h2
      refine conclude K A hK d hd hd0 Subset.rfl ?_
      intro x hx
      obtain ⟨v, rfl⟩ := hd0.symm.subset hx
      exact hin ⟨(v, 0), hu0 v, rfl⟩
  · -- the second rim is away from the first
    have hin := inC (univ ×ˢ Icc (0 : ℝ) 3) (isPreconnected_univ.prod isPreconnected_Icc)
      (fun q hq h => hmeet ⟨_, h, q, hq, rfl⟩) ⟨trivial, by norm_num⟩
    refine conclude K A hK d hd hd0 Subset.rfl ?_
    intro x hx
    obtain ⟨v, rfl⟩ := hd0.symm.subset hx
    exact hin ⟨(v, 0), ⟨trivial, by norm_num⟩, rfl⟩

/-- **A closed three-manifold with finite fundamental group covered by necks and caps** whose
models are spherical space forms is a spherical space form. -/
theorem isSphericalSpaceForm_of_necks [IsManifold (𝓡 3) ∞ M] [∀ i, IsManifold (𝓡 3) ∞ (Q i)]
    (hcap : ∀ i, IsPuncturedWith (Q i) (EuclideanSpace ℝ (Fin 3)) (body i) (rim i))
    (hrim : ∀ i, ∃ j, ∃ s ∈ ({-1, 1} : Set ℝ), rim i = range fun v => c j (v, s))
    (hcover : ∀ x, (∃ j, x ∈ c j '' univ ×ˢ Ioo (-1 : ℝ) 1) ∨ ∃ i, x ∈ body i \ rim i)
    (hQ : ∀ i, Riemannian.IsSphericalSpaceForm 3 (Q i))
    {m : M} (hm : Finite (FundamentalGroup M m)) : Riemannian.IsSphericalSpaceForm 3 M := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : ∀ i, SecondCountableTopology (Q i) := fun i =>
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) (Q i)
  obtain ⟨i, ⟨e⟩⟩ := exists_homeomorph_model_of_necks hc hnear hcap hrim hcover
    (fun i => by
      obtain ⟨_, _, _, π, hπ, hd, _⟩ := hQ i
      exact ⟨π, isLocalHomeomorph_iff_isCoveringMap.1 hd.isLocalHomeomorph, hπ⟩)
    (fun d hd => Manifold3.not_isPreconnected_compl_of_finite hd m hm) (.inl ⟨m, hm⟩)
  obtain ⟨d⟩ := Manifold3.munkresWhitehead_nonempty_diffeomorph_proved e
  exact (hQ i).of_diffeomorph d.symm

end Necks

end NecksCaps

end
