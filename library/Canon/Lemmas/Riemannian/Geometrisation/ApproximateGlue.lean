/-
Gluing local parametrisations whose changes of chart converge into one approximate map.
-/
import Canon.Lemmas.Riemannian.Geometrisation.CompositionFamily
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing approximate maps

Charts `e b` of a manifold `H` and parametrisations `ψ i b` of open pieces of manifolds `M i` are
given such that the changes of parametrisation of the `M i` tend to the changes of chart of `H` with all
derivatives.  Then there are maps from `H` to the `M i` which, near each point of a given compact set,
tend to the chart of `H` when read in their parametrisations.  One modifies the map in one
chart at a time, by a convex combination in its coordinates; no centres of mass are needed.  In
Cheeger-Gromov compactness these are the embeddings of an exhaustion of the limit.

## Main definitions

* `SmoothConvergence.IsChartApproxAt`: maps tend near a point to a chart, read in parametrisations.

## Main results

* `SmoothConvergence.exists_isChartApproxAt_of_bumps`: the gluing along finitely many cutoffs.
* `SmoothConvergence.exists_isChartApproxAt`: the gluing along a compact set.
* `SmoothConvergence.exists_isChartApproxAt_univ`: the gluing over all of `H`, a base point kept.
-/

open Filter Set Metric Function
open scoped Topology ContDiff Manifold

namespace SmoothConvergence

variable {ι κ : Type*} {l : Filter ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] [ChartedSpace E H]
  [IsManifold 𝓘(ℝ, E) ∞ H] {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  {ψ : ∀ i, κ → OpenPartialHomeomorph E (M i)} {e : κ → OpenPartialHomeomorph H E}
  {F F' : ∀ i, H → M i} {a b : κ} {x : H}

/-- Near `x` the maps `F i` land in the images of the parametrisations `ψ i b` and, read in these,
tend to the chart `e b` with all derivatives. -/
def IsChartApproxAt (l : Filter ι) (ψ : ∀ i, κ → OpenPartialHomeomorph E (M i))
    (e : κ → OpenPartialHomeomorph H E) (F : ∀ i, H → M i) (b : κ) (x : H) : Prop :=
  (∀ᶠ p in l ×ˢ 𝓝 x, F p.1 p.2 ∈ (ψ p.1 b).target) ∧
    TendstoNearM 𝓘(ℝ, E) l (fun i y => (ψ i b).symm (F i y)) (e b) x

omit [IsManifold 𝓘(ℝ, E) ∞ H] [FiniteDimensional ℝ E] in
/-- Maps that eventually agree near the point approximate alike. -/
theorem IsChartApproxAt.congr (h : IsChartApproxAt l ψ e F b x)
    (he : ∀ᶠ p in l ×ˢ 𝓝 x, F' p.1 p.2 = F p.1 p.2) : IsChartApproxAt l ψ e F' b x := by
  refine ⟨by filter_upwards [h.1, he] with p hp hp'; rwa [hp'], ?_⟩
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 he
  exact h.2.congr (W := {y | pb y}) hpb
    (hpa.mono fun i hi y hy => by simp only; rw [hp hi hy]) fun _ _ => rfl

omit [FiniteDimensional ℝ E] in
/-- The parametrised values tend to the chart value. -/
theorem IsChartApproxAt.tendsto_prod (h : IsChartApproxAt l ψ e F b x) :
    Tendsto (fun p : ι × H => (p.1, (ψ p.1 b).symm (F p.1 p.2))) (l ×ˢ 𝓝 x)
      (l ×ˢ 𝓝 (e b x)) :=
  tendsto_fst.prodMk fun _ hW => h.2.eventually_mem_prod hW

/-- The approximation passes to another chart whose changes of parametrisation converge. -/
theorem IsChartApproxAt.change (h : IsChartApproxAt l ψ e F b x) (hx : x ∈ (e b).source)
    (hmem : ∀ᶠ p in l ×ˢ 𝓝 (e b x), ψ p.1 b p.2 ∈ (ψ p.1 a).target)
    (hτ : TendstoNear l (fun i w => (ψ i a).symm (ψ i b w)) (e a ∘ (e b).symm) (e b x)) :
    IsChartApproxAt l ψ e F a x := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.tendsto_prod.eventually hmem, h.1] with p hp hp'
    rwa [(ψ p.1 b).right_inv hp'] at hp
  · obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 h.1
    refine (h.2.comp_family hτ).congr (W := {y | pb y} ∩ (e b).source)
      (inter_mem hpb ((e b).open_source.mem_nhds hx)) (hpa.mono fun i hi y hy => ?_) fun y hy => ?_
    · simp only [Function.comp_apply]
      rw [(ψ i b).right_inv (hp hi hy.1)]
    · simp only [Function.comp_apply]
      rw [(e b).left_inv hy.2]

variable (hes : ∀ b, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e b) (e b).source)
  (hsrc : ∀ b, ∀ z ∈ (e b).target, ∀ᶠ p in l ×ˢ 𝓝 z, p.2 ∈ (ψ p.1 b).source)
  (hτ : ∀ a b x, x ∈ (e a).source → x ∈ (e b).source →
    (∀ᶠ p in l ×ˢ 𝓝 (e b x), ψ p.1 b p.2 ∈ (ψ p.1 a).target) ∧
      TendstoNear l (fun i w => (ψ i a).symm (ψ i b w)) (e a ∘ (e b).symm) (e b x))

include hes hsrc hτ in
/-- **One step of gluing.** A cutoff supported in the domain of the chart `e b` modifies given
maps so that they also approximate the charts where the cutoff is one, and are `ψ i b ∘ e b` at
the points where it is one. -/
theorem exists_isChartApproxAt_step (F : ∀ i, H → M i) (b : κ) {η : H → ℝ}
    (hη : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ η) (hsupp : tsupport η ⊆ (e b).source) :
    ∃ F' : ∀ i, H → M i, (∀ i y, η y = 1 → F' i y = ψ i b (e b y)) ∧
      (∀ i y, y ∉ tsupport η → F' i y = F i y) ∧
      ∀ x, (x ∈ interior {y | η y = 1} ∨
          ∀ a, x ∈ (e a).source → IsChartApproxAt l ψ e F a x) →
        ∀ a, x ∈ (e a).source → IsChartApproxAt l ψ e F' a x := by
  classical
  set h : ι → H → E := fun i y =>
    η y • e b y + (1 - η y) • (ψ i b).symm (F i y) with hh
  refine ⟨fun i y => if y ∈ tsupport η then ψ i b (h i y) else F i y, fun i y hy => ?_,
    fun i y hy => if_neg hy, fun x hx a hxa => ?_⟩
  · show (if y ∈ tsupport η then ψ i b (h i y) else F i y) = _
    rw [if_pos (subset_tsupport _ (by simp [mem_support, hy]))]
    simp [hh, hy]
  by_cases hxt : x ∈ tsupport η
  · have hxb : x ∈ (e b).source := hsupp hxt
    suffices key : IsChartApproxAt l ψ e
        (fun i y => if y ∈ tsupport η then ψ i b (h i y) else F i y) b x from
      key.change hxb (hτ a b x hxa hxb).1 (hτ a b x hxa hxb).2
    have hcase : TendstoNearM 𝓘(ℝ, E) l h (e b) x ∧
        ∀ᶠ p in l ×ˢ 𝓝 x, p.2 ∉ tsupport η →
          F p.1 p.2 ∈ (ψ p.1 b).target ∧ h p.1 p.2 = (ψ p.1 b).symm (F p.1 p.2) := by
      rcases hx with hx | hold
      · have hone : {y | η y = 1} ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 hx
        refine ⟨(tendstoNearM_const (e b).open_source hxb (hes b)).congr hone
          (Eventually.of_forall fun i y (hy : η y = 1) => ?_) fun _ _ => rfl, ?_⟩
        · simp [hh, hy]
        · filter_upwards [tendsto_snd.eventually hone] with p hp hp'
          exact absurd (subset_tsupport _ (by simp [mem_support, hp])) hp'
      · have hFb := hold b hxb
        refine ⟨?_, ?_⟩
        · have hconst : TendstoNearM 𝓘(ℝ, E) l (fun _ => η) η x :=
            tendstoNearM_const isOpen_univ (mem_univ x) hη.contMDiffOn
          refine (((hconst.prodMk (tendstoNearM_const (e b).open_source hxb (hes b))).prodMk
            hFb.2).comp (Φ := fun q => q.1.1 • q.1.2 + (1 - q.1.1) • q.2) isOpen_univ
            (ContDiff.contDiffOn (by fun_prop)) (mem_univ _)).congr univ_mem
            (Eventually.of_forall fun i y _ => rfl) fun y _ => ?_
          simp only [Function.comp_apply]
          module
        · filter_upwards [hFb.1] with p hp hp'
          exact ⟨hp, by simp [hh, image_eq_zero_of_notMem_tsupport hp']⟩
    obtain ⟨htend, hoff⟩ := hcase
    have hsource : ∀ᶠ p in l ×ˢ 𝓝 x, h p.1 p.2 ∈ (ψ p.1 b).source :=
      (tendsto_fst.prodMk fun _ hW => htend.eventually_mem_prod hW).eventually
        (hsrc b _ ((e b).map_source hxb))
    have hG : ∀ᶠ p in l ×ˢ 𝓝 x,
        (if p.2 ∈ tsupport η then ψ p.1 b (h p.1 p.2) else F p.1 p.2) =
          ψ p.1 b (h p.1 p.2) ∧ h p.1 p.2 ∈ (ψ p.1 b).source := by
      filter_upwards [hoff, hsource] with p hp hp'
      refine ⟨?_, hp'⟩
      split_ifs with hy
      · rfl
      · rw [(hp hy).2, (ψ p.1 b).right_inv (hp hy).1]
    refine ⟨hG.mono fun p hp => by
      simp only; rw [hp.1]; exact (ψ p.1 b).map_source hp.2, ?_⟩
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 hG
    refine htend.congr (W := {y | pb y}) hpb (hpa.mono fun i hi y hy => ?_) fun _ _ => rfl
    simp only
    rw [(hp hi hy).1, (ψ i b).left_inv (hp hi hy).2]
  · have hold : ∀ a', x ∈ (e a').source → IsChartApproxAt l ψ e F a' x :=
      hx.resolve_left fun hx1 => hxt <|
        subset_tsupport _ (by simp [mem_support, show η x = 1 from interior_subset (X := H) hx1])
    refine (hold a hxa).congr ?_
    filter_upwards [tendsto_snd.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hxt)]
      with p hp
    exact if_neg hp

include hes hsrc hτ in
/-- **Gluing.** Given finitely many smooth cutoffs supported in chart domains, there are maps
`H → M i` approximating every chart at each point of the interior of a set where a cutoff is one. -/
theorem exists_isChartApproxAt_of_bumps [∀ i, Nonempty (M i)] {σ : Type*} (c : σ → κ)
    (η : σ → H → ℝ)
    (hη : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (η j)) (hsupp : ∀ j, tsupport (η j) ⊆ (e (c j)).source)
    (s : Finset σ) :
    ∃ F : ∀ i, H → M i, ∀ j ∈ s, ∀ x ∈ interior {y | η j y = 1}, ∀ a, x ∈ (e a).source →
      IsChartApproxAt l ψ e F a x := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨fun i _ => Classical.arbitrary (M i), fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | insert j₀ s _ ih =>
    obtain ⟨F, hF⟩ := ih
    obtain ⟨F', -, -, hF'⟩ := exists_isChartApproxAt_step hes hsrc hτ F (c j₀) (hη j₀) (hsupp j₀)
    refine ⟨F', fun j hj x hx => hF' x ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hjs
    · exact Or.inl hx
    · exact Or.inr (hF j hjs x hx)

include hes hsrc hτ in
/-- **Approximate maps along a compact set.** If the chart domains cover a compact set `K`, there
are maps `H → M i` that approximate every chart at each point of a neighbourhood of `K`. -/
theorem exists_isChartApproxAt [T2Space H] [∀ i, Nonempty (M i)] {K : Set H} (hK : IsCompact K)
    (hcov : K ⊆ ⋃ b, (e b).source) :
    ∃ (F : ∀ i, H → M i) (V : Set H), IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, ∀ a, x ∈ (e a).source →
      IsChartApproxAt l ψ e F a x := by
  have hbump : ∀ x : K, ∃ (b : κ) (f : SmoothBumpFunction 𝓘(ℝ, E) (x : H)),
      tsupport f ⊆ (e b).source := fun x => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hcov x.2)
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) (x : H)).mem_iff.1
      ((e b).open_source.mem_nhds hb)
    exact ⟨b, f, hf⟩
  choose c f hf using hbump
  have hone : ∀ x : K, (x : H) ∈ interior {y | f x y = 1} := fun x =>
    mem_interior_iff_mem_nhds.2 ((f x).eventuallyEq_one)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => interior {y | f x y = 1})
    (fun _ => isOpen_interior) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hone _⟩
  obtain ⟨F, hF⟩ := exists_isChartApproxAt_of_bumps (M := M) hes hsrc hτ c (fun x => f x)
    (fun x => (f x).contMDiff) hf t
  refine ⟨F, ⋃ x ∈ t, interior {y | f x y = 1}, isOpen_biUnion fun _ _ => isOpen_interior, ht,
    fun x hx a hxa => ?_⟩
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
  exact hF j hj x hxj a hxa

include hes hsrc hτ in
/-- **Global approximate maps.** If the chart domains cover `H`, one family of maps `H → M i`
approximates every chart at every point and is `ψ i o ∘ e o` at a given point of the domain of
`e o`.  The gluing steps are locally finite, so near each point the sequence of maps is eventually
constant. -/
theorem exists_isChartApproxAt_univ [T2Space H] [SigmaCompactSpace H] [∀ i, Nonempty (M i)]
    (hcov : ⋃ b, (e b).source = univ) {o : κ} {p : H} (hp : p ∈ (e o).source) :
    ∃ F : ∀ i, H → M i, (∀ i, F i p = ψ i o (e o p)) ∧
      ∀ x a, x ∈ (e a).source → IsChartApproxAt l ψ e F a x := by
  classical
  choose cb hcb using fun x : H => mem_iUnion.1 (hcov.symm ▸ mem_univ x : x ∈ ⋃ b, (e b).source)
  obtain ⟨σ, f, hf⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ, E) (s := (univ : Set H))
    isClosed_univ (U := fun x => (e (cb x)).source) fun x _ => (e (cb x)).open_source.mem_nhds (hcb x)
  have : Countable σ := by
    refine countable_univ_iff.1 (f.locallyFinite.countable_univ fun i => ⟨f.c i, ?_⟩)
    rw [mem_support, (f.toFun i).eq_one]
    exact one_ne_zero
  obtain ⟨_⟩ := nonempty_encodable σ
  -- the cutoff and chart of each step
  let η : ℕ → H → ℝ := fun k => (Encodable.decode₂ σ k).elim (fun _ => 0) fun i => f.toFun i
  let c : ℕ → κ := fun k => (Encodable.decode₂ σ k).elim o fun i => cb (f.c i)
  have hη : ∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (η k) := fun k => by
    simp only [η]
    cases Encodable.decode₂ σ k with
    | none => exact contMDiff_const
    | some i => exact (f.toFun i).contMDiff
  have hsupp : ∀ k, tsupport (η k) ⊆ (e (c k)).source := fun k => by
    simp only [η, c]
    cases Encodable.decode₂ σ k with
    | none => simp
    | some i => exact hf i
  choose step hstep₁ hstep₂ hstep₃ using fun (F : ∀ i, H → M i) k =>
    exists_isChartApproxAt_step hes hsrc hτ F (c k) (hη k) (hsupp k)
  let G : ℕ → ∀ i, H → M i :=
    fun k => Nat.rec (fun i _ => Classical.arbitrary (M i)) (fun j Gj => step Gj j) k
  have hG : ∀ k, G (k + 1) = step (G k) k := fun k => rfl
  -- near each point the steps stop
  have hfin : ∀ x, ∃ W ∈ 𝓝 x, ∃ J, ∀ y ∈ W, ∀ j ≥ J, ∀ i, G j i y = G J i y := by
    intro x
    obtain ⟨W, hW, hWfin⟩ := f.locallyFinite.closure x
    obtain ⟨N, hN⟩ := (hWfin.image Encodable.encode).bddAbove
    refine ⟨W, hW, N + 1, fun y hy j hj i => ?_⟩
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [hG, hstep₂ _ _ i y fun hty => ?_, ih]
      rcases hd : Encodable.decode₂ σ j with _ | k
      · simp [η, hd] at hty
      · have h1 : j ≤ N := hN ⟨k, ⟨y, by simpa [η, hd, tsupport] using hty, hy⟩,
          Encodable.mem_decode₂.1 hd⟩
        omega
  choose W hW J hJ using hfin
  let F : ∀ i, H → M i := fun i y => G (J y) i y
  have hFG : ∀ x, ∀ y ∈ W x, ∀ j ≥ J x, ∀ i, F i y = G j i y := fun x y hy j hj i => by
    show G (J y) i y = _
    rw [← hJ y y (mem_of_mem_nhds (hW y)) (max (J x) (J y)) (le_max_right _ _),
      hJ x y hy (max (J x) (J y)) (le_max_left _ _), hJ x y hy j hj]
  have hF : ∀ x a, x ∈ (e a).source → IsChartApproxAt l ψ e F a x := by
    intro x a hxa
    obtain ⟨k, hk⟩ : ∃ k, x ∈ interior {y | f.toFun k y = 1} :=
      ⟨f.ind x (mem_univ x), mem_interior_iff_mem_nhds.2 (f.eventuallyEq_one x (mem_univ x))⟩
    set j₀ := Encodable.encode k
    have hx : x ∈ interior {y | η j₀ y = 1} := by
      simpa [η, j₀, Encodable.encodek₂] using hk
    have hall : ∀ j ≥ j₀ + 1, ∀ a, x ∈ (e a).source → IsChartApproxAt l ψ e (G j) a x := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact hstep₃ (G j₀) j₀ x (Or.inl hx)
      | succ j _ ih => exact hstep₃ (G j) j x (Or.inr ih)
    refine (hall (max (j₀ + 1) (J x)) (le_max_left _ _) a hxa).congr ?_
    filter_upwards [tendsto_snd.eventually (hW x)] with q hq
    exact hFG x q.2 hq _ (le_max_right _ _) q.1
  obtain ⟨g, -, hg⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) p).mem_iff.1
    ((e o).open_source.mem_nhds hp)
  obtain ⟨F', hF'p, -, hF'⟩ := exists_isChartApproxAt_step hes hsrc hτ F o g.contMDiff hg
  exact ⟨F', fun i => hF'p i p g.eq_one, fun x => hF' x (Or.inr (hF x))⟩

end SmoothConvergence
