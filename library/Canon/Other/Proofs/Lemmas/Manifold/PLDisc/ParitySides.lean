import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Sides
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Cut

/-!
# The two sides of a surface against a set of triangles

Let a refined surface meet the space of a set of triangles only in edges, each inside one
triangle of the set and crossing it transversally, and let a two-valued function be constant off
that space and change across each triangle. Then its values at the triangles of the surface are
two sides which change exactly across those edges.

## Main results

* `Canon.PLDisc.not_subset_convexHull_of_affineSpan_eq_top`
* `Canon.PLDisc.exists_opposite_signs`: at such an edge the two triangles lie on opposite sides.
* `Canon.PLDisc.exists_sided_of_parity`
-/

noncomputable section

namespace Canon.PLDisc

open Finset TriangleSurface Filter Topology

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {S T : Finset (Finset E)}

omit [DecidableEq E] in
/-- A triangle spans the plane of any triangle whose hull contains it. -/
private theorem affineSpan_eq_of_subset {s a : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ha : AffineIndependent ℝ ((↑) : a → E))
    (hcard : s.card = a.card) (hne : a.Nonempty)
    (hsub : (s : Set E) ⊆ convexHull ℝ (a : Set E)) :
    affineSpan ℝ (s : Set E) = affineSpan ℝ (a : Set E) := by
  have hrange : ∀ r : Finset E, Set.range ((↑) : r → E) = (r : Set E) :=
    fun r => Subtype.range_coe
  rw [← hrange s]
  refine hs.affineSpan_eq_of_le_of_card_eq_finrank_add_one ?_ ?_
  · rw [hrange, affineSpan_le]
    exact hsub.trans (convexHull_subset_affineSpan _)
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 hne.card_pos
    have := ha.finrank_vectorSpan (n := n) (by simp [hn])
    rw [hrange] at this
    rw [direction_affineSpan, Fintype.card_coe, this]
    omega

omit [DecidableEq E] in
/-- The linear part of an affine function on a difference. -/
private theorem apply_sub_eq (ℓ : E →ᴬ[ℝ] ℝ) (z w : E) : ℓ.contLinear (z - w) = ℓ z - ℓ w := by
  have h₁ := congrFun ℓ.decomp z
  have h₂ := congrFun ℓ.decomp w
  simp only [Pi.add_apply, Function.const_apply] at h₁ h₂
  rw [map_sub, h₁, h₂]
  ring

omit [DecidableEq E] in
/-- An affine function along a difference. -/
private theorem apply_eq_add (ℓ : E →ᴬ[ℝ] ℝ) (z w : E) : ℓ z = ℓ.contLinear (z - w) + ℓ w := by
  rw [apply_sub_eq, sub_add_cancel]

omit [DecidableEq E] in
/-- An affine function that vanishes on the vertices vanishes on the span. -/
private theorem eq_zero_of_mem_affineSpan {s : Finset E} {ℓ : E →ᴬ[ℝ] ℝ}
    (h : ∀ v ∈ s, ℓ v = 0) {z : E} (hz : z ∈ affineSpan ℝ (s : Set E)) : ℓ z = 0 := by
  refine affineSpan_induction (p := fun z => ℓ z = 0) hz (fun v hv => h v hv)
    fun c u v z hu hv hz => ?_
  simp only [vsub_eq_sub, vadd_eq_add]
  rw [apply_eq_add ℓ _ z, add_sub_cancel_right, map_smul, apply_sub_eq, hu, hv, hz]
  simp

omit [DecidableEq E] in
/-- A nonconstant affine function vanishes on any three points. -/
theorem exists_affine_ne_zero_of_card_le_three {τ : Finset E} (hτ : τ.card ≤ 3) :
    ∃ ℓ : E →ᴬ[ℝ] ℝ, (∀ v ∈ τ, ℓ v = 0) ∧ ∃ d, ℓ.contLinear d ≠ 0 := by
  rcases τ.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toContinuousAffineMap, by simp,
      EuclideanSpace.single 0 1, ?_⟩
    simp
  classical
  have hrank : Module.finrank ℝ (vectorSpan ℝ (τ : Set E)) ≤ 2 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (Finset.card_pos.2 ⟨v₀, hv₀⟩)
    have := finrank_vectorSpan_image_finset_le ℝ id τ hn
    rw [Finset.image_id] at this
    omega
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top (vectorSpan ℝ (τ : Set E))
    (lt_top_iff_ne_top.2 fun h => by
      rw [h, finrank_top, finrank_euclideanSpace_fin] at hrank
      omega)
  let g : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f
  refine ⟨g.toContinuousAffineMap - ContinuousAffineMap.const ℝ E (g v₀), fun v hv => ?_, ?_⟩
  · have := hf (vsub_mem_vectorSpan ℝ hv hv₀)
    simpa [g, LinearMap.mem_ker, sub_eq_zero] using this
  · obtain ⟨d, hd⟩ : ∃ d, f d ≠ 0 := not_forall.1 fun h => hf0 (LinearMap.ext h)
    exact ⟨d, by simpa [g] using hd⟩

/-- A triangle in a triangle transversal to a third one does not lie in the latter. -/
theorem not_subset_convexHull_of_affineSpan_eq_top {s a τ : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ha : AffineIndependent ℝ ((↑) : a → E))
    (hcard : s.card = a.card) (hne : a.Nonempty) (hτ : τ.card ≤ 3)
    (hsub : (s : Set E) ⊆ convexHull ℝ (a : Set E))
    (htop : affineSpan ℝ (↑(a ∪ τ) : Set E) = ⊤) :
    ¬(s : Set E) ⊆ convexHull ℝ (τ : Set E) := by
  intro hsτ
  obtain ⟨ℓ, hℓ, d, hd⟩ := exists_affine_ne_zero_of_card_le_three hτ
  have hzero : ∀ v ∈ a ∪ τ, ℓ v = 0 := fun v hv => by
    rcases Finset.mem_union.1 hv with hv | hv
    · refine eq_zero_of_mem_affineSpan (fun u hu => ?_)
        (affineSpan_eq_of_subset hs ha hcard hne hsub ▸ subset_affineSpan ℝ _ hv :
          v ∈ affineSpan ℝ (s : Set E))
      exact eq_zero_of_mem_affineSpan hℓ (convexHull_subset_affineSpan _ (hsτ hu))
    · exact hℓ v hv
  have hall : ∀ z, ℓ z = 0 := fun z => eq_zero_of_mem_affineSpan hzero (htop ▸ trivial)
  exact hd (by simpa [hall] using apply_sub_eq ℓ d 0)

/-- At an edge inside a triangle of `T` and inside a triangle transversal to it, the two triangles
of the refinement lie on opposite sides of the plane of the latter. -/
theorem exists_opposite_signs (hT : IsEmbedded T id) (hS : IsSurfaceRefinement S T)
    {e s t a τ : Finset E} (he : e.card = 2) (hs : s ∈ S) (ht : t ∈ S) (hes : e ⊆ s)
    (het : e ⊆ t) (hne : s ≠ t) {m : E} (hm : m ∈ openFace e) (ha : a ∈ T)
    (hma : m ∈ openFace a) (hτ : τ.card ≤ 3) (heτ : (e : Set E) ⊆ convexHull ℝ (τ : Set E))
    (htop : affineSpan ℝ (↑(a ∪ τ) : Set E) = ⊤) :
    ∃ ℓ : E →ᴬ[ℝ] ℝ, (∀ v ∈ τ, ℓ v = 0) ∧
      ∃ x ∈ s, x ∉ e ∧ ∃ y ∈ t, y ∉ e ∧ ℓ x < 0 ∧ 0 < ℓ y := by
  have indep : ∀ {U : Finset (Finset E)}, IsEmbedded U id → ∀ {r}, r ∈ U →
      AffineIndependent ℝ ((↑) : r → E) := fun hU _ hr => hU.affineIndependent _ hr
  have hcard : ∀ r ∈ S, r.card = a.card := fun r hr => by
    rw [hS.isEmbedded.card_eq r hr, hT.card_eq a ha]
  have hane : a.Nonempty := Finset.card_pos.1 (by rw [hT.card_eq a ha]; norm_num)
  have third : ∀ r ∈ S, e ⊆ r → ∃ x ∈ r, x ∉ e ∧ insert x e = r := fun r hr her => by
    obtain ⟨x, hx, hxr⟩ := Finset.exists_eq_insert_iff.2
      ⟨her, by rw [he, hS.isEmbedded.card_eq r hr]⟩
    exact ⟨x, hxr ▸ mem_insert_self x e, hx, hxr⟩
  -- both triangles lie in the triangle of the point
  have hin : ∀ r ∈ S, e ⊆ r → (r : Set E) ⊆ convexHull ℝ (a : Set E) := fun r hr her => by
    obtain ⟨a', ha', hra⟩ := hS.exists_superset r hr
    have hma' := hra (convexHull_mono (coe_subset.2 her) (openFace_subset_convexHull _ hm))
    have hint := hT.convexHull_inter a ha a' ha'
      ⟨by simpa using openFace_subset_convexHull _ hma, by simpa using hma'⟩
    have hsub := subset_of_mem_openFace (indep hT ha) subset_rfl inter_subset_left hma
      (by simpa using hint)
    obtain rfl : a = a' := eq_of_subset_of_card_le (hsub.trans inter_subset_right)
      (by rw [hT.card_eq a ha, hT.card_eq a' ha'])
    exact (subset_convexHull ℝ _).trans hra
  obtain ⟨ℓ, hℓ, d, hd⟩ := exists_affine_ne_zero_of_card_le_three hτ
  have hℓe : ∀ v ∈ e, ℓ v = 0 := fun v hv =>
    eq_zero_of_mem_affineSpan hℓ (convexHull_subset_affineSpan _ (heτ hv))
  have hoff : ∀ r ∈ S, e ⊆ r → ∀ x ∈ r, x ∉ e → ℓ x ≠ 0 := fun r hr her x hx hxe h0 => by
    obtain rfl : insert x e = r := eq_of_subset_of_card_le (insert_subset hx her)
      (by rw [card_insert_of_notMem hxe, he, hS.isEmbedded.card_eq r hr])
    have hspan := affineSpan_eq_of_subset (indep hS.isEmbedded hr) (indep hT ha) (hcard _ hr)
      hane (hin _ hr her)
    have hall : ∀ z, ℓ z = 0 := fun z => by
      refine eq_zero_of_mem_affineSpan (s := a ∪ τ) (fun v hv => ?_) (htop ▸ trivial)
      rcases Finset.mem_union.1 hv with hv | hv
      · refine eq_zero_of_mem_affineSpan (s := insert x e) (fun u hu => ?_)
          (hspan ▸ subset_affineSpan ℝ _ hv)
        rcases Finset.mem_insert.1 hu with rfl | hu
        exacts [h0, hℓe u hu]
      · exact hℓ v hv
    exact hd (by simpa [hall] using apply_sub_eq ℓ d 0)
  obtain ⟨x, hx, hxe, hxs⟩ := third s hs hes
  obtain ⟨y, hy, hye, hyt⟩ := third t ht het
  have hx0 := hoff s hs hes x hx hxe
  have hy0 := hoff t ht het y hy hye
  suffices h : ℓ x * ℓ y < 0 by
    rcases lt_or_gt_of_ne hx0 with h1 | h1
    · exact ⟨ℓ, hℓ, x, hx, hxe, y, hy, hye, h1, by nlinarith⟩
    · exact ⟨-ℓ, fun v hv => by simp [hℓ v hv], x, hx, hxe, y, hy, hye, by simpa using h1,
        by simp only [ContinuousAffineMap.coe_neg, Pi.neg_apply]; nlinarith⟩
  by_contra hsame
  push Not at hsame
  -- on one side the triangles would overlap next to the edge
  have hys : y ∈ affineSpan ℝ (s : Set E) := by
    rw [affineSpan_eq_of_subset (indep hS.isEmbedded hs) (indep hT ha) (hcard s hs) hane
      (hin s hs hes)]
    exact convexHull_subset_affineSpan _ (hin t ht het hy)
  obtain ⟨c, hc, hyc⟩ : ∃ c : E → ℝ, ∑ v ∈ s, c v = 1 ∧ ∑ v ∈ s, c v • v = y := by
    rw [← Subtype.range_coe (s := (s : Set E))] at hys
    obtain ⟨c, hc, hyc⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hys
    refine ⟨fun v => if hv : v ∈ s then c ⟨v, hv⟩ else 0, ?_, ?_⟩
    · rw [← Finset.sum_coe_sort]
      simpa using hc
    · rw [hyc, Finset.univ.affineCombination_eq_linear_combination _ _ hc, ← Finset.sum_coe_sort]
      simp
  have hℓy : ℓ y = c x * ℓ x := by
    rw [← hyc, show ℓ (∑ v ∈ s, c v • v) = _ from affine_map_finsetSum ℓ s hc id,
      sum_eq_single_of_mem x hx fun v hv hvx => by
      simp [hℓe v ((Finset.mem_insert.1 (hxs ▸ hv)).resolve_left hvx)]]
    simp
  have hcx : 0 < c x := by
    rcases lt_or_gt_of_ne hx0 with h1 | h1 <;> rcases lt_or_gt_of_ne hy0 with h2 | h2 <;>
      nlinarith
  obtain ⟨w, hw, hw₁, rfl⟩ := hm
  set W : E → ℝ := fun v => if v ∈ e then w v else 0
  obtain ⟨ε, hε₀, hε₁, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ v ∈ e, 0 < (1 - ε) * w v + ε * c v := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 ∧ ∀ v ∈ e, 0 < (1 - ε) * w v + ε * c v := by
      refine (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one)).and ?_
      rw [Finset.eventually_all]
      intro v hv
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      have : Continuous fun ε : ℝ => (1 - ε) * w v + ε * c v := by fun_prop
      exact this.tendsto 0 |>.eventually_const_lt (by simpa using hw v hv)
    obtain ⟨ε, hε₀, h⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and hev).exists
    exact ⟨ε, hε₀, h⟩
  have hW : ∀ {r}, e ⊆ r → ∑ v ∈ r, W v = 1 ∧ ∑ v ∈ r, W v • v = ∑ v ∈ e, w v • v := fun h => by
    simp [W, ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 h, hw₁]
  let Ws : E → ℝ := fun v => if v ∈ s then (1 - ε) * W v + ε * c v else 0
  let Wt : E → ℝ := fun v => if v ∈ t then (1 - ε) * W v + ε * (Pi.single y 1 : E → ℝ) v else 0
  have hWs : IsWeight s Ws := by
    refine ⟨fun v => ?_, fun v hv => if_neg hv, ?_⟩
    · simp only [Ws]
      split_ifs with hv
      · by_cases hve : v ∈ e
        · simpa [W, hve] using (hε v hve).le
        · obtain rfl := (Finset.mem_insert.1 (hxs ▸ hv)).resolve_right hve
          simp [W, hve]
          positivity
      · rfl
    · rw [sum_congr rfl fun v hv => if_pos hv, sum_add_distrib, ← mul_sum, ← mul_sum,
        (hW hes).1, hc]
      ring
  have hWt : IsWeight t Wt := by
    refine ⟨fun v => ?_, fun v hv => if_neg hv, ?_⟩
    · simp only [Wt]
      split_ifs with hv
      · refine add_nonneg (mul_nonneg (by linarith) ?_) (mul_nonneg hε₀.le ?_)
        · simp only [W]; split_ifs with hve; exacts [(hw v hve).le, le_rfl]
        · rcases eq_or_ne v y with rfl | h <;> simp [*]
      · rfl
    · rw [sum_congr rfl fun v hv => if_pos hv, sum_add_distrib, ← mul_sum, ← mul_sum,
        (hW het).1, sum_pi_single', if_pos hy]
      ring
  have heq := congrFun (hS.isEmbedded.weight_eq hs ht hWs hWt (by
    simp only [id]
    rw [sum_congr rfl (g := fun v => ((1 - ε) * W v + ε * c v) • v)
        fun v hv => by simp [Ws, hv],
      sum_congr (s₁ := t) rfl
        (g := fun v => ((1 - ε) * W v + ε * (Pi.single y 1 : E → ℝ) v) • v)
        fun v hv => by simp [Wt, hv]]
    simp only [add_smul, mul_smul, sum_add_distrib, ← smul_sum, (hW hes).2, (hW het).2, hyc]
    rw [sum_eq_single_of_mem y hy fun v _ h => by simp [h]]
    simp)) x
  have hxt : x ∉ t := fun h => hne (by
    rw [← hxs, ← hyt, (Finset.mem_insert.1 (hyt ▸ h)).resolve_right hxe])
  simp [Ws, Wt, W, hx, hxe, hxt] at heq
  rcases heq with h | h <;> linarith

omit [DecidableEq E] in
/-- Of two values with sum one just one is zero. -/
private theorem not_iff_of_add_eq_one : ∀ u v : ZMod 2, u + v = 1 → ¬(u = 0 ↔ v = 0) := by
  decide

/-- **The sides.** A function that is constant off finitely many triangles and changes across
each of them gives sides on a surface refined at them and transversal to them. -/
theorem exists_sided_of_parity (hT : IsEmbedded T id) (hS : IsSurfaceRefinement S T)
    {Z : Finset (Finset E)} {G : Finset (Finset E)} {σ : E → ZMod 2}
    (hcut : ∀ s ∈ S, ∀ τ ∈ Z, ∀ W, IsWeight s W → ∑ v ∈ s, W v • v ∈ convexHull ℝ (τ : Set E) →
      ∀ v, 0 < W v → v ∈ convexHull ℝ (τ : Set E))
    (hoff : ∀ s ∈ S, ∀ τ ∈ Z, ¬(s : Set E) ⊆ convexHull ℝ (τ : Set E))
    (hG : ∀ e, e ∈ G ↔ e ∈ boundary S ∨
      e ∈ edges S ∧ ∃ τ ∈ Z, (e : Set E) ⊆ convexHull ℝ (τ : Set E))
    (hinner : ∀ e ∈ G, e ∉ boundary S → ∃ m ∈ openFace e, ∃ a ∈ T, ∃ τ ∈ Z, τ.card ≤ 3 ∧
      m ∈ openFace a ∧ m ∈ openFace τ ∧ (∀ τ' ∈ Z, m ∈ convexHull ℝ (τ' : Set E) → τ' = τ) ∧
      affineSpan ℝ (↑(a ∪ τ) : Set E) = ⊤)
    (hconst : ∀ C : Set E, IsPreconnected C →
      (∀ τ ∈ Z, Disjoint C (convexHull ℝ (τ : Set E))) → ∀ x ∈ C, ∀ y ∈ C, σ x = σ y)
    (hflip : ∀ τ ∈ Z, ∀ m ∈ openFace τ, (∀ τ' ∈ Z, τ' ≠ τ → m ∉ convexHull ℝ (τ' : Set E)) →
      ∀ d ∉ vectorSpan ℝ (τ : Set E),
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), σ (m + ε • d) + σ (m - ε • d) = 1) :
    ∃ side, Sided S G side ∧ ∀ s ∈ S, ∀ z ∈ openFace s, side s = decide (σ z = 0) := by
  classical
  set U := ⋃ τ ∈ Z, convexHull ℝ (τ : Set E) with hU
  -- a point carried by all vertices of a face meets the triangles only with the face
  have hcut' : ∀ s ∈ S, ∀ f ⊆ s, ∀ z ∈ openFace f, ∀ τ ∈ Z, z ∈ convexHull ℝ (τ : Set E) →
      (f : Set E) ⊆ convexHull ℝ (τ : Set E) := by
    intro s hs f hfs z hz τ hτ hzτ v hv
    obtain ⟨w, hw, hw₁, rfl⟩ := hz
    refine hcut s hs τ hτ (fun u => if u ∈ f then w u else 0)
      ⟨fun u => ?_, fun u hu => if_neg fun h => hu (hfs h), ?_⟩ ?_ v
      (by simpa [mem_coe.1 hv] using hw v hv)
    · split_ifs with hu; exacts [(hw u hu).le, le_rfl]
    · simp [Finset.sum_ite_mem, Finset.inter_eq_right.2 hfs, hw₁]
    · simpa [ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hfs] using hzτ
  have hdisj : ∀ s ∈ S, Disjoint (openFace s) U := fun s hs => Set.disjoint_left.2
    fun z hz hzU => by
      obtain ⟨τ, hτ, hzτ⟩ := Set.mem_iUnion₂.1 hzU
      exact hoff s hs τ hτ (hcut' s hs s subset_rfl z hz τ hτ hzτ)
  have hne : ∀ s ∈ S, (openFace s).Nonempty := fun s hs =>
    openFace_nonempty (Finset.card_pos.1 (by rw [hS.isEmbedded.card_eq s hs]; norm_num))
  let side : Finset E → Bool := fun s =>
    if h : (openFace s).Nonempty then decide (σ h.some = 0) else false
  have hconst' : ∀ C : Set E, IsPreconnected C → Disjoint C U → ∀ x ∈ C, ∀ y ∈ C, σ x = σ y :=
    fun C hC hCU => hconst C hC fun τ hτ => hCU.mono_right
      (Set.subset_biUnion_of_mem (u := fun τ : Finset E => convexHull ℝ (τ : Set E)) hτ)
  have hside : ∀ s ∈ S, ∀ z ∈ openFace s, side s = decide (σ z = 0) := fun s hs z hz => by
    simp only [side, dif_pos (hne s hs)]
    rw [hconst' _ (convex_openFace s).isPreconnected (hdisj s hs) _ (hne s hs).some_mem _ hz]
  -- moving from a point of an edge towards the third vertex enters the triangle
  have hray : ∀ s ∈ S, ∀ e ⊆ s, ∀ m ∈ openFace e, ∀ x ∈ s, x ∉ e → insert x e = s →
      ∀ ε : ℝ, 0 < ε → ε < 1 → m + ε • (x - m) ∈ openFace s := by
    rintro s - e hes m ⟨w, hw, hw₁, rfl⟩ x hx hxe rfl ε hε₀ hε₁
    refine ⟨fun v => if v = x then ε else (1 - ε) * w v, fun v hv => ?_, ?_, ?_⟩
    · dsimp only
      split_ifs with hvx
      exacts [hε₀, mul_pos (by linarith) (hw v ((Finset.mem_insert.1 hv).resolve_left hvx))]
    · rw [sum_insert hxe, if_pos rfl,
        sum_congr rfl fun v hv => if_neg fun h : v = x => hxe (h ▸ hv), ← mul_sum, hw₁]
      ring
    · dsimp only
      rw [sum_insert hxe, if_pos rfl,
        sum_congr rfl fun v hv => by rw [if_neg fun h : v = x => hxe (h ▸ hv), mul_smul],
        ← smul_sum]
      module
  refine ⟨side, ⟨hS.isSurface, fun e he => (hG e).2 (.inl he), fun e he => ?_,
    fun e he s hs t ht hes het hst => ?_⟩, hside⟩
  · rcases (hG e).1 he with h | ⟨h, -⟩
    exacts [boundary_subset_edges h, h]
  have he2 := (mem_edges.1 he).1
  have third : ∀ r ∈ S, e ⊆ r → ∃ x, x ∈ r ∧ x ∉ e ∧ insert x e = r := fun r hr her => by
    obtain ⟨x, hx, hxr⟩ := Finset.exists_eq_insert_iff.2
      ⟨her, by rw [he2, hS.isEmbedded.card_eq r hr]⟩
    exact ⟨x, hxr ▸ mem_insert_self x e, hx, hxr⟩
  constructor
  · -- off the triangles a path through the edge joins the two
    intro hdiff
    by_contra hG'
    obtain ⟨m, hm⟩ := openFace_nonempty (Finset.card_pos.1 (he2 ▸ Nat.zero_lt_two) : e.Nonempty)
    have hmU : m ∉ U := fun hmU => by
      obtain ⟨τ, hτ, hmτ⟩ := Set.mem_iUnion₂.1 hmU
      exact hG' ((hG e).2 (.inr ⟨he, τ, hτ, hcut' s hs e hes m hm τ hτ hmτ⟩))
    have seg : ∀ r ∈ S, e ⊆ r → ∃ z ∈ openFace r, σ z = σ m := fun r hr her => by
      obtain ⟨x, hx, hxe, hxr⟩ := third r hr her
      refine ⟨m + (1 / 2 : ℝ) • (x - m), hray r hr e her m hm x hx hxe hxr _ (by norm_num)
        (by norm_num), hconst' (segment ℝ (m + (1 / 2 : ℝ) • (x - m)) m)
        (convex_segment _ _).isPreconnected ?_ _ (left_mem_segment ℝ _ _) _
        (right_mem_segment ℝ _ _)⟩
      rw [segment_symm, segment_eq_image']
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨c, ⟨hc₀, hc₁⟩, rfl⟩ hzU
      rcases hc₀.eq_or_lt with rfl | hc₀
      · exact hmU (by simpa using hzU)
      refine Set.disjoint_left.1 (hdisj r hr) ?_ hzU
      have := hray r hr e her m hm x hx hxe hxr (c * (1 / 2)) (by positivity) (by linarith)
      convert this using 1
      module
    obtain ⟨z, hz, hzm⟩ := seg s hs hes
    obtain ⟨z', hz', hzm'⟩ := seg t ht het
    exact hdiff (by rw [hside s hs z hz, hside t ht z' hz', hzm, hzm'])
  · -- across a triangle the function changes
    intro heG
    have hb : e ∉ boundary S := fun hb => by
      have hd := (mem_boundary.1 hb).2
      exact hst (card_le_one.1 (le_of_eq hd) s (mem_filter.2 ⟨hs, hes⟩) t
        (mem_filter.2 ⟨ht, het⟩))
    obtain ⟨m, hm, a, ha, τ, hτ, hτ3, hma, hmτ, huniq, htop⟩ := hinner e heG hb
    have heτ := hcut' s hs e hes m hm τ hτ (openFace_subset_convexHull _ hmτ)
    obtain ⟨ℓ, hℓ, x, hx, hxe, y, hy, hye, hlx, hly⟩ :=
      exists_opposite_signs hT hS he2 hs ht hes het hst hm ha hma hτ3 heτ htop
    have hxs : insert x e = s := eq_of_subset_of_card_le (insert_subset hx hes)
      (by rw [card_insert_of_notMem hxe, he2, hS.isEmbedded.card_eq s hs])
    have hyt : insert y e = t := eq_of_subset_of_card_le (insert_subset hy het)
      (by rw [card_insert_of_notMem hye, he2, hS.isEmbedded.card_eq t ht])
    have hℓm : ℓ m = 0 :=
      eq_zero_of_mem_affineSpan hℓ
        (convexHull_subset_affineSpan _ (openFace_subset_convexHull _ hmτ))
    -- near the point only the triangle is met
    obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ z ∈ Metric.ball m r, ∀ τ' ∈ Z,
        z ∈ convexHull ℝ (τ' : Set E) → τ' = τ := by
      have hclosed : IsClosed (⋃ τ' ∈ Z.erase τ, convexHull ℝ (τ' : Set E)) :=
        (Z.erase τ).finite_toSet.isClosed_biUnion fun τ' _ =>
          τ'.finite_toSet.isClosed_convexHull ℝ
      have hmem : m ∈ (⋃ τ' ∈ Z.erase τ, convexHull ℝ (τ' : Set E))ᶜ := fun h => by
        obtain ⟨τ', hτ', hmτ'⟩ := Set.mem_iUnion₂.1 h
        exact (Finset.mem_erase.1 hτ').1 (huniq τ' (Finset.mem_erase.1 hτ').2 hmτ')
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl m hmem
      exact ⟨r, hr, fun z hz τ' hτ' hzτ' => by_contra fun hne => hball hz
        (Set.mem_iUnion₂.2 ⟨τ', Finset.mem_erase.2 ⟨hne, hτ'⟩, hzτ'⟩)⟩
    have hnear : ∀ d : E, ∀ᶠ ε in 𝓝[>] (0 : ℝ), m + ε • d ∈ Metric.ball m r := fun d => by
      have : Continuous fun ε : ℝ => m + ε • d := by fun_prop
      exact eventually_nhdsWithin_of_eventually_nhds
        ((this.tendsto 0).eventually (Metric.isOpen_ball.eventually_mem (by simpa using hr)))
    have hxm : x - m ∉ vectorSpan ℝ (τ : Set E) := fun hmem => hlx.ne
      (eq_zero_of_mem_affineSpan hℓ (by
        rw [← direction_affineSpan] at hmem
        simpa using AffineSubspace.vadd_mem_of_mem_direction hmem
          (convexHull_subset_affineSpan _ (openFace_subset_convexHull _ hmτ))))
    obtain ⟨ε, hε₀, hε₁, hflipε, hn₁, hn₂⟩ :=
      ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and
        ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one)).and
        ((hflip τ hτ m hmτ (fun τ' hτ' hne hmem => hne (huniq τ' hτ' hmem)) (x - m) hxm).and
        ((hnear (-(x - m))).and (hnear (y - m)))))).exists
    have hsame : σ (m - ε • (x - m)) = σ (m + ε • (y - m)) := by
      refine hconst' (segment ℝ (m - ε • (x - m)) (m + ε • (y - m)))
        (convex_segment _ _).isPreconnected (Set.disjoint_left.2 fun z hz hzU => ?_) _
        (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _)
      obtain ⟨τ', hτ', hzτ'⟩ := Set.mem_iUnion₂.1 hzU
      obtain rfl := hball z ((convex_ball m r).segment_subset
        (by rwa [smul_neg, ← sub_eq_add_neg] at hn₁) hn₂ hz) τ' hτ' hzτ'
      have hz0 : ℓ z = 0 := eq_zero_of_mem_affineSpan hℓ (convexHull_subset_affineSpan _ hzτ')
      obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hz
      have hp' : 0 < ℓ (m - ε • (x - m)) := by
        rw [apply_eq_add ℓ _ m, sub_sub_cancel_left, map_neg, map_smul, apply_sub_eq, hℓm]
        have := mul_neg_of_pos_of_neg (Set.mem_Ioi.1 hε₀) hlx
        simp only [smul_eq_mul]
        linarith
      have hq' : 0 < ℓ (m + ε • (y - m)) := by
        rw [apply_eq_add ℓ _ m, add_sub_cancel_left, map_smul, apply_sub_eq, hℓm]
        have := mul_pos (Set.mem_Ioi.1 hε₀) hly
        simp only [smul_eq_mul]
        linarith
      have hval := Convex.combo_affine_apply (f := (ℓ : E →ᵃ[ℝ] ℝ)) (x := m - ε • (x - m))
        (y := m + ε • (y - m)) hpq
      simp only [ContinuousAffineMap.coe_toAffineMap, smul_eq_mul, hz0] at hval
      rcases hp.eq_or_lt with rfl | hp
      · obtain rfl : q = 1 := by linarith
        linarith
      · nlinarith
    rw [hside s hs _ (hray s hs e hes m hm x hx hxe hxs ε hε₀ hε₁),
      hside t ht _ (hray t ht e het m hm y hy hye hyt ε hε₀ hε₁), ← hsame]
    rw [Ne, decide_eq_decide]
    exact not_iff_of_add_eq_one _ _ hflipε

end Canon.PLDisc
