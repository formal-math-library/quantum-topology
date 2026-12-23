import Canon.Other.Proofs.Lemmas.Manifold.PL.LocalStructure
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The faces around a face of a polyhedral manifold are connected

A convex open piece of a half-space stays connected when finitely many affine subspaces of
codimension two are removed, so at a point with a chart the largest faces around a face are joined
through faces with one vertex less.
-/

open Set Topology

namespace Canon

section Avoid

variable {n : ℕ}

/-- The affine span of at most `n` points has no inner points in `ℝⁿ`. -/
theorem interior_affineSpan_eq_empty (q : Finset (Fin n → ℝ)) (hq : q.card ≤ n) :
    interior ((affineSpan ℝ (q : Set (Fin n → ℝ))) : Set (Fin n → ℝ)) = ∅ := by
  classical
  rw [← not_nonempty_iff_eq_empty]
  intro hne
  have htop : affineSpan ℝ (q : Set (Fin n → ℝ)) = ⊤ := by
    refine top_le_iff.1 ((isOpen_interior.affineSpan_eq_top hne).ge.trans ?_)
    exact (affineSpan_le (k := ℝ)).2 interior_subset
  have hdir : vectorSpan ℝ (q : Set (Fin n → ℝ)) = ⊤ := by
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
  rcases Nat.eq_zero_or_pos q.card with h0 | h0
  · rw [Finset.card_eq_zero.1 h0] at htop
    simp at htop
  · obtain ⟨k, hk⟩ : ∃ k, q.card = k + 1 := ⟨q.card - 1, by omega⟩
    have := finrank_vectorSpan_image_finset_le (k := ℝ) (id : (Fin n → ℝ) → Fin n → ℝ) q hk
    rw [Finset.image_id, hdir, finrank_top, Module.finrank_fin_fun] at this
    omega

/-- Removing finitely many affine subspaces, each spanned by fewer than `n` points, leaves a
convex subset of `ℝⁿ` with inner points connected. -/
theorem isPreconnected_diff_affineSpan {C : Set (Fin n → ℝ)} (hC : Convex ℝ C)
    (hne : (interior C).Nonempty) {S : Set (Finset (Fin n → ℝ))} (hS : S.Finite)
    (hcard : ∀ q ∈ S, q.card + 1 ≤ n) :
    IsPreconnected (C \ ⋃ q ∈ S, (affineSpan ℝ (q : Set (Fin n → ℝ)) : Set (Fin n → ℝ))) := by
  classical
  refine isPreconnected_of_forall_pair fun a ha b hb ↦ ?_
  let D : Set (Fin n → ℝ) := ⋃ q ∈ S,
    ((affineSpan ℝ ((insert a q : Finset _) : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) ∪
      (affineSpan ℝ ((insert b q : Finset _) : Set (Fin n → ℝ)) : Set (Fin n → ℝ)))
  have hclosed : ∀ q : Finset (Fin n → ℝ),
      IsClosed ((affineSpan ℝ (q : Set (Fin n → ℝ))) : Set (Fin n → ℝ)) := fun q ↦
    AffineSubspace.closed_of_finiteDimensional _
  have hD : interior D = ∅ := interior_biUnion_eq_empty hS
    (fun q _ ↦ (hclosed _).union (hclosed _)) fun q hq ↦ by
      rw [interior_union_isClosed_of_interior_empty (hclosed _)
        (interior_affineSpan_eq_empty _ ((Finset.card_insert_le b q).trans (hcard q hq))),
        interior_affineSpan_eq_empty _ ((Finset.card_insert_le a q).trans (hcard q hq))]
  obtain ⟨m, hmC, hmD⟩ : (interior C \ D).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty]
    exact fun h ↦ hne.ne_empty (subset_empty_iff.1 (hD ▸ interior_maximal h isOpen_interior))
  have key : ∀ p ∈ C \ ⋃ q ∈ S, (affineSpan ℝ (q : Set (Fin n → ℝ)) : Set (Fin n → ℝ)),
      (∀ q ∈ S, m ∉ affineSpan ℝ ((insert p q : Finset _) : Set (Fin n → ℝ))) →
      segment ℝ p m ⊆ C \ ⋃ q ∈ S, (affineSpan ℝ (q : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    intro p hp hm z hz
    refine ⟨hC.segment_subset hp.1 (interior_subset hmC) hz, fun hzu ↦ ?_⟩
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hzu
    have hzp : z ≠ p := fun h ↦ hp.2 (mem_iUnion₂.2 ⟨q, hq, h ▸ hzq⟩)
    rw [segment_eq_image'] at hz
    obtain ⟨θ, -, rfl⟩ := hz
    have hθ : θ ≠ 0 := fun h ↦ hzp (by simp [h])
    have hmem : p + θ • (m - p) ∈ affineSpan ℝ ((insert p q : Finset _) : Set (Fin n → ℝ)) :=
      affineSpan_mono ℝ (Finset.coe_subset.2 (Finset.subset_insert p q)) hzq
    have hpmem : p ∈ affineSpan ℝ ((insert p q : Finset _) : Set (Fin n → ℝ)) :=
      subset_affineSpan ℝ _ (Finset.mem_insert_self p q)
    have hline := AffineMap.lineMap_mem (Q := affineSpan ℝ ((insert p q : Finset _) :
      Set (Fin n → ℝ))) θ⁻¹ hpmem hmem
    rw [AffineMap.lineMap_apply_module'] at hline
    simp [smul_smul, inv_mul_cancel₀ hθ] at hline
    exact hm q hq (by rwa [Finset.coe_insert])
  refine ⟨segment ℝ a m ∪ segment ℝ m b, union_subset ?_ ?_,
    .inl (left_mem_segment ℝ a m), .inr (right_mem_segment ℝ m b),
    IsPreconnected.union m (right_mem_segment ℝ a m) (left_mem_segment ℝ m b)
      (convex_segment a m).isPreconnected (convex_segment m b).isPreconnected⟩
  · exact key a ha fun q hq h ↦ hmD (mem_iUnion₂.2 ⟨q, hq, .inl h⟩)
  · rw [segment_symm]
    exact key b hb fun q hq h ↦ hmD (mem_iUnion₂.2 ⟨q, hq, .inr h⟩)

end Avoid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Geometry.SimplicialComplex ℝ E} {s : Finset E} {n : ℕ} [NeZero n]
  {U : Set E} {f : E → Fin n → ℝ} {x : E}

/-- Two largest faces around a face are adjacent when they share all vertices but one. -/
def AdjAround [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) (n : ℕ) (s a b : Finset E) :
    Prop :=
  (a ∈ K.faces ∧ s ⊆ a ∧ a.card = n + 1) ∧ (b ∈ K.faces ∧ s ⊆ b ∧ b.card = n + 1) ∧
    (a ∩ b).card = n

/-- At a point with a chart any two largest faces around its face are joined by adjacent ones. -/
theorem reflTransGen_adjAround [DecidableEq E] (hK : K.faces.Finite)
    (hf : IsPLChartOn n K.space U f) (hs : s ∈ K.faces) (hxs : x ∈ openFace s) (hxU : x ∈ U)
    {a b : Finset E} (ha : a ∈ K.faces) (hsa : s ⊆ a) (hac : a.card = n + 1)
    (hb : b ∈ K.faces) (hsb : s ⊆ b) (hbc : b.card = n + 1) :
    Relation.ReflTransGen (AdjAround K n s) a b := by
  classical
  by_contra hab
  let T : Set (Finset E) := {t ∈ K.faces | s ⊆ t ∧ t.card = n + 1}
  let A : Set (Finset E) := {t ∈ T | Relation.ReflTransGen (AdjAround K n s) a t}
  let B : Set (Finset E) := {t ∈ T | ¬ Relation.ReflTransGen (AdjAround K n s) a t}
  have hxX : x ∈ K.space ∩ U := ⟨openFace_subset_space hs hxs, hxU⟩
  obtain ⟨V, hV, hxV, hVs⟩ := exists_star_nhds hK hs hxs
  obtain ⟨U₀, hU₀, G, hG, hGf⟩ := hf.isPiecewiseAffineOn.2 x hxX
  obtain ⟨V₁, hV₁, hxV₁, hV₁U₀⟩ := mem_nhdsWithin.1 hU₀
  let c : {y : Fin n → ℝ // 0 ≤ y 0} → Fin n → ℝ := Subtype.val
  obtain ⟨O, hO, hxO, -, h, hc, -, hm, -, hval⟩ := hf.exists_param (hV.inter hV₁)
    ⟨hxX, hxV, hxV₁⟩ (c := c) continuous_subtype_val Subtype.val_injective isOpen_univ
    (z₀ := ⟨f x, hf.nonneg hxX⟩) trivial rfl fun z _ ↦ z.2
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO' _ hxO
  let P : Set (Fin n → ℝ) := Metric.ball (f x) ε ∩ {y | 0 ≤ y 0}
  let k : (Fin n → ℝ) → E := fun y ↦ if hy : 0 ≤ y 0 then h ⟨y, hy⟩ else x
  have hkP : ∀ y ∈ P, k y ∈ K.space ∩ U ∩ (V ∩ V₁) ∧ f (k y) = y := fun y hy ↦ by
    have hy0 : 0 ≤ y 0 := hy.2
    simp only [k, dif_pos hy0]
    exact ⟨hm (hball hy.1 : (⟨y, hy0⟩ : {y : Fin n → ℝ // 0 ≤ y 0}) ∈ Subtype.val ⁻¹' O'),
      hval _ (hball hy.1)⟩
  have hkc : ContinuousOn k P := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hc.comp_continuous (f := fun y : P ↦ (⟨y, y.2.2⟩ : {y : Fin n → ℝ // 0 ≤ y 0}))
      (by fun_prop) fun y ↦ hball y.2.1).congr fun y ↦ ?_
    simp [k, show 0 ≤ (y : Fin n → ℝ) 0 from y.2.2]
  let S : Set (Finset (Fin n → ℝ)) :=
    image2 (fun g r ↦ r.image g) G {r ∈ K.faces | r.card + 1 ≤ n}
  have hSfin : S.Finite := hG.image2 _ (hK.sep _)
  have hScard : ∀ q ∈ S, q.card + 1 ≤ n := by
    rintro _ ⟨g, -, r, ⟨-, hr⟩, rfl⟩
    exact le_trans (Nat.succ_le_succ Finset.card_image_le) hr
  let Z : Set (Fin n → ℝ) := ⋃ q ∈ S, (affineSpan ℝ (q : Set (Fin n → ℝ)) : Set (Fin n → ℝ))
  let C : Set (Finset E) → Set (Fin n → ℝ) := fun M ↦
    P ∩ k ⁻¹' ⋃ t ∈ M, convexHull ℝ (t : Set E)
  have hPint : interior P = Metric.ball (f x) ε ∩ interior {y : Fin n → ℝ | 0 ≤ y 0} := by
    rw [interior_inter, Metric.isOpen_ball.interior_eq]
  have hPconv : Convex ℝ P :=
    (convex_ball _ _).inter (convex_halfSpace_ge (LinearMap.proj 0).isLinear 0)
  have hposint : ∀ y : Fin n → ℝ, 0 < y 0 → y ∈ interior {y : Fin n → ℝ | 0 ≤ y 0} := fun y hy ↦
    interior_maximal (s := {y : Fin n → ℝ | 0 ≤ y 0}) (t := {y : Fin n → ℝ | 0 < y 0})
      (fun z hz ↦ le_of_lt (show 0 < z 0 from hz))
      (isOpen_lt continuous_const (continuous_apply 0)) hy
  -- each face with `n + 1` vertices has values away from the removed subspaces
  have hhit : ∀ t ∈ T, ∃ y ∈ P \ Z, k y ∈ convexHull ℝ (t : Set E) := by
    rintro t ⟨ht, hst, htc⟩
    obtain ⟨Vf, hVf, hVfeq⟩ := continuousOn_iff'.1 hf.continuousOn _ (Metric.isOpen_ball (x := f x)
      (ε := ε))
    have hxVf : x ∈ Vf :=
      (hVfeq.subset (⟨Metric.mem_ball_self hε, hxX⟩ :
        x ∈ f ⁻¹' Metric.ball (f x) ε ∩ (K.space ∩ U))).1
    obtain ⟨z, hzt, hz⟩ := exists_mem_openFace_inter
      (convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hxs))
      (hVf.inter hf.isOpen) ⟨hxVf, hxU⟩
    have hzX : z ∈ K.space ∩ U := ⟨openFace_subset_space ht hzt, hz.2⟩
    have hzball : f z ∈ Metric.ball (f x) ε := (hVfeq.superset ⟨hz.1, hzX⟩).1
    have hzpos : 0 < f z 0 := pos_of_mem_openFace_of_card hf ht htc hzt hz.2
    have hkz : k (f z) = z :=
      hf.injOn (hkP _ ⟨hzball, hzpos.le⟩).1.1 hzX (hkP _ ⟨hzball, hzpos.le⟩).2
    obtain ⟨Vt, hVt, hzVt, hVts⟩ := exists_star_nhds hK ht hzt
    obtain ⟨W, hW, hWeq⟩ := continuousOn_iff'.1 hkc Vt hVt
    have hzW : f z ∈ W := (hWeq.subset (⟨show k (f z) ∈ Vt by rwa [hkz], hzball, hzpos.le⟩ :
      f z ∈ k ⁻¹' Vt ∩ P)).1
    have hopen : IsOpen (W ∩ interior P) := hW.inter isOpen_interior
    have hne : f z ∈ W ∩ interior P := ⟨hzW, hPint ▸ ⟨hzball, hposint _ hzpos⟩⟩
    obtain ⟨y, hy, hyZ⟩ : ((W ∩ interior P) \ Z).Nonempty := by
      rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty]
      intro hsub
      have := interior_maximal hsub hopen hne
      rw [interior_biUnion_eq_empty hSfin (fun q _ ↦ AffineSubspace.closed_of_finiteDimensional _)
        fun q hq ↦ interior_affineSpan_eq_empty q (by have := hScard q hq; omega)] at this
      exact this
    have hyP : y ∈ P := interior_subset hy.2
    obtain ⟨r, hr, htr, hyr⟩ :=
      hVts _ ⟨(hkP y hyP).1.1.1, (hWeq.superset ⟨hy.1, hyP⟩).1⟩
    rw [← (mem_facets_of_card hK hf hxs hxU ht hst htc).2 hr htr] at hyr
    exact ⟨y, ⟨hyP, hyZ⟩, openFace_subset_convexHull t hyr⟩
  have hclosed : ∀ M ⊆ T, ∃ F, IsClosed F ∧ C M = F ∩ P := fun M hM ↦ by
    obtain ⟨F, hF, hFeq⟩ := continuousOn_iff_isClosed.1 hkc _
      ((hK.subset fun t ht ↦ (hM ht).1).isClosed_biUnion
        fun t _ ↦ t.finite_toSet.isClosed_convexHull ℝ)
    exact ⟨F, hF, by rw [← hFeq, inter_comm]⟩
  obtain ⟨FA, hFA, hFAeq⟩ := hclosed A fun t ht ↦ ht.1
  obtain ⟨FB, hFB, hFBeq⟩ := hclosed B fun t ht ↦ ht.1
  have hcover : P \ Z ⊆ FA ∪ FB := fun y hy ↦ by
    obtain ⟨r, hr, hsr, hyr⟩ := hVs _ ⟨(hkP y hy.1).1.1.1, (hkP y hy.1).1.2.1⟩
    obtain ⟨t, ht, hrt⟩ := exists_facet_superset hK hr
    have htc := card_facet hK hf hxs hxU ht (hsr.trans hrt)
    have hyt : k y ∈ convexHull ℝ (t : Set E) :=
      convexHull_mono (Finset.coe_subset.2 hrt) (openFace_subset_convexHull r hyr)
    by_cases hA : Relation.ReflTransGen (AdjAround K n s) a t
    · exact .inl (hFAeq.subset ⟨hy.1,
        mem_iUnion₂.2 ⟨t, ⟨⟨ht.1, hsr.trans hrt, htc⟩, hA⟩, hyt⟩⟩).1
    · exact .inr (hFBeq.subset ⟨hy.1,
        mem_iUnion₂.2 ⟨t, ⟨⟨ht.1, hsr.trans hrt, htc⟩, hA⟩, hyt⟩⟩).1
  obtain ⟨ya, hya, hya'⟩ := hhit a ⟨ha, hsa, hac⟩
  obtain ⟨yb, hyb, hyb'⟩ := hhit b ⟨hb, hsb, hbc⟩
  have hPne : (interior P).Nonempty := by
    refine ⟨f x + Pi.single 0 (ε / 2), hPint ▸ ⟨?_, hposint _ ?_⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      linarith
    · simp
      linarith [hf.nonneg hxX]
  obtain ⟨y, hy, hyA, hyB⟩ := isPreconnected_closed_iff.1
    (isPreconnected_diff_affineSpan hPconv hPne hSfin hScard) FA FB hFA hFB hcover
    ⟨ya, hya, (hFAeq.subset ⟨hya.1, mem_iUnion₂.2 ⟨a, ⟨⟨ha, hsa, hac⟩, .refl⟩, hya'⟩⟩).1⟩
    ⟨yb, hyb, (hFBeq.subset ⟨hyb.1, mem_iUnion₂.2 ⟨b, ⟨⟨hb, hsb, hbc⟩, hab⟩, hyb'⟩⟩).1⟩
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 (hFAeq.superset ⟨hyA, hy.1⟩).2
  obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 (hFBeq.superset ⟨hyB, hy.1⟩).2
  have hne : t ≠ u := fun h ↦ hu.2 (h ▸ ht.2)
  have hle : (t ∩ u).card ≤ n := by
    by_contra! hlt
    exact hne ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by have := ht.1.2.2; omega)).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by have := hu.1.2.2; omega)))
  have hcard : (t ∩ u).card ≠ n := fun h ↦ hu.2 (ht.2.tail ⟨ht.1, hu.1, h⟩)
  have hxtu := K.inter_subset_convexHull ht.1.1 hu.1.1 ⟨hyt, hyu⟩
  rw [← Finset.coe_inter] at hxtu
  have hr : t ∩ u ∈ K.faces :=
    K.down_closed ht.1.1 Finset.inter_subset_left
      ((K.nonempty_of_mem_faces hs).mono (Finset.subset_inter ht.1.2.1 hu.1.2.1))
  obtain ⟨⟨hkyX, -, hkyV⟩, hfk⟩ := hkP y hy.1
  obtain ⟨g, hg, hgy⟩ := hGf _ (hV₁U₀ ⟨hkyV, hkyX⟩)
  refine hy.2 (mem_iUnion₂.2 ⟨_, ⟨g, hg, t ∩ u, ⟨hr, by omega⟩, rfl⟩, ?_⟩)
  rw [← hfk, hgy]
  obtain ⟨w, hw, hw1, hwy⟩ := Finset.mem_convexHull'.1 hxtu
  rw [← hwy, affine_sum_smul g hw1]
  exact convexHull_subset_affineSpan _ ((convex_convexHull ℝ _).sum_mem hw hw1 fun v hv ↦
    subset_convexHull ℝ _ (by simpa using Finset.mem_image_of_mem g hv))

end Canon
