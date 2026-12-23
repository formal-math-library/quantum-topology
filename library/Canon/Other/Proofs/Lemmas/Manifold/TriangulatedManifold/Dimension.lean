import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.PL.LinkSurface

/-!
# The dimension of a triangulated three-manifold

If the space of a finite simplicial complex is a topological three-manifold with boundary, then
every maximal face has four vertices and at most two tetrahedra meet at a triangle. Both follow
from invariance of domain: an open tetrahedron, and two open tetrahedra with their common open
triangle, are open in the space.

## Main results

* `Canon.card_facet_eq_four`
* `Canon.exists_topFace_superset_of_manifold`
* `Canon.card_filter_topFaces_le_two`
-/

open Set Topology

namespace Canon

private abbrev V3 := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Geometry.SimplicialComplex ℝ E} {t r : Finset E}

/-- In a triangulated three-manifold a maximal face has four vertices. -/
theorem card_facet_eq_four (hK : K.faces.Finite)
    (hM : IsTopologicalManifoldWithBoundary 3 K.space) (ht : t ∈ K.facets) : t.card = 4 := by
  obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces ht.1)
  obtain ⟨V, hV, hyV, hVt⟩ := exists_star_nhds hK ht.1 hy
  have hVface : ∀ z ∈ K.space ∩ V, z ∈ openFace t := fun z hz ↦ by
    obtain ⟨s, hs, hts, hzs⟩ := hVt z hz
    rwa [ht.2 hs hts]
  obtain ⟨m, hm⟩ : ∃ m, t.card = m + 1 :=
    ⟨t.card - 1, by have := (K.nonempty_of_mem_faces ht.1).card_pos; omega⟩
  obtain ⟨π, hπ, Ω, hΩ, hΩt⟩ := exists_openFace_param (K.indep ht.1) hm
  obtain ⟨l, hl⟩ := exists_affine_leftInverse π hπ
  have hsub : ∀ z ∈ Ω, π z ∈ K.space := fun z hz ↦
    openFace_subset_space ht.1 (hΩt.subset ⟨z, hz, rfl⟩)
  obtain ⟨e, he⟩ := hM.exists_chart ⟨y, openFace_subset_space ht.1 hy⟩
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1
    (e.open_source.inter (hV.preimage continuous_subtype_val))
  have hle : m ≤ 3 := by
    obtain ⟨z₀, hz₀, hz₀y⟩ := hΩt.superset hy
    classical
    let g : (Fin m → ℝ) → K.space := fun z ↦
      if h : π z ∈ K.space then ⟨π z, h⟩ else ⟨y, openFace_subset_space ht.1 hy⟩
    have hg : ∀ z ∈ Ω, (g z : E) = π z := fun z hz ↦ by simp [g, hsub z hz]
    have hmem : ∀ z ∈ Ω ∩ π ⁻¹' O, g z ∈ e.source := fun z hz ↦
      (hOe.subset (show (g z : E) ∈ O by rw [hg z hz.1]; exact hz.2)).1
    have hgc : ContinuousOn g (Ω ∩ π ⁻¹' O) := IsInducing.subtypeVal.continuousOn_iff.2
      (π.continuous.continuousOn.congr fun z hz ↦ hg z hz.1)
    have hy₀ : π z₀ ∈ O := by
      rw [hz₀y]
      exact hOe.superset (⟨he, hyV⟩ : _ ∈ e.source ∩ Subtype.val ⁻¹' V)
    have := finrank_le_of_continuousOn_injOn (h := fun z ↦ (e (g z)).val)
      (hΩ.inter (hO.preimage π.continuous)) ⟨z₀, hz₀, hy₀⟩
      (continuous_subtype_val.comp_continuousOn (e.continuousOn.comp hgc hmem))
      fun a ha b hb hab ↦ hπ <| by
        rw [← hg a ha.1, ← hg b hb.1, e.injOn (hmem a ha) (hmem b hb) (Subtype.ext hab)]
    simpa using this
  have hge : 3 ≤ m := by
    set T := e '' (e.source ∩ Subtype.val ⁻¹' V) with hT
    have hTo : IsOpen T := e.isOpen_image_of_subset_source
      (e.open_source.inter (hV.preimage continuous_subtype_val)) inter_subset_left
    obtain ⟨W, hW, hWT⟩ := isOpen_induced_iff.1 hTo
    set p : EuclideanHalfSpace 3 := e ⟨y, openFace_subset_space ht.1 hy⟩
    have hpW : p.val ∈ W := hWT.superset (mem_image_of_mem e ⟨he, hyV⟩)
    obtain ⟨q, hq, hq0⟩ : ∃ q, q ∈ W ∧ 0 < q 0 := by
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hW _ hpW
      refine ⟨p.val + EuclideanSpace.single 0 (ε / 2), hb ?_, ?_⟩
      · simp [abs_of_pos hε]
        linarith
      · have := p.2
        simp
        linarith
    classical
    let G : V3 → E := fun v ↦ if h : 0 ≤ v 0 then (e.symm ⟨v, h⟩ : K.space) else y
    have hG : ∀ v (h : 0 ≤ v 0), G v = (e.symm ⟨v, h⟩ : K.space) := fun v h ↦ dif_pos h
    have hsrc : ∀ v ∈ W ∩ {v : V3 | 0 < v 0}, ∀ h, (⟨v, h⟩ : EuclideanHalfSpace 3) ∈ e.target ∧
        G v ∈ openFace t := fun v hv h ↦ by
      obtain ⟨z, hz, hzv⟩ := hWT.subset (show (⟨v, h⟩ : EuclideanHalfSpace 3).val ∈ W from hv.1)
      refine ⟨hzv ▸ e.map_source hz.1, ?_⟩
      rw [hG v h, ← hzv, e.left_inv hz.1]
      exact hVface _ ⟨z.2, hz.2⟩
    have hGc : ContinuousOn G (W ∩ {v : V3 | 0 < v 0}) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun v : ↥(W ∩ {v : V3 | 0 < v 0}) ↦
          ((e.symm ⟨v.1, le_of_lt (show 0 < v.1 0 from v.2.2)⟩ : K.space) : E) :=
        continuous_subtype_val.comp (e.continuousOn_symm.comp_continuous
          (continuous_subtype_val.subtype_mk _) fun v ↦ (hsrc v.1 v.2 _).1)
      exact h1.congr fun v ↦ (hG v.1 _).symm
    have hl' : ∀ v ∈ W ∩ {v : V3 | 0 < v 0}, π (l (G v)) = G v := fun v hv ↦ by
      obtain ⟨a, -, ha⟩ := hΩt.superset (hsrc v hv (le_of_lt hv.2)).2
      rw [← ha, hl]
    have := finrank_le_of_continuousOn_injOn (h := fun v ↦ l (G v))
      (hW.inter (isOpen_lt (f := fun _ : V3 ↦ (0 : ℝ)) (g := fun v ↦ v 0) continuous_const
        (by fun_prop))) ⟨q, hq, hq0⟩
      (l.continuous.comp_continuousOn hGc) fun a ha b hb hab ↦ by
        have h : G a = G b := by rw [← hl' a ha, ← hl' b hb]; exact congrArg π hab
        rw [hG a (le_of_lt ha.2), hG b (le_of_lt hb.2)] at h
        exact congrArg Subtype.val
          (e.symm.injOn (hsrc a ha _).1 (hsrc b hb _).1 (Subtype.ext h))
    simpa using this
  omega

/-- In a triangulated three-manifold every face lies in a tetrahedron. -/
theorem exists_topFace_superset_of_manifold (hK : K.faces.Finite)
    (hM : IsTopologicalManifoldWithBoundary 3 K.space) (hr : r ∈ K.faces) :
    ∃ q ∈ topFaces hK 3, r ⊆ q := by
  obtain ⟨q, hq, hrq⟩ := exists_facet_superset hK hr
  exact ⟨q, (mem_topFaces hK).2 ⟨hq.1, card_facet_eq_four hK hM hq⟩, hrq⟩

omit [FiniteDimensional ℝ E] in
/-- On the segment from a point of an open face to a further vertex the weight of that vertex is
the parameter. -/
theorem bary_combo [DecidableEq E] {w : E} (hw : w ∉ r) (ht : insert w r ∈ K.faces) {y : E}
    (hy : y ∈ openFace r) {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    ((1 - s) • y + s • w) ∈ K.space ∧ bary K w ((1 - s) • y + s • w) = s ∧
      (∀ v ∉ insert w r, bary K v ((1 - s) • y + s • w) = 0) ∧
      (0 < s → (1 - s) • y + s • w ∈ openFace (insert w r)) := by
  obtain ⟨u, hu, hu1, rfl⟩ := hy
  let a : E → ℝ := fun v ↦ if v = w then s else (1 - s) * u v
  have har : ∀ v ∈ r, a v = (1 - s) * u v := fun v hv ↦ by
    simp [a, show v ≠ w from fun h ↦ hw (h ▸ hv)]
  have ha : ∀ v ∈ insert w r, 0 ≤ a v := fun v hv ↦ by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · simp [a, hs]
    · rw [har v hv]
      exact mul_nonneg (by linarith) (hu v hv).le
  have ha1 : ∑ v ∈ insert w r, a v = 1 := by
    rw [Finset.sum_insert hw, Finset.sum_congr rfl har, ← Finset.mul_sum, hu1]
    simp [a]
  have hx : ∑ v ∈ insert w r, a v • v = (1 - s) • ∑ v ∈ r, u v • v + s • w := by
    rw [Finset.sum_insert hw, Finset.sum_congr rfl fun v hv ↦ by rw [har v hv, mul_smul],
      ← Finset.smul_sum, add_comm]
    simp [a]
  rw [← hx]
  refine ⟨K.convexHull_subset_space ht (Finset.mem_convexHull'.2 ⟨a, ha, ha1, rfl⟩), ?_,
    fun v hv ↦ ?_, fun hpos ↦ ⟨a, fun v hv ↦ ?_, ha1, rfl⟩⟩
  · rw [bary_eq ht ha ha1, if_pos (Finset.mem_insert_self w r)]
    simp [a]
  · rw [bary_eq ht ha ha1, if_neg hv]
  · rcases Finset.mem_insert.1 hv with rfl | hv
    · simp [a, hpos]
    · rw [har v hv]
      exact mul_pos (by linarith) (hu v hv)

omit [FiniteDimensional ℝ E] in
/-- In a triangulated three-manifold at most two tetrahedra meet at a triangle. -/
theorem card_filter_topFaces_le_two [DecidableEq E] (hK : K.faces.Finite)
    (hM : IsTopologicalManifoldWithBoundary 3 K.space) (hr : r ∈ K.faces) (hc : r.card = 3) :
    ((topFaces hK 3).filter (r ⊆ ·)).card ≤ 2 := by
  by_contra! hlt
  obtain ⟨t₁', t₂', t₃', h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := Finset.two_lt_card_iff.1 hlt
  rw [Finset.mem_filter] at h₁ h₂ h₃
  obtain ⟨w₁, hw₁, rfl⟩ := topFaces_eq_insert hK h₁.1 h₁.2 hc
  obtain ⟨w₂, hw₂, rfl⟩ := topFaces_eq_insert hK h₂.1 h₂.2 hc
  have hne : w₁ ≠ w₂ := fun h ↦ h₁₂ (h ▸ rfl)
  have hf₁ := ((mem_topFaces hK).1 h₁.1).1
  have hf₂ := ((mem_topFaces hK).1 h₂.1).1
  have hf₃ := ((mem_topFaces hK).1 h₃.1).1
  obtain ⟨π, hπ, Ω, hΩ, hΩr⟩ := exists_openFace_param (K.indep hr) (m := 2) hc
  obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hr)
  obtain ⟨z₀, hz₀, rfl⟩ := hΩr.superset hx
  let H : (Fin 2 → ℝ) × ℝ → E := fun p ↦
    (1 - |p.2|) • π p.1 + max p.2 0 • w₁ + max (-p.2) 0 • w₂
  have hHp : ∀ z s, 0 ≤ s → H (z, s) = (1 - s) • π z + s • w₁ := fun z s h ↦ by
    simp [H, abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.2 h)]
  have hHn : ∀ z s, s ≤ 0 → H (z, s) = (1 - -s) • π z + (-s) • w₂ := fun z s h ↦ by
    simp [H, abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.2 h)]
  let L : V3 ≃L[ℝ] (Fin 2 → ℝ) × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let P : Set V3 := L ⁻¹' (Ω ×ˢ Ioo (-1) 1)
  have hP : IsOpen P := (hΩ.prod isOpen_Ioo).preimage L.continuous
  -- the weights of the two outer vertices recover the parameter
  have key : ∀ z ∈ Ω, ∀ s ∈ Ioo (-1 : ℝ) 1, H (z, s) ∈ K.space ∧
      bary K w₁ (H (z, s)) = max s 0 ∧ bary K w₂ (H (z, s)) = max (-s) 0 ∧
      (H (z, s) ∈ openFace (insert w₁ r) ∨ H (z, s) ∈ openFace (insert w₂ r) ∨
        H (z, s) ∈ openFace r) := by
    intro z hz s hs
    have hzr : π z ∈ openFace r := hΩr.subset ⟨z, hz, rfl⟩
    rcases le_total 0 s with h | h
    · obtain ⟨h0, h1, h2, h3⟩ := bary_combo hw₁ hf₁ hzr h hs.2
      rw [hHp z s h, max_eq_left h, max_eq_right (neg_nonpos.2 h)]
      refine ⟨h0, h1, h2 w₂ (by simp [hne.symm, hw₂]), ?_⟩
      rcases h.eq_or_lt with rfl | h
      · exact Or.inr (Or.inr (by simpa using hzr))
      · exact Or.inl (h3 h)
    · obtain ⟨h0, h1, h2, h3⟩ :=
        bary_combo hw₂ hf₂ hzr (neg_nonneg.2 h) (by linarith [hs.1])
      rw [hHn z s h, max_eq_right h, max_eq_left (neg_nonneg.2 h)]
      refine ⟨h0, h2 w₁ (by simp [hne, hw₁]), h1, ?_⟩
      rcases h.eq_or_lt with rfl | h
      · exact Or.inr (Or.inr (by simpa using hzr))
      · exact Or.inr (Or.inl (h3 (by linarith)))
  classical
  let g : V3 → K.space := fun v ↦
    if h : H (L v) ∈ K.space then ⟨_, h⟩ else ⟨π z₀, openFace_subset_space hr hx⟩
  have hg : ∀ v ∈ P, (g v : E) = H (L v) := fun v hv ↦ by
    simp [g, (key _ hv.1 _ hv.2).1]
  have hgc : ContinuousOn g P := IsInducing.subtypeVal.continuousOn_iff.2
    (ContinuousOn.congr (f := fun v ↦ H (L v)) (Continuous.continuousOn (by fun_prop)) hg)
  have hgi : InjOn g P := by
    intro a ha b hb hab
    have h : H (L a) = H (L b) := by rw [← hg a ha, ← hg b hb, hab]
    obtain ⟨-, ka1, ka2, -⟩ := key _ ha.1 _ ha.2
    obtain ⟨-, kb1, kb2, -⟩ := key _ hb.1 _ hb.2
    rw [Prod.mk.eta] at ka1 ka2 kb1 kb2
    have e1 : max (L a).2 0 = max (L b).2 0 := by rw [← ka1, ← kb1, h]
    have e2 : max (-(L a).2) 0 = max (-(L b).2) 0 := by rw [← ka2, ← kb2, h]
    have hs : (L a).2 = (L b).2 := by
      rw [← max_zero_sub_max_neg_zero_eq_self (L a).2, e1, e2,
        max_zero_sub_max_neg_zero_eq_self]
    have habs : |(L b).2| < 1 := abs_lt.2 hb.2
    have hz : (L a).1 = (L b).1 := by
      simp only [H, hs, add_left_inj] at h
      exact hπ (smul_right_injective E (by linarith : (1 - |(L b).2|) ≠ 0) h)
    exact L.injective (Prod.ext hz hs)
  obtain ⟨hopen, -⟩ := isOpen_image_and_subset_manifoldInterior hM hP hgc hgi
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 hopen
  have hp₀ : L.symm (z₀, 0) ∈ P := by simp [P, hz₀]
  have hgp : (g (L.symm (z₀, 0)) : E) = π z₀ := by
    rw [hg _ hp₀]
    simp [H]
  have hxO : π z₀ ∈ O := hgp ▸ hOeq.superset (mem_image_of_mem g hp₀)
  obtain ⟨y, hy, hyO⟩ := exists_mem_openFace_inter (convexHull_mono (Finset.coe_subset.2 h₃.2)
    (openFace_subset_convexHull r hx)) hO hxO
  obtain ⟨v, hv, hvy⟩ := hOeq.subset
    (show (⟨y, openFace_subset_space hf₃ hy⟩ : K.space).val ∈ O from hyO)
  have hyv : H ((L v).1, (L v).2) = y := by
    rw [Prod.mk.eta, ← hg v hv, hvy]
  rcases (key _ hv.1 _ hv.2).2.2.2 with h | h | h <;> rw [hyv] at h
  · exact h₁₃ (face_eq_of_mem_openFace hf₁ hf₃ h hy)
  · exact h₂₃ (face_eq_of_mem_openFace hf₂ hf₃ h hy)
  · have h' := ((mem_topFaces hK).1 h₃.1).2
    rw [← face_eq_of_mem_openFace hr hf₃ h hy, hc] at h'
    omega

end Canon
