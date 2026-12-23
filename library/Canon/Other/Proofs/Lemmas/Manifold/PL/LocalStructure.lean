import Canon.Other.Proofs.Lemmas.Manifold.PL.Facets
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Ridges and boundary of a polyhedral manifold

At a point with a chart in dimension `n`, a face on `n` vertices lies in at most two larger ones,
the point being inside when there are two and on the boundary when there is one, and every
boundary point lies on such a face with a single larger one.
-/

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Geometry.SimplicialComplex ℝ E} {s t : Finset E} {n : ℕ} [NeZero n]
  {U : Set E} {f : E → Fin n → ℝ} {x : E}

omit [FiniteDimensional ℝ E] in
/-- A point strictly between an open face and a further vertex: it lies in the open face on both,
with the weight given as its coordinate at the vertex. -/
theorem combo_insert_mem_openFace [DecidableEq E] {w z : E} (hw : w ∉ s)
    (hws : insert w s ∈ K.faces) (hz : z ∈ openFace s) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    (1 - c) • z + c • w ∈ openFace (insert w s) ∧ bary K w ((1 - c) • z + c • w) = c := by
  obtain ⟨u, hu, hu1, rfl⟩ := hz
  let u' : E → ℝ := fun v ↦ if v = w then c else (1 - c) * u v
  have hne : ∀ v ∈ s, v ≠ w := fun v hv h ↦ hw (h ▸ hv)
  have hu's : ∀ v ∈ s, u' v = (1 - c) * u v := fun v hv ↦ if_neg (hne v hv)
  have hpos : ∀ v ∈ insert w s, 0 < u' v := fun v hv ↦ by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · simpa [u'] using hc
    · rw [hu's v hv]
      exact mul_pos (by linarith) (hu v hv)
  have hsum : ∑ v ∈ insert w s, u' v = 1 := by
    rw [Finset.sum_insert hw, Finset.sum_congr rfl hu's, ← Finset.mul_sum, hu1]
    simp [u']
  have hval : ∑ v ∈ insert w s, u' v • v = (1 - c) • ∑ v ∈ s, u v • v + c • w := by
    rw [Finset.sum_insert hw, Finset.sum_congr rfl (fun v hv ↦ by rw [hu's v hv, mul_smul]),
      ← Finset.smul_sum]
    simp [u', add_comm]
  refine ⟨⟨u', hpos, hsum, hval⟩, ?_⟩
  rw [← hval, bary_eq_of_pos hws hpos hsum]
  simp [u']

omit [FiniteDimensional ℝ E] in
/-- The open face on `n + 1` vertices around a point with a chart consists of interior points. -/
theorem pos_of_mem_openFace_of_card (hf : IsPLChartOn n K.space U f) (ht : t ∈ K.faces)
    (hcard : t.card = n + 1) (hxt : x ∈ openFace t) (hxU : x ∈ U) : 0 < f x 0 := by
  obtain ⟨π, hπ, Ω, hΩ, hΩt⟩ := exists_openFace_param (K.indep ht) hcard
  obtain ⟨z, hz, rfl⟩ := hΩt.superset hxt
  exact (hf.openEmbedded (hΩ.inter (hf.isOpen.preimage π.continuous)) π.continuous.continuousOn
    hπ.injOn (fun a ha ↦ ⟨openFace_subset_space ht (hΩt.subset ⟨a, ha.1, rfl⟩), ha.2⟩)
    ⟨hz, hxU⟩).1

omit [FiniteDimensional ℝ E] in
/-- Where two faces share one with a vertex less, in dimension `n`, the points of the shared open
face are inside and only these two faces contain it. -/
theorem pos_and_eq_of_two_cofaces [DecidableEq E] (hf : IsPLChartOn n K.space U f)
    (hs : s ∈ K.faces) (hcard : s.card = n) (hxs : x ∈ openFace s) (hxU : x ∈ U) {w₁ w₂ : E}
    (h₁ : w₁ ∉ s) (h₂ : w₂ ∉ s) (hne : w₁ ≠ w₂) (hf₁ : insert w₁ s ∈ K.faces)
    (hf₂ : insert w₂ s ∈ K.faces) :
    0 < f x 0 ∧ ∀ w ∉ s, insert w s ∈ K.faces → w = w₁ ∨ w = w₂ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  obtain ⟨π, hπ, Ω, hΩ, hΩs⟩ := exists_openFace_param (K.indep hs) hcard
  obtain ⟨z₀, hz₀, hz₀x⟩ := hΩs.superset hxs
  let h : (Fin (m + 1) → ℝ) → E := fun y ↦
    π (Fin.tail y) + max (y 0) 0 • (w₁ - π (Fin.tail y)) + max (-y 0) 0 • (w₂ - π (Fin.tail y))
  have htail : Continuous fun y : Fin (m + 1) → ℝ ↦ Fin.tail y :=
    continuous_pi fun i ↦ continuous_apply i.succ
  have hc : Continuous h := by fun_prop
  let Ω₁ : Set (Fin (m + 1) → ℝ) := (Fin.tail ⁻¹' Ω ∩ {y | |y 0| < 1}) ∩ h ⁻¹' U
  have hΩ₁ : IsOpen Ω₁ := ((hΩ.preimage htail).inter
    (isOpen_lt (continuous_apply 0).abs continuous_const)).inter (hf.isOpen.preimage hc)
  have hπs : ∀ z ∈ Ω, π z ∈ openFace s := fun z hz ↦ hΩs.subset ⟨z, hz, rfl⟩
  have hpos : ∀ y ∈ Ω₁, 0 < y 0 → h y ∈ openFace (insert w₁ s) ∧ bary K w₁ (h y) = y 0 ∧
      h y = (1 - y 0) • π (Fin.tail y) + y 0 • w₁ := fun y hy h0 ↦ by
    have he : h y = (1 - y 0) • π (Fin.tail y) + y 0 • w₁ := by
      simp [h, max_eq_left h0.le, max_eq_right (neg_nonpos.2 h0.le), smul_sub, sub_smul]
      abel
    rw [he]
    exact ⟨(combo_insert_mem_openFace h₁ hf₁ (hπs _ hy.1.1) h0 (abs_lt.1 (show |y 0| < 1 from hy.1.2)).2).1,
      (combo_insert_mem_openFace h₁ hf₁ (hπs _ hy.1.1) h0
        (abs_lt.1 (show |y 0| < 1 from hy.1.2)).2).2, rfl⟩
  have hneg : ∀ y ∈ Ω₁, y 0 < 0 → h y ∈ openFace (insert w₂ s) ∧ bary K w₂ (h y) = -y 0 ∧
      h y = (1 - -y 0) • π (Fin.tail y) + (-y 0) • w₂ := fun y hy h0 ↦ by
    have he : h y = (1 - -y 0) • π (Fin.tail y) + (-y 0) • w₂ := by
      simp [h, max_eq_right h0.le, max_eq_left (neg_nonneg.2 h0.le), smul_sub, add_smul]
      abel
    have h1 : -y 0 < 1 := by linarith [(abs_lt.1 (show |y 0| < 1 from hy.1.2)).1]
    rw [he]
    exact ⟨(combo_insert_mem_openFace h₂ hf₂ (hπs _ hy.1.1) (neg_pos.2 h0) h1).1,
      (combo_insert_mem_openFace h₂ hf₂ (hπs _ hy.1.1) (neg_pos.2 h0) h1).2, rfl⟩
  have hzero : ∀ y ∈ Ω₁, y 0 = 0 → h y ∈ openFace s ∧ h y = π (Fin.tail y) := fun y hy h0 ↦ by
    have he : h y = π (Fin.tail y) := by simp [h, h0]
    exact ⟨he ▸ hπs _ hy.1.1, he⟩
  have hface : ∀ y ∈ Ω₁, ∃ r ∈ K.faces, h y ∈ openFace r ∧
      (r = s ∨ r = insert w₁ s ∨ r = insert w₂ s) := fun y hy ↦ by
    rcases lt_trichotomy (y 0) 0 with h0 | h0 | h0
    · exact ⟨_, hf₂, (hneg y hy h0).1, .inr (.inr rfl)⟩
    · exact ⟨_, hs, (hzero y hy h0).1, .inl rfl⟩
    · exact ⟨_, hf₁, (hpos y hy h0).1, .inr (.inl rfl)⟩
  have hmaps : MapsTo h Ω₁ (K.space ∩ U) := fun y hy ↦
    let ⟨r, hr, hyr, _⟩ := hface y hy
    ⟨openFace_subset_space hr hyr, hy.2⟩
  have hins : insert w₁ s ≠ insert w₂ s := fun he ↦ by
    have := he ▸ Finset.mem_insert_self w₁ s
    simp [hne, h₁] at this
  have hs₁ : s ≠ insert w₁ s := fun he ↦ h₁ (he ▸ Finset.mem_insert_self w₁ s)
  have hs₂ : s ≠ insert w₂ s := fun he ↦ h₂ (he ▸ Finset.mem_insert_self w₂ s)
  have hinj : InjOn h Ω₁ := by
    intro a ha b hb hab
    have key : a 0 = b 0 ∧ π (Fin.tail a) = π (Fin.tail b) := by
      rcases lt_trichotomy (a 0) 0 with a0 | a0 | a0 <;>
        rcases lt_trichotomy (b 0) 0 with b0 | b0 | b0
      · obtain ⟨-, ba, ea⟩ := hneg a ha a0
        obtain ⟨-, bb, eb⟩ := hneg b hb b0
        have h0 : a 0 = b 0 := by rw [hab] at ba; linarith
        rw [ea, eb, h0, add_left_inj] at hab
        exact ⟨h0, smul_right_injective E
          (by linarith [(abs_lt.1 (show |b 0| < 1 from hb.1.2)).1]) hab⟩
      · exact absurd (face_eq_of_mem_openFace hf₂ hs (hneg a ha a0).1 (hab ▸ (hzero b hb b0).1))
          hs₂.symm
      · exact absurd (face_eq_of_mem_openFace hf₁ hf₂ (hpos b hb b0).1 (hab ▸ (hneg a ha a0).1))
          hins
      · exact absurd (face_eq_of_mem_openFace hs hf₂ (hzero a ha a0).1 (hab ▸ (hneg b hb b0).1))
          hs₂
      · exact ⟨a0.trans b0.symm, by rw [← (hzero a ha a0).2, ← (hzero b hb b0).2, hab]⟩
      · exact absurd (face_eq_of_mem_openFace hs hf₁ (hzero a ha a0).1 (hab ▸ (hpos b hb b0).1))
          hs₁
      · exact absurd (face_eq_of_mem_openFace hf₁ hf₂ (hpos a ha a0).1 (hab ▸ (hneg b hb b0).1))
          hins
      · exact absurd (face_eq_of_mem_openFace hf₁ hs (hpos a ha a0).1 (hab ▸ (hzero b hb b0).1))
          hs₁.symm
      · obtain ⟨-, ba, ea⟩ := hpos a ha a0
        obtain ⟨-, bb, eb⟩ := hpos b hb b0
        have h0 : a 0 = b 0 := by rw [hab] at ba; linarith
        rw [ea, eb, h0, add_left_inj] at hab
        exact ⟨h0, smul_right_injective E
          (by linarith [(abs_lt.1 (show |b 0| < 1 from hb.1.2)).2]) hab⟩
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, key.1, hπ key.2]
  have hhx : h (Fin.cons 0 z₀) = x := by simp [h, hz₀x]
  have hy₀ : Fin.cons 0 z₀ ∈ Ω₁ :=
    ⟨⟨by simpa using hz₀, by simp⟩, by rw [mem_preimage, hhx]; exact hxU⟩
  obtain ⟨hp, hn⟩ := hf.openEmbedded hΩ₁ hc.continuousOn hinj hmaps hy₀
  rw [hhx] at hp hn
  refine ⟨hp, fun w hw hwf ↦ ?_⟩
  obtain ⟨V, hV, hxV, hVsub⟩ := mem_nhdsWithin.1 hn
  obtain ⟨y, hyt, hyV⟩ := exists_mem_openFace_inter
    (convexHull_mono (Finset.coe_subset.2 (Finset.subset_insert w s))
      (openFace_subset_convexHull s hxs)) hV hxV
  obtain ⟨a, ha, rfl⟩ := hVsub ⟨hyV, openFace_subset_space hwf hyt⟩
  obtain ⟨r, hr, har, hr3⟩ := hface a ha
  have he := face_eq_of_mem_openFace hr hwf har hyt
  have hwr : w ∈ r := he ▸ Finset.mem_insert_self w s
  rcases hr3 with rfl | rfl | rfl
  · exact absurd hwr hw
  · exact .inl (by simpa [hw] using hwr)
  · exact .inr (by simpa [hw] using hwr)

/-- A face with a single larger one, of a size one above it, carries boundary points only. -/
theorem eq_zero_of_unique_coface [DecidableEq E] (hK : K.faces.Finite)
    (hf : IsPLChartOn n K.space U f)
    (hs : s ∈ K.faces) (hcard : s.card = n) (hxs : x ∈ openFace s) (hxU : x ∈ U) {w : E}
    (hw : w ∉ s) (hwf : insert w s ∈ K.faces)
    (huniq : ∀ v ∉ s, insert v s ∈ K.faces → v = w) : f x 0 = 0 := by
  have hxX : x ∈ K.space ∩ U := ⟨openFace_subset_space hs hxs, hxU⟩
  refine le_antisymm (not_lt.1 fun hpos ↦ ?_) (hf.nonneg hxX)
  obtain ⟨V, hV, hxV, hVs⟩ := exists_star_nhds hK hs hxs
  have hcard' : (insert w s).card = n + 1 := by rw [Finset.card_insert_of_notMem hw, hcard]
  have hfacet := mem_facets_of_card hK hf hxs hxU hwf (Finset.subset_insert w s) hcard'
  have hVsub : ∀ y ∈ K.space ∩ V, y ∈ convexHull ℝ ((insert w s : Finset E) : Set E) := by
    intro y hy
    obtain ⟨r, hr, hsr, hyr⟩ := hVs y hy
    refine convexHull_mono (Finset.coe_subset.2 fun v hv ↦ ?_) (openFace_subset_convexHull r hyr)
    by_contra hv'
    simp only [Finset.mem_insert, not_or] at hv'
    exact hv'.1 (huniq v hv'.2 (K.down_closed hr (Finset.insert_subset hv hsr)
      (Finset.insert_nonempty v s)))
  obtain ⟨π, hπ, Ω, hΩ, hΩt⟩ := exists_openFace_param (K.indep hwf) hcard'
  obtain ⟨r, hr⟩ := exists_affine_leftInverse π hπ
  obtain ⟨l, hl⟩ := exists_affine_interpolation (K.indep hwf) fun v ↦ if v = w then (1 : ℝ) else 0

  have hgfix : ∀ y ∈ convexHull ℝ ((insert w s : Finset E) : Set E), π (r y) = y := fun y hy ↦ by
    have hclosed : IsClosed {y | π (r y) = y} :=
      isClosed_eq (π.continuous.comp r.continuous) continuous_id
    by_contra hne
    obtain ⟨z, hz, hzV⟩ := exists_mem_openFace_inter hy hclosed.isOpen_compl hne
    obtain ⟨a, -, rfl⟩ := hΩt.superset hz
    exact hzV (by rw [mem_ofPred_eq, hr])
  have hlnn : ∀ y ∈ convexHull ℝ ((insert w s : Finset E) : Set E), 0 ≤ l y := fun y hy ↦ by
    obtain ⟨u, hu, hu1, rfl⟩ := Finset.mem_convexHull'.1 hy
    rw [affine_sum_smul l hu1]
    exact Finset.sum_nonneg fun v hv ↦ by
      rw [hl v hv]
      split_ifs <;> simp [hu v hv]
  have hlx : l x = 0 := by
    obtain ⟨u, hu, hu1, rfl⟩ := hxs
    rw [affine_sum_smul l hu1]
    exact Finset.sum_eq_zero fun v hv ↦ by
      rw [hl v (Finset.mem_insert_of_mem hv), if_neg fun h : v = w ↦ hw (h ▸ hv), smul_zero]
  obtain ⟨O, hO, hxO, -, h, hc, hi, hm, hh, -⟩ :=
    hf.exists_param hV ⟨hxX, hxV⟩ continuous_id Function.injective_id
      (isOpen_lt continuous_const (continuous_apply 0)) (z₀ := f x) hpos rfl
      fun z hz ↦ le_of_lt (show 0 < z 0 from hz)
  have hopen : IsOpen ((r ∘ h) '' O) :=
    isOpen_image_of_continuousOn_injOn hO (r.continuous.comp_continuousOn hc) fun a ha b hb hab ↦
      hi ha hb <| by
        rw [← hgfix _ (hVsub _ ⟨(hm ha).1.1, (hm ha).2⟩),
          ← hgfix _ (hVsub _ ⟨(hm hb).1.1, (hm hb).2⟩)]
        exact congrArg π hab
  -- moving from `r x` away from the inside point `r y` keeps `l` non-negative
  obtain ⟨y, hyt⟩ := openFace_nonempty (Finset.insert_nonempty w s)
  have hly : 0 < l y := by
    obtain ⟨u, hu, hu1, rfl⟩ := hyt
    rw [affine_sum_smul l hu1, Finset.sum_eq_single w
      (fun v hv hvw ↦ by rw [hl v hv, if_neg hvw, smul_zero])
      fun h ↦ absurd (Finset.mem_insert_self w s) h, hl w (Finset.mem_insert_self w s), if_pos rfl]
    simpa using hu w (Finset.mem_insert_self w s)
  let γ : ℝ → Fin n → ℝ := fun δ ↦ r x - δ • (r y - r x)
  have hγ : Continuous γ := by fun_prop
  have h0 : γ 0 ∈ (r ∘ h) '' O := ⟨f x, hxO, by simp [γ, hh]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage hγ) 0 h0
  obtain ⟨a, ha, hab⟩ : γ (ε / 2) ∈ (r ∘ h) '' O := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith)
  have hmem := hVsub _ ⟨(hm ha).1.1, (hm ha).2⟩
  have hval : l (π (γ (ε / 2))) = l (π (r x)) - ε / 2 * (l (π (r y)) - l (π (r x))) := by
    have hd : ∀ z, l (π z) = (l.comp π).contLinear z + l (π 0) := congrFun (l.comp π).decomp
    rw [hd (γ (ε / 2)), hd (r x), hd (r y)]
    simp [γ]
    ring
  rw [← show r (h a) = γ (ε / 2) from hab, hgfix _ hmem, hgfix _ (openFace_subset_convexHull _ hyt),
    hgfix _ (convexHull_mono (Finset.coe_subset.2 (Finset.subset_insert w s))
      (openFace_subset_convexHull s hxs)), hlx] at hval
  nlinarith [hlnn _ hmem, mul_pos (half_pos hε) hly]

/-- At a point with a chart a face on `n` vertices around it lies in a larger one. -/
theorem exists_coface [DecidableEq E] (hK : K.faces.Finite) (hf : IsPLChartOn n K.space U f)
    (hxs : x ∈ openFace s) (hxU : x ∈ U) (ht : t ∈ K.faces) (hst : s ⊆ t) (hcard : t.card = n) :
    ∃ w ∉ t, insert w t ∈ K.faces := by
  obtain ⟨u, hu, htu⟩ := exists_facet_superset hK ht
  have := card_facet hK hf hxs hxU hu (hst.trans htu)
  obtain ⟨w, hwu, hwt⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := t) (t := u) (by omega)
  exact ⟨w, hwt, K.down_closed hu.1 (Finset.insert_subset hwu htu) (Finset.insert_nonempty w t)⟩

/-- At a point with a chart a face on `n` vertices around it lies in exactly one larger one or in
exactly two. -/
theorem exists_one_or_two_cofaces [DecidableEq E] (hK : K.faces.Finite)
    (hf : IsPLChartOn n K.space U f)
    (hxs : x ∈ openFace s) (hxU : x ∈ U) (ht : t ∈ K.faces) (hst : s ⊆ t) (hcard : t.card = n) :
    (∃ w ∉ t, insert w t ∈ K.faces ∧ ∀ v ∉ t, insert v t ∈ K.faces → v = w) ∨
      ∃ w₁ w₂, w₁ ∉ t ∧ w₂ ∉ t ∧ w₁ ≠ w₂ ∧ insert w₁ t ∈ K.faces ∧ insert w₂ t ∈ K.faces ∧
        ∀ v ∉ t, insert v t ∈ K.faces → v = w₁ ∨ v = w₂ := by
  obtain ⟨w₁, h₁, hf₁⟩ := exists_coface hK hf hxs hxU ht hst hcard
  by_cases huniq : ∀ v ∉ t, insert v t ∈ K.faces → v = w₁
  · exact .inl ⟨w₁, h₁, hf₁, huniq⟩
  push Not at huniq
  obtain ⟨w₂, h₂, hf₂, hne⟩ := huniq
  obtain ⟨y, hyt, hyU⟩ := exists_mem_openFace_inter
    (convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hxs)) hf.isOpen hxU
  exact .inr ⟨w₁, w₂, h₁, h₂, hne.symm, hf₁, hf₂,
    (pos_and_eq_of_two_cofaces hf ht hcard hyt hyU h₁ h₂ hne.symm hf₁ hf₂).2⟩

/-- Finitely many closed sets without inner points have a union without inner points. -/
theorem interior_biUnion_eq_empty {X ι : Type*} [TopologicalSpace X] {S : Set ι} (hS : S.Finite)
    {C : ι → Set X} (hC : ∀ i ∈ S, IsClosed (C i)) (hint : ∀ i ∈ S, interior (C i) = ∅) :
    interior (⋃ i ∈ S, C i) = ∅ := by
  induction S, hS using Set.Finite.induction_on with
  | empty => simp
  | @insert a S' _ _ ih =>
    rw [biUnion_insert,
      interior_union_isClosed_of_interior_empty (hC a (mem_insert a S'))
        (ih (fun i hi ↦ hC i (mem_insert_of_mem a hi)) fun i hi ↦ hint i (mem_insert_of_mem a hi))]
    exact hint a (mem_insert a S')

/-- The boundary points in an open face are those of the faces around it which have `n` vertices
and lie in a single larger face. -/
theorem mem_plBoundary_iff_exists_face [DecidableEq E] (hK : K.faces.Finite)
    (hf : IsPLChartOn n K.space U f) (hs : s ∈ K.faces) (hxs : x ∈ openFace s) (hxU : x ∈ U) :
    x ∈ plBoundary n K.space ↔ ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n ∧
      ∃ w ∉ t, insert w t ∈ K.faces ∧ ∀ v ∉ t, insert v t ∈ K.faces → v = w := by
  have hxX : x ∈ K.space ∩ U := ⟨openFace_subset_space hs hxs, hxU⟩
  rw [hf.mem_plBoundary_iff hxX]
  constructor
  · intro h0
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
    obtain ⟨V, hV, hxV, hVs⟩ := exists_star_nhds hK hs hxs
    have hcons : Continuous fun z : Fin m → ℝ ↦ (Fin.cons 0 z : Fin (m + 1) → ℝ) :=
      continuous_pi fun i ↦ i.cases continuous_const fun j ↦ continuous_apply j
    obtain ⟨O, hO, hxO, -, h, hc, hi, hm, -, hval⟩ := hf.exists_param hV ⟨hxX, hxV⟩ hcons
      (fun a b hab ↦ (Fin.cons_inj.1 hab).2) isOpen_univ (z₀ := Fin.tail (f x)) trivial
      (by rw [← h0, Fin.cons_self_tail]) fun z _ ↦ by simp
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hxO)
    by_contra hno
    push Not at hno
    let C : Finset E → Set (Fin m → ℝ) := fun r ↦
      Metric.closedBall (Fin.tail (f x)) ε ∩ h ⁻¹' convexHull ℝ (r : Set E)
    let S : Set (Finset E) := {r ∈ K.faces | s ⊆ r ∧ r.card ≤ m}
    have hcov : Metric.ball (Fin.tail (f x)) ε ⊆ ⋃ r ∈ S, C r := by
      intro z hz
      have hzO := hball (Metric.ball_subset_closedBall hz)
      obtain ⟨⟨hzX, hzU⟩, hzV⟩ := hm hzO
      obtain ⟨r, hr, hsr, hzr⟩ := hVs _ ⟨hzX, hzV⟩
      have hf0 : f (h z) 0 = 0 := by rw [hval z hzO, Fin.cons_zero]
      have hle := card_le hK hf hxs hxU hr hsr
      have hne₂ : r.card ≠ m + 1 + 1 := fun hc ↦
        (pos_of_mem_openFace_of_card hf hr hc hzr hzU).ne' hf0
      have hne₁ : r.card ≠ m + 1 := fun hc ↦ by
        rcases exists_one_or_two_cofaces hK hf hxs hxU hr hsr hc with
          ⟨w, hw, hwr, hu⟩ | ⟨w₁, w₂, h₁, h₂, hne, hf₁, hf₂, -⟩
        · obtain ⟨v, hv, hvr, hvw⟩ := hno r hr hsr hc w hw hwr
          exact hvw (hu v hv hvr)
        · exact (pos_and_eq_of_two_cofaces hf hr hc hzr hzU h₁ h₂ hne hf₁ hf₂).1.ne' hf0
      exact mem_iUnion₂.2 ⟨r, ⟨hr, hsr, by omega⟩, Metric.ball_subset_closedBall hz,
        openFace_subset_convexHull r hzr⟩
    have hCclosed : ∀ r ∈ S, IsClosed (C r) := fun r _ ↦
      (hc.mono hball).preimage_isClosed_of_isClosed Metric.isClosed_closedBall
        (r.finite_toSet.isClosed_convexHull ℝ)
    have hCint : ∀ r ∈ S, interior (C r) = ∅ := by
      rintro r ⟨hr, -, hrm⟩
      rw [← not_nonempty_iff_eq_empty]
      intro hne
      obtain ⟨k, hk⟩ : ∃ k, r.card = k + 1 :=
        ⟨r.card - 1, by have := (K.nonempty_of_mem_faces hr).card_pos; omega⟩
      obtain ⟨π, hπ, Ω, -, hΩr⟩ := exists_openFace_param (K.indep hr) hk
      obtain ⟨g, hg⟩ := exists_affine_leftInverse π hπ
      have hfix : ∀ y ∈ convexHull ℝ (r : Set E), π (g y) = y := fun y hy ↦ by
        have hclosed : IsClosed {y | π (g y) = y} :=
          isClosed_eq (π.continuous.comp g.continuous) continuous_id
        by_contra hne
        obtain ⟨z, hz, hzV⟩ := exists_mem_openFace_inter hy hclosed.isOpen_compl hne
        obtain ⟨a, -, rfl⟩ := hΩr.superset hz
        exact hzV (by rw [mem_ofPred_eq, hg])
      have := finrank_le_of_continuousOn_injOn (h := g ∘ h) isOpen_interior hne
        (g.continuous.comp_continuousOn (hc.mono fun a ha ↦ hball (interior_subset ha).1))
        fun a ha b hb hab ↦ hi (hball (interior_subset ha).1) (hball (interior_subset hb).1) <| by
          rw [← hfix _ (interior_subset ha).2, ← hfix _ (interior_subset hb).2]
          exact congrArg π hab
      simp at this
      omega
    have hint := interior_biUnion_eq_empty (hK.sep _) hCclosed hCint
    exact (nonempty_iff_ne_empty.1
      ⟨Fin.tail (f x), interior_maximal hcov Metric.isOpen_ball (Metric.mem_ball_self hε)⟩) hint
  · rintro ⟨t, ht, hst, hcard, w, hw, hwf, huniq⟩
    refine le_antisymm (not_lt.1 fun hpos ↦ ?_) (hf.nonneg hxX)
    obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1 hf.continuousOn {y | 0 < y 0}
      (isOpen_lt continuous_const (continuous_apply 0))
    obtain ⟨y, hyt, hyV⟩ := exists_mem_openFace_inter
      (convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hxs))
      (hV.inter hf.isOpen)
      ⟨(hVeq.subset (⟨hpos, hxX⟩ : x ∈ f ⁻¹' {y | 0 < y 0} ∩ (K.space ∩ U))).1, hxU⟩
    exact (show 0 < f y 0 from (hVeq.superset (⟨hyV.1, openFace_subset_space ht hyt, hyV.2⟩ :
      y ∈ V ∩ (K.space ∩ U))).1).ne'
        (eq_zero_of_unique_coface hK hf ht hcard hyt hyV.2 hw hwf huniq)

end Canon
