/-
Regions bounded by one slice in a space covered by necks and caps.
-/
import Canon.Lemmas.Riemannian.Surgery.Necks.CappedComponent
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Enclosures

In a space covered by neck charts and caps with a function `f` comparable to their scales, an
enclosure of a point is a compact connected neighbourhood of it bounded by one middle slice, with
`f` between two bounds.  Enclosures grow along a connected set on which `f` is well inside the
bounds.  A point in the closures of two connected sets that lead to small and to large values of
`f`, the first containing every connected subset of `{f < c}` that it meets, has no enclosure:
in particular a horn has no cap, as the body of a cap is an enclosure.

* `NecksCaps.IsEnclosure`, `NecksCaps.subset_enclosed`: enclosures and their growth.
* `NecksCaps.false_of_enclosure_between`: no enclosures in horns.
-/

open Set Metric Topology

noncomputable section

namespace NecksCaps

private abbrev S2 : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1

variable {X : Type*} [TopologicalSpace X] {J I : Type*}

/-- The slices at heights `4` and `-4` of the chart `j` are middle slices of charts. -/
def IsCentral (c : J → S2 × ℝ → X) (j : J) : Prop :=
  ∀ s : ℝ, |s| = 4 → ∃ k, (range fun v => c j (v, s)) = range fun v => c k (v, 0)

/-- A compact connected neighbourhood of `x` bounded by one middle slice, with `f` between `lo`
and `hi`. -/
structure IsEnclosure (c : J → S2 × ℝ → X) (f : X → ℝ) (lo hi : ℝ) (x : X) (D : Set X) : Prop where
  /-- It is compact. -/
  isCompact : IsCompact D
  /-- It is connected. -/
  isPreconnected : IsPreconnected D
  /-- It is a neighbourhood of the point. -/
  mem_interior : x ∈ interior D
  /-- The bounds. -/
  bounds : D ⊆ {y | lo < f y ∧ f y < hi}
  /-- The boundary. -/
  exists_slice : ∃ j, frontier D ⊆ range fun v => c j (v, 0)

variable [T2Space X] {c : J → S2 × ℝ → X} {f : X → ℝ} {q : J → ℝ} {lo hi C : ℝ}

/-- A set bounded by a low graph in a chart with scale inside the bounds grows up to height `4`. -/
theorem exists_enclosure_above {d : S2 × ℝ → X} (hd : IsOpenEmbedding d) {Q : ℝ}
    (hfd : ∀ p, Q / 2 ≤ f (d p) ∧ f (d p) ≤ 2 * Q) (hQlo : lo < Q / 2) (hQhi : 2 * Q < hi)
    {x : X} {D : Set X} (hD : IsEnclosure c f lo hi x D) {u : S2 → ℝ} (hu : Continuous u)
    (hu2 : ∀ v, |u v| < 2) (hfr : frontier D ⊆ range fun v => d (v, u v))
    (hlow : d '' {p | p.2 < u p.1} ⊆ interior D)
    (htop : ∃ k, (range fun v => d (v, (4 : ℝ))) = range fun v => c k (v, 0)) :
    ∃ D', IsEnclosure c f lo hi x D' ∧ D ⊆ interior D' ∧
      d '' (univ ×ˢ Icc (-2) 2) ⊆ interior D' ∧ frontier D' ⊆ range fun v => d (v, (4 : ℝ)) := by
  obtain ⟨D', h1, h2, h3, h4, h5, h6⟩ := exists_band hd hu (w := fun _ => (4 : ℝ)) continuous_const
    (fun v => by linarith [(abs_lt.1 (hu2 v)).2]) hD.isCompact hD.isPreconnected hfr hlow
  obtain ⟨k, hk⟩ := htop
  refine ⟨D', ⟨h1, h2, h3 (interior_subset hD.mem_interior),
    h6.trans (union_subset hD.bounds ?_), k, hk ▸ h5⟩, h3, ?_, h5⟩
  · rintro _ ⟨p, -, rfl⟩
    exact ⟨hQlo.trans_le (hfd p).1, (hfd p).2.trans_lt hQhi⟩
  · rintro _ ⟨r, ⟨-, hr1, hr2⟩, rfl⟩
    rcases lt_or_ge r.2 (u r.1 - 1) with h0 | h0
    · exact h3 (interior_subset (hlow ⟨r, show r.2 < u r.1 by linarith, rfl⟩))
    · exact h4 ⟨⟨r, show r.2 < 4 by linarith, rfl⟩, r, h0, rfl⟩

/-- An enclosure bounded by a graph near the middle of a central chart grows over that middle, or
fills a component. -/
theorem exists_enclosure_over (h : IsNeckSystem c f q) {k : J} (hk : IsCentral c k)
    (hQlo : lo < q k / 2) (hQhi : 2 * q k < hi) {x : X} {D : Set X}
    (hD : IsEnclosure c f lo hi x D) {u : S2 → ℝ} (hu : Continuous u) (hu2 : ∀ v, |u v| < 2)
    (hfr : frontier D ⊆ range fun v => c k (v, u v)) :
    connectedComponent x ⊆ D ∨ ∃ D', IsEnclosure c f lo hi x D' ∧ D ⊆ interior D' ∧
      c k '' (univ ×ˢ Icc (-2) 2) ⊆ interior D' ∧
      ∃ s : ℝ, |s| = 4 ∧ frontier D' ⊆ range fun v => c k (v, s) := by
  rcases component_subset_or_side (h.isOpenEmbedding k) hu hD.isCompact.isClosed hD.isPreconnected
    hD.mem_interior hfr with h' | ⟨hlow, -⟩ | ⟨hlow, -⟩
  · exact Or.inl h'
  · obtain ⟨D', h1, h2, h3, h4⟩ := exists_enclosure_above (h.isOpenEmbedding k) (h.scale k) hQlo
      hQhi hD hu hu2 hfr hlow (hk 4 (abs_of_pos four_pos))
    exact Or.inr ⟨D', h1, h2, h3, 4, abs_of_pos four_pos, h4⟩
  · -- turn the chart round
    have e1 : (fun p : S2 × ℝ => (p.1, -p.2)) '' {p | p.2 < -u p.1} = {p | u p.1 < p.2} := by
      ext ⟨v, t⟩
      simp only [mem_image, mem_ofPred_eq, Prod.mk.injEq, Prod.exists]
      exact ⟨fun ⟨a, b, hb, ha, ht⟩ => by subst ha; linarith,
        fun ht => ⟨v, -t, by linarith, rfl, neg_neg t⟩⟩
    obtain ⟨D', h1, h2, h3, h4⟩ := exists_enclosure_above (d := fun p => c k (p.1, -p.2))
      ((h.isOpenEmbedding k).comp (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding))
      (fun p => h.scale k _) hQlo hQhi hD (u := fun v => -u v) hu.neg
      (fun v => by rw [abs_neg]; exact hu2 v) (by simpa using hfr)
      (by rw [← image_image (c k) fun p : S2 × ℝ => (p.1, -p.2), e1]; exact hlow)
      (hk (-4) (by norm_num))
    refine Or.inr ⟨D', h1, h2, ?_, -4, by norm_num, h4⟩
    rintro _ ⟨⟨v, t⟩, ⟨-, ht1, ht2⟩, rfl⟩
    exact h3 ⟨(v, -t), ⟨trivial, by linarith, by linarith⟩, by simp⟩

variable {body : I → Set X} {rim : I → J}

/-- **Enclosures grow along a connected set.** Let necks, caps and components on which `f` varies
little cover `{lo < f}`.  A connected set that meets an enclosure of `x` is covered by enclosures
of `x` if, wherever it leaves them, `f` is between `l` and `u`, well inside the bounds; or else
`f` is within the bounds on the component of `x`. -/
theorem subset_enclosed (h : IsNeckSystem c f q) (hC : 1 ≤ C)
    (hbody : ∀ i, IsCompact (body i) ∧ IsPreconnected (body i) ∧ IsCentral c (rim i) ∧
      frontier (body i) ⊆ (range fun v => c (rim i) (v, 0)) ∧
      ∀ w ∈ body i, q (rim i) / C ≤ f w ∧ f w ≤ C * q (rim i))
    (hcover : ∀ y, lo < f y → (∃ j, IsCentral c j ∧ y ∈ range fun v => c j (v, 0)) ∨
      (∃ i, y ∈ interior (body i)) ∨
      ∀ w ∈ connectedComponent y, f y ≤ C * f w ∧ f w ≤ C * f y)
    {l m : ℝ} (hlo : 0 < lo) (hl : 4 * C ^ 2 * lo < l) (hm : 4 * C ^ 2 * m < hi) {x : X}
    {S : Set X} (hS : IsPreconnected S)
    (hSx : ∃ D, IsEnclosure c f lo hi x D ∧ (S ∩ interior D).Nonempty)
    (hSb : ∀ y ∈ S, (∀ D, IsEnclosure c f lo hi x D → y ∉ interior D) →
      y ∈ closure (⋃₀ (interior '' {D | IsEnclosure c f lo hi x D})) → l ≤ f y ∧ f y ≤ m) :
    S ⊆ ⋃₀ (interior '' {D | IsEnclosure c f lo hi x D}) ∨
      connectedComponent x ⊆ {y | lo < f y ∧ f y < hi} := by
  by_contra! hP
  obtain ⟨hSV, hP⟩ := hP
  set V := ⋃₀ (interior '' {D | IsEnclosure c f lo hi x D})
  have hVo : IsOpen V := isOpen_sUnion fun _ ⟨D, _, hD⟩ => hD ▸ isOpen_interior
  have hC0 : 0 < C := by linarith
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  refine hSV (hS.subset_left_of_subset_union hVo isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure)
    (fun y hyS => (em (y ∈ closure V)).imp (fun hy => ?_) id) ?_)
  swap
  · obtain ⟨D, hD, w, hwS, hwD⟩ := hSx
    exact ⟨w, hwS, _, ⟨D, hD, rfl⟩, hwD⟩
  by_contra hyV
  have hbad : ∀ D, IsEnclosure c f lo hi x D → y ∉ interior D := fun D hD hyD =>
    hyV ⟨_, ⟨D, hD, rfl⟩, hyD⟩
  obtain ⟨hyl, hym⟩ := hSb y hyS hbad hy
  have hnear : ∀ O : Set X, IsOpen O → y ∈ O →
      ∃ D, IsEnclosure c f lo hi x D ∧ (O ∩ interior D).Nonempty := fun O hO hyO => by
    obtain ⟨w, hwO, _, ⟨D, hD, rfl⟩, hwD⟩ := mem_closure_iff.1 hy O hO hyO
    exact ⟨D, hD, w, hwO, hwD⟩
  -- scales comparable to `f y` are inside the bounds
  have hscale : ∀ {Q : ℝ}, f y / (2 * C) ≤ Q → Q ≤ 2 * C * f y →
      lo < Q / 2 ∧ 2 * Q < hi := fun {Q} h1 h2 => by
    rw [div_le_iff₀ (by positivity)] at h1
    have e1 : 4 * C * lo ≤ 4 * C ^ 2 * lo :=
      mul_le_mul_of_nonneg_right (by nlinarith) hlo.le
    have h0 : 0 < f y := by nlinarith
    have e2 : 4 * C * f y ≤ 4 * C ^ 2 * m :=
      (mul_le_mul_of_nonneg_right (by nlinarith : 4 * C ≤ 4 * C ^ 2) h0.le).trans
        (mul_le_mul_of_nonneg_left hym (by positivity))
    constructor
    · by_contra hn
      push Not at hn
      have e3 := mul_le_mul_of_nonneg_right hn hC0.le
      nlinarith
    · linarith
  have hfy : lo < f y := by nlinarith
  rcases hcover y hfy with ⟨k, hkc, v₁, rfl⟩ | ⟨i, hi'⟩ | hpos
  · -- the middle of a neck
    have hk := h.isOpenEmbedding k
    obtain ⟨D, hD, w, ⟨r, hr, rfl⟩, hwD⟩ := hnear (c k '' univ ×ˢ Ioo (-1) 1)
      (hk.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)) ⟨(v₁, 0), ⟨trivial, by norm_num⟩, rfl⟩
    obtain ⟨j, hj⟩ := hD.exists_slice
    obtain ⟨_, ⟨r', hr', rfl⟩, hr'D⟩ : (c k '' univ ×ˢ Ioo (-1) 1 ∩ frontier D).Nonempty := by
      have : PreconnectedSpace S2 := Subtype.preconnectedSpace (isPreconnected_sphere
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
      by_contra hno
      rcases subset_interior_or_disjoint ((isPreconnected_univ.prod isPreconnected_Ioo).image
        (c k) hk.continuous.continuousOn) (disjoint_left.2 fun a h1 h2 => hno ⟨a, h1, h2⟩)
        with h' | h'
      · exact hbad D hD (h' ⟨(v₁, 0), ⟨trivial, by norm_num⟩, rfl⟩)
      · exact disjoint_left.1 h' ⟨r, hr, rfl⟩ (interior_subset hwD)
    obtain ⟨u, hu, hu1, huS⟩ := h.exists_graph k j r'
      (abs_le.2 ⟨by linarith [hr'.2.1], by linarith [hr'.2.2]⟩) (hj hr'D)
    obtain ⟨hs1, hs2⟩ := h.scale k (v₁, 0)
    have h0 : 0 < f (c k (v₁, 0)) := hlo.trans hfy
    obtain ⟨hQlo, hQhi⟩ := hscale (Q := q k)
      (by rw [div_le_iff₀ (by positivity)]; nlinarith) (by nlinarith)
    rcases exists_enclosure_over h hkc hQlo hQhi hD hu
      (fun v => abs_lt.2 ⟨by linarith [(abs_lt.1 (hu1 v)).1, hr'.2.1],
        by linarith [(abs_lt.1 (hu1 v)).2, hr'.2.2]⟩) (huS ▸ hj) with h' | ⟨D', hD', -, hcov, -⟩
    · exact hP (h'.trans hD.bounds)
    · exact hbad D' hD' (hcov ⟨(v₁, 0), ⟨trivial, by norm_num⟩, rfl⟩)
  · -- a cap
    obtain ⟨hKk, hKc, hKcen, hKfr, hKf⟩ := hbody i
    obtain ⟨hy1, hy2⟩ := hKf y (interior_subset hi')
    have h0 : 0 < f y := hlo.trans hfy
    rw [div_le_iff₀ hC0] at hy1
    obtain ⟨hQlo, hQhi⟩ := hscale (Q := q (rim i))
      (by rw [div_le_iff₀ (by positivity)]; nlinarith) (by nlinarith)
    have hKW : body i ⊆ {w | lo < f w ∧ f w < hi} := fun w hw => by
      obtain ⟨hw1, hw2⟩ := hKf w hw
      rw [div_le_iff₀ hC0] at hw1
      refine ⟨?_, ?_⟩
      · by_contra hn
        push Not at hn
        nlinarith [mul_le_mul_of_nonneg_right hn hC0.le, mul_le_mul_of_nonneg_left hw1 hC0.le,
          mul_le_mul_of_nonneg_left hn (sq_nonneg C)]
      · nlinarith [mul_le_mul_of_nonneg_left hy1 hC0.le,
          mul_le_mul_of_nonneg_left hym (sq_nonneg C)]
    obtain ⟨D₀, hD₀, w, hwi, hwD₀⟩ := hnear _ isOpen_interior hi'
    obtain ⟨D, hD, hwD, T, hTc, hT, hdis⟩ : ∃ D, IsEnclosure c f lo hi x D ∧ w ∈ interior D ∧
        ∃ T, IsPreconnected T ∧ frontier D ⊆ T ∧
          Disjoint T (range fun v => c (rim i) (v, 0)) := by
      obtain ⟨j, hj⟩ := hD₀.exists_slice
      by_cases hmeet : Disjoint (range fun v => c j (v, 0)) (range fun v => c (rim i) (v, 0))
      · exact ⟨D₀, hD₀, hwD₀, _, isPreconnected_slice (h.isOpenEmbedding j).continuous, hj, hmeet⟩
      obtain ⟨_, hvj, v, rfl⟩ := not_disjoint_iff.1 hmeet
      obtain ⟨u, hu, hu1, huS⟩ := h.exists_graph (rim i) j (v, 0) (by norm_num) hvj
      rcases exists_enclosure_over h hKcen hQlo hQhi hD₀ hu
        (fun a => by
          have := hu1 a
          rw [sub_zero] at this
          linarith) (huS ▸ hj) with h' | ⟨D', hD', hDD', -, s, hs, hfr'⟩
      · exact (hP (h'.trans hD₀.bounds)).elim
      obtain ⟨k', hk'⟩ := hKcen s hs
      refine ⟨D', hD', hDD' (interior_subset hwD₀), range fun v => c (rim i) (v, s),
        hk' ▸ isPreconnected_slice (h.isOpenEmbedding k').continuous, hfr', disjoint_left.2 ?_⟩
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      have h0 := congrArg Prod.snd ((h.isOpenEmbedding (rim i)).injective hb)
      simp only at h0
      rw [← h0, abs_zero] at hs
      norm_num at hs
    rcases subset_interior_or_disjoint hTc (hdis.mono_right hKfr) with h' | h'
    · rcases subset_interior_or_component_subset_union hD.isCompact.isClosed hD.isPreconnected
        (interior_subset hD.mem_interior) hT hKfr
        (isPreconnected_slice (h.isOpenEmbedding _).continuous) hdis h' with h'' | h''
      · exact hbad _ ⟨hKk, hKc, h'' (interior_subset hD.mem_interior), hKW, rim i, hKfr⟩ hi'
      · exact hP (h''.trans (union_subset hD.bounds hKW))
    · rcases subset_interior_or_disjoint hKc (h'.symm.mono_right hT) with h'' | h''
      · exact hbad D hD (h'' (interior_subset hi'))
      · exact disjoint_left.1 h'' (interior_subset hwi) (interior_subset hwD)
  · refine hP fun w hw => ?_
    have hxy : y ∈ connectedComponent x := by
      refine isClosed_connectedComponent.closure_subset_iff.2 ?_ hy
      rintro v ⟨_, ⟨D, hD, rfl⟩, hvD⟩
      exact hD.isPreconnected.subset_connectedComponent (interior_subset hD.mem_interior)
        (interior_subset hvD)
    obtain ⟨h1, h2⟩ := hpos w (connectedComponent_eq hxy ▸ hw)
    refine ⟨?_, ?_⟩
    · by_contra hn
      push Not at hn
      nlinarith [mul_le_mul_of_nonneg_left hn hC0.le]
    · have h0 : 0 < f y := hlo.trans hfy
      nlinarith [mul_le_mul_of_nonneg_left hym hC0.le,
        mul_le_mul_of_nonneg_right (show C ≤ 4 * C ^ 2 by nlinarith) (h0.trans_le hym).le]

/-- **A horn has no enclosure.** Let `x` be in the closures of two disjoint connected sets, `A` in
`{f < c₀}`, containing each connected subset of `{f < c₀}` that it meets and reaching `f ≤ lo`,
and `B` reaching `hi ≤ f`.  Then no point with an enclosure is joined to `x` by a connected set on
which `f` stays well inside the bounds. -/
theorem false_of_enclosure_between [LocallyConnectedSpace X] (hf : Continuous f)
    (h : IsNeckSystem c f q) (hC : 1 ≤ C)
    (hbody : ∀ i, IsCompact (body i) ∧ IsPreconnected (body i) ∧ IsCentral c (rim i) ∧
      frontier (body i) ⊆ (range fun v => c (rim i) (v, 0)) ∧
      ∀ w ∈ body i, q (rim i) / C ≤ f w ∧ f w ≤ C * q (rim i))
    (hcover : ∀ y, lo < f y → (∃ j, IsCentral c j ∧ y ∈ range fun v => c j (v, 0)) ∨
      (∃ i, y ∈ interior (body i)) ∨
      ∀ w ∈ connectedComponent y, f y ≤ C * f w ∧ f w ≤ C * f y)
    (hlo : 0 < lo) {c₀ : ℝ} (hc₀ : 16 * C ^ 2 * lo < c₀) (hc₀' : 4 * C ^ 2 * c₀ < hi)
    {x z : X} {A B : Set X} (hA : IsPreconnected A) (hAc : A ⊆ {y | f y < c₀})
    (hmax : ∀ T : Set X, IsPreconnected T → T ⊆ {y | f y < c₀} → (T ∩ A).Nonempty → T ⊆ A)
    (hxA : x ∈ closure A) (hz : z ∈ A) (hfz : f z ≤ lo) (hB : IsPreconnected B)
    (hAB : Disjoint A B) (hxB : x ∈ closure B) (hBhi : ∃ w ∈ B, hi ≤ f w)
    {U : Set X} (hU : IsPreconnected U) (hxU : x ∈ U) {y₀ : X} (hy₀ : y₀ ∈ U)
    {D₀ : Set X} (hK : IsEnclosure c f lo hi y₀ D₀) {l m : ℝ} (hl : 4 * C ^ 2 * lo < l)
    (hm : 4 * C ^ 2 * m < hi) (hUb : ∀ y ∈ U, l ≤ f y ∧ f y ≤ m) : False := by
  have hzx : z ∈ connectedComponent x := (hA.subset_closure (subset_insert x A)
    (insert_subset_iff.2 ⟨hxA, subset_closure⟩)).subset_connectedComponent (mem_insert x A)
      (mem_insert_of_mem x hz)
  have hAx : IsPreconnected (insert x A) :=
    hA.subset_closure (subset_insert x A) (insert_subset_iff.2 ⟨hxA, subset_closure⟩)
  have hout : ∀ {y : X}, connectedComponent y ⊆ {w | lo < f w ∧ f w < hi} →
      x ∈ connectedComponent y → False := fun {y} h' hxy => by
    rw [connectedComponent_eq hxy] at h'
    exact not_lt.2 hfz (h' hzx).1
  have hC0 : 0 < C := by linarith
  -- an enclosure of `y₀` holds `x`
  obtain ⟨D₁, hD₁, hxD₁⟩ : ∃ D, IsEnclosure c f lo hi y₀ D ∧ x ∈ interior D := by
    rcases subset_enclosed h hC hbody hcover hlo hl hm hU ⟨_, hK, y₀, hy₀, hK.mem_interior⟩
      (fun y hy _ _ => hUb y hy) with h' | h'
    · obtain ⟨_, ⟨D, hD, rfl⟩, hxD⟩ := h' hxU
      exact ⟨D, hD, hxD⟩
    · exact (hout h' (hU.subset_connectedComponent hy₀ hxU)).elim
  have hD₂ : IsEnclosure c f lo hi x D₁ :=
    ⟨hD₁.isCompact, hD₁.isPreconnected, hxD₁, hD₁.bounds, hD₁.exists_slice⟩
  -- no enclosure of `x` is bounded by a slice inside `{f < c₀}`
  have hgood : ∀ D, IsEnclosure c f lo hi x D → ∀ T : Set X, IsPreconnected T → frontier D ⊆ T →
      ∃ w ∈ T, c₀ ≤ f w := by
    intro D hD T hT hDT
    by_contra! hTc
    have hmeet : ∀ Y : Set X, IsPreconnected Y → x ∈ closure Y → (∃ w ∈ Y, w ∉ D) →
        (Y ∩ frontier D).Nonempty := fun Y hY hxY ⟨w, hwY, hwD⟩ => by
      by_contra hno
      rcases subset_interior_or_disjoint hY (disjoint_left.2 fun a h1 h2 => hno ⟨a, h1, h2⟩)
        with h' | h'
      · exact hwD (interior_subset (h' hwY))
      · obtain ⟨v, hvD, hvY⟩ := mem_closure_iff.1 hxY _ isOpen_interior hD.mem_interior
        exact disjoint_left.1 h' hvY (interior_subset hvD)
    obtain ⟨a, haA, haD⟩ := hmeet A hA hxA ⟨z, hz, fun h' => not_lt.2 hfz (hD.bounds h').1⟩
    obtain ⟨w, hwB, hw⟩ := hBhi
    obtain ⟨b, hbB, hbD⟩ := hmeet B hB hxB ⟨w, hwB, fun h' => not_lt.2 hw (hD.bounds h').2⟩
    exact disjoint_left.1 hAB (hmax T hT hTc ⟨a, hDT haD, haA⟩ (hDT hbD)) hbB
  have hfx : f x ≤ c₀ :=
    closure_minimal (fun y hy => (show f y < c₀ from hAc hy).le)
      (isClosed_le hf continuous_const) hxA
  have hlow : ∀ y ∈ insert x A, (∀ D, IsEnclosure c f lo hi x D → y ∉ interior D) →
      y ∈ closure (⋃₀ (interior '' {D | IsEnclosure c f lo hi x D})) →
      c₀ / 4 ≤ f y ∧ f y ≤ c₀ := fun y hy hbad hyc => by
    refine ⟨not_lt.1 fun hlt => ?_, hy.elim (fun h' => h' ▸ hfx) fun h' => (hAc h').le⟩
    have hO : IsOpen {w | f w < c₀ / 4} := isOpen_lt hf continuous_const
    obtain ⟨w, hwO, _, ⟨D, hD, rfl⟩, hwD⟩ := mem_closure_iff.1 hyc _ hO.connectedComponentIn
      (mem_connectedComponentIn hlt)
    obtain ⟨j, hj⟩ := hD.exists_slice
    obtain ⟨a, haO, haD⟩ : (connectedComponentIn {w | f w < c₀ / 4} y ∩ frontier D).Nonempty := by
      by_contra hno
      rcases subset_interior_or_disjoint isPreconnected_connectedComponentIn
        (disjoint_left.2 fun a h1 h2 => hno ⟨a, h1, h2⟩) with h' | h'
      · exact hbad D hD (h' (mem_connectedComponentIn hlt))
      · exact disjoint_left.1 h' hwO (interior_subset hwD)
    obtain ⟨b, ⟨v, rfl⟩, hb⟩ := hgood D hD _
      (isPreconnected_slice (h.isOpenEmbedding j).continuous) hj
    obtain ⟨v', rfl⟩ := hj haD
    have : f (c j (v', 0)) < c₀ / 4 :=
      connectedComponentIn_subset {w | f w < c₀ / 4} y haO
    linarith [(h.scale j (v', 0)).1, (h.scale j (v, 0)).2]
  rcases subset_enclosed h hC hbody hcover hlo (l := c₀ / 4) (m := c₀) (by linarith) hc₀' hAx
    ⟨D₁, hD₂, x, mem_insert x A, hxD₁⟩ hlow with h' | h'
  · obtain ⟨_, ⟨D, hD, rfl⟩, hzD⟩ := h' (mem_insert_of_mem x hz)
    exact not_lt.2 hfz (hD.bounds (interior_subset hzD)).1
  · exact hout h' mem_connectedComponent

end NecksCaps

end
