import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.StripCrossings

/-!
# The germ of a strip at a bend of its core

At a vertex where the core of a strip bends, one affine function for each of its two edges
vanishes on that edge. A moved strip meets the common nonpositive side of the two near the vertex
in the core only.

## Main results

* `Canon.Flyping.IsStripVertex.eventually_separated_bend`
-/

open Set Filter
open scoped Topology

namespace Canon.Flyping.IsStripVertex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E} {P : Set E} {x p₀ p₁ a b : E}
  {b' : E} (h : IsStripVertex K P x p₀ p₁ a b b')
include h

/-- **Separated germ at a bend.** Let one affine function vanish on each edge of the core and be
negative on the other, each being positive at the spoke at `x` and at the one after it on its side.
Then every moved strip, near `x`, meets their common nonpositive side in the core only. -/
theorem eventually_separated_bend [DecidableEq E] {l₀ l₁ : E →ᴬ[ℝ] ℝ} (hx₀ : l₀ x = 0)
    (hp₀ : l₀ p₀ = 0) (hp₀' : l₁ p₀ < 0) (ha₀ : 0 < l₀ a) (hb₀ : 0 < l₀ b) (hx₁ : l₁ x = 0)
    (hp₁ : l₁ p₁ = 0) (hp₁' : l₀ p₁ < 0) (hb₁ : 0 < l₁ b) (hb₁' : 0 < l₁ b') :
    ∀ᶠ q in 𝓝 (id : E → E), (∀ v ∈ P, q v = v) → ∀ K' : Geometry.SimplicialComplex ℝ E,
      K'.faces.Finite → ({x} : Finset E) ∈ K'.faces →
      (∀ s ∈ K'.faces, x ∈ s → ∃ r ∈ K.faces, x ∈ r ∧ s = r.image q) →
      ∀ᶠ m in 𝓝 x, m ∈ K'.space → l₀ m ≤ 0 → l₁ m ≤ 0 → m ∈ P := by
  have hfan : ∀ᶠ m in 𝓝 x, m ∈ K.space → l₀ m ≤ 0 → l₁ m ≤ 0 → m ∈ P := by
    filter_upwards [h.near, h.near_core] with m hm hmP hK h0 h1
    rcases hm.1 hK with hm | hm | hm | hm
    · exact hmP.2 (.inl (mem_segment_of_nonpos hx₀ hp₀.ge ha₀ hm h0))
    · exact eq_of_mem_of_nonpos hx₀ ha₀ hb₀ hm h0 ▸ h.mem_core
    · exact eq_of_mem_of_nonpos hx₁ hb₁ hb₁' hm h1 ▸ h.mem_core
    · exact hmP.2 (.inr (mem_segment_of_nonpos hx₁ hp₁.ge hb₁' hm h1))
  -- one function at a vertex on the core, the larger one on a pair off it
  have hmain : ∀ r ∈ {r ∈ K.faces | x ∈ r}, ∀ᶠ q in 𝓝 (id : E → E), (∀ v ∈ P, q v = v) →
      r.image q = r ∧ convexHull ℝ (r : Set E) ⊆ P ∨
      ∀ m ∈ openFace (r.image q), m ≠ x → 0 < l₀ m ∨ 0 < l₁ m := by
    rintro r ⟨hr, hxr⟩
    have hscale : ∀ {v w : E}, v ∈ r → w ∈ r → ∀ t ∈ Icc (0 : ℝ) 1, v ∉ P → w ∉ P →
        0 < max (l₀ ((1 - t) • v + t • w)) (l₁ ((1 - t) • v + t • w)) := by
      intro v w hv hw t ht hvP hwP
      set d := (1 - t) • v + t • w
      obtain ⟨e, he, he01⟩ := ((eventually_nhdsGT_add_smul hfan (d - x)).and
        (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
      by_contra hle
      rw [not_lt, max_le_iff] at hle
      have hd : d ∈ convexHull ℝ (r : Set E) := (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ hv) (subset_convexHull ℝ _ hw) (by linarith [ht.2]) ht.1 (by ring)
      have hmem : x + e • (d - x) ∈ convexHull ℝ (r : Set E) :=
        (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ hxr) hd
          ⟨he01.1.le, he01.2.le⟩
      have hP : x + e • (d - x) ∈ P := he (K.convexHull_subset_space hr hmem)
        (by rw [affine_apply_add_smul, affine_contLinear_sub, hx₀]; nlinarith [hle.1, he01.1])
        (by rw [affine_apply_add_smul, affine_contLinear_sub, hx₁]; nlinarith [hle.2, he01.1])
      obtain ⟨g, hgr, hg, hmg⟩ := exists_mem_openFace hmem
      have hgP := h.full g (K.down_closed hr hgr hg) ⟨_, hmg, hP⟩
      have hext := isExtreme_convexHull_face (K.indep hr) hgr
      have hdg : d ∈ convexHull ℝ (g : Set E) := hext.left_mem_of_mem_openSegment hd
        (subset_convexHull ℝ _ hxr) (openFace_subset_convexHull _ hmg)
        ⟨e, 1 - e, he01.1, by linarith [he01.2], by ring, by module⟩
      rcases ht.1.eq_or_lt with rfl | ht0
      · exact hvP (hgP (by simpa [d] using hdg))
      rcases ht.2.eq_or_lt with rfl | ht1
      · exact hwP (hgP (by simpa [d] using hdg))
      exact hvP (hgP (hext.left_mem_of_mem_openSegment (subset_convexHull ℝ _ hv)
        (subset_convexHull ℝ _ hw) hdg ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩))
    by_cases hrP : (r : Set E) ⊆ P
    · exact .of_forall fun q hq => .inl
        ⟨(Finset.image_congr fun v hv => hq v (hrP hv)).trans Finset.image_id,
          h.full_vertices r hr hrP⟩
    obtain ⟨v, hv, hvP⟩ := not_subset.1 hrP
    rw [Finset.mem_coe] at hv
    by_cases hp : ∃ p ∈ r, p ∈ P ∧ p ≠ x
    · -- a further vertex on the core
      obtain ⟨p, hp, hpP, hpx⟩ := hp
      have hxv : x ≠ v := fun e => hvP (e ▸ h.mem_core)
      have hpv : p ≠ v := fun e => hvP (e ▸ hpP)
      have hr3 : r = {x, p, v} := (Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, hxr, hp, hv]) (by
          rw [Finset.card_insert_of_notMem (by simp [hpx.symm, hxv]), Finset.card_pair hpv]
          exact h.card_le r hr hxr)).symm
      have hf : ({x, p} : Finset E) ∈ K.faces := K.down_closed hr
        (by simp [Finset.insert_subset_iff, hxr, hp]) (Finset.insert_nonempty _ _)
      obtain ⟨e, hcore, he⟩ := ((eventually_nhdsGT_add_smul h.near_core (p - x)).and
        (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
      have hmem := hcore.1 (h.full_vertices _ hf
        (by simp [Set.insert_subset_iff, h.mem_core, hpP])
        (openFace_subset_convexHull _ (add_smul_mem_openFace_pair hpx.symm he.1 he.2)))
      obtain ⟨L, L', hLx, hLp, hL'x, hL'p, hL, hboth⟩ : ∃ L L' : E →ᴬ[ℝ] ℝ, L x = 0 ∧ L p = 0 ∧
          L' x = 0 ∧ L' p < 0 ∧ (∀ m, 0 < L m → 0 < l₀ m ∨ 0 < l₁ m) ∧
          ∀ m, L m ≤ 0 → L' m ≤ 0 → l₀ m ≤ 0 ∧ l₁ m ≤ 0 := by
        have key : ∀ (L L' : E →ᴬ[ℝ] ℝ) (p' : E), L x = 0 → L p' = 0 → L' x = 0 → L' p' < 0 →
            x + e • (p - x) ∈ segment ℝ x p' → L p = 0 ∧ L' p < 0 := by
          intro L L' p' h1 h2 h3 h4 hseg
          rw [segment_eq_image'] at hseg
          obtain ⟨c, hc, hce⟩ := hseg
          have hc0 : 0 < c := hc.1.lt_of_ne fun hc0 => hpx (by
            simpa [← hc0, he.1.ne', sub_eq_zero] using hce.symm)
          have e₁ := congrArg L hce
          have e₂ := congrArg L' hce
          rw [affine_apply_add_smul, affine_apply_add_smul, affine_contLinear_sub,
            affine_contLinear_sub, h1] at e₁
          rw [affine_apply_add_smul, affine_apply_add_smul, affine_contLinear_sub,
            affine_contLinear_sub, h3] at e₂
          exact ⟨by nlinarith [he.1], by nlinarith [he.1, mul_neg_of_pos_of_neg hc0 h4]⟩
        rcases hmem with hseg | hseg
        · obtain ⟨k₁, k₂⟩ := key l₀ l₁ p₀ hx₀ hp₀ hx₁ hp₀' hseg
          exact ⟨l₀, l₁, hx₀, k₁, hx₁, k₂, fun m => .inl, fun m h1 h2 => ⟨h1, h2⟩⟩
        · obtain ⟨k₁, k₂⟩ := key l₁ l₀ p₁ hx₁ hp₁ hx₀ hp₁' hseg
          exact ⟨l₁, l₀, hx₁, k₁, hx₀, k₂, fun m => .inr, fun m h1 h2 => ⟨h2, h1⟩⟩
      -- that function is positive at the third vertex
      have hLv : 0 < L v := by
        by_contra hLv
        rw [not_lt] at hLv
        obtain ⟨β, hβ, hβ'⟩ : ∃ β : ℝ, β ∈ Ioo (0 : ℝ) (1 / 2) ∧
            L' ((1 - β) • p + β • v) ≤ 0 := by
          have hc : Continuous fun β : ℝ => L' ((1 - β) • p + β • v) := by fun_prop
          obtain ⟨β, hβ, hβ'⟩ := (((hc.continuousAt.eventually_lt_const
            (show L' ((1 - (0 : ℝ)) • p + (0 : ℝ) • v) < 0 by simpa using hL'p)).filter_mono
              nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
          exact ⟨β, hβ', hβ.le⟩
        set d := (1 - β) • p + β • v with hd
        have hd' : d - x = (1 - β) • (p - x) + β • (v - x) := by rw [hd]; module
        obtain ⟨δ, hδ, hδ01⟩ := ((eventually_nhdsGT_add_smul hfan (d - x)).and
          (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
        have hm : x + δ • (d - x) ∈ openFace r := by
          rw [hr3, hd', smul_add, smul_smul, smul_smul, ← add_assoc]
          exact add_smul_mem_openFace_triple hpx.symm hxv hpv
            (mul_pos hδ01.1 (by linarith [hβ.2])) (mul_pos hδ01.1 hβ.1)
            (by nlinarith [hδ01.1, hδ01.2])
        have hLd : L (x + δ • (d - x)) ≤ 0 := by
          rw [affine_apply_add_smul, hd', map_add, map_smul, map_smul, affine_contLinear_sub,
            affine_contLinear_sub, hLx, hLp]
          simp only [smul_eq_mul]
          nlinarith [mul_pos hδ01.1 hβ.1]
        have hL'd : L' (x + δ • (d - x)) ≤ 0 := by
          rw [affine_apply_add_smul, affine_contLinear_sub, hL'x]
          nlinarith [hδ01.1]
        obtain ⟨k₀, k₁⟩ := hboth _ hLd hL'd
        exact hvP (h.full r hr ⟨_, hm, hδ (openFace_subset_space hr hm) k₀ k₁⟩
          (subset_convexHull ℝ _ hv))
      refine ((show Continuous fun q : E → E => L (q v) from
        L.continuous.comp (continuous_apply v)).continuousAt.eventually_const_lt
        (show (0 : ℝ) < L ((id : E → E) v) from hLv)).mono fun q hq hP => .inr fun m hm _ => hL m ?_
      obtain ⟨c, hc, hc₁, rfl⟩ := hm
      have hqv : q v ∈ r.image q := Finset.mem_image_of_mem q hv
      rw [affine_sum_smul L hc₁]
      refine Finset.sum_pos' (fun u hu => ?_) ⟨q v, hqv, mul_pos (hc _ hqv) hq⟩
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hu
      refine mul_nonneg (hc _ hu).le ?_
      rw [hr3] at hu'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      rcases hu' with rfl | rfl | rfl
      exacts [(hP _ h.mem_core).symm ▸ hLx.ge, (hP _ hpP).symm ▸ hLp.ge, hq.le]
    · -- no further vertex on the core
      push Not at hp
      obtain ⟨w, hw, hrvw⟩ : ∃ w ∈ r, w ∉ P ∧ r ⊆ {x, v, w} := by
        by_cases hex : ∃ w ∈ r, w ≠ x ∧ w ≠ v
        · obtain ⟨w, hw, hwx, hwv⟩ := hex
          refine ⟨w, hw, fun hwP => hwx (hp w hw hwP), (Finset.eq_of_subset_of_card_le
            (by simp [Finset.insert_subset_iff, hxr, hv, hw]) ?_).ge⟩
          rw [Finset.card_insert_of_notMem
            (by simp [hwx.symm, show x ≠ v from fun e => hvP (e ▸ h.mem_core)]),
            Finset.card_pair hwv.symm]
          exact h.card_le r hr hxr
        · push Not at hex
          refine ⟨v, hv, hvP, fun u hu => ?_⟩
          rcases eq_or_ne u x with rfl | hux
          exacts [by simp, by simp [hex u hu hux]]
      obtain ⟨hwP, hrvw⟩ := hrvw
      have hopen : ∀ᶠ q in 𝓝 (id : E → E), ∀ t ∈ Icc (0 : ℝ) 1,
          0 < max (l₀ ((1 - t) • q v + t • q w)) (l₁ ((1 - t) • q v + t • q w)) := by
        refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
        have hc : Continuous fun z : (E → E) × ℝ =>
            max (l₀ ((1 - z.2) • z.1 v + z.2 • z.1 w)) (l₁ ((1 - z.2) • z.1 v + z.2 • z.1 w)) := by
          fun_prop
        exact hc.continuousAt.eventually_const_lt (hscale hv hw t ht hvP hwP)
      refine hopen.mono fun q hq hP => .inr fun m hm hmx => ?_
      have hmem : m ∈ convexHull ℝ ({x, q v, q w} : Set E) := by
        refine convexHull_mono ?_ (openFace_subset_convexHull _ hm)
        intro u hu
        obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hu
        have := hrvw hu'
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> simp [hP _ h.mem_core]
      obtain ⟨α, β, hα, hβ, -, heq⟩ := exists_coords_of_mem_triangle hmem
      have hpos : 0 < α + β := (add_nonneg hα hβ).lt_of_ne fun h0 => by
        obtain ⟨rfl, rfl⟩ : α = 0 ∧ β = 0 := ⟨by linarith, by linarith⟩
        exact hmx (by simpa using heq)
      have hd := hq (β / (α + β)) ⟨div_nonneg hβ hpos.le, (div_le_one hpos).2 (by linarith)⟩
      have hL : ∀ L : E →ᴬ[ℝ] ℝ, L x = 0 →
          L m = (α + β) * L ((1 - β / (α + β)) • q v + (β / (α + β)) • q w) := fun L hLx => by
        rw [heq, affine_apply_coords L α β hLx]
        have : (1 - β / (α + β)) • q v + (β / (α + β)) • q w =
            q v + (β / (α + β)) • (q w - q v) := by module
        rw [this, affine_apply_add_smul, affine_contLinear_sub]
        field_simp
        ring
      rw [hL l₀ hx₀, hL l₁ hx₁]
      rcases lt_max_iff.1 hd with h' | h'
      exacts [.inl (mul_pos hpos h'), .inr (mul_pos hpos h')]
  filter_upwards [(h.finite.sep _).eventually_all.2 hmain] with q hq hP K' hK' hxK' himage
  obtain ⟨U, hU, hxU, hstar⟩ := exists_star_nhds hK' hxK'
    (show x ∈ openFace ({x} : Finset E) by rw [openFace_singleton]; rfl)
  filter_upwards [hU.mem_nhds hxU] with m hmU hm h0 h1
  obtain ⟨s, hs, hxs, hms⟩ := hstar m ⟨hm, hmU⟩
  obtain ⟨r, hr, hxr, rfl⟩ := himage s hs (hxs (Finset.mem_singleton_self x))
  rcases hq r ⟨hr, hxr⟩ hP with ⟨heq, hrP⟩ | hpos
  · exact hrP (heq ▸ openFace_subset_convexHull _ hms)
  · rcases eq_or_ne m x with rfl | hmx
    · exact h.mem_core
    rcases hpos m hms hmx with h' | h'
    exacts [absurd h0 h'.not_ge, absurd h1 h'.not_ge]

end Canon.Flyping.IsStripVertex
