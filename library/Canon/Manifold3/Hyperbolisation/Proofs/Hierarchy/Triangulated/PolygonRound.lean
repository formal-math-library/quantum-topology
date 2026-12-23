/-
Polygonal discs round compact parts of plane charts of polyhedral surfaces.
-/
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Circuit
import Canon.Other.Proofs.Lemmas.Manifold.PL.SimplicialApproximation
import Canon.Other.Proofs.Lemmas.Manifold.PL.SingularDisc
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.Disc

/-!
# Polygonal discs round compact parts of plane charts

In a plane chart of a polyhedral surface a large circle is followed closely by a closed walk of
edges of a fine subdivision.  The walk winds once round the origin, so it contains a circle of
edges which winds round it, and this bounds a piecewise-affine disc about the smaller circles.

## Main results

* `Manifold3.Hyperbolisation.exists_polygon_round`: the piecewise-affine disc.
-/

open Set Function Filter Topology Metric Geometry Canon Canon.TriangleSurface ContinuousLog

namespace Manifold3.Hyperbolisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two edges of a complex meet only in their common vertices. -/
theorem segment_inter_segment_subset {K : SimplicialComplex ℝ E} {a b c d q : E}
    (h : ∃ s ∈ K.faces, a ∈ s ∧ b ∈ s) (h' : ∃ s ∈ K.faces, c ∈ s ∧ d ∈ s)
    (hq : ∀ z, z = a ∨ z = b → z = c ∨ z = d → z = q) :
    segment ℝ a b ∩ segment ℝ c d ⊆ {q} := by
  classical
  rintro p ⟨hp, hp'⟩
  obtain ⟨s, hs, has, hbs⟩ := h
  obtain ⟨t, ht, hct, hdt⟩ := h'
  have hs' : ({a, b} : Finset E) ∈ K.faces :=
    K.down_closed hs (by simp [Finset.insert_subset_iff, has, hbs]) (by simp)
  have ht' : ({c, d} : Finset E) ∈ K.faces :=
    K.down_closed ht (by simp [Finset.insert_subset_iff, hct, hdt]) (by simp)
  have h := K.inter_subset_convexHull hs' ht'
    ⟨by simpa [convexHull_pair] using hp, by simpa [convexHull_pair] using hp'⟩
  rw [← Finset.coe_inter] at h
  have hsub : ({a, b} : Finset E) ∩ {c, d} ⊆ {q} := by
    intro z hz
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    exact hq z hz.1 hz.2
  simpa using convexHull_mono (Finset.coe_subset.2 hsub) h

/-- A chain of distinct vertices along edges is an arc of segments. -/
theorem exists_isArc_of_chain {K : SimplicialComplex ℝ E} {P : E → E → Prop}
    (hP : ∀ a b, P a b → a ≠ b → ∃ s ∈ K.faces, a ∈ s ∧ b ∈ s) :
    ∀ (l : List E) (y x : E), (y :: (l ++ [x])).Nodup → (y :: (l ++ [x])).IsChain P →
      ∃ J, Jordan.IsArc J y x ∧ (y :: (l ++ [x])).IsChain (fun a b => segment ℝ a b ⊆ J) ∧
        ∀ p ∈ J, ∃ a b : E, a ∈ y :: (l ++ [x]) ∧ b ∈ y :: (l ++ [x]) ∧ P a b ∧ a ≠ b ∧
          p ∈ segment ℝ a b
  | [], y, x, hn, hc => by
    have hne : y ≠ x := by simpa using hn
    have hyx : P y x := by simpa using hc
    exact ⟨segment ℝ y x, Jordan.isArc_segment hne, by simp, fun p hp =>
      ⟨y, x, by simp, by simp, hyx, hne, hp⟩⟩
  | c :: l, y, x, hn, hc => by
    obtain ⟨hy, hn'⟩ := List.nodup_cons.1 hn
    obtain ⟨hyc, hc'⟩ : P y c ∧ (c :: (l ++ [x])).IsChain P := by simpa using hc
    have hne : y ≠ c := fun h => hy (h ▸ by simp)
    obtain ⟨J, hJ, hJchain, hJseg⟩ := exists_isArc_of_chain hP l c x hn' hc'
    have hmeet : segment ℝ y c ∩ J ⊆ {c} := by
      rintro p ⟨hp, hpJ⟩
      obtain ⟨a, b, ha, hb, hab, habne, hpab⟩ := hJseg p hpJ
      refine segment_inter_segment_subset (hP y c hyc hne) (hP a b hab habne) (fun z h h' => ?_)
        ⟨hp, hpab⟩
      rcases h with rfl | rfl
      · exact absurd (h'.elim (fun e => e ▸ ha) (fun e => e ▸ hb)) hy
      · rfl
    refine ⟨segment ℝ y c ∪ J, (Jordan.isArc_segment hne).union hJ
      (hmeet.antisymm (singleton_subset_iff.2 ⟨right_mem_segment ℝ y c, hJ.left_mem⟩)),
      ?_, fun p hp => hp.elim (fun h => ⟨y, c, by simp, by simp, hyc, hne, h⟩) fun h => ?_⟩
    · rw [List.cons_append, List.isChain_cons_cons]
      exact ⟨subset_union_left, hJchain.imp fun a b h => h.trans subset_union_right⟩
    · obtain ⟨a, b, ha, hb, h'⟩ := hJseg p h
      exact ⟨a, b, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, h'⟩

/-- A closed chain of at least three distinct vertices along edges is a circle of segments. -/
theorem exists_isJordanCurve_of_cycle {K : SimplicialComplex ℝ E} {P : E → E → Prop}
    (hP : ∀ a b, P a b → a ≠ b → ∃ s ∈ K.faces, a ∈ s ∧ b ∈ s)
    {y : E} {u : List E} (hn : (y :: u).Nodup) (h2 : 2 ≤ u.length)
    (hc : (y :: u ++ [y]).IsChain P) :
    ∃ J, Jordan.IsJordanCurve J ∧ (y :: u ++ [y]).IsChain (fun a b => segment ℝ a b ⊆ J) ∧
      ∀ p ∈ J, ∃ a b, P a b ∧ a ≠ b ∧ p ∈ segment ℝ a b := by
  obtain ⟨c, l, x, rfl⟩ : ∃ c l x, u = c :: (l ++ [x]) := by
    match u, h2 with
    | c :: d :: r, _ =>
      exact ⟨c, (d :: r).dropLast, (d :: r).getLast (by simp),
        by rw [List.dropLast_append_getLast]⟩
  obtain ⟨hy, hn'⟩ := List.nodup_cons.1 hn
  have hcons : y :: (c :: (l ++ [x])) ++ [y] = y :: c :: (l ++ x :: [y]) := by simp
  rw [hcons, List.isChain_cons_cons, ← List.cons_append, List.isChain_split] at hc
  obtain ⟨hyc, hc₁, hc₂⟩ := hc
  have hxy : P x y := by simpa using hc₂
  have hne : x ≠ y := fun h => hy (by simp [h])
  have hne' : y ≠ c := fun h => hy (h ▸ by simp)
  have hcx : c ≠ x := fun h => (List.nodup_cons.1 hn').1 (by simp [h])
  obtain ⟨J, hJ, hJchain, hJseg⟩ := exists_isArc_of_chain hP l c x hn' (by simpa using hc₁)
  have harc : Jordan.IsArc (J ∪ segment ℝ x y) c y := by
    refine hJ.union (Jordan.isArc_segment hne) (Subset.antisymm ?_
      (singleton_subset_iff.2 ⟨hJ.right_mem, left_mem_segment ℝ x y⟩))
    rintro p ⟨hpJ, hp⟩
    obtain ⟨a, b, ha, hb, hab, habne, hpab⟩ := hJseg p hpJ
    refine segment_inter_segment_subset (hP x y hxy hne) (hP a b hab habne) (fun z h h' => ?_)
      ⟨hp, hpab⟩
    rcases h with rfl | rfl
    · rfl
    · exact absurd (h'.elim (fun e => e ▸ ha) (fun e => e ▸ hb)) hy
  refine ⟨segment ℝ y c ∪ (J ∪ segment ℝ x y),
    (Jordan.isArc_segment hne').isJordanCurve_union harc (Subset.antisymm ?_ ?_), ?_, ?_⟩
  · rintro p ⟨hp, hpJ | hp'⟩
    · obtain ⟨a, b, ha, hb, hab, habne, hpab⟩ := hJseg p hpJ
      refine .inr (segment_inter_segment_subset (hP y c hyc hne') (hP a b hab habne)
        (fun z h h' => ?_) ⟨hp, hpab⟩)
      rcases h with rfl | rfl
      · exact absurd (h'.elim (fun e => e ▸ ha) (fun e => e ▸ hb)) hy
      · rfl
    · refine .inl (segment_inter_segment_subset (hP y c hyc hne') (hP x y hxy hne)
        (fun z h h' => ?_) ⟨hp, hp'⟩)
      rcases h' with rfl | rfl
      · exact (h.elim (fun e => absurd e hne) fun e => absurd e.symm hcx)
      · rfl
  · rintro p (rfl | rfl)
    exacts [⟨left_mem_segment ℝ _ _, .inr (right_mem_segment ℝ _ _)⟩,
      ⟨right_mem_segment ℝ _ _, .inl hJ.left_mem⟩]
  · rw [hcons, List.isChain_cons_cons, ← List.cons_append, List.isChain_split]
    exact ⟨subset_union_left,
      by simpa using hJchain.imp fun a b h => h.trans (subset_union_left.trans subset_union_right),
      by simpa using subset_union_right.trans subset_union_right⟩
  · rintro p (h | h | h)
    · exact ⟨y, c, hyc, hne', h⟩
    · obtain ⟨a, b, -, -, h'⟩ := hJseg p h
      exact ⟨a, b, h'⟩
    · exact ⟨x, y, hxy, hne, h⟩

/-- Along a path with additive steps the product of the labels telescopes. -/
theorem pathProd_eq_ofAdd_sub {β : Type*} {ℓ : β → β → Multiplicative ℝ} {Φ : β → ℝ} :
    ∀ (l : List β) (y x : β),
      (y :: (l ++ [x])).IsChain (fun a b => ℓ a b = Multiplicative.ofAdd (Φ b - Φ a)) →
        pathProd ℓ (y :: (l ++ [x])) = Multiplicative.ofAdd (Φ x - Φ y)
  | [], y, x, h => by simpa [pathProd] using h
  | c :: l, y, x, h => by
    obtain ⟨h₁, h₂⟩ := List.isChain_cons_cons.1 h
    show ℓ y c * pathProd ℓ (c :: (l ++ [x])) = _
    rw [h₁, pathProd_eq_ofAdd_sub l c x h₂, ← ofAdd_add]
    congr 1
    ring

/-- The principal logarithm of the exponential near the real axis. -/
theorem arg_exp_eq {w : ℂ} (h : |w.im| < Real.pi) : Complex.arg (Complex.exp w) = w.im := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  rw [← Complex.log_im, Complex.log_exp h₁ h₂.le]

/-- **Polygons round compact parts of a plane chart.** In an open plane chart of a polyhedral
surface the closed disc of each radius lies inside a piecewise-affine disc of the chart. -/
theorem exists_polygon_round [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (hM : TopManifold.IsTopologicalManifold 2 K.space) {e : ℂ → E}
    (he : IsEmbedding e) (heK : range e ⊆ K.space)
    (hopen : IsOpen (Subtype.val ⁻¹' range e : Set K.space)) (R : ℝ) :
    ∃ j : (Fin 2 → ℝ) → E, IsPiecewiseAffineBijOn j (plBall 2) (j '' plBall 2) ∧
      j '' plBall 2 ⊆ range e ∧ e '' closedBall 0 R ⊆ j '' Metric.ball 0 1 := by
  classical
  set ρ : ℝ := |R| + 2
  have hρ : 2 ≤ ρ := by simp only [ρ]; linarith [abs_nonneg R]
  set z : E → ℂ := invFun e
  have hz : ∀ w, z (e w) = w := leftInverse_invFun he.injective
  have hzc : ContinuousOn z (range e) := by
    intro p hp
    obtain ⟨w, rfl⟩ := hp
    rw [ContinuousWithinAt, ← he.toIsInducing.map_nhds_eq, hz, Filter.tendsto_map'_iff]
    exact (continuous_id.tendsto w).congr fun v => (hz v).symm
  set C := e '' sphere (0 : ℂ) ρ
  have hC : IsCompact C := (isCompact_sphere _ _).image he.continuous
  -- points near the circle have nearby coordinates
  obtain ⟨μ, hμ, hnear⟩ : ∃ μ > 0, ∀ p ∈ C, ∀ q ∈ K.space, dist q p ≤ μ →
      q ∈ range e ∧ dist (z q) (z p) ≤ 1 / 4 := by
    obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 hopen
    have hCW : C ⊆ W := by
      rintro _ ⟨w, -, rfl⟩
      exact (Set.ext_iff.1 hWe ⟨e w, heK (mem_range_self w)⟩).2 (mem_range_self w)
    have hev : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ p ∈ C, p ∈ C → ∀ q ∈ K.space, dist q p ≤ μ →
        q ∈ range e ∧ dist (z q) (z p) ≤ 1 / 4 := by
      obtain ⟨δ₁, hδ₁, hδW⟩ := hC.exists_cthickening_subset_open hW hCW
      refine hC.eventually_forall_of_forall_eventually fun p hp => ?_
      have hpe : p ∈ range e := image_subset_range _ _ hp
      obtain ⟨δ₂, hδ₂, hδz⟩ := Metric.continuousWithinAt_iff.1 (hzc p hpe) (1 / 8) (by norm_num)
      filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), p) (ε := min δ₁ δ₂ / 2)
        (by positivity)] with u hu hu2 q hq hqd
      simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.norm_eq_abs]
        at hu
      have h1 := le_abs_self u.1
      have hW' : q ∈ W := hδW (Metric.mem_cthickening_of_dist_le q p δ₁ C hp (by
        linarith [dist_triangle q u.2 p, min_le_left δ₁ δ₂]))
      have hqe : q ∈ range e := (Set.ext_iff.1 hWe ⟨q, hq⟩).1 hW'
      refine ⟨hqe, ?_⟩
      have ha := hδz hqe (by linarith [dist_triangle q u.2 p, min_le_right δ₁ δ₂])
      have hb := hδz (image_subset_range _ _ hu2) (by linarith [min_le_right δ₁ δ₂])
      linarith [dist_triangle (z q) (z p) (z u.2), dist_comm (z u.2) (z p)]
    obtain ⟨μ, hμ, h⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨μ / 2, half_pos hμ, fun p hp => h ?_ p hp hp⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hμ)]
    exact half_lt_self hμ
  -- a fine subdivision and its vertices near the circle
  obtain ⟨K', hK', hsub, hmesh⟩ := exists_isSubdivision_dist_le hK hμ
  have hK's : K'.space = K.space := hsub.space_eq
  obtain ⟨δ, hδ, v, hv⟩ := exists_forall_mem_face hK' (isCompact_sphere (0 : ℂ) ρ)
    he.continuous.continuousOn (fun w _ => hK's ▸ heK (mem_range_self w))
  obtain ⟨n, hn4, hnδ⟩ : ∃ n : ℕ, 4 ≤ n ∧ ρ * (2 * Real.pi / n) < δ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (ρ * (2 * Real.pi) / δ)
    refine ⟨n + 4, by omega, ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hn
    push_cast
    nlinarith
  set θ : ℝ := 2 * Real.pi / n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hθ : 0 < θ := by positivity
  have hθn : n * θ = 2 * Real.pi := by simp only [θ]; field_simp
  have hθ2 : θ ≤ Real.pi / 2 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    nlinarith [Real.pi_pos]
  let x : ℕ → ℂ := fun k => ρ * Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)
  have hxρ : ∀ k, ‖x k‖ = ρ := fun k => by
    simp only [x, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ ρ by linarith)]
  have hxC : ∀ k, x k ∈ sphere (0 : ℂ) ρ := fun k => mem_sphere_zero_iff_norm.2 (hxρ k)
  have hxd : ∀ k, dist (x k) (x (k + 1)) < δ := fun k => by
    refine lt_of_le_of_lt ?_ hnδ
    have h : x (k + 1) = x k * Complex.exp (Complex.I * θ) := by
      simp only [x]; rw [mul_assoc, ← Complex.exp_add]; push_cast; ring_nf
    rw [dist_comm, dist_eq_norm, h, ← mul_sub_one, norm_mul, hxρ]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    simpa [abs_of_pos hθ] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  have hxn : x n = x 0 := by
    simp only [x, hθn]
    push_cast
    simp [Complex.exp_two_pi_mul_I]
  let V : ℕ → E := fun k => v (x k)
  -- the relation of neighbouring vertices near the circle
  let P : E → E → Prop := fun a b =>
    ∃ s ∈ K'.faces, a ∈ s ∧ b ∈ s ∧ (C ∩ convexHull ℝ (s : Set E)).Nonempty
  have hPface : ∀ a b, P a b → a ≠ b → ∃ s ∈ K'.faces, a ∈ s ∧ b ∈ s :=
    fun a b ⟨s, hs, ha, hb, _⟩ _ => ⟨s, hs, ha, hb⟩
  have hPseg : ∀ a b, P a b → ∃ w ∈ sphere (0 : ℂ) ρ, segment ℝ a b ⊆ range e ∧
      ∀ p ∈ segment ℝ a b, dist (z p) w ≤ 1 / 4 := by
    rintro a b ⟨s, hs, ha, hb, _, ⟨w, hw, rfl⟩, hws⟩
    have hseg : ∀ p ∈ segment ℝ a b, p ∈ convexHull ℝ (s : Set E) := fun p hp =>
      segment_subset_convexHull ha hb hp
    have h : ∀ p ∈ segment ℝ a b, p ∈ range e ∧ dist (z p) w ≤ 1 / 4 := fun p hp => by
      have := hnear _ ⟨w, hw, rfl⟩ p (hK's ▸ K'.convexHull_subset_space hs (hseg p hp))
        (hmesh s hs p (hseg p hp) _ hws)
      rwa [hz] at this
    exact ⟨w, hw, fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩
  have hVP : ∀ k, P (V k) (V (k + 1)) := fun k => by
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K' (x := e (x k))
      (hK's ▸ heK (mem_range_self _))
    exact ⟨s, hs, hv _ (hxC k) _ (hxC k) (by simpa using hδ) s hs hxs,
      hv _ (hxC (k + 1)) _ (hxC k) (hxd k) s hs hxs, _, mem_image_of_mem e (hxC k),
      openFace_subset_convexHull _ hxs⟩
  -- twice the change of the angle
  let ℓ : E → E → Multiplicative ℝ := fun a b =>
    Multiplicative.ofAdd ((z b / z a).arg - (z a / z b).arg)
  have hℓ : ∀ a b, ℓ b a = (ℓ a b)⁻¹ := fun a b => by
    simp only [ℓ, ← ofAdd_neg, neg_sub]
  have hℓ1 : ∀ a, ℓ a a = 1 := fun a => by simp [ℓ]
  have hsmall : ∀ a b w, w ∈ sphere (0 : ℂ) ρ → dist (z a) w ≤ 1 / 4 → dist (z b) w ≤ 1 / 4 →
      z a ≠ 0 ∧ ‖z b / z a - 1‖ ≤ 1 / 2 := fun a b w hw ha hb => by
    rw [mem_sphere_zero_iff_norm] at hw
    rw [dist_eq_norm] at ha hb
    have h1 : ρ - 1 / 4 ≤ ‖z a‖ := by
      linarith [norm_sub_norm_le w (z a), norm_sub_rev w (z a)]
    have h2 : ‖z b - z a‖ ≤ 1 / 2 := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (z b) w (z a), norm_sub_rev w (z a)]
    have h0 : z a ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
    refine ⟨h0, ?_⟩
    rw [div_sub_one h0, norm_div, div_le_iff₀ (norm_pos_iff.2 h0)]
    nlinarith
  have hlog : ∀ u : ℂ, ‖u - 1‖ ≤ 1 / 2 → Complex.exp (Complex.log u) = u ∧
      |(Complex.log u).im| ≤ 3 / 2 * ‖u - 1‖ := fun u hu => by
    refine ⟨Complex.exp_log fun h => ?_, ?_⟩
    · rw [h] at hu; norm_num at hu
    · have := Complex.norm_log_one_add_half_le_self (z := u - 1) hu
      rw [add_sub_cancel] at this
      exact (Complex.abs_im_le_norm _).trans this
  have hℓexp : ∀ a b, ∀ w : ℂ, |w.im| < Real.pi → z b / z a = Complex.exp w →
      ℓ a b = Multiplicative.ofAdd (2 * w.im) := fun a b w hw hwe => by
    have hinv : z a / z b = Complex.exp (-w) := by rw [Complex.exp_neg, ← hwe, inv_div]
    simp only [ℓ, hwe, hinv, arg_exp_eq hw, arg_exp_eq (w := -w) (by simpa using hw),
      Complex.neg_im]
    congr 1
    ring
  -- the closed walk winds once
  have hwalk : pathProd ℓ (V 0 :: ((List.range' 1 (n - 1)).map V ++ [V n])) =
      Multiplicative.ofAdd (4 * Real.pi) := by
    have hVw : ∀ k, dist (z (V k)) (x k) ≤ 1 / 4 := fun k => by
      obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K' (x := e (x k))
        (hK's ▸ heK (mem_range_self _))
      have hVs : V k ∈ s := hv _ (hxC k) _ (hxC k) (by simpa using hδ) s hs hxs
      have := (hnear _ (mem_image_of_mem e (hxC k)) (V k) (hK's ▸ K'.convexHull_subset_space hs
        (subset_convexHull ℝ _ hVs)) (hmesh s hs _ (subset_convexHull ℝ _ hVs) _
          (openFace_subset_convexHull _ hxs))).2
      rwa [hz] at this
    set φ : ℕ → ℝ := fun k => (Complex.log (z (V k) / x k)).im
    set Φ : ℕ → ℝ := fun k => 2 * (k * θ + φ k)
    have hx0 : ∀ k, x k ≠ 0 := fun k h => by
      have := hxρ k
      rw [h, norm_zero] at this
      linarith
    have hu : ∀ k, ‖z (V k) / x k - 1‖ ≤ 1 / 8 := fun k => by
      rw [div_sub_one (hx0 k), norm_div, hxρ, div_le_iff₀ (by linarith), ← dist_eq_norm]
      linarith [hVw k]
    have hstep : ∀ k, ℓ (V k) (V (k + 1)) = Multiplicative.ofAdd (Φ (k + 1) - Φ k) := fun k => by
      obtain ⟨he₁, hb₁⟩ := hlog _ ((hu k).trans (by norm_num))
      obtain ⟨he₂, hb₂⟩ := hlog _ ((hu (k + 1)).trans (by norm_num))
      rw [hℓexp _ _ (Complex.log (z (V (k + 1)) / x (k + 1)) - Complex.log (z (V k) / x k) +
        (θ : ℂ) * Complex.I)]
      · simp only [Φ, φ, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        congr 1
        push_cast
        ring
      · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        rw [abs_lt]
        obtain ⟨l₁, u₁⟩ := abs_le.1 (hb₁.trans (mul_le_mul_of_nonneg_left (hu k) (by norm_num)))
        obtain ⟨l₂, u₂⟩ :=
          abs_le.1 (hb₂.trans (mul_le_mul_of_nonneg_left (hu (k + 1)) (by norm_num)))
        constructor <;> linarith [Real.pi_gt_three]
      · have h0 : z (V k) ≠ 0 := (hsmall _ _ _ (hxC k) (hVw k) (hVw k)).1
        have hE : x (k + 1) = x k * Complex.exp ((θ : ℂ) * Complex.I) := by
          simp only [x]; rw [mul_assoc, ← Complex.exp_add]; push_cast; ring_nf
        rw [Complex.exp_add, Complex.exp_sub, he₁, he₂, hE]
        field_simp [hx0 k, h0, Complex.exp_ne_zero]
    have hprod : ∀ m k, pathProd ℓ (V k :: ((List.range' (k + 1) m).map V ++ [V (k + 1 + m)])) =
        Multiplicative.ofAdd (Φ (k + 1 + m) - Φ k) := by
      intro m
      induction m with
      | zero => intro k; simp [pathProd, hstep]
      | succ m ih =>
        intro k
        show ℓ (V k) (V (k + 1)) *
          pathProd ℓ (V (k + 1) :: ((List.range' (k + 1 + 1) m).map V ++ [V (k + 1 + (m + 1))])) = _
        rw [show k + 1 + (m + 1) = k + 1 + 1 + m by omega, ih, hstep, ← ofAdd_add]
        congr 1
        ring
    have := hprod (n - 1) 0
    rw [zero_add, show 1 + (n - 1) = n by omega] at this
    rw [this]
    congr 1
    simp only [Φ, φ, V, hxn, hθn]
    push_cast
    ring
  have hchain : ∀ m k, (V k :: ((List.range' (k + 1) m).map V ++ [V (k + 1 + m)])).IsChain P := by
    intro m
    induction m with
    | zero => intro k; simpa using hVP k
    | succ m ih =>
      intro k
      rw [show k + 1 + (m + 1) = k + 1 + 1 + m by omega, List.range'_succ, List.map_cons,
        List.cons_append, List.isChain_cons_cons]
      exact ⟨hVP k, ih (k + 1)⟩
  have hV0 : V n = V 0 := congrArg v hxn
  have hne : pathProd ℓ (V 0 :: (List.range' 1 (n - 1)).map V ++ [V 0]) ≠ 1 := by
    have h := hwalk
    rw [hV0] at h
    rw [List.cons_append, h, Ne, ← ofAdd_zero, Equiv.apply_eq_iff_eq]
    positivity
  have hch : (V 0 :: (List.range' 1 (n - 1)).map V ++ [V 0]).IsChain P := by
    have := hchain (n - 1) 0
    rwa [zero_add, show 1 + (n - 1) = n by omega, hV0, ← List.cons_append] at this
  obtain ⟨y, u, hnd, h2, huc, hup⟩ := exists_nodup_cycle ℓ hℓ hℓ1 _ _ hch hne
  obtain ⟨J, hJ, hJchain, hJseg⟩ := exists_isJordanCurve_of_cycle hPface hnd h2 huc
  have hJe : J ⊆ range e := fun p hp => by
    obtain ⟨a, b, hab, -, hp'⟩ := hJseg p hp
    exact (hPseg a b hab).choose_spec.2.1 hp'
  have hinj : InjOn z (range e) := by
    rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ h
    rw [hz, hz] at h
    rw [h]
  obtain ⟨γ, hγ, hγi, rfl⟩ := hJ
  set γ' : Circle → ℂ := fun u => z (γ u)
  have hγ' : Continuous γ' := hzc.comp_continuous hγ fun u => hJe (mem_range_self u)
  have hγ'i : Injective γ' := fun u u' h =>
    hγi (hinj (hJe (mem_range_self u)) (hJe (mem_range_self u')) h)
  set J' := range γ'
  have hJ'norm : ∀ w ∈ J', |‖w‖ - ρ| ≤ 1 / 4 := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨a, b, hab, -, hp⟩ := hJseg _ (mem_range_self u)
    obtain ⟨w, hw, -, hd⟩ := hPseg a b hab
    have h := hd _ hp
    rw [dist_eq_norm] at h
    rw [mem_sphere_zero_iff_norm] at hw
    exact hw ▸ (abs_norm_sub_norm_le _ w).trans h
  have hJ'c : IsCompact J' := isCompact_range hγ'
  have h0J : (0 : ℂ) ∉ J' := fun h => by
    have := hJ'norm 0 h
    rw [norm_zero, abs_le] at this
    linarith
  have hin : (0 : ℂ) ∈ Jordan.inside J' := by
    refine (Jordan.mem_inside_or_mem_outside h0J).resolve_right fun hout => hup ?_
    set b : ℂ := ((2 * (ρ + 1) : ℝ) : ℂ)
    have hb : ‖b‖ = 2 * (ρ + 1) := by
      simp only [b, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ 2 * (ρ + 1) by linarith)]
    have hb0 : b ≠ 0 := fun h => by rw [h, norm_zero] at hb; linarith
    have hbout : b ∈ Jordan.outside J' := Jordan.compl_ball_subset_outside hJ'c (b := ρ + 1)
      (fun w hw => mem_ball_zero_iff.2 (by linarith [(abs_le.1 (hJ'norm w hw)).2]))
      (by simp [hb]; linarith)
    have h1 := Jordan.hasLogOn_div_of_mem_connectedComponentIn hJ'c.isClosed
      (Jordan.mem_connectedComponentIn_of_not_isBounded hJ'c hout.2 hbout.2)
    have h2 : HasLogOn (fun w : ℂ => 1 - w / b) J' := by
      have hs : ∀ w ∈ J', 1 - w / b ∈ Complex.slitPlane := fun w hw => by
        have h : ‖w / b‖ < 1 := by
          rw [norm_div, hb, div_lt_one (by linarith)]
          linarith [(abs_le.1 (hJ'norm w hw)).2]
        refine Complex.mem_slitPlane_iff.2 (.inl ?_)
        simp only [Complex.sub_re, Complex.one_re]
        linarith [Complex.re_le_norm (w / b)]
      exact ⟨fun w => Complex.log (1 - w / b), ContinuousOn.clog (by fun_prop) hs,
        fun w hw => (Complex.exp_log (Complex.slitPlane_ne_zero (hs w hw))).symm⟩
    have hbJ : ∀ w ∈ J', w - b ≠ 0 := fun w hw h => hbout.1 (sub_eq_zero.1 h ▸ hw)
    obtain ⟨φ, hφ, hφe⟩ : HasLogOn (fun w : ℂ => w) J' :=
      ((h1.mul h2).mul (hasLogOn_const (neg_ne_zero.2 hb0) J')).congr fun w hw => by
        have := hbJ w hw
        field_simp
        ring
    have hmem : ∀ p ∈ range γ, z p ∈ J' := by
      rintro _ ⟨u, rfl⟩
      exact mem_range_self u
    have hstep : ∀ a b, P a b → segment ℝ a b ⊆ range γ →
        ℓ a b = Multiplicative.ofAdd (2 * (φ (z b)).im - 2 * (φ (z a)).im) := fun a b hab hseg => by
      obtain ⟨w, hw, hre, hd⟩ := hPseg a b hab
      have hal := left_mem_segment ℝ a b
      have hsm : ∀ p ∈ segment ℝ a b, z a ≠ 0 ∧ ‖z p / z a - 1‖ ≤ 1 / 2 := fun p hp =>
        hsmall a p w hw (hd a hal) (hd p hp)
      have hc1 : ContinuousOn (fun p => Complex.log (z p / z a)) (segment ℝ a b) := by
        refine ContinuousOn.clog ((hzc.mono hre).div_const _) fun p hp => ?_
        refine Complex.mem_slitPlane_iff.2 (.inl ?_)
        have h := (abs_le.1 ((Complex.abs_re_le_norm (z p / z a - 1)).trans (hsm p hp).2)).1
        rw [Complex.sub_re, Complex.one_re] at h
        linarith
      have hc2 : ContinuousOn (fun p => φ (z p) - φ (z a)) (segment ℝ a b) :=
        (hφ.comp (hzc.mono hre) fun p hp => hmem p (hseg hp)).sub continuousOn_const
      have hexp : ∀ p ∈ segment ℝ a b,
          Complex.exp (Complex.log (z p / z a)) = Complex.exp (φ (z p) - φ (z a)) := fun p hp => by
        rw [Complex.exp_sub, ← hφe _ (hmem p (hseg hp)), ← hφe _ (hmem a (hseg hal)),
          (hlog _ (hsm p hp).2).1]
      obtain ⟨m, hm⟩ := exists_int_of_exp_eq (convex_segment a b).isPreconnected hc1 hc2 hexp hal
      have hma := hm a hal
      rw [div_self (hsm a hal).1, Complex.log_one, sub_self] at hma
      have heq := hm b (right_mem_segment ℝ a b)
      rw [hℓexp a b (Complex.log (z b / z a))]
      · congr 1
        have him := congrArg Complex.im heq
        have him' := congrArg Complex.im hma
        simp [Real.pi_ne_zero] at him him'
        subst him'
        simp at him
        linarith
      · obtain ⟨-, h⟩ := hlog _ (hsm b (right_mem_segment ℝ a b)).2
        linarith [Real.pi_gt_three, (hsm b (right_mem_segment ℝ a b)).2]
      · exact (hlog _ (hsm b (right_mem_segment ℝ a b)).2).1.symm
    rw [List.cons_append, pathProd_eq_ofAdd_sub (Φ := fun a => 2 * (φ (z a)).im) u y y, sub_self,
      ofAdd_zero]
    rw [List.isChain_iff_getElem] at huc hJchain ⊢
    exact fun i hi => hstep _ _ (huc i hi) (hJchain i hi)
  have hball : closedBall (0 : ℂ) R ⊆ Jordan.inside J' := by
    intro w hw
    refine Jordan.subset_inside_of_isPreconnected (S := closedBall (0 : ℂ) |R|)
      (convex_closedBall _ _).isPreconnected (disjoint_left.2 fun v hv hvJ => ?_)
      (mem_closedBall_self (abs_nonneg R)) hin (closedBall_subset_closedBall (le_abs_self R) hw)
    have := abs_le.1 (hJ'norm v hvJ)
    rw [mem_closedBall_zero_iff] at hv
    linarith
  obtain ⟨f, hf, hfrim, hfr⟩ := Jordan.exists_isEmbedding_closedBall hγ' hγ'i
  let Δ : C(closedBall (0 : ℂ) 1, K'.space) :=
    ⟨fun w => ⟨e (f w), hK's ▸ heK (mem_range_self _)⟩,
      (he.continuous.comp hf.continuous).subtype_mk _⟩
  have hez : ∀ p ∈ range e, e (z p) = p := by
    rintro _ ⟨w, rfl⟩
    rw [hz]
  have hΔrim : (fun w => (Δ w : E)) '' {w | ‖(w : ℂ)‖ = 1} = range γ := by
    rw [show (fun w => (Δ w : E)) = e ∘ f from rfl, image_comp, hfrim, ← range_comp]
    exact congrArg range (funext fun u => hez _ (hJe (mem_range_self u)))
  have hM' : TopManifold.IsTopologicalManifold 2 K'.space := hK's.symm ▸ hM
  obtain ⟨j, hj, hjr⟩ := NormalSurfaces.Conjugacy.exists_bijOn_plBall_of_disc hM' hK' (δ := Δ)
    (fun w w' h => hf.injective (he.injective (congrArg Subtype.val h))) (by
      rw [hΔrim]
      intro p hp
      obtain ⟨a, b, hab, hne', hpab⟩ := hJseg p hp
      obtain ⟨s, hs, ha, hb⟩ := hPface a b hab hne'
      refine mem_biUnion (x := ({a, b} : Finset E))
        ⟨K'.down_closed hs (by simp [Finset.insert_subset_iff, ha, hb]) (by simp),
          Finset.card_le_two⟩ ?_
      simpa [convexHull_pair] using hpab)
  have himg : j '' plBall 2 = range fun w => (Δ w : E) := hj.bijOn.image_eq
  refine ⟨j, himg ▸ hj, himg ▸ range_subset_iff.2 fun w => mem_range_self _, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hwin := hball hw
  obtain ⟨v', hv'⟩ : w ∈ range f := hfr ▸ Or.inl hwin
  obtain ⟨s, hs, hse⟩ : e w ∈ j '' plBall 2 := himg ▸ ⟨v', congrArg e hv'⟩
  refine ⟨s, ?_, hse⟩
  rw [plBall_eq_closedBall, mem_closedBall_zero_iff] at hs
  refine mem_ball_zero_iff.2 (hs.lt_of_ne fun h => ?_)
  have hmem' : e w ∈ range γ := by
    rw [← hΔrim, ← hjr, ← hse]
    exact mem_image_of_mem j (by rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm]; exact h)
  obtain ⟨t, ht⟩ := hmem'
  exact hwin.1 ⟨t, show z (γ t) = w by rw [ht, hz]⟩

end Manifold3.Hyperbolisation
