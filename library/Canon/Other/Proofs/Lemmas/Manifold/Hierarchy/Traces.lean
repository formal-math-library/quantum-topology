import Canon.Other.Proofs.Lemmas.Analysis.PlaneZeroChart
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageMesh
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.TriangleCoords
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldBoundary
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The trace of a surface on a triangle

A smooth function transverse to a mesh has finitely many zeros on each edge, changing its sign at
each of them. Its zeros on a triangle form finitely many arcs, whose ends are their only points
on the sides, and circles off the sides.

## Main results

* `Canon.Chartwise.IsTransverseTo.finite_edge`
* `Canon.Chartwise.IsTransverseTo.eventually_sign`
* `Canon.Chartwise.IsTransverseTo.component`
* `Canon.Chartwise.IsTransverseTo.finite_components`
-/

open Set Metric Filter Topology Geometry
open scoped ContDiff

namespace Canon.Chartwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {f : E → ℝ}

/-- Along an edge the derivative at a zero does not vanish. -/
theorem IsTransverseTo.fderiv_edge_ne_zero (hf : IsTransverseTo K f)
    {p q x : E} (hpq : {p, q} ∈ K.faces) (hx : x ∈ segment ℝ p q)
    (h0 : f x = 0) : fderiv ℝ f x (q - p) ≠ 0 := by
  intro h
  obtain ⟨v, hv, hne⟩ := hf _ hpq x (by rwa [Finset.coe_pair, convexHull_pair]) h0
  rw [Finset.coe_pair, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hv
  obtain ⟨r, rfl⟩ := hv
  exact hne (by rw [vsub_eq_sub, map_smul, h, smul_zero])

omit [DecidableEq E] in
/-- The derivative along a line. -/
private lemma hasDerivAt_along (hd : IsSmoothNear K f) (x d : E) (r : ℝ)
    (hx : x + r • d ∈ K.space) :
    HasDerivAt (fun r : ℝ => f (x + r • d)) (fderiv ℝ f (x + r • d) d) r :=
  ((hd.contDiffAt hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
    (by simpa using (hasDerivAt_id r).smul_const d |>.const_add x)

/-- On each edge there are finitely many zeros. -/
theorem IsTransverseTo.finite_edge (hf : IsTransverseTo K f) (hd : IsSmoothNear K f)
    {t : Finset E} (ht : t ∈ K.faces) (hc : t.card = 2) :
    ({x | f x = 0} ∩ convexHull ℝ (t : Set E)).Finite := by
  classical
  obtain ⟨p, q, -, rfl⟩ := Finset.card_eq_two.1 hc
  rw [Finset.coe_pair, convexHull_pair, segment_eq_image']
  have hK : ∀ r ∈ Icc (0 : ℝ) 1, p + r • (q - p) ∈ K.space := fun r hr =>
    K.convexHull_subset_space ht (by
      rw [Finset.coe_pair, convexHull_pair, segment_eq_image']; exact mem_image_of_mem _ hr)
  set S := {r : ℝ | r ∈ Icc (0 : ℝ) 1 ∧ f (p + r • (q - p)) = 0}
  have hS : S.Finite := by
    by_contra hinf
    obtain ⟨r, hr, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
      fun r hr => hr.1
    have hr0 : f (p + r • (q - p)) = 0 := by
      by_contra hne
      have hev : ∀ᶠ s in 𝓝 r, f (p + s • (q - p)) ≠ 0 :=
        ((hd.continuousAt (hK r hr)).comp (f := fun s : ℝ => p + s • (q - p))
          (by fun_prop)).eventually_ne hne
      obtain ⟨s, ⟨hs, hsS⟩, -⟩ := accPt_iff_nhds.1 hacc _ hev
      exact hs hsS.2
    have hne := (hasDerivAt_along hd p (q - p) r (hK r hr)).eventually_ne (c := (0 : ℝ))
      (hf.fderiv_edge_ne_zero ht (by rw [segment_eq_image']; exact ⟨r, hr, rfl⟩) hr0)
    rw [eventually_nhdsWithin_iff] at hne
    obtain ⟨s, ⟨hs, hsS⟩, hsr⟩ := accPt_iff_nhds.1 hacc _ hne
    exact hs hsr hsS.2
  refine (hS.image fun r => p + r • (q - p)).subset ?_
  rintro _ ⟨h0, r, hr, rfl⟩
  exact ⟨r, ⟨hr, h0⟩, rfl⟩

/-- At a zero on an edge the function changes its sign along the edge. -/
theorem IsTransverseTo.eventually_sign (hf : IsTransverseTo K f) (hd : IsSmoothNear K f)
    {p q x : E} (hpq : {p, q} ∈ K.faces) (hx : x ∈ segment ℝ p q)
    (h0 : f x = 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), f (x + r • (q - p)) * f (x - r • (q - p)) < 0 := by
  have hne := hf.fderiv_edge_ne_zero hpq hx h0
  have hder : HasDerivAt (fun r : ℝ => f (x + r • (q - p))) (fderiv ℝ f x (q - p)) 0 := by
    simpa using hasDerivAt_along hd x (q - p) 0 (by
      simpa using K.convexHull_subset_space hpq (by rwa [Finset.coe_pair, convexHull_pair]))
  obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.1 hder
  have hneg : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝[<] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun r (hr : (0 : ℝ) < r) => show -r < 0 by linarith)
  filter_upwards [(hr.mul (hl.comp hneg)).eventually_const_lt (mul_self_pos.2 hne),
    self_mem_nhdsWithin] with r hr' hr0
  simp only [Function.comp_apply, slope_def_field, zero_smul, add_zero, h0, sub_zero, neg_smul,
    ← sub_eq_add_neg] at hr'
  rw [div_mul_div_comm] at hr'
  rcases (div_pos_iff.1 hr') with ⟨-, h2⟩ | ⟨h1, -⟩
  · nlinarith [show (0 : ℝ) < r from hr0]
  · exact h1

/-- The product of the barycentric coordinates. -/
private def cornerWeight (q : ℝ × ℝ) : ℝ := q.1 * q.2 * (1 - q.1 - q.2)

private lemma cornerWeight_eq_zero {q : ℝ × ℝ} :
    cornerWeight q = 0 ↔ q.1 = 0 ∨ q.2 = 0 ∨ q.1 + q.2 = 1 := by
  simp only [cornerWeight, mul_eq_zero, or_assoc]
  exact or_congr Iff.rfl (or_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩)

private lemma cornerWeight_pos_iff {q : ℝ × ℝ} (hq : q ∈ stdCorner) :
    0 < cornerWeight q ↔ 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1 := by
  obtain ⟨h1, h2, h3⟩ := hq
  constructor
  · intro h
    have := cornerWeight_eq_zero.not.1 h.ne'
    rw [not_or, not_or] at this
    exact ⟨h1.lt_of_ne (Ne.symm this.1), h2.lt_of_ne (Ne.symm this.2.1), h3.lt_of_ne this.2.2⟩
  · rintro ⟨a, b, c⟩
    exact mul_pos (mul_pos a b) (by linarith)

/-- An arc at an inner zero, or a half arc at a zero on a side, for a function in coordinates. -/
private lemma oneManifoldBoundary {g : ℝ × ℝ → ℝ} {D : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hg : ∀ q, HasStrictFDerivAt g (D q) q)
    (hin : ∀ q ∈ stdCorner, g q = 0 → D q (1, 0) ≠ 0 ∨ D q (0, 1) ≠ 0)
    (h₁ : ∀ q ∈ stdCorner, g q = 0 → q.1 = 0 → D q (0, 1) ≠ 0 ∧ 0 < q.2 ∧ q.2 < 1)
    (h₂ : ∀ q ∈ stdCorner, g q = 0 → q.2 = 0 → D q (1, 0) ≠ 0 ∧ 0 < q.1 ∧ q.1 < 1)
    (h₃ : ∀ q ∈ stdCorner, g q = 0 → q.1 + q.2 = 1 → D q (1, -1) ≠ 0 ∧ 0 < q.1 ∧ q.1 < 1) :
    OneManifoldBoundary fun z : ↥{q | q ∈ stdCorner ∧ g q = 0} => cornerWeight z.1 := by
  have hnn : ∀ q ∈ stdCorner, 0 ≤ cornerWeight q := fun q hq =>
    mul_nonneg (mul_nonneg hq.1 hq.2.1) (by linarith [hq.2.2])
  refine ⟨by unfold cornerWeight; fun_prop, fun z => hnn _ z.2.1, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨p, hp, hp0⟩ := z
    set W : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1}
    have hW : IsOpen W := (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
    obtain ⟨lam, e, hle, hDe, hlam⟩ : ∃ (lam : ℝ × ℝ →L[ℝ] ℝ) (e : ℝ × ℝ),
        lam e = 0 ∧ D p e ≠ 0 ∧ lam ≠ 0 := by
      rcases hin p hp hp0 with h | h
      · exact ⟨.snd ℝ ℝ ℝ, (1, 0), rfl, h, fun e => by
          simpa using congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ => l (0, 1)) e⟩
      · exact ⟨.fst ℝ ℝ ℝ, (0, 1), rfl, h, fun e => by
          simpa using congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ => l (1, 0)) e⟩
    obtain ⟨G, δ, -, hGc, hGi, hG0, hGo, hGV⟩ := exists_plane_zero_arc (hg p) hp0 hle hDe hlam
      (S := stdCorner) hW ((cornerWeight_pos_iff hp).1 hz) le_rfl (by norm_num)
      fun δ hδ q hq hle' => iff_of_true ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
        (by linarith [(abs_le.1 hle').1])
    refine ⟨G, hGc.continuousOn, hGi, Subtype.ext hG0, ?_, fun t ht =>
      (cornerWeight_pos_iff (G t).2.1).2 (hGV t (Ioo_subset_Icc_self ht)).1⟩
    convert hGo using 3
    ext t
    exact ⟨fun h => ⟨h, h.1.le⟩, fun h => h.1⟩
  · obtain ⟨p, hp, hp0⟩ := z
    obtain ⟨lam, e, V, hle, hDe, hlam, hV, hpV, hS, hpos⟩ : ∃ (lam : ℝ × ℝ →L[ℝ] ℝ)
        (e : ℝ × ℝ) (V : Set (ℝ × ℝ)), lam e = 0 ∧ D p e ≠ 0 ∧ lam ≠ 0 ∧ IsOpen V ∧ p ∈ V ∧
        (∀ q ∈ V, q ∈ stdCorner ↔ 0 ≤ lam q - lam p) ∧
        ∀ q ∈ V, 0 < lam q - lam p → 0 < cornerWeight q := by
      rcases cornerWeight_eq_zero.1 hz with h | h | h
      · obtain ⟨hne, hp1, hp2⟩ := h₁ p hp hp0 h
        refine ⟨.fst ℝ ℝ ℝ, (0, 1), {q | 0 < q.2 ∧ q.1 + q.2 < 1}, rfl, hne, fun e => by
          simpa using congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ => l (1, 0)) e,
          (isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt (continuous_fst.add continuous_snd) continuous_const),
          ⟨hp1, by linarith⟩, fun q hq => ?_, fun q hq hlt => ?_⟩
        · show q ∈ stdCorner ↔ 0 ≤ q.1 - p.1
          rw [h, sub_zero]
          exact ⟨fun h' => h'.1, fun h' => ⟨h', hq.1.le, hq.2.le⟩⟩
        · have h' : 0 < q.1 := by
            have : 0 < q.1 - p.1 := hlt
            linarith
          exact (cornerWeight_pos_iff ⟨h'.le, hq.1.le, hq.2.le⟩).2 ⟨h', hq.1, hq.2⟩
      · obtain ⟨hne, hp1, hp2⟩ := h₂ p hp hp0 h
        refine ⟨.snd ℝ ℝ ℝ, (1, 0), {q | 0 < q.1 ∧ q.1 + q.2 < 1}, rfl, hne, fun e => by
          simpa using congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ => l (0, 1)) e,
          (isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt (continuous_fst.add continuous_snd) continuous_const),
          ⟨hp1, by linarith⟩, fun q hq => ?_, fun q hq hlt => ?_⟩
        · show q ∈ stdCorner ↔ 0 ≤ q.2 - p.2
          rw [h, sub_zero]
          exact ⟨fun h' => h'.2.1, fun h' => ⟨hq.1.le, h', hq.2.le⟩⟩
        · have h' : 0 < q.2 := by
            have : 0 < q.2 - p.2 := hlt
            linarith
          exact (cornerWeight_pos_iff ⟨hq.1.le, h'.le, hq.2.le⟩).2 ⟨hq.1, h', hq.2⟩
      · obtain ⟨hne, hp1, hp2⟩ := h₃ p hp hp0 h
        refine ⟨-(.fst ℝ ℝ ℝ) - .snd ℝ ℝ ℝ, (1, -1), {q | 0 < q.1 ∧ 0 < q.2}, by simp, hne,
          fun e => by simpa using congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ => l (1, 0)) e,
          (isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt continuous_const continuous_snd),
          ⟨hp1, by linarith⟩, fun q hq => ?_, fun q hq hlt => ?_⟩
        · show q ∈ stdCorner ↔ 0 ≤ (-q.1 - q.2) - (-p.1 - p.2)
          exact ⟨fun h' => by linarith [h'.2.2], fun h' => ⟨hq.1.le, hq.2.le, by linarith⟩⟩
        · have h' : q.1 + q.2 < 1 := by
            have : 0 < (-q.1 - q.2) - (-p.1 - p.2) := hlt
            linarith
          exact (cornerWeight_pos_iff ⟨hq.1.le, hq.2.le, h'.le⟩).2 ⟨hq.1, hq.2, h'⟩
    obtain ⟨G, δ, hδ, hGc, hGi, hG0, hGo, hGV⟩ := exists_plane_zero_arc (hg p) hp0 hle hDe hlam
      (S := stdCorner) hV hpV (by norm_num) le_rfl
      fun δ _ q hq _ => by rw [zero_mul]; exact hS q hq
    refine ⟨G, hGc.continuousOn, hGi, Subtype.ext hG0, ?_, fun t ht => ?_⟩
    · convert hGo using 3
      ext t
      exact ⟨fun h => ⟨⟨by linarith [h.1], h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    · obtain ⟨hV', hlam'⟩ := hGV t (Ioc_subset_Icc_self ht)
      exact hpos _ hV' (hlam' ▸ mul_pos hδ ht.1)

/-- The trace on a triangle, in coordinates. -/
private lemma exists_coords [FiniteDimensional ℝ E] (hf : IsTransverseTo K f)
    (hd : IsSmoothNear K f)
    {s : Finset E} (hs : s ∈ K.faces) (hc : s.card = 3) :
    ∃ (Z : Set (ℝ × ℝ)) (ι : Z → E) (φ : Z → ℝ), IsCompact Z ∧
      IsEmbedding ι ∧
      range ι = {x | f x = 0} ∩ convexHull ℝ (s : Set E) ∧
      OneManifoldBoundary φ ∧ ∀ z, φ z = 0 ↔
        ∃ p ∈ s, ι z ∈ convexHull ℝ (↑(s.erase p) : Set E) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
  obtain ⟨F, hF, hFf⟩ := hd.exists_contDiff_of_isCompact
    (({a, b, c} : Finset E).finite_toSet.isCompact_convexHull (𝕜 := ℝ))
    (K.convexHull_subset_space hs)
  have hev : ∀ x ∈ convexHull ℝ (↑({a, b, c} : Finset E) : Set E), F =ᶠ[𝓝 x] f :=
    fun x hx => hFf.filter_mono (nhds_le_nhdsSet hx)
  set L := triangleMap a b c
  have hinj : Function.Injective L := triangleMap_injective hab hac hbc (K.indep hs)
  have hpair : ∀ {x y : E}, x ∈ ({a, b, c} : Finset _) →
      y ∈ ({a, b, c} : Finset _) → ({x, y} : Finset _) ∈ K.faces := fun hx hy =>
    K.down_closed hs (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy))
      (Finset.insert_nonempty _ _)
  have himg : L '' stdCorner =
      convexHull ℝ (↑({a, b, c} : Finset E) : Set _) := by
    rw [image_triangleMap]
    simp
  have hFq : ∀ q ∈ stdCorner, F (L q) = f (L q) ∧ fderiv ℝ F (L q) = fderiv ℝ f (L q) :=
    fun q hq => ⟨(hev _ (himg ▸ mem_image_of_mem L hq)).self_of_nhds,
      (hev _ (himg ▸ mem_image_of_mem L hq)).fderiv_eq⟩
  have hvert : ∀ q ∈ stdCorner, F (L q) = 0 →
      q ≠ (0, 0) ∧ q ≠ (1, 0) ∧ q ≠ (0, 1) := by
    intro q hq h0
    rw [(hFq q hq).1] at h0
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · exact hf.apply_vertex_ne_zero (v := a) (K.down_closed hs (by simp) (by simp))
        (by simpa [L, triangleMap] using h0)
    · exact hf.apply_vertex_ne_zero (v := b) (K.down_closed hs (by simp) (by simp))
        (by simpa [L, triangleMap] using h0)
    · exact hf.apply_vertex_ne_zero (v := c) (K.down_closed hs (by simp) (by simp))
        (by simpa [L, triangleMap] using h0)
  have hg : ∀ q, HasStrictFDerivAt (F ∘ L)
      ((fderiv ℝ F (L q)).comp (triangleMapLinear a b c)) q := fun q => by
    refine (hF.contDiffAt.hasStrictFDerivAt (by simp)).comp q ?_
    rw [show L = fun q => a + triangleMapLinear a b c q from funext triangleMap_eq]
    exact (triangleMapLinear a b c).hasStrictFDerivAt.const_add a
  have hone := oneManifoldBoundary hg (fun q hq h0 => ?_) (fun q hq h0 h => ?_)
    (fun q hq h0 h => ?_) (fun q hq h0 h => ?_)
  rotate_left
  · by_contra! hboth
    simp only [ContinuousLinearMap.comp_apply, (hFq q hq).2] at hboth
    obtain ⟨v, hv, hne⟩ := hf _ hs (L q) (himg ▸ mem_image_of_mem L hq) ((hFq q hq).1 ▸ h0)
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ (↑({a, b, c} : Finset
      E) : Set _) by simp)] at hv
    refine hne (LinearMap.mem_ker.1 (Submodule.span_le.2 ?_ hv :
      v ∈ LinearMap.ker (fderiv ℝ f (L q)).toLinearMap))
    rintro _ ⟨y, hy, rfl⟩
    obtain rfl | rfl | rfl : y = a ∨ y = b ∨ y = c := by simpa using hy
    · simp
    · simpa [triangleMapLinear] using hboth.1
    · simpa [triangleMapLinear] using hboth.2
  · refine ⟨?_, ?_, ?_⟩
    · simpa [triangleMapLinear, (hFq q hq).2] using hf.fderiv_edge_ne_zero
        (hpair (x := a) (y := c) (by simp) (by simp)) ((triangleMap_mem_side_fst hinj hq).2 h)
        ((hFq q hq).1 ▸ h0)
    · exact hq.2.1.lt_of_ne fun e => (hvert q hq h0).1 (Prod.ext h e.symm)
    · exact lt_of_le_of_ne (by linarith [hq.2.2]) fun e => (hvert q hq h0).2.2 (Prod.ext h e)
  · refine ⟨?_, ?_, ?_⟩
    · simpa [triangleMapLinear, (hFq q hq).2] using hf.fderiv_edge_ne_zero
        (hpair (x := a) (y := b) (by simp) (by simp)) ((triangleMap_mem_side_snd hinj hq).2 h)
        ((hFq q hq).1 ▸ h0)
    · exact hq.1.lt_of_ne fun e => (hvert q hq h0).1 (Prod.ext e.symm h)
    · exact lt_of_le_of_ne (by linarith [hq.2.2]) fun e => (hvert q hq h0).2.1 (Prod.ext e h)
  · refine ⟨?_, ?_, ?_⟩
    · simpa [triangleMapLinear, (hFq q hq).2, ← sub_eq_add_neg] using hf.fderiv_edge_ne_zero
        (hpair (x := c) (y := b) (by simp) (by simp))
        (segment_symm ℝ b c ▸ (triangleMap_mem_side_sum hinj hq).2 h) ((hFq q hq).1 ▸ h0)
    · exact hq.1.lt_of_ne fun e => (hvert q hq h0).2.2 (Prod.ext e.symm (by linarith))
    · exact lt_of_le_of_ne (by linarith [hq.2.1]) fun e =>
        (hvert q hq h0).2.1 (Prod.ext e (by linarith))
  refine ⟨_, fun z => L z.1, _, ?_, ?_, ?_, hone, fun z => ?_⟩
  · exact isCompact_stdCorner.inter_right
      (isClosed_eq (hF.continuous.comp continuous_triangleMap) continuous_const)
  · have : CompactSpace ↥{q | q ∈ stdCorner ∧ (F ∘ L) q = 0} :=
      isCompact_iff_compactSpace.1 (isCompact_stdCorner.inter_right
        (isClosed_eq (hF.continuous.comp continuous_triangleMap) continuous_const))
    exact ((continuous_triangleMap.comp continuous_subtype_val).isClosedEmbedding
      (hinj.comp Subtype.val_injective)).isEmbedding
  · ext x
    rw [← himg]
    constructor
    · rintro ⟨⟨q, hq, h0⟩, rfl⟩
      exact ⟨(hFq q hq).1.symm.trans h0, q, hq, rfl⟩
    · rintro ⟨h0, q, hq, rfl⟩
      exact ⟨⟨q, hq, (hFq q hq).1.trans h0⟩, rfl⟩
  · obtain ⟨q, hq, h0⟩ := z
    have e₁ : ({a, b, c} : Finset E).erase a = {b, c} :=
      Finset.erase_insert (by simp [hab, hac])
    have e₂ : ({a, b, c} : Finset E).erase b = {a, c} := by
      ext y; simp; grind
    have e₃ : ({a, b, c} : Finset E).erase c = {a, b} := by
      ext y; simp; grind
    rw [cornerWeight_eq_zero, ← triangleMap_mem_side_fst hinj hq,
      ← triangleMap_mem_side_snd hinj hq, ← triangleMap_mem_side_sum hinj hq]
    simp only [Finset.mem_insert, Finset.mem_singleton, or_and_right, exists_or, exists_eq_left,
      e₁, e₂, e₃, Finset.coe_pair, convexHull_pair]
    tauto

/-- The components of a set are those of the space embedded onto it. -/
private lemma connectedComponentIn_range {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : X → Y} (hι : IsEmbedding ι) (x : X) :
    connectedComponentIn (range ι) (ι x) = ι '' connectedComponent x := by
  refine (subset_antisymm ?_ ((isPreconnected_connectedComponent.image ι
    hι.continuous.continuousOn).subset_connectedComponentIn
      ⟨x, mem_connectedComponent, rfl⟩ (image_subset_range _ _)))
  intro y hy
  obtain ⟨z, rfl⟩ := connectedComponentIn_subset _ _ hy
  refine ⟨z, ?_, rfl⟩
  have hpre : IsPreconnected (ι ⁻¹' connectedComponentIn (range ι) (ι x)) := by
    rw [← hι.isInducing.isPreconnected_image, image_preimage_eq_inter_range,
      inter_eq_left.2 (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  exact hpre.subset_connectedComponent (mem_connectedComponentIn (mem_range_self x)) hy

/-- **The trace on a triangle**: each component is an arc which meets the sides in its ends only,
or a circle off the sides. -/
theorem IsTransverseTo.component [FiniteDimensional ℝ E] (hf : IsTransverseTo K f)
    (hd : IsSmoothNear K f)
    {s : Finset E} (hs : s ∈ K.faces) (hc : s.card = 3)
    {x : E}
    (hx : x ∈ {y | f y = 0} ∩ convexHull ℝ (s : Set E)) :
    (∃ e : Icc (0 : ℝ) 1 ≃ₜ connectedComponentIn
        ({y | f y = 0} ∩ convexHull ℝ (s : Set E)) x,
      ∀ r, (∃ p ∈ s, (e r).1 ∈ convexHull ℝ (↑(s.erase p) : Set E)) ↔
        r.1 = 0 ∨ r.1 = 1) ∨
      (Nonempty (connectedComponentIn
          ({y | f y = 0} ∩ convexHull ℝ (s : Set E)) x ≃ₜ Circle) ∧
        ∀ y ∈ connectedComponentIn
            ({y | f y = 0} ∩ convexHull ℝ (s : Set E)) x,
          ∀ p ∈ s, y ∉ convexHull ℝ (↑(s.erase p) : Set E)) := by
  obtain ⟨Z, ι, φ, hZc, hι, hr, hone, hφ⟩ := exists_coords hf hd hs hc
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZc
  rw [← hr] at hx ⊢
  obtain ⟨z, rfl⟩ := hx
  rw [connectedComponentIn_range hι]
  have himg : connectedComponent z ≃ₜ ι '' connectedComponent z := hι.homeomorphImage _
  rcases hone.arc_or_circle z with ⟨e, he⟩ | ⟨⟨e⟩, he⟩
  · refine Or.inl ⟨e.trans (hι.homeomorphImage _), fun r => ?_⟩
    rw [← he r, hφ]
    rfl
  · refine Or.inr ⟨⟨himg.symm.trans e⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ p hp hyp
    exact (he y hy).ne' ((hφ y).2 ⟨p, hp, hyp⟩)

/-- The trace on a triangle has finitely many components. -/
theorem IsTransverseTo.finite_components [FiniteDimensional ℝ E] (hf : IsTransverseTo K f)
    (hd : IsSmoothNear K f)
    {s : Finset E} (hs : s ∈ K.faces) (hc : s.card = 3) :
    (connectedComponentIn ({y | f y = 0} ∩ convexHull ℝ (s : Set E)) ''
      ({y | f y = 0} ∩ convexHull ℝ (s : Set E))).Finite := by
  classical
  obtain ⟨Z, ι, φ, hZc, hι, hr, hone, -⟩ := exists_coords hf hd hs hc
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZc
  rw [← hr]
  refine (hone.finite_components.image (image ι)).subset ?_
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact ⟨_, mem_range_self z, (connectedComponentIn_range hι z).symm⟩

end Canon.Chartwise
