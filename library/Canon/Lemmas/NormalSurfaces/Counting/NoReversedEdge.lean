/-
A 3-manifold with boundary glued from tetrahedra has no edge glued to itself reversed.
-/
import Canon.Lemmas.NormalSurface.Gluing.NoReversedEdge
import Canon.Lemmas.NormalSurfaces.Counting.ComponentEuler
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# No reversed edge in a manifold with boundary

If the space of a partial gluing is a 3-manifold with boundary, then every point has small open
neighbourhoods that stay simply connected without it: a punctured ball inside the manifold and,
on the boundary, a half ball that is star convex about an inner point.  The vector
`TetrahedralGluing.edgeVector` of the mirror double, restricted to one copy, has a continuous sign
there, while on a half circle over the midpoint of a reversed edge the sign changes.  So the mirror
double reverses no edge.

* `NormalSurfaces.exists_continuous_root`: a continuous root of a field of squares.
* `NormalSurfaces.exists_puncturedNeighbourhood`: the neighbourhoods.
* `NormalSurfaces.hasNoReversedEdge_mirrorDouble`: the double reverses no edge.
-/

open Set Metric Filter Topology NormalSurface TetrahedralGluing

namespace NormalSurfaces

/-- Two vectors with the same products of coordinates are equal up to sign. -/
theorem eq_or_eq_neg_of_mul_eq {κ : Type*} {v w : κ → ℝ} (h : ∀ k l, v k * v l = w k * w l) :
    v = w ∨ v = -w := by
  by_cases hw : w = 0
  · refine Or.inl (funext fun k => ?_)
    have := h k k
    simp only [hw, Pi.zero_apply, mul_zero, mul_self_eq_zero] at this
    rw [this, hw, Pi.zero_apply]
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hw
    rcases mul_self_eq_mul_self_iff.1 (h k k) with e | e
    · refine Or.inl (funext fun l => mul_left_cancel₀ hk ?_)
      rw [← h k l, e]
    · refine Or.inr (funext fun l => mul_left_cancel₀ hk ?_)
      rw [Pi.neg_apply, mul_neg, ← h k l, e, neg_mul, neg_neg]

/-- A continuous field of squares of vectors that are not zero has a continuous root on a simply
connected, locally path connected space. -/
theorem exists_continuous_root {B κ : Type*} [TopologicalSpace B] [SimplyConnectedSpace B]
    [LocallyPathConnectedSpace B] {Q : B → κ → κ → ℝ} (hQ : ∀ k l, Continuous fun y => Q y k l)
    (hv : ∀ y, ∃ v : κ → ℝ, v ≠ 0 ∧ ∀ k l, Q y k l = v k * v l) :
    ∃ dev : B → κ → ℝ, Continuous dev ∧ ∀ y k l, Q y k l = dev y k * dev y l := by
  let U : κ → Set B := fun k => {y | 0 < Q y k k}
  let f : κ → B → κ → ℝ := fun k y l => Q y k l / √(Q y k k)
  have hU : ∀ k, IsOpen (U k) := fun k => isOpen_lt continuous_const (hQ k k)
  have hcov : ∀ y, ∃ k, y ∈ U k := fun y => by
    obtain ⟨v, hv0, hv⟩ := hv y
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hv0
    exact ⟨k, show 0 < Q y k k by rw [hv]; exact mul_self_pos.2 hk⟩
  have hf : ∀ k, ∀ y ∈ U k, ∀ i l, Q y i l = f k y i * f k y l := fun k y hk i l => by
    obtain ⟨v, -, hv⟩ := hv y
    have hk' : v k * v k ≠ 0 := (hv k k ▸ hk : 0 < v k * v k).ne'
    simp only [f, hv, div_mul_div_comm, Real.mul_self_sqrt (mul_self_nonneg (v k))]
    rw [eq_div_iff hk']
    ring
  have hne : ∀ k, ∀ y ∈ U k, 0 < f k y k := fun k y hk => div_pos hk (Real.sqrt_pos.2 hk)
  have hfcont : ∀ k, ∀ y ∈ U k, ContinuousAt (f k) y := fun k y hk =>
    continuousAt_pi.2 fun l =>
      (hQ k l).continuousAt.div (hQ k k).sqrt.continuousAt (Real.sqrt_pos.2 hk).ne'
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul (G := ℤˣ) (f := f) hU hcov
    (fun i j y ⟨hi, hj⟩ => by
      have hij : ∀ z, z ∈ U i → z ∈ U j → f j z = f i z ∨ f j z = -f i z := fun z hzi hzj =>
        eq_or_eq_neg_of_mul_eq fun k l => (hf j z hzj k l).symm.trans (hf i z hzi k l)
      have hne2 : f i y ≠ -f i y := fun e => by
        have := congrFun e i
        simp only [Pi.neg_apply] at this
        linarith [hne i y hi]
      rcases hij y hi hj with e | e
      · refine ⟨1, ?_⟩
        filter_upwards [(hU i).mem_nhds hi, (hU j).mem_nhds hj,
          ((hfcont j y hj).add (hfcont i y hi)).eventually_ne
            (show f j y + f i y ≠ 0 from fun e' =>
              hne2 (e.symm.trans (eq_neg_of_add_eq_zero_left e')))] with z hzi hzj hz
        rw [one_smul]
        exact (hij z hzi hzj).resolve_right fun e' => hz (by simp [e'])
      · refine ⟨-1, ?_⟩
        filter_upwards [(hU i).mem_nhds hi, (hU j).mem_nhds hj,
          ((hfcont j y hj).sub (hfcont i y hi)).eventually_ne
            (show f j y - f i y ≠ 0 from fun e' => hne2 ((sub_eq_zero.1 e').symm.trans e))] with
          z hzi hzj hz
        rw [Units.neg_smul, one_smul]
        exact (hij z hzi hzj).resolve_left fun e' => hz (by simp [e']))
    (fun i y hy u hu => by
      rcases Int.units_eq_one_or u with rfl | rfl
      · rfl
      · have := congrFun hu.self_of_nhds i
        simp only [Units.neg_smul, one_smul, Pi.neg_apply] at this
        linarith [hne i y hy])
  refine ⟨dev, continuous_iff_continuousAt.2 fun y => ?_, fun y i l => ?_⟩ <;>
    obtain ⟨k, hk⟩ := hcov y <;> obtain ⟨u, hu⟩ := hdev k y hk
  · exact ((hfcont k y hk).const_smul u).congr (hu.mono fun _ hz => hz.symm)
  · rcases Int.units_eq_one_or u with rfl | rfl <;> simp [hu.self_of_nhds, hf k y hk i l]

/-- In a 3-manifold with boundary every point has small open neighbourhoods that stay simply
connected and locally path connected without it. -/
theorem exists_puncturedNeighbourhood {X : Type*} [TopologicalSpace X] [T1Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] {m : X} {W : Set X} (hW : IsOpen W) (hm : m ∈ W) :
    ∃ N : Set X, IsOpen N ∧ m ∈ N ∧ N ⊆ W ∧ SimplyConnectedSpace ↥(N \ {m}) ∧
      LocallyPathConnectedSpace ↥(N \ {m}) := by
  set Φ := chartAt (EuclideanHalfSpace 3) m
  have hmΦ : m ∈ Φ.source := mem_chart_source _ m
  set c : EuclideanSpace ℝ (Fin 3) := (Φ m).1
  obtain ⟨U, hU, hUO⟩ := isOpen_induced_iff.1 (Φ.isOpen_image_source_inter hW)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU c
    (hUO.symm.subset (mem_image_of_mem Φ ⟨hmΦ, hm⟩))
  obtain ⟨r, hr, hrε, hr0⟩ : ∃ r, 0 < r ∧ r ≤ ε ∧ (0 < c 0 → r ≤ c 0) := by
    by_cases h : 0 < c 0
    · exact ⟨min ε (c 0), lt_min hε h, min_le_left _ _, fun _ => min_le_right _ _⟩
    · exact ⟨ε, hε, le_rfl, fun h' => absurd h' h⟩
  let H : Set (EuclideanHalfSpace 3) := Subtype.val ⁻¹' ball c r
  have hH : H ⊆ Φ '' (Φ.source ∩ W) := hUO ▸ preimage_mono ((ball_subset_ball hrε).trans hball)
  let N := Φ.source ∩ Φ ⁻¹' H
  have hN : IsOpen N :=
    Φ.isOpen_inter_preimage (isOpen_ball.preimage continuous_subtype_val)
  refine ⟨N, hN, ⟨hmΦ, mem_ball_self hr⟩, fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨w, hw, e⟩ := hH hz.2
    rw [← Φ.injOn hw.1 hz.1 e]
    exact hw.2
  · have himage : Φ '' (N \ {m}) = H \ {Φ m} := by
      ext y
      constructor
      · rintro ⟨z, ⟨hz, hzm⟩, rfl⟩
        exact ⟨hz.2, fun e => hzm (Φ.injOn hz.1 hmΦ e)⟩
      · rintro ⟨hy, hym⟩
        obtain ⟨z, hz, rfl⟩ := hH hy
        exact ⟨z, ⟨⟨hz.1, hy⟩, fun e => hym (congrArg Φ e)⟩, rfl⟩
    have e := (Φ.homeomorphOfImageSubsetSource (fun z hz => hz.1.1) himage).trans
      (IsEmbedding.subtypeVal.homeomorphImage (H \ {Φ m}))
    set S : Set (EuclideanSpace ℝ (Fin 3)) := Subtype.val '' (H \ {Φ m})
    have hS : S = (ball c r ∩ {y | 0 ≤ y 0}) \ {c} := by
      ext y
      constructor
      · rintro ⟨z, ⟨hz, hzm⟩, rfl⟩
        exact ⟨⟨hz, z.2⟩, fun e => hzm (Subtype.ext e)⟩
      · rintro ⟨⟨hy, hy0⟩, hyc⟩
        exact ⟨⟨y, hy0⟩, ⟨hy, fun e => hyc (congrArg Subtype.val e)⟩, rfl⟩
    suffices SimplyConnectedSpace S from e.toHomotopyEquiv.simplyConnectedSpace
    rw [hS]
    rcases (Φ m).2.eq_or_lt' with h0 | h0
    · -- a punctured half ball is star convex about an inner point
      replace h0 : c 0 = 0 := h0
      set q : EuclideanSpace ℝ (Fin 3) := c + EuclideanSpace.single 0 (r / 2) with hq
      have hq0 : q 0 = r / 2 := by simp [hq, h0]
      have hqmem : q ∈ ball c r ∩ {y | 0 ≤ y 0} := by
        refine ⟨?_, show 0 ≤ q 0 by rw [hq0]; positivity⟩
        rw [mem_ball, dist_eq_norm, hq, add_sub_cancel_left, PiLp.norm_single,
          Real.norm_eq_abs, abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      have hqc : q ≠ c := fun e => by rw [e, h0] at hq0; linarith
      have hconv : StarConvex ℝ q ((ball c r ∩ {y | 0 ≤ y 0}) \ {c}) := by
        rintro y ⟨⟨hy, hy0⟩, hyc⟩ a b ha hb hab
        have hy0' : 0 ≤ y 0 := hy0
        have h0' : 0 ≤ (a • q + b • y) 0 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq0]
          positivity
        refine ⟨⟨(convex_ball c r) hqmem.1 hy ha hb hab, h0'⟩, fun e => hyc ?_⟩
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq0, h0] at this
        obtain rfl : a = 0 := by nlinarith [mul_nonneg hb hy0']
        obtain rfl : b = 1 := by linarith
        simpa using e
      have := hconv.contractibleSpace ⟨q, hqmem, hqc⟩
      infer_instance
    · -- inside the manifold it is a punctured ball
      rw [inter_eq_left.2 fun y hy => ?_]
      · exact simplyConnectedSpace_puncturedBall c hr
      rw [mem_ball, dist_eq_norm] at hy
      have h2 := (abs_le.1 (PiLp.norm_apply_le (y - c) 0)).1
      simp only [PiLp.sub_apply] at h2
      show 0 ≤ y 0
      linarith [hr0 h0]
  · have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) X
    exact (hN.sdiff isClosed_singleton).locallyPathConnectedSpace

/-- Near the midpoint of an edge a half circle in a face runs around it from a point of the edge
to the point with the two barycentric coordinates exchanged. -/
theorem exists_halfCircle {a b : Fin 4} (hab : a ≠ b) {V : Set (stdSimplex ℝ (Fin 4))}
    (hV : IsOpen V) (hmid : edgePoint a b (1 / 2) (by norm_num) (by norm_num) ∈ V) :
    ∃ (x : unitInterval → stdSimplex ℝ (Fin 4)) (c : Ioo (0 : ℝ) 1), Continuous x ∧
      (∀ s, x s ∈ V ∧ ¬((x s : Fin 4 → ℝ) a = 1 / 2 ∧ (x s : Fin 4 → ℝ) b = 1 / 2)) ∧
        x 0 = edgePoint a b (c : ℝ) c.2.1.le c.2.2.le ∧
          x 1 = edgePoint b a (c : ℝ) c.2.1.le c.2.2.le := by
  obtain ⟨d, hda, hdb⟩ : ∃ d, d ≠ a ∧ d ≠ b :=
    (by decide : ∀ a b : Fin 4, ∃ d, d ≠ a ∧ d ≠ b) a b
  obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.1 hV
  set mid : stdSimplex ℝ (Fin 4) := edgePoint a b (1 / 2) (by norm_num) (by norm_num)
  have hmidW : (mid : Fin 4 → ℝ) ∈ W := hWV.symm.subset hmid
  let arc : ℝ → ℝ → Fin 4 → ℝ := fun δ s =>
    Pi.single a ((1 - δ * (s * (1 - s)) + δ * (1 - 2 * s)) / 2) +
      Pi.single b ((1 - δ * (s * (1 - s)) - δ * (1 - 2 * s)) / 2) +
        Pi.single d (δ * (s * (1 - s)))
  have harc0 : ∀ s, arc 0 s = (mid : Fin 4 → ℝ) := fun s => by
    funext i
    simp only [arc, mid, edgePoint_apply, Pi.add_apply, Pi.single_apply]
    split_ifs <;> norm_num
  have harc : Continuous fun z : ℝ × ℝ => arc z.1 z.2 := by
    refine continuous_pi fun i => ?_
    simp only [arc, Pi.add_apply, Pi.single_apply]
    split_ifs <;> fun_prop
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, arc δ s ∈ W := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    exact harc.continuousAt (x := (0, s)) (hW.mem_nhds (by rwa [harc0]))
  obtain ⟨δ, hδW, hδ, hδ2⟩ : ∃ δ, (∀ s ∈ Icc (0 : ℝ) 1, arc δ s ∈ W) ∧ 0 < δ ∧ δ ≤ 1 / 2 := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (ε / 2) (1 / 2), h ?_, lt_min (half_pos hε) one_half_pos, min_le_right _ _⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hε) one_half_pos)]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hval : ∀ s, arc δ s a = (1 - δ * (s * (1 - s)) + δ * (1 - 2 * s)) / 2 ∧
      arc δ s b = (1 - δ * (s * (1 - s)) - δ * (1 - 2 * s)) / 2 ∧
        arc δ s d = δ * (s * (1 - s)) := fun s => by
    simp [arc, hab, hab.symm, hda, hdb, hda.symm, hdb.symm]
  have hmem : ∀ s : unitInterval, arc δ s ∈ stdSimplex ℝ (Fin 4) := fun s => by
    obtain ⟨h0, h1⟩ := s.2
    have hw : δ * ((s : ℝ) * (1 - s)) ≤ δ :=
      mul_le_of_le_one_right hδ.le (by nlinarith)
    have hu : δ * (1 - 2 * (s : ℝ)) ≤ δ ∧ -δ ≤ δ * (1 - 2 * (s : ℝ)) := by
      constructor <;> nlinarith
    refine ⟨fun i => ?_, by simp [arc, Finset.sum_add_distrib]; ring⟩
    obtain ⟨ea, eb, ed⟩ := hval (s : ℝ)
    rcases eq_or_ne i a with rfl | hia
    · rw [ea]; linarith [hu.2]
    rcases eq_or_ne i b with rfl | hib
    · rw [eb]; linarith [hu.1]
    rcases eq_or_ne i d with rfl | hid
    · rw [ed]; exact mul_nonneg hδ.le (mul_nonneg h0 (sub_nonneg.2 h1))
    · simp [arc, hia, hib, hid]
  refine ⟨fun s => ⟨arc δ s, hmem s⟩, ⟨(1 + δ) / 2, by linarith, by linarith⟩,
    (harc.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _,
    fun s => ⟨hWV.subset (hδW s s.2), fun e => ?_⟩, Subtype.ext (funext fun i => ?_),
    Subtype.ext (funext fun i => ?_)⟩
  · obtain ⟨ea, eb, -⟩ := hval (s : ℝ)
    obtain ⟨e1, e2⟩ : arc δ s a = 1 / 2 ∧ arc δ s b = 1 / 2 := e
    have h1 : (1 : ℝ) - 2 * s = 0 :=
      (mul_eq_zero.1 (show δ * (1 - 2 * (s : ℝ)) = 0 by linarith)).resolve_left hδ.ne'
    have h2 : (s : ℝ) * (1 - s) = 0 :=
      (mul_eq_zero.1 (show δ * ((s : ℝ) * (1 - s)) = 0 by linarith)).resolve_left hδ.ne'
    nlinarith
  all_goals
    simp only [arc, edgePoint, Icc.coe_zero, Icc.coe_one, Pi.add_apply, Pi.single_apply]
    split_ifs <;> ring

variable {n : ℕ} (G : PartialGluing n)

/-- The points of the first copy read by a given oriented edge form an open set. -/
theorem isOpen_isReading (C : (mirrorDouble G).EdgeClass) (o : OrientedEdge (Fin n × Bool)) :
    IsOpen {p : Σ _ : Fin n, stdSimplex ℝ (Fin 4) |
      (mirrorDouble G).IsReading C ⟨(p.1, false), p.2⟩ o} := by
  classical
  refine isOpen_sigma_iff.2 fun u => ?_
  simp only [IsReading, preimage_ofPred_eq]
  by_cases h : o.1.1 = (u, false) ∧ (mirrorDouble G).edgeClass o = C
  · simp only [h.1, h.2, true_and]
    exact (isOpen_lt continuous_const ((continuous_apply _).comp continuous_subtype_val)).inter
      (isOpen_lt continuous_const ((continuous_apply _).comp continuous_subtype_val))
  · rw [show {x : stdSimplex ℝ (Fin 4) | _} = ∅ from
      eq_empty_of_forall_notMem fun x hx => h ⟨hx.1, hx.2.1⟩]
    exact isOpen_empty

/-- The point with the halves on two corners is the midpoint of their edge. -/
private theorem eq_edgePoint_half {a b : Fin 4} (hab : a ≠ b) (p : stdSimplex ℝ (Fin 4))
    (ha : (p : Fin 4 → ℝ) a = 1 / 2) (hb : (p : Fin 4 → ℝ) b = 1 / 2) :
    p = edgePoint a b (1 / 2) (by norm_num) (by norm_num) := by
  have he : p ∈ edgeOf a b := fun i hia hib => by
    have := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ {i, a, b}) (fun j _ _ => coord_nonneg p j)
    rw [coord_sum, Finset.sum_insert (by simp [hia, hib]), Finset.sum_pair hab, ha, hb] at this
    linarith [coord_nonneg p i]
  refine (eq_edgePoint_of_mem hab he).trans (Subtype.ext (funext fun i => ?_))
  simp only [ha]

/-- A continuous vector that is everywhere one of two opposite continuous fields without zero
cannot take one value at the ends of an interval where the field takes opposite values. -/
private theorem false_of_signs {κ : Type*} {f h : unitInterval → κ → ℝ} (hf : Continuous f)
    (hcont : Continuous h) (hne : ∀ s, h s ≠ 0) (hpm : ∀ s, f s = h s ∨ f s = -h s)
    (h01 : f 0 = f 1) (hends : h 1 = -h 0) : False := by
  have hclopen : IsClopen {s | f s = h s} := by
    refine ⟨isClosed_eq hf hcont, isClosed_compl_iff.1 ?_⟩
    rw [show {s | f s = h s}ᶜ = {s | f s = -h s} from ext fun s =>
      ⟨(hpm s).resolve_left, fun e e' => hne s (self_eq_neg.1 (e'.symm.trans e))⟩]
    exact isClosed_eq hf hcont.neg
  rcases isClopen_iff.1 hclopen with he | he
  · have e0 := (hpm 0).resolve_left fun e => (he ▸ e : (0 : unitInterval) ∈ (∅ : Set _)).elim
    have e1 := (hpm 1).resolve_left fun e => (he ▸ e : (1 : unitInterval) ∈ (∅ : Set _)).elim
    rw [h01, e1, hends, neg_neg] at e0
    exact hne 0 (self_eq_neg.1 e0)
  · have e0 : f 0 = h 0 := (he ▸ mem_univ (0 : unitInterval) : (0 : unitInterval) ∈ _)
    have e1 : f 1 = h 1 := (he ▸ mem_univ (1 : unitInterval) : (1 : unitInterval) ∈ _)
    rw [h01, e1, hends] at e0
    exact hne 0 (self_eq_neg.1 e0.symm)

/-- Glued points are read by one edge class or neither. -/
private theorem exists_isReading_iff_of_glued (M : TetrahedralGluing (Fin n × Bool)) (C : M.EdgeClass)
    {p q : Σ _ : Fin n × Bool, stdSimplex ℝ (Fin 4)} (hpq : M.Glued p q) :
    (∃ o, M.IsReading C p o) ↔ ∃ o, M.IsReading C q o :=
  ⟨fun ⟨_, ho⟩ => (ho.exists_of_glued hpq).imp fun _ h => h.1,
    fun ⟨_, ho⟩ => (ho.exists_of_glued (M.glued_symm hpq)).imp fun _ h => h.1⟩

/-- Glued points have one signed square. -/
private theorem signedSquare_eq_of_glued (M : TetrahedralGluing (Fin n × Bool)) (C : M.EdgeClass)
    {p q : Σ _ : Fin n × Bool, stdSimplex ℝ (Fin 4)} (hpq : M.Glued p q) :
    M.signedSquare C p = M.signedSquare C q := by
  classical
  funext k l
  by_cases hp : ∃ o, M.IsReading C p o
  · obtain ⟨o, ho⟩ := hp
    obtain ⟨o', ho', he⟩ := ho.exists_of_glued hpq
    rw [ho.signedSquare_eq, ho'.signedSquare_eq, he]
  · rw [signedSquare, signedSquare, dif_neg hp,
      dif_neg (mt (exists_isReading_iff_of_glued M C hpq).2 hp)]

/-- On an edge the vector changes sign when the two coordinates are exchanged. -/
private theorem edgeVector_edgePoint_swap (M : TetrahedralGluing (Fin n × Bool)) (u : Fin n × Bool)
    {a b : Fin 4} (hab : a ≠ b) (c : Ioo (0 : ℝ) 1) :
    M.edgeVector ⟨(u, a, b), hab⟩ (edgePoint b a (c : ℝ) c.2.1.le c.2.2.le) =
      -M.edgeVector ⟨(u, a, b), hab⟩ (edgePoint a b (c : ℝ) c.2.1.le c.2.2.le) := by
  let o : OrientedEdge (Fin n × Bool) := ⟨(u, a, b), hab⟩
  show M.edgeVector o _ = -M.edgeVector o _
  rw [M.edgeVector_of_mem_edge o (coord_sum _) (fun i hia hib => ?_),
    M.edgeVector_of_mem_edge o (coord_sum _) (edgePoint_mem a b _ c.2.1.le c.2.2.le)]
  · funext k
    rcases k with _ | k <;>
      simp [o, edgePoint_apply_left, edgePoint_apply_right, hab, hab.symm]
  · exact edgePoint_mem b a _ c.2.1.le c.2.2.le i hib hia

/-- An edge class of the mirror double of a 3-manifold with boundary that has an edge in the first
copy is not its own reverse. -/
theorem reverseClass_ne_mirrorDouble [ChartedSpace (EuclideanHalfSpace 3) G.space]
    (o₀ : OrientedEdge (Fin n × Bool)) (ho₀ : o₀.1.1.2 = false) :
    (mirrorDouble G).reverseClass ((mirrorDouble G).edgeClass o₀) ≠
      (mirrorDouble G).edgeClass o₀ := by
  classical
  intro hrev
  have := t2Space_space G
  obtain ⟨⟨⟨t, s⟩, a, b⟩, hab⟩ := o₀
  obtain rfl : s = false := ho₀
  replace hab : a ≠ b := hab
  let M := mirrorDouble G
  let o₀ : OrientedEdge (Fin n × Bool) := ⟨((t, false), a, b), hab⟩
  set C := M.edgeClass o₀
  let ι : G.space → M.space := mirrorInclusion G false
  have hι : Function.Injective ι :=
    Function.LeftInverse.injective (foldMap_mirrorInclusion G false)
  let lift : (Σ _ : Fin n, stdSimplex ℝ (Fin 4)) → Σ _ : Fin n × Bool, stdSimplex ℝ (Fin 4) :=
    fun p => ⟨(p.1, false), p.2⟩
  -- the field of squares on the double
  let W : Set M.space := {z | Quot.lift (fun p => ∃ o, M.IsReading C p o)
    (fun p q hpq => propext (exists_isReading_iff_of_glued M C hpq)) z}
  let Q : M.space → CoverIndex (Fin n × Bool) → CoverIndex (Fin n × Bool) → ℝ :=
    Quot.lift (M.signedSquare C) fun _ _ hpq => signedSquare_eq_of_glued M C hpq
  have hR : ∀ o, IsOpen {p | M.IsReading C (lift p) o} := isOpen_isReading G C
  have hWopen : IsOpen (ι ⁻¹' W) := by
    refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
    exact ((ext fun p => (mem_iUnion (s := fun o => {p | M.IsReading C (lift p) o})).symm :
      (fun p => (Quot.mk G.Glued p : G.space)) ⁻¹' (ι ⁻¹' W) =
        ⋃ o, {p | M.IsReading C (lift p) o}) ▸ isOpen_iUnion hR)
  -- the midpoint and the vectors of the points near it
  let mid : stdSimplex ℝ (Fin 4) := edgePoint a b (1 / 2) (by norm_num) (by norm_num)
  let m : G.space := Quot.mk G.Glued ⟨t, mid⟩
  have hmid : M.IsReading C ⟨(t, false), mid⟩ o₀ := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [mid, o₀, edgePoint_apply_left hab]; norm_num
    · simp only [mid, o₀, edgePoint_apply_right hab]; norm_num
  have hroot : ∀ z ∈ ι ⁻¹' W, z ≠ m →
      ∃ v : CoverIndex (Fin n × Bool) → ℝ, v ≠ 0 ∧ ∀ k l, Q (ι z) k l = v k * v l :=
    fun z => Quot.inductionOn z fun p hp hpm => by
    obtain ⟨o, ho⟩ : ∃ o, M.IsReading C (lift p) o := hp
    refine ⟨_, M.edgeVector_ne_zero o (coord_sum p.2) fun hhalf => hpm (hι ?_),
      ho.signedSquare_eq⟩
    obtain ⟨ht, hoC, -, -⟩ := ho
    calc Quot.mk M.Glued (lift p)
        = Quot.mk M.Glued ⟨o.1.1, edgePoint o.1.2.1 o.1.2.2 (1 / 2) (by norm_num)
            (by norm_num)⟩ := by
          rw [ht]
          refine congrArg (fun y => Quot.mk M.Glued
            (⟨(p.1, false), y⟩ : Σ _ : Fin n × Bool, stdSimplex ℝ (Fin 4))) ?_
          exact eq_edgePoint_half o.2 p.2 hhalf.1 hhalf.2
      _ = M.classPoint (M.edgeClass o) ⟨1 / 2, by norm_num, by norm_num⟩ := rfl
      _ = ι m := by rw [hoC]; rfl
  obtain ⟨N, hN, hmN, hNW, hsc, hlpc⟩ :=
    exists_puncturedNeighbourhood hWopen (show m ∈ ι ⁻¹' W from ⟨o₀, hmid⟩)
  have hQcont : ∀ k l, Continuous fun z : ↥(N \ {m}) => Q (ι z) k l := fun k l => by
    have hq : @IsQuotientMap _ G.space _ _ (Quot.mk G.Glued) := isQuotientMap_quot_mk
    rw [(hq.restrictPreimage_isOpen
      (hN.sdiff isClosed_singleton)).continuous_iff, continuous_iff_continuousAt]
    rintro ⟨p, hp⟩
    obtain ⟨o, ho⟩ : ∃ o, M.IsReading C (lift p) o := hNW hp.1
    have hv : Continuous fun p : Σ _ : Fin n, stdSimplex ℝ (Fin 4) =>
        M.edgeVector o (p.2 : Fin 4 → ℝ) :=
      (M.continuous_edgeVector o).comp
        (continuous_sigma fun _ => continuous_subtype_val)
    refine ((((continuous_apply k).comp hv).mul ((continuous_apply l).comp hv)).comp
      continuous_subtype_val).continuousAt.congr ?_
    filter_upwards [((hR o).preimage continuous_subtype_val).mem_nhds ho] with q hq
    exact (hq.signedSquare_eq k l).symm
  obtain ⟨dev, hdevcont, hdev⟩ :=
    exists_continuous_root hQcont fun z => hroot z (hNW z.2.1) z.2.2
  have hA : IsOpen {y : stdSimplex ℝ (Fin 4) |
      Quot.mk G.Glued ⟨t, y⟩ ∈ N ∧ M.IsReading C ⟨(t, false), y⟩ o₀} :=
    (hN.preimage (continuous_quot_mk.comp (continuous_sigmaMk
      (σ := fun _ : Fin n => stdSimplex ℝ (Fin 4)) (i := t)))).inter
      ((hR o₀).preimage continuous_sigmaMk)
  obtain ⟨x, s₀, hxcont, hx, hx0, hx1⟩ := exists_halfCircle hab hA ⟨hmN, hmid⟩
  let h : unitInterval → CoverIndex (Fin n × Bool) → ℝ := fun s => M.edgeVector o₀ (x s)
  have hh : ∀ s, h s ≠ 0 := fun s => M.edgeVector_ne_zero o₀ (coord_sum (x s)) (hx s).2
  have hQs : ∀ s k l, Q (ι (Quot.mk G.Glued ⟨t, x s⟩)) k l = h s k * h s l := fun s =>
    (hx s).1.2.signedSquare_eq
  have hQm : ∀ k, Q (ι m) k k = 0 := fun k => by
    change M.signedSquare C _ k k = 0
    rw [hmid.signedSquare_eq, M.edgeVector_of_mem_edge o₀ (coord_sum mid)
      (edgePoint_mem a b (1 / 2 : ℝ) (by norm_num) (by norm_num))]
    rcases k with _ | k <;>
      simp [o₀, mid, edgePoint_apply_left hab, edgePoint_apply_right hab]
    norm_num
  let γ : unitInterval → ↥(N \ {m}) := fun s =>
    ⟨Quot.mk G.Glued ⟨t, x s⟩, (hx s).1.1, fun e => hh s (funext fun k => mul_self_eq_zero.1
      ((hQs s k k).symm.trans ((congrArg (fun z => Q (ι z) k k) e).trans (hQm k))))⟩
  have hγ : Continuous γ :=
    ((continuous_quot_mk (r := G.Glued)).comp ((continuous_sigmaMk
      (σ := fun _ : Fin n => stdSimplex ℝ (Fin 4)) (i := t)).comp hxcont)).subtype_mk _
  have hhcont : Continuous h :=
    (M.continuous_edgeVector o₀).comp (continuous_subtype_val.comp hxcont)
  have hpm : ∀ s, dev (γ s) = h s ∨ dev (γ s) = -h s := fun s =>
    eq_or_eq_neg_of_mul_eq fun k l => (hdev (γ s) k l).symm.trans (hQs s k l)
  -- its ends are one point with opposite vectors
  have hγ01 : γ 0 = γ 1 := by
    refine Subtype.ext (hι ?_)
    calc Quot.mk M.Glued ⟨(t, false), x 0⟩ = M.classPoint C s₀ := by rw [hx0]; rfl
      _ = M.classPoint (M.reverseClass C) s₀ := by rw [show M.reverseClass C = C from hrev]
      _ = Quot.mk M.Glued ⟨(t, false), x 1⟩ := by rw [hx1]; rfl
  have h01 : h 1 = -h 0 := by
    simp only [h, hx0, hx1]
    exact edgeVector_edgePoint_swap M (t, false) hab s₀
  exact false_of_signs (hdevcont.comp hγ) hhcont hh hpm (congrArg dev hγ01) h01

/-- The mirror double of tetrahedra that glue to a 3-manifold with boundary reverses no edge. -/
theorem hasNoReversedEdge_mirrorDouble [ChartedSpace (EuclideanHalfSpace 3) G.space] :
    (mirrorDouble G).HasNoReversedEdge := fun t i j hij h =>
  reverseClass_ne_mirrorDouble G ⟨((t.1, false), i, j), hij⟩ rfl <|
    Subtype.ext (endPair_eq_of_eqvGen (eqvGen_of_endPair_eq h) false).symm

end NormalSurfaces
