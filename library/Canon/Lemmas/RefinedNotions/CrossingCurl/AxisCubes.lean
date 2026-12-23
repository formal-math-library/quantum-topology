/-
Cubes round the strands of a tangle in a thickened surface.
-/
import Canon.Lemmas.BareCurves.AxisCube
import Canon.Lemmas.FurtherTheory.CrossingCurl.StripTangle
import Canon.Lemmas.RefinedNotions.CrossingCurl.Moves

/-!
# Cubes round the strands of a tangle

Near a point that is no end a tangle in a thickened surface is the axis of an oriented cube. So the
complement of the tangle is connected if the surface is.

## Main results

* `RefinedNotions.CrossingCurl.exists_axisChart`: a cube that shows a straight strand.
* `RefinedNotions.CrossingCurl.isPreconnected_sdiff_curveSet`: **the complement of a tangle is
  connected**.
-/

noncomputable section

namespace RefinedNotions.CrossingCurl

open Function Homfly Set Skein BareCurves
open FurtherTheory.CrossingCurl (normal normal_ne_smul)
open Homfly.Writhe (axisStrand)
open scoped ContDiff Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F Qin Qout : Set ℂ} {L : FramedCurves}

/-! ### A strand near a point -/

/-- Near a point of one of the curves, run over a compact set of parameters, there is only a short
piece of this curve. -/
theorem exists_nhds_subset_framedPointsOn {γ f : ℝ → R3} (hγ : Continuous γ) {D : Set ℝ}
    (hD : IsCompact D) {t₀ : ℝ} (hinj : ∀ t ∈ D, γ t = γ t₀ → t = t₀) {K : Set R3}
    (hK : IsClosed K) (hp : γ t₀ ∉ K)
    (hpts : ∀ q ∈ L.points, q.1 ∉ K → q ∈ framedPointsOn γ f D) {η : ℝ} (hη : 0 < η) :
    ∃ W ∈ 𝓝 (γ t₀), L.points ∩ Prod.fst ⁻¹' W ⊆ framedPointsOn γ f (Ioo (t₀ - η) (t₀ + η)) := by
  have hC : IsClosed (γ '' (D \ Ioo (t₀ - η) (t₀ + η))) :=
    ((hD.diff isOpen_Ioo).image hγ).isClosed
  refine ⟨(K ∪ γ '' (D \ Ioo (t₀ - η) (t₀ + η)))ᶜ, (hK.union hC).isOpen_compl.mem_nhds ?_, ?_⟩
  · rintro (h | ⟨t, ht, e⟩)
    · exact hp h
    · obtain rfl := hinj t ht.1 e
      exact ht.2 ⟨by linarith, by linarith⟩
  · rintro q ⟨hq, hqW⟩
    obtain ⟨t, ht, a, e, b, ha, he, rfl⟩ := hpts q hq fun h => hqW (Or.inl h)
    exact ⟨t, not_not.1 fun h => hqW (Or.inr ⟨t, ⟨ht, h⟩, rfl⟩), a, e, b, ha, he, rfl⟩

/-- The framed points of a closed curve are those over one turn. -/
theorem framedPointsOn_univ_subset {c ν : ℝ → R3} (hc : Periodic c 1) (hν : Periodic ν 1)
    (t₀ : ℝ) : framedPointsOn c ν univ ⊆ framedPointsOn c ν (Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) := by
  rintro _ ⟨t, -, a, e, b, ha, he, rfl⟩
  have h1 := abs_le.1 (abs_sub_round (t - t₀))
  have hc' : ∀ s, c (s - round (t - t₀)) = c s := fun s => by
    simpa using hc.sub_int_mul_eq (round (t - t₀)) (x := s)
  have hν' : ν (t - round (t - t₀)) = ν t := by
    simpa using hν.sub_int_mul_eq (round (t - t₀)) (x := t)
  have hd : deriv c (t - round (t - t₀)) = deriv c t := by
    rw [← deriv_comp_sub_const, funext hc']
  exact ⟨t - round (t - t₀), ⟨by linarith, by linarith⟩, a, e, b, ha, he, by rw [hc', hν', hd]⟩

/-- Near a point that is no end a tangle is one framed curve. -/
theorem exists_strand (hL : IsSurfaceTangle F Qin Qout L)
    (hQ : Disjoint (Qin ∪ Qout) (interior F)) {p : R3} (hp : p ∈ curveSet L)
    (hpF : p ∈ thickening F) : ∃ κ f : ℝ → R3, ContDiff ℝ ∞ κ ∧ ContDiff ℝ ∞ f ∧ κ 0 = p ∧
      LinearIndependent ℝ ![deriv κ 0, f 0] ∧
      (∃ η > 0, framedPointsOn κ f (Ioo (-η) η) ⊆ L.points) ∧
      ∀ η > 0, ∃ W ∈ 𝓝 p, L.points ∩ Prod.fst ⁻¹' W ⊆ framedPointsOn κ f (Ioo (-η) η) := by
  -- it is enough to treat a curve with any parameter at the point
  suffices h : ∃ (γ f : ℝ → R3) (t₀ : ℝ), ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ f ∧ γ t₀ = p ∧
      (deriv γ t₀ ≠ 0 ∧ ∀ a : ℝ, f t₀ ≠ a • deriv γ t₀) ∧
      (∃ η > 0, framedPointsOn γ f (Ioo (t₀ - η) (t₀ + η)) ⊆ L.points) ∧
      ∀ η > 0, ∃ W ∈ 𝓝 p,
        L.points ∩ Prod.fst ⁻¹' W ⊆ framedPointsOn γ f (Ioo (t₀ - η) (t₀ + η)) by
    obtain ⟨γ, f, t₀, h1, h2, h3, h4, ⟨η, hη, h5⟩, h6⟩ := h
    have hs : ContDiff ℝ ∞ fun t : ℝ => t₀ + t := contDiff_const.add contDiff_id
    have key : ∀ η : ℝ, framedPointsOn (fun t => γ (t₀ + t)) (fun t => f (t₀ + t)) (Ioo (-η) η) =
        framedPointsOn γ f (Ioo (t₀ - η) (t₀ + η)) := fun η => by
      ext q
      constructor
      · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
        exact ⟨t₀ + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, a, e, b, ha, he, by
          rw [deriv_comp_const_add]⟩
      · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
        exact ⟨t - t₀, ⟨by linarith [ht.1], by linarith [ht.2]⟩, a, e, b, ha, he, by
          simp only [deriv_comp_const_add, add_sub_cancel]⟩
    refine ⟨fun t => γ (t₀ + t), fun t => f (t₀ + t), h1.comp hs, h2.comp hs, by simpa using h3, ?_,
      ⟨η, hη, (key η).subset.trans h5⟩, fun η hη => ?_⟩
    · rw [deriv_comp_const_add, add_zero]
      exact (LinearIndependent.pair_iff' h4.1).2 fun a e => h4.2 a (by simpa using e.symm)
    · obtain ⟨W, hW, h7⟩ := h6 η hη
      exact ⟨W, hW, h7.trans (key η).superset⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hL
  have hend : ∀ w ∈ Qin ∪ Qout, onPlane w ∉ thickening F := fun w hw h =>
    disjoint_left.1 hQ hw (by simpa [thickening, shadow, onPlane] using h)
  have harc : ∀ i, IsClosed ((L.2.2.1 i).1 '' Icc 0 1) := fun i =>
    (isCompact_Icc.image (h1 i).1.continuous).isClosed
  have hcirc : ∀ j, IsClosed (range (L.2.2.2 j).1) := fun j =>
    (isCompact_range_of_periodic (h2 j).1.continuous (h2 j).2.2.1).isClosed
  rw [curveSet_eq] at hp
  rcases hp with hp | hp
  · obtain ⟨i, t₀, ht₀, rfl⟩ := mem_iUnion.1 hp
    have ht0 : t₀ ≠ 0 := fun h => by
      obtain ⟨w, hw, e⟩ := h8.subset (mem_range_self i)
      exact hend w (Or.inl hw) (by rw [e, ← h]; exact hpF)
    have ht1 : t₀ ≠ 1 := fun h => by
      obtain ⟨w, hw, e⟩ := h9.subset (mem_range_self i)
      exact hend w (Or.inr hw) (by rw [e, ← h]; exact hpF)
    have hlt0 := ht₀.1.lt_of_ne' ht0
    have hlt1 := ht₀.2.lt_of_ne ht1
    refine ⟨(L.2.2.1 i).1, (L.2.2.1 i).2, t₀, (h1 i).1, (h1 i).2.1, rfl, (h1 i).2.2 t₀ ht₀,
      ⟨min t₀ (1 - t₀), lt_min hlt0 (by linarith), ?_⟩, fun η hη =>
      exists_nhds_subset_framedPointsOn (h1 i).1.continuous isCompact_Icc
        (fun t ht e => (h3 i i t ht t₀ ht₀ e).2)
        ((isClosed_iUnion_of_finite fun i' : {i' // i' ≠ i} => harc i').union
          (isClosed_iUnion_of_finite hcirc)) ?_ (fun q hq hqK => ?_) hη⟩
    · rintro _ ⟨t, ht, a, e, b, ha, he, rfl⟩
      refine Or.inl (mem_iUnion.2 ⟨i, t, ⟨?_, ?_⟩, a, e, b, ha, he, rfl⟩)
      · linarith [ht.1, min_le_left t₀ (1 - t₀)]
      · linarith [ht.2, min_le_right t₀ (1 - t₀)]
    · rintro (h | h)
      · obtain ⟨⟨i', hi'⟩, t, ht, e⟩ := mem_iUnion.1 h
        exact hi' (h3 i' i t ht t₀ ht₀ e).1
      · obtain ⟨j, t, e⟩ := mem_iUnion.1 h
        exact h5 i j t₀ ht₀ t e.symm
    · rcases hq with hq | hq <;> obtain ⟨i', t, ht, a, e, b, ha, he, rfl⟩ := mem_iUnion.1 hq
      · by_cases hi : i' = i
        · subst hi
          exact ⟨t, ht, a, e, b, ha, he, rfl⟩
        · exact (hqK (Or.inl (mem_iUnion.2 ⟨⟨i', hi⟩, t, ht, rfl⟩))).elim
      · exact (hqK (Or.inr (mem_iUnion.2 ⟨i', t, rfl⟩))).elim
  · obtain ⟨j, t₀, rfl⟩ := mem_iUnion.1 hp
    have hfr : ∀ t, (L.2.2.2 j).1 (Int.fract t) = (L.2.2.2 j).1 t := fun t => by
      simpa using (h2 j).2.2.1.sub_int_mul_eq ⌊t⌋ (x := t)
    refine ⟨(L.2.2.2 j).1, (L.2.2.2 j).2, t₀, (h2 j).1, (h2 j).2.1, rfl, (h2 j).2.2.2.2 t₀,
      ⟨1, one_pos, ?_⟩, fun η hη =>
      exists_nhds_subset_framedPointsOn (h2 j).1.continuous
        (D := Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) isCompact_Icc (fun t ht e => ?_)
        ((isClosed_iUnion_of_finite harc).union
          (isClosed_iUnion_of_finite fun j' : {j' // j' ≠ j} => hcirc j')) ?_ (fun q hq hqK => ?_)
        hη⟩
    · rintro _ ⟨t, -, a, e, b, ha, he, rfl⟩
      exact Or.inr (mem_iUnion.2 ⟨j, t, mem_univ _, a, e, b, ha, he, rfl⟩)
    · rw [← hfr t, ← hfr t₀] at e
      have h11 := (h4 j j _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ _
        ⟨Int.fract_nonneg t₀, Int.fract_lt_one t₀⟩ e).2
      obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h11
      have h12 : (-1 : ℝ) < k := by linarith [ht.1]
      have h13 : (k : ℝ) < 1 := by linarith [ht.2]
      norm_cast at h12 h13
      obtain rfl : k = 0 := by omega
      simpa [sub_eq_zero] using hk
    · rintro (h | h)
      · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 h
        exact h5 i j t ht t₀ e
      · obtain ⟨⟨j', hj'⟩, t, e⟩ := mem_iUnion.1 h
        rw [← hfr t₀] at e
        have e' : (L.2.2.2 j').1 (Int.fract t) = (L.2.2.2 j').1 t := by
          simpa using (h2 j').2.2.1.sub_int_mul_eq ⌊t⌋ (x := t)
        exact hj' (h4 j' j _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ _
          ⟨Int.fract_nonneg t₀, Int.fract_lt_one t₀⟩ (e'.trans e)).1
    · rcases hq with hq | hq
      · obtain ⟨i, t, ht, a, e, b, ha, he, rfl⟩ := mem_iUnion.1 hq
        exact (hqK (Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩))).elim
      · obtain ⟨j', hj'⟩ := mem_iUnion.1 hq
        by_cases hj : j' = j
        · subst hj
          exact framedPointsOn_univ_subset (h2 j').2.2.1 (h2 j').2.2.2.1 t₀ hj'
        · obtain ⟨t, -, a, e, b, -, -, rfl⟩ := hj'
          exact (hqK (Or.inr (mem_iUnion.2 ⟨⟨j', hj⟩, t, rfl⟩))).elim

/-! ### The cube -/

/-- The straight strand in terms of the first axis. -/
theorem twistedStrand_zero :
    twistedStrand 0 = framedPointsOn axisStrand (fun _ => vertical) univ := by
  have h1 : (fun t : ℝ => (!₂[t, 0, 0] : R3)) = axisStrand :=
    funext fun t => AxisStrands.toLp_eq_vec t 0 0
  have h2 : twistFrame 0 = fun _ => vertical := funext fun t => by simp [twistFrame, vertical]
  rw [twistedStrand, h1, h2]

/-- **A cube round a strand**: near a point that is no end a tangle is the axis of an oriented
cube. -/
theorem exists_axisChart (hL : IsSurfaceTangle F Qin Qout L)
    (hQ : Disjoint (Qin ∪ Qout) (interior F)) {p : R3} (hp : p ∈ curveSet L)
    (hpF : p ∈ thickening F) {W : Set R3} (hW : W ∈ 𝓝 p) :
    ∃ ψ, IsChartIn (thickening F ∩ W) ψ ∧ ψ 0 = p ∧ ShowsPicture ψ (twistedStrand 0) L := by
  obtain ⟨κ, f, hκ, hf, rfl, hind, ⟨η₀, hη₀, hsub⟩, hnear⟩ := exists_strand hL hQ hp hpF
  let m : R3 := normal (f 0) (deriv κ 0)
  have hm : m ≠ 0 := fun h => normal_ne_smul (a := f 0) (b := deriv κ 0) (fun τ σ e =>
    (LinearIndependent.pair_iff.1 hind σ τ (by rw [add_comm]; exact e)).symm) 0 (by
      rw [zero_smul]; exact h)
  have hΘ := contDiff_curveTube hκ (contDiff_const (c := m)) hf
  have hz : axisStrand 0 = 0 := by
    ext k; fin_cases k <;> simp [axisStrand]
  have hax : ∀ s, curveTube κ (fun _ => m) f (axisStrand s) = κ s := fun s => by
    simp [curveTube, axisStrand]
  have h0 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (curveTube κ (fun _ => m) f) 0 := by
    have e : (fun k : Fin 3 => fderiv ℝ (curveTube κ (fun _ => m) f) 0
        (EuclideanSpace.single k (1 : ℝ))) = ![deriv κ 0, m, f 0] := by
      funext k
      rw [← hz, fderiv_curveTube (hκ.differentiable (by simp)) (differentiable_const m)
        (hf.differentiable (by simp))]
      fin_cases k <;> simp
    have hpos : 0 < m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 := by
      rw [← Fin.sum_univ_three fun k => m k ^ 2, ← EuclideanSpace.real_norm_sq_eq]
      exact pow_pos (norm_pos_iff.2 hm) 2
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, e, Module.Basis.det_apply]
    refine hpos.trans_eq ?_
    simp [Matrix.det_fin_three, Module.Basis.toMatrix_apply, m, normal]
    ring
  have hinj : Injective (fderiv ℝ (curveTube κ (fun _ => m) f) 0) := by
    rw [← mfderiv_eq_fderiv]
    exact injective_mfderiv_of_preservesAt h0
  obtain ⟨V, hV, hVi⟩ := NormalBand.exists_nhds_injOn_of_hasStrictFDerivAt
    (hΘ.contDiffAt.hasStrictFDerivAt (by simp)) hinj
  have hcont : Continuous axisStrand :=
    (Knot.BallCurve.contDiff_vec contDiff_id contDiff_const contDiff_const).continuous
  obtain ⟨η₁, hη₁, hηV⟩ := Metric.mem_nhds_iff.1
    (hcont.continuousAt.preimage_mem_nhds (show V ∈ 𝓝 (axisStrand 0) by rwa [hz]))
  obtain ⟨W', hW', hW'L⟩ := hnear (min η₀ η₁) (lt_min hη₀ hη₁)
  obtain ⟨l₀, hl₀, hl⟩ := exists_isChartIn_of_preservesAt hΘ h0
    (U := (thickening F ∩ W) ∩ W') (by
      rw [← hz, hax]
      exact Filter.inter_mem (Filter.inter_mem ((isOpen_thickening F).mem_nhds hpF) hW) hW') hV hVi
  obtain ⟨l, hl', hll, hlη⟩ : ∃ l > 0, l ≤ l₀ ∧ 3 * l < min η₀ η₁ :=
    ⟨min l₀ (min η₀ η₁ / 4), by positivity, min_le_left _ _, by
      have h1 := min_le_right l₀ (min η₀ η₁ / 4)
      have h2 : 0 < min η₀ η₁ := lt_min hη₀ hη₁
      linarith⟩
  obtain ⟨hψ, hψV⟩ := hl l hl' hll
  have hψ0 : ∀ x ∈ Icc (-3 : ℝ) 3,
      curveTube κ (fun _ => m) f (l • ballCompress 1 (axisStrand x)) = κ (l * x) := fun x hx =>
    axisChart_axisStrand hx
  have hd : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ v, fderiv ℝ
      (fun v => curveTube κ (fun _ => m) f (l • ballCompress 1 v)) (axisStrand x) v =
        l • (v 0 • deriv κ (l * x) + v 1 • m + v 2 • f (l * x)) := fun x hx v =>
    fderiv_axisChart hκ contDiff_const hf hx v
  have hd1 : ∀ x ∈ Icc (-3 : ℝ) 3, fderiv ℝ
      (fun v => curveTube κ (fun _ => m) f (l • ballCompress 1 v)) (axisStrand x)
        (deriv axisStrand x) = l • deriv κ (l * x) := fun x hx => by
    rw [hd x hx]
    simp [Writhe.deriv_axisStrand]
  have hd2 : ∀ x ∈ Icc (-3 : ℝ) 3, fderiv ℝ
      (fun v => curveTube κ (fun _ => m) f (l • ballCompress 1 v)) (axisStrand x) vertical =
        l • f (l * x) := fun x hx => by
    rw [hd x hx]
    simp [vertical]
  refine ⟨_, ⟨hψ.1, hψ.2.trans inter_subset_left⟩, ?_, ?_⟩
  · have h1 := hψ0 0 (by norm_num)
    rwa [hz, mul_zero] at h1
  · rw [twistedStrand_zero]
    refine Subset.antisymm ?_ ?_
    · rintro q ⟨hq, v, hv, hvq⟩
      obtain ⟨t, ht, a, e, b, ha, he, rfl⟩ := hW'L ⟨hq, (hψ.2 ⟨v, hv, hvq⟩).2⟩
      have h1 : l • ballCompress 1 v = axisStrand t := hVi (hψV v)
        (hηV (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
                 exact ⟨by linarith [ht.1, min_le_right η₀ η₁], by
                   linarith [ht.2, min_le_right η₀ η₁]⟩)) (hvq.trans (hax t).symm)
      rw [ballCompress_of_mem_standardBall one_pos hv] at h1
      have h2 : v = axisStrand (t / l) := by
        ext k
        have := congrArg (fun p : R3 => p k) h1
        fin_cases k <;> simp [axisStrand, hl'.ne'] at this ⊢
        · rw [eq_div_iff hl'.ne', mul_comm]; exact this
        · exact this
        · exact this
      have h3 : t / l ∈ Icc (-3 : ℝ) 3 := (Writhe.axisStrand_mem_iff _).1 (h2 ▸ hv)
      have h4 : l * (t / l) = t := mul_div_cancel₀ t hl'.ne'
      refine ⟨(axisStrand (t / l), (a / l) • deriv axisStrand (t / l),
        (e / l) • vertical + (b / l) • deriv axisStrand (t / l)),
        ⟨⟨t / l, mem_univ _, _, _, _, div_pos ha hl', div_pos he hl', rfl⟩, h2 ▸ hv⟩, ?_⟩
      refine Prod.ext ((hψ0 _ h3).trans (by rw [h4])) (Prod.ext ?_ ?_)
      · simp only [map_smul, hd1 _ h3, smul_smul, div_mul_cancel₀ _ hl'.ne', h4]
      · simp only [map_add, map_smul, hd1 _ h3, hd2 _ h3, smul_smul, div_mul_cancel₀ _ hl'.ne', h4]
    · rintro _ ⟨_, ⟨⟨x, -, a, e, b, ha, he, rfl⟩, hx⟩, rfl⟩
      have h3 := (Writhe.axisStrand_mem_iff x).1 hx
      refine ⟨hsub ⟨l * x, ⟨?_, ?_⟩, a * l, e * l, b * l, mul_pos ha hl', mul_pos he hl', ?_⟩,
        mem_image_of_mem _ hx⟩
      · nlinarith [h3.1, min_le_left η₀ η₁]
      · nlinarith [h3.2, min_le_left η₀ η₁]
      · refine Prod.ext (hψ0 x h3) (Prod.ext ?_ ?_)
        · simp only [map_smul, hd1 _ h3, smul_smul]
        · simp only [map_add, map_smul, hd1 _ h3, hd2 _ h3, smul_smul]

/-- The tangle fills the axis of the cube. -/
theorem mem_curveSet_iff_of_showsPicture {ψ : R3 → R3} (hψ : InjOn ψ standardBall)
    (h : ShowsPicture ψ (twistedStrand 0) L) {x : R3} (hx : x ∈ standardBall) :
    ψ x ∈ curveSet L ↔ x 1 = 0 ∧ x 2 = 0 := by
  rw [twistedStrand_zero] at h
  constructor
  · rintro ⟨q, hq, e⟩
    have h1 : q ∈ L.points ∩ Prod.fst ⁻¹' (ψ '' standardBall) := ⟨hq, x, hx, e.symm⟩
    rw [show L.points ∩ _ = _ from h] at h1
    obtain ⟨_, ⟨⟨t, -, a, b, c, -, -, rfl⟩, ht⟩, rfl⟩ := h1
    obtain rfl : axisStrand t = x := hψ ht hx e
    simp [axisStrand]
  · rintro ⟨h1, h2⟩
    have h3 : x = axisStrand (x 0) := by
      ext k; fin_cases k <;> simp [axisStrand, h1, h2]
    have h4 : (axisStrand (x 0), (1 : ℝ) • deriv axisStrand (x 0),
        (1 : ℝ) • vertical + (0 : ℝ) • deriv axisStrand (x 0)) ∈
          framedPointsOn axisStrand (fun _ => vertical) univ ∩ Prod.fst ⁻¹' standardBall :=
      ⟨⟨x 0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, by rw [mem_preimage, ← h3]; exact hx⟩
    have h5 := mem_image_of_mem (fun q : R3 × R3 × R3 =>
      (ψ q.1, fderiv ℝ ψ q.1 q.2.1, fderiv ℝ ψ q.1 q.2.2)) h4
    rw [← show L.points ∩ _ = _ from h] at h5
    exact ⟨_, h5.1, congrArg ψ h3.symm⟩

/-! ### The complement -/

/-- A closed set without interior points does not separate a connected set if it does not do so
locally. -/
theorem isPreconnected_sdiff {X : Type*} [TopologicalSpace X] {U c : Set X}
    (hU : IsPreconnected U) (hUo : IsOpen U)
    (h : ∀ p ∈ U ∩ c, (∃ N ∈ 𝓝 p, N ⊆ U ∧ IsPreconnected (N \ c)) ∧
      ∀ V ∈ 𝓝 p, (V \ c).Nonempty) : IsPreconnected (U \ c) := by
  intro A B hA hB hAB hneA hneB
  by_contra hcon
  have hdis : ∀ x ∈ U, x ∉ c → x ∈ A → x ∉ B := fun x hx hxc hxA hxB =>
    hcon ⟨x, ⟨hx, hxc⟩, hxA, hxB⟩
  have hcov : U ⊆ interior (A ∪ c) ∪ interior (B ∪ c) := fun p hp => by
    by_cases hpc : p ∈ c
    · obtain ⟨⟨N, hN, hNU, hNc⟩, -⟩ := h p ⟨hp, hpc⟩
      by_cases h1 : (N \ c ∩ A).Nonempty
      · by_cases h2 : (N \ c ∩ B).Nonempty
        · obtain ⟨x, hx, hxA, hxB⟩ := hNc A B hA hB (fun x hx => hAB ⟨hNU hx.1, hx.2⟩) h1 h2
          exact absurd hxB (hdis x (hNU hx.1) hx.2 hxA)
        · refine Or.inl (mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hN fun x hx => ?_))
          by_cases hxc : x ∈ c
          · exact Or.inr hxc
          · exact Or.inl ((hAB ⟨hNU hx, hxc⟩).resolve_right fun h3 => h2 ⟨x, ⟨hx, hxc⟩, h3⟩)
      · refine Or.inr (mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hN fun x hx => ?_))
        by_cases hxc : x ∈ c
        · exact Or.inr hxc
        · exact Or.inl ((hAB ⟨hNU hx, hxc⟩).resolve_left fun h3 => h1 ⟨x, ⟨hx, hxc⟩, h3⟩)
    · exact (hAB ⟨hp, hpc⟩).imp (fun h1 => interior_maximal subset_union_left hA h1)
        fun h1 => interior_maximal subset_union_left hB h1
  obtain ⟨p, hp, hpA, hpB⟩ := hU _ _ isOpen_interior isOpen_interior hcov
    (hneA.mono fun x hx => ⟨hx.1.1, interior_maximal subset_union_left hA hx.2⟩)
    (hneB.mono fun x hx => ⟨hx.1.1, interior_maximal subset_union_left hB hx.2⟩)
  have hV := (hUo.inter (isOpen_interior.inter isOpen_interior)).mem_nhds
    (show p ∈ U ∩ (interior (A ∪ c) ∩ interior (B ∪ c)) from ⟨hp, hpA, hpB⟩)
  obtain ⟨x, ⟨hxU, hxA, hxB⟩, hxc⟩ :
      ((U ∩ (interior (A ∪ c) ∩ interior (B ∪ c))) \ c).Nonempty := by
    by_cases hpc : p ∈ c
    · exact (h p ⟨hp, hpc⟩).2 _ hV
    · exact ⟨p, mem_of_mem_nhds hV, hpc⟩
  exact hdis x hxU hxc ((interior_subset hxA).resolve_right hxc)
    ((interior_subset hxB).resolve_right hxc)

/-- The part of the cube round its axis, without the axis, is connected. -/
theorem isPreconnected_punctured : IsPreconnected
    {x : R3 | |x 0| < 3 ∧ 0 < x 1 ^ 2 + x 2 ^ 2 ∧ x 1 ^ 2 + x 2 ^ 2 < 9} := by
  have h : {x : R3 | |x 0| < 3 ∧ 0 < x 1 ^ 2 + x 2 ^ 2 ∧ x 1 ^ 2 + x 2 ^ 2 < 9} =
      (fun q : ℝ × ℝ × ℝ => Knot.BallCurve.vec q.1 (q.2.1 * Real.cos q.2.2)
        (q.2.1 * Real.sin q.2.2)) '' (Ioo (-3) 3 ×ˢ Ioo 0 3 ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨h0, h1, h2⟩
      have h3 : ‖(⟨x 1, x 2⟩ : ℂ)‖ ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      refine ⟨(x 0, ‖(⟨x 1, x 2⟩ : ℂ)‖, (⟨x 1, x 2⟩ : ℂ).arg), ⟨abs_lt.1 h0, ⟨?_, ?_⟩, trivial⟩, ?_⟩
      · nlinarith [norm_nonneg (⟨x 1, x 2⟩ : ℂ)]
      · nlinarith [norm_nonneg (⟨x 1, x 2⟩ : ℂ)]
      · ext k
        fin_cases k <;> simp
    · rintro ⟨⟨t, r, θ⟩, ⟨h0, h1, -⟩, rfl⟩
      have h2 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
      simp only [mem_ofPred_eq, Knot.BallCurve.vec_apply_zero, Knot.BallCurve.vec_apply_one,
        Knot.BallCurve.vec_apply_two, h2]
      exact ⟨abs_lt.2 h0, pow_pos h1.1 2, by nlinarith [h1.1, h1.2]⟩
  rw [h]
  refine (isPreconnected_Ioo.prod (isPreconnected_Ioo.prod isPreconnected_univ)).image _
    (Continuous.continuousOn ?_)
  simp only [Knot.BallCurve.vec]
  fun_prop

/-- **The complement of a tangle is connected** if the surface is. -/
theorem isPreconnected_sdiff_curveSet (hL : IsSurfaceTangle F Qin Qout L)
    (hQ : Disjoint (Qin ∪ Qout) (interior F)) (hF : IsPreconnected (thickening F)) :
    IsPreconnected (thickening F \ curveSet L) := by
  refine isPreconnected_sdiff hF (isOpen_thickening F) fun p hp => ?_
  obtain ⟨ψ, hψ, rfl, hs⟩ := exists_axisChart hL hQ hp.2 hp.1 Filter.univ_mem
  obtain ⟨J, hJ⟩ := SkeinStructure.BandBridge.exists_isCubeChart hψ.1
  have hz : (0 : R3) ∈ standardBall := fun k => by simp
  have htr := fun {x} hx => mem_curveSet_iff_of_showsPicture hJ.injOn hs (x := x) hx
  have hJc := hJ.contDiff_inv.continuous
  constructor
  · let N : Set R3 := {q | |J q 0| < 3 ∧ J q 1 ^ 2 + J q 2 ^ 2 < 9}
    have hNb : ∀ x : R3, |x 0| < 3 → x 1 ^ 2 + x 2 ^ 2 < 9 → x ∈ standardBall := fun x h0 h1 k => by
      fin_cases k
      · exact h0.le
      · exact abs_le_of_sq_le_sq (show x 1 ^ 2 ≤ 3 ^ 2 by nlinarith [sq_nonneg (x 2)]) (by norm_num)
      · exact abs_le_of_sq_le_sq (show x 2 ^ 2 ≤ 3 ^ 2 by nlinarith [sq_nonneg (x 1)]) (by norm_num)
    have hJk : ∀ k, Continuous fun q => J q k := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hJc
    have hN : IsOpen N := (isOpen_lt (hJk 0).abs continuous_const).inter
      (isOpen_lt (((hJk 1).pow 2).add ((hJk 2).pow 2)) continuous_const)
    refine ⟨N, hN.mem_nhds ?_, fun q hq => ?_, ?_⟩
    · simp [N, hJ.left_inv 0 hz]
    · exact (hψ.2 ((hJ.mem_iff q).1 (hNb _ hq.1 hq.2))).1
    · have e : N \ curveSet L =
          ψ '' {x : R3 | |x 0| < 3 ∧ 0 < x 1 ^ 2 + x 2 ^ 2 ∧ x 1 ^ 2 + x 2 ^ 2 < 9} := by
        ext q
        constructor
        · rintro ⟨⟨h0, h1⟩, h2⟩
          obtain ⟨x, hx, rfl⟩ := (hJ.mem_iff q).1 (hNb _ h0 h1)
          rw [hJ.left_inv x hx] at h0 h1
          refine ⟨x, ⟨h0, ?_, h1⟩, rfl⟩
          by_contra h3
          refine h2 ((htr hx).2 ⟨?_, ?_⟩) <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
        · rintro ⟨x, ⟨h0, h1, h2⟩, rfl⟩
          have hx := hNb x h0 h2
          refine ⟨?_, fun h3 => ?_⟩
          · simp only [N, mem_ofPred_eq, hJ.left_inv x hx]
            exact ⟨h0, h2⟩
          · obtain ⟨h4, h5⟩ := (htr hx).1 h3
            simp [h4, h5] at h1
      rw [e]
      exact isPreconnected_punctured.image _ hJ.contDiff.continuous.continuousOn
  · intro V hV
    have h1 : Filter.Tendsto (fun ε : ℝ => ψ (Knot.BallCurve.vec 0 ε 0)) (𝓝[≠] 0) (𝓝 (ψ 0)) := by
      have h2 : Continuous fun ε : ℝ => ψ (Knot.BallCurve.vec 0 ε 0) :=
        hJ.contDiff.continuous.comp
          (Knot.BallCurve.contDiff_vec contDiff_const contDiff_id contDiff_const).continuous
      have h3 := h2.tendsto 0
      rw [Knot.BallCurve.vec_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h4 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, |ε| < 3 :=
      nhdsWithin_le_nhds (continuous_abs.continuousAt.eventually_lt continuousAt_const (by simp))
    obtain ⟨ε, ⟨h5, h6⟩, h7⟩ := (((h1.eventually hV).and h4).and self_mem_nhdsWithin).exists
    refine ⟨_, h5, fun h8 => h7 ?_⟩
    have h9 : Knot.BallCurve.vec 0 ε 0 ∈ standardBall := fun k => by
      fin_cases k <;> simp [h6.le]
    simpa using ((htr h9).1 h8).1

end RefinedNotions.CrossingCurl
