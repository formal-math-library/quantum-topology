import Canon.CategoryTheory.Tricategory.VertexSource
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Compactness.Lindelof

/-!
# Every vertex of a progressive 3d diagram has a small box

On the segment through a vertex parallel to the `x`-axis the surfaces and lines form countable
sets, and so do the lines in the horizontal plane of the vertex. The sides `x = const`, then
`y = const` of the box are placed away from these, and the box is then made flat enough.
-/

open Set Topology Filter
open scoped ContDiff unitInterval

noncomputable section

namespace CategoryTheory.Progressive3dDiagram

variable {Γ : Progressive3dDiagram}

/-- A set of isolated points of a second countable space is countable. -/
theorem countable_of_eventually_eq {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {s : Set X} (h : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, y ∈ s → y = x) : s.Countable := by
  have : DiscreteTopology s := (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx => by
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (h x hx)
    exact ⟨U, hUo, Subset.antisymm (fun y hy => hU y hy.1 hy.2)
      (singleton_subset_iff.2 ⟨hxU, hx⟩)⟩).to_subtype
  exact countable_coe_iff.1 countable_of_Lindelof_of_discrete

/-- The point at offset `v` from a vertex, clamped to the cube. -/
def offset (ν : Γ.Vertex) (v : Fin 3 → ℝ) : Fin 3 → I :=
  fun i => projIcc 0 1 zero_le_one ((ν.1 i : ℝ) + v i)

/-- The offset map is continuous. -/
theorem continuous_offset (ν : Γ.Vertex) : Continuous (offset ν) :=
  continuous_pi fun i => (continuous_projIcc (h := zero_le_one (α := ℝ))).comp
    (continuous_const.add (continuous_apply i))

/-- For every vertex there is a small box around it. -/
theorem exists_isVertexBox (ν : Γ.Vertex) : ∃ r, Γ.IsVertexBox ν r := by
  obtain ⟨R, hR, hRν, hRiso, hRadh⟩ : ∃ R : ℝ, 0 < R ∧
      (∀ i, R ≤ ν.1 i ∧ (ν.1 i : ℝ) + R ≤ 1) ∧
      (∀ μ : Γ.Vertex, μ ≠ ν → R < dist μ.1 ν.1) ∧
      ∀ j, ν.1 ∉ closure (Γ.stratum j) → ∀ q, dist q ν.1 ≤ R → q ∉ Γ.stratum j := by
    have e1 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ i, R ≤ (ν.1 i : ℝ) ∧ (ν.1 i : ℝ) + R ≤ 1 :=
      eventually_all.2 fun i => nhdsWithin_le_nhds
        ((eventually_le_nhds (Γ.vertex_mem_Ioo ν i).1).and
          (((continuous_const_add (ν.1 i : ℝ)).tendsto' 0 _ (add_zero _)).eventually
            (eventually_le_nhds (Γ.vertex_mem_Ioo ν i).2)))
    have e2 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ μ : Γ.Vertex, μ ≠ ν → R < dist μ.1 ν.1 :=
      eventually_all.2 fun μ => by
        by_cases h : μ = ν
        · exact Eventually.of_forall fun _ hne => absurd h hne
        · exact Eventually.mono (nhdsWithin_le_nhds
            (eventually_lt_nhds (dist_pos.2 fun e => h (Subtype.ext e)))) fun R hR _ => hR
    have := Γ.finite
    have e3 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ j, ν.1 ∉ closure (Γ.stratum j) →
        ∀ q, dist q ν.1 ≤ R → q ∉ Γ.stratum j :=
      eventually_all.2 fun j => by
        by_cases h : ν.1 ∈ closure (Γ.stratum j)
        · exact Eventually.of_forall fun _ hj => absurd h hj
        · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
            (isClosed_closure.isOpen_compl.mem_nhds h : ∀ᶠ q in 𝓝 ν.1, q ∉ closure (Γ.stratum j))
          exact Eventually.mono (nhdsWithin_le_nhds (eventually_lt_nhds hε)) fun R hR _ q hq hqj =>
            hball (hq.trans_lt hR) (subset_closure hqj)
    obtain ⟨R, hR0, h1, h2, h3⟩ := (eventually_mem_nhdsWithin.and (e1.and (e2.and e3))).exists
    exact ⟨R, hR0, h1, h2, h3⟩
  set P := offset ν
  have hP : Continuous P := continuous_offset ν
  have hco : ∀ v i, |v i| ≤ R → (P v i : ℝ) = ν.1 i + v i := fun v i hv => by
    obtain ⟨h1, h2⟩ := abs_le.1 hv
    obtain ⟨h3, h4⟩ := hRν i
    exact congrArg Subtype.val (projIcc_of_mem _ ⟨by linarith, by linarith⟩)
  have huniq : ∀ q : Fin 3 → I, (∀ i, |(q i : ℝ) - ν.1 i| ≤ R) → Γ.dimAt q = 0 → q = ν.1 := by
    intro q hq h0
    by_contra hne
    refine (hRiso (Γ.toVertex h0) fun e => hne (congrArg Subtype.val e)).not_ge ?_
    exact (dist_pi_le_iff hR.le).2 fun i => (Real.dist_eq _ _).trans_le (hq i)
  have hnz : ∀ v, (∀ i, |v i| ≤ R) → (∃ i, v i ≠ 0) → Γ.dimAt (P v) ≠ 0 := by
    rintro v hv ⟨i, hi⟩ h0
    have := congrFun (huniq _ (fun i => by rw [hco v i (hv i), add_sub_cancel_left]; exact hv i)
      h0) i
    have := congrArg Subtype.val this
    rw [hco v i (hv i)] at this
    exact hi (by linarith)
  -- surfaces and lines on the segment through `ν` parallel to the `x`-axis
  set A : ℕ → Set ℝ := fun j => {t | |t| ≤ R ∧ Γ.dimAt (P ![t, 0, 0]) = j}
  have hA : ∀ j, j < 3 → (A j).Countable := fun j hj => by
    refine countable_of_eventually_eq fun t ht => ?_
    obtain ⟨f, -, hdep, he⟩ := Γ.isGraphStratification.exists_graph (P ![t, 0, 0])
    rw [ht.2] at hdep he
    have hcont : Continuous fun t : ℝ => P ![t, 0, 0] :=
      hP.comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
    filter_upwards [hcont.continuousAt.eventually he] with t' he' ht'
    have h1 := he'.1 ht'.2 0 (by simp; omega)
    have h2 := he.self_of_nhds.1 ht.2 0 (by simp; omega)
    rw [hdep _ (fun l => (P ![t, 0, 0] l : ℝ)) fun i hi => ?_] at h1
    · rw [← h2, hco _ 0 ht'.1, hco _ 0 ht.1] at h1
      simpa using h1
    · obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero (i := i) (by rintro rfl; simp at hi; omega)
      show ((projIcc 0 1 zero_le_one _ : I) : ℝ) = (projIcc 0 1 zero_le_one _ : I)
      simp
  -- lines in the horizontal plane of `ν`
  have hB : {q : Fin 3 → I | Γ.dimAt q = 1 ∧ q 2 = ν.1 2}.Countable := by
    refine countable_of_eventually_eq fun q hq => ?_
    obtain ⟨f, -, hdep, he⟩ := Γ.isGraphStratification.exists_graph q
    rw [hq.1] at hdep he
    filter_upwards [he] with q' he' hq'
    funext i
    refine Subtype.ext ?_
    by_cases hi : i.val < 2
    · rw [he'.1 hq'.1 i hi, he.self_of_nhds.1 hq.1 i hi]
      refine congrFun (hdep _ _ fun l hl => ?_) i
      rw [show l = 2 from Fin.ext (by simp; omega), hq'.2, hq.2]
    · rw [show i = 2 from Fin.ext (by simp; omega), hq'.2, hq.2]
  have pick : ∀ (b : ℝ) (s : Set ℝ), 0 < b → s.Countable →
      ∃ t ∈ Ioo 0 b, t ∉ s ∧ -t ∉ s := fun b s hb hs => by
    by_contra h
    push Not at h
    refine not_le.2 hb (Cardinal.Real.Ioo_countable_iff.1 ((hs.union (hs.image Neg.neg)).mono
      fun t ht => (em (t ∈ s)).imp id fun hts => ⟨-t, h t ht hts, neg_neg t⟩))
  obtain ⟨r0, hr0, hA0, hA0'⟩ := pick R (A 1 ∪ A 2) hR
    ((hA 1 (by norm_num)).union (hA 2 (by norm_num)))
  have hside : ∀ e : ℝ, |e| = r0 → ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), Γ.dimAt (P ![e, v.1, v.2]) = 3 := by
    intro e he
    have h3 : Γ.dimAt (P ![e, 0, 0]) = 3 := by
      have := Γ.isGraphStratification.dim_le (P ![e, 0, 0])
      have h0 : Γ.dimAt (P ![e, 0, 0]) ≠ 0 := hnz _
        (fun i => by fin_cases i <;> simp [he, hr0.2.le, hR.le])
        ⟨0, by simp; intro h; simp [h] at he; linarith [hr0.1]⟩
      have : e = r0 ∨ e = -r0 := (abs_eq hr0.1.le).1 he
      have hnot : ∀ j, j ∈ ({1, 2} : Set ℕ) → Γ.dimAt (P ![e, 0, 0]) ≠ j := fun j hj hd => by
        have hm : e ∈ A 1 ∪ A 2 := by
          rcases hj with rfl | rfl
          · exact .inl ⟨he.trans_le hr0.2.le, hd⟩
          · exact .inr ⟨he.trans_le hr0.2.le, hd⟩
        rcases this with rfl | rfl
        exacts [hA0 hm, hA0' hm]
      have := hnot 1 (by simp)
      have := hnot 2 (by simp)
      omega
    have hc : Continuous fun v : ℝ × ℝ => P ![e, v.1, v.2] :=
      hP.comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
    have h0 : P ![e, (0 : ℝ × ℝ).1, (0 : ℝ × ℝ).2] ∈ {q | Γ.dimAt q ≤ 2}ᶜ := by
      simp [h3]
    filter_upwards [hc.continuousAt.eventually
      ((Γ.isGraphStratification.isClosed_skeleton 2).isOpen_compl.mem_nhds h0)] with v hv
    have : ¬ Γ.dimAt (P ![e, v.1, v.2]) ≤ 2 := hv
    have := Γ.isGraphStratification.dim_le (P ![e, v.1, v.2])
    omega
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1
    ((hside r0 (abs_of_pos hr0.1)).and (hside (-r0) (by rw [abs_neg, abs_of_pos hr0.1])))
  obtain ⟨r1, hr1, hB1, hB1'⟩ := pick (min R η) ((fun q : Fin 3 → I => (q 1 : ℝ) - ν.1 1) ''
    {q | Γ.dimAt q = 1 ∧ q 2 = ν.1 2}) (lt_min hR hη) (hB.image _)
  have hr1R := hr1.2.trans_le (min_le_left R η)
  have hflat : ∀ e : ℝ, |e| = r1 →
      ∀ᶠ z in 𝓝 (0 : ℝ), ∀ x ∈ Icc (-r0) r0, 2 ≤ Γ.dimAt (P ![x, e, z]) := by
    intro e he
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
    have hb : ∀ i, |(![x, e, 0] : Fin 3 → ℝ) i| ≤ R := fun i => by
      fin_cases i
      · simp; exact abs_le.2 ⟨by linarith [hx.1, hr0.2], by linarith [hx.2, hr0.2]⟩
      · simp [he, hr1R.le]
      · simp [hR.le]
    have h2 : 2 ≤ Γ.dimAt (P ![x, e, 0]) := by
      have h0 := hnz _ hb ⟨1, by simp; intro h; simp [h] at he; linarith [hr1.1]⟩
      have h1 : Γ.dimAt (P ![x, e, 0]) ≠ 1 := fun hd => by
        have hm : e ∈ (fun q : Fin 3 → I => (q 1 : ℝ) - ν.1 1) ''
            {q | Γ.dimAt q = 1 ∧ q 2 = ν.1 2} :=
          ⟨_, ⟨hd, Subtype.ext (by rw [hco _ 2 (hb 2)]; simp)⟩, by
            show (P ![x, e, 0] 1 : ℝ) - ν.1 1 = e
            rw [hco _ 1 (hb 1)]; simp⟩
        rcases (abs_eq hr1.1.le).1 he with rfl | rfl
        exacts [hB1 hm, hB1' hm]
      omega
    have hc : Continuous fun v : ℝ × ℝ => P ![v.2, e, v.1] :=
      hP.comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
    have hmem : P ![((0 : ℝ), x).2, e, ((0 : ℝ), x).1] ∈ {q | Γ.dimAt q ≤ 1}ᶜ :=
      fun h => by have : Γ.dimAt (P ![x, e, 0]) ≤ 1 := h; omega
    filter_upwards [hc.continuousAt.eventually
      ((Γ.isGraphStratification.isClosed_skeleton 1).isOpen_compl.mem_nhds hmem)] with v hv
    have : ¬ Γ.dimAt (P ![v.2, e, v.1]) ≤ 1 := hv
    show 2 ≤ Γ.dimAt (P ![v.2, e, v.1])
    omega
  obtain ⟨ζ, hζ, hζ'⟩ := Metric.eventually_nhds_iff.1
    ((hflat r1 (abs_of_pos hr1.1)).and (hflat (-r1) (by rw [abs_neg, abs_of_pos hr1.1])))
  obtain ⟨r2, h20, h2η, h2R, h2ζ⟩ : ∃ r2 : ℝ, 0 < r2 ∧ r2 < η ∧ r2 < R ∧ r2 < ζ :=
    ⟨min η (min R ζ) / 2, by positivity, by linarith [min_le_left η (min R ζ)],
      by linarith [min_le_right η (min R ζ), min_le_left R ζ],
      by linarith [min_le_right η (min R ζ), min_le_right R ζ]⟩
  set r : Fin 3 → ℝ := ![r0, r1, r2]
  have hrR : ∀ i, r i ≤ R := fun i => by fin_cases i <;> simp [r, hr0.2.le, hr1R.le, h2R.le]
  refine ⟨r, fun i => by fin_cases i <;> simp [r, hr0.1, hr1.1, h20],
    fun i => ⟨(hrR i).trans (hRν i).1, (add_le_add_right (hrR i) _).trans (hRν i).2⟩,
    fun q hq => huniq q fun i => (hq i).trans (hrR i), fun q hq i hi => ?_,
    fun q hq j hj => by_contra fun hν => hRadh j hν q ((dist_pi_le_iff hR.le).2 fun i =>
      (Real.dist_eq _ _).trans_le ((hq i).trans (hrR i))) hj⟩
  refine (hq i).lt_of_ne fun heq => ?_
  set x := (q 0 : ℝ) - ν.1 0
  set y := (q 1 : ℝ) - ν.1 1
  set z := (q 2 : ℝ) - ν.1 2
  have hq' : q = P ![x, y, z] := by
    funext l
    refine (projIcc_val zero_le_one (q l)).symm.trans ?_
    fin_cases l <;> simp [P, offset, x, y, z]
  have hzr : |z| ≤ r2 := hq 2
  fin_cases i
  · have hd : Γ.dimAt q = 3 := by
      have hv : dist ((y, z) : ℝ × ℝ) 0 < η := by
        rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
        exact ⟨(hq 1).trans_lt (hr1.2.trans_le (min_le_right _ _)), hzr.trans_lt h2η⟩
      rw [hq']
      rcases (abs_eq hr0.1.le).1 (show |x| = r0 from heq) with e | e <;> rw [e]
      exacts [(hη' hv).1, (hη' hv).2]
    have hi' : 0 < 3 - Γ.dimAt q := hi
    omega
  · have hd : 2 ≤ Γ.dimAt q := by
      have hv : dist z 0 < ζ := by rw [Real.dist_eq, sub_zero]; exact hzr.trans_lt h2ζ
      have hx : x ∈ Icc (-r0) r0 := abs_le.1 (hq 0)
      rw [hq']
      rcases (abs_eq hr1.1.le).1 (show |y| = r1 from heq) with e | e <;> rw [e]
      exacts [(hζ' hv).1 x hx, (hζ' hv).2 x hx]
    have hi' : 1 < 3 - Γ.dimAt q := hi
    omega
  · have hi' : 2 < 3 - Γ.dimAt q := hi
    have h := huniq q (fun l => (hq l).trans (hrR l)) (by omega)
    have heq' : |(q 2 : ℝ) - ν.1 2| = r2 := heq
    rw [h, sub_self, abs_zero] at heq'
    linarith

end CategoryTheory.Progressive3dDiagram
