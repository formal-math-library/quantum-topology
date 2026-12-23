/-
The germs of readings at common ends.
-/
import Canon.Lemmas.Skein.SLnCounit.EndTimes

/-!
# Germs at common ends

Two readings timed by the tangents at the ends, the first of which has outside a closed set only
framed points of the second, have at every end outside the set, which is an end of the second,
the same curve in the same times.

## Main results

* `Skein.SLnCounit.Reading.IsWeb.eventually_near_legs`: near an end only its legs pass.
* `Skein.SLnCounit.Reading.exists_germ`: the common germs.
-/

open Set Filter Topology RibbonGraphB
open scoped ContDiff

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ} {N N' : Net n}

/-- Ends with one time are one end. -/
theorem endTime_injective : Function.Injective endTime := fun a b h => by
  cases a <;> cases b <;> simp [endTime] at h ⊢

/-- An end is at no time from itself. -/
theorem intoTime_endTime (b : Bool) : intoTime b (endTime b) = 0 := by
  cases b <;> simp [intoTime, endTime, outward]

/-- The directions at the ends differ by their signs. -/
theorem outward_mul_cases (a b : Bool) :
    outward a * outward b = 1 ∧ a = b ∨ outward a * outward b = -1 ∧ a ≠ b := by
  cases a <;> cases b <;> simp [outward]

namespace Reading.IsWeb

variable {γ : Reading N} (hγ : γ.IsWeb)
include hγ

/-- The point of an end at a vertex is below the level `1/2`. -/
theorem pos_level_lt {x : Fin N.edges × Bool} {v : Fin N.vertices} (hx : N.attach x = .inr v) :
    (γ.pos x).2.2 < 1 / 2 :=
  hγ.edge_below x.1 _ (endTime_mem_unit x.2) fun e i he hi => by
    rw [← endTime_injective he, show (x.1, x.2) = x from rfl, hx] at hi
    cases hi

/-- The point of an end is on the level `1/2` exactly at the end points. -/
theorem pos_level_iff (x : Fin N.edges × Bool) :
    (γ.pos x).2.2 = 1 / 2 ↔ ∃ i, N.attach x = .inl i := by
  cases hx : N.attach x with
  | inl i =>
    refine iff_of_true ?_ ⟨i, rfl⟩
    rw [← (N.attach_eq_inl x i).1 hx]
    exact hγ.end_level i
  | inr v => exact iff_of_false (hγ.pos_level_lt hx).ne fun ⟨i, hi⟩ => by cases hi

/-- Different ends with one point are at one vertex. -/
theorem exists_vertex_of_pos_eq {x y : Fin N.edges × Bool} (h : γ.pos x = γ.pos y) (hne : x ≠ y) :
    ∃ v, N.attach x = .inr v ∧ N.attach y = .inr v := by
  rcases hγ.edge_injective x.1 y.1 _ (endTime_mem_unit x.2) _ (endTime_mem_unit y.2) h with
    ⟨h1, h2⟩ | ⟨e, e', v, h1, h2, h3, h4⟩
  · exact absurd (Prod.ext h1 (endTime_injective h2)) hne
  · obtain rfl := endTime_injective h1
    obtain rfl := endTime_injective h2
    exact ⟨v, h3, h4⟩

/-- **Near the point of an end only the legs there pass**, near their ends. -/
theorem eventually_near_legs {p : ℝ × ℝ × ℝ} {y₀ : Fin N.edges × Bool} (hy : γ.pos y₀ = p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ.loop i t ≠ q) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, γ.edge j t = q →
        ∃ b, γ.pos (j, b) = p ∧ intoTime b t < ε := by
  refine (eventually_all.2 fun i => ?_).and (eventually_all.2 fun j => ?_)
  · have hc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image_of_continuousOn
      (hγ.loop_continuousOn i (Icc 0 1))
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds (show p ∉ γ.loop i '' Icc 0 1 by
      rintro ⟨t, ht, he⟩
      exact hγ.loop_edge i y₀.1 t ht _ (endTime_mem_unit y₀.2) (he.trans hy.symm))]
      with q hq t ht he
    exact hq ⟨t, ht, he⟩
  · set K : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ∀ b, γ.pos (j, b) = p → ε ≤ intoTime b t} with hK
    have hKc : IsCompact K := by
      refine isCompact_Icc.of_isClosed_subset ?_ fun t ht => ht.1
      simp only [hK, ofPred_and, ofPred_forall]
      exact isClosed_Icc.inter (isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by unfold intoTime; fun_prop))
    have hsub : K ⊆ Icc (0 : ℝ) 1 := fun t ht => ht.1
    filter_upwards [(hKc.image_of_continuousOn ((hγ.edge_continuousOn j).mono hsub)).isClosed
      |>.isOpen_compl.mem_nhds (show p ∉ γ.edge j '' K by
        rintro ⟨t, ⟨ht, hb⟩, he⟩
        rcases hγ.edge_injective j y₀.1 t ht _ (endTime_mem_unit y₀.2) (he.trans hy.symm) with
          ⟨h1, h2⟩ | ⟨a, a', v, h1, h2, h3, h4⟩
        · have := hb y₀.2 (by rw [h1]; exact hy)
          rw [h2, intoTime_endTime] at this
          linarith
        · obtain rfl := endTime_injective h2
          have := hb a ((hγ.joined (j, a) y₀ v h3 h4).1.trans hy)
          rw [h1, intoTime_endTime] at this
          linarith)] with q hq t ht he
    by_contra hne
    push Not at hne
    exact hq ⟨t, ⟨ht, hne⟩, he⟩

/-- The unit velocity near an end tends to the unit direction there. -/
theorem tendsto_unitVel (x : Fin N.edges × Bool) :
    Tendsto (fun u => ‖(-outward x.2) • γ.edgeVel x.1 (intoTime x.2 u)‖⁻¹ •
        (-outward x.2) • γ.edgeVel x.1 (intoTime x.2 u))
      (𝓝[Icc 0 1] 0) (𝓝 (γ.endDir x)) := by
  have h : Tendsto (fun u => (-outward x.2) • γ.edgeVel x.1 (intoTime x.2 u))
      (𝓝[Icc 0 1] 0) (𝓝 (γ.away x)) := by
    have hc : ContinuousWithinAt (fun u => (-outward x.2) • γ.edgeVel x.1 (intoTime x.2 u))
        (Icc 0 1) 0 :=
      (((hγ.edge_continuous x.1).comp
        (by unfold intoTime; fun_prop) fun _ => intoTime_mem_Icc x.2).const_smul (-outward x.2)) 0 ⟨le_rfl, zero_le_one⟩
    have hc' := hc.tendsto
    rwa [intoTime_zero] at hc'
  exact (h.norm.inv₀ (norm_ne_zero_iff.2 (hγ.away_ne_zero x))).smul h

end Reading.IsWeb

/-- **The common germs at an end.** -/
theorem Reading.exists_germ {γ : Reading N} {γ' : Reading N'} {B : Set (ℝ × ℝ × ℝ)}
    (hγ : γ.IsWeb) (hγ' : γ'.IsWeb) (hc : γ.IsEndTimed) (hc' : γ'.IsEndTimed) (hB : IsClosed B)
    (hsub : ∀ z ∈ γ.framedPoints, z.1 ∉ B → z ∈ γ'.framedPoints) {x : Fin N.edges × Bool}
    (hx : γ.pos x ∉ B) (hp : ∃ y, γ'.pos y = γ.pos x) :
    ∃ y, y.2 = x.2 ∧ γ'.pos y = γ.pos x ∧ γ'.away y = γ.away x ∧
      ((∃ i, N.attach x = .inl i) ↔ ∃ i', N'.attach y = .inl i') ∧
      ∀ᶠ u in 𝓝[Icc 0 1] 0, γ'.edge y.1 (intoTime y.2 u) = γ.edge x.1 (intoTime x.2 u) := by
  classical
  obtain ⟨y₀, hy₀⟩ := hp
  set p := γ.pos x with hpdef
  obtain ⟨εx, hεx, hcx⟩ := hc.coord_eq x
  let good : Fin N'.edges × Bool → Prop := fun y => y.2 = x.2 ∧ γ'.endDir y = γ.endDir x
  -- legs of other directions do not carry the germ
  have hkey : ∀ y, ∃ ε > (0 : ℝ), γ'.pos y = p →
      ∀ᶠ u in 𝓝[Icc 0 1] 0, 0 < u → ∀ u' ∈ Ico 0 ε, ∀ a : ℝ, 0 < a →
        γ'.edge y.1 (intoTime y.2 u') = γ.edge x.1 (intoTime x.2 u) →
        γ.edgeVel x.1 (intoTime x.2 u) = a • γ'.edgeVel y.1 (intoTime y.2 u') →
          good y ∧ u' = u := by
    intro y
    obtain ⟨εy, hεy, hcy⟩ := hc'.coord_eq y
    rcases outward_mul_cases x.2 y.2 with ⟨hs, hside⟩ | ⟨hs, hside⟩
    · by_cases hd : γ'.endDir y = γ.endDir x
      · refine ⟨εy, hεy, fun hyp => ?_⟩
        filter_upwards [(eventually_le_nhds hεx).filter_mono nhdsWithin_le_nhds]
          with u hu hu0 u' hu' a ha he hv
        refine ⟨⟨hside.symm, hd⟩, ?_⟩
        have h1 := hcx u ⟨hu0.le, hu⟩
        have h2 := hcy u' ⟨hu'.1, hu'.2.le⟩
        rw [he, hyp, hd] at h2
        linarith
      · have hD : 0 < dist (γ'.endDir y) (γ.endDir x) := dist_pos.2 hd
        obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
          (Metric.tendsto_nhds.1 (hγ'.tendsto_unitVel y) _ (half_pos hD)))
        refine ⟨min η 1, lt_min hη one_pos, fun hyp => ?_⟩
        filter_upwards [Metric.tendsto_nhds.1 (hγ.tendsto_unitVel x) _ (half_pos hD)]
          with u hu hu0 u' hu' a ha he hv
        have h2 := hη' (y := u') (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hu'.1]
          exact hu'.2.trans_le (min_le_left _ _))
          ⟨hu'.1, (hu'.2.trans_le (min_le_right _ _)).le⟩
        have e : (-outward x.2) • γ.edgeVel x.1 (intoTime x.2 u) =
            a • (-outward y.2) • γ'.edgeVel y.1 (intoTime y.2 u') := by
          rw [hv, hside, smul_comm]
        rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul, mul_inv, mul_right_comm,
          inv_mul_cancel₀ ha.ne', one_mul] at hu
        have := dist_triangle_left (γ'.endDir y) (γ.endDir x) (‖(-outward y.2) •
          γ'.edgeVel y.1 (intoTime y.2 u')‖⁻¹ • (-outward y.2) •
            γ'.edgeVel y.1 (intoTime y.2 u'))
        linarith
    · by_cases hd : γ'.endDir y = -γ.endDir x
      · refine ⟨εy, hεy, fun hyp => ?_⟩
        filter_upwards [(eventually_le_nhds hεx).filter_mono nhdsWithin_le_nhds]
          with u hu hu0 u' hu' a ha he hv
        have h1 := hcx u ⟨hu0.le, hu⟩
        have h2 := hcy u' ⟨hu'.1, hu'.2.le⟩
        rw [he, hyp, hd, endCoord_neg] at h2
        linarith [hu'.1]
      · have hD : 0 < dist (γ'.endDir y) (-γ.endDir x) := dist_pos.2 hd
        obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
          (Metric.tendsto_nhds.1 (hγ'.tendsto_unitVel y) _ (half_pos hD)))
        refine ⟨min η 1, lt_min hη one_pos, fun hyp => ?_⟩
        filter_upwards [Metric.tendsto_nhds.1 (hγ.tendsto_unitVel x) _ (half_pos hD)]
          with u hu hu0 u' hu' a ha he hv
        have h2 := hη' (y := u') (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hu'.1]
          exact hu'.2.trans_le (min_le_left _ _))
          ⟨hu'.1, (hu'.2.trans_le (min_le_right _ _)).le⟩
        have hneg : -outward x.2 = outward y.2 := by
          revert hside
          cases x.2 <;> cases y.2 <;> simp [outward]
        have e : (-outward x.2) • γ.edgeVel x.1 (intoTime x.2 u) =
            -(a • (-outward y.2) • γ'.edgeVel y.1 (intoTime y.2 u')) := by
          rw [hv, hneg, neg_smul, smul_neg, neg_neg, smul_comm]
        rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_neg, smul_smul, mul_inv,
          mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul, dist_eq_norm] at hu
        rw [dist_eq_norm] at h2
        set w := ‖(-outward y.2) • γ'.edgeVel y.1 (intoTime y.2 u')‖⁻¹ • (-outward y.2) •
          γ'.edgeVel y.1 (intoTime y.2 u')
        have := norm_sub_le_norm_sub_add_norm_sub (γ'.endDir y) w (-γ.endDir x)
        rw [norm_sub_rev (γ'.endDir y) w, show w - -γ.endDir x = -(-w - γ.endDir x) by abel,
          norm_neg, ← dist_eq_norm] at this
        linarith
  choose ε hε hkey using hkey
  -- every point of the germ is on a leg
  obtain ⟨ε₀, hε₀, hε₀le⟩ : ∃ ε₀ > (0 : ℝ), ∀ y, ε₀ ≤ ε y := by
    obtain ⟨z, -, hz⟩ := Finset.exists_min_image Finset.univ ε ⟨y₀, Finset.mem_univ _⟩
    exact ⟨ε z, hε z, fun y => hz y (Finset.mem_univ y)⟩
  have hkey' : ∀ᶠ u in 𝓝[Icc 0 1] 0, ∀ y, γ'.pos y = p → 0 < u → ∀ u' ∈ Ico 0 (ε y),
      ∀ a : ℝ, 0 < a → γ'.edge y.1 (intoTime y.2 u') = γ.edge x.1 (intoTime x.2 u) →
        γ.edgeVel x.1 (intoTime x.2 u) = a • γ'.edgeVel y.1 (intoTime y.2 u') →
          good y ∧ u' = u :=
    eventually_all.2 fun y => by
      by_cases h : γ'.pos y = p
      · exact (hkey y h).mono fun u hu _ => hu
      · exact Eventually.of_forall fun u h' => absurd h' h
  have hq : Tendsto (fun u => γ.edge x.1 (intoTime x.2 u)) (𝓝[Icc 0 1] 0) (𝓝 p) := by
    have hc1 : ContinuousWithinAt (fun u => γ.edge x.1 (intoTime x.2 u)) (Icc 0 1) 0 :=
      ((hγ.edge_continuousOn x.1).comp
        (by unfold intoTime; fun_prop) fun _ => intoTime_mem_Icc x.2) 0 ⟨le_rfl, zero_le_one⟩
    have hc2 := hc1.tendsto
    rwa [intoTime_zero] at hc2
  have hgood : ∀ᶠ u in 𝓝[Icc 0 1] 0, 0 < u → ∃ y, γ'.pos y = p ∧ good y ∧
      γ'.edge y.1 (intoTime y.2 u) = γ.edge x.1 (intoTime x.2 u) := by
    filter_upwards [hkey', hq.eventually (hγ'.eventually_near_legs hy₀ hε₀),
      hq.eventually (hB.isOpen_compl.mem_nhds hx), self_mem_nhdsWithin]
      with u hk ⟨hloop, hedge⟩ hout huI hu0
    have ht := intoTime_mem_Icc x.2 huI
    have hmem := hsub _ (γ.edge_mem_framedPoints x.1 ht (SameFrame.refl _ _)) hout
    rcases hmem with hmem | hmem
    · obtain ⟨i, t', ht', he, -⟩ := mem_iUnion.1 hmem
      exact absurd he.symm (hloop i t' ht')
    · obtain ⟨j, t', ht', he, a, b, c, ha, -, hv, -⟩ := mem_iUnion.1 hmem
      dsimp only at he hv
      obtain ⟨e, hpe, hlt⟩ := hedge j t' ht' he.symm
      have h0 : 0 ≤ intoTime e t' := (intoTime_mem_Icc e ht').1
      obtain ⟨hg, heq⟩ := hk (j, e) hpe hu0 (intoTime e t') ⟨h0, hlt.trans_le (hε₀le _)⟩ a ha
        (by rw [intoTime_intoTime]; exact he.symm) (by rw [intoTime_intoTime]; exact hv)
      refine ⟨(j, e), hpe, hg, ?_⟩
      show γ'.edge j (intoTime e u) = _
      rw [show intoTime e u = t' by rw [← heq, intoTime_intoTime]]
      exact he.symm
  -- one good leg
  have huniq : ∀ y y', γ'.pos y = p → good y → γ'.pos y' = p → good y' → y = y' := by
    intro y y' hy hgy hy' hgy'
    by_contra hne
    obtain ⟨v, hv, hv'⟩ := hγ'.exists_vertex_of_pos_eq (hy.trans hy'.symm) hne
    refine hγ'.generic y y' v hv hv' hne 1 0 one_pos ?_
    have e : γ'.away y' = γ'.away y := by rw [hc'.away_eq, hc'.away_eq, hgy'.2, hgy.2]
    have ho : -outward y.2 ≠ 0 := by cases y.2 <;> simp [outward]
    rw [one_smul, zero_smul, add_zero]
    simp only [Reading.away, hgy'.1.trans hgy.1.symm] at e
    exact (smul_right_injective _ ho) e
  have hne : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
  obtain ⟨u₀, hu₀, hu₀'⟩ := ((hgood.filter_mono (nhdsWithin_mono _ Ioc_subset_Icc_self)).and
    self_mem_nhdsWithin).exists (f := 𝓝[Ioc (0 : ℝ) 1] 0)
  obtain ⟨y, hy, hgy, -⟩ := hu₀ hu₀'.1
  refine ⟨y, hgy.1, hy, by rw [hc.away_eq, hc'.away_eq, hgy.2], ?_, ?_⟩
  · rw [← hγ.pos_level_iff, ← hγ'.pos_level_iff, hy]
  · filter_upwards [hgood, self_mem_nhdsWithin] with u hu huI
    rcases huI.1.eq_or_lt with rfl | hu0
    · rw [intoTime_zero, intoTime_zero]
      exact hy
    · obtain ⟨y', hy', hgy', he⟩ := hu hu0
      rwa [huniq y y' hy hgy hy' hgy']

end Skein.SLnCounit

end
