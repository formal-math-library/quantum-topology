/-
Curves of the torus that cross transversally in one point.
-/
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Surface.CrossOnce

/-!
# Curves of the torus crossing once

Let two simple closed curves of the torus `Circle × Circle` cross transversally in exactly one
point, in the topological sense of `Surface.CrossOnce`.  Then neither is null-homotopic: the
disc bounded by the one would contain exactly one of the two ends of the other at the crossing.
If the first curve is `Circle × {1}`, the second one winds exactly once around the second
factor.  No smoothness is assumed.

## Main results

* `Torus.not_nullhomotopic_of_crossOnce`: such curves are essential.
* `Torus.loopClass_one_eq_one_or_neg_one_of_crossOnce`: the winding number.
-/

open Set Filter Topology
open Surface (CrossOnce)

noncomputable section

namespace Torus

/-- A curve through the crossing, without the crossing: a connected set off the other curve. -/
private theorem exists_isPreconnected_of_crossOnce {X : Type*} [TopologicalSpace X] {a : Set X}
    {δ : C(Circle, X)} (hδ : Function.Injective δ) {φ : ℝ × ℝ → X} (hφ : IsOpenEmbedding φ)
    (hab : a ∩ range δ = {φ (0, 0)}) (hb : φ ⁻¹' range δ = {p | p.1 = 0}) :
    ∃ P : Set X, IsPreconnected P ∧ P ⊆ aᶜ ∧ ∀ s : ℝ, s ≠ 0 → φ (0, s) ∈ P := by
  obtain ⟨ζ₀, hζ₀⟩ : φ (0, 0) ∈ range δ := (hab.ge rfl).2
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective ζ₀
  refine ⟨(fun t => δ (Circle.exp t)) '' Ioo t₀ (t₀ + 2 * Real.pi),
    isPreconnected_Ioo.image _ (by fun_prop : Continuous fun t => δ (Circle.exp t)).continuousOn,
    ?_, fun s hs => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ hta
    have h1 : δ (Circle.exp t) = δ (Circle.exp t₀) := by
      rw [hζ₀]
      exact hab.le ⟨hta, mem_range_self _⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hδ h1)
    have h2 : (0 : ℝ) < m := by nlinarith [ht.1, Real.two_pi_pos]
    have h3 : (m : ℝ) < 1 := by nlinarith [ht.2, Real.two_pi_pos]
    have h2' : (0 : ℤ) < m := by exact_mod_cast h2
    have h3' : m < (1 : ℤ) := by exact_mod_cast h3
    omega
  · obtain ⟨ζ, hζ⟩ : φ (0, s) ∈ range δ := hb.ge (show ((0, s) : ℝ × ℝ).1 = 0 from rfl)
    obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
    have h2π := Real.two_pi_pos
    refine ⟨toIcoMod h2π t₀ t, ?_, ?_⟩
    · have h := toIcoMod_mem_Ico h2π t₀ t
      refine ⟨h.1.lt_of_ne fun h0 => hs ?_, h.2⟩
      have h1 : Circle.exp t = Circle.exp t₀ := by
        refine Circle.exp_eq_exp.2 ⟨toIcoDiv h2π t₀ t, ?_⟩
        have := self_sub_toIcoMod h2π t₀ t
        rw [zsmul_eq_mul, ← h0] at this
        linarith
      exact (Prod.ext_iff.1 (hφ.injective (hζ.symm.trans (h1 ▸ hζ₀)))).2
    · show δ (Circle.exp (toIcoMod h2π t₀ t)) = _
      rw [← hζ]
      congr 1
      refine Circle.exp_eq_exp.2 ⟨-toIcoDiv h2π t₀ t, ?_⟩
      have := self_sub_toIcoMod h2π t₀ t
      rw [zsmul_eq_mul] at this
      push_cast
      linarith

/-- A simple closed curve of the torus which crosses another one once is not null-homotopic. -/
theorem not_nullhomotopic_of_crossOnce {γ δ : C(Circle, Circle × Circle)}
    (hγ : Function.Injective γ) (hδ : Function.Injective δ)
    (h : CrossOnce (range γ) (range δ)) : ¬ γ.Nullhomotopic := by
  intro hnull
  obtain ⟨φ, hφ, hab, ha, hb⟩ := h
  obtain ⟨γ', hγ'c, hγ'i, hpγ, hinj⟩ :=
    Jordan.exists_lift_injOn_cell_torus γ.continuous hγ hnull
  set p : ℂ → Circle × Circle := fun w => (Circle.exp w.re, Circle.exp w.im)
  have hp : IsLocalHomeomorph p :=
    IsLocalHomeomorph.comp (g := Prod.map Circle.exp Circle.exp)
      (fun q => by
        obtain ⟨e₁, h₁, h₁'⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph q.1
        obtain ⟨e₂, h₂, h₂'⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph q.2
        exact ⟨e₁.prod e₂, ⟨h₁, h₂⟩,
          funext fun x => Prod.ext (congrFun h₁' x.1) (congrFun h₂' x.2)⟩)
      Complex.equivRealProdCLM.toHomeomorph.isLocalHomeomorph
  set J := range γ'
  have hJ : range γ = p '' J := by
    rw [← range_comp]
    exact congrArg range (funext fun ζ => (hpγ ζ).symm)
  have hJc : IsCompact J := isCompact_range hγ'c
  have hcell : IsCompact (Jordan.cell J) := by
    have hout : Jordan.cell J = (Jordan.outside J)ᶜ := by
      have h1 := Jordan.inside_union_outside J
      ext w
      constructor
      · rintro (hw | hw) hw'
        exacts [(Jordan.disjoint_inside_outside J).le_bot ⟨hw, hw'⟩,
          (Jordan.disjoint_outside J).le_bot ⟨hw', hw⟩]
      · intro hw
        by_cases hwJ : w ∈ J
        exacts [.inr hwJ, .inl ((h1.ge hwJ).resolve_right hw)]
    refine Metric.isCompact_of_isClosed_isBounded ?_ ((Jordan.isBounded_inside hJc).union
      hJc.isBounded)
    rw [hout]
    exact (Jordan.isOpen_outside hJc.isClosed).isClosed_compl
  -- the inside and the outside of the disc downstairs
  set U := p '' Jordan.inside J
  set O := (p '' Jordan.cell J)ᶜ
  have hU : IsOpen U := hp.isOpenMap _ (Jordan.isOpen_inside hJc.isClosed)
  have hO : IsOpen O := (hcell.image hp.continuous).isClosed.isOpen_compl
  have hUO : Disjoint U O := disjoint_left.2 fun x ⟨w, hw, hwx⟩ hx => hx ⟨w, .inl hw, hwx⟩
  have hcov : (range γ)ᶜ ⊆ U ∪ O := fun x hx => by
    by_cases hxc : x ∈ p '' Jordan.cell J
    · obtain ⟨w, hw | hw, rfl⟩ := hxc
      exacts [.inl ⟨w, hw, rfl⟩, absurd (hJ.ge ⟨w, hw, rfl⟩) hx]
    · exact .inr hxc
  have hγU : ∀ x ∈ range γ, x ∉ U := by
    rintro x hx ⟨w, hw, rfl⟩
    obtain ⟨v, hv, hvw⟩ := hJ.le hx
    rw [hinj (.inr hv) (.inl hw) hvw] at hv
    exact (Jordan.disjoint_inside J).le_bot ⟨hw, hv⟩
  have hγO : ∀ x ∈ range γ, x ∉ O := fun x hx hxO => by
    obtain ⟨v, hv, hvx⟩ := hJ.le hx
    exact hxO ⟨v, .inr hv, hvx⟩
  -- the crossing lies on the boundary of both
  obtain ⟨j, hj, hjx⟩ : φ (0, 0) ∈ p '' J := hJ ▸ (hab.ge rfl).1
  have hN : IsOpen (range φ) := hφ.isOpen_range
  have hNU : (range φ ∩ U).Nonempty := by
    have hj' : j ∈ closure (Jordan.inside J) :=
      frontier_subset_closure ((Jordan.frontier_inside_range hγ'c hγ'i).ge hj)
    obtain ⟨w, hwN, hw⟩ := mem_closure_iff.1 hj' _ (hN.preimage hp.continuous)
      (show p j ∈ range φ from hjx ▸ mem_range_self _)
    exact ⟨p w, hwN, w, hw, rfl⟩
  have hNO : (range φ ∩ O).Nonempty := by
    obtain ⟨e, hje, he⟩ := hp j
    have hC : IsCompact (p '' (Jordan.cell J \ e.source)) :=
      (hcell.diff e.open_source).image hp.continuous
    have hjC : p j ∉ p '' (Jordan.cell J \ e.source) := fun ⟨c, hc, hcj⟩ =>
      hc.2 ((hinj hc.1 (.inr hj) hcj).symm ▸ hje)
    have hj' : j ∈ closure (Jordan.outside J) :=
      frontier_subset_closure ((Jordan.frontier_outside_range hγ'c hγ'i).ge hj)
    obtain ⟨w, ⟨⟨hwN, hwC⟩, hwe⟩, hw⟩ := mem_closure_iff.1 hj' _
      (((hN.sdiff hC.isClosed).preimage hp.continuous).inter e.open_source)
      ⟨⟨hjx ▸ mem_range_self _, hjC⟩, hje⟩
    refine ⟨p w, hwN, fun ⟨c, hc, hcw⟩ => ?_⟩
    have hce : c ∈ e.source := by_contra fun hce => hwC ⟨c, ⟨hc, hce⟩, hcw⟩
    rw [he] at hcw
    rw [e.injOn hce hwe hcw] at hc
    rcases hc with hc | hc
    exacts [(Jordan.disjoint_inside_outside J).le_bot ⟨hc, hw⟩,
      (Jordan.disjoint_outside J).le_bot ⟨hw, hc⟩]
  -- the two sides of the curve lie in different ones
  set P : Set (Circle × Circle) := φ '' {q | 0 < q.2}
  set M : Set (Circle × Circle) := φ '' {q | q.2 < 0}
  have hPc : IsPreconnected P :=
    ((convex_halfSpace_gt (IsLinearMap.mk (f := fun q : ℝ × ℝ => q.2) (by simp) (by simp))
      0).isPreconnected).image _ hφ.continuous.continuousOn
  have hMc : IsPreconnected M :=
    ((convex_halfSpace_lt (IsLinearMap.mk (f := fun q : ℝ × ℝ => q.2) (by simp) (by simp))
      0).isPreconnected).image _ hφ.continuous.continuousOn
  have hoff : ∀ q : ℝ × ℝ, q.2 ≠ 0 → φ q ∈ U ∪ O := fun q hq =>
    hcov fun hmem => hq (ha.le hmem)
  have hPUO := hPc.subset_or_subset hU hO hUO
    (show P ⊆ U ∪ O by rintro _ ⟨q, hq, rfl⟩; exact hoff q (ne_of_gt hq))
  have hMUO := hMc.subset_or_subset hU hO hUO
    (show M ⊆ U ∪ O by rintro _ ⟨q, hq, rfl⟩; exact hoff q (ne_of_lt hq))
  have hsame : ∀ V W, Disjoint V W → (∀ x ∈ range γ, x ∉ W) → (range φ ∩ W).Nonempty →
      P ⊆ V → M ⊆ V → False := by
    rintro V W hVW hγW ⟨_, ⟨q, rfl⟩, hqW⟩ hP hM
    rcases lt_trichotomy q.2 0 with hq | hq | hq
    exacts [hVW.le_bot ⟨hM ⟨q, hq, rfl⟩, hqW⟩, hγW _ (ha.ge hq) hqW,
      hVW.le_bot ⟨hP ⟨q, hq, rfl⟩, hqW⟩]
  -- the other curve joins them
  obtain ⟨Q, hQc, hQ, hQmem⟩ := exists_isPreconnected_of_crossOnce hδ hφ hab hb
  have h₁ : φ (0, 1) ∈ Q := hQmem 1 one_ne_zero
  have h₂ : φ (0, -1) ∈ Q := hQmem (-1) (by norm_num)
  have h₁' : φ (0, 1) ∈ P := ⟨(0, 1), show (0 : ℝ) < 1 by norm_num, rfl⟩
  have h₂' : φ (0, -1) ∈ M := ⟨(0, -1), show (-1 : ℝ) < 0 by norm_num, rfl⟩
  rcases hPUO with hP | hP <;> rcases hMUO with hM | hM
  · exact hsame U O hUO hγO hNO hP hM
  · rcases hQc.subset_or_subset hU hO hUO (hQ.trans hcov) with h' | h'
    exacts [hUO.le_bot ⟨h' h₂, hM h₂'⟩, hUO.le_bot ⟨hP h₁', h' h₁⟩]
  · rcases hQc.subset_or_subset hU hO hUO (hQ.trans hcov) with h' | h'
    exacts [hUO.le_bot ⟨h' h₁, hP h₁'⟩, hUO.le_bot ⟨hM h₂', h' h₂⟩]
  · exact hsame O U hUO.symm hγU hNU hP hM

/-- A function on a preconnected set without zeros has one sign. -/
private theorem mul_pos_of_ne_zero {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {f : X → ℝ} (hf : ContinuousOn f s) (h0 : ∀ x ∈ s, f x ≠ 0) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) : 0 < f x * f y := by
  rcases lt_or_gt_of_ne (h0 x hx) with h | h <;> rcases lt_or_gt_of_ne (h0 y hy) with h' | h'
  · exact mul_pos_of_neg_of_neg h h'
  · obtain ⟨z, hz, hz'⟩ := hs.intermediate_value hx hy hf ⟨h.le, h'.le⟩
    exact absurd hz' (h0 z hz)
  · obtain ⟨z, hz, hz'⟩ := hs.intermediate_value hy hx hf ⟨h'.le, h.le⟩
    exact absurd hz' (h0 z hz)
  · exact mul_pos h h'

/-- In a chart in which `Circle × {1}` is the horizontal axis the height of the second coordinate
changes sign across the axis. -/
private theorem exists_lift_snd_mul_neg {φ : ℝ × ℝ → Circle × Circle} (hφ : IsOpenEmbedding φ)
    (ha : ∀ q, (φ q).2 = 1 ↔ q.2 = 0) :
    ∃ ψ : C(ℝ × ℝ, ℝ), ψ (0, 0) = 0 ∧ (∀ q, Circle.exp (ψ q) = (φ q).2) ∧
      ψ (0, 1) * ψ (0, -1) < 0 := by
  obtain ⟨ψ, ⟨hψ0, hψ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun q => (φ q).2, continuous_snd.comp hφ.continuous⟩ ((0, 0) : ℝ × ℝ) (0 : ℝ)
    (by simpa using ((ha (0, 0)).2 rfl).symm)
  have hψ' : ∀ q, Circle.exp (ψ q) = (φ q).2 := fun q => congrFun hψ q
  refine ⟨ψ, hψ0, hψ', ?_⟩
  have h2π := Real.two_pi_pos
  -- on the axis
  have haxis : ∀ q : ℝ × ℝ, q.2 = 0 → ψ q = 0 := fun q hq => by
    obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := ℝ) (F := fun s => ψ (s, 0))
      (G := fun _ => (0 : ℝ)) (by fun_prop) continuous_const fun s => by
        rw [hψ', Circle.exp_zero]
        exact (ha (s, 0)).2 rfl
    have h1 := hm q.1
    have h0 := hm 0
    rw [show ((0 : ℝ), (0 : ℝ)) = ((0, 0) : ℝ × ℝ) from rfl, hψ0] at h0
    rw [show (q.1, (0 : ℝ)) = q from Prod.ext rfl hq.symm] at h1
    linarith
  have hoff : ∀ q : ℝ × ℝ, q.2 ≠ 0 → ψ q ≠ 0 := fun q hq h0 =>
    hq ((ha q).1 (by rw [← hψ', h0, Circle.exp_zero]))
  have hsign : ∀ {s : Set (ℝ × ℝ)}, Convex ℝ s → (∀ q ∈ s, q.2 ≠ 0) → ∀ {x y}, x ∈ s → y ∈ s →
      0 < ψ x * ψ y := fun hs h0 _ _ hx hy =>
    mul_pos_of_ne_zero hs.isPreconnected ψ.continuous.continuousOn (fun q hq => hoff q (h0 q hq))
      hx hy
  have hP := @hsign {q | 0 < q.2}
    (convex_halfSpace_gt (IsLinearMap.mk (f := fun q : ℝ × ℝ => q.2) (by simp) (by simp)) 0)
    fun q hq => ne_of_gt hq
  have hM := @hsign {q | q.2 < 0}
    (convex_halfSpace_lt (IsLinearMap.mk (f := fun q : ℝ × ℝ => q.2) (by simp) (by simp)) 0)
    fun q hq => ne_of_lt hq
  refine (lt_or_gt_of_ne (mul_ne_zero (hoff (0, 1) one_ne_zero)
    (hoff (0, -1) (by norm_num)))).resolve_right fun hpos => ?_
  -- otherwise the chart would not be open at the origin
  have hc : ∀ q, 0 ≤ ψ (0, 1) * ψ q := fun q => by
    rcases lt_trichotomy q.2 0 with hq | hq | hq
    · have h := hM (show ((0, -1) : ℝ × ℝ).2 < 0 by norm_num) hq
      nlinarith [mul_pos hpos h, sq_nonneg (ψ (0, -1)), mul_self_pos.2 (hoff (0, -1) (by norm_num))]
    · rw [haxis q hq, mul_zero]
    · exact (hP (show 0 < ((0, 1) : ℝ × ℝ).2 by norm_num) hq).le
  have hopen : IsOpen (φ '' {q | |ψ q| < Real.pi}) :=
    hφ.isOpenMap _ (isOpen_lt ψ.continuous.abs continuous_const)
  let g : ℝ → Circle × Circle := fun ε =>
    ((φ (0, 0)).1, Circle.exp (-(ε * ψ (0, 1))))
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 = φ (0, 0) := Prod.ext rfl (by simpa [g] using ((ha (0, 0)).2 rfl).symm)
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), g ε ∈ φ '' {q | |ψ q| < Real.pi} ∧
      |ε * ψ (0, 1)| < Real.pi :=
    (hg.continuousAt.eventually_mem (hopen.mem_nhds
      (hg0 ▸ ⟨(0, 0), by simp [hψ0, Real.pi_pos], rfl⟩))).and
      ((continuous_id.mul continuous_const).abs.continuousAt.eventually_lt continuousAt_const
        (by simp [Real.pi_pos]))
  obtain ⟨ε, ⟨⟨q, hq, hqg⟩, hεs⟩, hε⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hexp : Circle.exp (ψ q) = Circle.exp (-(ε * ψ (0, 1))) :=
    (hψ' q).trans (congrArg Prod.snd hqg)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
  have hm0 : m = 0 := by
    have h1 := abs_lt.1 (show |ψ q| < Real.pi from hq)
    have h2 := abs_lt.1 hεs
    have h3 : (m : ℝ) < 1 := by nlinarith [h1.2, h2.2]
    have h4 : (-1 : ℝ) < m := by nlinarith [h1.1, h2.1]
    have h3' : m < (1 : ℤ) := by exact_mod_cast h3
    have h4' : (-1 : ℤ) < m := by exact_mod_cast h4
    omega
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
  have h1 := hc q
  rw [hm] at h1
  nlinarith [mul_pos (show (0 : ℝ) < ε from hε) (mul_self_pos.2 (hoff (0, 1) one_ne_zero))]

/-- A simple closed curve which crosses `Circle × {1}` once winds once around the second
factor. -/
theorem loopClass_one_eq_one_or_neg_one_of_crossOnce {δ : C(Circle, Circle × Circle)}
    (hδ : Function.Injective δ) (h : CrossOnce (range loopFst) (range δ)) :
    loopClass δ 1 = 1 ∨ loopClass δ 1 = -1 := by
  obtain ⟨φ, hφ, hab, ha, hb⟩ := h
  have hmem : ∀ x : Circle × Circle, x ∈ range loopFst ↔ x.2 = 1 := fun x =>
    ⟨fun ⟨z, hz⟩ => hz ▸ rfl, fun hx => ⟨x.1, Prod.ext rfl hx.symm⟩⟩
  obtain ⟨ψ, hψ0, hψ, hψs⟩ := exists_lift_snd_mul_neg hφ fun q =>
    (hmem _).symm.trans (Set.ext_iff.1 ha q)
  obtain ⟨ζ₀, hζ₀⟩ : φ (0, 0) ∈ range δ := (hab.ge rfl).2
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective ζ₀
  obtain ⟨θ, ⟨hθ0, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun t => (δ (Circle.exp t)).2, by fun_prop⟩ t₀ (0 : ℝ)
    (by
      simp only [Circle.exp_zero, ContinuousMap.coe_mk]
      exact ((hmem _).1 (hab.ge hζ₀).1).symm)
  have hθ' : ∀ t, Circle.exp (θ t) = (δ (Circle.exp t)).2 := fun t => congrFun hθ t
  set k := loopClass δ 1
  have hper : ∀ (t : ℝ) (m : ℤ), θ (t + m * (2 * Real.pi)) = θ t + m * (k * (2 * Real.pi)) :=
    fun t m => by
      rw [Circle.lift_add_int_mul (f := ContinuousMap.snd.comp δ) θ.continuous hθ' t m]
      show θ t + _ = θ t + _
      rw [show k = Circle.degree (ContinuousMap.snd.comp δ) from loopClass_one δ]
      ring
  have havoid : ∀ t, ∀ n : ℤ, θ t = n * (2 * Real.pi) → ∃ j : ℤ, t = t₀ + j * (2 * Real.pi) :=
    fun t n hn => by
      refine Circle.exp_eq_exp.1 (hδ (hζ₀.symm ▸ hab.le ⟨(hmem _).2 ?_, mem_range_self _⟩))
      rw [← hθ', hn, Circle.exp_int_mul_two_pi]
  have h2π := Real.two_pi_pos
  have hIoo : ∀ t ∈ Ioo t₀ (t₀ + 2 * Real.pi), ∀ n : ℤ, θ t ≠ n * (2 * Real.pi) :=
    fun t ht n hn => by
      obtain ⟨j, rfl⟩ := havoid t n hn
      have h1 : (0 : ℝ) < j := by nlinarith [ht.1]
      have h2 : (j : ℝ) < 1 := by nlinarith [ht.2]
      have h1' : (0 : ℤ) < j := by exact_mod_cast h1
      have h2' : j < (1 : ℤ) := by exact_mod_cast h2
      omega
  have hend : θ (t₀ + 2 * Real.pi) = k * (2 * Real.pi) := by
    simpa [hθ0] using hper t₀ 1
  have hcont := θ.continuous.continuousOn (s := Icc t₀ (t₀ + 2 * Real.pi))
  by_contra! hne
  rcases (show 2 ≤ k ∨ k = 0 ∨ k ≤ -2 by omega) with hk | hk | hk
  · have h' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨t, ht, htv⟩ := intermediate_value_Ioo (by linarith) hcont
      (show 2 * Real.pi ∈ Ioo (θ t₀) (θ (t₀ + 2 * Real.pi)) by
        rw [hθ0, hend]; exact ⟨h2π, by nlinarith⟩)
    exact hIoo t ht 1 (by simpa using htv)
  · -- the winding number zero would make the crossing a touching
    let δ' : Circle → Circle × Circle := δ
    have hδe : IsEmbedding δ' := (δ.continuous.isClosedEmbedding hδ).isEmbedding
    choose σ hσ using fun s : ℝ => show φ (0, s) ∈ range δ from
      hb.ge (show ((0, s) : ℝ × ℝ).1 = 0 from rfl)
    have hσc : Continuous σ := hδe.continuous_iff.2
      ((hφ.continuous.comp (by fun_prop : Continuous fun s : ℝ => ((0 : ℝ), s))).congr
        fun s => (hσ s).symm)
    obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      ⟨σ, hσc⟩ (0 : ℝ) t₀ (hδ (hζ₀.trans (hσ 0).symm))
    have hL' : ∀ s, Circle.exp (L s) = σ s := fun s => congrFun hL s
    have hθL : ∀ s, θ (L s) = ψ (0, s) := by
      refine congrFun (Circle.eq_of_exp_eq (by fun_prop) (by fun_prop) (fun s => ?_) (a := 0) ?_)
      · rw [hθ', hψ, hL', hσ]
      · rw [hL0, hθ0, hψ0]
    have hsgn : ∀ u w : ℝ, u ∈ Ioo t₀ (t₀ + 2 * Real.pi) → w ∈ Ioo t₀ (t₀ + 2 * Real.pi) →
        0 < θ u * θ w := fun u w hu hw =>
      mul_pos_of_ne_zero isPreconnected_Ioo θ.continuous.continuousOn
        (fun t ht h0 => hIoo t ht 0 (by simpa using h0)) hu hw
    have hred : ∀ s : ℝ, s ≠ 0 → ∃ u ∈ Ioo t₀ (t₀ + 2 * Real.pi), θ u = ψ (0, s) := by
      intro s hs
      have hmod := toIcoMod_mem_Ico h2π t₀ (L s)
      have hself := self_sub_toIcoMod h2π t₀ (L s)
      rw [zsmul_eq_mul] at hself
      refine ⟨toIcoMod h2π t₀ (L s), ⟨hmod.1.lt_of_ne fun h0 => hs ?_, hmod.2⟩, ?_⟩
      · have h1 : σ s = Circle.exp t₀ := by
          rw [← hL']
          refine Circle.exp_eq_exp.2 ⟨toIcoDiv h2π t₀ (L s), ?_⟩
          linarith
        exact (Prod.ext_iff.1 (hφ.injective (((hσ s).symm.trans (h1 ▸ hζ₀))))).2
      · rw [← hθL, show L s = toIcoMod h2π t₀ (L s) + (toIcoDiv h2π t₀ (L s)) * (2 * Real.pi) by
          linarith, hper, hk]
        simp
    obtain ⟨u, hu, hu'⟩ := hred 1 one_ne_zero
    obtain ⟨w, hw, hw'⟩ := hred (-1) (by norm_num)
    have := hsgn u w hu hw
    rw [hu', hw'] at this
    linarith
  · have h' : (k : ℝ) ≤ -2 := by exact_mod_cast hk
    obtain ⟨t, ht, htv⟩ := intermediate_value_Ioo' (by linarith) hcont
      (show -(2 * Real.pi) ∈ Ioo (θ (t₀ + 2 * Real.pi)) (θ t₀) by
        rw [hθ0, hend]; exact ⟨by nlinarith, neg_lt_zero.2 h2π⟩)
    exact hIoo t ht (-1) (by simpa using htv)

end Torus

end
