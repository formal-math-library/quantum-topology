import Canon.Other.Proofs.Lemmas.Knot.Drawing.Components
import Canon.Other.Proofs.Lemmas.Knot.Framing.ShiftedShadow

/-!
# Where the parallels of a drawn link cross

For small distances the shadows of the parallels of a drawn link meet once for each crossing of
the cable, in the order along each parallel that the cable records.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.LinkDiagram

variable {D : LinkDiagram} {L : Link} (W : D.Drawing L) {j : D.Component → ℕ}

/-- The parallels of the components of a drawn link, as many as the cable has. -/
abbrev Drawing.Parallels (j : D.Component → ℕ) : Type :=
  Σ i : Fin L.numComponents, Fin (j (W.componentEquiv.symm i))

/-- The copies of a visited strand, read off from its link component. -/
lemma Drawing.strandCopies_eq (v : Fin D.numCrossings × Bool) :
    D.strandCopies j v = j (W.componentEquiv.symm (W.strand v).1) := by
  rw [strandCopies, W.componentAt_eq]

/-- The parallel on which a visit of the cable lies. -/
def Drawing.parallelOf (a : D.CableVisit j) : W.Parallels j :=
  ⟨(W.strand a.1).1, Fin.cast (W.strandCopies_eq a.1) a.2.1⟩

variable {W} in
/-- A parallel is given by its component and its number. -/
lemma Drawing.parallels_ext {p q : W.Parallels j} (h : p.1 = q.1) (hk : (p.2 : ℕ) = q.2) :
    p = q := by
  obtain ⟨i, k⟩ := p
  obtain ⟨i', k'⟩ := q
  obtain rfl : i = i' := h
  obtain rfl : k = k' := Fin.ext hk
  rfl

/-- The visit of the other strand at a crossing of the cable. -/
def cableMate (a : D.CableVisit j) : D.CableVisit j :=
  D.cableVisitEquiv j (((D.cableVisitEquiv j).symm a).1, !((D.cableVisitEquiv j).symm a).2)

/-- The visit of the diagram under a visit of the cable. -/
lemma cableVisitEquiv_apply_fst (g : D.CableCrossing j × Bool) :
    (D.cableVisitEquiv j g).1 = (g.1.1, g.2) := by
  obtain ⟨⟨c, a, b⟩, _ | _⟩ := g <;> rfl

/-- The other strand of the other strand is the strand itself. -/
lemma cableMate_cableMate (a : D.CableVisit j) : cableMate (cableMate a) = a := by
  simp [cableMate]

/-- The other strand lies over the other visit of the same crossing. -/
lemma cableMate_fst (a : D.CableVisit j) : (cableMate a).1 = (a.1.1, !a.1.2) := by
  obtain ⟨g, rfl⟩ := (D.cableVisitEquiv j).surjective a
  simp [cableMate, cableVisitEquiv_apply_fst]

/-- The signed shift of a parallel at distance `ε`: `o` places the first parallel of each
component, the further ones lying to its right. -/
def Drawing.shift (ε : ℝ) (p : W.Parallels j) (o : Fin L.numComponents → ℝ := 0) : ℝ :=
  (o p.1 - ((p.2 : ℕ) : ℝ)) * ε

/-- Parameters at which the parallels at distance `ε` of a drawn link meet as the cable records,
the first parallels placed by `o`. -/
structure Drawing.IsCableTiming (ε : ℝ) (τ : D.CableVisit j → ℝ)
    (o : Fin L.numComponents → ℝ := 0) : Prop where
  near : ∀ a, |τ a - (W.strand a.1).2| < 1 / 4
  order : ∀ a b (m : ℤ), |m| ≤ 3 → (W.strand a.1).2 + m < (W.strand b.1).2 → τ a + m < τ b
  place : ∀ a b : D.CableVisit j, a.1 = b.1 → (a.2.1 : ℕ) = b.2.1 → (a.2.2 : ℕ) < b.2.2 →
    τ a < τ b
  immersed : ∀ (p : W.Parallels j) t, deriv (L.shiftedShadow p.1 (W.shift ε p o)) t ≠ 0
  meet : ∀ a, L.shiftedShadow (W.parallelOf a).1 (W.shift ε (W.parallelOf a) o) (τ a) =
    L.shiftedShadow (W.parallelOf (cableMate a)).1 (W.shift ε (W.parallelOf (cableMate a)) o)
      (τ (cableMate a))
  all_meets : ∀ (p q : W.Parallels j) s t, L.shiftedShadow p.1 (W.shift ε p o) s =
      L.shiftedShadow q.1 (W.shift ε q o) t →
    (p = q ∧ ∃ m : ℤ, t = s + m) ∨ ∃ (a : D.CableVisit j) (m n : ℤ),
      W.parallelOf a = p ∧ W.parallelOf (cableMate a) = q ∧ s = τ a + m ∧
        t = τ (cableMate a) + n
  higher : ∀ a : D.CableVisit j, a.1.2 = true →
    L.curve (W.parallelOf (cableMate a)).1 (τ (cableMate a)) 2 <
      L.curve (W.parallelOf a).1 (τ a) 2
  positive : ∀ a : D.CableVisit j, a.1.2 = true →
    Link.planeCross (deriv (L.shiftedShadow (W.parallelOf a).1 (W.shift ε (W.parallelOf a) o)) (τ a))
      (deriv (L.shiftedShadow (W.parallelOf (cableMate a)).1
        (W.shift ε (W.parallelOf (cableMate a)) o)) (τ (cableMate a))) ≠ 0 ∧
    (D.isPositive a.1.1 = true ↔ 0 < Link.planeCross
      (deriv (L.shiftedShadow (W.parallelOf a).1 (W.shift ε (W.parallelOf a) o)) (τ a))
      (deriv (L.shiftedShadow (W.parallelOf (cableMate a)).1
        (W.shift ε (W.parallelOf (cableMate a)) o)) (τ (cableMate a))))

/-- A function that starts equal to another and slower is soon below it. -/
theorem eventually_lt_of_deriv_lt {f g : ℝ → ℝ} {f' g' : ℝ} (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' 0) (h : f 0 = g 0) (hlt : f' < g') :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε < g ε := by
  have hd : HasDerivAt (fun ε => g ε - f ε) (g' - f') 0 := hg.sub hf
  have ht := hasDerivAt_iff_tendsto_slope.1 hd
  filter_upwards [(ht.mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) => hx.ne')).eventually
    (eventually_gt_nhds (sub_pos.2 hlt)), self_mem_nhdsWithin] with ε hε (hpos : 0 < ε)
  rw [slope_def_field, h, sub_self, sub_zero, sub_zero] at hε
  have := (div_pos_iff_of_pos_right hpos).1 hε
  linarith

/-- For small distances the parallels of a drawn link meet as its cable records, at parameters as
near as desired to those of the crossings of the link. -/
theorem Drawing.eventually_exists_cableTiming_near (j : D.Component → ℕ) {η : ℝ} (hη : 0 < η)
    (o : Fin L.numComponents → ℝ := 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ τ, W.IsCableTiming (j := j) ε τ o ∧
      ∀ a, |τ a - (W.strand a.1).2| < η := by
  classical
  have hIco : ∀ x, (W.strand x).2 ∈ Ico (0 : ℝ) 1 := fun x => ((W.mem_range _).1 ⟨x, rfl⟩).1
  have hflip : ∀ x, W.strand x ≠ W.strand (x.1, !x.2) := fun x => W.injective.ne fun h => by
    simpa using congrArg Prod.snd h
  have hne : ∀ c, Link.planeCross (deriv (L.shadow (W.strand (c, true)).1) (W.strand (c, true)).2)
      (deriv (L.shadow (W.strand (c, false)).1) (W.strand (c, false)).2) ≠ 0 := fun c =>
    W.generic.transverse _ _ (hIco _) (hIco _) (hflip (c, true)) (W.meets c)
  choose w hw0 hwmeet hwloc hwderiv using fun g : D.CableCrossing j =>
    L.exists_shifted_meeting (W.meets g.1) (hne g.1) (o (W.strand (g.1, true)).1 - ((g.2.2 : ℕ) : ℝ))
      (o (W.strand (g.1, false)).1 - ((g.2.1 : ℕ) : ℝ))
  let τ : D.CableVisit j → ℝ → ℝ := fun a ε =>
    if ((D.cableVisitEquiv j).symm a).2 then (w ((D.cableVisitEquiv j).symm a).1 ε).1
    else (w ((D.cableVisitEquiv j).symm a).1 ε).2
  have hτ : ∀ g ε, τ (D.cableVisitEquiv j g) ε = if g.2 then (w g.1 ε).1 else (w g.1 ε).2 :=
    fun g ε => by simp [τ]
  have hτ0 : ∀ a, τ a 0 = (W.strand a.1).2 := fun a => by
    obtain ⟨⟨g, b⟩, rfl⟩ := (D.cableVisitEquiv j).surjective a
    cases b <;> simp [hτ, hw0, cableVisitEquiv_apply_fst]
  have hτc : ∀ a, Tendsto (τ a) (𝓝 0) (𝓝 (W.strand a.1).2) := fun a => by
    obtain ⟨⟨g, b⟩, rfl⟩ := (D.cableVisitEquiv j).surjective a
    rw [← hτ0]
    cases b
    · simp only [funext fun ε => hτ (g, false) ε, Bool.false_eq_true, if_false]
      exact continuous_snd.continuousAt.comp (hwderiv g).continuousAt
    · simp only [funext fun ε => hτ (g, true) ε, if_true]
      exact continuous_fst.continuousAt.comp (hwderiv g).continuousAt
  have hnear : ∀ a, ∀ᶠ ε in 𝓝 (0 : ℝ), |τ a ε - (W.strand a.1).2| < min η (1 / 4) := fun a =>
    (Metric.tendsto_nhds.1 (hτc a) _ (lt_min hη (by norm_num : (0 : ℝ) < 1 / 4))).mono fun ε hε => by
      rwa [Real.dist_eq] at hε
  have horder : ∀ (a b : D.CableVisit j) (m : ℤ), ∀ᶠ ε in 𝓝 (0 : ℝ),
      (W.strand a.1).2 + m < (W.strand b.1).2 → τ a ε + m < τ b ε := fun a b m =>
    eventually_imp_distrib_left.2 fun h => ((hτc a).add_const (m : ℝ)).eventually_lt (hτc b) h
  have hplace : ∀ a b : D.CableVisit j, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      a.1 = b.1 → (a.2.1 : ℕ) = b.2.1 → (a.2.2 : ℕ) < b.2.2 → τ a ε < τ b ε := by
    intro a b
    obtain ⟨⟨⟨c, x, y⟩, β⟩, rfl⟩ := (D.cableVisitEquiv j).surjective a
    obtain ⟨⟨⟨c', x', y'⟩, β'⟩, rfl⟩ := (D.cableVisitEquiv j).surjective b
    by_cases hv : (c, β) = (c', β')
    swap
    · exact .of_forall fun ε h => absurd (by simpa [cableVisitEquiv_apply_fst] using h) hv
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hv
    have hd := hwderiv ⟨c, x, y⟩
    have hd' := hwderiv ⟨c, x', y'⟩
    set u := deriv (L.shadow (W.strand (c, true)).1) (W.strand (c, true)).2 with hu
    set v := deriv (L.shadow (W.strand (c, false)).1) (W.strand (c, false)).2 with hv'
    have hu0 : 0 < u.1 ^ 2 + u.2 ^ 2 := by
      rcases eq_or_ne u.1 0 with h | h
      · have : u.2 ≠ 0 := fun h2 => W.generic.immersed _ _ (Prod.ext h h2)
        positivity
      · positivity
    have hv0 : 0 < v.1 ^ 2 + v.2 ^ 2 := by
      rcases eq_or_ne v.1 0 with h | h
      · have : v.2 ≠ 0 := fun h2 => W.generic.immersed _ _ (Prod.ext h h2)
        positivity
      · positivity
    have hpos := W.positive c
    have hcr := hne c
    rw [← hu, ← hv'] at hpos hcr
    cases β
    · -- the lower strand
      refine eventually_imp_distrib_left.2 fun _ => eventually_imp_distrib_left.2 fun hk =>
        eventually_imp_distrib_left.2 fun hp => ?_
      obtain rfl : x = x' := Fin.ext hk
      simp only [hτ, Bool.false_eq_true, if_false]
      refine eventually_lt_of_deriv_lt (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) hd)
        (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) hd') (by simp [hw0]) ?_
      simp only [ContinuousLinearMap.coe_snd']
      have hp' : ((D.crossingOrder c false y : Fin _) : ℕ) < (D.crossingOrder c false y' : Fin _) :=
        hp
      cases hb : D.isPositive c
      · have hlt : (y : ℕ) < y' := by simpa [crossingOrder, hb] using hp'
        have hcr' : Link.planeCross u v < 0 := lt_of_le_of_ne
          (not_lt.1 fun h => by simp [hpos.2 h] at hb) hcr
        have : ((y : ℕ) : ℝ) < (y' : ℕ) := by exact_mod_cast hlt
        rw [div_lt_div_right_of_neg hcr']
        nlinarith
      · have hlt : (y' : ℕ) < y := by
          have := hp'
          simp [crossingOrder, hb, Fin.val_rev] at this
          omega
        have hcr' : 0 < Link.planeCross u v := hpos.1 hb
        have : ((y' : ℕ) : ℝ) < (y : ℕ) := by exact_mod_cast hlt
        rw [div_lt_div_iff_of_pos_right hcr']
        nlinarith
    · -- the upper strand
      refine eventually_imp_distrib_left.2 fun _ => eventually_imp_distrib_left.2 fun hk =>
        eventually_imp_distrib_left.2 fun hp => ?_
      obtain rfl : y = y' := Fin.ext hk
      simp only [hτ, if_true]
      refine eventually_lt_of_deriv_lt (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) hd)
        (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) hd') (by simp [hw0]) ?_
      simp only [ContinuousLinearMap.coe_fst']
      have hp' : ((D.crossingOrder c true x : Fin _) : ℕ) < (D.crossingOrder c true x' : Fin _) :=
        hp
      cases hb : D.isPositive c
      · have hlt : (x' : ℕ) < x := by
          have := hp'
          simp [crossingOrder, hb, Fin.val_rev] at this
          omega
        have hcr' : Link.planeCross u v < 0 := lt_of_le_of_ne
          (not_lt.1 fun h => by simp [hpos.2 h] at hb) hcr
        have : ((x' : ℕ) : ℝ) < (x : ℕ) := by exact_mod_cast hlt
        rw [div_lt_div_right_of_neg hcr']
        nlinarith
      · have hlt : (x : ℕ) < x' := by simpa [crossingOrder, hb] using hp'
        have hcr' : 0 < Link.planeCross u v := hpos.1 hb
        have : ((x : ℕ) : ℝ) < (x' : ℕ) := by exact_mod_cast hlt
        rw [div_lt_div_iff_of_pos_right hcr']
        nlinarith
  have hshift : ∀ (g : D.CableCrossing j) ε,
      W.shift ε (W.parallelOf (D.cableVisitEquiv j (g, true))) o =
        ε * (o (W.strand (g.1, true)).1 - ((g.2.2 : ℕ) : ℝ)) ∧
      W.shift ε (W.parallelOf (D.cableVisitEquiv j (g, false))) o =
        ε * (o (W.strand (g.1, false)).1 - ((g.2.1 : ℕ) : ℝ)) := by
    rintro ⟨c, x, y⟩ ε
    constructor <;> simp [shift, parallelOf, cableVisitEquiv, mul_comm]
  have hmate : ∀ g b, cableMate (D.cableVisitEquiv j (g, b)) = D.cableVisitEquiv j (g, !b) :=
    fun g b => by simp [cableMate]
  have hcomp : ∀ g b, (W.parallelOf (D.cableVisitEquiv j (g, b))).1 = (W.strand (g.1, b)).1 :=
    fun g b => by simp [parallelOf, cableVisitEquiv_apply_fst]
  have hmeet : ∀ a, ∀ᶠ ε in 𝓝 (0 : ℝ),
      L.shiftedShadow (W.parallelOf a).1 (W.shift ε (W.parallelOf a) o) (τ a ε) =
      L.shiftedShadow (W.parallelOf (cableMate a)).1 (W.shift ε (W.parallelOf (cableMate a)) o)
        (τ (cableMate a) ε) := fun a => by
    obtain ⟨⟨g, b⟩, rfl⟩ := (D.cableVisitEquiv j).surjective a
    filter_upwards [hwmeet g] with ε hε
    cases b
    · simp only [hmate, hτ, hcomp, (hshift g ε).1, (hshift g ε).2, Bool.not_false]
      simpa using hε.symm
    · simp only [hmate, hτ, hcomp, (hshift g ε).1, (hshift g ε).2, Bool.not_true]
      simpa using hε
  have hlift : ∀ (p : W.Parallels j) (c : Fin D.numCrossings) (β : Bool),
      (W.strand (c, β)).1 = p.1 → j (W.componentEquiv.symm p.1) = D.strandCopies j (c, β) :=
    fun p c β h => by rw [W.strandCopies_eq, h]
  have hall : ∀ p q : W.Parallels j, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, L.shiftedShadow p.1 (W.shift ε p o) z.1 =
        L.shiftedShadow q.1 (W.shift ε q o) z.2 →
      (p = q ∧ ∃ m : ℤ, z.2 = z.1 + m) ∨ ∃ (a : D.CableVisit j) (m n : ℤ),
        W.parallelOf a = p ∧ W.parallelOf (cableMate a) = q ∧ z.1 = τ a ε + m ∧
          z.2 = τ (cableMate a) ε + n := by
    intro p q
    suffices h : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 < ε →
        L.shiftedShadow p.1 (W.shift ε p o) z.1 = L.shiftedShadow q.1 (W.shift ε q o) z.2 →
        (p = q ∧ ∃ m : ℤ, z.2 = z.1 + m) ∨ ∃ (a : D.CableVisit j) (m n : ℤ),
          W.parallelOf a = p ∧ W.parallelOf (cableMate a) = q ∧ z.1 = τ a ε + m ∧
            z.2 = τ (cableMate a) ε + n by
      filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε hpos z hz
      exact hε z hz hpos
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun z _ => ?_
    obtain ⟨s₀, t₀⟩ := z
    by_cases h0 : L.shadow p.1 s₀ = L.shadow q.1 t₀
    swap
    · have hc : Continuous fun w : ℝ × ℝ × ℝ =>
          L.shiftedShadow p.1 (W.shift w.1 p o) w.2.1 - L.shiftedShadow q.1 (W.shift w.1 q o) w.2.2 := by
        have := fun i => (L.contDiff_shadow_infty i).continuous
        have := fun i => (L.contDiff_shadowNormal i).continuous
        unfold Link.shiftedShadow shift
        fun_prop
      filter_upwards [hc.continuousAt.eventually_ne
        (show _ ≠ (0 : ℝ × ℝ) by simpa [Link.shiftedShadow, shift, sub_eq_zero] using h0)] with w hw
      intro _ h
      exact absurd (sub_eq_zero.2 h) hw
    by_cases hd : p.1 = q.1 ∧ ∃ m : ℤ, t₀ = s₀ + m
    · obtain ⟨hpq, m, rfl⟩ := hd
      obtain ⟨U, hU, hinj⟩ := L.exists_injOn_shiftedShadow (W.generic.immersed p.1 s₀)
      have t1 : Tendsto (fun w : ℝ × ℝ × ℝ => (w.2.1, W.shift w.1 p o))
          (𝓝 (0, s₀, s₀ + (m : ℝ))) (𝓝 (s₀, (0 : ℝ))) :=
        Continuous.tendsto' (by unfold shift; fun_prop) _ _ (by simp [shift])
      have t2 : Tendsto (fun w : ℝ × ℝ × ℝ => (w.2.2 - (m : ℝ), W.shift w.1 q o))
          (𝓝 (0, s₀, s₀ + (m : ℝ))) (𝓝 (s₀, (0 : ℝ))) :=
        Continuous.tendsto' (by unfold shift; fun_prop) _ _ (by simp [shift])
      filter_upwards [t1.eventually_mem hU, t2.eventually_mem hU] with w hw₁ hw₂ hε h
      have := hinj hw₁ hw₂ (by
        show L.shiftedShadow p.1 (W.shift w.1 p o) w.2.1 =
          L.shiftedShadow p.1 (W.shift w.1 q o) (w.2.2 - (m : ℝ))
        rw [h, ← L.shiftedShadow_add_int p.1 _ (w.2.2 - (m : ℝ)) m, sub_add_cancel, hpq])
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 this
      refine Or.inl ⟨parallels_ext hpq ?_, m, by linarith [e1]⟩
      have h2 : ((p.2 : ℕ) : ℝ) = (q.2 : ℕ) := by
        linarith [mul_right_cancel₀ hε.ne' e2, congrArg o hpq]
      exact_mod_cast h2
    have hI : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    have hfr : ∀ i t, L.shadow i (Int.fract t) = L.shadow i t := fun i t => by
      conv_rhs => rw [← Int.fract_add_floor t, L.shadow_add_int]
    have hpt : ¬(q.1 = p.1 ∧ ∃ k : ℤ, Int.fract s₀ = Int.fract t₀ + k) := fun ⟨h1, k, hk⟩ =>
      hd ⟨h1.symm, ⌊t₀⌋ - ⌊s₀⌋ - k, by
        push_cast; linarith [Int.fract_add_floor s₀, Int.fract_add_floor t₀]⟩
    obtain ⟨⟨c, β⟩, hx⟩ := (W.mem_range (p.1, Int.fract s₀)).2
      ⟨hI _, (q.1, Int.fract t₀), hI _, hpt, by rw [hfr, hfr, h0]⟩
    have hsh : L.shadow (W.strand (c, β)).1 (W.strand (c, β)).2 =
        L.shadow (W.strand (c, !β)).1 (W.strand (c, !β)).2 := by
      cases β
      exacts [(W.meets c).symm, W.meets c]
    have hx' : W.strand (c, !β) = (q.1, Int.fract t₀) := by
      rcases W.generic.double (W.strand (c, β)) (W.strand (c, !β)) (q.1, Int.fract t₀) (hIco _)
        (hIco _) (hI _) hsh (by rw [hx]; exact (hfr _ _).trans (h0.trans (hfr _ _).symm))
        with h | h | h
      · exact absurd h (hflip (c, β))
      · rw [hx] at h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        exact absurd ⟨h1.symm, 0, by simpa using h2⟩ hpt
      · exact h
    have hp1 : (W.strand (c, β)).1 = p.1 := by rw [hx]
    have hq1 : (W.strand (c, !β)).1 = q.1 := by rw [hx']
    cases β
    · simp only [Bool.not_false] at hx' hq1
      let g : D.CableCrossing j :=
        ⟨c, Fin.cast (hlift p c false hp1) p.2, Fin.cast (hlift q c true hq1) q.2⟩
      have hmap : Tendsto (fun w : ℝ × ℝ × ℝ =>
          (w.1, w.2.2 + (-⌊t₀⌋ : ℤ), w.2.1 + (-⌊s₀⌋ : ℤ))) (𝓝 (0, s₀, t₀))
          (𝓝 (0, (W.strand (c, true)).2, (W.strand (c, false)).2)) := by
        refine Continuous.tendsto' (by fun_prop) _ _ ?_
        simp [hx, hx', Int.fract, sub_eq_add_neg]
      filter_upwards [hmap.eventually (hwloc g)] with w' hw' hε h
      have hg := hw' (by
        show L.shiftedShadow (W.strand (c, true)).1 (w'.1 * (o (W.strand (c, true)).1 - ((q.2 : ℕ) : ℝ))) _ =
          L.shiftedShadow (W.strand (c, false)).1 (w'.1 * (o (W.strand (c, false)).1 - ((p.2 : ℕ) : ℝ))) _
        rw [hp1, hq1, L.shiftedShadow_add_int, L.shiftedShadow_add_int, mul_comm w'.1,
          mul_comm w'.1]
        exact h.symm)
      refine Or.inr ⟨D.cableVisitEquiv j (g, false), ⌊s₀⌋, ⌊t₀⌋,
        parallels_ext (by rw [hcomp]; exact hp1) rfl,
        parallels_ext (by rw [hmate, hcomp]; exact hq1) (by rw [hmate]; rfl), ?_, ?_⟩
      · simp only [hτ, Bool.false_eq_true, if_false, ← hg]; push_cast; ring
      · simp only [hmate, hτ, Bool.not_false, if_true, ← hg]; push_cast; ring
    · simp only [Bool.not_true] at hx' hq1
      let g : D.CableCrossing j :=
        ⟨c, Fin.cast (hlift q c false hq1) q.2, Fin.cast (hlift p c true hp1) p.2⟩
      have hmap : Tendsto (fun w : ℝ × ℝ × ℝ =>
          (w.1, w.2.1 + (-⌊s₀⌋ : ℤ), w.2.2 + (-⌊t₀⌋ : ℤ))) (𝓝 (0, s₀, t₀))
          (𝓝 (0, (W.strand (c, true)).2, (W.strand (c, false)).2)) := by
        refine Continuous.tendsto' (by fun_prop) _ _ ?_
        simp [hx, hx', Int.fract, sub_eq_add_neg]
      filter_upwards [hmap.eventually (hwloc g)] with w' hw' hε h
      have hg := hw' (by
        show L.shiftedShadow (W.strand (c, true)).1 (w'.1 * (o (W.strand (c, true)).1 - ((p.2 : ℕ) : ℝ))) _ =
          L.shiftedShadow (W.strand (c, false)).1 (w'.1 * (o (W.strand (c, false)).1 - ((q.2 : ℕ) : ℝ))) _
        rw [hp1, hq1, L.shiftedShadow_add_int, L.shiftedShadow_add_int, mul_comm w'.1,
          mul_comm w'.1]
        exact h)
      refine Or.inr ⟨D.cableVisitEquiv j (g, true), ⌊s₀⌋, ⌊t₀⌋,
        parallels_ext (by rw [hcomp]; exact hp1) rfl,
        parallels_ext (by rw [hmate, hcomp]; exact hq1) (by rw [hmate]; rfl), ?_, ?_⟩
      · simp only [hτ, if_true, ← hg]; push_cast; ring
      · simp only [hmate, hτ, Bool.not_true, Bool.false_eq_true, if_false, ← hg]; push_cast; ring
  have himm : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : W.Parallels j,
      deriv (L.shiftedShadow p.1 (W.shift ε p o)) t ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      eventually_all.2 fun p => ?_
    simp only [Link.deriv_shiftedShadow, shift]
    have hc : Continuous fun w : ℝ × ℝ => deriv (L.shadow p.1) w.2 +
        ((o p.1 - ((p.2 : ℕ) : ℝ)) * w.1) • deriv (L.shadowNormal p.1) w.2 := by
      have := (contDiff_infty_iff_deriv.mp (L.contDiff_shadow_infty p.1)).2.continuous
      have := (contDiff_infty_iff_deriv.mp (L.contDiff_shadowNormal p.1)).2.continuous
      fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using W.generic.immersed p.1 t)
  have hhigh : ∀ a : D.CableVisit j, ∀ᶠ ε in 𝓝 (0 : ℝ), a.1.2 = true →
      L.curve (W.parallelOf (cableMate a)).1 (τ (cableMate a) ε) 2 <
        L.curve (W.parallelOf a).1 (τ a ε) 2 := fun a => by
    refine eventually_imp_distrib_left.2 fun ha => ?_
    have hm : (cableMate a).1 = (a.1.1, false) := by rw [cableMate_fst, ha]; rfl
    have ha' : a.1 = (a.1.1, true) := Prod.ext rfl ha
    have hz : ∀ i, Continuous fun t => L.curve i t 2 := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (L.smooth i).continuous
    refine ((hz _).tendsto _ |>.comp (hτc _)).eventually_lt ((hz _).tendsto _ |>.comp (hτc _)) ?_
    show L.curve (W.strand (cableMate a).1).1 (W.strand (cableMate a).1).2 2 <
      L.curve (W.strand a.1).1 (W.strand a.1).2 2
    rw [hm, ha']
    exact W.higher _
  have hposev : ∀ a : D.CableVisit j, ∀ᶠ ε in 𝓝 (0 : ℝ), a.1.2 = true →
      Link.planeCross
        (deriv (L.shiftedShadow (W.parallelOf a).1 (W.shift ε (W.parallelOf a) o)) (τ a ε))
        (deriv (L.shiftedShadow (W.parallelOf (cableMate a)).1
          (W.shift ε (W.parallelOf (cableMate a)) o)) (τ (cableMate a) ε)) ≠ 0 ∧
      (D.isPositive a.1.1 = true ↔ 0 < Link.planeCross
        (deriv (L.shiftedShadow (W.parallelOf a).1 (W.shift ε (W.parallelOf a) o)) (τ a ε))
        (deriv (L.shiftedShadow (W.parallelOf (cableMate a)).1
          (W.shift ε (W.parallelOf (cableMate a)) o)) (τ (cableMate a) ε))) := fun a => by
    refine eventually_imp_distrib_left.2 fun ha => ?_
    have hm : (cableMate a).1 = (a.1.1, false) := by rw [cableMate_fst, ha]; rfl
    have ha' : a.1 = (a.1.1, true) := Prod.ext rfl ha
    have h := hne a.1.1
    have h' := W.positive a.1.1
    rw [← ha', ← hm] at h h'
    set cr := Link.planeCross (deriv (L.shadow (W.strand a.1).1) (W.strand a.1).2)
      (deriv (L.shadow (W.strand (cableMate a).1).1) (W.strand (cableMate a).1).2)
    have hcd : ∀ i, Continuous (deriv (L.shadow i)) := fun i =>
      (contDiff_infty_iff_deriv.mp (L.contDiff_shadow_infty i)).2.continuous
    have hcn : ∀ i, Continuous (deriv (L.shadowNormal i)) := fun i =>
      (contDiff_infty_iff_deriv.mp (L.contDiff_shadowNormal i)).2.continuous
    have hF : Continuous fun z : (ℝ × ℝ) × ℝ => Link.planeCross
        (deriv (L.shiftedShadow (W.parallelOf a).1 (W.shift z.2 (W.parallelOf a) o)) z.1.1)
        (deriv (L.shiftedShadow (W.parallelOf (cableMate a)).1
          (W.shift z.2 (W.parallelOf (cableMate a)) o)) z.1.2) := by
      simp only [Link.deriv_shiftedShadow, Link.planeCross, shift]
      fun_prop
    have ht : Tendsto (fun ε => Link.planeCross
        (deriv (L.shiftedShadow (W.parallelOf a).1 (W.shift ε (W.parallelOf a) o)) (τ a ε))
        (deriv (L.shiftedShadow (W.parallelOf (cableMate a)).1
          (W.shift ε (W.parallelOf (cableMate a)) o)) (τ (cableMate a) ε))) (𝓝 0) (𝓝 cr) := by
      have := (hF.tendsto (((W.strand a.1).2, (W.strand (cableMate a).1).2), 0)).comp
        (((hτc a).prodMk_nhds (hτc (cableMate a))).prodMk_nhds tendsto_id)
      simpa [Function.comp_def, cr, Link.deriv_shiftedShadow, shift, parallelOf] using this
    rcases lt_or_gt_of_ne h with h | h
    · filter_upwards [ht.eventually_lt_const h] with ε hε
      exact ⟨hε.ne, iff_of_false (fun hp => (h'.1 hp).not_gt h) hε.not_gt⟩
    · filter_upwards [ht.eventually_const_lt h] with ε hε
      exact ⟨hε.ne', iff_of_true (h'.2 h) hε⟩
  have hms : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ a b : D.CableVisit j, ∀ m ∈ Finset.Icc (-3 : ℤ) 3,
      (W.strand a.1).2 + m < (W.strand b.1).2 → τ a ε + m < τ b ε :=
    eventually_all.2 fun a => eventually_all.2 fun b =>
      (Finset.eventually_all _).2 fun m _ => horder a b m
  filter_upwards [eventually_all.2 fun a => eventually_all.2 (hplace a),
    eventually_all.2 fun p => eventually_all.2 (hall p),
    ((eventually_all.2 hnear).and (hms.and (himm.and ((eventually_all.2 hmeet).and
      ((eventually_all.2 hhigh).and (eventually_all.2 hposev)))))).filter_mono nhdsWithin_le_nhds]
    with ε hplace hall ⟨hnear, hms, himm, hmeet, hhigh, hposev⟩
  refine ⟨fun a => τ a ε, ⟨fun a => (hnear a).trans_le (min_le_right _ _), fun a b m hm =>
    hms a b m (Finset.mem_Icc.2 (abs_le.1 hm)), hplace, fun p t => ?_, hmeet,
    fun p q s t h => ?_, hhigh, hposev⟩, fun a => (hnear a).trans_le (min_le_left _ _)⟩
  · rw [← Int.fract_add_floor t, L.deriv_shiftedShadow_add_int]
    exact himm _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ p
  · rw [← Int.fract_add_floor s, ← Int.fract_add_floor t, L.shiftedShadow_add_int,
      L.shiftedShadow_add_int] at h
    rcases hall p q (Int.fract s, Int.fract t) ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ h with ⟨hpq, m, hm⟩ | ⟨a, m, n, h1, h2, h3, h4⟩
    · exact Or.inl ⟨hpq, m + ⌊t⌋ - ⌊s⌋, by
        simp only at hm; push_cast; linarith [Int.fract_add_floor s, Int.fract_add_floor t]⟩
    · exact Or.inr ⟨a, m + ⌊s⌋, n + ⌊t⌋, h1, h2,
        by simp only at h3; push_cast; linarith [Int.fract_add_floor s],
        by simp only at h4; push_cast; linarith [Int.fract_add_floor t]⟩

/-- For small distances the parallels of a drawn link meet as its cable records. -/
theorem Drawing.eventually_exists_cableTiming (j : D.Component → ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ τ, W.IsCableTiming (j := j) ε τ :=
  (W.eventually_exists_cableTiming_near j one_pos).mono fun _ ⟨τ, h, _⟩ => ⟨τ, h⟩

end Canon.LinkDiagram

