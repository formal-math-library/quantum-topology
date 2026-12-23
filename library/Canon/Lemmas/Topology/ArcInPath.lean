/-
A path in a Hausdorff space contains an arc with the same end points.
-/
import Mathlib.Topology.Path
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Zorn
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Arcs in paths

In a Hausdorff space every path between two distinct points contains an arc with the same end
points: an injective path whose image lies in the image of the given path.

The proof has two parts.

* Among the closed subsets `A` of the unit interval that contain both end points and at the two
  ends of each of whose gaps the path `f` takes the same value, take a minimal one (Zorn).
  Replacing `f` on every gap of `A` by its common value at the two ends gives a path `g` whose
  fibres are intervals (`Path.ArcInPath.exists_convex_fibres`).
* A continuous map `g` of the unit interval to a Hausdorff space whose fibres are intervals is an
  injective path after a change of parameter: Urysohn functions on the image of `g`, their
  running maxima and a weighted sum give a non-decreasing continuous function with the same
  fibres as `g` (`Path.ArcInPath.exists_injective_of_convex_fibres`).

## Main statements

* `Path.exists_injective_range_subset`: a path between two distinct points of a Hausdorff space
  contains an injective path between the same points.
-/

open Set unitInterval Topology

namespace Path.ArcInPath

variable {X : Type*}

/-! ### Closed sets whose gaps the map closes up -/

/-- The set `A` is closed in the unit interval, contains both end points, and `f` takes the same
value at the two ends of every gap of `A`. -/
def IsGapClosed (f : I → X) (A : Set I) : Prop :=
  IsClosed A ∧ (0 : I) ∈ A ∧ (1 : I) ∈ A ∧
    ∀ s ∈ A, ∀ t ∈ A, s < t → (∀ u, s < u → u < t → u ∉ A) → f s = f t

/-- The intersection of a non-empty chain of sets whose gaps `f` closes up is such a set. -/
theorem isGapClosed_sInter [TopologicalSpace X] [T2Space X] {f : I → X} (hf : Continuous f)
    {c : Set (Set I)}
    (hc : ∀ A ∈ c, IsGapClosed f A) (hchain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    IsGapClosed f (⋂₀ c) := by
  refine ⟨isClosed_sInter fun A hA => (hc A hA).1, fun A hA => (hc A hA).2.1,
    fun A hA => (hc A hA).2.2.1, ?_⟩
  intro s hs t ht hst hgap
  by_contra hne'
  obtain ⟨V, W, hV, hW, hsV, htW, hVW⟩ := t2_separation hne'
  set C : Set I := Icc s t \ (f ⁻¹' V ∪ f ⁻¹' W) with hC
  have hCc : IsCompact C :=
    (isClosed_Icc.sdiff ((hV.preimage hf).union (hW.preimage hf))).isCompact
  have hVWd : ∀ u, f u ∈ V → f u ∈ W → False := fun u h1 h2 =>
    Set.disjoint_left.1 hVW h1 h2
  -- some member of the chain misses `C`
  obtain ⟨A, hAc, hAC⟩ : ∃ A ∈ c, C ∩ A = ∅ := by
    have : Nonempty c := hne.to_subtype
    obtain ⟨i, hi⟩ := hCc.elim_directed_family_closed (fun A : c => (A : Set I))
      (fun A => (hc A.1 A.2).1) (by
        rw [eq_empty_iff_forall_notMem]
        rintro u ⟨⟨⟨hsu, hut⟩, huPQ⟩, hu⟩
        have hu' : u ∈ ⋂₀ c := by
          intro A hA
          exact mem_iInter.1 hu ⟨A, hA⟩
        have hus : u ≠ s := fun h => huPQ (Or.inl (by rw [h]; exact hsV))
        have hut' : u ≠ t := fun h => huPQ (Or.inr (by rw [h]; exact htW))
        exact hgap u (lt_of_le_of_ne hsu (Ne.symm hus)) (lt_of_le_of_ne hut hut') hu') (by
        intro A B
        rcases hchain.total A.2 B.2 with h | h
        · exact ⟨A, le_rfl, h⟩
        · exact ⟨B, h, le_rfl⟩)
    exact ⟨i.1, i.2, hi⟩
  have hA := hc A hAc
  have hsA : s ∈ A := hs A hAc
  have htA : t ∈ A := ht A hAc
  have hcov : ∀ u ∈ A, s ≤ u → u ≤ t → f u ∈ V ∨ f u ∈ W := by
    intro u hu hsu hut
    by_contra hcon
    have : u ∈ C ∩ A := ⟨⟨⟨hsu, hut⟩, fun h => hcon h⟩, hu⟩
    rw [hAC] at this
    exact this
  -- the first point of `A` in `[s, t]` outside `f ⁻¹' V`
  obtain ⟨t₁, ht₁, ht₁min⟩ : ∃ t₁, IsLeast ((A ∩ Icc s t) \ f ⁻¹' V) t₁ :=
    (((hA.1.inter isClosed_Icc).sdiff (hV.preimage hf)).isCompact).exists_isLeast
      ⟨t, ⟨htA, hst.le, le_rfl⟩, fun h => hVWd t h htW⟩
  -- the last point of `A` in `[s, t₁]` outside `f ⁻¹' W`
  obtain ⟨s₁, hs₁, hs₁max⟩ : ∃ s₁, IsGreatest ((A ∩ Icc s t₁) \ f ⁻¹' W) s₁ :=
    (((hA.1.inter isClosed_Icc).sdiff (hW.preimage hf)).isCompact).exists_isGreatest
      ⟨s, ⟨hsA, le_rfl, ht₁.1.2.1⟩, fun h => hVWd s hsV h⟩
  have ht₁W : f t₁ ∈ W := (hcov t₁ ht₁.1.1 ht₁.1.2.1 ht₁.1.2.2).resolve_left ht₁.2
  have hs₁V : f s₁ ∈ V :=
    (hcov s₁ hs₁.1.1 hs₁.1.2.1 (hs₁.1.2.2.trans ht₁.1.2.2)).resolve_right hs₁.2
  have hne₁ : s₁ ≠ t₁ := fun h => hs₁.2 (by rw [h]; exact ht₁W)
  have hlt : s₁ < t₁ := lt_of_le_of_ne hs₁.1.2.2 hne₁
  have hgap₁ : ∀ u, s₁ < u → u < t₁ → u ∉ A := by
    intro u hu1 hu2 huA
    have hsu : s ≤ u := hs₁.1.2.1.trans hu1.le
    have hut : u ≤ t := hu2.le.trans ht₁.1.2.2
    by_cases huW : f u ∈ W
    · have : u ∈ (A ∩ Icc s t) \ f ⁻¹' V := ⟨⟨huA, hsu, hut⟩, fun h => hVWd u h huW⟩
      exact absurd (ht₁min this) (not_le.2 hu2)
    · have : u ∈ (A ∩ Icc s t₁) \ f ⁻¹' W := ⟨⟨huA, hsu, hu2.le⟩, huW⟩
      exact absurd (hs₁max this) (not_le.2 hu1)
  have := hA.2.2.2 s₁ hs₁.1.1 t₁ ht₁.1.1 hlt hgap₁
  exact hVWd s₁ hs₁V (by rw [this]; exact ht₁W)

/-- There is a minimal closed set whose gaps `f` closes up. -/
theorem exists_minimal_isGapClosed [TopologicalSpace X] [T2Space X] {f : I → X}
    (hf : Continuous f) :
    ∃ A, Minimal (IsGapClosed f) A := by
  refine zorn_superset {A | IsGapClosed f A} fun c hc hchain => ?_
  rcases c.eq_empty_or_nonempty with rfl | hne
  · refine ⟨univ, ⟨isClosed_univ, mem_univ _, mem_univ _, fun s _ t _ hst hgap => ?_⟩, by simp⟩
    obtain ⟨u, hu1, hu2⟩ := exists_between hst
    exact absurd (mem_univ u) (hgap u hu1 hu2)
  · exact ⟨⋂₀ c, isGapClosed_sInter hf (fun A hA => hc hA) hchain hne,
      fun A hA => sInter_subset_of_mem hA⟩

/-! ### Closing up the gaps -/

open Classical in
/-- The last point of `A` that is not after `t`. -/
noncomputable def leftEnd (A : Set I) (t : I) : I :=
  if h : ∃ a, IsGreatest (A ∩ Iic t) a then h.choose else 0

open Classical in
/-- The first point of `A` that is not before `t`. -/
noncomputable def rightEnd (A : Set I) (t : I) : I :=
  if h : ∃ a, IsLeast (A ∩ Ici t) a then h.choose else 1

/-- The left end of `t` is the greatest point of the closed set `A` that is not after `t`. -/
theorem isGreatest_leftEnd {A : Set I} (hA : IsClosed A) (h0 : (0 : I) ∈ A) (t : I) :
    IsGreatest (A ∩ Iic t) (leftEnd A t) := by
  have h : ∃ a, IsGreatest (A ∩ Iic t) a :=
    (hA.inter isClosed_Iic).isCompact.exists_isGreatest ⟨0, h0, unitInterval.nonneg' ⟩
  rw [leftEnd, dif_pos h]
  exact h.choose_spec

/-- The right end of `t` is the least point of the closed set `A` that is not before `t`. -/
theorem isLeast_rightEnd {A : Set I} (hA : IsClosed A) (h1 : (1 : I) ∈ A) (t : I) :
    IsLeast (A ∩ Ici t) (rightEnd A t) := by
  have h : ∃ a, IsLeast (A ∩ Ici t) a :=
    (hA.inter isClosed_Ici).isCompact.exists_isLeast ⟨1, h1, unitInterval.le_one'⟩
  rw [rightEnd, dif_pos h]
  exact h.choose_spec

/-- A point of `A` is its own left end. -/
theorem leftEnd_eq_self {A : Set I} (hA : IsClosed A) (h0 : (0 : I) ∈ A) {t : I} (ht : t ∈ A) :
    leftEnd A t = t :=
  le_antisymm (isGreatest_leftEnd hA h0 t).1.2
    ((isGreatest_leftEnd hA h0 t).2 ⟨ht, mem_Iic.2 le_rfl⟩)

/-- A point of `A` is its own right end. -/
theorem rightEnd_eq_self {A : Set I} (hA : IsClosed A) (h1 : (1 : I) ∈ A) {t : I} (ht : t ∈ A) :
    rightEnd A t = t :=
  le_antisymm ((isLeast_rightEnd hA h1 t).2 ⟨ht, mem_Ici.2 le_rfl⟩)
    (isLeast_rightEnd hA h1 t).1.2

/-- The map `f` takes the same value at the two ends of the gap of `A` around `t`. -/
theorem apply_leftEnd_eq_apply_rightEnd {f : I → X} {A : Set I} (hA : IsGapClosed f A) (t : I) :
    f (leftEnd A t) = f (rightEnd A t) := by
  have hl := isGreatest_leftEnd hA.1 hA.2.1 t
  have hr := isLeast_rightEnd hA.1 hA.2.2.1 t
  by_cases ht : t ∈ A
  · rw [leftEnd_eq_self hA.1 hA.2.1 ht, rightEnd_eq_self hA.1 hA.2.2.1 ht]
  · have h1 : leftEnd A t < t := lt_of_le_of_ne hl.1.2 fun h => ht (h ▸ hl.1.1)
    have h2 : t < rightEnd A t := lt_of_le_of_ne hr.1.2 fun h => ht (h ▸ hr.1.1)
    refine hA.2.2.2 _ hl.1.1 _ hr.1.1 (h1.trans h2) fun u hu1 hu2 huA => ?_
    rcases le_total u t with hut | hut
    · exact absurd (hl.2 ⟨huA, hut⟩) (not_le.2 hu1)
    · exact absurd (hr.2 ⟨huA, hut⟩) (not_le.2 hu2)

/-- The map `f` with the gaps of `A` closed up: on every gap of `A` it is constant, with the
value of `f` at the ends of the gap, and on `A` it is `f`. -/
noncomputable def collapse (f : I → X) (A : Set I) (t : I) : X :=
  f (leftEnd A t)

/-- On `A`, the map with the gaps closed up is `f`. -/
theorem collapse_of_mem {f : I → X} {A : Set I} (hA : IsGapClosed f A) {t : I} (ht : t ∈ A) :
    collapse f A t = f t := by
  rw [collapse, leftEnd_eq_self hA.1 hA.2.1 ht]

/-- The map with the gaps closed up is also the value of `f` at the right end. -/
theorem collapse_eq_apply_rightEnd {f : I → X} {A : Set I} (hA : IsGapClosed f A) (t : I) :
    collapse f A t = f (rightEnd A t) :=
  apply_leftEnd_eq_apply_rightEnd hA t

/-- Closing up the gaps of `A` gives a continuous map. -/
theorem continuous_collapse [TopologicalSpace X] {f : I → X} (hf : Continuous f) {A : Set I}
    (hA : IsGapClosed f A) :
    Continuous (collapse f A) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hl := isGreatest_leftEnd hA.1 hA.2.1 t₀
  have hr := isLeast_rightEnd hA.1 hA.2.2.1 t₀
  by_cases ht₀ : t₀ ∈ A
  · -- near a point of `A` the value is that of `f` at a point between
    have key : ∀ t : I, ∃ u : I, collapse f A t = f u ∧ dist u t₀ ≤ dist t t₀ := by
      intro t
      rcases le_total t₀ t with h | h
      · have hlt := isGreatest_leftEnd hA.1 hA.2.1 t
        refine ⟨leftEnd A t, rfl, ?_⟩
        have h1 : t₀ ≤ leftEnd A t := hlt.2 ⟨ht₀, h⟩
        have h2 : leftEnd A t ≤ t := hlt.1.2
        rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 h1)),
          abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 h))]
        exact sub_le_sub_right (Subtype.coe_le_coe.2 h2) _
      · have hrt := isLeast_rightEnd hA.1 hA.2.2.1 t
        refine ⟨rightEnd A t, collapse_eq_apply_rightEnd hA t, ?_⟩
        have h1 : rightEnd A t ≤ t₀ := hrt.2 ⟨ht₀, h⟩
        have h2 : t ≤ rightEnd A t := hrt.1.2
        rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.2 (Subtype.coe_le_coe.2 h1)),
          abs_of_nonpos (sub_nonpos.2 (Subtype.coe_le_coe.2 h))]
        exact neg_le_neg (sub_le_sub_right (Subtype.coe_le_coe.2 h2) _)
    intro W hW
    rw [collapse_of_mem hA ht₀] at hW
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hf.continuousAt hW)
    rw [Filter.mem_map]
    filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
    obtain ⟨u, hu, hdist⟩ := key t
    rw [mem_preimage, hu]
    exact hball (lt_of_le_of_lt hdist ht)
  · -- inside a gap the map is locally constant
    have h1 : leftEnd A t₀ < t₀ := lt_of_le_of_ne hl.1.2 fun h => ht₀ (h ▸ hl.1.1)
    have h2 : t₀ < rightEnd A t₀ := lt_of_le_of_ne hr.1.2 fun h => ht₀ (h ▸ hr.1.1)
    have hev : collapse f A =ᶠ[𝓝 t₀] fun _ => collapse f A t₀ := by
      filter_upwards [Ioo_mem_nhds h1 h2] with t ht
      have hlt := isGreatest_leftEnd hA.1 hA.2.1 t
      have : leftEnd A t = leftEnd A t₀ := by
        apply le_antisymm
        · refine hl.2 ⟨hlt.1.1, ?_⟩
          by_contra hcon
          exact absurd (hr.2 ⟨hlt.1.1, mem_Ici.2 (not_le.1 hcon).le⟩)
            (not_le.2 (lt_of_le_of_lt hlt.1.2 ht.2))
        · exact hlt.2 ⟨hl.1.1, ht.1.le⟩
      simp only [collapse, this]
    exact continuousAt_const.congr hev.symm

/-- If `A` is minimal among the closed sets whose gaps `f` closes up, the fibres of the map with
the gaps closed up are intervals. -/
theorem collapse_convex {f : I → X} {A : Set I} (hA : Minimal (IsGapClosed f) A)
    {s t u : I} (hsu : s ≤ u) (hut : u ≤ t) (hst : collapse f A s = collapse f A t) :
    collapse f A u = collapse f A s := by
  have hA' := hA.1
  have hl := isGreatest_leftEnd hA'.1 hA'.2.1 s
  have hr := isLeast_rightEnd hA'.1 hA'.2.2.1 t
  set s' := leftEnd A s with hs'
  set t' := rightEnd A t with ht'
  have hval : f s' = f t' := by
    have := collapse_eq_apply_rightEnd hA' t
    rw [← this, ← hst]
    rfl
  -- removing the open interval between `s'` and `t'` keeps the property
  have hB : IsGapClosed f (A \ Ioo s' t') := by
    refine ⟨hA'.1.sdiff isOpen_Ioo, ⟨hA'.2.1, fun h => ?_⟩, ⟨hA'.2.2.1, fun h => ?_⟩, ?_⟩
    · exact absurd h.1 (not_lt.2 unitInterval.nonneg')
    · exact absurd h.2 (not_lt.2 unitInterval.le_one')
    · intro a ha b hb hab hgap
      by_cases hex : ∃ v, a < v ∧ v < b ∧ v ∈ A
      · obtain ⟨v, hav, hvb, hvA⟩ := hex
        have hv : v ∈ Ioo s' t' := by
          by_contra hcon
          exact hgap v hav hvb ⟨hvA, hcon⟩
        have hs'B : s' ∈ A \ Ioo s' t' := ⟨hl.1.1, fun h => lt_irrefl _ h.1⟩
        have ht'B : t' ∈ A \ Ioo s' t' := ⟨hr.1.1, fun h => lt_irrefl _ h.2⟩
        have h1 : s' ≤ a := by
          by_contra hcon
          exact hgap s' (not_le.1 hcon) (hv.1.trans hvb) hs'B
        have h2 : b ≤ t' := by
          by_contra hcon
          exact hgap t' (hav.trans hv.2) (not_le.1 hcon) ht'B
        have h3 : a ≤ s' := by
          by_contra hcon
          exact ha.2 ⟨not_le.1 hcon, hav.trans hv.2⟩
        have h4 : t' ≤ b := by
          by_contra hcon
          exact hb.2 ⟨hv.1.trans hvb, not_le.1 hcon⟩
        rw [le_antisymm h3 h1, le_antisymm h2 h4]
        exact hval
      · refine hA'.2.2.2 a ha.1 b hb.1 hab fun v hav hvb hvA => hex ⟨v, hav, hvb, hvA⟩
  have hsub : A ⊆ A \ Ioo s' t' := hA.2 hB sdiff_subset
  have hempty : ∀ v ∈ A, s' < v → v < t' → False := fun v hv h1 h2 => (hsub hv).2 ⟨h1, h2⟩
  -- so `u` lies in the closed gap from `s'` to `t'`
  have hus' : s' ≤ u := hl.1.2.trans hsu
  have hut' : u ≤ t' := hut.trans hr.1.2
  have hlu := isGreatest_leftEnd hA'.1 hA'.2.1 u
  change f (leftEnd A u) = f s'
  rcases eq_or_lt_of_le hut' with h | h
  · rw [h, ht', leftEnd_eq_self hA'.1 hA'.2.1 hr.1.1]
    exact hval.symm
  · have : leftEnd A u = s' := by
      apply le_antisymm
      · by_contra hcon
        exact hempty _ hlu.1.1 (not_le.1 hcon) (lt_of_le_of_lt hlu.1.2 h)
      · exact hlu.2 ⟨hl.1.1, hus'⟩
    rw [this]

/-- A path contains a path with the same end points whose fibres are intervals. -/
theorem exists_convex_fibres [TopologicalSpace X] [T2Space X] {f : I → X} (hf : Continuous f) :
    ∃ g : I → X, Continuous g ∧ g 0 = f 0 ∧ g 1 = f 1 ∧ range g ⊆ range f ∧
      ∀ s t u : I, s ≤ u → u ≤ t → g s = g t → g u = g s := by
  obtain ⟨A, hA⟩ := exists_minimal_isGapClosed hf
  refine ⟨collapse f A, continuous_collapse hf hA.1, collapse_of_mem hA.1 hA.1.2.1,
    collapse_of_mem hA.1 hA.1.2.2.1, ?_, fun s t u hsu hut hst => collapse_convex hA hsu hut hst⟩
  rintro _ ⟨t, rfl⟩
  exact ⟨leftEnd A t, rfl⟩

/-! ### Running maxima -/

/-- The running maximum of a real function on the unit interval. -/
noncomputable def runMax (h : I → ℝ) (t : I) : ℝ :=
  sSup (h '' Iic t)

/-- A continuous function is bounded above on an initial segment of the unit interval. -/
theorem bddAbove_image_Iic {h : I → ℝ} (hh : Continuous h) (t : I) : BddAbove (h '' Iic t) :=
  (isClosed_Iic.isCompact.image hh).bddAbove

/-- A continuous function is at most its running maximum at any later time. -/
theorem le_runMax {h : I → ℝ} (hh : Continuous h) {s t : I} (hst : s ≤ t) : h s ≤ runMax h t :=
  le_csSup (bddAbove_image_Iic hh t) (mem_image_of_mem h hst)

/-- The running maximum at `t` is at most any bound of the function up to `t`. -/
theorem runMax_le {h : I → ℝ} {t : I} {c : ℝ} (hc : ∀ s ≤ t, h s ≤ c) : runMax h t ≤ c := by
  refine csSup_le ⟨h t, mem_image_of_mem h (mem_Iic.2 le_rfl)⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact hc s hs

/-- The running maximum of a continuous function is non-decreasing. -/
theorem runMax_mono {h : I → ℝ} (hh : Continuous h) {s t : I} (hst : s ≤ t) :
    runMax h s ≤ runMax h t :=
  runMax_le fun _ hu => le_runMax hh (le_trans hu hst)

/-- The running maximum of a continuous function on the unit interval is continuous. -/
theorem continuous_runMax {h : I → ℝ} (hh : Continuous h) : Continuous (runMax h) := by
  have key : ∀ t : I, h '' Iic t =
      (fun θ : I => h ⟨(θ : ℝ) * t, unitInterval.mul_mem θ.2 t.2⟩) '' univ := by
    intro t
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' : (s : ℝ) ≤ t := Subtype.coe_le_coe.2 hs
      rcases eq_or_lt_of_le t.2.1 with h0 | h0
      · refine ⟨0, mem_univ _, congrArg h (Subtype.ext ?_)⟩
        have : (s : ℝ) = 0 := le_antisymm (h0 ▸ hs') s.2.1
        simp [this]
      · refine ⟨⟨(s : ℝ) / t, unitInterval.div_mem s.2.1 t.2.1 hs'⟩, mem_univ _,
          congrArg h (Subtype.ext ?_)⟩
        simp [div_mul_cancel₀ _ h0.ne']
    · rintro ⟨θ, -, rfl⟩
      refine ⟨_, ?_, rfl⟩
      exact show (θ : ℝ) * (t : ℝ) ≤ (t : ℝ) from mul_le_of_le_one_left t.2.1 θ.2.2
  have hc : Continuous fun t : I =>
      sSup ((fun θ : I => h ⟨(θ : ℝ) * t, unitInterval.mul_mem θ.2 t.2⟩) '' univ) := by
    refine isCompact_univ.continuous_sSup
      (f := fun (t : I) (θ : I) => h ⟨(θ : ℝ) * t, unitInterval.mul_mem θ.2 t.2⟩) ?_
    exact hh.comp (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_subtype_val.comp continuous_fst)) _)
  have : runMax h = fun t : I =>
      sSup ((fun θ : I => h ⟨(θ : ℝ) * t, unitInterval.mul_mem θ.2 t.2⟩) '' univ) := by
    funext t
    rw [runMax, key t]
  rw [this]
  exact hc

/-! ### A parameter with the same fibres -/

section Parameter

variable [TopologicalSpace X]

open Classical in
/-- A continuous function on the image of `g` with values in `[0, 1]` that vanishes on the image
of `[0, p]` and is `1` at `g q`, if there is one; the zero function otherwise. -/
noncomputable def sep (g : I → X) (p q : I) : C(range g, ℝ) :=
  if h : ∃ u : C(range g, ℝ), (∀ s ≤ p, u (rangeFactorization g s) = 0) ∧
      u (rangeFactorization g q) = 1 ∧ ∀ x, u x ∈ Icc (0 : ℝ) 1 then h.choose else 0

/-- The separating function takes its values in `[0, 1]`. -/
theorem sep_mem_Icc (g : I → X) (p q : I) (x : range g) : sep g p q x ∈ Icc (0 : ℝ) 1 := by
  unfold sep
  split_ifs with h
  · exact h.choose_spec.2.2 x
  · simp

/-- If `g q` is not a value of `g` on `[0, p]`, the separating function of `p` and `q` vanishes on
the image of `[0, p]` and is `1` at `g q`: Urysohn's lemma in the image of `g`, which is compact
and Hausdorff. -/
theorem sep_spec [T2Space X] {g : I → X} (hg : Continuous g) {p q : I}
    (hpq : ∀ s ≤ p, g s ≠ g q) :
    (∀ s ≤ p, sep g p q (rangeFactorization g s) = 0) ∧
      sep g p q (rangeFactorization g q) = 1 := by
  have hK : CompactSpace (range g) := isCompact_iff_compactSpace.1 (isCompact_range hg)
  have hgc : Continuous (rangeFactorization g) := hg.subtype_mk fun s => mem_range_self s
  have h0 : IsClosed (rangeFactorization g '' Iic p) :=
    (isClosed_Iic.isCompact.image hgc).isClosed
  have h1 : IsClosed ({rangeFactorization g q} : Set (range g)) := isClosed_singleton
  have hd : Disjoint (rangeFactorization g '' Iic p) {rangeFactorization g q} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨s, hs, hsq⟩
    exact hpq s hs (congrArg Subtype.val hsq)
  obtain ⟨u, hu0, hu1, hu⟩ := exists_continuous_zero_one_of_isClosed h0 h1 hd
  have h : ∃ u : C(range g, ℝ), (∀ s ≤ p, u (rangeFactorization g s) = 0) ∧
      u (rangeFactorization g q) = 1 ∧ ∀ x, u x ∈ Icc (0 : ℝ) 1 :=
    ⟨u, fun s hs => hu0 (mem_image_of_mem _ hs), hu1 rfl, hu⟩
  rw [sep, dif_pos h]
  exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩

/-- The running maximum along `g` of the separating function of `p` and `q`. -/
noncomputable def bump (g : I → X) (p q : I) : I → ℝ :=
  runMax fun s => sep g p q (rangeFactorization g s)

/-- The separating function along `g` is continuous. -/
theorem continuous_sep_comp {g : I → X} (hg : Continuous g) (p q : I) :
    Continuous fun s => sep g p q (rangeFactorization g s) :=
  (sep g p q).continuous.comp (hg.subtype_mk fun s => mem_range_self s)

/-- The running maximum of the separating function along `g` is continuous. -/
theorem continuous_bump {g : I → X} (hg : Continuous g) (p q : I) : Continuous (bump g p q) :=
  continuous_runMax (continuous_sep_comp hg p q)

/-- The running maximum of the separating function along `g` has its values in `[0, 1]`. -/
theorem bump_mem_Icc {g : I → X} (hg : Continuous g) (p q t : I) :
    bump g p q t ∈ Icc (0 : ℝ) 1 :=
  ⟨(sep_mem_Icc g p q _).1.trans (le_runMax (continuous_sep_comp hg p q) (le_refl t)),
    runMax_le fun _ _ => (sep_mem_Icc g p q _).2⟩

/-- The running maximum of the separating function along `g` is non-decreasing. -/
theorem bump_mono {g : I → X} (hg : Continuous g) (p q : I) {s t : I} (hst : s ≤ t) :
    bump g p q s ≤ bump g p q t :=
  runMax_mono (continuous_sep_comp hg p q) hst

/-- If the fibres of `g` are intervals, the running maxima are constant on them. -/
theorem bump_eq_of_eq {g : I → X} (hg : Continuous g)
    (hconv : ∀ s t u : I, s ≤ u → u ≤ t → g s = g t → g u = g s) (p q : I) {s t : I}
    (hst : s ≤ t) (h : g s = g t) : bump g p q s = bump g p q t := by
  refine le_antisymm (bump_mono hg p q hst) (runMax_le fun u hu => ?_)
  rcases le_total u s with hus | hsu
  · exact le_runMax (continuous_sep_comp hg p q) hus
  · have hgu : g u = g s := hconv s t u hsu hu h
    have : rangeFactorization g u = rangeFactorization g s := Subtype.ext hgu
    rw [this]
    exact le_runMax (continuous_sep_comp hg p q) (le_refl s)

/-- If `g q` is not a value of `g` on `[0, p]`, the running maximum for `p` and `q` vanishes up to
`p`. -/
theorem bump_eq_zero [T2Space X] {g : I → X} (hg : Continuous g) {p q : I}
    (hpq : ∀ s ≤ p, g s ≠ g q) {t : I} (ht : t ≤ p) : bump g p q t = 0 :=
  le_antisymm (runMax_le fun s hs => ((sep_spec hg hpq).1 s (le_trans hs ht)).le)
    (bump_mem_Icc hg p q t).1

/-- If `g q` is not a value of `g` on `[0, p]`, the running maximum for `p` and `q` is `1` from
`q` on. -/
theorem bump_eq_one [T2Space X] {g : I → X} (hg : Continuous g) {p q : I}
    (hpq : ∀ s ≤ p, g s ≠ g q) {t : I} (ht : q ≤ t) : bump g p q t = 1 :=
  le_antisymm (bump_mem_Icc hg p q t).2
    ((sep_spec hg hpq).2 ▸ le_runMax (continuous_sep_comp hg p q) ht)

/-- Two points in different fibres of a map `g` whose fibres are intervals are separated by a
pair of points of the dense sequence of the unit interval. -/
theorem exists_denseSeq_between [T2Space X] {g : I → X} (hg : Continuous g)
    (hconv : ∀ s t u : I, s ≤ u → u ≤ t → g s = g t → g u = g s) {s t : I} (hst : s < t)
    (hne : g s ≠ g t) :
    ∃ i j : ℕ, s ≤ TopologicalSpace.denseSeq I i ∧ TopologicalSpace.denseSeq I j ≤ t ∧
      ∀ θ ≤ TopologicalSpace.denseSeq I i, g θ ≠ g (TopologicalSpace.denseSeq I j) := by
  set d := TopologicalSpace.denseSeq I with hd
  have hdense : Dense (range d) := TopologicalSpace.denseRange_denseSeq I
  -- the last point of `[s, t]` in the fibre of `s`
  obtain ⟨b, hb, -⟩ : ∃ b, IsGreatest (Icc s t ∩ {θ | g θ = g s}) b :=
    (isClosed_Icc.inter (isClosed_eq hg continuous_const)).isCompact.exists_isGreatest
      ⟨s, ⟨le_rfl, hst.le⟩, rfl⟩
  have hbt : b < t := lt_of_le_of_ne hb.1.2 fun h => hne (by rw [← hb.2, h])
  -- the first point of `[b, t]` in the fibre of `t`
  obtain ⟨c, hc, hcmin⟩ : ∃ c, IsLeast (Icc b t ∩ {θ | g θ = g t}) c :=
    (isClosed_Icc.inter (isClosed_eq hg continuous_const)).isCompact.exists_isLeast
      ⟨t, ⟨hbt.le, le_rfl⟩, rfl⟩
  have hbc : b < c := lt_of_le_of_ne hc.1.1 fun h => hne (by rw [← hb.2, h, hc.2])
  obtain ⟨_, ⟨i, rfl⟩, hp⟩ := hdense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hbc)
  have hit : d i < t := lt_of_lt_of_le hp.2 hc.1.2
  have hgp : g (d i) ≠ g t := fun h =>
    absurd (hcmin ⟨⟨hp.1.le, hit.le⟩, h⟩) (not_le.2 hp.2)
  have hex : ∃ j, d i < d j ∧ d j < t ∧ g (d j) ≠ g (d i) := by
    by_contra hcon
    simp only [not_exists, not_and, ne_eq, not_not] at hcon
    have hcl : IsClosed {θ | g θ = g (d i)} := isClosed_eq hg continuous_const
    have hsub : Ioo (d i) t ⊆ {θ | g θ = g (d i)} := by
      refine (hdense.open_subset_closure_inter isOpen_Ioo).trans (closure_minimal ?_ hcl)
      rintro _ ⟨⟨h1, h2⟩, j, rfl⟩
      exact hcon j h1 h2
    have ht : t ∈ closure (Ioo (d i) t) := by
      rw [closure_Ioo hit.ne]
      exact right_mem_Icc.2 hit.le
    exact hgp (closure_minimal hsub hcl ht).symm
  obtain ⟨j, hj1, hj2, hj3⟩ := hex
  refine ⟨i, j, hb.1.1.trans hp.1.le, hj2.le, fun θ hθ hθq => ?_⟩
  exact hj3 (by rw [hconv θ (d j) (d i) hθ hj1.le hθq, hθq])

/-- A non-decreasing continuous function on the unit interval that is constant on the fibres of
`g`: a weighted sum of the running maxima for the pairs of points of a dense sequence. -/
noncomputable def param (g : I → X) (t : I) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ n *
    bump g (TopologicalSpace.denseSeq I n.unpair.1) (TopologicalSpace.denseSeq I n.unpair.2) t

/-- The terms of the parameter are non-negative. -/
theorem param_term_nonneg {g : I → X} (hg : Continuous g) (n : ℕ) (t : I) :
    0 ≤ (1 / 2 : ℝ) ^ n *
      bump g (TopologicalSpace.denseSeq I n.unpair.1) (TopologicalSpace.denseSeq I n.unpair.2) t :=
  mul_nonneg (by positivity) (bump_mem_Icc hg _ _ t).1

/-- The `n`-th term of the parameter is at most `2⁻ⁿ`. -/
theorem param_term_le {g : I → X} (hg : Continuous g) (n : ℕ) (t : I) :
    (1 / 2 : ℝ) ^ n *
      bump g (TopologicalSpace.denseSeq I n.unpair.1) (TopologicalSpace.denseSeq I n.unpair.2) t ≤
        (1 / 2 : ℝ) ^ n :=
  mul_le_of_le_one_right (by positivity) (bump_mem_Icc hg _ _ t).2

/-- The series of the parameter converges. -/
theorem summable_param {g : I → X} (hg : Continuous g) (t : I) :
    Summable fun n : ℕ => (1 / 2 : ℝ) ^ n *
      bump g (TopologicalSpace.denseSeq I n.unpair.1) (TopologicalSpace.denseSeq I n.unpair.2) t :=
  Summable.of_nonneg_of_le (fun n => param_term_nonneg hg n t) (fun n => param_term_le hg n t)
    summable_geometric_two

/-- The parameter is continuous. -/
theorem continuous_param {g : I → X} (hg : Continuous g) : Continuous (param g) := by
  refine continuous_tsum (u := fun n : ℕ => (1 / 2 : ℝ) ^ n)
    (fun n => continuous_const.mul (continuous_bump hg _ _)) summable_geometric_two fun n t => ?_
  rw [Real.norm_of_nonneg (param_term_nonneg hg n t)]
  exact param_term_le hg n t

/-- The parameter is non-decreasing. -/
theorem param_mono {g : I → X} (hg : Continuous g) {s t : I} (hst : s ≤ t) :
    param g s ≤ param g t :=
  (summable_param hg s).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (bump_mono hg _ _ hst) (by positivity))
    (summable_param hg t)

/-- If the fibres of `g` are intervals, the parameter is constant on them. -/
theorem param_eq_of_eq {g : I → X} (hg : Continuous g)
    (hconv : ∀ s t u : I, s ≤ u → u ≤ t → g s = g t → g u = g s) {s t : I} (h : g s = g t) :
    param g s = param g t := by
  unfold param
  congr 1
  funext n
  rcases le_total s t with hst | hts
  · rw [bump_eq_of_eq hg hconv _ _ hst h]
  · rw [bump_eq_of_eq hg hconv _ _ hts h.symm]

/-- If the fibres of `g` are intervals, the parameter increases strictly between two points in
different fibres. -/
theorem param_lt [T2Space X] {g : I → X} (hg : Continuous g)
    (hconv : ∀ s t u : I, s ≤ u → u ≤ t → g s = g t → g u = g s) {s t : I} (hst : s < t)
    (hne : g s ≠ g t) : param g s < param g t := by
  obtain ⟨i, j, hsi, hjt, hsep⟩ := exists_denseSeq_between hg hconv hst hne
  refine Summable.tsum_lt_tsum (i := Nat.pair i j)
    (fun n => mul_le_mul_of_nonneg_left (bump_mono hg _ _ hst.le) (by positivity)) ?_
    (summable_param hg s) (summable_param hg t)
  rw [Nat.unpair_pair]
  simp only
  rw [bump_eq_zero hg hsep hsi, bump_eq_one hg hsep hjt]
  simp

/-- A continuous map of the unit interval to a Hausdorff space whose fibres are intervals, and
which is not constant, is an injective path after a change of parameter. -/
theorem exists_injective_of_convex_fibres [T2Space X] {g : I → X} (hg : Continuous g)
    (hconv : ∀ s t u : I, s ≤ u → u ≤ t → g s = g t → g u = g s) (h01 : g 0 ≠ g 1) :
    ∃ γ : Path (g 0) (g 1), Function.Injective γ ∧ range γ ⊆ range g := by
  have hφc := continuous_param hg
  have hφiff : ∀ s t : I, param g s = param g t → g s = g t := by
    intro s t h
    by_contra hne
    rcases lt_trichotomy s t with hst | hst | hst
    · exact (param_lt hg hconv hst hne).ne h
    · exact hne (by rw [hst])
    · exact (param_lt hg hconv hst (Ne.symm hne)).ne h.symm
  have hab : param g 0 < param g 1 := param_lt hg hconv zero_lt_one h01
  have hba : 0 < param g 1 - param g 0 := sub_pos.2 hab
  -- the parameter, rescaled to the unit interval
  have hmem : ∀ t : I, (param g t - param g 0) / (param g 1 - param g 0) ∈ I := fun t =>
    unitInterval.div_mem (sub_nonneg.2 (param_mono hg unitInterval.nonneg')) hba.le
      (sub_le_sub_right (param_mono hg unitInterval.le_one') _)
  set ψ : I → I := fun t => ⟨(param g t - param g 0) / (param g 1 - param g 0), hmem t⟩ with hψ
  have hψc : Continuous ψ :=
    Continuous.subtype_mk ((hφc.sub continuous_const).div_const _) _
  have hψeq : ∀ s t : I, ψ s = ψ t → param g s = param g t := by
    intro s t h
    have h' := congrArg Subtype.val h
    simp only [hψ] at h'
    have := (div_left_inj' hba.ne').1 h'
    linarith
  have hψsurj : Function.Surjective ψ := by
    intro τ
    have hv : param g 0 + τ * (param g 1 - param g 0) ∈ Icc (param g 0) (param g 1) := by
      constructor
      · nlinarith [τ.2.1]
      · nlinarith [τ.2.2]
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 hφc hv
    refine ⟨t, Subtype.ext ?_⟩
    simp only [hψ, ht]
    field_simp
    ring
  have hq : IsQuotientMap ψ := hψc.isClosedMap.isQuotientMap hψc hψsurj
  set γ : I → X := fun τ => g (Function.surjInv hψsurj τ) with hγ
  have hcomp : ∀ t : I, γ (ψ t) = g t := fun t =>
    hφiff _ _ (hψeq _ _ (Function.surjInv_eq hψsurj (ψ t)))
  have hγc : Continuous γ := by
    rw [hq.continuous_iff]
    have : γ ∘ ψ = g := funext hcomp
    rw [this]
    exact hg
  have hψ0 : ψ 0 = 0 := Subtype.ext (by simp [hψ])
  have hψ1 : ψ 1 = 1 := Subtype.ext (by simp [hψ, div_self hba.ne'])
  refine ⟨⟨⟨γ, hγc⟩, (congrArg γ hψ0.symm).trans (hcomp 0),
    (congrArg γ hψ1.symm).trans (hcomp 1)⟩, ?_, ?_⟩
  · intro τ₁ τ₂ h
    have h' : g (Function.surjInv hψsurj τ₁) = g (Function.surjInv hψsurj τ₂) := h
    have := param_eq_of_eq hg hconv h'
    rw [← Function.surjInv_eq hψsurj τ₁, ← Function.surjInv_eq hψsurj τ₂]
    apply Subtype.ext
    simp only [hψ, this]
  · rintro _ ⟨τ, rfl⟩
    exact ⟨_, rfl⟩

end Parameter

end Path.ArcInPath

/-- **A path contains an arc.**  In a Hausdorff space, a path between two distinct points contains
an injective path between the same points: its image lies in the image of the given path. -/
theorem Path.exists_injective_range_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    {x y : X} (γ : Path x y) (hxy : x ≠ y) :
    ∃ γ' : Path x y, Function.Injective γ' ∧ range γ' ⊆ range γ := by
  obtain ⟨g, hg, hg0, hg1, hrange, hconv⟩ := Path.ArcInPath.exists_convex_fibres γ.continuous
  have h0 : g 0 = x := hg0.trans γ.source
  have h1 : g 1 = y := hg1.trans γ.target
  obtain ⟨γ', hinj, hsub⟩ := Path.ArcInPath.exists_injective_of_convex_fibres hg hconv
    (by rw [h0, h1]; exact hxy)
  refine ⟨γ'.cast h0.symm h1.symm, fun a b h => hinj (by simpa using h), ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hrange (hsub ⟨t, by simp⟩)
