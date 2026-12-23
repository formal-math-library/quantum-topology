/-
Isotopy extension for tangles: a smooth family of tangles with fixed end points that is transverse
to the top and bottom faces of the box is induced by an ambient isotopy of space that fixes the
boundary of the box, and conversely such an ambient isotopy moves a tangle through a smooth family
with fixed end points.
-/
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.IsotopyExtension.Ambient

/-!
# Isotopy extension for tangles

The isotopy of tangles in `Canon.Tangle.Isotopy` is a smooth one-parameter family of tangles with
fixed end points. This file compares it with ambient isotopies of `ℝ³` that fix the boundary of
the box `[0, w] × [-1, 1] × [0, h]` pointwise.

* `TangleB.closedBox w h`: the closed box, with its interior `TangleB.openBox w h` and its frontier.
* `TangleB.exists_isAmbientIsotopyRel_of_isSmoothFamily`: a smooth family of tangles with fixed end
  points, all of whose members meet the top and bottom faces transversely, is induced by an ambient
  isotopy relative to the closed box: the stage at time `1` carries the tangle at time `0` to the
  tangle at time `1`, parameter by parameter.
* `TangleB.ambientImage`: the image of a tangle under a smooth map that is an embedding on the box
  and fixes its frontier.
* `TangleB.fixedEndIsotopic_of_ambient`, `TangleB.fixedEndIsotopic_of_isAmbientIsotopyRel`: a tangle
  and its image under the final stage of an isotopy of the box that fixes the boundary are
  fixed-end isotopic.
* `TangleB.exists_transverse_family_iff_exists_isAmbientIsotopyRel`: for a tangle transverse to
  the faces, being joined to another tangle by a fixed-end family of transverse tangles is the
  same as being carried to it by an ambient isotopy relative to the box, up to changes of
  parametrisation. `TangleB.fixedEndIsotopic_iff_exists_isAmbientIsotopyRel` is the case of
  tangles without arcs, where fixed-end isotopy itself is characterised.

An ambient isotopy that fixes the faces pointwise cannot turn a horizontal tangent vector at an
end point, so families through tangles with tangent ends are not covered.
-/

open Set Function Metric
open scoped ContDiff NNReal Topology

namespace TangleB

/-- The closed box `[0, w] × [-1, 1] × [0, h]` of a tangle of width `w` and height `h`. -/
def closedBox (w h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc (0 : ℝ) w ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) h)

/-- Membership in the closed box, coordinate by coordinate. -/
theorem mem_closedBox {w h : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ closedBox w h ↔ 0 ≤ p.1 ∧ p.1 ≤ w ∧ -1 ≤ p.2.1 ∧ p.2.1 ≤ 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h := by
  simp only [closedBox, mem_prod, mem_Icc]
  tauto

/-- The closed box is a closed subset of space. -/
theorem isClosed_closedBox (w h : ℝ) : IsClosed (closedBox w h) :=
  isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)

/-- The interior of the closed box is the open box. -/
theorem interior_closedBox (w h : ℝ) : interior (closedBox w h) = openBox w h := by
  ext p
  simp only [closedBox, interior_prod_eq, interior_Icc, mem_prod, mem_Ioo, openBox, mem_ofPred_eq]
  tauto

/-- The open box lies in the closed box. -/
theorem openBox_subset_closedBox (w h : ℝ) : openBox w h ⊆ closedBox w h := by
  rw [← interior_closedBox]
  exact interior_subset

/-- The frontier of the closed box consists of its points outside the open box. -/
theorem frontier_closedBox (w h : ℝ) : frontier (closedBox w h) = closedBox w h \ openBox w h := by
  rw [frontier, (isClosed_closedBox w h).closure_eq, interior_closedBox]

/-- The two lines that carry the end points of tangles lie on the frontier of the closed box. -/
theorem endLines_subset_frontier {w h : ℝ} (hh : 0 < h) :
    endLines w h ⊆ frontier (closedBox w h) := by
  intro p hp
  rw [frontier_closedBox]
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨mem_closedBox.mpr ⟨h1.le, h2.le, by rw [h3]; norm_num, by rw [h3]; norm_num, ?_, ?_⟩, ?_⟩
  · rcases h4 with h4 | h4
    · rw [h4]
    · rw [h4]
      exact hh.le
  · rcases h4 with h4 | h4
    · rw [h4]
      exact hh.le
    · rw [h4]
  · intro hcon
    obtain ⟨-, -, -, -, h5, h6⟩ := hcon
    rcases h4 with h4 | h4 <;> (rw [h4] at h5 h6; linarith)

variable {a c : ℕ}

/-- The closed curves of a tangle take the same value at parameters that differ by an integer. -/
theorem circle_add_int (T : TangleB a c) (j : Fin c) (t : ℝ) (m : ℤ) :
    T.circle j (t + m) = T.circle j t := by
  have := (T.circle_periodic j).int_mul m t
  rwa [mul_one] at this

/-- The arcs and closed curves of a family of tangles as one family of curves. -/
def familyCurve (F : ℝ → TangleB a c) : Fin a ⊕ Fin c → ℝ → ℝ → ℝ × ℝ × ℝ
  | Sum.inl i => fun s t => (F s).arc i t
  | Sum.inr j => fun s t => (F s).circle j t

/-- The parameter sets of the curves of a tangle: the unit interval for arcs, the whole line for
closed curves. -/
def familyDomain : Fin a ⊕ Fin c → Set ℝ
  | Sum.inl _ => Icc 0 1
  | Sum.inr _ => univ

/-- The curves of a tangle are separated: near a point of an arc there are no points of the
tangle except those of the same arc with nearby parameters. -/
theorem arc_separated (T : TangleB a c) (i : Fin a) {t₁ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (T.arc i t₁), (∀ i', ∀ t' ∈ Icc (0 : ℝ) 1, T.arc i' t' ∈ U → i' = i ∧ |t' - t₁| < ε) ∧
      ∀ j t', T.circle j t' ∉ U := by
  let C : Set (ℝ × ℝ × ℝ) := (⋃ i' ∈ {i' : Fin a | i' ≠ i}, T.arc i' '' Icc (0 : ℝ) 1) ∪
    (T.arc i '' (Icc (0 : ℝ) 1 \ Ioo (t₁ - ε) (t₁ + ε))) ∪ ⋃ j, range (T.circle j)
  have hC : IsCompact C := by
    refine (IsCompact.union ?_ ?_).union ?_
    · exact (Set.toFinite _).isCompact_biUnion
        (fun i' _ => isCompact_Icc.image (T.arc_contDiff i').continuous)
    · exact (isCompact_Icc.diff isOpen_Ioo).image (T.arc_contDiff i).continuous
    · exact isCompact_iUnion fun j =>
        (T.circle_periodic j).compact_of_continuous one_ne_zero (T.circle_contDiff j).continuous
  have hx₁ : T.arc i t₁ ∉ C := by
    rintro ((h | h) | h)
    · simp only [mem_iUnion, mem_image] at h
      obtain ⟨i', hi', t', ht', heq⟩ := h
      exact hi' (T.arc_injective i' i t' ht' t₁ ht₁ heq).1
    · obtain ⟨t', ⟨ht', hnot⟩, heq⟩ := h
      have := (T.arc_injective i i t' ht' t₁ ht₁ heq).2
      rw [this] at hnot
      exact hnot ⟨by linarith, by linarith⟩
    · simp only [mem_iUnion, mem_range] at h
      obtain ⟨j, t', heq⟩ := h
      exact T.arc_ne_circle i j t₁ ht₁ t' heq.symm
  refine ⟨Cᶜ, hC.isClosed.isOpen_compl.mem_nhds hx₁, ?_, ?_⟩
  · intro i' t' ht' hU
    have hi' : i' = i := by
      by_contra hne
      refine hU (Or.inl (Or.inl ?_))
      simp only [mem_iUnion, mem_image]
      exact ⟨i', hne, t', ht', rfl⟩
    refine ⟨hi', ?_⟩
    by_contra hnot
    subst hi'
    refine hU (Or.inl (Or.inr ⟨t', ⟨ht', fun hmem => hnot ?_⟩, rfl⟩))
    rw [abs_lt]
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  · intro j t' hU
    exact hU (Or.inr (mem_iUnion.mpr ⟨j, mem_range_self t'⟩))

/-- The curves of a tangle are separated: near a point of a closed curve there are no points of
the tangle except those of the same closed curve with nearby parameters, up to integers. -/
theorem circle_separated (T : TangleB a c) (j : Fin c) (t₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (T.circle j t₁), (∀ i, ∀ t' ∈ Icc (0 : ℝ) 1, T.arc i t' ∉ U) ∧
      ∀ j' t', T.circle j' t' ∈ U → j' = j ∧ ∃ m : ℤ, |t' - m - t₁| < ε := by
  obtain ⟨η, hη0, hηε, hη4⟩ : ∃ η : ℝ, 0 < η ∧ η < ε ∧ η ≤ 1 / 4 :=
    ⟨min (ε / 2) (1 / 4), by positivity, lt_of_le_of_lt (min_le_left _ _) (by linarith),
      min_le_right _ _⟩
  let C : Set (ℝ × ℝ × ℝ) := (⋃ i, T.arc i '' Icc (0 : ℝ) 1) ∪
    (⋃ j' ∈ {j' : Fin c | j' ≠ j}, range (T.circle j')) ∪
    (T.circle j '' Icc (t₁ + η) (t₁ + 1 - η))
  have hC : IsCompact C := by
    refine (IsCompact.union ?_ ?_).union ?_
    · exact isCompact_iUnion fun i => isCompact_Icc.image (T.arc_contDiff i).continuous
    · exact (Set.toFinite _).isCompact_biUnion (fun j' _ =>
        (T.circle_periodic j').compact_of_continuous one_ne_zero (T.circle_contDiff j').continuous)
    · exact isCompact_Icc.image (T.circle_contDiff j).continuous
  have hx₁ : T.circle j t₁ ∉ C := by
    rintro ((h | h) | h)
    · simp only [mem_iUnion, mem_image] at h
      obtain ⟨i, t', ht', heq⟩ := h
      exact T.arc_ne_circle i j t' ht' t₁ heq
    · simp only [mem_iUnion, mem_range] at h
      obtain ⟨j', hj', t', heq⟩ := h
      exact hj' (T.circle_eq_imp heq).1
    · obtain ⟨t', ht', heq⟩ := h
      obtain ⟨-, m, hm⟩ := T.circle_eq_imp heq
      have h1 : (0 : ℝ) < m := by linarith [ht'.1]
      have h2 : (m : ℝ) < 1 := by linarith [ht'.2]
      have h3 : (0 : ℤ) < m := by exact_mod_cast h1
      have h4 : m < (1 : ℤ) := by exact_mod_cast h2
      omega
  refine ⟨Cᶜ, hC.isClosed.isOpen_compl.mem_nhds hx₁, ?_, ?_⟩
  · intro i t' ht' hU
    exact hU (Or.inl (Or.inl (mem_iUnion.mpr ⟨i, t', ht', rfl⟩)))
  · intro j' t' hU
    have hj' : j' = j := by
      by_contra hne
      refine hU (Or.inl (Or.inr ?_))
      simp only [mem_iUnion, mem_range]
      exact ⟨j', hne, t', rfl⟩
    refine ⟨hj', ?_⟩
    subst hj'
    let m : ℤ := ⌊t' - (t₁ - η)⌋
    have hm1 : (m : ℝ) ≤ t' - (t₁ - η) := Int.floor_le _
    have hm2 : t' - (t₁ - η) < m + 1 := Int.lt_floor_add_one _
    refine ⟨m, ?_⟩
    by_contra hnot
    have hge : t₁ + η ≤ t' - m := by
      by_contra hlt
      refine hnot ?_
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩
    refine hU (Or.inr ⟨t' - m, ⟨hge, by linarith⟩, ?_⟩)
    have := T.circle_add_int j' (t' - m) m
    rw [sub_add_cancel] at this
    exact this.symm

/-- The third coordinate of `ℝ × ℝ × ℝ`, the height, as a continuous linear functional. -/
noncomputable def heightCLM : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The height functional returns the third coordinate. -/
theorem heightCLM_apply (p : ℝ × ℝ × ℝ) : heightCLM p = p.2.2 := rfl

/-- Near an end point of a tangle, the frontier of the box lies in the horizontal plane through
that end point. -/
theorem eventually_frontier_height_eq {w h : ℝ} (hh : 0 < h) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ endLines w h) :
    ∀ᶠ x in 𝓝 p, x ∈ frontier (closedBox w h) → heightCLM x = heightCLM p := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hopen : IsOpen {x : ℝ × ℝ × ℝ | 0 < x.1 ∧ x.1 < w ∧ -1 < x.2.1 ∧ x.2.1 < 1 ∧
      |x.2.2 - p.2.2| < h} := by
    refine (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).inter ?_)))
    exact isOpen_lt (((continuous_snd.comp continuous_snd).sub continuous_const).abs)
      continuous_const
  have hmem : p ∈ {x : ℝ × ℝ × ℝ | 0 < x.1 ∧ x.1 < w ∧ -1 < x.2.1 ∧ x.2.1 < 1 ∧
      |x.2.2 - p.2.2| < h} := by
    refine ⟨h1, h2, by rw [h3]; norm_num, by rw [h3]; norm_num, ?_⟩
    simpa using hh
  filter_upwards [hopen.mem_nhds hmem] with x hx hfr
  rw [frontier_closedBox] at hfr
  obtain ⟨hxc, hxo⟩ := hfr
  rw [mem_closedBox] at hxc
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  have hz : x.2.2 = 0 ∨ x.2.2 = h := by
    by_contra hcon
    rw [not_or] at hcon
    refine hxo ⟨x1, x2, x3, x4, lt_of_le_of_ne hxc.2.2.2.2.1 (Ne.symm hcon.1),
      lt_of_le_of_ne hxc.2.2.2.2.2 hcon.2⟩
  rw [heightCLM_apply, heightCLM_apply]
  rw [abs_lt] at x5
  rcases hz with hz | hz <;> rcases h4 with h4 | h4
  · rw [hz, h4]
  · exfalso
    rw [hz, h4] at x5
    linarith [x5.1]
  · exfalso
    rw [hz, h4] at x5
    linarith [x5.2]
  · rw [hz, h4]

/-- Isotopy extension for tangles transverse to the faces of the box. Let `F` be a smooth family
of tangles with fixed end points such that at every time both ends of every arc are transverse to
the top and bottom faces, which is to say that the height component of the velocity does not
vanish there. Then there is an ambient isotopy of `ℝ³` relative to the box of the tangles, fixing
the boundary of the box pointwise, whose stage at time `1` carries `F 0` to `F 1` parameter by
parameter. -/
theorem exists_isAmbientIsotopyRel_of_isSmoothFamily (F : ℝ → TangleB a c) (hF : IsSmoothFamily F)
    (hfix : HasFixedEnds F)
    (htr : ∀ s i, (deriv ((F s).arc i) 0).2.2 ≠ 0 ∧ (deriv ((F s).arc i) 1).2.2 ≠ 0) :
    ∃ H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      IsotopyExtension.IsAmbientIsotopyRel (closedBox (F 0).width (F 0).height) H ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, H 1 ((F 0).arc i t) = (F 1).arc i t) ∧
      ∀ j t, H 1 ((F 0).circle j t) = (F 1).circle j t := by
  obtain ⟨hw, hh, harc, hcirc⟩ := hF
  have hfix' : ∀ s s' i, (F s).arc i 0 = (F s').arc i 0 ∧ (F s).arc i 1 = (F s').arc i 1 := by
    intro s s' i
    exact ⟨(hfix s i).1.trans (hfix s' i).1.symm, (hfix s i).2.trans (hfix s' i).2.symm⟩
  have key := IsotopyExtension.exists_isAmbientIsotopyRel_of_family
    (isClosed_closedBox (F 0).width (F 0).height) (familyDomain (a := a) (c := c))
    (familyCurve F) ?_ ?_ ?_ ?_
  · obtain ⟨H, hH, hcarry⟩ := key
    exact ⟨H, hH, fun i t ht => hcarry (Sum.inl i) t ht,
      fun j t => hcarry (Sum.inr j) t (mem_univ t)⟩
  · rintro (i | j)
    · exact harc i
    · exact hcirc j
  · intro s₀
    refine isCompact_iUnion ?_
    rintro (i | j)
    · exact isCompact_Icc.image ((F s₀).arc_contDiff i).continuous
    · have : familyCurve F (Sum.inr j) s₀ '' familyDomain (a := a) (c := c) (Sum.inr j) =
          range ((F s₀).circle j) := image_univ
      rw [this]
      exact ((F s₀).circle_periodic j).compact_of_continuous one_ne_zero
        ((F s₀).circle_contDiff j).continuous
  · rintro s₀ (i | j) t₁ ht₁ ε hε
    · obtain ⟨U, hU, hUarc, hUcirc⟩ := (F s₀).arc_separated i ht₁ hε
      refine ⟨U, hU, ?_⟩
      rintro (i' | j') t' ht' hmem
      · obtain ⟨hi', hlt⟩ := hUarc i' t' ht' hmem
        subst hi'
        exact ⟨t', hlt, fun s => rfl⟩
      · exact absurd hmem (hUcirc j' t')
    · obtain ⟨U, hU, hUarc, hUcirc⟩ := (F s₀).circle_separated j t₁ hε
      refine ⟨U, hU, ?_⟩
      rintro (i' | j') t' ht' hmem
      · exact absurd hmem (hUarc i' t' ht')
      · obtain ⟨hj', m, hlt⟩ := hUcirc j' t' hmem
        subst hj'
        refine ⟨t' - m, hlt, fun s => ?_⟩
        have := (F s).circle_add_int j' (t' - m) m
        rw [sub_add_cancel] at this
        exact this
  · rintro s₀ (i | j) t₁ ht₁
    · by_cases hint : t₁ ∈ Ioo (0 : ℝ) 1
      · left
        refine ⟨(F s₀).arc_deriv_ne_zero i t₁ ht₁, ?_⟩
        have hmem := (F s₀).arc_mem_openBox i t₁ hint
        rw [hw s₀, hh s₀, ← interior_closedBox] at hmem
        intro hfr
        exact hfr.2 hmem
      · right
        have hend : t₁ = 0 ∨ t₁ = 1 := by
          rcases ht₁ with ⟨h0, h1⟩
          by_contra hcon
          rw [not_or] at hcon
          exact hint ⟨lt_of_le_of_ne h0 (Ne.symm hcon.1), lt_of_le_of_ne h1 hcon.2⟩
        refine ⟨heightCLM, ?_, ?_, ?_⟩
        · rcases hend with rfl | rfl
          · exact (htr s₀ i).1
          · exact (htr s₀ i).2
        · have hp : (F s₀).arc i t₁ ∈ endLines (F 0).width (F 0).height := by
            rw [← hw s₀, ← hh s₀]
            rcases hend with rfl | rfl
            · exact (F s₀).arc_zero_mem i
            · exact (F s₀).arc_one_mem i
          exact eventually_frontier_height_eq (F 0).height_pos hp
        · intro s
          rcases hend with rfl | rfl
          · exact (hfix' s s₀ i).1
          · exact (hfix' s s₀ i).2
    · left
      refine ⟨(F s₀).circle_deriv_ne_zero j t₁, ?_⟩
      have hmem := (F s₀).circle_mem_openBox j t₁
      rw [hw s₀, hh s₀, ← interior_closedBox] at hmem
      intro hfr
      exact hfr.2 hmem

/-- The points of the arcs of a tangle lie in its closed box. -/
theorem arc_mem_closedBox (T : TangleB a c) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T.arc i t ∈ closedBox T.width T.height := by
  by_cases hint : t ∈ Ioo (0 : ℝ) 1
  · exact openBox_subset_closedBox _ _ (T.arc_mem_openBox i t hint)
  · have hend : t = 0 ∨ t = 1 := by
      rcases ht with ⟨h0, h1⟩
      by_contra hcon
      rw [not_or] at hcon
      exact hint ⟨lt_of_le_of_ne h0 (Ne.symm hcon.1), lt_of_le_of_ne h1 hcon.2⟩
    rcases hend with rfl | rfl
    · exact frontier_subset_closure.trans (isClosed_closedBox _ _).closure_subset
        (endLines_subset_frontier T.height_pos (T.arc_zero_mem i))
    · exact frontier_subset_closure.trans (isClosed_closedBox _ _).closure_subset
        (endLines_subset_frontier T.height_pos (T.arc_one_mem i))

/-- The points of the closed curves of a tangle lie in its closed box. -/
theorem circle_mem_closedBox (T : TangleB a c) (j : Fin c) (t : ℝ) :
    T.circle j t ∈ closedBox T.width T.height :=
  openBox_subset_closedBox _ _ (T.circle_mem_openBox j t)

/-- A map that is injective on the closed box, maps it into itself and fixes its frontier
pointwise maps the open box into itself. -/
theorem mapsTo_openBox_of_injOn {w h : ℝ} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hinj : InjOn Φ (closedBox w h)) (hmaps : MapsTo Φ (closedBox w h) (closedBox w h))
    (hfr : ∀ x ∈ frontier (closedBox w h), Φ x = x) : MapsTo Φ (openBox w h) (openBox w h) := by
  intro x hx
  have hxc : x ∈ closedBox w h := openBox_subset_closedBox w h hx
  by_contra hcon
  have hΦfr : Φ x ∈ frontier (closedBox w h) := by
    rw [frontier_closedBox]
    exact ⟨hmaps hxc, hcon⟩
  have h1 : Φ (Φ x) = Φ x := hfr _ hΦfr
  have h2 : Φ x = x := hinj (hmaps hxc) hxc h1
  rw [h2, frontier_closedBox] at hΦfr
  exact hΦfr.2 hx

/-- The image of a tangle under a smooth map `Φ` of `ℝ³` that is injective on the box of the
tangle, maps the box into itself, has injective derivative at the points of the box and fixes
the frontier of the box pointwise: all arcs and closed curves are composed with `Φ`. -/
def ambientImage (T : TangleB a c) (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hΦ : ContDiff ℝ ∞ Φ)
    (hinj : InjOn Φ (closedBox T.width T.height))
    (hmaps : MapsTo Φ (closedBox T.width T.height) (closedBox T.width T.height))
    (hder : ∀ x ∈ closedBox T.width T.height, ∀ v, fderiv ℝ Φ x v = 0 → v = 0)
    (hfr : ∀ x ∈ frontier (closedBox T.width T.height), Φ x = x) : TangleB a c where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  arc i t := Φ (T.arc i t)
  circle j t := Φ (T.circle j t)
  arc_contDiff i := hΦ.comp (T.arc_contDiff i)
  circle_contDiff j := hΦ.comp (T.circle_contDiff j)
  circle_periodic j t := by
    change Φ (T.circle j (t + 1)) = Φ (T.circle j t)
    rw [T.circle_periodic j t]
  arc_deriv_ne_zero i t ht := by
    have h1 : HasDerivAt (T.arc i) (deriv (T.arc i) t) t :=
      (((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt
    have h2 : HasFDerivAt Φ (fderiv ℝ Φ (T.arc i t)) (T.arc i t) :=
      ((hΦ.differentiable (by simp)) _).hasFDerivAt
    have h3 : deriv (fun t => Φ (T.arc i t)) t = fderiv ℝ Φ (T.arc i t) (deriv (T.arc i) t) :=
      (h2.comp_hasDerivAt t h1).deriv
    rw [h3]
    intro hzero
    exact T.arc_deriv_ne_zero i t ht (hder _ (T.arc_mem_closedBox i ht) _ hzero)
  circle_deriv_ne_zero j t := by
    have h1 : HasDerivAt (T.circle j) (deriv (T.circle j) t) t :=
      (((T.circle_contDiff j).differentiable (by simp)) t).hasDerivAt
    have h2 : HasFDerivAt Φ (fderiv ℝ Φ (T.circle j t)) (T.circle j t) :=
      ((hΦ.differentiable (by simp)) _).hasFDerivAt
    have h3 : deriv (fun t => Φ (T.circle j t)) t =
        fderiv ℝ Φ (T.circle j t) (deriv (T.circle j) t) :=
      (h2.comp_hasDerivAt t h1).deriv
    rw [h3]
    intro hzero
    exact T.circle_deriv_ne_zero j t (hder _ (T.circle_mem_closedBox j t) _ hzero)
  arc_injective i i' t ht t' ht' heq :=
    T.arc_injective i i' t ht t' ht'
      (hinj (T.arc_mem_closedBox i ht) (T.arc_mem_closedBox i' ht') heq)
  circle_injective j j' t ht t' ht' heq :=
    T.circle_injective j j' t ht t' ht'
      (hinj (T.circle_mem_closedBox j t) (T.circle_mem_closedBox j' t') heq)
  arc_ne_circle i j t ht t' heq :=
    T.arc_ne_circle i j t ht t'
      (hinj (T.arc_mem_closedBox i ht) (T.circle_mem_closedBox j t') heq)
  arc_mem_openBox i t ht := mapsTo_openBox_of_injOn hinj hmaps hfr (T.arc_mem_openBox i t ht)
  circle_mem_openBox j t := mapsTo_openBox_of_injOn hinj hmaps hfr (T.circle_mem_openBox j t)
  arc_zero_mem i := by
    rw [hfr _ (endLines_subset_frontier T.height_pos (T.arc_zero_mem i))]
    exact T.arc_zero_mem i
  arc_one_mem i := by
    rw [hfr _ (endLines_subset_frontier T.height_pos (T.arc_one_mem i))]
    exact T.arc_one_mem i

/-- An isotopy of the box that fixes its boundary carries a tangle through a fixed-end isotopy.
Let `H u`, `u ∈ ℝ`, be a jointly smooth family of maps of `ℝ³` with `H 0` the identity such that
for `0 ≤ u ≤ 1` the map `H u` is injective on the box of `T`, maps the box into itself, has
injective derivative at the points of the box and fixes the frontier of the box pointwise. If
`T'` is the image of `T` under `H 1`, then `T` and `T'` are fixed-end isotopic. -/
theorem fixedEndIsotopic_of_ambient (T T' : TangleB a c) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hH : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2)) (h0 : ∀ x, H 0 x = x)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (H u) (closedBox T.width T.height))
    (hmaps : ∀ u ∈ Icc (0 : ℝ) 1,
      MapsTo (H u) (closedBox T.width T.height) (closedBox T.width T.height))
    (hder : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBox T.width T.height, ∀ v,
      fderiv ℝ (H u) x v = 0 → v = 0)
    (hfr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier (closedBox T.width T.height), H u x = x)
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arc i t = H 1 (T.arc i t))
    (hcirc : ∀ j t, T'.circle j t = H 1 (T.circle j t)) : T.FixedEndIsotopic T' := by
  have hσ : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hHu : ∀ u, ContDiff ℝ ∞ (H u) := by
    intro u
    have : H u = (fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) ∘ (fun x => (u, x)) := rfl
    rw [this]
    exact hH.comp (contDiff_const.prodMk contDiff_id)
  let F : ℝ → TangleB a c := fun s =>
    T.ambientImage (H (Real.smoothTransition s)) (hHu _) (hinj _ (hσ s)) (hmaps _ (hσ s))
      (hder _ (hσ s)) (hfr _ (hσ s))
  have hFarc : ∀ s i t, (F s).arc i t = H (Real.smoothTransition s) (T.arc i t) :=
    fun s i t => rfl
  have hFcirc : ∀ s j t, (F s).circle j t = H (Real.smoothTransition s) (T.circle j t) :=
    fun s j t => rfl
  refine ⟨F, ⟨fun s => rfl, fun s => rfl, fun i => ?_, fun j => ?_⟩, fun s i => ?_, ?_, ?_⟩
  · exact hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      ((T.arc_contDiff i).comp contDiff_snd))
  · exact hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      ((T.circle_contDiff j).comp contDiff_snd))
  · have hz := endLines_subset_frontier T.height_pos (T.arc_zero_mem i)
    have ho := endLines_subset_frontier T.height_pos (T.arc_one_mem i)
    rw [hFarc, hFarc, hFarc, hFarc, hfr _ (hσ s) _ hz, hfr _ (hσ 0) _ hz, hfr _ (hσ s) _ ho,
      hfr _ (hσ 0) _ ho]
    exact ⟨rfl, rfl⟩
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j t => ?_)
    · rw [hFarc, Real.smoothTransition.zero, h0]
    · rw [hFcirc, Real.smoothTransition.zero, h0]
  · refine isReparam_of_eqOn hw hh (fun i t ht => ?_) (fun j t => ?_)
    · rw [hFarc, Real.smoothTransition.one, harc i t ht]
    · rw [hFcirc, Real.smoothTransition.one, hcirc j t]

/-- An ambient isotopy of `ℝ³` relative to the box of a tangle `T`, in the sense of
`IsotopyExtension.IsAmbientIsotopyRel`, carries `T` through a fixed-end isotopy to its image
under the final stage. -/
theorem fixedEndIsotopic_of_isAmbientIsotopyRel (T T' : TangleB a c)
    (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hH : IsotopyExtension.IsAmbientIsotopyRel (closedBox T.width T.height) H)
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arc i t = H 1 (T.arc i t))
    (hcirc : ∀ j t, T'.circle j t = H 1 (T.circle j t)) : T.FixedEndIsotopic T' := by
  obtain ⟨hsmooth, h0, hstage⟩ := hH
  have hHu : ∀ u, ContDiff ℝ ∞ (H u) := by
    intro u
    have : H u = (fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) ∘ (fun x => (u, x)) := rfl
    rw [this]
    exact hsmooth.comp (contDiff_const.prodMk contDiff_id)
  refine fixedEndIsotopic_of_ambient T T' H hsmooth h0 (fun u _ => ?_) (fun u _ => (hstage u).2.2.1)
    (fun u _ x _ v hv => ?_) (fun u _ => (hstage u).2.1) hw hh harc hcirc
  · obtain ⟨⟨K, -, hl, -⟩, -⟩ := hstage u
    exact hl.injective.injOn
  · obtain ⟨⟨K, hK, hl, -⟩, -⟩ := hstage u
    have h1 : HasFDerivAt (H u) (fderiv ℝ (H u) x) x :=
      (((hHu u).differentiable (by simp)) x).hasFDerivAt
    have h2 : HasFDerivAt K (fderiv ℝ K (H u x)) (H u x) :=
      ((hK.differentiable (by simp)) _).hasFDerivAt
    have h3 : HasFDerivAt (K ∘ H u) ((fderiv ℝ K (H u x)).comp (fderiv ℝ (H u) x)) x :=
      h2.comp x h1
    have h4 : K ∘ H u = id := funext hl
    rw [h4] at h3
    have h5 := h3.unique (hasFDerivAt_id x)
    have h6 : (fderiv ℝ K (H u x)) (fderiv ℝ (H u) x v) = v := by
      have := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) => L v) h5
      simpa using this
    rw [hv] at h6
    simpa using h6.symm

/-! ### The relations -/

/-- Every stage of an ambient isotopy is smooth. -/
theorem contDiff_stage_of_isAmbientIsotopyRel {B : Set (ℝ × ℝ × ℝ)}
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hH : IsotopyExtension.IsAmbientIsotopyRel B H) (u : ℝ) :
    ContDiff ℝ ∞ (H u) := by
  have : H u = (fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) ∘ (fun x => (u, x)) := rfl
  rw [this]
  exact hH.1.comp (contDiff_const.prodMk contDiff_id)

/-- The derivative of a stage of an ambient isotopy is injective at every point. -/
theorem fderiv_stage_injective_of_isAmbientIsotopyRel {B : Set (ℝ × ℝ × ℝ)}
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hH : IsotopyExtension.IsAmbientIsotopyRel B H) (u : ℝ)
    (x v : ℝ × ℝ × ℝ) (hv : fderiv ℝ (H u) x v = 0) : v = 0 := by
  obtain ⟨⟨K, hK, hl, -⟩, -⟩ := hH.2.2 u
  have h1 : HasFDerivAt (H u) (fderiv ℝ (H u) x) x :=
    (((contDiff_stage_of_isAmbientIsotopyRel hH u).differentiable (by simp)) x).hasFDerivAt
  have h2 : HasFDerivAt K (fderiv ℝ K (H u x)) (H u x) :=
    ((hK.differentiable (by simp)) _).hasFDerivAt
  have h3 : HasFDerivAt (K ∘ H u) ((fderiv ℝ K (H u x)).comp (fderiv ℝ (H u) x)) x :=
    h2.comp x h1
  have h4 : K ∘ H u = id := funext hl
  rw [h4] at h3
  have h5 := h3.unique (hasFDerivAt_id x)
  have h6 : (fderiv ℝ K (H u x)) (fderiv ℝ (H u) x v) = v := by
    have := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) => L v) h5
    simpa using this
  rw [hv] at h6
  simpa using h6.symm

/-- The image of a tangle under a stage of an ambient isotopy relative to its box. -/
noncomputable def stageImage (T : TangleB a c) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hH : IsotopyExtension.IsAmbientIsotopyRel (closedBox T.width T.height) H) (u : ℝ) :
    TangleB a c :=
  T.ambientImage (H u) (contDiff_stage_of_isAmbientIsotopyRel hH u)
    ((hH.2.2 u).1.choose_spec.2.1.injective.injOn) (hH.2.2 u).2.2.1
    (fun x _ v hv => fderiv_stage_injective_of_isAmbientIsotopyRel hH u x v hv) (hH.2.2 u).2.1

/-- Composing two tangles that differ by a change of parametrisation with the same map of space
gives tangles that differ by the same change of parametrisation. -/
theorem IsReparam.of_comp {T T' T₁ T₁' : TangleB a c} (h : T.IsReparam T')
    (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hw : T₁.width = T₁'.width) (hh : T₁.height = T₁'.height)
    (harc : ∀ i t, T₁.arc i t = Φ (T.arc i t)) (hcirc : ∀ j t, T₁.circle j t = Φ (T.circle j t))
    (harc' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T₁'.arc i t = Φ (T'.arc i t))
    (hcirc' : ∀ j t, T₁'.circle j t = Φ (T'.circle j t)) : T₁.IsReparam T₁' := by
  obtain ⟨σ, τ, φ, ψ, h⟩ := h
  refine ⟨σ, τ, φ, ψ, IsReparamVia.of_forall hw hh (fun i => ?_) (fun j => ?_)⟩
  · refine ⟨h.arc_diffeo i, h.arc_zero i, h.arc_one i, fun t ht => ?_⟩
    rw [harc' (σ i) t ht, h.arc_eq i ht, harc]
  · refine ⟨h.circle_diffeo j, h.circle_add_one j, fun t => ?_⟩
    rw [hcirc' (τ j) t, h.circle_eq j t, hcirc]

/-- Isotopy extension for tangles, for the relation: if a smooth family of tangles with fixed end
points, all of whose members meet the top and bottom faces transversely, joins `T` to `T'` up to
changes of parametrisation, then the final stage of some ambient isotopy relative to the box
carries `T` to a reparametrisation of `T'`. -/
theorem exists_isAmbientIsotopyRel_of_isReparam (T T' : TangleB a c) (F : ℝ → TangleB a c)
    (hF : IsSmoothFamily F) (hfix : HasFixedEnds F) (h0 : T.IsReparam (F 0))
    (h1 : (F 1).IsReparam T')
    (htr : ∀ s i, (deriv ((F s).arc i) 0).2.2 ≠ 0 ∧ (deriv ((F s).arc i) 1).2.2 ≠ 0) :
    ∃ H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      IsotopyExtension.IsAmbientIsotopyRel (closedBox T.width T.height) H ∧
      ∃ T₁ : TangleB a c, T₁.width = T.width ∧ T₁.height = T.height ∧
        (∀ i t, T₁.arc i t = H 1 (T.arc i t)) ∧ (∀ j t, T₁.circle j t = H 1 (T.circle j t)) ∧
        T₁.IsReparam T' := by
  obtain ⟨H, hH, harc, hcirc⟩ := exists_isAmbientIsotopyRel_of_isSmoothFamily F hF hfix htr
  rw [← h0.width_eq, ← h0.height_eq] at hH
  refine ⟨H, hH, T.stageImage H hH 1, rfl, rfl, fun i t => rfl, fun j t => rfl, ?_⟩
  refine IsReparam.trans (h0.of_comp (H 1) ?_ ?_ (fun i t => rfl) (fun j t => rfl)
    (fun i t ht => (harc i t ht).symm) (fun j t => (hcirc j t).symm)) h1
  · exact h0.width_eq.trans (hF.width_eq 0 1)
  · exact h0.height_eq.trans (hF.height_eq 0 1)

/-- If the final stage of an ambient isotopy relative to the box of `T` carries `T` to a
reparametrisation of `T'`, then `T` and `T'` are fixed-end isotopic. -/
theorem fixedEndIsotopic_of_isAmbientIsotopyRel_of_isReparam (T T₁ T' : TangleB a c)
    (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hH : IsotopyExtension.IsAmbientIsotopyRel (closedBox T.width T.height) H)
    (hw : T₁.width = T.width) (hh : T₁.height = T.height)
    (harc : ∀ i t, T₁.arc i t = H 1 (T.arc i t)) (hcirc : ∀ j t, T₁.circle j t = H 1 (T.circle j t))
    (h : T₁.IsReparam T') : T.FixedEndIsotopic T' :=
  (fixedEndIsotopic_of_isAmbientIsotopyRel T T₁ H hH hw.symm hh.symm (fun i t _ => harc i t)
    hcirc).trans h.fixedEndIsotopic

/-- For tangles without arcs, that is, links in the box, fixed-end isotopy is ambient isotopy
relative to the box, up to changes of parametrisation. -/
theorem fixedEndIsotopic_iff_exists_isAmbientIsotopyRel (T T' : TangleB 0 c) :
    T.FixedEndIsotopic T' ↔ ∃ H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      IsotopyExtension.IsAmbientIsotopyRel (closedBox T.width T.height) H ∧
      ∃ T₁ : TangleB 0 c, T₁.width = T.width ∧ T₁.height = T.height ∧
        (∀ j t, T₁.circle j t = H 1 (T.circle j t)) ∧ T₁.IsReparam T' := by
  constructor
  · rintro ⟨F, hF, hfix, h0, h1⟩
    obtain ⟨H, hH, T₁, hw, hh, -, hcirc, hT₁⟩ :=
      exists_isAmbientIsotopyRel_of_isReparam T T' F hF hfix h0 h1 (fun s i => i.elim0)
    exact ⟨H, hH, T₁, hw, hh, hcirc, hT₁⟩
  · rintro ⟨H, hH, T₁, hw, hh, hcirc, hT₁⟩
    exact fixedEndIsotopic_of_isAmbientIsotopyRel_of_isReparam T T₁ T' H hH hw hh
      (fun i => i.elim0) hcirc hT₁


/-- A point of the end lines of the box stays on the frontier of the box when it is moved a
little in a horizontal direction. -/
theorem eventually_add_smul_mem_frontier {w h : ℝ} (hh : 0 < h) {p e : ℝ × ℝ × ℝ}
    (hp : p ∈ endLines w h) (he : e.2.2 = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, p + t • e ∈ frontier (closedBox w h) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hc1 : ContinuousAt (fun t : ℝ => p.1 + t * e.1) 0 := by fun_prop
  have hc2 : ContinuousAt (fun t : ℝ => t * e.2.1) 0 := by fun_prop
  have e1 : ∀ᶠ t : ℝ in 𝓝 0, 0 < p.1 + t * e.1 :=
    hc1.eventually (lt_mem_nhds (by simpa using h1))
  have e2 : ∀ᶠ t : ℝ in 𝓝 0, p.1 + t * e.1 < w :=
    hc1.eventually (gt_mem_nhds (by simpa using h2))
  have e3 : ∀ᶠ t : ℝ in 𝓝 0, -1 < t * e.2.1 :=
    hc2.eventually (lt_mem_nhds (by simp))
  have e4 : ∀ᶠ t : ℝ in 𝓝 0, t * e.2.1 < 1 :=
    hc2.eventually (gt_mem_nhds (by simp))
  filter_upwards [e1, e2, e3, e4] with t t1 t2 t3 t4
  rw [frontier_closedBox]
  have hz : (p + t • e).2.2 = p.2.2 := by simp [he]
  have hx : (p + t • e).1 = p.1 + t * e.1 := by simp
  have hy : (p + t • e).2.1 = t * e.2.1 := by simp [h3]
  refine ⟨mem_closedBox.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hx]
    exact t1.le
  · rw [hx]
    exact t2.le
  · rw [hy]
    exact t3.le
  · rw [hy]
    exact t4.le
  · rw [hz]
    rcases h4 with h4 | h4 <;> rw [h4]
    exact hh.le
  · rw [hz]
    rcases h4 with h4 | h4 <;> rw [h4]
    exact hh.le
  · rintro ⟨-, -, -, -, h5, h6⟩
    rw [hz] at h5 h6
    rcases h4 with h4 | h4 <;> rw [h4] at h5 h6 <;> linarith

/-- The derivative of a map of space that fixes the frontier of the box pointwise fixes the
horizontal vectors at the points of the end lines. -/
theorem fderiv_apply_of_snd_snd_eq_zero {w h : ℝ} (hh : 0 < h) {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {p e : ℝ × ℝ × ℝ} (hp : p ∈ endLines w h) (hΦ : DifferentiableAt ℝ Φ p)
    (hfr : ∀ x ∈ frontier (closedBox w h), Φ x = x) (he : e.2.2 = 0) : fderiv ℝ Φ p e = e := by
  have hl : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add p
    simpa using this
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ p) ((fun t : ℝ => p + t • e) 0) := by
    simpa using hΦ.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => Φ (p + t • e)) (fderiv ℝ Φ p e) 0 :=
    hΦ'.comp_hasDerivAt 0 hl
  have heq : (fun t : ℝ => Φ (p + t • e)) =ᶠ[𝓝 0] fun t : ℝ => p + t • e := by
    filter_upwards [eventually_add_smul_mem_frontier hh hp he] with t ht
    exact hfr _ ht
  exact (hcomp.congr_of_eventuallyEq heq.symm).unique hl

/-- A map of space that fixes the frontier of the box pointwise and whose derivative at a point
of the end lines is injective carries the vectors at this point that are transverse to the faces
of the box to transverse vectors. -/
theorem fderiv_snd_snd_ne_zero {w h : ℝ} (hh : 0 < h) {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {p : ℝ × ℝ × ℝ} (hp : p ∈ endLines w h) (hΦ : DifferentiableAt ℝ Φ p)
    (hfr : ∀ x ∈ frontier (closedBox w h), Φ x = x)
    (hinj : ∀ v, fderiv ℝ Φ p v = 0 → v = 0) {v : ℝ × ℝ × ℝ} (hv : v.2.2 ≠ 0) :
    (fderiv ℝ Φ p v).2.2 ≠ 0 := by
  intro hzero
  have h1 : fderiv ℝ Φ p (fderiv ℝ Φ p v) = fderiv ℝ Φ p v :=
    fderiv_apply_of_snd_snd_eq_zero hh hp hΦ hfr hzero
  have h2 : fderiv ℝ Φ p (fderiv ℝ Φ p v - v) = 0 := by
    rw [map_sub, h1, sub_self]
  have h3 := hinj _ h2
  have h4 : fderiv ℝ Φ p v = v := sub_eq_zero.mp h3
  rw [h4] at hzero
  exact hv hzero


/-- The velocity of the image of an arc under a stage of an ambient isotopy. -/
theorem deriv_stageImage_arc (T : TangleB a c) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hH : IsotopyExtension.IsAmbientIsotopyRel (closedBox T.width T.height) H) (u : ℝ)
    (i : Fin a) (t : ℝ) :
    deriv ((T.stageImage H hH u).arc i) t = fderiv ℝ (H u) (T.arc i t) (deriv (T.arc i) t) := by
  have h1 : HasDerivAt (T.arc i) (deriv (T.arc i) t) t :=
    (((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt
  have h2 : HasFDerivAt (H u) (fderiv ℝ (H u) (T.arc i t)) (T.arc i t) :=
    (((contDiff_stage_of_isAmbientIsotopyRel hH u).differentiable (by simp)) _).hasFDerivAt
  exact (h2.comp_hasDerivAt t h1).deriv

/-- Fixed-end isotopy through tangles that meet the faces transversely is ambient isotopy
relative to the box. Let the arcs of `T` be transverse to the top and bottom faces at their end
points. Then a smooth family of tangles with fixed end points, all transverse to the faces, joins
`T` to `T'` up to changes of parametrisation if and only if the final stage of an ambient isotopy
relative to the box of `T` carries `T` to a reparametrisation of `T'`. -/
theorem exists_transverse_family_iff_exists_isAmbientIsotopyRel (T T' : TangleB a c)
    (hT : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) :
    (∃ F : ℝ → TangleB a c, IsSmoothFamily F ∧ HasFixedEnds F ∧
      (∀ s i, (deriv ((F s).arc i) 0).2.2 ≠ 0 ∧ (deriv ((F s).arc i) 1).2.2 ≠ 0) ∧
      T.IsReparam (F 0) ∧ (F 1).IsReparam T') ↔
    ∃ H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      IsotopyExtension.IsAmbientIsotopyRel (closedBox T.width T.height) H ∧
      ∃ T₁ : TangleB a c, T₁.width = T.width ∧ T₁.height = T.height ∧
        (∀ i t, T₁.arc i t = H 1 (T.arc i t)) ∧ (∀ j t, T₁.circle j t = H 1 (T.circle j t)) ∧
        T₁.IsReparam T' := by
  constructor
  · rintro ⟨F, hF, hfix, htr, h0, h1⟩
    exact exists_isAmbientIsotopyRel_of_isReparam T T' F hF hfix h0 h1 htr
  · rintro ⟨H, hH, T₁, hw, hh, harc, hcirc, hT₁⟩
    have hfr : ∀ u, ∀ x ∈ frontier (closedBox T.width T.height), H u x = x :=
      fun u => (hH.2.2 u).2.1
    have hz : ∀ i, T.arc i 0 ∈ frontier (closedBox T.width T.height) := fun i =>
      endLines_subset_frontier T.height_pos (T.arc_zero_mem i)
    have ho : ∀ i, T.arc i 1 ∈ frontier (closedBox T.width T.height) := fun i =>
      endLines_subset_frontier T.height_pos (T.arc_one_mem i)
    refine ⟨fun s => T.stageImage H hH (Real.smoothTransition s),
      ⟨fun s => rfl, fun s => rfl, fun i => ?_, fun j => ?_⟩, fun s i => ?_, fun s i => ?_, ?_, ?_⟩
    · exact hH.1.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        ((T.arc_contDiff i).comp contDiff_snd))
    · exact hH.1.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        ((T.circle_contDiff j).comp contDiff_snd))
    · show H _ (T.arc i 0) = H _ (T.arc i 0) ∧ H _ (T.arc i 1) = H _ (T.arc i 1)
      rw [hfr _ _ (hz i), hfr _ _ (hz i), hfr _ _ (ho i), hfr _ _ (ho i)]
      exact ⟨rfl, rfl⟩
    · have hd : ∀ x, DifferentiableAt ℝ (H (Real.smoothTransition s)) x := fun x =>
        ((contDiff_stage_of_isAmbientIsotopyRel hH _).differentiable (by simp)) x
      rw [deriv_stageImage_arc, deriv_stageImage_arc]
      exact ⟨fderiv_snd_snd_ne_zero T.height_pos (T.arc_zero_mem i) (hd _) (hfr _)
          (fun v hv => fderiv_stage_injective_of_isAmbientIsotopyRel hH _ _ v hv) (hT i).1,
        fderiv_snd_snd_ne_zero T.height_pos (T.arc_one_mem i) (hd _) (hfr _)
          (fun v hv => fderiv_stage_injective_of_isAmbientIsotopyRel hH _ _ v hv) (hT i).2⟩
    · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j t => ?_)
      · show H _ (T.arc i t) = T.arc i t
        rw [Real.smoothTransition.zero, hH.2.1]
      · show H _ (T.circle j t) = T.circle j t
        rw [Real.smoothTransition.zero, hH.2.1]
    · refine IsReparam.trans (isReparam_of_eqOn hw.symm hh.symm (fun i t _ => ?_)
        (fun j t => ?_)) hT₁
      · show T₁.arc i t = H _ (T.arc i t)
        rw [Real.smoothTransition.one, harc]
      · show T₁.circle j t = H _ (T.circle j t)
        rw [Real.smoothTransition.one, hcirc]

end TangleB
