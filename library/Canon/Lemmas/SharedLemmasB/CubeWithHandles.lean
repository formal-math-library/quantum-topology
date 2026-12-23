import Canon.Lemmas.FiniteTypeFoundations.StandardHandlebody
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurfaceType
import Canon.Lemmas.Surface.SquareCircle
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeUnion

/-!
# The frontier of the cube with handles

The handlebody of `FiniteTypeFoundations.standardHandlebody g` is a cube with `g` solid half tubes
on its top face. Its frontier consists of the standard surface of genus `g` with one boundary
circle and of the sides and the bottom of the cube, which form a disc.

## Main results

* `SharedLemmasB.CubeWithHandles.frontier_standardHandlebody`: the two parts of the frontier.
* `SharedLemmasB.CubeWithHandles.isOfType_frontier`: the frontier is a closed surface of genus `g`.
-/

open Set Metric Topology TopManifold

noncomputable section

namespace SharedLemmasB.CubeWithHandles

open FiniteTypeFoundations

/-- The sides and the bottom of the cube. -/
def caseFaces : Set Space := {q | q ∈ lowerBox ∧ (max |q 0| |q 1| = 1 ∨ q 2 = -2)}

variable {g : ℕ}

/-- Interior points of the handlebody lie inside the walls and above the bottom. -/
theorem bounds_of_mem_interior {q : Space} (h : q ∈ interior (standardHandlebody g)) :
    |q 0| < 1 ∧ |q 1| < 1 ∧ -2 < q 2 := by
  have key (i : Fin 3) {K : Set ℝ} (hK : ∀ p ∈ standardHandlebody g, p i ∈ K) :
      q i ∈ interior K := by
    have hi : IsOpenMap (EuclideanSpace.proj i : Space →L[ℝ] ℝ) :=
      ContinuousLinearMap.isOpenMap _ fun t => ⟨EuclideanSpace.single i t, by simp⟩
    exact interior_maximal (image_subset_iff.2 fun p hp => hK p (interior_subset hp))
      (hi _ isOpen_interior) (mem_image_of_mem _ h)
  have h0 := key 0 (K := Icc (-1) 1) fun p hp => abs_le.1 hp.1
  have h1 := key 1 (K := Icc (-1) 1) fun p hp => abs_le.1 hp.2.1
  have h2 := key 2 (K := Ici (-2)) fun p hp => by
    rcases hp.2.2 with h | h
    · exact h.1
    · exact (by norm_num : (-2 : ℝ) ≤ 0).trans h.1
  rw [interior_Icc] at h0 h1
  rw [interior_Ici] at h2
  exact ⟨abs_lt.2 h0, abs_lt.2 h1, h2⟩

/-- Points inside a solid tube above the cube are interior points. -/
theorem mem_interior_of_coreDistSq_lt {q : Space} (h2 : 0 ≤ q 2) {i : Fin g}
    (hi : coreDistSq g i q < (1 / 12) ^ 2) : q ∈ interior (standardHandlebody g) := by
  have hX := abs_handleCoord_le_of_coreDistSq_le hi.le
  have hy := (bounds_of_coreDistSq_le hi.le).2.2
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [(isOpen_lt (continuous_coreDistSq i) continuous_const).mem_nhds hi,
    (isOpen_lt (EuclideanSpace.proj (0 : Fin 3)).continuous.abs continuous_const).mem_nhds
      (show |q 0| < 1 from abs_zero_lt_one (i := i) (by linarith)),
    (isOpen_lt (EuclideanSpace.proj (1 : Fin 3)).continuous.abs continuous_const).mem_nhds
      (show |q 1| < 1 by linarith),
    (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).mem_nhds
      (show -2 < q 2 by linarith)] with p hp hp0 hp1 hp2
  rcases le_total 0 (p 2) with h' | h'
  · exact ⟨le_of_lt hp0, le_of_lt hp1, Or.inr ⟨h', i, le_of_lt hp⟩⟩
  · exact ⟨le_of_lt hp0, le_of_lt hp1, Or.inl ⟨le_of_lt hp2, h'⟩⟩

/-- The standard surface consists of frontier points. -/
theorem standardSurface_subset_frontier (g : ℕ) :
    standardSurface g ⊆ frontier (standardHandlebody g) := by
  intro q hq
  rw [(isClosed_standardHandlebody g).frontier_eq]
  refine ⟨standardSurface_subset_standardHandlebody g hq, fun h => ?_⟩
  have hb := standardSurface_subset_boundary g (mem_range_self ⟨q, hq⟩)
  obtain ⟨Φ, hΦ⟩ := TopManifold.exists_chart_of_mem_nhds (p := handlebodyInclusion g ⟨q, hq⟩)
    finrank_euclideanSpace_fin (mem_interior_iff_mem_nhds.1 h)
  exact notMem_boundary_of_mem_source Φ hΦ hb

/-- The frontier of the cube with handles is the standard surface with the sides and the bottom of
the cube. -/
theorem frontier_standardHandlebody (g : ℕ) :
    frontier (standardHandlebody g) = standardSurface g ∪ caseFaces := by
  apply Subset.antisymm
  · intro q hq
    rw [(isClosed_standardHandlebody g).frontier_eq] at hq
    obtain ⟨⟨h0, h1, h⟩, hi⟩ := hq
    rcases lt_or_ge (q 2) 0 with h2 | h2
    · have hb : q 2 ∈ Icc (-2 : ℝ) 0 := h.resolve_right fun h => h.1.not_gt h2
      refine Or.inr ⟨⟨h0, h1, hb⟩, ?_⟩
      by_contra hc
      push Not at hc
      refine hi (interior_maximal (fun p hp => ?_) isOpen_lowerBoxInterior
        (show q ∈ lowerBoxInterior from ?_))
      · exact ⟨hp.1.le, hp.2.1.le, Or.inl ⟨hp.2.2.1.le, hp.2.2.2.le⟩⟩
      · have h3 := lt_of_le_of_ne (max_le h0 h1) hc.1
        exact ⟨(le_max_left _ _).trans_lt h3, (le_max_right _ _).trans_lt h3,
          lt_of_le_of_ne hb.1 hc.2.symm, h2⟩
    · have hall (i) : (1 / 12) ^ 2 ≤ coreDistSq g i q :=
        not_lt.1 fun h => hi (mem_interior_of_coreDistSq_lt h2 h)
      refine Or.inl ⟨h0, h1, h2, ?_⟩
      rcases h with h | ⟨-, i, h⟩
      · exact Or.inl ⟨le_antisymm h.2 h2, hall⟩
      · exact Or.inr ⟨i, le_antisymm h (hall i)⟩
  · refine union_subset (standardSurface_subset_frontier g) fun q hq => ?_
    rw [(isClosed_standardHandlebody g).frontier_eq]
    refine ⟨⟨hq.1.1, hq.1.2.1, Or.inl hq.1.2.2⟩, fun h => ?_⟩
    obtain ⟨h0, h1, h2⟩ := bounds_of_mem_interior h
    rcases hq.2 with h | h
    · exact (max_lt h0 h1).ne h
    · exact h2.ne' h

/-- The distance from the middle of the square, cut off below at a third. -/
def reach (p : Space) : ℝ := max (max |p 0| |p 1|) (1 / 3)

/-- The map of the square onto the sides and the bottom of the cube along the rays from a point
over the middle of the square. -/
def caseMap (p : Space) : Space := !₂[p 0 / reach p, p 1 / reach p, 1 - 1 / reach p]

/-- The cut off distance is positive. -/
theorem reach_pos (p : Space) : 0 < reach p := lt_max_of_lt_right (by norm_num)

/-- The square is carried into the sides and the bottom. -/
theorem caseMap_mem {p : Space} (hp : p ∈ standardSurface 0) : caseMap p ∈ caseFaces := by
  have h := reach_pos p
  have h1 : reach p ≤ 1 := max_le (max_le hp.1 hp.2.1) (by norm_num)
  have h3 : 1 / 3 ≤ reach p := le_max_right _ _
  have hM : max |p 0| |p 1| ≤ reach p := le_max_left _ _
  have h4 : 1 ≤ 1 / reach p := (le_div_iff₀ h).2 (by linarith)
  have h5 : 1 / reach p ≤ 3 := (div_le_iff₀ h).2 (by linarith)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · show |p 0 / reach p| ≤ 1
    rw [abs_div, abs_of_pos h, div_le_one h]
    exact (le_max_left _ _).trans hM
  · show |p 1 / reach p| ≤ 1
    rw [abs_div, abs_of_pos h, div_le_one h]
    exact (le_max_right _ _).trans hM
  · show -2 ≤ 1 - 1 / reach p
    linarith
  · show 1 - 1 / reach p ≤ 0
    linarith
  · show max |p 0 / reach p| |p 1 / reach p| = 1 ∨ 1 - 1 / reach p = -2
    rcases max_choice (max |p 0| |p 1|) (1 / 3) with e | e
    · refine Or.inl ?_
      rw [abs_div, abs_div, abs_of_pos h, max_div_div_right h.le]
      exact (div_eq_one_iff_eq h.ne').2 e.symm
    · refine Or.inr ?_
      rw [show reach p = 1 / 3 from e]
      norm_num

/-- The square is the surface without handles. -/
theorem mem_standardSurface_zero {p : Space} :
    p ∈ standardSurface 0 ↔ |p 0| ≤ 1 ∧ |p 1| ≤ 1 ∧ p 2 = 0 := by
  refine ⟨fun ⟨h0, h1, _, h⟩ => ⟨h0, h1, ?_⟩, fun ⟨h0, h1, h2⟩ =>
    ⟨h0, h1, h2.ge, Or.inl ⟨h2, fun i => i.elim0⟩⟩⟩
  rcases h with h | ⟨i, -⟩
  exacts [h.1, i.elim0]

/-- The map of the square is injective. -/
theorem injOn_caseMap : InjOn caseMap (standardSurface 0) := by
  intro p hp q hq h
  have h0 : p 0 / reach p = q 0 / reach q := congrArg (fun x : Space => x 0) h
  have h1 : p 1 / reach p = q 1 / reach q := congrArg (fun x : Space => x 1) h
  have h2 : 1 - 1 / reach p = 1 - 1 / reach q := congrArg (fun x : Space => x 2) h
  have e : reach p = reach q := by simpa using sub_right_injective h2
  rw [e] at h0 h1
  ext i
  fin_cases i
  · exact (div_left_inj' (reach_pos q).ne').1 h0
  · exact (div_left_inj' (reach_pos q).ne').1 h1
  · exact (mem_standardSurface_zero.1 hp).2.2.trans (mem_standardSurface_zero.1 hq).2.2.symm

/-- The map of the square covers the sides and the bottom. -/
theorem exists_caseMap_eq {q : Space} (hq : q ∈ caseFaces) :
    ∃ p ∈ standardSurface 0, caseMap p = q := by
  obtain ⟨⟨h0, h1, h2, h3⟩, h⟩ := hq
  have hd : 1 ≤ 1 - q 2 := by linarith
  have hd0 : 0 < 1 - q 2 := by linarith
  let p : Space := !₂[q 0 / (1 - q 2), q 1 / (1 - q 2), 0]
  have hr : reach p = 1 / (1 - q 2) := by
    show max (max |q 0 / (1 - q 2)| |q 1 / (1 - q 2)|) (1 / 3) = _
    rw [abs_div, abs_div, abs_of_pos hd0, max_div_div_right hd0.le]
    rcases h with h | h
    · rw [h, max_eq_left (one_div_le_one_div_of_le hd0 (by linarith))]
    · rw [h, max_eq_right]
      · norm_num
      · norm_num
        linarith [max_le h0 h1]
  refine ⟨p, mem_standardSurface_zero.2 ⟨?_, ?_, rfl⟩, ?_⟩
  · show |q 0 / (1 - q 2)| ≤ 1
    rw [abs_div, abs_of_pos hd0, div_le_one hd0]
    linarith
  · show |q 1 / (1 - q 2)| ≤ 1
    rw [abs_div, abs_of_pos hd0, div_le_one hd0]
    linarith
  · ext i
    rw [caseMap, hr]
    fin_cases i
    · show q 0 / (1 - q 2) / (1 / (1 - q 2)) = q 0
      field_simp
    · show q 1 / (1 - q 2) / (1 / (1 - q 2)) = q 1
      field_simp
    · show 1 - 1 / (1 / (1 - q 2)) = q 2
      rw [one_div_one_div]
      ring

/-- The map of the square fixes its rim. -/
theorem caseMap_of_max_eq_one {p : Space} (h : max |p 0| |p 1| = 1) (h2 : p 2 = 0) :
    caseMap p = p := by
  have hr : reach p = 1 := by rw [reach, h]; norm_num
  ext i
  rw [caseMap, hr]
  fin_cases i
  · show p 0 / 1 = p 0
    rw [div_one]
  · show p 1 / 1 = p 1
    rw [div_one]
  · show 1 - 1 / 1 = p 2
    rw [h2]; norm_num

/-- The sides and the bottom form a disc. -/
def caseHomeomorph : standardSurface 0 ≃ₜ caseFaces :=
  have : CompactSpace (standardSurface 0) :=
    isCompact_iff_compactSpace.1 (isCompact_standardSurface 0)
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun p : standardSurface 0 => (⟨caseMap p, caseMap_mem p.2⟩ : caseFaces))
    ⟨fun p q h => Subtype.ext (injOn_caseMap p.2 q.2 (congrArg Subtype.val h)), fun q => by
      obtain ⟨p, hp, h⟩ := exists_caseMap_eq q.2
      exact ⟨⟨p, hp⟩, Subtype.ext h⟩⟩)
    (Continuous.subtype_mk (by
      have h (p : standardSurface 0) : reach p ≠ 0 := (reach_pos p).ne'
      unfold caseMap
      unfold reach at h ⊢
      fun_prop (disch := exact h _)) _)

/-- A circle running along the rim of the square. -/
theorem exists_rim : ∃ γ : Circle → Space, Continuous γ ∧ Function.Injective γ ∧
    range γ = {q | max |q 0| |q 1| = 1 ∧ q 2 = 0} := by
  obtain ⟨e⟩ := Surface.SquareCircle.nonempty_homeomorph
  refine ⟨fun c => !₂[(e c : ℝ × ℝ).1, (e c : ℝ × ℝ).2, 0], by fun_prop, fun a b h => ?_, ?_⟩
  · refine e.injective (Subtype.ext (Prod.ext ?_ ?_))
    · exact congrArg (fun x : Space => x 0) h
    · exact congrArg (fun x : Space => x 1) h
  · ext q
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨mem_sphere_zero_iff_norm.1 (e c).2, rfl⟩
    · rintro ⟨h, h2⟩
      refine ⟨e.symm ⟨(q 0, q 1), mem_sphere_zero_iff_norm.2 h⟩, ?_⟩
      ext i
      fin_cases i <;> simp [h2]

/-- **The frontier of the cube with `g` handles is a closed surface of genus `g`.** -/
theorem isOfType_frontier (g : ℕ) :
    Surface.IsOfType (frontier (standardHandlebody g)) g 0 0 := by
  obtain ⟨γ, hγ, hγi, hγr⟩ := exists_rim
  have hp (n : ℕ) (x : standardSurface n) (hx : (x : Space) ∈ range γ) :
      ¬Surface.IsPlanarAt x :=
    (Set.ext_iff.1 ((boundary_standardSurface n).symm.trans
      (isOfType_standardSurface n).topManifold_boundary_eq_setOf_not_isPlanarAt) x).1
      (hγr.le hx).1
  have h := (isOfType_standardSurface g).union_of_inter_eq_range
    ((isOfType_standardSurface 0).of_homeomorph caseHomeomorph) hγ hγi ?_ (hp g) fun x hx => ?_
  · rw [frontier_standardHandlebody]
    exact h
  · rw [hγr]
    ext q
    constructor
    · rintro ⟨hq, ⟨-, -, h2⟩, h | h⟩
      · exact ⟨h, le_antisymm h2.2 hq.2.2.1⟩
      · linarith [hq.2.2.1]
    · rintro ⟨h, h2⟩
      have h0 : |q 0| ≤ 1 := (le_max_left _ _).trans h.le
      have h1 : |q 1| ≤ 1 := (le_max_right _ _).trans h.le
      refine ⟨⟨h0, h1, h2.ge, Or.inl ⟨h2, fun i => ?_⟩⟩, ⟨h0, h1, by rw [h2]; simp⟩, Or.inl h⟩
      refine not_lt.1 fun hi => (max_lt (abs_zero_lt_one (i := i) ?_) ?_).ne h
      · exact (abs_handleCoord_le_of_coreDistSq_le hi.le).trans_lt (by norm_num)
      · exact (bounds_of_coreDistSq_le hi.le).2.2.trans_lt (by norm_num)
  · obtain ⟨h, h2⟩ := hγr.le hx
    have hq : (x : Space) ∈ standardSurface 0 := mem_standardSurface_zero.2
      ⟨(le_max_left _ _).trans h.le, (le_max_right _ _).trans h.le, h2⟩
    have e : caseHomeomorph ⟨x, hq⟩ = x := Subtype.ext (caseMap_of_max_eq_one h h2)
    rw [← e, Surface.isPlanarAt_homeomorph_iff]
    exact hp 0 _ hx

end SharedLemmasB.CubeWithHandles
