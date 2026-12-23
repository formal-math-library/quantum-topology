/-
Descending tangles over a disc, with the strands run in either order.
-/
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Expanded
import Canon.Published5.DescendingTangle

/-!
# Descending tangles in the slices of a cobordism

Over a disc of the plane `Published5.IsDescendingListing` runs through the strands of a tangle so
that of two points over one point the first is the higher.  `LinkCobordism.IsDescendingListing` asks
this of the slice of a cobordism with the later point higher, and lets a strand touch the rim of the
disc.  Running the strands backwards in the opposite order changes one condition on the heights into
the other; in a column, where the slices cross the rim transversally, no strand touches the rim
between its ends, so the two notions agree.

## Main results

* `Links5.isDescendingListing_reversed`: the strands run backwards satisfy the other condition.
* `Links5.isDescendingListing_iff`: in a column the two notions of listing agree.
* `Links5.isDescendingOver_iff`: in a column the same slices are descending over the disc, with the
  same number of closed strands.
-/

open Set Metric Topology Canon
open Icc (mem_iff_one_sub_mem)

namespace Links5

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b t : ℝ} {m : ℕ}
  {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The square of the distance from the point `c` to the place over which a point lies. -/
def rimSquare (c : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2

/-- The distance in the plane, squared. -/
theorem dist_vertProj_sq (x : EuclideanSpace ℝ (Fin 3)) :
    dist (Diagram.vertProj x) !₂[c.1, c.2] ^ 2 = rimSquare c x := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Diagram.vertProj, rimSquare, Real.dist_eq, sq_abs]

/-- The points over the closed disc. -/
theorem vertProj_mem_closedBall_iff (hr : 0 ≤ r) {x : EuclideanSpace ℝ (Fin 3)} :
    Diagram.vertProj x ∈ closedBall !₂[c.1, c.2] r ↔ rimSquare c x ≤ r ^ 2 := by
  rw [mem_closedBall, ← dist_vertProj_sq, sq_le_sq₀ dist_nonneg hr]

/-- The points over the open disc. -/
theorem vertProj_mem_ball_iff (hr : 0 ≤ r) {x : EuclideanSpace ℝ (Fin 3)} :
    Diagram.vertProj x ∈ ball !₂[c.1, c.2] r ↔ rimSquare c x < r ^ 2 := by
  rw [mem_ball, ← dist_vertProj_sq, sq_lt_sq₀ dist_nonneg hr]

/-- The points over the rim. -/
theorem vertProj_mem_sphere_iff (hr : 0 ≤ r) {x : EuclideanSpace ℝ (Fin 3)} :
    Diagram.vertProj x ∈ sphere !₂[c.1, c.2] r ↔ rimSquare c x = r ^ 2 := by
  rw [mem_sphere, ← dist_vertProj_sq, sq_eq_sq₀ dist_nonneg hr]

/-- The strands, each run backwards, in the opposite order. -/
def reversed (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin m) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  γ i.rev (1 - s)

/-- Reversing the strands twice changes nothing. -/
theorem reversed_reversed (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) :
    reversed (reversed γ) = γ := by
  funext i s
  simp [reversed]

/-- Continuous strands stay continuous when they are run backwards. -/
theorem continuousOn_reversed (h : ∀ i, ContinuousOn (γ i) (Icc 0 1)) (i : Fin m) :
    ContinuousOn (reversed γ i) (Icc 0 1) :=
  (h i.rev).comp (by fun_prop) fun _ => mem_iff_one_sub_mem.1

/-- Strands that are run backwards cover the same points. -/
theorem iUnion_image_reversed : ⋃ i, reversed γ i '' Icc 0 1 = ⋃ i, γ i '' Icc 0 1 := by
  have h : ∀ γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3),
      ⋃ i, reversed γ i '' Icc 0 1 ⊆ ⋃ i, γ i '' Icc 0 1 := fun γ =>
    iUnion_subset fun i => by
      rintro _ ⟨s, hs, rfl⟩
      exact mem_iUnion.2 ⟨i.rev, 1 - s, mem_iff_one_sub_mem.1 hs, rfl⟩
  refine (h γ).antisymm ?_
  conv_lhs => rw [← reversed_reversed γ]
  exact h _

/-- **Strands that descend in the sense of `Published5` ascend when they are run backwards in the
opposite order.** -/
theorem isDescendingListing_reversed (hr : 0 ≤ r)
    (h : Published5.IsDescendingListing (T.slice t) !₂[c.1, c.2] r γ) :
    T.IsDescendingListing t c r {i | γ i.rev 0 = γ i.rev 1} (reversed γ) where
  continuousOn := continuousOn_reversed h.continuousOn
  cover := by
    rw [iUnion_image_reversed, h.iUnion_image]
    ext x
    exact and_congr_right fun _ => (vertProj_mem_closedBall_iff hr).symm
  eq_imp i j s hs u hu e := by
    obtain ⟨h1, h2⟩ := h.eq_of_eq _ _ _ (mem_iff_one_sub_mem.1 hs) _ (mem_iff_one_sub_mem.1 hu) e
    have h3 := Fin.rev_injective h1
    subst h3
    refine ⟨rfl, ?_⟩
    rcases h2 with h2 | ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact .inl (by linarith)
    · refine .inr ⟨?_, .inr ⟨by linarith, by linarith⟩⟩
      simpa [reversed, h2, h3] using e
    · refine .inr ⟨?_, .inl ⟨by linarith, by linarith⟩⟩
      simpa [reversed, h2, h3] using e.symm
  closed_eq i hi := by simpa [reversed] using (Finset.mem_filter_univ i |>.1 hi).symm
  rim i hi s hs := by
    have h1 := (h.ends i.rev).resolve_right fun h2 => hi (Finset.mem_filter_univ i |>.2 h2.1)
    rcases hs with rfl | rfl
    · simpa [reversed, rimSquare] using (vertProj_mem_sphere_iff hr).1 h1.2.2
    · simpa [reversed, rimSquare] using (vertProj_mem_sphere_iff hr).1 h1.2.1
  later_higher i j s hs u hu hlt e hne := by
    refine h.descending _ _ _ (mem_iff_one_sub_mem.1 hu) _ (mem_iff_one_sub_mem.1 hs) ?_ ?_ hne.symm
    · exact hlt.imp Fin.rev_lt_rev.2 fun h1 => ⟨by rw [h1.1], by linarith [h1.2]⟩
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      ext k
      fin_cases k
      · exact e1.symm
      · exact e2.symm

/-- In a column the distance from the centre is a coordinate of the slice near a point over the
rim. -/
theorem exists_injOn_rimSquare (hcol : T.IsColumn c r a b) (ht : t ∈ Icc a b)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ T.slice t) (hrim : rimSquare c x = r ^ 2) :
    ∃ U ∈ 𝓝 x, InjOn (rimSquare c) (T.slice t ∩ U) := by
  let g : SpaceTime → ℝ × ℝ := fun q => (q.2, rimSquare c q.1)
  have hg : ContDiff ℝ 1 g := by
    unfold g rimSquare
    fun_prop
  have hexp := T.isExpandedNear_of_tangentSpan (p := (x, t)) hx hg fun v hv h => by
    have h1 : ∀ (i : Fin 3) (d : ℝ), HasFDerivAt (fun q : SpaceTime => q.1 i - d)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ ℝ)) (x, t) :=
      fun i d => ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (ContinuousLinearMap.fst ℝ _ ℝ)).hasFDerivAt.sub_const d
    have h2 : HasFDerivAt g _ (x, t) :=
      hasFDerivAt_snd.prodMk (((h1 0 c.1).pow 2).add ((h1 1 c.2).pow 2))
    rw [h2.fderiv] at h
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
    refine hcol.rim_transverse (x, t) hx ht hrim v hv h3 ?_
    simp at h4
    linarith
  obtain ⟨U, hU, hinj⟩ := hexp.exists_injOn
  refine ⟨(fun y => (y, t)) ⁻¹' U, (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 3) =>
    (y, t)).continuousAt.preimage_mem_nhds hU, fun y hy z hz e => ?_⟩
  exact congrArg Prod.fst (hinj ⟨hy.1, hy.2⟩ ⟨hz.1, hz.2⟩ (Prod.ext rfl e))

/-- The square of the distance from the centre is continuous. -/
theorem continuous_rimSquare : Continuous (rimSquare c) := by
  unfold rimSquare
  fun_prop

/-- Two paths over the disc in the slice of a column, that start at one point over the rim, meet
again. -/
theorem exists_eq_of_rim (hcol : T.IsColumn c r a b) (ht : t ∈ Icc a b) {δ : ℝ} (hδ : 0 < δ)
    {α β : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContinuousOn α (Icc 0 δ))
    (hβ : ContinuousOn β (Icc 0 δ)) (h0 : α 0 = β 0) (hrim : rimSquare c (α 0) = r ^ 2)
    (hαt : ∀ s ∈ Icc 0 δ, α s ∈ T.slice t ∧ rimSquare c (α s) ≤ r ^ 2)
    (hβt : ∀ s ∈ Icc 0 δ, β s ∈ T.slice t ∧ rimSquare c (β s) ≤ r ^ 2) :
    ∃ s ∈ Icc 0 δ, ∃ u ∈ Icc 0 δ, α s = β u ∧ (s ≠ 0 ∨ u ≠ 0) := by
  have h0δ : (0 : ℝ) ∈ Icc 0 δ := left_mem_Icc.2 hδ.le
  obtain ⟨U, hU, hinj⟩ := exists_injOn_rimSquare hcol ht (hαt 0 h0δ).1 hrim
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    (Filter.inter_mem (hα 0 h0δ hU) (hβ 0 h0δ (h0 ▸ hU)))
  set η := min δ (ε / 2)
  have hη : 0 < η := lt_min hδ (half_pos hε)
  have hηδ : Icc 0 η ⊆ Icc 0 δ := Icc_subset_Icc_right (min_le_left _ _)
  have hηU : ∀ s ∈ Icc 0 η, α s ∈ U ∧ β s ∈ U := fun s hs => hsub ⟨by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hs.1]
    exact (hs.2.trans (min_le_right _ _)).trans_lt (half_lt_self hε), hηδ hs⟩
  have hηη : η ∈ Icc 0 η := right_mem_Icc.2 hη.le
  have h0η : (0 : ℝ) ∈ Icc 0 η := left_mem_Icc.2 hη.le
  set w := max (rimSquare c (α η)) (rimSquare c (β η))
  have hw : w ≤ r ^ 2 := max_le (hαt η (hηδ hηη)).2 (hβt η (hηδ hηη)).2
  have hrim' : rimSquare c (β 0) = r ^ 2 := h0 ▸ hrim
  have heq : ∀ s ∈ Icc 0 η, ∀ u ∈ Icc 0 η, rimSquare c (α s) = rimSquare c (β u) → α s = β u :=
    fun s hs u hu e => hinj ⟨(hαt s (hηδ hs)).1, (hηU s hs).1⟩ ⟨(hβt u (hηδ hu)).1, (hηU u hu).2⟩ e
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' hη.le
    (continuous_rimSquare.comp_continuousOn (hα.mono hηδ)) ⟨le_max_left _ _, hw.trans hrim.ge⟩
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' hη.le
    (continuous_rimSquare.comp_continuousOn (hβ.mono hηδ)) ⟨le_max_right _ _, hw.trans hrim'.ge⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · have hwr : w = r ^ 2 := hs'.symm.trans hrim
    rcases max_choice (rimSquare c (α η)) (rimSquare c (β η)) with h | h
    · exact ⟨η, hηδ hηη, 0, h0δ, heq _ hηη _ h0η (h.symm.trans (hwr.trans hrim'.symm)), .inl hη.ne'⟩
    · exact ⟨0, h0δ, η, hηδ hηη, heq _ h0η _ hηη (hrim.trans (hwr.symm.trans h)), .inr hη.ne'⟩
  · exact ⟨s, hηδ hs, u, hηδ hu, heq s hs u hu (hs'.trans hu'.symm), .inl hs0⟩

/-- In a column the strands of a listing lie over the open disc between their ends, and the closed
ones lie over it throughout. -/
theorem rimSquare_lt (hcol : T.IsColumn c r a b) (ht : t ∈ Icc a b) {closed : Finset (Fin m)}
    (h : T.IsDescendingListing t c r closed γ) {i : Fin m} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hi : s ∈ Ioo (0 : ℝ) 1 ∨ i ∈ closed) : rimSquare c (γ i s) < r ^ 2 := by
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, γ i s ∈ T.slice t ∧ rimSquare c (γ i s) ≤ r ^ 2 := fun s hs =>
    h.cover.symm.subset (mem_iUnion.2 ⟨i, s, hs, rfl⟩)
  refine (hin s hs).2.lt_of_ne fun he => ?_
  by_cases hs' : s ∈ Ioo (0 : ℝ) 1
  · obtain ⟨h0, h1⟩ := hs'
    obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, 2 * δ ≤ s ∧ 2 * δ ≤ 1 - s :=
      ⟨min s (1 - s) / 2, half_pos (lt_min h0 (by linarith)),
        by linarith [min_le_left s (1 - s)], by linarith [min_le_right s (1 - s)]⟩
    have hp : ∀ u ∈ Icc 0 δ, s + u ∈ Icc (0 : ℝ) 1 := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hm : ∀ u ∈ Icc 0 δ, s - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    obtain ⟨u, hu, v, hv, e, hne⟩ := exists_eq_of_rim hcol ht hδ (α := fun u => γ i (s + u))
      (β := fun u => γ i (s - u)) ((h.continuousOn i).comp (by fun_prop) hp)
      ((h.continuousOn i).comp (by fun_prop) hm) (by simp) (by simpa using he)
      (fun u hu => hin _ (hp u hu)) fun u hu => hin _ (hm u hu)
    rcases (h.eq_imp _ _ _ (hp u hu) _ (hm v hv) e).2 with h2 | ⟨-, h2 | h2⟩
    · exact hne.elim (fun h3 => h3 (by linarith [hu.1, hv.1]))
        fun h3 => h3 (by linarith [hu.1, hv.1])
    · linarith [hu.1]
    · linarith [hv.2, h2.2]
  · have hi' := hi.resolve_left hs'
    have he' : rimSquare c (γ i 0) = r ^ 2 := by
      rcases hs.1.eq_or_lt with rfl | h0
      · exact he
      · have h1 : s = 1 := hs.2.eq_of_not_lt fun h1 => hs' ⟨h0, h1⟩
        rw [h.closed_eq i hi', ← h1, he]
    have hp : ∀ u ∈ Icc (0 : ℝ) (1 / 3), u ∈ Icc (0 : ℝ) 1 := fun u hu =>
      ⟨hu.1, by linarith [hu.2]⟩
    obtain ⟨u, hu, v, hv, e, hne⟩ := exists_eq_of_rim hcol ht (by norm_num : (0 : ℝ) < 1 / 3)
      (α := γ i) (β := fun u => γ i (1 - u)) ((h.continuousOn i).mono hp)
      ((h.continuousOn i).comp (by fun_prop) fun u hu => mem_iff_one_sub_mem.1 (hp u hu))
      (by simpa using h.closed_eq i hi') he' (fun u hu => hin _ (hp u hu))
      fun u hu => hin _ (mem_iff_one_sub_mem.1 (hp u hu))
    rcases (h.eq_imp _ _ _ (hp u hu) _ (mem_iff_one_sub_mem.1 (hp v hv)) e).2 with h2 | ⟨-, h2 | h2⟩
    · linarith [hu.2, hv.2]
    · exact hne.elim (fun h3 => h3 h2.1) fun h3 => h3 (by linarith [h2.2])
    · linarith [hu.2, h2.1]

/-- **In a column the strands of a descending listing, run backwards in the opposite order, descend
in the sense of `Published5`.** -/
theorem isDescendingListing_of_isColumn (hcol : T.IsColumn c r a b) (ht : t ∈ Icc a b)
    {closed : Finset (Fin m)} (h : T.IsDescendingListing t c r closed γ) :
    Published5.IsDescendingListing (T.slice t) !₂[c.1, c.2] r (reversed γ) where
  continuousOn := continuousOn_reversed h.continuousOn
  iUnion_image := by
    rw [iUnion_image_reversed, ← h.cover]
    ext x
    exact and_congr_right fun _ => (vertProj_mem_closedBall_iff hcol.radius_pos.le).symm
  eq_of_eq i j s hs u hu e := by
    obtain ⟨h1, h2⟩ := h.eq_imp _ _ _ (mem_iff_one_sub_mem.1 hs) _ (mem_iff_one_sub_mem.1 hu) e
    refine ⟨Fin.rev_injective h1, ?_⟩
    rcases h2 with h2 | ⟨-, h2 | h2⟩
    · exact .inl (by linarith)
    · exact .inr (.inr ⟨by linarith [h2.1], by linarith [h2.2]⟩)
    · exact .inr (.inl ⟨by linarith [h2.1], by linarith [h2.2]⟩)
  mem_ball i s hs := (vertProj_mem_ball_iff hcol.radius_pos.le).2 <|
    rimSquare_lt hcol ht h (mem_iff_one_sub_mem.1 ⟨hs.1.le, hs.2.le⟩)
      (.inl ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  ends i := by
    simp only [reversed, sub_zero, sub_self]
    by_cases hi : i.rev ∈ closed
    · exact .inr ⟨(h.closed_eq _ hi).symm, (vertProj_mem_ball_iff hcol.radius_pos.le).2 <|
        rimSquare_lt hcol ht h (right_mem_Icc.2 zero_le_one) (.inr hi)⟩
    · refine .inl ⟨fun e => ?_,
        (vertProj_mem_sphere_iff hcol.radius_pos.le).2 (h.rim _ hi 1 (by simp)),
        (vertProj_mem_sphere_iff hcol.radius_pos.le).2 (h.rim _ hi 0 (by simp))⟩
      have h1 := (h.eq_imp _ _ _ (right_mem_Icc.2 zero_le_one) _ (left_mem_Icc.2 zero_le_one) e).2
      exact h1.elim one_ne_zero fun h2 => hi h2.1
  descending i j s hs u hu hlt e hne := by
    refine h.later_higher _ _ _ (mem_iff_one_sub_mem.1 hu) _ (mem_iff_one_sub_mem.1 hs) ?_ ?_
      hne.symm
    · exact hlt.imp Fin.rev_lt_rev.2 fun h1 => ⟨by rw [h1.1], by linarith [h1.2]⟩
    · exact Prod.ext (congrArg (fun p => p 0) e.symm) (congrArg (fun p => p 1) e.symm)

/-- **In a column the two notions of a descending listing agree**, up to the direction of the
run. -/
theorem isDescendingListing_iff (hcol : T.IsColumn c r a b) (ht : t ∈ Icc a b)
    {closed : Finset (Fin m)} : T.IsDescendingListing t c r closed γ ↔
      Published5.IsDescendingListing (T.slice t) !₂[c.1, c.2] r (reversed γ) ∧
        ∀ i, i ∈ closed ↔ γ i 0 = γ i 1 := by
  refine ⟨fun h => ⟨isDescendingListing_of_isColumn hcol ht h,
    fun i => ⟨h.closed_eq i, fun e => ?_⟩⟩, fun h => ?_⟩
  · exact (h.eq_imp _ _ _ (left_mem_Icc.2 zero_le_one) _ (right_mem_Icc.2 zero_le_one)
      e).2.elim (fun h2 => absurd h2 zero_ne_one) And.left
  · have h1 := isDescendingListing_reversed hcol.radius_pos.le h.1
    rw [reversed_reversed] at h1
    convert h1
    ext i
    simp [h.2, reversed, eq_comm]

/-- A strand of a descending listing is closed exactly when it starts over the open disc. -/
theorem mem_ball_iff_eq {L : Set (EuclideanSpace ℝ (Fin 3))} {c : EuclideanSpace ℝ (Fin 2)}
    (h : Published5.IsDescendingListing L c r γ) (i : Fin m) :
    Diagram.vertProj (γ i 0) ∈ ball c r ↔ γ i 0 = γ i 1 := by
  rcases h.ends i with h1 | h1
  · exact iff_of_false (fun h2 => (mem_ball.1 h2).ne (mem_sphere.1 h1.2.1)) h1.1
  · exact iff_of_true h1.2 h1.1

/-- **In a column the two notions of a descending tangle agree**: the closed strands are those whose
base points lie over the open disc. -/
theorem isDescendingOver_iff (hcol : T.IsColumn c r a b) (ht : t ∈ Icc a b) {k : ℕ} :
    T.IsDescendingOver t c r k ↔ ∃ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 3)),
      Published5.IsDescendingOver (T.slice t) !₂[c.1, c.2] r p ∧
        {i | Diagram.vertProj (p i) ∈ ball !₂[c.1, c.2] r}.ncard = k := by
  have hcard : ∀ {m : ℕ} (S : Set (Fin m)), (Fin.rev ⁻¹' S).ncard = S.ncard := fun S =>
    ncard_preimage_of_injective_subset_range Fin.rev_injective
      ((Fin.rev_surjective.range_eq).symm ▸ subset_univ S)
  constructor
  · rintro ⟨m, closed, γ, rfl, h⟩
    obtain ⟨h1, h2⟩ := (isDescendingListing_iff hcol ht).1 h
    refine ⟨m, fun i => reversed γ i 0, ⟨_, h1, fun _ => rfl⟩, ?_⟩
    rw [← ncard_coe_finset, ← hcard]
    congr 1
    ext i
    simp only [mem_ball_iff_eq h1]
    simp [reversed, h2, eq_comm]
  · rintro ⟨m, p, ⟨γ, h, hp⟩, rfl⟩
    refine ⟨m, _, _, ?_, isDescendingListing_reversed hcol.radius_pos.le h⟩
    rw [← ncard_coe_finset, ← hcard]
    congr 1
    ext i
    simp [← hp, mem_ball_iff_eq h]

end Links5
